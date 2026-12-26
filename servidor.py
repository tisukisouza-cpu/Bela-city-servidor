#!/usr/bin/env python3
"""Servidor multiplayer do Bela City RP (leve, roda em VPS fraca ou Render free).

- Contas: registro/login com senha em hash PBKDF2 (nunca texto puro).
  * Se DATABASE_URL existir (Render Postgres), usa Postgres — as contas
    NÃO somem quando o serviço free dorme/acorda.
  * Sem DATABASE_URL, usa SQLite local (VPS/teste no computador).
  * Se DATABASE_URL existir mas estiver quebrada, o servidor PARA com erro
    em vez de cair calado pro SQLite efêmero e perder as contas depois.
- Chat: repassa SÓ o texto, sem nome (regra do Amado).
- Posição: Interest Management (Amado 2026-12-22): pos/acao/visual
  so vao pra quem esta perto (entra a 300 m, sai a 350 m, grade
  espacial); quem sai do raio recebe "saiu" (cliente antigo ja
  apaga o boneco) e quem volta recebe visual + ultima pos de novo.
  Arena: so membros da mesma sala se veem. Chat/telao globais.
- Porta: variável PORT (Render injeta a dele; padrão local 7777), host 0.0.0.0.
- Health HTTP simples na mesma porta: GET /health (e /healthz) -> {"ok": true}.
Protocolo: JSON por mensagem WebSocket.
  cliente -> {"tipo":"registrar"|"entrar","usuario":"...","senha":"..."}
  servidor -> {"tipo":"login_ok","id":N} | {"tipo":"erro","msg":"..."}
  cliente -> {"tipo":"chat","texto":"..."}      (só depois do login)
  servidor -> {"tipo":"chat","texto":"..."}      (pra todos, sem nome)
  cliente -> {"tipo":"pos","x":..,"y":..,"z":..,"ry":..}
  servidor -> {"tipo":"pos","id":N,"x":..,...}   (pros outros)
  servidor -> {"tipo":"saiu","id":N}
  cliente -> {"tipo":"voz","seq":N,"dados":"<base64>"}  (VOIP
             push-to-talk: pacote de audio de 40 ms, ADPCM 16 kHz;
             repassado SO pra quem esta a ate 40 m de quem fala,
             pela ultima posicao conhecida; nada e gravado)
  servidor -> {"tipo":"voz","id":N,"seq":N,"dados":"<base64>"}
  cliente -> {"tipo":"visual","aparencia":{...}}  (genero/roupa/cabelo/
             tatuagem etc.; guardada e repassada pros outros, e quem
             entra depois recebe a de quem ja esta online)
  servidor -> {"tipo":"visual","id":N,"aparencia":{...}}
  pos pode trazer extras do carro: "carro" (modelo ou ""), "dirigindo"
  (bool), "rx"/"rz" (inclinacao), "dir" (volante), "vel" e, a pe com
  carro estacionado, "cx"/"cy"/"cz"/"cry" (onde o carro ficou).
  Cliente novo com servidor velho: visual/extras sao ignorados e o
  jogo segue como antes (so posicao). Servidor novo com cliente
  velho: extras sao ignorados pelo cliente velho.
- Aparencia NA CONTA: o visual enviado fica salvo no banco junto da
  conta e volta no login_ok ({"visual": {...}}), entao a roupa
  escolhida no criador vale ao reabrir o jogo, relogar e ate em
  outro celular — desinstalar o APK nao apaga mais a roupa.
"""
import asyncio
import base64
import hashlib
import hmac
import json
import math
import os
import re
import secrets
import sqlite3
import threading
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
import time

import websockets

try:  # websockets >= 13 (API asyncio nova)
    from websockets.datastructures import Headers
    from websockets.http11 import Response
except Exception:  # websockets 12 (API legada, process_request devolve tupla)
    Headers = None
    Response = None

PORTA = int(os.environ.get("PORT", "7777"))
HOST = os.environ.get("HOST", "0.0.0.0")
MAX_JOGADORES = int(os.environ.get("MAX_JOGADORES", "200"))

# VOIP por proximidade: alcance em metros, tamanho maximo do
# pacote de voz (base64 de 320 bytes ADPCM = 428 chars; teto com
# folga) e taxa maxima por jogador (pacote legitimo = 25/s de
# 40 ms; teto 30/s com rajada curta, anti-abuso/flood).
VOZ_ALCANCE_M = 40.0
VOZ_MAX_BASE64 = 1024
VOZ_TAXA_POR_SEG = 30.0
VOZ_RAJADA = 45.0

# Interest Management: so quem esta perto recebe pos/acao/visual.
# Entra no raio a 300 m (construcao desenha a 250 m), sai a 350 m
# (histerese: borda nao pisca o boneco). Grade espacial de 350 m:
# candidato e so vizinho de celula, nunca varre os 500 por pos.
INTERESSE_ENTRA_M = float(os.environ.get("INTERESSE_ENTRA_M", "300"))
INTERESSE_SAI_M = float(os.environ.get("INTERESSE_SAI_M", "350"))
INTERESSE_CELULA_M = INTERESSE_SAI_M
# Longe (>120 m) o boneco e pequeno: pos a 5/s com a linha do
# tempo do dono (tpos) interpola liso e corta o trafego de quem
# so esta no mesmo bairro. Era >80 m a 2,5/s: o outro teleportava
# (Amado 2026-12-23 20:57). Perto/arena: total.
INTERESSE_LONGE_M = 120.0
INTERESSE_LONGE_INTERVALO_S = 0.2


def hash_senha(senha: str, sal: str) -> str:
    return hashlib.pbkdf2_hmac("sha256", senha.encode(), bytes.fromhex(sal), 120_000).hex()


# Dinheiro inicial na carteira de conta nova (e de conta antiga
# na migracao): sem isso ninguem tem o que depositar no banco.
# Um numero so pra ajustar a economia depois.
DINHEIRO_INICIAL = 1000

# Dinheiro SUJO do roubo da caixinha (Amado 2026-12-23
# 12:35 + 13:04): vai pra mochila/inventario do jogador,
# NUNCA pro banco nem pra carteira/mao. A cada roubo o
# servidor sorteia um destes valores, com a mesma chance
# pra cada um; cooldown tambem e do servidor (cliente so
# avisa que terminou de pegar).
VALORES_ROUBO_CAIXINHA = (200_000, 500_000, 1_000_000)
COOLDOWN_ROUBO_CAIXINHA_S = 300

# Pesca do pier + peixaria (Amado 2026-12-23 18:48):
# peixe pescada fica na conta (quantidade por especie);
# vender na peixaria soma ESTES precos (do servidor),
# zera os peixes e credita a carteira. Intervalo
# minimo entre peixes e teto na mochila sao daqui.
PRECOS_PEIXE = {
    "sardinha": 25, "tainha": 60, "robalo": 140,
    "dourado": 280, "atum": 600, "cacao": 1200,
}
PEIXE_INTERVALO_MIN_S = 4
PEIXE_TETO_MOCHILA = 60

# Cargos de ADM (Amado 2026-12-23 23:13): CEO e so a
# conta dele (Maria) — so o CEO usa /daradm, /tiraradm e
# /darlider//tiralider de organizacao. ADM e o cargo que
# o CEO da com /daradm nome, salvo na conta: usa os
# comandos de ADM (/voar, /teste), mas NAO da ADM pra
# ninguem e NAO da lider de organizacao. Sem cargo = "".
CONTA_CEO = "maria"


class BancoContas:
    """Contas em Postgres (DATABASE_URL) ou SQLite local (fallback).

    Os placeholders diferem (? no SQLite, %s no Postgres) e a unicidade do
    usuário é sem diferenciar maiúsculas nos dois bancos.
    """

    def __init__(self):
        self.url = os.environ.get("DATABASE_URL", "").strip()
        self.lock = threading.Lock()
        self.conn = None
        if self.url:
            if self.url.startswith("postgres://"):
                self.url = "postgresql://" + self.url[len("postgres://"):]
            if not self.url.startswith("postgresql://"):
                raise RuntimeError(
                    "DATABASE_URL não é de Postgres; parando pra não perder contas "
                    "num SQLite temporário."
                )
            self.tipo = "postgres"
        else:
            self.tipo = "sqlite"
            self.caminho = os.environ.get(
                "BANCO",
                os.path.join(os.path.dirname(os.path.abspath(__file__)), "contas.db"),
            )
        self._conectar()
        self._criar_tabela()

    # -- conexão ---------------------------------------------------------
    def _conectar(self):
        if self.tipo == "postgres":
            try:
                import psycopg
            except ImportError as e:
                raise RuntimeError(
                    "DATABASE_URL existe mas o pacote psycopg não está instalado "
                    "(confere o requirements.txt)."
                ) from e
            self._psycopg = psycopg
            self.conn = psycopg.connect(
                self.url,
                autocommit=True,
                connect_timeout=10,
                application_name="bela-city-servidor",
            )
        else:
            pasta = os.path.dirname(os.path.abspath(self.caminho))
            os.makedirs(pasta, exist_ok=True)
            self.conn = sqlite3.connect(self.caminho, check_same_thread=False)

    def _criar_tabela(self):
        with self.lock:
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "CREATE TABLE IF NOT EXISTS contas ("
                        "id BIGSERIAL PRIMARY KEY, "
                        "usuario TEXT NOT NULL, sal TEXT NOT NULL, hash TEXT NOT NULL, "
                        "visual TEXT, "
                        f"dinheiro BIGINT NOT NULL DEFAULT {DINHEIRO_INICIAL}, "
                        "banco_saldo BIGINT NOT NULL DEFAULT 0, "
                        "dinheiro_sujo BIGINT NOT NULL DEFAULT 0, "
                        "roubo_caixinha_em BIGINT NOT NULL DEFAULT 0, "
                        "peixes TEXT NOT NULL DEFAULT '{}', "
                        "peixe_ultimo BIGINT NOT NULL DEFAULT 0, "
                        "cargo_adm TEXT NOT NULL DEFAULT '')"
                    )
                    # Banco antigo (sem a coluna): migra sem perder contas.
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS visual TEXT"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        f"dinheiro BIGINT NOT NULL DEFAULT {DINHEIRO_INICIAL}"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        "banco_saldo BIGINT NOT NULL DEFAULT 0"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        "dinheiro_sujo BIGINT NOT NULL DEFAULT 0"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        "roubo_caixinha_em BIGINT NOT NULL DEFAULT 0"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        "peixes TEXT NOT NULL DEFAULT '{}'"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        "peixe_ultimo BIGINT NOT NULL DEFAULT 0"
                    )
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS "
                        "cargo_adm TEXT NOT NULL DEFAULT ''"
                    )
                    cur.execute(
                        "CREATE UNIQUE INDEX IF NOT EXISTS contas_usuario_lower_idx "
                        "ON contas (lower(usuario))"
                    )
                    # Organizacoes (painel da faccao Franca,
                    # Amado 2026-12-23 13:24): todas as opcoes
                    # do tablet tem estado real salvo na conta/
                    # organizacao e sincronizado pros membros.
                    cur.execute(
                        "CREATE TABLE IF NOT EXISTS organizacoes ("
                        "nome TEXT PRIMARY KEY, tipo TEXT NOT NULL, "
                        "saldo BIGINT NOT NULL DEFAULT 0, "
                        "aviso_lideres TEXT NOT NULL DEFAULT '', "
                        "anuncio TEXT NOT NULL DEFAULT '', "
                        "frequencia INTEGER NOT NULL DEFAULT 101, "
                        "uniforme TEXT NOT NULL DEFAULT 'vermelho', "
                        "qg_x DOUBLE PRECISION NOT NULL DEFAULT -1448, "
                        "qg_y DOUBLE PRECISION NOT NULL DEFAULT 12, "
                        "qg_z DOUBLE PRECISION NOT NULL DEFAULT -552, "
                        "craft_x DOUBLE PRECISION NOT NULL DEFAULT 700, "
                        "craft_y DOUBLE PRECISION NOT NULL DEFAULT 12, "
                        "craft_z DOUBLE PRECISION NOT NULL DEFAULT 800, "
                        "farm_x DOUBLE PRECISION NOT NULL DEFAULT -672, "
                        "farm_y DOUBLE PRECISION NOT NULL DEFAULT 12, "
                        "farm_z DOUBLE PRECISION NOT NULL DEFAULT 1320, "
                        "farm_pontos BIGINT NOT NULL DEFAULT 0, "
                        "pontos BIGINT NOT NULL DEFAULT 0)"
                    )
                    cur.execute(
                        "CREATE TABLE IF NOT EXISTS organizacao_membros ("
                        "org_nome TEXT NOT NULL, conta_id BIGINT NOT NULL UNIQUE, "
                        "cargo TEXT NOT NULL DEFAULT 'Membro', "
                        "farm BIGINT NOT NULL DEFAULT 0, "
                        "horas_seg BIGINT NOT NULL DEFAULT 0, "
                        "farm_ultimo BIGINT NOT NULL DEFAULT 0, "
                        "entrou_em BIGINT NOT NULL DEFAULT 0, "
                        "PRIMARY KEY (org_nome, conta_id))"
                    )
                    # Convite de lider do painel /darlider
                    # (17:47): ADM escolhe org + nome; jogador
                    # so vira lider se ACEITAR. Um convite
                    # pendente por conta, expira em 10 min.
                    cur.execute(
                        "CREATE TABLE IF NOT EXISTS "
                        "organizacao_convites_lider ("
                        "org_nome TEXT NOT NULL, "
                        "conta_id BIGINT NOT NULL UNIQUE, "
                        "de_usuario TEXT NOT NULL DEFAULT '', "
                        "criado_em BIGINT NOT NULL DEFAULT 0, "
                        "expira_em BIGINT NOT NULL DEFAULT 0)"
                    )
                    cur.execute(
                        "INSERT INTO organizacoes (nome, tipo, aviso_lideres, anuncio) "
                        "VALUES ('França', 'faccao', "
                        "'Respeitar a hierarquia e proteger o QG.', "
                        "'Bem-vindo à França. Use o tablet para ver os avisos.') "
                        "ON CONFLICT (nome) DO NOTHING"
                    )
                    # Policia Civil (17:44): painel igual ao da
                    # faccao, na aba CORP, QG na delegacia.
                    cur.execute(
                        "INSERT INTO organizacoes (nome, tipo, aviso_lideres, "
                        "anuncio, frequencia, uniforme, qg_x, qg_y, qg_z, "
                        "craft_x, craft_y, craft_z) VALUES "
                        "('Polícia Civil', 'corporacao', "
                        "'Respeitar a hierarquia e proteger a delegacia.', "
                        "'Bem-vindo à Polícia Civil. Use o tablet para ver os avisos.', "
                        "190, 'preto', 980.8, 11.5, 1050.9, "
                        "980.8, 11.5, 1034.9) "
                        "ON CONFLICT (nome) DO NOTHING"
                    )
                    # General Federal/adjuntos (Amado
                    # 2026-12-24 15:42): topo da DP nao e
                    # Lider/Comando. Migra cargo antigo.
                    cur.execute(
                        "UPDATE organizacao_membros SET "
                        "cargo = 'General Federal' WHERE "
                        "org_nome = 'Polícia Civil' AND "
                        "cargo = 'Líder'")
                    cur.execute(
                        "UPDATE organizacao_membros SET "
                        "cargo = 'Adjunto' WHERE "
                        "org_nome = 'Polícia Civil' AND "
                        "cargo = 'Sub-líder'")
            else:
                self.conn.execute(
                    "CREATE TABLE IF NOT EXISTS contas ("
                    "id INTEGER PRIMARY KEY, "
                    "usuario TEXT NOT NULL UNIQUE COLLATE NOCASE, "
                    "sal TEXT NOT NULL, hash TEXT NOT NULL, visual TEXT, "
                    f"dinheiro INTEGER NOT NULL DEFAULT {DINHEIRO_INICIAL}, "
                    "banco_saldo INTEGER NOT NULL DEFAULT 0, "
                    "dinheiro_sujo INTEGER NOT NULL DEFAULT 0, "
                    "roubo_caixinha_em INTEGER NOT NULL DEFAULT 0, "
                    "peixes TEXT NOT NULL DEFAULT '{}', "
                    "peixe_ultimo INTEGER NOT NULL DEFAULT 0, "
                    "cargo_adm TEXT NOT NULL DEFAULT '')"
                )
                colunas = [linha[1] for linha in
                           self.conn.execute("PRAGMA table_info(contas)")]
                if "visual" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN visual TEXT")
                if "dinheiro" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN dinheiro "
                        f"INTEGER NOT NULL DEFAULT {DINHEIRO_INICIAL}")
                if "banco_saldo" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN banco_saldo "
                        "INTEGER NOT NULL DEFAULT 0")
                if "dinheiro_sujo" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN dinheiro_sujo "
                        "INTEGER NOT NULL DEFAULT 0")
                if "roubo_caixinha_em" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN roubo_caixinha_em "
                        "INTEGER NOT NULL DEFAULT 0")
                if "peixes" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN peixes "
                        "TEXT NOT NULL DEFAULT '{}'")
                if "peixe_ultimo" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN peixe_ultimo "
                        "INTEGER NOT NULL DEFAULT 0")
                if "cargo_adm" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN cargo_adm "
                        "TEXT NOT NULL DEFAULT ''")
                self.conn.execute(
                    "CREATE TABLE IF NOT EXISTS organizacoes ("
                    "nome TEXT PRIMARY KEY, tipo TEXT NOT NULL, "
                    "saldo INTEGER NOT NULL DEFAULT 0, "
                    "aviso_lideres TEXT NOT NULL DEFAULT '', "
                    "anuncio TEXT NOT NULL DEFAULT '', "
                    "frequencia INTEGER NOT NULL DEFAULT 101, "
                    "uniforme TEXT NOT NULL DEFAULT 'vermelho', "
                    "qg_x REAL NOT NULL DEFAULT -1448, "
                    "qg_y REAL NOT NULL DEFAULT 12, "
                    "qg_z REAL NOT NULL DEFAULT -552, "
                    "craft_x REAL NOT NULL DEFAULT 700, "
                    "craft_y REAL NOT NULL DEFAULT 12, "
                    "craft_z REAL NOT NULL DEFAULT 800, "
                    "farm_x REAL NOT NULL DEFAULT -672, "
                    "farm_y REAL NOT NULL DEFAULT 12, "
                    "farm_z REAL NOT NULL DEFAULT 1320, "
                    "farm_pontos INTEGER NOT NULL DEFAULT 0, "
                    "pontos INTEGER NOT NULL DEFAULT 0)"
                )
                self.conn.execute(
                    "CREATE TABLE IF NOT EXISTS organizacao_membros ("
                    "org_nome TEXT NOT NULL, conta_id INTEGER NOT NULL UNIQUE, "
                    "cargo TEXT NOT NULL DEFAULT 'Membro', "
                    "farm INTEGER NOT NULL DEFAULT 0, "
                    "horas_seg INTEGER NOT NULL DEFAULT 0, "
                    "farm_ultimo INTEGER NOT NULL DEFAULT 0, "
                    "entrou_em INTEGER NOT NULL DEFAULT 0, "
                    "PRIMARY KEY (org_nome, conta_id))"
                )
                self.conn.execute(
                    "CREATE TABLE IF NOT EXISTS "
                    "organizacao_convites_lider ("
                    "org_nome TEXT NOT NULL, "
                    "conta_id INTEGER NOT NULL UNIQUE, "
                    "de_usuario TEXT NOT NULL DEFAULT '', "
                    "criado_em INTEGER NOT NULL DEFAULT 0, "
                    "expira_em INTEGER NOT NULL DEFAULT 0)"
                )
                self.conn.execute(
                    "INSERT OR IGNORE INTO organizacoes "
                    "(nome, tipo, aviso_lideres, anuncio) VALUES "
                    "('França', 'faccao', "
                    "'Respeitar a hierarquia e proteger o QG.', "
                    "'Bem-vindo à França. Use o tablet para ver os avisos.')"
                )
                self.conn.execute(
                    "INSERT OR IGNORE INTO organizacoes "
                    "(nome, tipo, aviso_lideres, anuncio, frequencia, "
                    "uniforme, qg_x, qg_y, qg_z, craft_x, craft_y, craft_z) "
                    "VALUES ('Polícia Civil', 'corporacao', "
                    "'Respeitar a hierarquia e proteger a delegacia.', "
                    "'Bem-vindo à Polícia Civil. Use o tablet para ver os avisos.', "
                    "190, 'preto', 980.8, 11.5, 1050.9, "
                    "980.8, 11.5, 1034.9)"
                )
                # General Federal/adjuntos (15:42): migra
                # cargo antigo da DP p/ o nome novo.
                self.conn.execute(
                    "UPDATE organizacao_membros SET "
                    "cargo = 'General Federal' WHERE "
                    "org_nome = 'Polícia Civil' AND "
                    "cargo = 'Líder'")
                self.conn.execute(
                    "UPDATE organizacao_membros SET "
                    "cargo = 'Adjunto' WHERE "
                    "org_nome = 'Polícia Civil' AND "
                    "cargo = 'Sub-líder'")
                self.conn.commit()

    def _eh_unico(self, e) -> bool:
        if isinstance(e, sqlite3.IntegrityError):
            return True
        return getattr(e, "sqlstate", None) == "23505" or type(e).__name__ == "UniqueViolation"

    def _eh_conexao_caida(self, e) -> bool:
        if self.tipo != "postgres":
            return False
        sqlstate = getattr(e, "sqlstate", "") or ""
        return (
            type(e).__name__ in ("OperationalError", "InterfaceError")
            or sqlstate.startswith("08")
            or bool(getattr(self.conn, "closed", False))
        )

    def _rodar(self, operacao):
        """Roda a operação; se a conexão do Postgres caiu, reconecta 1 vez."""
        with self.lock:
            try:
                return operacao()
            except Exception as e:
                if self._eh_unico(e):
                    raise
                if not self._eh_conexao_caida(e):
                    raise
                print(f"[banco] conexão caiu ({type(e).__name__}), reconectando...", flush=True)
                try:
                    self.conn.close()
                except Exception:
                    pass
                self._conectar()
                return operacao()

    # -- contas ----------------------------------------------------------
    def registrar(self, usuario: str, senha: str):
        sal = secrets.token_hex(16)
        resumo = hash_senha(senha, sal)

        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "INSERT INTO contas (usuario, sal, hash) VALUES (%s, %s, %s) "
                        "RETURNING id",
                        (usuario, sal, resumo),
                    )
                    return cur.fetchone()[0]
            cur = self.conn.execute(
                "INSERT INTO contas (usuario, sal, hash) VALUES (?, ?, ?)",
                (usuario, sal, resumo),
            )
            self.conn.commit()
            return cur.lastrowid

        try:
            return self._rodar(op), None
        except Exception as e:
            if self._eh_unico(e):
                return None, "Esse usuário já existe."
            print(f"[banco] erro ao registrar: {type(e).__name__}: {e}", flush=True)
            return None, "Banco indisponível agora, tenta de novo já já."

    def entrar(self, usuario: str, senha: str):
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "SELECT id, sal, hash FROM contas "
                        "WHERE lower(usuario) = lower(%s)",
                        (usuario,),
                    )
                    return cur.fetchone()
            return self.conn.execute(
                "SELECT id, sal, hash FROM contas WHERE usuario = ? COLLATE NOCASE",
                (usuario,),
            ).fetchone()

        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao entrar: {type(e).__name__}: {e}", flush=True)
            return None, "Banco indisponível agora, tenta de novo já já."
        if not linha or not hmac.compare_digest(hash_senha(senha, linha[1]), linha[2]):
            return None, "Usuário ou senha errados."
        return linha[0], None

    def cargo_adm_do_usuario(self, uid, usuario=""):
        """Cargo de ADM da conta: "CEO" (so Maria), "ADM"
        (dado pelo CEO com /daradm, salvo na conta) ou ""
        (jogador comum)."""
        if str(usuario or "").strip().lower() == CONTA_CEO:
            return "CEO"
        def op():
            linhas, _ = self._sql(
                "SELECT cargo_adm FROM contas WHERE id = ?",
                (uid,))
            return linhas
        try:
            linhas = self._rodar(op)
        except Exception as e:
            print(f"[cargo] erro ao buscar: {type(e).__name__}: {e}",
                  flush=True)
            return ""
        if linhas and str(linhas[0][0] or "").strip().upper() == "ADM":
            return "ADM"
        return ""

    def definir_cargo_adm(self, alvo_nome, dar):
        """CEO: /daradm nome poe ADM na conta, /tiraradm
        nome tira. CEO (Maria) nao muda nunca. Devolve
        (alvo_id, alvo_usuario, cargo_novo, erro|None,
        aviso|None). Ja estar no cargo pedido NAO e erro
        (01:05): o aviso volta, mas quem chama reavisa o
        alvo online mesmo assim — se o primeiro aviso se
        perdeu (celular sem o cargo aplicado), dar de
        novo destrava na hora, sem sair e entrar."""
        # Espaco dobrado digitado no painel/chat nao pode
        # virar "conta nao encontrada" (01:09).
        alvo_nome = " ".join(str(alvo_nome or "").split())[:24]
        if len(alvo_nome) < 3:
            return 0, "", "", "Escreve o nome da conta do jogador.", None
        if alvo_nome.lower() == CONTA_CEO:
            return 0, alvo_nome, "CEO", (
                "A conta Maria já é CEO. "
                "CEO não se dá nem se tira."), None
        def op():
            alvo, _ = self._sql(
                "SELECT id, usuario, cargo_adm FROM contas "
                "WHERE lower(usuario) = lower(?)", (alvo_nome,))
            if not alvo:
                return 0, "", "", "Conta não encontrada.", None
            alvo_id = int(alvo[0][0])
            alvo_usuario = str(alvo[0][1])
            atual = str(alvo[0][2] or "").strip().upper()
            if dar and atual == "ADM":
                return alvo_id, alvo_usuario, "ADM", None, (
                    f"{alvo_usuario} já é ADM.")
            if not dar and atual != "ADM":
                return alvo_id, alvo_usuario, "", None, (
                    f"{alvo_usuario} não é ADM.")
            novo = "ADM" if dar else ""
            self._sql(
                "UPDATE contas SET cargo_adm = ? WHERE id = ?",
                (novo, alvo_id))
            return alvo_id, alvo_usuario, novo, None, None
        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[cargo] erro definir: {type(e).__name__}: {e}",
                  flush=True)
            return 0, "", "", "Cargo de ADM indisponível agora.", None

    def buscar_visual(self, uid):
        """Aparencia salva na conta (dict) ou None."""
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute("SELECT visual FROM contas WHERE id = %s", (uid,))
                    return cur.fetchone()
            return self.conn.execute(
                "SELECT visual FROM contas WHERE id = ?", (uid,)).fetchone()
        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao buscar visual: {type(e).__name__}: {e}", flush=True)
            return None
        if not linha or not linha[0]:
            return None
        try:
            return sanitizar_visual(json.loads(linha[0]))
        except (ValueError, TypeError):
            return None

    def salvar_visual(self, uid, visual):
        texto = json.dumps(visual)
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute("UPDATE contas SET visual = %s WHERE id = %s",
                                (texto, uid))
            else:
                self.conn.execute("UPDATE contas SET visual = ? WHERE id = ?",
                                  (texto, uid))
                self.conn.commit()
        try:
            self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao salvar visual: {type(e).__name__}: {e}", flush=True)

    def definir_skin_vip(self, alvo_nome, skin):
        """ADM/CEO: /setarskin nome seta a skin VIP na
        conta do alvo, /setarskin nome tirar remove
        (Amado 2026-12-26 11:11). Grava dentro do visual
        salvo (skin_vip conforme o genero salvo: feminina
        recebe shirouz_fem, masculino shirouz); tirar
        volta o personagem
        original com a roupa que estava salva. Devolve
        (alvo_id, alvo_usuario, skin_nova, visual, erro).
        """
        alvo_nome = " ".join(str(alvo_nome or "").split())[:24]
        if len(alvo_nome) < 3:
            return 0, "", "", None, \
                "Escreve o nome da conta do jogador."
        quer_skin = skin in ("shirouz", "shirouz_fem")
        def op():
            alvo, _ = self._sql(
                "SELECT id, usuario, visual FROM contas "
                "WHERE lower(usuario) = lower(?)", (alvo_nome,))
            if not alvo:
                return 0, "", "", None, "Conta não encontrada."
            alvo_id = int(alvo[0][0])
            alvo_usuario = str(alvo[0][1])
            visual = {}
            if alvo[0][2]:
                try:
                    bruto = json.loads(alvo[0][2])
                    visual = sanitizar_visual(bruto) or {}
                except (ValueError, TypeError):
                    visual = {}
            if quer_skin:
                skin = ("shirouz_fem" if visual.get(
                    "genero") == "feminina" else "shirouz")
                visual["genero"] = ("feminina" if skin
                    == "shirouz_fem" else "masculino")
            else:
                skin = "nenhuma"
            visual["skin_vip"] = skin
            self._sql(
                "UPDATE contas SET visual = ? WHERE id = ?",
                (json.dumps(visual), alvo_id))
            return alvo_id, alvo_usuario, skin, visual, None
        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[skin] erro definir: {type(e).__name__}: {e}",
                  flush=True)
            return 0, "", "", None, \
                "Skin VIP indisponível agora."

    def buscar_dinheiro(self, uid):
        """(carteira, saldo do banco) salvos na conta."""
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "SELECT dinheiro, banco_saldo FROM contas "
                        "WHERE id = %s", (uid,))
                    return cur.fetchone()
            return self.conn.execute(
                "SELECT dinheiro, banco_saldo FROM contas "
                "WHERE id = ?", (uid,)).fetchone()
        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao buscar dinheiro: {type(e).__name__}: {e}", flush=True)
            return DINHEIRO_INICIAL, 0
        if not linha:
            return DINHEIRO_INICIAL, 0
        return max(0, int(linha[0] or 0)), max(0, int(linha[1] or 0))

    def mover_dinheiro(self, uid, valor, depositar):
        """Depositar (carteira->banco) ou sacar (banco->carteira).

        UPDATE atomico com a condicao de saldo: duas operacoes
        ao mesmo tempo nao criam dinheiro. Devolve
        (carteira, saldo, erro|None)."""
        if depositar:
            sql_pg = ("UPDATE contas SET dinheiro = dinheiro - %s, "
                      "banco_saldo = banco_saldo + %s "
                      "WHERE id = %s AND dinheiro >= %s "
                      "RETURNING dinheiro, banco_saldo")
            sql_lite = ("UPDATE contas SET dinheiro = dinheiro - ?, "
                        "banco_saldo = banco_saldo + ? "
                        "WHERE id = ? AND dinheiro >= ?")
            falta = "Você não tem esse valor na carteira."
        else:
            sql_pg = ("UPDATE contas SET banco_saldo = banco_saldo - %s, "
                      "dinheiro = dinheiro + %s "
                      "WHERE id = %s AND banco_saldo >= %s "
                      "RETURNING dinheiro, banco_saldo")
            sql_lite = ("UPDATE contas SET banco_saldo = banco_saldo - ?, "
                        "dinheiro = dinheiro + ? "
                        "WHERE id = ? AND banco_saldo >= ?")
            falta = "Você não tem esse valor no banco."
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(sql_pg, (valor, valor, uid, valor))
                    return cur.fetchone()
            cur = self.conn.execute(sql_lite, (valor, valor, uid, valor))
            self.conn.commit()
            if cur.rowcount == 0:
                return None
            return self.conn.execute(
                "SELECT dinheiro, banco_saldo FROM contas WHERE id = ?",
                (uid,)).fetchone()
        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao mover dinheiro: {type(e).__name__}: {e}", flush=True)
            return None, None, "Banco indisponível agora, tenta de novo já já."
        if not linha:
            carteira, saldo = self.buscar_dinheiro(uid)
            return carteira, saldo, falta
        return max(0, int(linha[0])), max(0, int(linha[1])), None


    def buscar_dinheiro_sujo(self, uid):
        """Dinheiro sujo na mochila/inventario, salvo na conta."""
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "SELECT dinheiro_sujo FROM contas "
                        "WHERE id = %s", (uid,))
                    return cur.fetchone()
            return self.conn.execute(
                "SELECT dinheiro_sujo FROM contas "
                "WHERE id = ?", (uid,)).fetchone()
        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao buscar dinheiro sujo: {type(e).__name__}: {e}", flush=True)
            return 0
        if not linha:
            return 0
        return max(0, int(linha[0] or 0))

    def creditar_roubo_caixinha(self, uid):
        """Credita o dinheiro sujo do roubo na mochila.

        UPDATE atomico com cooldown por conta: repetir o
        aviso nao cria dinheiro. Carteira (dinheiro) e
        banco (banco_saldo) nao sao tocados. Devolve
        (total_sujo, valor_creditado, erro|None)."""
        agora = int(time.time())
        limite = agora - COOLDOWN_ROUBO_CAIXINHA_S
        # Sorteio do servidor: 200 mil, 500 mil ou
        # 1 milhao, mesma chance pra cada valor.
        valor = secrets.choice(VALORES_ROUBO_CAIXINHA)
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "UPDATE contas SET dinheiro_sujo = "
                        "dinheiro_sujo + %s, roubo_caixinha_em = %s "
                        "WHERE id = %s AND roubo_caixinha_em <= %s "
                        "RETURNING dinheiro_sujo",
                        (valor, agora, uid, limite))
                    return cur.fetchone()
            cur = self.conn.execute(
                "UPDATE contas SET dinheiro_sujo = "
                "dinheiro_sujo + ?, roubo_caixinha_em = ? "
                "WHERE id = ? AND roubo_caixinha_em <= ?",
                (valor, agora, uid, limite))
            self.conn.commit()
            if cur.rowcount == 0:
                return None
            return self.conn.execute(
                "SELECT dinheiro_sujo FROM contas WHERE id = ?",
                (uid,)).fetchone()
        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao creditar roubo: {type(e).__name__}: {e}", flush=True)
            return None, 0, "Inventário indisponível agora, tenta de novo já já."
        if not linha:
            return self.buscar_dinheiro_sujo(uid), 0, (
                "Essa caixinha já foi roubada há pouco. "
                "Espera um pouco pra roubar de novo.")
        # Ranking de faccoes: roubo concluido vale pontos
        # pra organizacao do jogador (se ele pertencer).
        try:
            self._rodar(lambda: self._sql(
                "UPDATE organizacoes SET pontos = pontos + 100 "
                "WHERE nome = (SELECT org_nome FROM organizacao_membros "
                "WHERE conta_id = ?)", (uid,)))
        except Exception:
            pass
        return max(0, int(linha[0])), valor, None

    # -- pesca do pier + peixaria (18:48) ------------------
    @staticmethod
    def _peixes_limpos(bruto):
        """JSON da conta -> {especie: qtd} so com especie
        conhecida e quantidade sã (0..teto)."""
        try:
            dados = json.loads(bruto or "{}")
        except (ValueError, TypeError):
            return {}
        if not isinstance(dados, dict):
            return {}
        limpos = {}
        for especie in PRECOS_PEIXE:
            qtd = dados.get(especie, 0)
            if isinstance(qtd, int) and not isinstance(qtd, bool):
                qtd = max(0, min(PEIXE_TETO_MOCHILA, qtd))
                if qtd > 0:
                    limpos[especie] = qtd
        return limpos

    def buscar_peixes(self, uid):
        """Peixes na mochila, salvos na conta."""
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "SELECT peixes FROM contas WHERE id = %s",
                        (uid,))
                    return cur.fetchone()
            return self.conn.execute(
                "SELECT peixes FROM contas WHERE id = ?",
                (uid,)).fetchone()
        try:
            linha = self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao buscar peixes: {type(e).__name__}: {e}", flush=True)
            return {}
        if not linha:
            return {}
        return self._peixes_limpos(linha[0])

    def registrar_peixe(self, uid, especie):
        """Pescou 1 peixe: guarda na conta. Especie,
        intervalo minimo e teto conferidos aqui.
        Devolve (peixes, erro|None)."""
        if especie not in PRECOS_PEIXE:
            return self.buscar_peixes(uid), "Peixe desconhecido."
        agora = int(time.time())

        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "SELECT peixes, peixe_ultimo FROM contas "
                        "WHERE id = %s FOR UPDATE", (uid,))
                    linha = cur.fetchone()
                    if not linha:
                        return {}, "Conta não encontrada."
                    peixes = self._peixes_limpos(linha[0])
                    if agora - int(linha[1] or 0) < PEIXE_INTERVALO_MIN_S:
                        return peixes, "Calma, pescador: espera um pouco."
                    if sum(peixes.values()) >= PEIXE_TETO_MOCHILA:
                        return peixes, "Mochila cheia de peixe. Vende na peixaria."
                    peixes[especie] = peixes.get(especie, 0) + 1
                    cur.execute(
                        "UPDATE contas SET peixes = %s, "
                        "peixe_ultimo = %s WHERE id = %s",
                        (json.dumps(peixes), agora, uid))
                    return peixes, None
            linha = self.conn.execute(
                "SELECT peixes, peixe_ultimo FROM contas "
                "WHERE id = ?", (uid,)).fetchone()
            if not linha:
                return {}, "Conta não encontrada."
            peixes = self._peixes_limpos(linha[0])
            if agora - int(linha[1] or 0) < PEIXE_INTERVALO_MIN_S:
                return peixes, "Calma, pescador: espera um pouco."
            if sum(peixes.values()) >= PEIXE_TETO_MOCHILA:
                return peixes, "Mochila cheia de peixe. Vende na peixaria."
            peixes[especie] = peixes.get(especie, 0) + 1
            self.conn.execute(
                "UPDATE contas SET peixes = ?, peixe_ultimo = ? "
                "WHERE id = ?", (json.dumps(peixes), agora, uid))
            self.conn.commit()
            return peixes, None

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao registrar peixe: {type(e).__name__}: {e}", flush=True)
            return {}, "Pesca indisponível agora, tenta de novo já já."

    def vender_peixes(self, uid):
        """Vende TODOS os peixes na peixaria: soma os
        precos do servidor, zera a mochila e credita a
        carteira na mesma operacao (repetir nao duplica).
        Devolve (peixes, carteira, saldo, valor, erro)."""
        def op():
            if self.tipo == "postgres":
                with self.conn.cursor() as cur:
                    cur.execute(
                        "SELECT peixes, dinheiro, banco_saldo "
                        "FROM contas WHERE id = %s FOR UPDATE",
                        (uid,))
                    linha = cur.fetchone()
                    if not linha:
                        return {}, 0, 0, 0, "Conta não encontrada."
                    peixes = self._peixes_limpos(linha[0])
                    valor = sum(PRECOS_PEIXE[e] * q
                                for e, q in peixes.items())
                    if valor <= 0:
                        return peixes, int(linha[1] or 0), \
                            int(linha[2] or 0), 0, \
                            "Você não tem peixe pra vender."
                    cur.execute(
                        "UPDATE contas SET peixes = '{}', "
                        "dinheiro = dinheiro + %s WHERE id = %s "
                        "RETURNING dinheiro, banco_saldo",
                        (valor, uid))
                    nova = cur.fetchone()
                    return {}, int(nova[0]), int(nova[1]), valor, None
            linha = self.conn.execute(
                "SELECT peixes, dinheiro, banco_saldo "
                "FROM contas WHERE id = ?", (uid,)).fetchone()
            if not linha:
                return {}, 0, 0, 0, "Conta não encontrada."
            peixes = self._peixes_limpos(linha[0])
            valor = sum(PRECOS_PEIXE[e] * q
                        for e, q in peixes.items())
            if valor <= 0:
                return peixes, int(linha[1] or 0), \
                    int(linha[2] or 0), 0, \
                    "Você não tem peixe pra vender."
            self.conn.execute(
                "UPDATE contas SET peixes = '{}', "
                "dinheiro = dinheiro + ? WHERE id = ?",
                (valor, uid))
            self.conn.commit()
            nova = self.conn.execute(
                "SELECT dinheiro, banco_saldo FROM contas "
                "WHERE id = ?", (uid,)).fetchone()
            return {}, int(nova[0]), int(nova[1]), valor, None

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[banco] erro ao vender peixes: {type(e).__name__}: {e}", flush=True)
            return {}, None, None, 0, \
                "Peixaria indisponível agora, tenta de novo já já."

    # -- organizacoes / faccao Franca + Policia Civil ----------
    def _sql(self, sql, params=()):
        """SQL com ? nos dois bancos. Chamar dentro de _rodar."""
        if self.tipo == "postgres":
            with self.conn.cursor() as cur:
                cur.execute(sql.replace("?", "%s"), params)
                linhas = cur.fetchall() if cur.description else []
                return linhas, cur.rowcount
        cur = self.conn.execute(sql, params)
        linhas = cur.fetchall() if cur.description else []
        afetadas = cur.rowcount
        self.conn.commit()
        return linhas, afetadas

    @staticmethod
    def _cargo_topo_org(nome):
        # DP: General Federal. Franca: Lider.
        return "General Federal" if nome == "Polícia Civil" else "Líder"

    @staticmethod
    def _cargo_segundo_org(nome):
        # DP: adjuntos (braco direito/esquerdo do
        # General Federal). Franca: Sub-lider.
        return "Adjunto" if nome == "Polícia Civil" else "Sub-líder"

    @classmethod
    def _normalizar_cargo_org(cls, nome, cargo):
        c = str(cargo or "").strip()
        if nome == "Polícia Civil":
            return {"Líder": "General Federal",
                    "Sub-líder": "Adjunto"}.get(c, c)
        return {"General Federal": "Líder",
                "Adjunto": "Sub-líder"}.get(c, c)

    def _org_estado_sem_lock(self, nome, uid=None):
        linhas, _ = self._sql(
            "SELECT nome, tipo, saldo, aviso_lideres, anuncio, "
            "frequencia, uniforme, qg_x, qg_y, qg_z, "
            "craft_x, craft_y, craft_z, farm_x, farm_y, farm_z, "
            "farm_pontos, pontos FROM organizacoes WHERE nome = ?",
            (nome,))
        if not linhas:
            return None
        o = linhas[0]
        membros_linhas, _ = self._sql(
            "SELECT c.id, c.usuario, m.cargo, m.farm, m.horas_seg "
            "FROM organizacao_membros m "
            "JOIN contas c ON c.id = m.conta_id "
            "WHERE m.org_nome = ? ORDER BY "
            "CASE m.cargo WHEN 'General Federal' THEN 0 "
            "WHEN 'Líder' THEN 0 WHEN 'Adjunto' THEN 1 "
            "WHEN 'Sub-líder' THEN 1 ELSE 2 END, lower(c.usuario)",
            (nome,))
        membros = []
        meu_cargo = ""
        for mid, usuario, cargo, farm, horas in membros_linhas:
            cargo = self._normalizar_cargo_org(nome, cargo)
            if uid is not None and int(mid) == int(uid):
                meu_cargo = cargo
            membros.append({
                "id": int(mid), "usuario": str(usuario),
                "cargo": cargo, "farm": int(farm or 0),
                "horas_seg": int(horas or 0), "online": False})
        ranking_linhas, _ = self._sql(
            "SELECT o.nome, o.tipo, o.saldo, o.farm_pontos, o.pontos, "
            "COUNT(m.conta_id), COALESCE(SUM(m.horas_seg), 0), "
            "COALESCE(SUM(m.farm), 0) FROM organizacoes o "
            "LEFT JOIN organizacao_membros m ON m.org_nome = o.nome "
            "GROUP BY o.nome, o.tipo, o.saldo, o.farm_pontos, o.pontos")
        ranking = [{
            "nome": str(r[0]), "tipo": str(r[1]),
            "saldo": int(r[2] or 0), "farm": int(r[3] or 0),
            "pontos": int(r[4] or 0), "membros": int(r[5] or 0),
            "horas_seg": int(r[6] or 0),
            "farm_membros": int(r[7] or 0)} for r in ranking_linhas]
        return {
            "nome": str(o[0]), "tipo": str(o[1]),
            "saldo": int(o[2] or 0), "aviso_lideres": str(o[3] or ""),
            "anuncio": str(o[4] or ""),
            "frequencia": int(o[5] or 101),
            "uniforme": str(o[6] or "vermelho"),
            "locais": {
                "qg": [float(o[7]), float(o[8]), float(o[9])],
                "craft": [float(o[10]), float(o[11]), float(o[12])],
                "farm": [float(o[13]), float(o[14]), float(o[15])]},
            "farm": int(o[16] or 0), "pontos": int(o[17] or 0),
            "cargo": meu_cargo, "membros": membros,
            "ranking": ranking}

    def organizacao_do_usuario(self, uid):
        def op():
            linhas, _ = self._sql(
                "SELECT org_nome FROM organizacao_membros "
                "WHERE conta_id = ?", (uid,))
            if not linhas:
                return None
            return self._org_estado_sem_lock(str(linhas[0][0]), uid)
        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro ao buscar: {type(e).__name__}: {e}", flush=True)
            return None

    def acesso_delegacia(self, uid, piso, usuario=""):
        """Elevador da delegacia (09:34): piso 2 so lideres
        autorizados da Policia Civil; piso 3 so membros da
        Policia Civil. CEO Maria entra nos dois (topo da
        hierarquia). Devolve (ok,msg,cargo)."""
        try:
            piso = int(piso)
        except (TypeError, ValueError):
            return False, "Piso inválido.", ""
        if piso not in (2, 3):
            return False, "Piso inválido.", ""
        if str(usuario or "").strip().lower() == "maria":
            return True, "Acesso liberado, CEO.", "CEO"
        def op():
            linhas, _ = self._sql(
                "SELECT org_nome, cargo FROM organizacao_membros "
                "WHERE conta_id = ?", (uid,))
            if not linhas:
                return "", ""
            return str(linhas[0][0]), str(linhas[0][1] or "")
        try:
            org, cargo = self._rodar(op)
        except Exception as e:
            print(f"[delegacia] erro acesso: {type(e).__name__}: {e}",
                  flush=True)
            return False, "Não consegui conferir a permissão.", ""
        if org != "Polícia Civil":
            return False, ("Acesso restrito: só a Polícia Civil "
                           "usa esse piso."), cargo
        cargo = self._normalizar_cargo_org(org, cargo)
        if piso == 2 and cargo not in ("General Federal", "Adjunto"):
            return False, ("Acesso restrito: só o General "
                           "Federal e os adjuntos entram "
                           "na administração."), cargo
        return True, "Acesso liberado.", cargo

    def definir_lider_org(self, uid, dar, nome="França"):
        """ADM Maria: /darlider entra lider da Franca e
        /darliderpolicia lider da Policia Civil; os
        /tiralider correspondentes saem. Uma organizacao
        por conta. Devolve (estado,msg,erro)."""
        if nome not in ("França", "Polícia Civil"):
            return None, "", "Organização inválida."
        agora = int(time.time())
        topo = self._cargo_topo_org(nome)
        def op():
            if dar:
                linhas, _ = self._sql(
                    "SELECT org_nome, cargo FROM organizacao_membros "
                    "WHERE conta_id = ?", (uid,))
                if linhas and str(linhas[0][0]) == nome \
                        and self._normalizar_cargo_org(
                            nome, linhas[0][1]) == topo:
                    return (self._org_estado_sem_lock(nome, uid),
                            f"Você já é o {topo} da {nome}."
                            if nome == "Polícia Civil" else
                            f"Você já é líder da {nome}.", None)
                if linhas:
                    self._sql(
                        "UPDATE organizacao_membros SET org_nome = ?, "
                        "cargo = ? WHERE conta_id = ?", (nome, topo, uid))
                else:
                    self._sql(
                        "INSERT INTO organizacao_membros "
                        "(org_nome, conta_id, cargo, entrou_em) "
                        "VALUES (?, ?, ?, ?)", (nome, uid, topo, agora))
                return (self._org_estado_sem_lock(nome, uid),
                        f"Você agora é o {topo} da {nome}."
                        if nome == "Polícia Civil" else
                        f"Você agora é líder da {nome}.", None)
            linhas, _ = self._sql(
                "SELECT org_nome, cargo FROM organizacao_membros "
                "WHERE conta_id = ?", (uid,))
            if not linhas or str(linhas[0][0]) != nome \
                    or self._normalizar_cargo_org(
                        nome, linhas[0][1]) != topo:
                return None, "", (f"Você não é o {topo} da {nome}."
                                  if nome == "Polícia Civil" else
                                  f"Você não é líder da {nome}.")
            self._sql("DELETE FROM organizacao_membros WHERE conta_id = ?",
                      (uid,))
            return None, (f"Cargo de {topo} da {nome} removido."
                          if nome == "Polícia Civil" else
                          f"Liderança da {nome} removida."), None
        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro lider: {type(e).__name__}: {e}", flush=True)
            return None, "", "Organização indisponível agora."

    def definir_lider_franca(self, uid, dar):
        return self.definir_lider_org(uid, dar, "França")

    def convidar_lider(self, de_usuario, nome_org, alvo_nome):
        """Painel /darlider (17:47): ADM convida jogador p/
        lider; nada muda ate ele ACEITAR. Devolve
        (convite|None, alvo_id, alvo_usuario, erro|None)."""
        if nome_org not in ("França", "Polícia Civil"):
            return None, 0, "", "Organização inválida."
        alvo_nome = str(alvo_nome or "").strip()[:24]
        if len(alvo_nome) < 3:
            return None, 0, "", "Escreve o nome da conta do jogador."
        agora = int(time.time())

        def op():
            alvo, _ = self._sql(
                "SELECT id, usuario FROM contas "
                "WHERE lower(usuario) = lower(?)", (alvo_nome,))
            if not alvo:
                return None, 0, "", "Conta não encontrada."
            alvo_id, alvo_usuario = int(alvo[0][0]), str(alvo[0][1])
            atual, _ = self._sql(
                "SELECT org_nome, cargo FROM organizacao_membros "
                "WHERE conta_id = ?", (alvo_id,))
            if atual and str(atual[0][0]) == nome_org \
                    and self._normalizar_cargo_org(
                        nome_org, atual[0][1]) == \
                    self._cargo_topo_org(nome_org):
                return None, alvo_id, alvo_usuario, (
                    f"{alvo_usuario} já é o "
                    f"{self._cargo_topo_org(nome_org)} da {nome_org}."
                    if nome_org == "Polícia Civil" else
                    f"{alvo_usuario} já é líder da {nome_org}.")
            self._sql(
                "DELETE FROM organizacao_convites_lider "
                "WHERE conta_id = ?", (alvo_id,))
            self._sql(
                "INSERT INTO organizacao_convites_lider "
                "(org_nome, conta_id, de_usuario, criado_em, "
                "expira_em) VALUES (?, ?, ?, ?, ?)",
                (nome_org, alvo_id, str(de_usuario)[:24],
                 agora, agora + 600))
            convite = {"organizacao": nome_org,
                       "de": str(de_usuario)[:24],
                       "expira_em": agora + 600}
            return convite, alvo_id, alvo_usuario, None

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro convite lider: {type(e).__name__}: {e}",
                  flush=True)
            return None, 0, "", "Organização indisponível agora."

    def tirar_lider(self, nome_org, alvo_nome):
        """Painel /tiralider (18:04): ADM escolhe a
        organizacao/corporacao e o nome de quem sai da
        lideranca. Sem aceite: confere que ele e lider
        daquela organizacao, remove na hora (volta a nao
        pertencer) e cancela convite pendente dele.
        Devolve (alvo_id, alvo_usuario, erro|None)."""
        if nome_org not in ("França", "Polícia Civil"):
            return 0, "", "Organização inválida."
        alvo_nome = str(alvo_nome or "").strip()[:24]
        if len(alvo_nome) < 3:
            return 0, "", "Escreve o nome da conta do jogador."

        def op():
            alvo, _ = self._sql(
                "SELECT id, usuario FROM contas "
                "WHERE lower(usuario) = lower(?)", (alvo_nome,))
            if not alvo:
                return 0, "", "Conta não encontrada."
            alvo_id, alvo_usuario = int(alvo[0][0]), str(alvo[0][1])
            atual, _ = self._sql(
                "SELECT org_nome, cargo FROM organizacao_membros "
                "WHERE conta_id = ?", (alvo_id,))
            if not atual or str(atual[0][0]) != nome_org \
                    or self._normalizar_cargo_org(
                        nome_org, atual[0][1]) != \
                    self._cargo_topo_org(nome_org):
                return alvo_id, alvo_usuario, (
                    f"{alvo_usuario} não é o "
                    f"{self._cargo_topo_org(nome_org)} da {nome_org}."
                    if nome_org == "Polícia Civil" else
                    f"{alvo_usuario} não é líder da {nome_org}.")
            self._sql(
                "DELETE FROM organizacao_membros "
                "WHERE conta_id = ?", (alvo_id,))
            self._sql(
                "DELETE FROM organizacao_convites_lider "
                "WHERE conta_id = ?", (alvo_id,))
            return alvo_id, alvo_usuario, None

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro tirar lider: {type(e).__name__}: {e}",
                  flush=True)
            return 0, "", "Organização indisponível agora."

    def convite_lider_do_usuario(self, uid):
        """Convite pendente (login): expirado some."""
        agora = int(time.time())

        def op():
            linhas, _ = self._sql(
                "SELECT org_nome, de_usuario, expira_em FROM "
                "organizacao_convites_lider WHERE conta_id = ?",
                (uid,))
            if not linhas:
                return None
            if int(linhas[0][2] or 0) < agora:
                self._sql(
                    "DELETE FROM organizacao_convites_lider "
                    "WHERE conta_id = ?", (uid,))
                return None
            return {"organizacao": str(linhas[0][0]),
                    "de": str(linhas[0][1] or "ADM"),
                    "expira_em": int(linhas[0][2] or 0)}

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro buscar convite: {type(e).__name__}: {e}",
                  flush=True)
            return None

    def responder_convite_lider(self, uid, aceitou):
        """Aceitar vira lider (lider antigo vira Membro);
        recusar nao muda nada. Devolve
        (estado|None, msg, erro|None, org_nome, de_usuario)."""
        agora = int(time.time())

        def op():
            linhas, _ = self._sql(
                "SELECT org_nome, de_usuario, expira_em FROM "
                "organizacao_convites_lider WHERE conta_id = ?",
                (uid,))
            if not linhas:
                return None, "", "Nenhum convite esperando.", "", ""
            nome_org = str(linhas[0][0])
            de_usuario = str(linhas[0][1] or "")
            expirado = int(linhas[0][2] or 0) < agora
            self._sql(
                "DELETE FROM organizacao_convites_lider "
                "WHERE conta_id = ?", (uid,))
            if expirado:
                return None, "", (
                    "Esse convite expirou. Pede outro pro ADM."
                ), nome_org, de_usuario
            if not aceitou:
                estado = None
                atual, _ = self._sql(
                    "SELECT org_nome FROM organizacao_membros "
                    "WHERE conta_id = ?", (uid,))
                if atual:
                    estado = self._org_estado_sem_lock(
                        str(atual[0][0]), uid)
                return estado, (
                    f"Você recusou ser o "
                    f"{self._cargo_topo_org(nome_org)} da {nome_org}."
                    if nome_org == "Polícia Civil" else
                    f"Você recusou ser líder da {nome_org}."
                ), None, nome_org, de_usuario
            # Um topo por organizacao: o antigo vira Membro
            # (na DP, um so General Federal).
            topo = self._cargo_topo_org(nome_org)
            self._sql(
                "UPDATE organizacao_membros SET cargo = 'Membro' "
                "WHERE org_nome = ? AND cargo IN (?, 'Líder') "
                "AND conta_id <> ?", (nome_org, topo, uid))
            atual, _ = self._sql(
                "SELECT org_nome FROM organizacao_membros "
                "WHERE conta_id = ?", (uid,))
            if atual:
                self._sql(
                    "UPDATE organizacao_membros SET org_nome = ?, "
                    "cargo = ? WHERE conta_id = ?",
                    (nome_org, topo, uid))
            else:
                self._sql(
                    "INSERT INTO organizacao_membros "
                    "(org_nome, conta_id, cargo, entrou_em) "
                    "VALUES (?, ?, ?, ?)",
                    (nome_org, uid, topo, agora))
            return (self._org_estado_sem_lock(nome_org, uid),
                    f"Você agora é o {topo} da {nome_org}."
                    if nome_org == "Polícia Civil" else
                    f"Você agora é líder da {nome_org}.",
                    None, nome_org, de_usuario)

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro responder convite: "
                  f"{type(e).__name__}: {e}", flush=True)
            return None, "", "Organização indisponível agora.", "", ""

    def registrar_horas_organizacao(self, uid, segundos):
        segundos = max(0, min(86400, int(segundos or 0)))
        if segundos <= 0:
            return
        try:
            self._rodar(lambda: self._sql(
                "UPDATE organizacao_membros SET horas_seg = horas_seg + ? "
                "WHERE conta_id = ?", (segundos, uid)))
        except Exception as e:
            print(f"[org] erro horas: {type(e).__name__}: {e}", flush=True)

    def organizacao_acao(self, uid, acao, dados, pos=None):
        """Todas as opcoes do painel. Devolve
        (estado|None, mensagem, erro|None, extras)."""
        dados = dados if isinstance(dados, dict) else {}
        acao = str(acao or "").strip()[:40]
        agora = int(time.time())

        def op():
            linhas, _ = self._sql(
                "SELECT org_nome, cargo FROM organizacao_membros "
                "WHERE conta_id = ?", (uid,))
            if not linhas:
                return None, "", "Você não pertence a uma organização.", {}
            nome = str(linhas[0][0])
            cargo = self._normalizar_cargo_org(nome, linhas[0][1])
            topo = self._cargo_topo_org(nome)
            segundo = self._cargo_segundo_org(nome)
            lider = cargo == topo
            sublider = cargo in (topo, segundo)
            rotulo_topo = ("o General Federal"
                           if nome == "Polícia Civil" else "o líder")

            def estado():
                return self._org_estado_sem_lock(nome, uid)

            if acao in ("aviso_lideres", "anuncio"):
                if not lider:
                    return estado(), "", f"Só {rotulo_topo} edita isso.", {}
                texto = str(dados.get("texto", "")).strip()[:180]
                coluna = "aviso_lideres" if acao == "aviso_lideres" else "anuncio"
                self._sql(
                    f"UPDATE organizacoes SET {coluna} = ? WHERE nome = ?",
                    (texto, nome))
                return estado(), ("Aviso dos líderes salvo."
                                  if acao == "aviso_lideres"
                                  else "Anúncio salvo."), None, {}
            if acao == "frequencia":
                if not lider:
                    return estado(), "", f"Só {rotulo_topo} muda a frequência.", {}
                try:
                    freq = int(dados.get("frequencia", 0))
                except (TypeError, ValueError):
                    freq = 0
                if freq < 1 or freq > 999:
                    return estado(), "", "Frequência de 1 a 999.", {}
                self._sql(
                    "UPDATE organizacoes SET frequencia = ? WHERE nome = ?",
                    (freq, nome))
                return estado(), f"Frequência da {nome}: {freq}.", None, {}
            if acao == "uniforme":
                if not lider:
                    return estado(), "", f"Só {rotulo_topo} escolhe o uniforme.", {}
                uniforme = str(dados.get("uniforme", "")).strip().lower()
                if uniforme not in ("vermelho", "preto", "branco"):
                    return estado(), "", "Uniforme inválido.", {}
                self._sql(
                    "UPDATE organizacoes SET uniforme = ? WHERE nome = ?",
                    (uniforme, nome))
                return estado(), f"Uniforme {uniforme} definido.", None, {}
            if acao == "localizacao":
                if not lider:
                    return estado(), "", f"Só {rotulo_topo} muda a localização.", {}
                local = str(dados.get("local", "")).strip().lower()
                if local not in ("qg", "craft", "farm"):
                    return estado(), "", "Local inválido.", {}
                try:
                    x = float(dados.get("x", 0)); y = float(dados.get("y", 0))
                    z = float(dados.get("z", 0))
                except (TypeError, ValueError):
                    return estado(), "", "Posição inválida.", {}
                if not (-2400 <= x <= 2400 and -2400 <= z <= 2400
                        and -10 <= y <= 200):
                    return estado(), "", "Posição fora do mapa.", {}
                self._sql(
                    f"UPDATE organizacoes SET {local}_x = ?, {local}_y = ?, "
                    f"{local}_z = ? WHERE nome = ?", (x, y, z, nome))
                rotulo = {"qg": "QG", "craft": "Craft", "farm": "Farm"}[local]
                return estado(), f"Localização do {rotulo} salva aqui.", None, {}
            if acao in ("cofre_depositar", "cofre_sacar"):
                depositar = acao == "cofre_depositar"
                if not depositar and not lider:
                    return estado(), "", f"Só {rotulo_topo} saca do cofre.", {}
                origem = str(dados.get("origem", "carteira")).strip().lower()
                colunas = {"carteira": "dinheiro", "banco": "banco_saldo",
                           "sujo": "dinheiro_sujo"}
                if origem not in colunas:
                    return estado(), "", "Origem inválida.", {}
                coluna = colunas[origem]
                bruto = dados.get("valor")
                valor = bruto if isinstance(bruto, int) \
                    and not isinstance(bruto, bool) else 0
                if valor <= 0 or valor > 100000000:
                    return estado(), "", "Valor inválido.", {}
                if depositar:
                    _, afetadas = self._sql(
                        f"UPDATE contas SET {coluna} = {coluna} - ? "
                        f"WHERE id = ? AND {coluna} >= ?", (valor, uid, valor))
                    if afetadas == 0:
                        return estado(), "", "Saldo insuficiente.", {}
                    self._sql(
                        "UPDATE organizacoes SET saldo = saldo + ? "
                        "WHERE nome = ?", (valor, nome))
                    msg = f"Depositou R$ {valor} no cofre da {nome}."
                else:
                    _, afetadas = self._sql(
                        "UPDATE organizacoes SET saldo = saldo - ? "
                        "WHERE nome = ? AND saldo >= ?", (valor, nome, valor))
                    if afetadas == 0:
                        return estado(), "", "Cofre sem esse valor.", {}
                    self._sql(
                        f"UPDATE contas SET {coluna} = {coluna} + ? "
                        "WHERE id = ?", (valor, uid))
                    msg = f"Sacou R$ {valor} do cofre da {nome}."
                carteira, saldo_banco = self._sql(
                    "SELECT dinheiro, banco_saldo FROM contas WHERE id = ?",
                    (uid,))[0][0]
                sujo = self._sql(
                    "SELECT dinheiro_sujo FROM contas WHERE id = ?",
                    (uid,))[0][0][0]
                return estado(), msg, None, {
                    "dinheiro": int(carteira or 0),
                    "banco_saldo": int(saldo_banco or 0),
                    "dinheiro_sujo": int(sujo or 0)}
            if acao == "convidar":
                if not sublider:
                    return estado(), "", (
                        "Só o General Federal/adjuntos convida."
                        if nome == "Polícia Civil" else
                        "Só líder/sub-líder convida."), {}
                alvo_nome = str(dados.get("usuario", "")).strip()[:24]
                alvo, _ = self._sql(
                    "SELECT id, usuario FROM contas "
                    "WHERE lower(usuario) = lower(?)", (alvo_nome,))
                if not alvo:
                    return estado(), "", "Conta não encontrada.", {}
                alvo_id = int(alvo[0][0])
                existe, _ = self._sql(
                    "SELECT org_nome FROM organizacao_membros "
                    "WHERE conta_id = ?", (alvo_id,))
                if existe:
                    return estado(), "", (
                        f"{alvo[0][1]} já pertence a {existe[0][0]}."), {}
                total = self._sql(
                    "SELECT COUNT(*) FROM organizacao_membros "
                    "WHERE org_nome = ?", (nome,))[0][0][0]
                if int(total or 0) >= 50:
                    return estado(), "", "Organização cheia (50).", {}
                self._sql(
                    "INSERT INTO organizacao_membros "
                    "(org_nome, conta_id, cargo, entrou_em) "
                    "VALUES (?, ?, 'Membro', ?)", (nome, alvo_id, agora))
                return estado(), f"{alvo[0][1]} entrou na {nome}.", None, {}
            if acao in ("promover", "rebaixar", "remover"):
                if not lider:
                    return estado(), "", f"Só {rotulo_topo} mexe nos cargos.", {}
                alvo_nome = str(dados.get("usuario", "")).strip()[:24]
                alvo, _ = self._sql(
                    "SELECT c.id, c.usuario, m.cargo FROM contas c "
                    "JOIN organizacao_membros m ON m.conta_id = c.id "
                    "WHERE m.org_nome = ? AND lower(c.usuario) = lower(?)",
                    (nome, alvo_nome))
                if not alvo:
                    return estado(), "", "Membro não encontrado.", {}
                alvo_id, alvo_usuario, alvo_cargo = (
                    int(alvo[0][0]), str(alvo[0][1]), str(alvo[0][2]))
                if alvo_id == int(uid):
                    return estado(), "", (
                        "Use /tiralider para sair do cargo de "
                        "General Federal."
                        if nome == "Polícia Civil" else
                        "Use /tiralider para sair da liderança."), {}
                if acao == "remover":
                    self._sql(
                        "DELETE FROM organizacao_membros WHERE conta_id = ?",
                        (alvo_id,))
                    return estado(), f"{alvo_usuario} saiu da {nome}.", None, {}
                # DP: Membro -> Adjunto e para (General
                # Federal e um so, dado pelo CEO no
                # /darlider). Rebaixar General -> Adjunto.
                alvo_cargo = self._normalizar_cargo_org(
                    nome, alvo_cargo)
                if nome == "Polícia Civil":
                    ordem = ["Membro", "Adjunto", "General Federal"]
                    indice = ordem.index(alvo_cargo) \
                        if alvo_cargo in ordem else 0
                    if acao == "promover" and indice >= 1:
                        return estado(), "", (
                            "Adjunto já é o braço do General "
                            "Federal. General só pelo CEO "
                            "no /darlider."), {}
                else:
                    ordem = ["Membro", "Sub-líder", "Líder"]
                    indice = ordem.index(alvo_cargo) \
                        if alvo_cargo in ordem else 0
                indice += 1 if acao == "promover" else -1
                if indice < 0 or indice >= len(ordem):
                    return estado(), "", "Cargo já está no limite.", {}
                novo_cargo = ordem[indice]
                self._sql(
                    "UPDATE organizacao_membros SET cargo = ? "
                    "WHERE conta_id = ?", (novo_cargo, alvo_id))
                return estado(), f"{alvo_usuario} agora é {novo_cargo}.", None, {}
            if acao == "sair":
                self._sql("DELETE FROM organizacao_membros WHERE conta_id = ?",
                          (uid,))
                return None, f"Você saiu da {nome}.", None, {}
            if acao == "farm_coletar":
                org = estado()
                local = org["locais"]["farm"]
                if pos is None or math.hypot(
                        float(pos[0]) - local[0],
                        float(pos[2]) - local[2]) > 100.0:
                    return org, "", "Vai até o Farm para coletar.", {}
                _, afetadas = self._sql(
                    "UPDATE organizacao_membros SET farm = farm + 10, "
                    "farm_ultimo = ? WHERE conta_id = ? AND farm_ultimo <= ?",
                    (agora, uid, agora - 300))
                if afetadas == 0:
                    return org, "", "Farm em espera. Volta em 5 minutos.", {}
                self._sql(
                    "UPDATE organizacoes SET farm_pontos = farm_pontos + 10, "
                    "pontos = pontos + 10 WHERE nome = ?", (nome,))
                return estado(), "+10 de farm para a " + nome + ".", None, {}
            if acao == "atualizar":
                return estado(), "", None, {}
            return estado(), "", "Opção desconhecida.", {}

        try:
            return self._rodar(op)
        except Exception as e:
            print(f"[org] erro acao {acao}: {type(e).__name__}: {e}", flush=True)
            return None, "", "Organização indisponível agora.", {}


banco = BancoContas()
jogadores = {}  # websocket -> {"id": int, "usuario": str, "visual": dict|None}
grade = {}  # (celula_x, celula_z) -> set de websocket (Interest Mgmt)
# Arena PvP: salas em memoria (somem se o servidor reiniciar).
salas_arena = {}
_proxima_sala = [1]
ARMAS_ARENA = {"ak47", "ak_dourada", "g36c", "pistola"}
CLIPES_ROLL = {"roll_fwd", "roll_fwd_r", "roll_r", "roll_back_r",
               "roll_back", "roll_back_l", "roll_l", "roll_fwd_l"}
CLIPES_MURRO = {"punch", "punch_heavy"}
CLIPES_VIRADA = {"idle_turn_l_-90", "idle_turn_r_90",
                 "idle_turn_l_-180", "idle_turn_r_180"}
ACOES = {"tiro", "rolar", "murro", "recarregar", "virada", "pular"}

# Telao da praca (Amado 2026-12-19): um video por vez pra
# cidade toda. So ID + titulo + horario de inicio viajam;
# cada celular toca o mesmo ponto. Busca sem chave na pagina
# publica do YouTube; se YOUTUBE_API_KEY existir no ambiente
# do Railway, usa a API oficial (chave nunca no APK/chat).
telao_atual = None  # {"video_id","titulo","inicio"}
_telao_cache_busca = {}  # consulta -> (quando, itens)
_RE_VIDEO_ID = re.compile(r"^[A-Za-z0-9_-]{11}$")


def _duracao_iso8601(texto):
    m = re.match(r"PT(?:(\d+)H)?(?:(\d+)M)?(?:(\d+)S)?", texto or "")
    if not m:
        return 0
    h, mi, seg = (int(x or 0) for x in m.groups())
    return h * 3600 + mi * 60 + seg


def _buscar_youtube_sem_chave(consulta):
    """Busca na pagina publica de resultados do YouTube
    (ytInitialData), sem chave de API. Retorna itens ou []."""
    params = urllib.parse.urlencode(
        {"search_query": consulta, "hl": "pt-BR", "gl": "BR"})
    req = urllib.request.Request(
        "https://www.youtube.com/results?" + params,
        headers={
            "User-Agent": ("Mozilla/5.0 (X11; Linux x86_64) "
                           "AppleWebKit/537.36 Chrome/120 Safari/537.36"),
            "Accept-Language": "pt-BR,pt;q=0.9",
            "Cookie": "CONSENT=YES+1"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        html = resp.read().decode("utf-8", "ignore")
    m = re.search(r"var ytInitialData = (\{.*?\});</script>",
                  html, re.S)
    if not m:
        return []
    dados = json.loads(m.group(1))
    itens, vistos = [], set()

    def andar(o):
        # Coleta 20 candidatos: os que o dono nao deixa
        # tocar fora do YouTube sao filtrados abaixo e
        # ainda sobram 10 que tocam no telao.
        if len(itens) >= 20:
            return
        if isinstance(o, dict):
            vr = o.get("videoRenderer")
            if isinstance(vr, dict):
                vid = vr.get("videoId", "")
                if _RE_VIDEO_ID.match(vid or "") and vid not in vistos:
                    vistos.add(vid)
                    titulo = "".join(
                        r.get("text", "") for r in
                        (vr.get("title") or {}).get("runs", []))
                    canal = "".join(
                        r.get("text", "") for r in
                        (vr.get("ownerText") or {}).get("runs", []))
                    dur_txt = (vr.get("lengthText") or {}).get(
                        "simpleText", "")
                    seg = 0
                    for parte in str(dur_txt).split(":"):
                        if parte.isdigit():
                            seg = seg * 60 + int(parte)
                    itens.append({"id": vid,
                                  "titulo": titulo[:120] or "Video",
                                  "canal": canal[:60],
                                  "duracao": seg})
            for v in o.values():
                andar(v)
        elif isinstance(o, list):
            for v in o:
                andar(v)

    andar(dados)
    # Filtra video que nao toca incorporado (Amado
    # 2026-12-23 17:41: "tem hora que eu coloco a musica
    # e nao funciona"): a busca sem chave trazia video
    # com incorporacao desligada pelo dono e o telao
    # ficava na tela de erro muda. O oEmbed do YouTube
    # responde 200 so pra video incorporavel; 401/403/
    # 404 = bloqueado/privado/removido. Falha de rede
    # na checagem nao derruba o item (inconclusivo fica).
    def pode_tocar(item):
        url = ("https://www.youtube.com/oembed?format=json&url="
               + urllib.parse.quote(
                   "https://www.youtube.com/watch?v=" + item["id"],
                   safe=""))
        req = urllib.request.Request(
            url, headers={"User-Agent": "Mozilla/5.0"})
        try:
            with urllib.request.urlopen(req, timeout=6) as resp:
                return resp.status == 200
        except urllib.error.HTTPError as e:
            return e.code not in (401, 403, 404)
        except Exception:
            return True

    if itens:
        with ThreadPoolExecutor(max_workers=8) as pool:
            liberados = list(pool.map(pode_tocar, itens))
        filtrados = [i for i, ok in zip(itens, liberados) if ok]
        # Se a checagem derrubou tudo (oEmbed fora do ar
        # respondendo erro pra todos), mantem a lista
        # original em vez de deixar a busca vazia.
        if filtrados:
            itens = filtrados
    return itens[:10]


def _buscar_youtube(consulta):
    """Retorna (itens, erro). Roda em thread (urllib sincrono).
    Sem chave: busca na pagina publica do YouTube. Com
    YOUTUBE_API_KEY no ambiente, usa a API oficial."""
    cache = _telao_cache_busca.get(consulta.lower())
    if cache and time.time() - cache[0] < 600:
        return cache[1], None
    chave = os.environ.get("YOUTUBE_API_KEY", "").strip()
    try:
        if not chave:
            itens = _buscar_youtube_sem_chave(consulta)
            if not itens:
                return None, "Nao achei nada. Tenta outro nome."
            _telao_cache_busca[consulta.lower()] = (time.time(), itens)
            return itens, None
        params = urllib.parse.urlencode({
            "part": "snippet", "type": "video", "maxResults": 10,
            "q": consulta, "key": chave, "safeSearch": "moderate",
            "videoEmbeddable": "true", "relevanceLanguage": "pt"})
        url = "https://www.googleapis.com/youtube/v3/search?" + params
        with urllib.request.urlopen(url, timeout=12) as resp:
            dados = json.loads(resp.read().decode("utf-8"))
        itens = []
        ids = []
        for item in dados.get("items", []):
            vid = (item.get("id") or {}).get("videoId", "")
            snip = item.get("snippet") or {}
            if not _RE_VIDEO_ID.match(vid):
                continue
            ids.append(vid)
            itens.append({"id": vid,
                          "titulo": str(snip.get("title", "Video"))[:120],
                          "canal": str(snip.get("channelTitle", ""))[:60],
                          "duracao": 0})
        if ids:
            params2 = urllib.parse.urlencode({
                "part": "contentDetails", "id": ",".join(ids),
                "key": chave})
            url2 = ("https://www.googleapis.com/youtube/v3/videos?"
                    + params2)
            with urllib.request.urlopen(url2, timeout=12) as resp:
                detalhes = json.loads(resp.read().decode("utf-8"))
            duracoes = {d.get("id"): _duracao_iso8601(
                (d.get("contentDetails") or {}).get("duration", ""))
                for d in detalhes.get("items", [])}
            for item in itens:
                item["duracao"] = duracoes.get(item["id"], 0)
    except Exception:
        # API oficial falhou: tenta a busca sem chave.
        try:
            itens = _buscar_youtube_sem_chave(consulta)
            if itens:
                _telao_cache_busca[consulta.lower()] = (time.time(), itens)
                return itens, None
        except Exception:
            pass
        return None, "Nao consegui procurar agora. Tenta de novo."
    _telao_cache_busca[consulta.lower()] = (time.time(), itens)
    return itens, None


def _sala_publica(sala):
    return {"id": sala["id"], "nome": sala["nome"], "modo": sala["modo"],
            "tipo": sala.get("tipo", "time"),
            "tempo": sala["tempo"], "partidas": sala["partidas"],
            "arma": sala["arma"], "mapa": sala.get("mapa", "arena1"),
            "tem_senha": bool(sala["senha"]),
            "jogadores": len(sala["membros"]), "capacidade": sala["modo"] * 2,
            "placar_a": sala["placar_a"], "placar_b": sala["placar_b"]}


async def _mandar_salas(ws=None):
    msg = {"tipo": "arena_salas",
           "salas": [_sala_publica(x) for x in salas_arena.values()]}
    if ws is not None:
        await ws.send(json.dumps(msg))
    else:
        await espalhar(msg)


async def _sair_arena(ws, eu, avisar=True):
    sid = eu.get("arena_id")
    if not sid:
        return
    eu["arena_id"] = None
    sala = salas_arena.get(sid)
    if sala:
        sala["membros"].pop(ws, None)
        for outro in list(sala["membros"]):
            try:
                await outro.send(json.dumps(
                    {"tipo": "arena_saiu_jogador", "id": eu["id"]}))
            except Exception:
                pass
        if not sala["membros"]:
            salas_arena.pop(sid, None)
        elif sala.get("tipo") == "ffa":
            # Cada um por si: sobrou um so jogando, ele
            # vence; aguardando continua esperando gente.
            if sala.get("estado") == "jogando" \
                    and len(sala["membros"]) < 2:
                vid, vnome = _vencedor_ffa(sala)
                await _fim_arena(sala, "", vid, vnome)
        elif sala.get("estado") == "jogando":
            # Um time ficou sem ninguem: partida acaba.
            if _membros_time(sala, "A") == 0:
                await _fim_arena(sala, "B")
            elif _membros_time(sala, "B") == 0:
                await _fim_arena(sala, "A")
    if avisar:
        await _mandar_salas()


def _placar_ffa(sala):
    # Placar individual do cada um por si (Amado
    # 2026-12-26 02:30): nome, abates e mortes de cada
    # um, ordenado por abates (desempate: menos mortes).
    linhas = [{"id": jogadores[w]["id"], "nome": i.get("nome", "Jogador"),
               "abates": i.get("abates", 0), "mortes": i.get("mortes", 0)}
              for w, i in sala["membros"].items() if w in jogadores]
    linhas.sort(key=lambda x: (-x["abates"], x["mortes"]))
    return linhas


def _vencedor_ffa(sala):
    # (id, nome) de quem lidera o cada um por si.
    linhas = _placar_ffa(sala)
    if not linhas:
        return 0, ""
    return linhas[0]["id"], linhas[0]["nome"]


async def _fim_arena(sala, vencedor, vencedor_id=0, vencedor_nome=""):
    for ws in list(sala["membros"]):
        j = jogadores.get(ws)
        if j:
            j["arena_id"] = None
        try:
            await ws.send(json.dumps({
                "tipo": "arena_fim", "vencedor": vencedor,
                "tipo_partida": sala.get("tipo", "time"),
                "vencedor_id": vencedor_id,
                "vencedor_nome": vencedor_nome,
                "placar": _placar_ffa(sala)
                if sala.get("tipo") == "ffa" else [],
                "placar_a": sala["placar_a"], "placar_b": sala["placar_b"]}))
        except Exception:
            pass
    salas_arena.pop(sala["id"], None)
    await _mandar_salas()


async def _avisar_sala(sala, msg):
    for membro in list(sala["membros"]):
        try:
            await membro.send(json.dumps(msg))
        except Exception:
            pass


def _vivos_time(sala, time_jogador):
    return sum(1 for info in sala["membros"].values()
               if info["time"] == time_jogador and info.get("vivo", True))


def _membros_time(sala, time_jogador):
    return sum(1 for info in sala["membros"].values()
               if info["time"] == time_jogador)


async def _round_acabou(sala, vencedor_round):
    # Rounds (Amado 15:56): placar = rounds vencidos; 5/8/10
    # vitorias fecha a partida. Round novo: todos voltam pro
    # spawn do seu lado CONGELADOS por 10 s (contagem), depois
    # libera. Vale 1x1 e equipe (wipe do time = round).
    if vencedor_round == "A":
        sala["placar_a"] += 1
    else:
        sala["placar_b"] += 1
    if max(sala["placar_a"], sala["placar_b"]) >= sala["partidas"]:
        await _fim_arena(sala, vencedor_round)
        return
    sala["estado"] = "contagem"
    sala["round"] += 1
    sala["contagem_fim"] = time.time() + 10
    for ws_m, info in sala["membros"].items():
        info["vivo"] = True
        j = jogadores.get(ws_m)
        if j:
            j["arena_hp"] = 100
    await _avisar_sala(sala, {
        "tipo": "arena_round", "round": sala["round"],
        "vencedor_round": vencedor_round,
        "placar_a": sala["placar_a"], "placar_b": sala["placar_b"],
        "contagem": 10})
    asyncio.create_task(_liberar_round(sala["id"], sala["round"]))


async def _liberar_round(sid, round_num):
    await asyncio.sleep(10)
    sala = salas_arena.get(sid)
    if not sala or sala.get("round") != round_num \
            or sala.get("estado") != "contagem":
        return
    if time.time() >= sala["fim"]:
        if sala.get("tipo") == "ffa":
            vid, vnome = _vencedor_ffa(sala)
            await _fim_arena(sala, "", vid, vnome)
        else:
            vencedor = "A" if sala["placar_a"] >= sala["placar_b"] else "B"
            await _fim_arena(sala, vencedor)
        return
    sala["estado"] = "jogando"
    await _avisar_sala(sala, {"tipo": "arena_round_inicio",
                              "round": round_num})


async def _renascer_ffa(sid, ws_alvo):
    # Cada um por si: morreu, renasce na arena em 3 s
    # (vida cheia; o cliente teleporta pro ponto longe).
    await asyncio.sleep(3)
    sala = salas_arena.get(sid)
    if not sala or sala.get("tipo") != "ffa":
        return
    info = sala["membros"].get(ws_alvo)
    j = jogadores.get(ws_alvo)
    if info is None or j is None or info.get("vivo", True):
        return
    if sala.get("estado") not in ("jogando", "contagem"):
        return
    info["vivo"] = True
    j["arena_hp"] = 100
    await _avisar_sala(sala, {"tipo": "arena_renasceu", "id": j["id"]})


async def _fim_por_tempo_ffa(sid):
    # Cada um por si fecha no tempo pra todo mundo junto:
    # vence quem tem mais abates.
    sala = salas_arena.get(sid)
    if not sala:
        return
    await asyncio.sleep(max(0.0, sala["fim"] - time.time()))
    sala = salas_arena.get(sid)
    if not sala or sala.get("tipo") != "ffa" or not sala["membros"]:
        return
    vid, vnome = _vencedor_ffa(sala)
    await _fim_arena(sala, "", vid, vnome)


# Chaves de aparencia aceitas (as mesmas vars personagem_* do
# Configuracoes do jogo). Valor sempre texto curto; tatuagens sao
# sub-dicionarios regiao -> arte, tambem so texto curto.
CHAVES_VISUAL = {
    "genero", "pele", "cabelo", "cor_cabelo", "topo", "baixo", "calcado",
    "mascara", "cordao", "batom", "sombra",
    "masc_topo", "masc_baixo", "masc_calcado", "masc_cabelo", "masc_mascara",
    "skin_vip",
}
CHAVES_VISUAL_DICT = {"tatuagens_fem", "tatuagens_masc"}


def _texto_curto(v, limite=40):
    return str(v)[:limite] if isinstance(v, str) else None


def sanitizar_visual(bruto):
    if not isinstance(bruto, dict):
        return None
    limpo = {}
    for chave in CHAVES_VISUAL:
        # cordao carrega base+mochila+suporte_arma_rgb_*
        # (ate 50 letras): com o limite de 40 o token do
        # suporte chegava cortado e o outro jogador nao
        # via o suporte (Amado 2026-12-24 16:48).
        v = _texto_curto(bruto.get(chave),
                         80 if chave == "cordao" else 40)
        if v:
            limpo[chave] = v
    for chave in CHAVES_VISUAL_DICT:
        sub = bruto.get(chave)
        if isinstance(sub, dict):
            limpo[chave] = {}
            for k, bruto_v in list(sub.items())[:12]:
                v = _texto_curto(bruto_v)
                if v is not None:
                    limpo[chave][str(k)[:30]] = v
    return limpo or None


def _num(m, chave, limite=10000.0):
    try:
        v = float(m.get(chave, 0))
    except (TypeError, ValueError):
        return 0.0
    if v != v or v in (float("inf"), float("-inf")):
        return 0.0
    return max(-limite, min(limite, v))


def _resposta_health():
    corpo = json.dumps(
        {"ok": True, "servico": "bela-city-servidor", "online": len(jogadores)}
    ).encode()
    if Response is not None:
        return Response(
            200,
            "OK",
            Headers(
                [
                    ("Content-Type", "application/json"),
                    ("Content-Length", str(len(corpo))),
                    ("Cache-Control", "no-store"),
                ]
            ),
            corpo,
        )
    # websockets 12: (status, headers, corpo)
    return (
        200,
        [("Content-Type", "application/json"), ("Cache-Control", "no-store")],
        corpo,
    )


def processar_http(conexao_ou_caminho, requisicao_ou_headers=None):
    """Health HTTP na mesma porta; devolve None pra seguir o handshake WS."""
    if isinstance(conexao_ou_caminho, str):  # websockets 12: (path, headers)
        caminho = conexao_ou_caminho
        headers = requisicao_ou_headers or {}
    else:  # websockets >= 13: (connection, request)
        caminho = getattr(requisicao_ou_headers, "path", "/")
        headers = getattr(requisicao_ou_headers, "headers", {}) or {}
    caminho = (caminho or "/").split("?", 1)[0]
    if caminho in ("/health", "/healthz"):
        return _resposta_health()
    if caminho == "/":
        try:
            upgrade = headers.get("Upgrade", "") or headers.get("upgrade", "")
        except Exception:
            upgrade = ""
        if str(upgrade).lower() != "websocket":
            return _resposta_health()
    return None


def _celula_de(pos):
    return (int(pos[0] // INTERESSE_CELULA_M),
            int(pos[2] // INTERESSE_CELULA_M))


def _grade_mover(ws, eu, pos):
    nova = _celula_de(pos)
    velha = eu.get("celula")
    if velha == nova:
        return
    if velha is not None and velha in grade:
        grade[velha].discard(ws)
        if not grade[velha]:
            grade.pop(velha, None)
    eu["celula"] = nova
    grade.setdefault(nova, set()).add(ws)


def _grade_remover(ws, eu):
    velha = eu.get("celula")
    if velha is not None and velha in grade:
        grade[velha].discard(ws)
        if not grade[velha]:
            grade.pop(velha, None)
    eu["celula"] = None


def _candidatos(pos):
    cx, cz = _celula_de(pos)
    achados = set()
    for dx in (-1, 0, 1):
        for dz in (-1, 0, 1):
            achados |= grade.get((cx + dx, cz + dz), set())
    return achados


def _no_interesse(quem_ve, alvo, ja_via):
    """Alvo entra/sai do raio de quem ve. Arena isola: membro so
    ve a propria sala, cidade nao ve arena (nem o contrario)."""
    arena_ve = quem_ve.get("arena_id")
    arena_alvo = alvo.get("arena_id")
    if arena_ve or arena_alvo:
        return bool(arena_ve) and arena_ve == arena_alvo
    pos_ve, pos_alvo = quem_ve.get("pos"), alvo.get("pos")
    if pos_ve is None or pos_alvo is None:
        return False
    limite = INTERESSE_SAI_M if ja_via else INTERESSE_ENTRA_M
    dx = pos_ve[0] - pos_alvo[0]
    dz = pos_ve[2] - pos_alvo[2]
    return dx * dx + dz * dz <= limite * limite


def _enfileirar(ve_ws, item, importante=False):
    """Fila de envio por conexao (escritor unico): handler nunca
    espera rede de ninguem. item = texto, ou ("pos", id, texto)
    que COALESCENCIA: pos atrasado na fila e substituido pelo
    novo (atraso nao acumula, boneco nao anda no passado), ou
    ("saiu", id, texto) que apaga pos pendente daquele id."""
    ve = jogadores.get(ve_ws)
    if ve is None or ve.get("fila") is None:
        return
    if isinstance(item, tuple):
        tipo_item, id_item, texto = item
        if tipo_item == "pos":
            if id_item in ve["pos_fila"]:
                ve["pos_fila"][id_item] = texto
                return
            ve["pos_fila"][id_item] = texto
            ve["fila"].put_nowait(("pos", id_item))
            return
        ve["pos_fila"].pop(id_item, None)
        ve["fila"].put_nowait(("msg", texto))
        return
    # importante (cargo de ADM, 01:09) nunca cai no teto
    # da fila: aviso perdido prendia o ADM no "sem
    # permissao" ate relogar.
    if importante or ve["fila"].qsize() < 1000:
        ve["fila"].put_nowait(("msg", item))


async def _escritor(ws, eu):
    try:
        while True:
            tipo_item, dado = await eu["fila"].get()
            itens = [(tipo_item, dado)]
            # Drena o que ja esta na fila: pos vira UM pacote
            # "pos_lote" (cliente novo, flag no login) em vez de
            # dezenas de pacotes WebSocket por segundo. Cliente
            # antigo recebe um por um, como sempre.
            while len(itens) < 64:
                try:
                    itens.append(eu["fila"].get_nowait())
                except asyncio.QueueEmpty:
                    break
            pos_textos = []
            for tipo_i, dado_i in itens:
                if tipo_i == "pos":
                    texto = eu["pos_fila"].pop(dado_i, None)
                    if texto is not None:
                        pos_textos.append(texto)
                else:
                    if pos_textos:
                        await _mandar_pos_textos(ws, eu, pos_textos)
                        pos_textos = []
                    await ws.send(dado_i)
            if pos_textos:
                await _mandar_pos_textos(ws, eu, pos_textos)
    except Exception:
        try:
            await ws.close()
        except Exception:
            pass


async def _mandar_pos_textos(ws, eu, textos):
    if eu.get("lote") and len(textos) > 1:
        await ws.send('{"tipo":"pos_lote","itens":['
                      + ",".join(textos) + "]}")
    else:
        for texto in textos:
            await ws.send(texto)


async def _enviar_grupos(grupos):
    """grupos: ws -> [itens na ordem] (ver _enfileirar)."""
    for ve_ws, itens in grupos.items():
        for item in itens:
            _enfileirar(ve_ws, item)


async def _atualizar_interesse(ws, eu):
    """Recalcula quem eu vejo e quem me ve depois que eu me movi.
    Entrou no raio: visual + ultima pos. Saiu: "saiu" (cliente
    apaga o boneco; volta depois recria com visual novo)."""
    if eu.get("pos") is None:
        return
    candidatos = _candidatos(eu["pos"]) | eu["perto"] | eu["visto_por"]
    grupos = {}
    for outro_ws in list(candidatos):
        if outro_ws is ws:
            continue
        outro = jogadores.get(outro_ws)
        if outro is None:
            continue
        for ve_ws, ve, alvo_ws, alvo in ((ws, eu, outro_ws, outro),
                                         (outro_ws, outro, ws, eu)):
            ja_via = alvo_ws in ve["perto"]
            agora = _no_interesse(ve, alvo, ja_via)
            if agora and not ja_via:
                ve["perto"].add(alvo_ws)
                alvo["visto_por"].add(ve_ws)
                textos = grupos.setdefault(ve_ws, [])
                if alvo.get("visual"):
                    textos.append(json.dumps({
                        "tipo": "visual", "id": alvo["id"],
                        "aparencia": alvo["visual"]}))
                if alvo.get("ultimo_pos_msg"):
                    textos.append(("pos", alvo["id"],
                                   json.dumps(alvo["ultimo_pos_msg"])))
            elif ja_via and not agora:
                ve["perto"].discard(alvo_ws)
                alvo["visto_por"].discard(ve_ws)
                grupos.setdefault(ve_ws, []).append(
                    ("saiu", alvo["id"], json.dumps(
                        {"tipo": "saiu", "id": alvo["id"]})))
    await _enviar_grupos(grupos)


async def _mandar_interesse(msg, eu, pos_id=None):
    """pos/acao/visual: so pra quem me ve (perto / mesma arena).
    pos pra quem esta longe (>120 m, fora de arena) vai a 5/s."""
    if not eu["visto_por"]:
        return
    texto = json.dumps(msg)
    agora = time.monotonic()
    for ve_ws in list(eu["visto_por"]):
        if pos_id is not None and not eu.get("arena_id"):
            ve = jogadores.get(ve_ws)
            if ve is None or ve.get("pos") is None or eu.get("pos") is None:
                continue
            dx = ve["pos"][0] - eu["pos"][0]
            dz = ve["pos"][2] - eu["pos"][2]
            if dx * dx + dz * dz > INTERESSE_LONGE_M ** 2:
                ultimo = eu["ultimo_envio_pos"].get(ve_ws, 0.0)
                if agora - ultimo < INTERESSE_LONGE_INTERVALO_S:
                    continue
                eu["ultimo_envio_pos"][ve_ws] = agora
        _enfileirar(ve_ws, ("pos", pos_id, texto) if pos_id is not None
                    else texto)


async def espalhar_perto(msg: dict, origem_ws, origem_pos):
    """Repassa so pra quem esta perto de quem fala (VOIP).

    Usa a ultima posicao conhecida de cada jogador. Quem ainda
    nao mandou posicao (acabou de logar) nao recebe voz.
    """
    if origem_pos is None:
        return
    texto = json.dumps(msg)
    for ws in list(_candidatos(origem_pos)):
        j = jogadores.get(ws)
        if j is None or ws is origem_ws:
            continue
        pos = j.get("pos")
        if pos is None:
            continue
        if math.dist(origem_pos, pos) > VOZ_ALCANCE_M:
            continue
        _enfileirar(ws, texto)


async def espalhar_voz(msg: dict, origem_ws, eu):
    """VOIP de perto + radio da faccao: quem equipou a
    mesma frequencia no tablet ouve de qualquer distancia;
    perto continua ouvindo a voz natural."""
    texto = json.dumps(msg)
    freq = int(eu.get("radio_freq") or 0)
    destinos = set()
    origem_pos = eu.get("pos")
    if origem_pos is not None:
        for ws in list(_candidatos(origem_pos)):
            j = jogadores.get(ws)
            if j is None or ws is origem_ws or j.get("pos") is None:
                continue
            if math.dist(origem_pos, j["pos"]) <= VOZ_ALCANCE_M:
                destinos.add(ws)
    if freq > 0:
        for ws, j in list(jogadores.items()):
            if ws is not origem_ws and int(j.get("radio_freq") or 0) == freq:
                destinos.add(ws)
    for ws in destinos:
        _enfileirar(ws, texto)


def _org_com_online(estado):
    """Preenche online e horas da sessao atual no estado."""
    if not estado:
        return None
    estado = dict(estado)
    agora = time.monotonic()
    online_ids = {j["id"] for j in jogadores.values()}
    membros = []
    horas_sessao_org = 0
    for membro in estado.get("membros", []):
        membro = dict(membro)
        membro["online"] = membro.get("id") in online_ids
        if membro["online"]:
            for j in jogadores.values():
                if j["id"] == membro.get("id") \
                        and j.get("organizacao") == estado.get("nome"):
                    sessao = max(0, int(agora - float(
                        j.get("org_inicio") or agora)))
                    membro["horas_seg"] = int(membro.get("horas_seg") or 0) + sessao
                    horas_sessao_org += sessao
                    break
        membros.append(membro)
    estado["membros"] = membros
    ranking = []
    for item in estado.get("ranking", []):
        item = dict(item)
        if item.get("nome") == estado.get("nome"):
            item["horas_seg"] = int(item.get("horas_seg") or 0) \
                + horas_sessao_org
        ranking.append(item)
    estado["ranking"] = ranking
    return estado


async def _enviar_organizacao(ws, eu, msg="", estado=None, extras=None):
    if estado is None:
        estado = await asyncio.to_thread(
            banco.organizacao_do_usuario, eu["id"])
    if estado:
        if eu.get("organizacao") != estado.get("nome"):
            eu["org_inicio"] = time.monotonic()
        eu["organizacao"] = estado.get("nome", "")
        eu["org_cargo"] = estado.get("cargo", "")
    else:
        eu["organizacao"] = ""
        eu["org_cargo"] = ""
    payload = {"tipo": "organizacao",
               "estado": _org_com_online(estado), "msg": msg}
    if extras:
        payload.update(extras)
    _enfileirar(ws, json.dumps(payload))


async def _espalhar_organizacao(nomes, msg="", alvo_usuario="", menos=None):
    nomes = {n for n in nomes if n}
    alvo = str(alvo_usuario or "").strip().lower()
    for ws, eu in list(jogadores.items()):
        if ws is menos:
            continue
        if eu.get("organizacao") in nomes \
                or (alvo and str(eu.get("usuario", "")).lower() == alvo):
            await _enviar_organizacao(ws, eu, msg)


def _voz_permitida(eu) -> bool:
    """Token bucket por jogador: limita pacotes de voz/s."""
    agora = time.monotonic()
    tokens = eu.get("voz_tokens", VOZ_RAJADA)
    ultimo = eu.get("voz_ultimo", agora)
    tokens = min(VOZ_RAJADA, tokens + (agora - ultimo) * VOZ_TAXA_POR_SEG)
    eu["voz_ultimo"] = agora
    if tokens < 1.0:
        eu["voz_tokens"] = tokens
        return False
    eu["voz_tokens"] = tokens - 1.0
    return True


async def espalhar(msg: dict, menos=None):
    # Global (chat/telao/salas): pela fila de cada conexao.
    texto = json.dumps(msg)
    for ws in list(jogadores):
        if ws is not menos:
            _enfileirar(ws, texto)


async def atender(ws, *_args):
    global telao_atual
    eu = None
    try:
        async for bruto in ws:
            try:
                m = json.loads(bruto)
            except (ValueError, TypeError):
                continue
            if not isinstance(m, dict):
                continue
            tipo = m.get("tipo")
            if eu is None:
                if tipo not in ("registrar", "entrar"):
                    await ws.send(json.dumps({"tipo": "erro", "msg": "Faça login primeiro."}))
                    continue
                usuario = str(m.get("usuario", "")).strip()[:24]
                senha = str(m.get("senha", ""))
                if len(usuario) < 3 or len(senha) < 4:
                    await ws.send(json.dumps({"tipo": "erro", "msg": "Usuário mínimo 3 letras, senha mínimo 4."}))
                    continue
                if len(jogadores) >= MAX_JOGADORES:
                    await ws.send(json.dumps({"tipo": "erro", "msg": "Servidor cheio, tenta já já."}))
                    continue
                # PBKDF2 + banco são síncronos; roda fora do loop pra não travar
                # o chat/posição de quem já está jogando.
                uid, erro = await asyncio.to_thread(
                    banco.registrar if tipo == "registrar" else banco.entrar,
                    usuario,
                    senha,
                )
                if erro:
                    await ws.send(json.dumps({"tipo": "erro", "msg": erro}))
                    continue
                if any(j["id"] == uid for j in jogadores.values()):
                    await ws.send(json.dumps({"tipo": "erro", "msg": "Essa conta já está no jogo."}))
                    continue
                visual_conta = await asyncio.to_thread(banco.buscar_visual, uid)
                carteira_conta, saldo_conta = await asyncio.to_thread(
                    banco.buscar_dinheiro, uid)
                sujo_conta = await asyncio.to_thread(
                    banco.buscar_dinheiro_sujo, uid)
                peixes_conta = await asyncio.to_thread(
                    banco.buscar_peixes, uid)
                org_conta = await asyncio.to_thread(
                    banco.organizacao_do_usuario, uid)
                convite_conta = await asyncio.to_thread(
                    banco.convite_lider_do_usuario, uid)
                cargo_adm_conta = await asyncio.to_thread(
                    banco.cargo_adm_do_usuario, uid, usuario)
                eu = {"id": uid, "usuario": usuario, "visual": visual_conta,
                      "organizacao": (org_conta or {}).get("nome", ""),
                      "org_cargo": (org_conta or {}).get("cargo", ""),
                      "cargo_adm": cargo_adm_conta,
                      # Cliente novo avisa que entende cargos
                      # de ADM (01:09); build antigo nao manda
                      # a flag e o CEO e avisado ao dar ADM
                      # pra quem esta online em versao antiga.
                      "suporta_cargo_adm": bool(m.get("cargos_adm")),
                      "org_inicio": time.monotonic(), "radio_freq": 0,
                      "pos": None, "voz_tokens": VOZ_RAJADA,
                      "voz_ultimo": time.monotonic(), "arena_id": None,
                      "arena_time": "", "arena_hp": 100,
                      "perto": set(), "visto_por": set(),
                      "celula": None, "ultimo_pos_msg": None,
                      "fila": asyncio.Queue(), "pos_fila": {},
                      "ultimo_envio_pos": {},
                      "interesse_pos": None, "interesse_t": 0.0,
                      "interesse_arena": None,
                      "lote": bool(m.get("lote"))}
                jogadores[ws] = eu
                eu["tarefa_envio"] = asyncio.create_task(_escritor(ws, eu))
                resposta = {"tipo": "login_ok", "id": uid,
                            "online": len(jogadores),
                            "dinheiro": carteira_conta,
                            "banco_saldo": saldo_conta,
                            "dinheiro_sujo": sujo_conta,
                            "peixes": peixes_conta,
                            "cargo_adm": cargo_adm_conta,
                            "organizacao": _org_com_online(org_conta)}
                if convite_conta:
                    resposta["convite_lider"] = convite_conta
                if visual_conta:
                    # Roupa salva na conta: o cliente aplica ao entrar
                    # (vale reabrindo o jogo e em outro celular).
                    resposta["visual"] = visual_conta
                # Telao ligado pra quem entra (Amado
                # 2026-12-20 18:40: "eu entrei no jogo e
                # alguem ligou o telao, o telao ja tem que
                # ta ligado pra mim tambem"): se ja tem
                # video tocando, o login leva o telao atual
                # com o horario de inicio (cliente entra no
                # ponto certo). Parado/ninguem colocou nada:
                # sem campo, entra desligado.
                if telao_atual is not None:
                    resposta["telao"] = telao_atual
                await ws.send(json.dumps(resposta))
                # Visual de quem ja estava online NAO vai mais pra
                # todo mundo no login (500 visuais de uma vez):
                # chega quando o outro entrar no raio dele.
                print(f"[+] {usuario} entrou ({len(jogadores)} online)", flush=True)
                if eu.get("organizacao"):
                    await _espalhar_organizacao({eu["organizacao"]}, menos=ws)
            elif tipo == "chat":
                texto = str(m.get("texto", "")).strip()[:120]
                if texto:
                    await espalhar({"tipo": "chat", "texto": texto})
            elif tipo == "visual":
                visual = sanitizar_visual(m.get("aparencia"))
                if visual:
                    # Skin VIP e SO do servidor (11:11): o
                    # cliente comum nao se seta skin mandando
                    # visual; vale a que ADM/CEO gravou na
                    # conta (eu["visual"] atual).
                    skin_atual = (eu.get("visual") or {}).get(
                        "skin_vip", "nenhuma")
                    visual["skin_vip"] = \
                        skin_atual if skin_atual in \
                        ("shirouz", "shirouz_fem") \
                        else "nenhuma"
                    if visual["skin_vip"] == "shirouz":
                        visual["genero"] = "masculino"
                    elif visual["skin_vip"] == "shirouz_fem":
                        visual["genero"] = "feminina"
                    eu["visual"] = visual
                    await asyncio.to_thread(banco.salvar_visual, eu["id"], visual)
                    await _mandar_interesse(
                        {"tipo": "visual", "id": eu["id"],
                         "aparencia": visual}, eu)
            elif tipo in ("banco_depositar", "banco_sacar"):
                # Pickup da caixinha: depositar carteira->banco,
                # sacar banco->carteira. Quem valida saldo e o
                # servidor; cliente velho nem manda isso.
                bruto = m.get("valor")
                valor = bruto if isinstance(bruto, int) \
                    and not isinstance(bruto, bool) else 0
                if valor <= 0 or valor > 10000000:
                    await ws.send(json.dumps(
                        {"tipo": "banco_erro",
                         "msg": "Valor inválido."}))
                    continue
                depositar = tipo == "banco_depositar"
                carteira, saldo, erro = await asyncio.to_thread(
                    banco.mover_dinheiro, eu["id"], valor, depositar)
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "banco_erro", "msg": erro,
                         "dinheiro": carteira,
                         "banco_saldo": saldo}))
                else:
                    await ws.send(json.dumps(
                        {"tipo": "banco_ok",
                         "dinheiro": carteira,
                         "banco_saldo": saldo,
                         "msg": (f"Depositou R$ {valor} no banco."
                                 if depositar else
                                 f"Sacou R$ {valor} do banco.")}))
            elif tipo == "roubo_caixinha_concluido":
                # Terminou de pegar o dinheiro da caixinha:
                # credita DINHEIRO SUJO na mochila/inventario
                # da conta. Nao vai pro banco nem pra
                # carteira/mao. Valor/cooldown do servidor.
                total_sujo, creditado, erro = \
                    await asyncio.to_thread(
                        banco.creditar_roubo_caixinha, eu["id"])
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "inventario_erro",
                         "msg": erro,
                         "dinheiro_sujo": total_sujo}))
                else:
                    await ws.send(json.dumps(
                        {"tipo": "inventario_ok",
                         "dinheiro_sujo": total_sujo,
                         "valor": creditado,
                         "msg": ("+R$ "
                                 + f"{creditado:,}".replace(
                                     ",", ".")
                                 + " de dinheiro sujo "
                                 "na mochila.")}))
            elif tipo == "peixe_pescado":
                # Pesca do pier (18:48): guarda o peixe na
                # conta. Especie/intervalo/teto do servidor.
                especie = str(m.get("especie", ""))[:24]
                peixes, erro = await asyncio.to_thread(
                    banco.registrar_peixe, eu["id"], especie)
                await ws.send(json.dumps(
                    {"tipo": "peixes_erro" if erro else "peixes_ok",
                     "peixes": peixes,
                     "msg": erro or ""}))
            elif tipo == "vender_peixes":
                # Peixaria: vende tudo, credita a carteira.
                peixes, carteira, saldo, valor, erro = \
                    await asyncio.to_thread(
                        banco.vender_peixes, eu["id"])
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "peixes_erro", "msg": erro,
                         "peixes": peixes,
                         "dinheiro": carteira,
                         "banco_saldo": saldo}))
                else:
                    await ws.send(json.dumps(
                        {"tipo": "peixes_ok", "peixes": peixes,
                         "dinheiro": carteira,
                         "banco_saldo": saldo, "valor": valor,
                         "msg": ("Vendeu os peixes por R$ "
                                 + f"{valor:,}".replace(",", ".")
                                 + ". Caiu na carteira.")}))
            elif tipo in ("dar_adm", "tirar_adm"):
                # Cargos de ADM (23:13): so o CEO (Maria)
                # da/tira ADM. ADM nao da ADM pra ninguem.
                dar_adm = tipo == "dar_adm"
                if str(eu.get("usuario", "")).strip().lower() \
                        != CONTA_CEO:
                    await ws.send(json.dumps(
                        {"tipo": "cargo_adm_resultado",
                         "ok": False,
                         "msg": ("Só o CEO pode dar ADM."
                                 if dar_adm else
                                 "Só o CEO pode tirar ADM.")}))
                    continue
                alvo_id, alvo_usuario, cargo_novo, erro, aviso = \
                    await asyncio.to_thread(
                        banco.definir_cargo_adm,
                        str(m.get("usuario", ""))[:24], dar_adm)
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "cargo_adm_resultado",
                         "ok": False, "msg": erro}))
                    continue
                # Ja era ADM / ja nao era (aviso): nao e
                # erro e o alvo online e REAVISADO abaixo
                # do mesmo jeito (01:05) — era isso que
                # prendia o amigo no "sem permissao" ate
                # relogar quando o primeiro aviso nao
                # tinha aplicado no celular dele.
                msg_cargo = aviso or (
                    f"{alvo_usuario} agora é ADM."
                    if dar_adm else
                    f"Cargo de ADM removido de {alvo_usuario}.")
                # Alvo online: cargo vale na hora, sem
                # precisar relogar. O resultado pro CEO diz
                # o que aconteceu de verdade (01:09): ele
                # deu ADM, o amigo seguiu sem permissao e
                # ninguem sabia se era versao antiga do
                # jogo, conta errada ou aviso perdido.
                alvo_online = False
                alvo_suporta = False
                for ws_alvo, j_alvo in list(jogadores.items()):
                    if j_alvo.get("id") == alvo_id:
                        alvo_online = True
                        alvo_suporta = bool(
                            j_alvo.get("suporta_cargo_adm"))
                        j_alvo["cargo_adm"] = cargo_novo
                        _enfileirar(ws_alvo, json.dumps(
                            {"tipo": "cargo_adm_atualizado",
                             "cargo_adm": cargo_novo,
                             "msg": ("Você agora é ADM."
                                     if dar_adm else
                                     "Seu cargo de ADM "
                                     "foi removido.")}),
                            importante=True)
                if alvo_online and alvo_suporta:
                    msg_cargo += (
                        " Ele foi avisado online, vale na hora."
                        if dar_adm else
                        " Ele foi avisado online.")
                elif alvo_online:
                    msg_cargo += (
                        " MAS ele está numa versão antiga do "
                        "jogo: manda ele atualizar pro APK "
                        "novo, senão o comando dele segue sem "
                        "permissão." if dar_adm else
                        " Ele está numa versão antiga do jogo.")
                else:
                    msg_cargo += (
                        " Ele está offline: vale quando ele "
                        "entrar no jogo." if dar_adm else
                        " Ele está offline.")
                await ws.send(json.dumps(
                    {"tipo": "cargo_adm_resultado",
                     "ok": True, "msg": msg_cargo,
                     "usuario": alvo_usuario,
                     "cargo_adm": cargo_novo}))
            elif tipo == "setar_skin":
                # /setarskin nome [tirar] (Amado 2026-12-26
                # 11:11): SO ADM/CEO seta/remove a skin VIP
                # no jogador alvo. Grava na conta, alvo
                # online aplica na hora e quem ve ele
                # recebe o visual novo.
                if eu.get("cargo_adm") not in ("CEO", "ADM"):
                    await ws.send(json.dumps(
                        {"tipo": "skin_vip_resultado",
                         "ok": False,
                         "msg": "Só ADM/CEO pode setar "
                                "skin VIP."}))
                    continue
                alvo_id, alvo_usuario, skin_nova, \
                    visual_novo, erro = \
                    await asyncio.to_thread(
                        banco.definir_skin_vip,
                        str(m.get("usuario", ""))[:24],
                        str(m.get("skin", "")))
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "skin_vip_resultado",
                         "ok": False, "msg": erro}))
                    continue
                setou = skin_nova in ("shirouz",
                                      "shirouz_fem")
                msg_skin = (
                    f"Skin VIP setada em {alvo_usuario}."
                    if setou else
                    f"Skin VIP removida de {alvo_usuario}.")
                alvo_online = False
                for ws_alvo, j_alvo in list(jogadores.items()):
                    if j_alvo.get("id") == alvo_id:
                        alvo_online = True
                        j_alvo["visual"] = visual_novo
                        _enfileirar(ws_alvo, json.dumps(
                            {"tipo": "skin_vip_atualizada",
                             "skin_vip": skin_nova,
                             "aparencia": visual_novo,
                             "msg": ("Você recebeu a "
                                     "skin VIP." if setou
                                     else "Sua skin VIP "
                                          "foi removida.")}),
                            importante=True)
                        await _mandar_interesse(
                            {"tipo": "visual",
                             "id": alvo_id,
                             "aparencia": visual_novo},
                            j_alvo)
                msg_skin += (
                    " Ele foi avisado online, vale na hora."
                    if alvo_online else
                    " Ele está offline: vale quando ele "
                    "entrar no jogo.")
                await ws.send(json.dumps(
                    {"tipo": "skin_vip_resultado",
                     "ok": True, "msg": msg_skin,
                     "usuario": alvo_usuario,
                     "skin_vip": skin_nova}))
            elif tipo == "tirar_skin_loja":
                # Voltar ao personagem original na BELA
                # MODAS (Amado 2026-12-26 11:13): unico
                # caminho do jogador tirar a propria skin
                # VIP. So dele mesmo, nunca de outro.
                alvo_id, alvo_usuario, skin_nova, \
                    visual_novo, erro = \
                    await asyncio.to_thread(
                        banco.definir_skin_vip,
                        str(eu.get("usuario", "")), "nenhuma")
                if not erro:
                    eu["visual"] = visual_novo
                    await _mandar_interesse(
                        {"tipo": "visual", "id": eu["id"],
                         "aparencia": visual_novo}, eu)
                    await ws.send(json.dumps(
                        {"tipo": "skin_vip_atualizada",
                         "skin_vip": "nenhuma",
                         "aparencia": visual_novo,
                         "msg": "Você voltou ao "
                                "personagem original."}))
            elif tipo in ("organizacao_lider",
                          "organizacao_lider_policia"):
                # /darlider//tiralider (Franca) e
                # /darliderpolicia//tiraliderpolicia: so o
                # CEO (conta Maria), conferido no servidor.
                # ADM nao da lider de organizacao (23:13).
                if str(eu.get("usuario", "")).strip().lower() != "maria":
                    await ws.send(json.dumps(
                        {"tipo": "organizacao_erro",
                         "msg": "Só o CEO pode dar líder de organização."}))
                    continue
                nome_antes = eu.get("organizacao", "")
                estado, msg_org, erro = await asyncio.to_thread(
                    banco.definir_lider_org, eu["id"],
                    bool(m.get("dar", False)),
                    "Polícia Civil"
                    if tipo == "organizacao_lider_policia"
                    else "França")
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "organizacao_erro", "msg": erro}))
                    continue
                # General Federal novo (15:43): cliente
                # teleporta direto pra garagem da DP. So
                # na transicao ("agora"), nao se ja era.
                extras_lider = (
                    {"teleportar_garagem_dp": True}
                    if tipo == "organizacao_lider_policia"
                    and bool(m.get("dar", False))
                    and msg_org.startswith("Você agora")
                    else None)
                await _enviar_organizacao(
                    ws, eu, msg_org, estado, extras_lider)
                await _espalhar_organizacao(
                    {nome_antes, eu.get("organizacao", "")}, msg_org,
                    menos=ws)
            elif tipo == "convite_lider":
                # Painel /darlider (17:47): so o CEO convida;
                # jogador so vira lider se aceitar. ADM nao.
                if str(eu.get("usuario", "")).strip().lower() != "maria":
                    await ws.send(json.dumps(
                        {"tipo": "convite_lider_resultado",
                         "ok": False,
                         "msg": "Só o CEO pode dar líder de organização."}))
                    continue
                convite, alvo_id, alvo_usuario, erro = \
                    await asyncio.to_thread(
                        banco.convidar_lider, eu.get("usuario", ""),
                        str(m.get("organizacao", ""))[:40],
                        str(m.get("usuario", ""))[:24])
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "convite_lider_resultado",
                         "ok": False, "msg": erro}))
                    continue
                alvo_online = False
                for ws_alvo, j_alvo in list(jogadores.items()):
                    if j_alvo.get("id") == alvo_id:
                        alvo_online = True
                        _enfileirar(ws_alvo, json.dumps(
                            {"tipo": "convite_lider",
                             "convite": convite}))
                msg_convite = (
                    f"Convite enviado para {alvo_usuario} ser "
                    + ("o General Federal da Polícia Civil. "
                       if convite['organizacao'] == "Polícia Civil"
                       else f"líder da {convite['organizacao']}. ")
                    + "Ele precisa aceitar.")
                if not alvo_online:
                    msg_convite += (
                        " Ele recebe quando entrar "
                        "(vale 10 minutos).")
                await ws.send(json.dumps(
                    {"tipo": "convite_lider_resultado",
                     "ok": True, "msg": msg_convite}))
            elif tipo == "tirar_lider":
                # Painel /tiralider (18:04): so o CEO tira;
                # jogador sai da lideranca na hora,
                # sem aceite, e e avisado se estiver online.
                if str(eu.get("usuario", "")).strip().lower() != "maria":
                    await ws.send(json.dumps(
                        {"tipo": "convite_lider_resultado",
                         "ok": False,
                         "msg": "Só o CEO pode dar líder de organização."}))
                    continue
                nome_org_t = str(m.get("organizacao", ""))[:40]
                alvo_id, alvo_usuario, erro = \
                    await asyncio.to_thread(
                        banco.tirar_lider, nome_org_t,
                        str(m.get("usuario", ""))[:24])
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "convite_lider_resultado",
                         "ok": False, "msg": erro}))
                    continue
                msg_tirar = (
                    f"Liderança da {nome_org_t} removida "
                    f"de {alvo_usuario}.")
                # Membros veem o estado novo e o jogador
                # tirado recebe organizacao vazia + aviso.
                await _espalhar_organizacao(
                    {nome_org_t}, msg_tirar,
                    alvo_usuario=alvo_usuario)
                await ws.send(json.dumps(
                    {"tipo": "convite_lider_resultado",
                     "ok": True, "msg": msg_tirar}))
            elif tipo == "convite_lider_resposta":
                nome_antes = eu.get("organizacao", "")
                aceitou = bool(m.get("aceitou", False))
                estado, msg_org, erro, nome_org, de_usuario = \
                    await asyncio.to_thread(
                        banco.responder_convite_lider,
                        eu["id"], aceitou)
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "convite_lider_resultado",
                         "ok": False, "msg": erro,
                         "limpar_convite": True}))
                    continue
                await ws.send(json.dumps(
                    {"tipo": "convite_lider_resultado",
                     "ok": True, "msg": msg_org,
                     "limpar_convite": True}))
                if aceitou:
                    # General Federal novo (15:43): direto
                    # pra garagem da DP ao aceitar.
                    await _enviar_organizacao(
                        ws, eu, msg_org, estado,
                        {"teleportar_garagem_dp": True}
                        if nome_org == "Polícia Civil"
                        else None)
                    await _espalhar_organizacao(
                        {nome_antes, nome_org}, msg_org, menos=ws)
                # Avisa o ADM que convidou (se nao for ele
                # mesmo aceitando o proprio convite).
                if de_usuario.strip().lower() != str(
                        eu.get("usuario", "")).strip().lower():
                    for ws_adm, j_adm in list(jogadores.items()):
                        if str(j_adm.get("usuario", "")
                               ).strip().lower() == \
                                de_usuario.strip().lower():
                            _enfileirar(ws_adm, json.dumps(
                                {"tipo": "convite_lider_resultado",
                                 "ok": aceitou,
                                 "msg": (
                                     f"{eu.get('usuario', '')} "
                                     + ("aceitou ser líder da "
                                        if aceitou else
                                        "recusou ser líder da ")
                                     + nome_org + ".")}))
            elif tipo == "delegacia_acesso":
                # Elevador da delegacia: permissao conferida
                # aqui, antes do cliente teleportar.
                try:
                    piso_del = int(m.get("piso", 0))
                except (TypeError, ValueError):
                    piso_del = 0
                ok_del, msg_del, cargo_del = await asyncio.to_thread(
                    banco.acesso_delegacia, eu["id"], piso_del,
                    eu.get("usuario", ""))
                await ws.send(json.dumps({
                    "tipo": "delegacia_acesso_resultado",
                    "piso": piso_del, "ok": ok_del,
                    "msg": msg_del, "cargo": cargo_del}))
            elif tipo == "organizacao_acao":
                # Todas as opcoes do painel da faccao: o
                # servidor valida cargo/saldo/posicao e devolve
                # o estado novo pra todos os membros online.
                nome_antes = eu.get("organizacao", "")
                acao_org = str(m.get("acao", ""))[:40]
                dados_org = m.get("dados") if isinstance(
                    m.get("dados"), dict) else {}
                estado, msg_org, erro, extras = await asyncio.to_thread(
                    banco.organizacao_acao, eu["id"], acao_org,
                    dados_org, eu.get("pos"))
                if erro:
                    payload = {"tipo": "organizacao_erro", "msg": erro,
                               "estado": _org_com_online(estado)}
                    await ws.send(json.dumps(payload))
                    continue
                await _enviar_organizacao(
                    ws, eu, msg_org, estado, extras)
                await _espalhar_organizacao(
                    {nome_antes, eu.get("organizacao", "")}, msg_org,
                    str(dados_org.get("usuario", "")), menos=ws)
            elif tipo == "pos":
                try:
                    msg = {"tipo": "pos", "id": eu["id"],
                           "x": float(m["x"]), "y": float(m["y"]),
                           "z": float(m["z"]), "ry": float(m.get("ry", 0))}
                except (KeyError, TypeError, ValueError):
                    continue
                # Ultima posicao conhecida: e ela que decide quem
                # ouve a voz de quem (VOIP por proximidade).
                eu["pos"] = (_num(m, "x"), _num(m, "y"), _num(m, "z"))
                try:
                    eu["radio_freq"] = max(
                        0, min(999, int(m.get("radio_freq", 0) or 0)))
                except (TypeError, ValueError):
                    eu["radio_freq"] = 0
                _grade_mover(ws, eu, eu["pos"])
                # Extras do carro (cliente novo): modelo, se esta
                # dirigindo, inclinacao, volante, velocidade e onde
                # o carro ficou estacionado quando esta a pe.
                carro = _texto_curto(m.get("carro"), 24)
                if carro is not None:
                    msg["carro"] = carro
                    msg["dirigindo"] = bool(m.get("dirigindo", False))
                    for chave in ("rx", "rz", "dir", "vel",
                                  "cx", "cy", "cz", "cry"):
                        msg[chave] = _num(m, chave)
                    msg["arena"] = int(eu.get("arena_id") or 0)
                    arma_arena = _texto_curto(m.get("arena_arma"), 24)
                    msg["arena_arma"] = arma_arena if (
                        eu.get("arena_id") and arma_arena in ARMAS_ARENA) else ""
                    msg["celular"] = bool(m.get("celular", False))
                    msg["tablet"] = bool(m.get("tablet", False))
                    msg["vara"] = bool(m.get("vara", False))
                    msg["pescando"] = bool(m.get("pescando", False))
                    # Sirene da viatura: o outro ouve igual
                    # (modo/manual/buzina validados, so viatura).
                    msg["sirene"] = bool(m.get("sirene", False)) and carro in ("viatura", "viatura_trailblazer")
                    msg["giroflex"] = bool(m.get("giroflex", False)) and carro in ("viatura", "viatura_trailblazer")
                    _modo_sirene = _texto_curto(m.get("sirene_modo"), 12)
                    msg["sirene_modo"] = _modo_sirene if (
                        carro in ("viatura", "viatura_trailblazer") and _modo_sirene in (
                            "giroflex", "wail", "yelp", "hilo",
                            "phaser", "piercer", "manual")) else ""
                    try:
                        msg["sirene_manual"] = max(0.0, min(1.0,
                            float(m.get("sirene_manual", 0.0) or 0.0))) \
                            if carro in ("viatura", "viatura_trailblazer") else 0.0
                    except (TypeError, ValueError):
                        msg["sirene_manual"] = 0.0
                    _buzina = _texto_curto(m.get("buzina"), 8)
                    msg["buzina"] = _buzina if (
                        carro in ("viatura", "viatura_trailblazer")
                        and _buzina in ("air", "horn")) else ""
                    # Entrar/sair do carro: fase, porta e pose sentada.
                    msg["carro_fase"] = max(0, min(3, int(m.get("carro_fase", 0) or 0)))
                    msg["porta"] = max(0.0, min(1.0, _num(m, "porta", 1.0)))
                    msg["carro_pose"] = max(0.0, min(1.0, _num(m, "carro_pose", 1.0)))
                    # Arma equipada fora da arena (/teste): o outro ve.
                    arma = _texto_curto(m.get("arma"), 24)
                    msg["arma"] = arma if arma in ARMAS_ARENA else ""
                # Estado corpo/arma p/ outro ver igual: segurar/mirar/
                # abaixado/pitch/strafe/rolar/murro/virada/atirando.
                for chave_bool in ("mirando", "abaixado", "correndo",
                                   "atirando", "recarregando", "chao",
                                   "rolando", "murro", "morto", "nadando", "voando",
                                   "roubando", "mochila_dinheiro"):
                    msg[chave_bool] = bool(m.get(chave_bool, False))
                msg["pitch"] = max(-1.1, min(0.55, _num(m, "pitch", 2.0)))
                msg["vyaw"] = _num(m, "vyaw", 4.0)
                msg["fase"] = max(0.0, min(1.0, _num(m, "fase", 1.0)))
                msg["fase_armada"] = max(0.0, min(1.0, _num(m, "fase_armada", 1.0)))
                msg["roubo_fase"] = max(0.0, min(1.0, _num(m, "roubo_fase", 1.0)))
                # Procurado do roubo: 5 min com a mochila nas costas.
                msg["procurado_restante"] = max(0.0, min(300.0, _num(m, "procurado_restante", 300.0)))
                danca = _texto_curto(m.get("danca"), 24)
                msg["danca"] = danca if (danca or "").startswith("danca_") else ""
                # Seq do pos: cliente ignora pacote atrasado.
                try:
                    msg["seq"] = max(0, int(m.get("seq", 0)))
                except (TypeError, ValueError):
                    msg["seq"] = 0
                for chave_vel in ("vx", "vy", "vz"):
                    msg[chave_vel] = _num(m, chave_vel, 60.0)
                # Tempo real entre pos do dono: receptor nao
                # estica/comprime a velocidade com jitter.
                msg["dtpos"] = max(0.001, min(0.5, _num(m, "dtpos", 0.5)))
                # Carimbo do dono (sync 20:57): linha do tempo
                # real de quem mandou, imune a coalescencia da
                # fila, corte do interesse e rajada atrasada.
                try:
                    msg["tpos"] = max(0, int(m.get("tpos", 0)))
                except (TypeError, ValueError):
                    msg["tpos"] = 0
                roll_clip = _texto_curto(m.get("roll_clip"), 24)
                msg["roll_clip"] = roll_clip if roll_clip in CLIPES_ROLL else ""
                punch_clip = _texto_curto(m.get("punch_clip"), 24)
                msg["punch_clip"] = punch_clip if punch_clip in CLIPES_MURRO else ""
                virada = _texto_curto(m.get("virada"), 32)
                msg["virada"] = virada if virada in CLIPES_VIRADA else ""
                # Interest: recalcula o raio so ao andar 8 m,
                # trocar de arena ou a cada 1 s (o outro andando
                # recalcula o par pelo lado dele); manda este pos
                # so pra quem me ve.
                agora_i = time.monotonic()
                ref = eu.get("interesse_pos")
                if (ref is None or eu.get("interesse_arena")
                        != eu.get("arena_id")
                        or agora_i - eu.get("interesse_t", 0.0) >= 1.0
                        or (eu["pos"][0] - ref[0]) ** 2
                        + (eu["pos"][2] - ref[2]) ** 2 >= 64.0):
                    await _atualizar_interesse(ws, eu)
                    eu["interesse_pos"] = eu["pos"]
                    eu["interesse_t"] = agora_i
                    eu["interesse_arena"] = eu.get("arena_id")
                eu["ultimo_pos_msg"] = msg
                await _mandar_interesse(msg, eu, pos_id=eu["id"])
            elif tipo in ("arena_listar", "arena_criar", "arena_entrar",
                          "arena_sair", "arena_tiro"):
                if tipo == "arena_listar":
                    await _mandar_salas(ws)
                elif tipo == "arena_sair":
                    await _sair_arena(ws, eu)
                elif tipo == "arena_tiro":
                    sala = salas_arena.get(eu.get("arena_id") or 0)
                    if sala and sala.get("estado") == "jogando" \
                            and eu.get("arena_hp", 0) > 0:
                        if time.time() >= sala["fim"]:
                            if sala.get("tipo") == "ffa":
                                vid, vnome = _vencedor_ffa(sala)
                                await _fim_arena(sala, "", vid, vnome)
                            else:
                                vencedor = ("A" if sala["placar_a"] >= sala["placar_b"]
                                            else "B")
                                await _fim_arena(sala, vencedor)
                        else:
                            try:
                                alvo_id = int(m.get("alvo", 0))
                            except (TypeError, ValueError):
                                alvo_id = 0
                            # Justica PvP (23:57): cadencia minima entre
                            # danos do mesmo atirador (rajada G36 0,08 s;
                            # abaixo disso e duplicado/atrasado) e alvo
                            # dentro do alcance real da bala (120 m).
                            agora_tiro = time.time()
                            if agora_tiro - eu.get("arena_ultimo_tiro", 0.0) < 0.06:
                                alvo_id = 0
                            eu["arena_ultimo_tiro"] = agora_tiro
                            for outro_ws, info in list(sala["membros"].items()):
                                outro = jogadores.get(outro_ws)
                                pos_eu = eu.get("pos")
                                pos_outro = outro.get("pos") if outro else None
                                longe = bool(pos_eu and pos_outro and
                                    sum((a - b) ** 2 for a, b in zip(pos_eu, pos_outro)) > 130.0 ** 2)
                                if (outro and outro["id"] == alvo_id and not longe
                                        and outro["id"] != eu["id"]
                                        and info["time"] != eu["arena_time"]
                                        and info.get("vivo", True)):
                                    headshot = bool(m.get("headshot"))
                                    # Dano arena (Amado 19:22): corpo 10 (10 tiros), cabeca 100 (1 tiro).
                                    outro["arena_hp"] -= 100 if headshot else 10
                                    morreu = outro["arena_hp"] <= 0
                                    if morreu:
                                        outro["arena_hp"] = 0
                                        info["vivo"] = False
                                    eh_ffa = sala.get("tipo") == "ffa"
                                    if morreu and eh_ffa:
                                        info["mortes"] = info.get("mortes", 0) + 1
                                        meu_info = sala["membros"].get(ws)
                                        if meu_info is not None:
                                            meu_info["abates"] = \
                                                meu_info.get("abates", 0) + 1
                                    aviso = {"tipo": "arena_dano",
                                             "atirador": eu["id"],
                                             "dano": 100 if headshot else 10,
                                             "alvo": alvo_id,
                                             "hp": outro["arena_hp"],
                                             "morreu": morreu,
                                             "headshot": headshot,
                                             "placar": _placar_ffa(sala)
                                             if eh_ffa else [],
                                             "placar_a": sala["placar_a"],
                                             "placar_b": sala["placar_b"]}
                                    await _avisar_sala(sala, aviso)
                                    if morreu and eh_ffa:
                                        # Cada um por si: bateu os
                                        # abates vence; senao o
                                        # morto renasce em 3 s.
                                        meu_info = sala["membros"].get(ws)
                                        if meu_info is not None and \
                                                meu_info.get("abates", 0) \
                                                >= sala["partidas"]:
                                            await _fim_arena(
                                                sala, "", eu["id"],
                                                meu_info.get("nome", ""))
                                        else:
                                            asyncio.create_task(
                                                _renascer_ffa(
                                                    sala["id"], outro_ws))
                                    elif morreu and _vivos_time(
                                            sala, info["time"]) == 0:
                                        # Wipe do time alvo = round
                                        # do atirador (1x1: morreu,
                                        # acabou).
                                        await _round_acabou(
                                            sala, eu["arena_time"])
                                    break
                else:
                    await _sair_arena(ws, eu, avisar=False)
                    if tipo == "arena_criar":
                        nome = str(m.get("nome", "")).strip()[:28] or "Arena Bela City"
                        try:
                            modo = max(1, min(5, int(m.get("modo", 1))))
                            tempo = int(m.get("tempo", 5))
                            partidas = int(m.get("partidas", 5))
                        except (TypeError, ValueError):
                            modo, tempo, partidas = 1, 5, 5
                        if tempo not in (2, 3, 5, 10):
                            tempo = 5
                        if partidas not in (5, 8, 10):
                            partidas = 5
                        arma = str(m.get("arma", "ak47"))
                        if arma not in ARMAS_ARENA:
                            arma = "ak47"
                        # Mapa da arena (Amado 2026-12-22 19:20):
                        # arena1 = a de sempre, arena2 = Porto.
                        # Cliente velho nao manda: cai na arena1.
                        mapa = str(m.get("mapa", "arena1"))
                        if mapa not in ("arena1", "arena2"):
                            mapa = "arena1"
                        # Cada um por si (Amado 2026-12-26
                        # 02:30): todos contra todos, placar
                        # individual, renasce na arena.
                        # Cliente velho nao manda: times.
                        tipo_partida = "ffa" if str(
                            m.get("tipo_partida", "time")) == "ffa" \
                            else "time"
                        sid = _proxima_sala[0]
                        _proxima_sala[0] += 1
                        sala = {"id": sid, "nome": nome, "modo": modo,
                                "tipo": tipo_partida,
                                "tempo": tempo, "partidas": partidas,
                                "arma": arma, "mapa": mapa,
                                "senha": str(m.get("senha", ""))[:24],
                                "membros": {}, "placar_a": 0, "placar_b": 0,
                                "estado": "aguardando", "round": 1,
                                "contagem_fim": 0,
                                "fim": time.time() + tempo * 60}
                        salas_arena[sid] = sala
                        if tipo_partida == "ffa":
                            # Time unico por jogador: ninguem
                            # e amigo de ninguem.
                            time_jogador, slot = "F%d" % eu["id"], 0
                            asyncio.create_task(_fim_por_tempo_ffa(sid))
                        else:
                            time_jogador, slot = "A", 0
                    else:
                        try:
                            sid = int(m.get("sala", 0))
                        except (TypeError, ValueError):
                            sid = 0
                        sala = salas_arena.get(sid)
                        erro = None
                        if sala is None:
                            erro = "Essa sala não existe mais."
                        elif sala["senha"] and str(m.get("senha", "")) != sala["senha"]:
                            erro = "Senha errada."
                        elif len(sala["membros"]) >= sala["modo"] * 2:
                            erro = "Sala cheia."
                        if erro:
                            await ws.send(json.dumps(
                                {"tipo": "arena_erro", "msg": erro}))
                            await _mandar_salas(ws)
                            sala = None
                        elif sala.get("tipo") == "ffa":
                            time_jogador = "F%d" % eu["id"]
                            slot = len(sala["membros"])
                        else:
                            na = sum(1 for i in sala["membros"].values()
                                     if i["time"] == "A")
                            nb = len(sala["membros"]) - na
                            time_jogador = "A" if na <= nb else "B"
                            slot = na if time_jogador == "A" else nb
                    if sala is not None:
                        sala["membros"][ws] = {
                            "time": time_jogador, "slot": slot,
                            "vivo": True,
                            "nome": str(eu.get("usuario", "Jogador"))[:24],
                            "abates": 0, "mortes": 0}
                        eu["arena_id"] = sala["id"]
                        eu["arena_time"] = time_jogador
                        eu["arena_hp"] = 100
                        await ws.send(json.dumps({
                            "tipo": "arena_entrou", "sala": _sala_publica(sala),
                            "time": time_jogador, "slot": slot,
                            "estado": sala.get("estado", "jogando"),
                            "round": sala.get("round", 1),
                            "contagem": max(0, int(sala.get(
                                "contagem_fim", 0) - time.time())),
                            "membros": [
                                {"id": jogadores[w]["id"],
                                 "time": i["time"], "slot": i["slot"],
                                 "vivo": i.get("vivo", True),
                                 "nome": i.get("nome", "Jogador"),
                                 "abates": i.get("abates", 0),
                                 "mortes": i.get("mortes", 0)}
                                for w, i in sala["membros"].items()
                                if w in jogadores],
                            "restante": max(0, int(sala["fim"] - time.time()))}))
                        for outro in list(sala["membros"]):
                            if outro is not ws:
                                try:
                                    await outro.send(json.dumps({
                                        "tipo": "arena_jogador", "id": eu["id"],
                                        "time": time_jogador, "slot": slot,
                                        "nome": str(eu.get(
                                            "usuario", "Jogador"))[:24],
                                        "abates": 0, "mortes": 0}))
                                except Exception:
                                    pass
                        await _mandar_salas()
                        # Criador espera CONGELADO na arena ate o
                        # oponente/equipes entrarem (sala cheia):
                        # ai contagem de 10 s e libera o round 1.
                        if sala.get("estado") == "aguardando" and len(
                                sala["membros"]) >= (
                                2 if sala.get("tipo") == "ffa"
                                else sala["modo"] * 2):
                            sala["estado"] = "contagem"
                            sala["contagem_fim"] = time.time() + 10
                            await _avisar_sala(sala, {
                                "tipo": "arena_round",
                                "round": sala["round"],
                                "vencedor_round": "",
                                "placar_a": sala["placar_a"],
                                "placar_b": sala["placar_b"],
                                "contagem": 10})
                            asyncio.create_task(_liberar_round(
                                sala["id"], sala["round"]))
            elif tipo == "acao":
                # Tiro/murro/rolar/recarga/virada: repassa na hora
                # pros outros verem tracer/flash/som/animacao.
                acao = _texto_curto(m.get("acao"), 16)
                if acao not in ACOES:
                    continue
                agora = time.time()
                janela = [t for t in eu.get("acao_janela", []) if agora - t < 1.0]
                if len(janela) >= 30:
                    eu["acao_janela"] = janela
                    continue
                janela.append(agora)
                eu["acao_janela"] = janela
                msg = {"tipo": "acao", "id": eu["id"], "acao": acao}
                # Carimbo do dono: o outro solta a acao quando o
                # corpo renderizado chega nesse instante.
                try:
                    msg["tpos"] = max(0, int(m.get("tpos", 0)))
                except (TypeError, ValueError):
                    msg["tpos"] = 0
                if acao == "tiro":
                    # hit_pos (ix/iy/iz) + muzzle_pos (mx/my/mz):
                    # tracer exato no outro, sem pose do boneco.
                    # px/py/pz/ry/pitch/vyaw/vx/vy/vz/abaixado:
                    # estado do atirador p/ alinhar corpo e mira.
                    for chave in ("ix", "iy", "iz", "mx", "my", "mz",
                                  "px", "py", "pz"):
                        if chave in m:
                            msg[chave] = _num(m, chave)
                    for chave in ("nx", "ny", "nz", "ry", "pitch",
                                  "vyaw", "vx", "vy", "vz"):
                        msg[chave] = _num(m, chave, 60.0)
                    msg["abaixado"] = bool(m.get("abaixado", False))
                elif acao == "rolar":
                    clipe = _texto_curto(m.get("clipe"), 24)
                    msg["clipe"] = clipe if clipe in CLIPES_ROLL else "roll_fwd"
                elif acao == "murro":
                    clipe = _texto_curto(m.get("clipe"), 24)
                    msg["clipe"] = clipe if clipe in CLIPES_MURRO else "punch"
                elif acao == "pular":
                    msg["correndo"] = bool(m.get("correndo", False))
                elif acao == "virada":
                    clipe = _texto_curto(m.get("clipe"), 32)
                    if clipe not in CLIPES_VIRADA:
                        continue
                    msg["clipe"] = clipe
                    msg["yaw"] = _num(m, "yaw", 4.0)
                await _mandar_interesse(msg, eu)
            elif tipo == "telao_busca":
                consulta = str(m.get("q", "")).strip()[:120]
                if not consulta:
                    continue
                agora = time.time()
                janela = [t for t in eu.get("telao_busca_janela", [])
                          if agora - t < 60.0]
                if len(janela) >= 10:
                    await ws.send(json.dumps({
                        "tipo": "telao_erro",
                        "msg": "Muita busca seguida. Espera um pouquinho."}))
                    continue
                janela.append(agora)
                eu["telao_busca_janela"] = janela
                itens, erro = await asyncio.to_thread(
                    _buscar_youtube, consulta)
                if erro:
                    await ws.send(json.dumps(
                        {"tipo": "telao_erro", "msg": erro}))
                else:
                    await ws.send(json.dumps(
                        {"tipo": "telao_resultados", "itens": itens}))
            elif tipo == "telao_tocar":
                video_id = str(m.get("video_id", ""))
                if not _RE_VIDEO_ID.match(video_id):
                    continue
                agora = time.time()
                if agora - eu.get("telao_tocar_ultimo", 0) < 3.0:
                    continue
                eu["telao_tocar_ultimo"] = agora
                titulo = str(m.get("titulo", "Video")).strip()[:120] or "Video"
                telao_atual = {"video_id": video_id, "titulo": titulo,
                               "inicio": agora}
                await espalhar({"tipo": "telao_tocar", **telao_atual})
            elif tipo == "telao_parar":
                # SEMPRE espalha o parar, mesmo se o servidor
                # ja achava que estava parado (reiniciou e
                # perdeu o estado): quem ainda esta tocando
                # localmente precisa receber o parar, senao
                # fica tocando pra sempre (2026-12-20 22:49).
                telao_atual = None
                await espalhar({"tipo": "telao_tocar",
                                "video_id": "", "titulo": "",
                                "inicio": time.time()})
            elif tipo == "voz":
                # VOIP push-to-talk: valida tamanho/formato e taxa,
                # repassa so pra perto. Audio nunca e gravado.
                dados = m.get("dados")
                if not isinstance(dados, str) or not dados \
                        or len(dados) > VOZ_MAX_BASE64:
                    continue
                try:
                    bruto = base64.b64decode(dados, validate=True)
                except (ValueError, TypeError):
                    continue
                if not bruto or len(bruto) > 768:
                    continue
                if not _voz_permitida(eu):
                    continue
                try:
                    seq = int(m.get("seq", 0)) % 65536
                except (TypeError, ValueError):
                    seq = 0
                await espalhar_voz(
                    {"tipo": "voz", "id": eu["id"], "seq": seq,
                     "dados": dados},
                    ws, eu,
                )
    except websockets.ConnectionClosed:
        pass
    finally:
        if eu is not None:
            org_antes = eu.get("organizacao", "")
            if org_antes:
                await asyncio.to_thread(
                    banco.registrar_horas_organizacao, eu["id"],
                    int(time.monotonic()
                        - float(eu.get("org_inicio") or time.monotonic())))
            await _sair_arena(ws, eu)
            _grade_remover(ws, eu)
            jogadores.pop(ws, None)
            if org_antes:
                await _espalhar_organizacao({org_antes})
            if not jogadores:
                # Todo mundo saiu: telao desliga de vez, nao
                # fica video velho esperando o proximo entrar.
                telao_atual = None
            print(f"[-] {eu['usuario']} saiu ({len(jogadores)} online)", flush=True)
            # "saiu" so pra quem me via (os outros nem tem meu
            # boneco) e desfaz os elos de interesse dos dois lados.
            texto_saiu = json.dumps({"tipo": "saiu", "id": eu["id"]})
            await _enviar_grupos(
                {v: [("saiu", eu["id"], texto_saiu)]
                 for v in list(eu["visto_por"])})
            tarefa = eu.get("tarefa_envio")
            if tarefa is not None:
                tarefa.cancel()
            for v in list(eu["visto_por"]):
                outro = jogadores.get(v)
                if outro:
                    outro["perto"].discard(ws)
            for alvo_ws in list(eu["perto"]):
                outro = jogadores.get(alvo_ws)
                if outro:
                    outro["visto_por"].discard(ws)
            eu["perto"].clear()
            eu["visto_por"].clear()


async def main():
    hosts = [h.strip() for h in HOST.split(",") if h.strip()] or ["0.0.0.0"]
    async with websockets.serve(
        atender,
        hosts,
        PORTA,
        max_size=16384,
        ping_interval=20,
        ping_timeout=20,
        process_request=processar_http,
    ):
        print(
            f"Bela City servidor no ar em {','.join(hosts)}:{PORTA} "
            f"(banco: {banco.tipo})",
            flush=True,
        )
        await asyncio.Future()


if __name__ == "__main__":
    asyncio.run(main())
