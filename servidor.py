#!/usr/bin/env python3
"""Servidor multiplayer do Bela City RP (leve, roda em VPS fraca ou Render free).

- Contas: registro/login com senha em hash PBKDF2 (nunca texto puro).
  * Se DATABASE_URL existir (Render Postgres), usa Postgres — as contas
    NÃO somem quando o serviço free dorme/acorda.
  * Sem DATABASE_URL, usa SQLite local (VPS/teste no computador).
  * Se DATABASE_URL existir mas estiver quebrada, o servidor PARA com erro
    em vez de cair calado pro SQLite efêmero e perder as contas depois.
- Chat: repassa SÓ o texto, sem nome (regra do Amado).
- Posição: repassa posição/rotação de cada jogador pros outros.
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
import hashlib
import hmac
import json
import os
import secrets
import sqlite3
import threading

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


def hash_senha(senha: str, sal: str) -> str:
    return hashlib.pbkdf2_hmac("sha256", senha.encode(), bytes.fromhex(sal), 120_000).hex()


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
                        "visual TEXT)"
                    )
                    # Banco antigo (sem a coluna): migra sem perder contas.
                    cur.execute(
                        "ALTER TABLE contas ADD COLUMN IF NOT EXISTS visual TEXT"
                    )
                    cur.execute(
                        "CREATE UNIQUE INDEX IF NOT EXISTS contas_usuario_lower_idx "
                        "ON contas (lower(usuario))"
                    )
            else:
                self.conn.execute(
                    "CREATE TABLE IF NOT EXISTS contas ("
                    "id INTEGER PRIMARY KEY, "
                    "usuario TEXT NOT NULL UNIQUE COLLATE NOCASE, "
                    "sal TEXT NOT NULL, hash TEXT NOT NULL, visual TEXT)"
                )
                colunas = [linha[1] for linha in
                           self.conn.execute("PRAGMA table_info(contas)")]
                if "visual" not in colunas:
                    self.conn.execute(
                        "ALTER TABLE contas ADD COLUMN visual TEXT")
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


banco = BancoContas()
jogadores = {}  # websocket -> {"id": int, "usuario": str, "visual": dict|None}

# Chaves de aparencia aceitas (as mesmas vars personagem_* do
# Configuracoes do jogo). Valor sempre texto curto; tatuagens sao
# sub-dicionarios regiao -> arte, tambem so texto curto.
CHAVES_VISUAL = {
    "genero", "pele", "cabelo", "cor_cabelo", "topo", "baixo", "calcado",
    "mascara", "cordao", "batom", "sombra",
    "masc_topo", "masc_baixo", "masc_calcado", "masc_cabelo", "masc_mascara",
}
CHAVES_VISUAL_DICT = {"tatuagens_fem", "tatuagens_masc"}


def _texto_curto(v, limite=40):
    return str(v)[:limite] if isinstance(v, str) else None


def sanitizar_visual(bruto):
    if not isinstance(bruto, dict):
        return None
    limpo = {}
    for chave in CHAVES_VISUAL:
        v = _texto_curto(bruto.get(chave))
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


async def espalhar(msg: dict, menos=None):
    texto = json.dumps(msg)
    mortos = []
    for ws in list(jogadores):
        if ws is menos:
            continue
        try:
            await ws.send(texto)
        except Exception:
            mortos.append(ws)
    for ws in mortos:
        jogadores.pop(ws, None)


async def atender(ws, *_args):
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
                eu = {"id": uid, "usuario": usuario, "visual": visual_conta}
                jogadores[ws] = eu
                resposta = {"tipo": "login_ok", "id": uid,
                            "online": len(jogadores)}
                if visual_conta:
                    # Roupa salva na conta: o cliente aplica ao entrar
                    # (vale reabrindo o jogo e em outro celular).
                    resposta["visual"] = visual_conta
                await ws.send(json.dumps(resposta))
                # Quem entra ve a roupa de quem ja estava online.
                for outro_ws, outro in list(jogadores.items()):
                    if outro_ws is not ws and outro.get("visual"):
                        await ws.send(json.dumps({
                            "tipo": "visual", "id": outro["id"],
                            "aparencia": outro["visual"],
                        }))
                print(f"[+] {usuario} entrou ({len(jogadores)} online)", flush=True)
            elif tipo == "chat":
                texto = str(m.get("texto", "")).strip()[:120]
                if texto:
                    await espalhar({"tipo": "chat", "texto": texto})
            elif tipo == "visual":
                visual = sanitizar_visual(m.get("aparencia"))
                if visual:
                    eu["visual"] = visual
                    await asyncio.to_thread(banco.salvar_visual, eu["id"], visual)
                    await espalhar(
                        {"tipo": "visual", "id": eu["id"], "aparencia": visual},
                        menos=ws,
                    )
            elif tipo == "pos":
                try:
                    msg = {"tipo": "pos", "id": eu["id"],
                           "x": float(m["x"]), "y": float(m["y"]),
                           "z": float(m["z"]), "ry": float(m.get("ry", 0))}
                except (KeyError, TypeError, ValueError):
                    continue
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
                await espalhar(msg, menos=ws)
    except websockets.ConnectionClosed:
        pass
    finally:
        if eu is not None:
            jogadores.pop(ws, None)
            print(f"[-] {eu['usuario']} saiu ({len(jogadores)} online)", flush=True)
            await espalhar({"tipo": "saiu", "id": eu["id"]})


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
