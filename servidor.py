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
import urllib.parse
import urllib.request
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
# Arena PvP: salas em memoria (somem se o servidor reiniciar).
salas_arena = {}
_proxima_sala = [1]
ARMAS_ARENA = {"ak47", "ak_dourada", "g36c"}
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
        if len(itens) >= 10:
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
    return itens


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
            "tempo": sala["tempo"], "partidas": sala["partidas"],
            "arma": sala["arma"], "tem_senha": bool(sala["senha"]),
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
        elif sala.get("estado") == "jogando":
            # Um time ficou sem ninguem: partida acaba.
            if _membros_time(sala, "A") == 0:
                await _fim_arena(sala, "B")
            elif _membros_time(sala, "B") == 0:
                await _fim_arena(sala, "A")
    if avisar:
        await _mandar_salas()


async def _fim_arena(sala, vencedor):
    for ws in list(sala["membros"]):
        j = jogadores.get(ws)
        if j:
            j["arena_id"] = None
        try:
            await ws.send(json.dumps({
                "tipo": "arena_fim", "vencedor": vencedor,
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
        vencedor = "A" if sala["placar_a"] >= sala["placar_b"] else "B"
        await _fim_arena(sala, vencedor)
        return
    sala["estado"] = "jogando"
    await _avisar_sala(sala, {"tipo": "arena_round_inicio",
                              "round": round_num})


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


async def espalhar_perto(msg: dict, origem_ws, origem_pos):
    """Repassa so pra quem esta perto de quem fala (VOIP).

    Usa a ultima posicao conhecida de cada jogador. Quem ainda
    nao mandou posicao (acabou de logar) nao recebe voz.
    """
    if origem_pos is None:
        return
    texto = json.dumps(msg)
    mortos = []
    for ws, j in list(jogadores.items()):
        if ws is origem_ws:
            continue
        pos = j.get("pos")
        if pos is None:
            continue
        dist = math.dist(origem_pos, pos)
        if dist > VOZ_ALCANCE_M:
            continue
        try:
            await ws.send(texto)
        except Exception:
            mortos.append(ws)
    for ws in mortos:
        jogadores.pop(ws, None)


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
                eu = {"id": uid, "usuario": usuario, "visual": visual_conta,
                      "pos": None, "voz_tokens": VOZ_RAJADA,
                      "voz_ultimo": time.monotonic(), "arena_id": None,
                      "arena_time": "", "arena_hp": 100}
                jogadores[ws] = eu
                resposta = {"tipo": "login_ok", "id": uid,
                            "online": len(jogadores)}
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
                # Ultima posicao conhecida: e ela que decide quem
                # ouve a voz de quem (VOIP por proximidade).
                eu["pos"] = (_num(m, "x"), _num(m, "y"), _num(m, "z"))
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
                    # Arma equipada fora da arena (/teste): o outro ve.
                    arma = _texto_curto(m.get("arma"), 24)
                    msg["arma"] = arma if arma in ARMAS_ARENA else ""
                # Estado corpo/arma p/ outro ver igual: segurar/mirar/
                # abaixado/pitch/strafe/rolar/murro/virada/atirando.
                for chave_bool in ("mirando", "abaixado", "correndo",
                                   "atirando", "recarregando", "chao",
                                   "rolando", "murro", "morto", "nadando", "voando"):
                    msg[chave_bool] = bool(m.get(chave_bool, False))
                msg["pitch"] = max(-1.1, min(0.55, _num(m, "pitch", 2.0)))
                msg["vyaw"] = _num(m, "vyaw", 4.0)
                msg["fase"] = max(0.0, min(1.0, _num(m, "fase", 1.0)))
                msg["fase_armada"] = max(0.0, min(1.0, _num(m, "fase_armada", 1.0)))
                danca = _texto_curto(m.get("danca"), 24)
                msg["danca"] = danca if danca.startswith("danca_") else ""
                # Seq do pos: cliente ignora pacote atrasado.
                try:
                    msg["seq"] = max(0, int(m.get("seq", 0)))
                except (TypeError, ValueError):
                    msg["seq"] = 0
                for chave_vel in ("vx", "vy", "vz"):
                    msg[chave_vel] = _num(m, chave_vel, 60.0)
                roll_clip = _texto_curto(m.get("roll_clip"), 24)
                msg["roll_clip"] = roll_clip if roll_clip in CLIPES_ROLL else ""
                punch_clip = _texto_curto(m.get("punch_clip"), 24)
                msg["punch_clip"] = punch_clip if punch_clip in CLIPES_MURRO else ""
                virada = _texto_curto(m.get("virada"), 32)
                msg["virada"] = virada if virada in CLIPES_VIRADA else ""
                await espalhar(msg, menos=ws)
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
                            vencedor = ("A" if sala["placar_a"] >= sala["placar_b"]
                                        else "B")
                            await _fim_arena(sala, vencedor)
                        else:
                            try:
                                alvo_id = int(m.get("alvo", 0))
                            except (TypeError, ValueError):
                                alvo_id = 0
                            for outro_ws, info in list(sala["membros"].items()):
                                outro = jogadores.get(outro_ws)
                                if (outro and outro["id"] == alvo_id
                                        and info["time"] != eu["arena_time"]
                                        and info.get("vivo", True)):
                                    headshot = bool(m.get("headshot"))
                                    # Dano arena (Amado 19:22): corpo 10 (10 tiros), cabeca 100 (1 tiro).
                                    outro["arena_hp"] -= 100 if headshot else 10
                                    morreu = outro["arena_hp"] <= 0
                                    if morreu:
                                        outro["arena_hp"] = 0
                                        info["vivo"] = False
                                    aviso = {"tipo": "arena_dano",
                                             "atirador": eu["id"],
                                             "dano": 100 if headshot else 10,
                                             "alvo": alvo_id,
                                             "hp": outro["arena_hp"],
                                             "morreu": morreu,
                                             "headshot": headshot,
                                             "placar_a": sala["placar_a"],
                                             "placar_b": sala["placar_b"]}
                                    await _avisar_sala(sala, aviso)
                                    # Wipe do time alvo = round do
                                    # atirador (1x1: morreu, acabou).
                                    if morreu and _vivos_time(
                                            sala, info["time"]) == 0:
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
                        sid = _proxima_sala[0]
                        _proxima_sala[0] += 1
                        sala = {"id": sid, "nome": nome, "modo": modo,
                                "tempo": tempo, "partidas": partidas,
                                "arma": arma,
                                "senha": str(m.get("senha", ""))[:24],
                                "membros": {}, "placar_a": 0, "placar_b": 0,
                                "estado": "aguardando", "round": 1,
                                "contagem_fim": 0,
                                "fim": time.time() + tempo * 60}
                        salas_arena[sid] = sala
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
                        else:
                            na = sum(1 for i in sala["membros"].values()
                                     if i["time"] == "A")
                            nb = len(sala["membros"]) - na
                            time_jogador = "A" if na <= nb else "B"
                            slot = na if time_jogador == "A" else nb
                    if sala is not None:
                        sala["membros"][ws] = {"time": time_jogador,
                                               "slot": slot, "vivo": True}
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
                                 "vivo": i.get("vivo", True)}
                                for w, i in sala["membros"].items()
                                if w in jogadores],
                            "restante": max(0, int(sala["fim"] - time.time()))}))
                        for outro in list(sala["membros"]):
                            if outro is not ws:
                                try:
                                    await outro.send(json.dumps({
                                        "tipo": "arena_jogador", "id": eu["id"],
                                        "time": time_jogador, "slot": slot}))
                                except Exception:
                                    pass
                        await _mandar_salas()
                        # Criador espera CONGELADO na arena ate o
                        # oponente/equipes entrarem (sala cheia):
                        # ai contagem de 10 s e libera o round 1.
                        if sala.get("estado") == "aguardando" and len(
                                sala["membros"]) >= sala["modo"] * 2:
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
                if acao == "tiro":
                    # hit_pos (ix/iy/iz) + muzzle_pos (mx/my/mz):
                    # tracer exato no outro, sem pose do boneco.
                    for chave in ("ix", "iy", "iz", "mx", "my", "mz"):
                        if chave in m:
                            msg[chave] = _num(m, chave)
                    for chave in ("nx", "ny", "nz"):
                        msg[chave] = _num(m, chave, 2.0)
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
                await espalhar(msg, menos=ws)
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
                await espalhar_perto(
                    {"tipo": "voz", "id": eu["id"], "seq": seq,
                     "dados": dados},
                    ws, eu.get("pos"),
                )
    except websockets.ConnectionClosed:
        pass
    finally:
        if eu is not None:
            await _sair_arena(ws, eu)
            jogadores.pop(ws, None)
            if not jogadores:
                # Todo mundo saiu: telao desliga de vez, nao
                # fica video velho esperando o proximo entrar.
                telao_atual = None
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
