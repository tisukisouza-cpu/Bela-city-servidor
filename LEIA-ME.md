# Servidor Bela City RP — subir grátis no Render (sem cartão)

Servidor leve (Python + WebSocket): registro/login com senha em hash
(nunca texto puro), chat só com o texto sem nome, e posição dos
jogadores. No Render ele usa o **Postgres free** via `DATABASE_URL`,
então as contas **não somem quando o serviço dorme e acorda**.
Sem `DATABASE_URL` (VPS ou teste no computador), usa SQLite local.

> ⚠️ **Ainda NÃO está online.** Só fica online depois que o Amado criar
> as contas dele no GitHub e no Render e apertar Deploy (passos abaixo).
> Conta de hospedagem é pessoal: e-mail dele, senha dele, aceite dele.
> **Senha nunca passa pelo chat** — nem do GitHub, nem do Render, nem
> do banco. Depois do deploy, mandar só print e a URL `onrender.com`.

## Passo a passo pelo celular (uns 10 minutos)

### 1. GitHub — guardar os arquivos
1. Entrar em **github.com** e criar a conta com o teu e-mail
   (ou entrar, se já tiver).
2. Apertar **+** (canto de cima) → **New repository**.
3. Nome do repositório: `bela-city-servidor`. Pode deixar **Public**
   ou **Private** (os dois funcionam no Render). Apertar
   **Create repository**.
4. Na página do repositório vazio, apertar o link
   **uploading an existing file** (ou **Add file → Upload files**).
5. Descompactar o zip `bela-city-servidor-render.zip` no celular e
   selecionar **os arquivos de dentro dele** (não o zip inteiro —
   o GitHub não descompacta sozinho):
   `servidor.py`, `requirements.txt`, `render.yaml`, `LEIA-ME.md`
   e `Dockerfile`. Eles têm que ficar na **raiz** do repositório,
   sem pasta no meio — principalmente o `render.yaml`.
6. Apertar **Commit changes** e esperar terminar.

⚠️ Não subir nenhum arquivo `contas.db`, senha ou `DATABASE_URL`
pro GitHub. O Render entrega a senha do banco sozinho, escondida.

### 2. Render — ligar o servidor
1. Entrar em **render.com** → **Get Started** / **Sign Up**.
   O jeito mais fácil: **Sign up with GitHub** e autorizar.
   (Não pede cartão no plano free. Se pedir cartão em alguma tela,
   para e manda print antes de colocar qualquer coisa.)
2. No painel, apertar **New** → **Blueprint**.
3. Conectar o GitHub se pedir, escolher o repositório
   `bela-city-servidor` e apertar **Connect**.
4. O Render lê o `render.yaml` e mostra o que vai criar:
   - serviço web **bela-city-servidor** (free, região Virginia/EUA)
   - banco Postgres **bela-city-db** (free, mesma região)
   Conferir se os dois estão como **Free** e apertar
   **Deploy Blueprint**.
5. Esperar o build terminar (alguns minutos). Quando ficar
   **Live**, abrir a URL do serviço — algo como
   `https://bela-city-servidor.onrender.com` (se o nome já existir,
   o Render coloca um finalzinho diferente; vale a URL que aparecer
   no painel).
6. Teste rápido: abrir `SUA-URL/health` no navegador. Tem que
   aparecer `{"ok": true, ...}`.
7. **Mandar print do painel + a URL `onrender.com` aqui no chat.**
   Aí a gente liga o jogo nesse endereço (`wss://SUA-URL`) numa
   próxima rodada — sem compilar APK até o Amado mandar.

Se der erro no deploy, mandar print da tela de erro/logs que a gente
resolve junto. Erro conhecido: só pode existir **1 Postgres free**
por conta/workspace no Render — se já tiver outro banco free criado,
o Blueprint pode falhar; aí apaga o outro ou manda print.

## As regras do free (honesto, sem letra miúda escondida)

- **Dorme:** depois de **15 minutos sem tráfego** (ninguém jogando),
  o serviço free desliga pra economizar. Na primeira entrada depois
  disso, demora **cerca de 1 minuto pra acordar** — o jogador espera
  um pouco na tela de login, é normal nesse plano.
- **Contas não somem no sono:** elas ficam no Postgres, separado do
  serviço. Dormir/acordar/redeploy não apaga conta.
- **Mas o Postgres free EXPIRA em 30 dias** contados da criação do
  banco. Depois tem **14 dias de carência** pra fazer upgrade pago;
  se não fizer, o Render **apaga o banco e todas as contas**.
  Ou seja: esse free é pra **testar por um mês**, não pra sempre.
  Antes de vencer, a gente migra as contas pra uma VPS ou plano pago.
- Região **Virginia (EUA)**: é a mais perto do Brasil no Render,
  mas o ping vai ser maior que um servidor em São Paulo.
- Limites do free (memória, horas e banda) aguentam teste e começo
  com poucos jogadores — não centenas ao mesmo tempo.

## Arquivos deste pacote

- `servidor.py` — o servidor inteiro (WebSocket + `/health`)
- `requirements.txt` — dependências (`websockets` + `psycopg`)
- `render.yaml` — Blueprint: serviço free + Postgres free em Virginia,
  `DATABASE_URL` ligada automaticamente, health em `/health`
- `Dockerfile` — alternativa pra rodar em Docker/VPS
- `LEIA-ME.md` — este passo a passo

Na pasta de trabalho também existe `instalar_na_vps.sh` (não vai no
zip do Render): é pra quando migrar pra uma VPS de verdade, ligada
24h sem dormir — aí o banco volta a ser o SQLite local da VPS ou um
Postgres próprio, e as contas precisam ser migradas antes do free
expirar.

## Testado localmente em 2026-12-16

Com SQLite e com um Postgres real local (mesmo código do Render):
health `/health` OK, registro, usuário duplicado (inclusive com
maiúsculas diferentes), senha errada recusada, chat entre 2 clientes
sem nome, posição repassada com o id certo, e login funcionando
depois de reiniciar o servidor (conta persistiu nos dois bancos).
`DATABASE_URL` inválida faz o servidor parar com erro em vez de cair
calado num SQLite temporário e perder as contas depois.
