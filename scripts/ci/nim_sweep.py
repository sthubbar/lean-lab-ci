#!/usr/bin/env python3
"""NIM SWEEP, a free proving lane on the public mirror sthubbar/lean-lab-ci. Written by lrefresh 20261210 with Steve live.
Runs in .github/workflows/nim-sweep.yml, one matrix shard per job, so it adds no load to the PC. Kept in scripts/ci/ of the
Lean Lab folder; ci_mirror.py deploys it beside sweep.py, whose site discovery, compile and push helpers it imports.
  nim_sweep.py list N                     print every candidate file and its NIM shard
  nim_sweep.py shard I N OUTDIR RUNID     try up to NIM_SITES sorry sites of shard I of N, write OUTDIR/RUNID-I.json
  nim_sweep.py summary RUNID OUTDIR       read every nim-results/RUNID-*.json on sweep-results, write and push the summary
Per site: one chat request to NVIDIA NIM, the top rung of the model ladder, asking for a Lean 4 tactic block only; the reply
replaces that one sorry token and the copy is compiled with lake env lean. The site is kept only when the copy has no error,
the sorry token is gone and the reply holds no sorry, admit, axiom, native_decide, exact? or apply?. A failed site gets one
more request on the next rung. Pacing is hard: at most NIM_RPM requests a minute per job, 6 by default, since the NIM account
peaks near its 40 a minute limit from the PC lanes. Results use the tactic sweep item format, on branch sweep-results under
nim-results/, which sweep_import.py turns into sweepnim/ branches that the gate judges as lane SWEEP.
Its shard function hashes with a NIM salt and it skips declarations the tactic sweep already closed, so the two lanes
do not split the same files the same way or redo each other's finds.
THREE PROVIDERS, lrefresh 20261210 later the same night, Steve live: sites go round robin to NVIDIA NIM, Cloudflare Workers AI
gpt-oss-120b and OpenCode Zen deepseek-v4.1-flash-free through the opencode CLI, each paced at 6 requests a minute or less.
Cloudflare free tier is 10,000 neurons a day: 9000 a day over 8 cron runs and 2 shards gives NIM_CF_NEURONS 562 per shard, read
from usage.neurons. OpenCode Zen free models answer only through the CLI, at most 20 sites a run, NIM_OC_SITES 10 per shard.
A provider whose key env is empty prints a SKIP line and the rest go on. Items carry provider, and sweep_import.py labels branches
sweepnim/ for NVIDIA, sweepcf/ for Cloudflare and sweepoc/ for OpenCode.
FOURTH PROVIDER, lrefresh 20261211T1150Z: Cohere command-a-reasoning-08-2025 through its OpenAI compatible endpoint, secret
COHERE_API_KEY. The trial key allows 1,000 calls a month, so NIM_CO_CALLS caps requests at 2 per shard: 8 cron runs and 2 shards
make at most 32 a day, 992 in a 31 day month; hand dispatches count too. Cohere items go to sweepco/.
lrefresh 20261211T1830Z, Steve live: Cohere now on its native v2 chat API, message.content items, text only, thinking dropped.
FIFTH PROVIDER, Poe, OpenAI shaped at api.poe.com, secret POE_API_KEY. Free plan 300 points a day: before each call the balance is read
from usage/current_balance and a model is used only when the balance covers its expected cost, which starts at NIM_POE_EXPECT and becomes
the points the last call of that model used. Model order gemma-4-31b, gemma-4-26b-a4b-el: lexec w1a 20261214 scanned all 287 Poe ids with the free key, 282 gave 402 subscription_required and only gemma-4-31b, gemma-4-26b-a4b-el, nova-micro-1.0, nova-lite-1.0 and nova-lite-2 answered; gemma-4-31b proved the test lemma. Poe items go to sweeppo/.
SIXTH PROVIDER, lrefresh 20261214T1800Z: Requesty router.requesty.ai, OpenAI shaped, secret REQUESTY_API_KEY. Only the price 0 models, 200
requests a day per key and 20 a minute: NIM_RQ_CALLS 10 per shard, 8 cron runs and 2 shards make at most 160 a day, room left for hand runs.
Model order NIM_RQ_MODELS, gemma-4-31b-it then nemotron-3-ultra-550b-a55b: in the 12-14 test gemma gave the bare tactic exact pow_two_nonneg (a + b)
in 8 s, nemotron ultra in 17 s gave a whole file with imports and the theorem line, which fails at a sorry site, so it is the retry rung. Requesty items go to sweeprq/.
SEVENTH PROVIDER, lrefresh 20261214T1800Z: Alibaba DashScope Model Studio, Singapore, OpenAI compatible mode, secret DASHSCOPE_API_KEY. The free
quota is about 1M tokens per model for 90 days and a model WITHOUT free quota bills Steve's PayPal, so models come ONLY from NIM_DS_MODELS, the
free quota models Steve set to Stop-on-Exhaust Free Only; an empty list logs SKIP. NIM_DS_CALLS 2 per shard, the start model rotates by file hash
so tokens spread over the list, and a quota or free tier error drops that model for the run. DashScope items go to sweepds/.
EIGHTH PROVIDER, lrefresh 20261214T2330Z: Volcengine Ark, Beijing, OpenAI compatible /api/v3, secret VOLCENGINE_API_KEY. Ark gives free
tokens per model on Doubao and DeepSeek models, but a call past the free tokens bills the account unless that model's free only limit
is on, so models come ONLY from NIM_VK_MODELS, repo variable VOLC_FREE_MODELS, and there is never a default; an empty list logs SKIP.
NIM_VK_CALLS 2 per shard, start model rotated by file hash, and a quota, overdue or limit error drops that model for the run.
Volcengine items go to sweepvk/.
NIM_MAX_TOKENS and NIM_CTX_CHARS, lrefresh 20261214T1800Z: a self hosted vLLM server rejects max_tokens over its context, so the Kaggle and
Modal lanes set them; the defaults keep the old 32768 and 40000.
Declarations an earlier nim-sweep run already closed are skipped too, so a closed site is not sent again before the gate judges it."""
import hashlib, json, os, re, signal, subprocess, sys, tempfile, time, urllib.error, urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sweep as SW
API = os.environ.get("NIM_API") or "https://integrate.api.nvidia.com/v1/chat/completions"  # NIM_API: kaggle lane points this at its local vLLM server
# Rungs of RUNS/model_ladder.json, PC side, with the leading nvidia/ dropped; ultra is an OpenClaw name, the API gets high.
RUNGS = [tuple(r.split(":")) for r in os.environ.get("NIM_RUNGS", "z-ai/glm-5.3-flash:high,nvidia/nemotron-3.5-super-vl-120b-a12b:high").split(",") if r]
RPM = int(os.environ.get("NIM_RPM", "6")); MAX_SITES = int(os.environ.get("NIM_SITES", "10"))
DEADLINE = int(os.environ.get("NIM_DEADLINE", "13800"))  # no new site after 230 min of the 300 min job
CTX_CHARS = int(os.environ.get("NIM_CTX_CHARS", "40000"))  # about 12k tokens of file context
MAX_TOK = int(os.environ.get("NIM_MAX_TOKENS", "32768"))
BAD = re.compile(r"\bsorry\b|\badmit\b|\baxiom\b|native_decide|exact\?|apply\?|\bset_option\b")
STATS = {"requests": 0, "http429": 0, "http_other": 0, "empty": 0, "tried": 0, "compiled": 0, "closed_sites": 0, "closed_decls": 0}
PROVS = ("nvidia", "cloudflare", "opencode", "cohere", "poe", "requesty", "dashscope", "volcengine")
PS = {k: {"sites": 0, "compiled": 0, "closed": 0, "requests": 0, "errors": 0, "http429": 0, "neurons": 0, "points": 0, "tokens": 0} for k in PROVS}
CF_MODEL = "@cf/openai/gpt-oss-120b"; CF_NEURONS = int(os.environ.get("NIM_CF_NEURONS", "1125")); CF_LAST = [0.0]
# CF BUDGET PER RUN, lrefresh 20261211T1900Z: test run 48845066570 spent 681 neurons on ONE call against 562 a shard, so 16 shards a day
# would pass the 10,000 free. Now 9000 / 8 runs = 1125 a run goes to ONE shard, run id parity, and a call is made only when the neurons
# spent plus the last call's cost stay inside it.
def cf_ok(): return CF_NEURONS > 0 and PS["cloudflare"]["neurons"] + CF_LAST[0] <= CF_NEURONS
OC_MODEL = "opencode/deepseek-v4.1-flash-free"; OC_SITES = int(os.environ.get("NIM_OC_SITES", "10")); OC_BIN = os.environ.get("OPENCODE_BIN", "opencode")
CO_API = "https://api.cohere.com/v2/chat"; CO_MODEL = "command-a-reasoning-08-2025"; CO_CALLS = int(os.environ.get("NIM_CO_CALLS", "2"))
POE_API = "https://api.poe.com/v1/chat/completions"; POE_BAL = "https://api.poe.com/usage/current_balance"
POE_MODELS = [m for m in os.environ.get("NIM_POE_MODELS", "gemma-4-31b,gemma-4-26b-a4b-el").split(",") if m]
POE_COST = {m: float(os.environ.get("NIM_POE_EXPECT", "3")) for m in POE_MODELS}; POE_LAST = [None]
RQ_API = "https://router.requesty.ai/v1/chat/completions"
# REQUESTY RUNG, lclose 20261215T0145Z: nemotron-3-ultra-550b-a55b spent all 8000 max_tokens on hidden reasoning and returned 0 chars in
# 263 s and 142 s, reasoning_effort low ignored; 16000 tokens would pass the 300 s timeout. Dropped; gemma alone until a better free prover.
RQ_MODELS = [m for m in os.environ.get("NIM_RQ_MODELS", "google/gemma-4-31b-it").split(",") if m]
RQ_CALLS = int(os.environ.get("NIM_RQ_CALLS", "10"))
DS_API = "https://dashscope-intl.aliyuncs.com/compatible-mode/v1/chat/completions"
DS_MODELS = [m.strip() for m in os.environ.get("NIM_DS_MODELS", "").split(",") if m.strip()]  # free quota models only, never a default
DS_CALLS = int(os.environ.get("NIM_DS_CALLS", "2")); DS_DEAD = set()
VK_API = "https://ark.cn-beijing.volces.com/api/v3/chat/completions"
VK_MODELS = [m.strip() for m in os.environ.get("NIM_VK_MODELS", "").split(",") if m.strip()]  # free token models only, never a default
VK_CALLS = int(os.environ.get("NIM_VK_CALLS", "2")); VK_DEAD = set()
OAI = {"requesty": (RQ_API, "REQUESTY_API_KEY"), "dashscope": (DS_API, "DASHSCOPE_API_KEY"), "volcengine": (VK_API, "VOLCENGINE_API_KEY")}
FREE_ONLY = {"dashscope": (DS_MODELS, DS_DEAD, "NIM_DS_MODELS"), "volcengine": (VK_MODELS, VK_DEAD, "NIM_VK_MODELS")}  # allowlist providers
CAPS = {"requesty": RQ_CALLS, "dashscope": DS_CALLS, "volcengine": VK_CALLS}
SENTS = {k: [] for k in PROVS}; SENT = SENTS["nvidia"]
def live():
    """providers with a key and budget left; a missing key gives one SKIP line per provider"""
    out = []; only = os.environ.get("NIM_ONLY", "").strip()  # ONE PROVIDER RUN, lrefresh 20261231T1400Z, from the dispatch input provider
    for k, env in (("nvidia", ("NVIDIA_API_KEY",)), ("cloudflare", ("CLOUDFLARE_API_TOKEN", "CLOUDFLARE_ACCOUNT_ID")), ("opencode", ("OPENCODE_API_KEY",)), ("cohere", ("COHERE_API_KEY",)), ("poe", ("POE_API_KEY",)),
                      ("requesty", ("REQUESTY_API_KEY",)), ("dashscope", ("DASHSCOPE_API_KEY",)), ("volcengine", ("VOLCENGINE_API_KEY",))):
        if only and k != only: continue
        miss = [e for e in env if not os.environ.get(e)]
        if miss:
            if k not in SKIPPED: SKIPPED.add(k); summary_line(f"NIM PROVIDER SKIP {k}: env {' '.join(miss)} empty")
            continue
        if k == "cloudflare" and not cf_ok(): continue
        if k == "opencode" and PS[k]["sites"] >= OC_SITES: continue
        if k == "cohere" and PS[k]["requests"] >= CO_CALLS: continue
        if k == "poe" and POE_LAST[0] is not None and POE_LAST[0] < min(POE_COST.values()): continue
        if k == "requesty" and PS[k]["requests"] >= RQ_CALLS: continue
        if k in FREE_ONLY:
            ml, dead, var = FREE_ONLY[k]
            if not [m for m in ml if m not in dead]:
                if k + "-models" not in SKIPPED: SKIPPED.add(k + "-models"); summary_line(f"NIM PROVIDER SKIP {k}: {var} lists no free quota model left")
                continue
            if PS[k]["requests"] >= CAPS[k]: continue
        out.append(k)
    return out
SKIPPED = set()
def say(s): print(s, flush=True)
def summary_line(s):
    say(s); f = os.environ.get("GITHUB_STEP_SUMMARY")
    if f:
        with open(f, "a", encoding="utf-8") as fh: fh.write(s + "\n\n")
def nim_shard(p, n): return int(hashlib.sha1(("nim-sweep:" + p).encode()).hexdigest(), 16) % n
def pace(prov="nvidia"):
    """hard cap per provider: never more than RPM request starts in any 60 s, and at least 60/RPM s apart"""
    SENT = SENTS[prov]
    # lpurr 20261215T0620Z: Requesty free models answered 429 on 6 of 9 calls in run 49448342994 with both shards at 6 a minute each; Requesty gets its own pace NIM_RQ_RPM, default 2 a minute per shard (its cap of 10 calls a shard costs 5 minutes)
    rpm = int(os.environ.get("NIM_RQ_RPM", "2")) if prov == "requesty" else RPM
    while True:
        t = time.time(); recent = [x for x in SENT if t - x < 60]
        gap = (SENT[-1] + 60.0 / rpm - t) if SENT else 0
        if len(recent) < rpm and gap <= 0: break
        time.sleep(max(0.5, gap, (recent[0] + 60 - t) if len(recent) >= rpm else 0))
    SENT.append(time.time())
def ask(model, effort, prompt):
    """one streamed chat request, read the way free_think.py reads NIM: text deltas, or Mistral content chunk lists. Returns text, error"""
    key = os.environ.get("NVIDIA_API_KEY", "")
    if not key: return "", "no NVIDIA_API_KEY"
    body = {"model": model, "messages": [{"role": "user", "content": prompt}], "max_tokens": MAX_TOK, "stream": True}
    if effort and effort != "none": body["reasoning_effort"] = effort
    for tries in range(2):
        pace("nvidia"); STATS["requests"] += 1; PS["nvidia"]["requests"] += 1
        req = urllib.request.Request(API, data=json.dumps(body).encode(), headers={"Authorization": "Bearer " + key,
                                     "Content-Type": "application/json", "User-Agent": "Mozilla/5.0 LeanLab nim-sweep"})
        try:
            out, fin, t0 = [], "", time.time()
            with urllib.request.urlopen(req, timeout=300) as r:
                for raw in r:
                    l = raw.decode("utf-8", "replace").strip()
                    if not l.startswith("data:") or l == "data: [DONE]": continue
                    try: c = json.loads(l[5:])
                    except ValueError: continue
                    if c.get("error"): return "", "stream error " + str(c["error"])[:120]
                    for ch in c.get("choices") or []:
                        d = ch.get("delta") or {}; fin = ch.get("finish_reason") or fin
                        if isinstance(d.get("content"), list):
                            out += [p.get("text") or "" for p in d["content"] if p.get("type") == "text"]
                        else: out.append(d.get("content") or "")
                    if time.time() - t0 > 900: return "", "over 15 min, cut"
            txt = "".join(out).strip()
            if not txt: STATS["empty"] += 1; return "", f"empty answer, finish {fin or 'none'}"
            return txt, None
        except urllib.error.HTTPError as e:
            msg = e.read().decode("utf-8", "replace")[:160].replace(key, "KEY")
            if e.code == 429:
                STATS["http429"] += 1; PS["nvidia"]["http429"] += 1; say(f"NIM 429 on {model}, wait 60 s"); time.sleep(60); continue
            STATS["http_other"] += 1; return "", f"HTTP {e.code} {msg}"
        except Exception as e: return "", f"{type(e).__name__} {str(e)[:120]}".replace(key, "KEY")
    return "", "429 twice"
def ask_cf(prompt):
    """one Cloudflare Workers AI request, OpenAI shaped, not streamed; usage.neurons counts against the run budget"""
    tok, acct = os.environ.get("CLOUDFLARE_API_TOKEN", ""), os.environ.get("CLOUDFLARE_ACCOUNT_ID", "")
    url = f"https://api.cloudflare.com/client/v4/accounts/{acct}/ai/v1/chat/completions"
    body = {"model": CF_MODEL, "messages": [{"role": "user", "content": prompt}], "max_tokens": 8000}
    for tries in range(2):
        pace("cloudflare"); STATS["requests"] += 1; PS["cloudflare"]["requests"] += 1
        req = urllib.request.Request(url, data=json.dumps(body).encode(), headers={"Authorization": "Bearer " + tok, "Content-Type": "application/json", "User-Agent": "LeanLab nim-sweep"})
        try:
            with urllib.request.urlopen(req, timeout=300) as r: j = json.loads(r.read())
            us = j.get("usage") or {}; CF_LAST[0] = float(us.get("neurons") or 0); PS["cloudflare"]["neurons"] += CF_LAST[0]
            ch = (j.get("choices") or [{}])[0]; msg = ch.get("message") or {}
            c = msg.get("content")
            if isinstance(c, list): c = "".join(x.get("text") or "" for x in c if isinstance(x, dict))
            txt = (c or "").strip()
            if not txt: STATS["empty"] += 1; return "", f"empty answer, finish {ch.get('finish_reason') or 'none'}"
            return txt, None
        except urllib.error.HTTPError as e:
            m = e.read().decode("utf-8", "replace")[:160].replace(tok, "KEY").replace(acct, "ACCT")
            if e.code == 429: STATS["http429"] += 1; PS["cloudflare"]["http429"] += 1; time.sleep(60); continue
            STATS["http_other"] += 1; return "", f"HTTP {e.code} {m}"
        except Exception as e: return "", f"{type(e).__name__} {str(e)[:120]}".replace(tok, "KEY").replace(acct, "ACCT")
    return "", "429 twice"
def ask_co(prompt):
    """one Cohere request on the OpenAI compatible endpoint, not streamed; every request counts against NIM_CO_CALLS, trial 1,000 a month"""
    key = os.environ.get("COHERE_API_KEY", "")
    if not key: return "", "no COHERE_API_KEY"
    body = {"model": CO_MODEL, "messages": [{"role": "user", "content": prompt}], "max_tokens": 8000}
    for tries in range(2):
        if PS["cohere"]["requests"] >= CO_CALLS: return "", f"cohere call cap {CO_CALLS} reached"
        pace("cohere"); STATS["requests"] += 1; PS["cohere"]["requests"] += 1
        req = urllib.request.Request(CO_API, data=json.dumps(body).encode(), headers={"Authorization": "Bearer " + key, "Content-Type": "application/json", "User-Agent": "LeanLab nim-sweep"})
        try:
            with urllib.request.urlopen(req, timeout=300) as r: j = json.loads(r.read())
            c = (j.get("message") or {}).get("content")  # v2: a list of items, type thinking or text; only text is the answer
            if isinstance(c, list): c = "".join(x.get("text") or "" for x in c if isinstance(x, dict) and x.get("type") == "text")
            txt = (c or "").strip()
            if not txt: STATS["empty"] += 1; return "", f"empty answer, finish {j.get('finish_reason') or 'none'}"
            return txt, None
        except urllib.error.HTTPError as e:
            m = e.read().decode("utf-8", "replace")[:160].replace(key, "KEY")
            if e.code == 429: STATS["http429"] += 1; PS["cohere"]["http429"] += 1; time.sleep(60); continue
            STATS["http_other"] += 1; return "", f"HTTP {e.code} {m}"
        except Exception as e: return "", f"{type(e).__name__} {str(e)[:120]}".replace(key, "KEY")
    return "", "429 twice"
def poe_balance():
    key = os.environ.get("POE_API_KEY", "")
    try:
        req = urllib.request.Request(POE_BAL, headers={"Authorization": "Bearer " + key, "User-Agent": "LeanLab nim-sweep"})
        with urllib.request.urlopen(req, timeout=60) as r: b = json.loads(r.read()).get("current_point_balance")
        POE_LAST[0] = float(b); return POE_LAST[0]
    except Exception as e: say(f"NIM POE balance read failed: {type(e).__name__} {str(e)[:100]}".replace(key, "KEY")); return None
def ask_poe(model, prompt):
    """one Poe request, OpenAI shaped, not streamed; the first model in order from model whose expected cost the balance covers"""
    key = os.environ.get("POE_API_KEY", "")
    bal = poe_balance()
    if bal is None: return "", "poe balance unreadable, no call", model
    order = POE_MODELS[POE_MODELS.index(model):] if model in POE_MODELS else POE_MODELS
    pick = next((m for m in order if POE_COST[m] <= bal), None)
    if not pick: return "", f"poe balance {bal:.0f} under the expected cost of every model", model
    body = {"model": pick, "messages": [{"role": "user", "content": prompt}], "max_tokens": 8000}
    pace("poe"); STATS["requests"] += 1; PS["poe"]["requests"] += 1
    req = urllib.request.Request(POE_API, data=json.dumps(body).encode(), headers={"Authorization": "Bearer " + key, "Content-Type": "application/json", "User-Agent": "LeanLab nim-sweep"})
    try:
        with urllib.request.urlopen(req, timeout=300) as r: j = json.loads(r.read())
        err = None
    except urllib.error.HTTPError as e:
        j = {}; err = f"HTTP {e.code} {e.read().decode('utf-8', 'replace')[:160]}".replace(key, "KEY")
        if e.code == 429: STATS["http429"] += 1; PS["poe"]["http429"] += 1
        else: STATS["http_other"] += 1
    except Exception as e: j = {}; err = f"{type(e).__name__} {str(e)[:120]}".replace(key, "KEY")
    after = poe_balance()
    if after is not None:
        used = max(0.0, bal - after); PS["poe"]["points"] += used
        if not err: POE_COST[pick] = max(1.0, used)
        summary_line(f"NIM POE {pick} used {used:.0f} points, balance {after:.0f}")
    if err: return "", err, pick
    ch = (j.get("choices") or [{}])[0]; c = (ch.get("message") or {}).get("content")
    if isinstance(c, list): c = "".join(x.get("text") or "" for x in c if isinstance(x, dict) and x.get("type", "text") == "text")
    txt = (c or "").strip()
    if not txt: STATS["empty"] += 1; return "", f"empty answer, finish {ch.get('finish_reason') or 'none'}", pick
    return txt, None, pick
def ask_oai(prov, model, prompt):
    """one OpenAI shaped request to requesty, dashscope or volcengine, not streamed; text content only, reasoning_content dropped; a call cap per shard.
    A dashscope quota or free tier refusal drops that model for the run, so a paid model is never tried in its place."""
    url, env = OAI[prov]; key = os.environ.get(env, "")
    if not key: return "", f"no {env}"
    cap = CAPS[prov]
    body = {"model": model, "messages": [{"role": "user", "content": prompt}], "max_tokens": 8000}
    for tries in range(2):
        if PS[prov]["requests"] >= cap: return "", f"{prov} call cap {cap} reached"
        pace(prov); STATS["requests"] += 1; PS[prov]["requests"] += 1
        req = urllib.request.Request(url, data=json.dumps(body).encode(), headers={"Authorization": "Bearer " + key, "Content-Type": "application/json", "User-Agent": "LeanLab nim-sweep"})
        try:
            with urllib.request.urlopen(req, timeout=300) as r: j = json.loads(r.read())
            us = j.get("usage") or {}; PS[prov]["tokens"] += int(us.get("total_tokens") or 0)
            ch = (j.get("choices") or [{}])[0]; c = (ch.get("message") or {}).get("content")
            if isinstance(c, list): c = "".join(x.get("text") or "" for x in c if isinstance(x, dict) and x.get("type", "text") == "text")
            txt = (c or "").strip()
            if not txt: STATS["empty"] += 1; return "", f"empty answer, finish {ch.get('finish_reason') or 'none'}"
            return txt, None
        except urllib.error.HTTPError as e:
            m = e.read().decode("utf-8", "replace")[:200].replace(key, "KEY")
            if e.code == 429 and "quota" not in m.lower(): STATS["http429"] += 1; PS[prov]["http429"] += 1; time.sleep(60); continue
            if prov == "dashscope" and re.search(r"quota|free ?tier|FreeTierOnly|Arrearage|exhaust", m, re.I): DS_DEAD.add(model)
            if prov == "volcengine" and (e.code in (401, 402, 403, 404) or re.search(r"quota|free|Overdue|Arrearage|exhaust|SetLimitExceeded|InsufficientBalance|ModelNotOpen|NotActivated", m, re.I)): VK_DEAD.add(model)
            STATS["http_other"] += 1; return "", f"HTTP {e.code} {m}"
        except Exception as e: return "", f"{type(e).__name__} {str(e)[:120]}".replace(key, "KEY")
    return "", "429 twice"
ANSI = re.compile(r"\x1b\[[0-9;?]*[ -/]*[@-~]")
def ask_oc(prompt):
    """one OpenCode Zen free model answer through the opencode CLI in an empty temp dir, 300 s cap, small model set to the same free model"""
    key = os.environ.get("OPENCODE_API_KEY", "")
    pace("opencode"); STATS["requests"] += 1; PS["opencode"]["requests"] += 1
    d = tempfile.mkdtemp(prefix="oc-")
    json.dump({"$schema": "https://opencode.ai/config.json", "model": OC_MODEL, "small_model": OC_MODEL}, open(os.path.join(d, "opencode.json"), "w"))
    try: p = subprocess.Popen([OC_BIN, "run", "-m", OC_MODEL, prompt], cwd=d, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    except OSError as e: return "", f"opencode did not start: {e}"
    try: so, se = p.communicate(timeout=300)
    except subprocess.TimeoutExpired:
        try: os.killpg(p.pid, signal.SIGKILL)
        except OSError: pass
        p.communicate(); return "", "opencode over 300 s"
    out = ANSI.sub("", so.decode("utf-8", "replace")); err = ANSI.sub("", se.decode("utf-8", "replace"))
    if key: out, err = out.replace(key, "KEY"), err.replace(key, "KEY")
    if "```" not in out and not out.strip():
        return "", f"opencode rc {p.returncode} no answer: {' '.join(err.split())[-160:]}"
    return out.strip(), None
def context(lines, lo, hi, site):
    head = "\n".join(lines[:lo]); dec = list(lines[lo:hi + 1]); dec[site - lo] = dec[site - lo] + "  -- <<< PROVE THIS sorry"
    if len(head) > CTX_CHARS: head = "\n".join(lines[:40])[:6000] + "\n-- ... file text cut ...\n" + head[-(CTX_CHARS - 6000):]
    return head, "\n".join(dec)
def prompt_for(path, lines, lo, hi, site, kind, prev):
    head, dec = context(lines, lo, hi, site)
    p = (f"You are proving one goal in a Lean 4 file that uses Mathlib. File {path}.\n\nFile text before the declaration:\n```lean\n{head}\n```\n\n"
         f"The declaration, the marked sorry is the one to replace:\n```lean\n{dec}\n```\n\n"
         "Reply with ONLY a Lean 4 tactic block that proves the goal at the marked sorry, inside one ```lean code block, with no `by` "
         "at the start and no other text. Never use sorry, admit, axiom, native_decide, exact?, apply? or set_option. "
         "Do not restate the theorem. Use only names from Mathlib and the file above.")
    if prev: p += f"\n\nAn earlier attempt failed with this Lean error, avoid it:\n{prev[:1500]}"
    return p
def extract(txt):
    m = re.findall(r"```(?:lean4?|)\s*\n(.*?)```", txt, re.S)
    t = (m[-1] if m else txt).strip("\n")
    # PROVER FORMAT, lrefresh 20261214T1800Z: prover models, DeepSeek-Prover on Kaggle, Goedel on Modal, nemotron ultra on Requesty, answer with
    # imports and the whole theorem; keep only the proof after the first := by of the first theorem, lemma or example line
    _ls = t.split("\n"); _k = next((j for j, l in enumerate(_ls) if re.match(r"\s*(?:theorem|lemma|example)\b", l)), None)
    if _k is not None:
        _rest = "\n".join(_ls[_k:]); _mm = re.search(r":=\s*by\b", _rest)
        if _mm: t = _rest[_mm.end():].strip("\n") if _rest[_mm.end():].strip() else t
    t = re.sub(r"^\s*by\s*\n", "", t); t = re.sub(r"^\s*by\s+", "", t) if "\n" not in t.strip() else t
    ls = [l.rstrip() for l in t.split("\n") if l.strip()]
    if not ls: return None
    base = min(len(l) - len(l.lstrip()) for l in ls)
    return [l[base:] for l in ls]
def substitute(line, col, kind, tac):
    """new text for the site line; one line tactic stays inline as sweep.put does, more lines go below at a deeper indent"""
    after = line[col + 5:]
    if len(tac) == 1: return line[:col] + ("by " if kind == "term" else "") + tac[0] + after
    if after.strip(): return None
    pre = line[:col].rstrip() if kind != "block" else ""
    ind = (len(line) - len(line.lstrip()) + 2) if kind != "block" else col
    if kind == "block": return "\n".join(" " * ind + t for t in tac)
    return pre + (" by" if kind == "term" else "") + "\n" + "\n".join(" " * ind + t for t in tac)
def tactic_closed():
    """declarations the tactic sweep already closed, read from its results on sweep-results, so this lane does not redo them"""
    got = set()
    if SW.git("fetch", "-q", "--depth", "1", "origin", "+refs/heads/sweep-results:refs/remotes/origin/sweep-results")[0]: return got
    names = SW.git("ls-tree", "--name-only", "refs/remotes/origin/sweep-results", "results/")[1].split()
    names += SW.git("ls-tree", "--name-only", "refs/remotes/origin/sweep-results", "nim-results/")[1].split()  # earlier nim closes too
    for nm in names:
        if not re.match(r"(nim-)?results/\d+-\d+\.json$", nm): continue
        try: j = json.loads(SW.git("show", f"refs/remotes/origin/sweep-results:{nm}")[1])
        except ValueError: continue
        got |= {(x["file"], x["declaration"]) for x in j.get("items", [])}
    return got
def try_site(path, lines, ds, base_ok, i, site, tmp, prov="nvidia"):
    """nvidia gets the top rung, then the next rung once; cloudflare, opencode and cohere get one request, then one more with the Lean error"""
    col, kind, d = site; lo, hi = SW.dec_range(ds, d, len(lines)); prev = None
    _ds = [m for m in DS_MODELS if m not in DS_DEAD]; _o = nim_shard(path, len(_ds)) if _ds else 0
    _vk = [m for m in VK_MODELS if m not in VK_DEAD]; _ov = nim_shard(path, len(_vk)) if _vk else 0
    tries = ([(m, e) for m, e in RUNGS[:2]] if prov == "nvidia" else [(m, "") for m in POE_MODELS[:2]] if prov == "poe"
             else [(m, "") for m in RQ_MODELS[:2]] if prov == "requesty" else [(m, "") for m in (_ds[_o:] + _ds[:_o])[:2]] if prov == "dashscope"
             else [(m, "") for m in (_vk[_ov:] + _vk[:_ov])[:2]] if prov == "volcengine"
             else [({"cloudflare": CF_MODEL, "cohere": CO_MODEL}.get(prov, OC_MODEL), "")] * 2)
    PS[prov]["sites"] += 1
    for r, (model, effort) in enumerate(tries):
        if prov == "cloudflare" and not cf_ok(): break
        if prov == "cohere" and PS[prov]["requests"] >= CO_CALLS: break
        if prov == "requesty" and PS[prov]["requests"] >= RQ_CALLS: break
        if prov == "dashscope" and (PS[prov]["requests"] >= DS_CALLS or model in DS_DEAD): break
        if prov == "volcengine" and (PS[prov]["requests"] >= VK_CALLS or model in VK_DEAD): break
        pr = prompt_for(path, lines, lo, hi, i, kind, prev)
        if prov == "poe": txt, err, model = ask_poe(model, pr)
        elif prov in OAI: txt, err = ask_oai(prov, model, pr)
        else: txt, err = ask(model, effort, pr) if prov == "nvidia" else ask_cf(pr) if prov == "cloudflare" else ask_co(pr) if prov == "cohere" else ask_oc(pr)
        tag = f"{prov} {model.split('/')[-1]}" + (f" {effort}" if effort else "")
        if err: PS[prov]["errors"] += 1
        if err: prev = None; summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} no answer, {err}"); continue
        tac = extract(txt)
        if not tac or any(BAD.search(t) for t in tac):
            prev = "the reply was empty or used a banned word"; summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} banned or empty reply"); continue
        new = substitute(lines[i], col, kind, tac)
        if new is None: summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} multi line reply at an inline site"); prev = "reply must be one line here"; continue
        trial = list(lines); trial[i] = new
        cp = os.path.join(tmp, "Nim_" + re.sub(r"\W", "_", path) + ".lean"); os.makedirs(tmp, exist_ok=True)
        open(cp, "w", encoding="utf-8").write("\n".join(trial))
        m = SW.compile_(cp)
        if m is None: summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} compile over the cap"); prev = "compile timed out"; continue
        errs = [tx for ln, sv, tx in m if sv == "error"]
        if errs:
            prev = " ".join(errs[0].split()); summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} error, {prev[:160]}"); continue
        STATS["compiled"] += 1; PS[prov]["compiled"] += 1
        nds = SW.decls(SW.mask("\n".join(trial).split("\n")))
        closed = not any(ln - 1 == d[0] or (SW.owner(nds, ln - 1) or (None,))[0] == d[0] for ln, sv, tx in m if sv == "warning" and SW.SORRY.search(tx))
        summary_line(f"NIM SITE {path} {d[2]} line {i + 1}: rung {r + 1} {tag} COMPILED, site closed, declaration {'closed' if closed else 'still has other sorry'}")
        return {"folder": path.split("/")[2], "file": path, "declaration": d[2], "tactic": f"nim {tag}", "provider": prov, "line": i + 1,
                "old": lines[i], "new": new, "lane": "nim-sweep", "declaration_closed": closed, "rung": r + 1}
    return None
def shard(i, n, outdir, run):
    os.makedirs(outdir, exist_ok=True); sha = SW.git("rev-parse", "HEAD")[1]; T0 = time.time()
    global CF_NEURONS
    if run.isdigit() and int(run) % n != i: CF_NEURONS = 0; say(f"NIM CF budget goes to shard {int(run) % n} this run")
    if not live():
        summary_line(f"NIM SWEEP NO KEY shard {i}: no provider has its secret set on this repo, nothing tried"); return None
    done_by_tactic = tactic_closed()
    files = [p for p in SW.lean_files() if nim_shard(p, n) == i]
    files = [p for p in files if "sorry" in open(p, encoding="utf-8", errors="replace").read()]
    slot = time.strftime("%Y%m%d%H", time.gmtime())  # rotate the file order each run, so runs walk different files
    files.sort(key=lambda p: hashlib.sha1((slot + p).encode()).hexdigest())
    say(f"NIM SHARD {i} of {n}: {len(files)} files with sorry, mirror {sha[:10]}, rungs {RUNGS[:2]}, {RPM} req/min, up to {MAX_SITES} sites")
    items, per = [], []
    def write():
        res = {"run_id": run, "shard": i, "shards": n, "mirror_sha": sha, "lane": "nim-sweep", "items": items, "files": per,
               "summary": dict(STATS, files=len(per), declarations_closed=len({(x["file"], x["declaration"]) for x in items if x["declaration_closed"]}),
                               sites=len(items), skipped=sum(1 for x in per if x["result"].startswith("SKIP")), seconds=int(time.time() - T0)), "providers": PS}
        f = os.path.join(outdir, f"{run}-{i}.json"); json.dump(res, open(f, "w"), indent=1); return f
    for p in files:
        if STATS["tried"] >= MAX_SITES or time.time() - T0 > DEADLINE or not live(): break  # no provider has budget left: stop building files
        lines = open(p, encoding="utf-8").read().split("\n")
        if len(lines) > SW.MAX_LINES: continue
        S, ds = SW.sites(lines)
        S = {k: v for k, v in S.items() if (p, v[2][2]) not in done_by_tactic}
        if not S: continue
        s0 = time.time(); ok, why = SW.build_imports(lines)
        if not ok: per.append({"file": p, "result": f"SKIP imports failed: {why}"}); summary_line(f"NIM FILE {p}: SKIP imports, {why[:120]}"); continue
        base = SW.compile_(p)
        if base is None or any(sv == "error" for ln, sv, tx in base):
            per.append({"file": p, "result": "SKIP base compile has errors or hit the cap"}); summary_line(f"NIM FILE {p}: SKIP base compile errors or cap"); continue
        W0 = SW.warned(base, ds); S = {k: v for k, v in S.items() if v[2][0] in W0}; got = 0
        for k, site in sorted(S.items()):
            if STATS["tried"] >= MAX_SITES or time.time() - T0 > DEADLINE: break
            L = live()
            if not L: break
            prov = L[STATS["tried"] % len(L)]; STATS["tried"] += 1
            try: x = try_site(p, lines, ds, True, k, site, os.path.join(outdir, "tmp"), prov)
            except Exception as e: x = None; summary_line(f"NIM SITE {p} line {k + 1}: ERROR {type(e).__name__} {str(e)[:160]}")
            if x:
                items.append(x); got += 1; STATS["closed_sites"] += 1; PS[x["provider"]]["closed"] += 1
                break  # one closed site per file per run: a second edit would need the first in place
        per.append({"file": p, "result": f"{got} sites closed", "seconds": int(time.time() - s0)}); write()
    STATS["closed_decls"] = len({(x["file"], x["declaration"]) for x in items if x["declaration_closed"]})
    f = write()
    summary_line(f"NIM RESULT shard {i}: tried {STATS['tried']} sites, compiled {STATS['compiled']}, closed {STATS['closed_sites']} sites and "
                 f"{STATS['closed_decls']} declarations, {STATS['requests']} requests, {STATS['http429']} 429s, {STATS['http_other']} other HTTP errors, "
                 f"{STATS['empty']} empty, {int(time.time() - T0)} s")
    for k, v in PS.items(): summary_line(f"NIM PROVIDER {k} shard {i}: " + ", ".join(f"{a} {int(b)}" for a, b in v.items()))
    return f
def summary(run, outdir):
    os.makedirs(outdir, exist_ok=True)
    if SW.git("fetch", "-q", "--depth", "1", "origin", "+refs/heads/sweep-results:refs/remotes/origin/sweep-results")[0]: say("NIM SUMMARY no sweep-results branch"); return 0
    names = [x for x in SW.git("ls-tree", "--name-only", "refs/remotes/origin/sweep-results", "nim-results/")[1].split() if re.match(rf"nim-results/{run}-\d+\.json$", x)]
    tot = {"run_id": run, "lane": "nim-sweep", "shards_reported": 0, "closed": []}
    for nm in sorted(names):
        try: j = json.loads(SW.git("show", f"refs/remotes/origin/sweep-results:{nm}")[1])
        except ValueError: continue
        tot["shards_reported"] += 1
        for k, v in j["summary"].items():
            if isinstance(v, int): tot[k] = tot.get(k, 0) + v
        for pv, d in (j.get("providers") or {}).items():
            for k, v in d.items(): tot[f"{pv}_{k}"] = tot.get(f"{pv}_{k}", 0) + int(v)
        tot["closed"] += [f"{x['file']} {x['declaration']} line {x['line']} by {x['tactic']}" for x in j["items"]]
    f = os.path.join(outdir, f"{run}-summary.json"); json.dump(tot, open(f, "w"), indent=1)
    say(f"NIM RUN {run}: " + ", ".join(f"{k} {v}" for k, v in tot.items() if isinstance(v, int)))
    for c in tot["closed"]: say("- " + c)
    if not tot["shards_reported"]: return 0
    return SW.push(f, f"nim-results/{run}-summary.json", f"nim sweep summary {run}")
if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["list"]:
        for p in SW.lean_files():
            if "sorry" in open(p, encoding="utf-8", errors="replace").read(): say(f"{nim_shard(p, int(a[1]))}\t{p}")
    elif a[:1] == ["shard"]: shard(int(a[1]), int(a[2]), a[3], a[4])
    elif a[:1] == ["push"]: sys.exit(SW.push(a[1], a[2], "nim sweep " + a[2]))
    elif a[:1] == ["summary"]: sys.exit(summary(a[1], a[2]))
    else: print(__doc__)
