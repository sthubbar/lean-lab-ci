"""Tests for the HIGH bugs of job D2 and the triad and p2m fixes of job D9. No network, no Lean, no browser: GitHub, lake, python and Chrome are stubs.
Run from the repository root: python3 -m pytest scripts/test_duet_d2.py    Needs git, bash and node."""
import base64, builtins, contextlib, glob, io, json, os, runpy, shutil, subprocess, sys, textwrap, time
from datetime import datetime, timedelta, timezone
from unittest import mock
import pytest

# An inherited GIT_DIR would point the test commits at the real repository, D9 1a.
for _k in [k for k in os.environ if k.startswith("GIT_")]: del os.environ[_k]

ROOT = os.environ.get("D2_ROOT") or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S = os.path.join(ROOT, "scripts")


def put(root, path, text, mode=None):
    p = os.path.join(str(root), path); os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, "w", encoding="utf-8") as f: f.write(text)
    if mode: os.chmod(p, mode)
    return p


def git(cwd, *a):
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", *a],
                          cwd=str(cwd), check=True, capture_output=True, text=True).stdout


def ago(minutes): return (datetime.now(timezone.utc) - timedelta(minutes=minutes)).strftime("%Y-%m-%dT%H:%M:%SZ")


# ---------- claim_unit.py ----------
class Hub:
    """A fake contents API. fail maps an HTTP method to a status; race is a claim that lands just before the first PUT."""
    def __init__(self, files=None, fail=None, race=None):
        self.files, self.fail, self.race, self.puts = dict(files or {}), fail or {}, race, 0

    def sha(self, p): return str(hash(self.files[p]))

    def __call__(self, r, timeout=None):
        import urllib.error
        m, p = r.get_method(), r.full_url.split("/contents/")[1].split("?")[0]
        def err(code): raise urllib.error.HTTPError(r.full_url, code, "x", {}, io.BytesIO(b'{"message":"x"}'))
        if m in self.fail: err(self.fail[m])
        if m == "PUT":
            if self.race: self.files[p], self.race = self.race, None
            b = json.loads(r.data); self.puts += 1
            if (p in self.files) != ("sha" in b) or (p in self.files and b["sha"] != self.sha(p)): err(409)
            self.files[p] = base64.b64decode(b["content"]).decode(); out = {}
        elif p in self.files: out = {"sha": self.sha(p), "content": base64.b64encode(self.files[p].encode()).decode()}
        elif any(k.startswith(p + "/") for k in self.files): out = [{"name": k[len(p) + 1:].split("/")[0], "type": "dir"} for k in self.files if k.startswith(p + "/")]
        else: err(404)
        res = io.BytesIO(json.dumps(out).encode()); res.status = 200
        return contextlib.nullcontext(res)


def claim(hub, *args):
    real, out, code = builtins.open, io.StringIO(), 0
    fake = lambda p, *a, **k: io.StringIO("token") if p == "fake-token" else real(p, *a, **k)
    with mock.patch.object(glob, "glob", return_value=["fake-token"]), mock.patch("builtins.open", fake), mock.patch("urllib.request.urlopen", hub), mock.patch("time.sleep"), \
         mock.patch.object(sys, "argv", ["claim_unit.py", *args]), contextlib.redirect_stdout(out):
        try: runpy.run_path(os.path.join(ROOT, "claim_unit.py"))
        except SystemExit as e: code = e.code if isinstance(e.code, int) else 0 if e.code is None else 1
    return code, out.getvalue()


def test_claim_api_error_is_not_free():
    code, out = claim(Hub(fail={"GET": 403}), "free", "T/A")
    assert code != 0 and "FREE" not in out


def test_claim_race_has_one_winner():
    hub = Hub(race=f"CODEX task1 {ago(0)[:16]}Z file claim at start\n")
    code, _ = claim(hub, "claim", "T/A", "OMOS task2")
    assert code == 3
    assert "OMOS task2" not in hub.files["CLAIMS/T/A/CLAIM"]


def test_claim_that_was_not_written_fails():
    code, _ = claim(Hub(fail={"PUT": 500}), "claim", "T/A", "OMOS task2")
    assert code != 0


# ---------- triad.py, triad_gate.sh ----------
def test_triad_start_keeps_sessions_already_started(tmp_path):
    shutil.copy(os.path.join(ROOT, "triad.py"), tmp_path)
    put(tmp_path, "repo_sync.py", "def api(m, p, b=None): return (404, {}) if m == 'GET' else (201, {})\n")
    put(tmp_path, "jules_api.py", textwrap.dedent("""\
        SOURCE = 's'; N = []
        def api(m, p, b=None):
            N.append(p)
            if len(N) == 2: raise TimeoutError('timed out')
            return 200, {'id': 'SID%d' % len(N), 'state': 'QUEUED'}
        a = sys.argv[1:]
        """).replace("SOURCE", "import sys\nSOURCE", 1))
    put(tmp_path, "agents/TRIAD_TEMPLATE.md", "head\n---\nTriad NN LETTER <F> <PAPER> <SPEC>\n")
    put(tmp_path, "agents/triads.json", json.dumps({"01": {"nn": "01", "folder": "T", "paper": "P", "spec": "s", "state": "QUEUED", "round": 1, "attempts": {}}}))
    subprocess.run([sys.executable, "triad.py", "start", "01"], cwd=tmp_path, capture_output=True, text=True, timeout=60)
    led = json.loads((tmp_path / "agents/triads.json").read_text())
    assert led["01"]["attempts"].get("a", {}).get("sid") == "SID1"


def triad_save(tmp_path, main, put_status, change):
    """Run load, change and save of triad.py against a ledger on main; returns the local ledger, what was sent, and the unsynced list."""
    shutil.copy(os.path.join(ROOT, "triad.py"), tmp_path)
    put(tmp_path, "repo_sync.py", textwrap.dedent("""\
        import base64, json, os
        def api(m, p, b=None):
            if m == "GET": return 200, {"sha": "s", "content": base64.b64encode(open("main.json", "rb").read()).decode()}
            if int(os.environ["PUT"]) == 200: open("main.json", "wb").write(base64.b64decode(b["content"]))
            return int(os.environ["PUT"]), {}
        """))
    put(tmp_path, "jules_api.py", "import sys\na = sys.argv[1:]\n"); put(tmp_path, "agents/TRIAD_TEMPLATE.md", "x\n---\ny\n"); put(tmp_path, "main.json", json.dumps(main))
    p = subprocess.run([sys.executable, "-c", f"import sys; sys.argv = ['triad.py', 'status']\nimport triad\n{change}\ntriad.save(triad.L)"], cwd=tmp_path,
                       env=dict(os.environ, PUT=str(put_status)), capture_output=True, text=True, timeout=60)
    assert p.returncode == 0, p.stderr
    return [json.loads((tmp_path / f).read_text()) for f in ("agents/triads.json", "main.json", "agents/triads.json.unsynced")]


def row(folder, sid): return {"folder": folder, "state": "RUNNING", "round": 1, "attempts": {"a": {"sid": sid, "verdict": "", "why": []}}}


def test_triad_save_keeps_what_another_run_wrote(tmp_path):
    put(tmp_path, "agents/triads.json", json.dumps({"01": row("A", "old"), "02": row("B", "old")}))
    here, main, late = triad_save(tmp_path, {"01": row("A", "old"), "02": row("B", "theirs")}, 200, "triad.L['01']['attempts']['a']['sid'] = 'mine'")
    assert here == main == {"01": row("A", "mine"), "02": row("B", "theirs")} and late == []


def test_triad_save_that_failed_is_sent_next_time(tmp_path):
    old = {"01": row("A", "old")}; put(tmp_path, "agents/triads.json", json.dumps(old))
    here, main, late = triad_save(tmp_path, old, 500, "triad.L['01']['attempts']['a']['sid'] = 'mine'")
    assert here == {"01": row("A", "mine")} and main == old and late == ["01"]
    here, main, late = triad_save(tmp_path, old, 200, "pass")
    assert here == main == {"01": row("A", "mine")} and late == []


def p2m_save(tmp_path, src):
    text = open(os.path.join(ROOT, "p2m_pull.py"), encoding="utf-8").read()
    ns = {"OUT": str(tmp_path), "os": os, "re": __import__("re"), "sys": sys, "datetime": __import__("datetime")}
    exec(text[text.index("def save("):text.index("import urllib.parse")], ns)
    return ns["save"]("A.b", {"id": 7, "username": "u -/ #eval 1", "accepted_at": "2026-12-01T00"}, src, "t1")


def test_p2m_pull_refuses_code_and_never_overwrites(tmp_path):
    p = p2m_save(tmp_path, "theorem x : True := trivial\n"); head = open(p).read()
    assert head.count("-/") == 1 and "#eval" not in head
    with open(p, "a") as f: f.write("-- ported by hand\n")
    p2m_save(tmp_path, "theorem x : True := by trivial\n")
    assert any("ported by hand" in open(os.path.join(tmp_path, "old", f)).read() for f in os.listdir(tmp_path / "old"))
    with pytest.raises(SystemExit): p2m_save(tmp_path, "#eval 1\n")


def test_triad_gate_reads_a_wrapped_axiom_list(tmp_path):
    repo = tmp_path / "repo"; git(tmp_path, "init", "-q", "--bare", "-b", "main", "remote.git"); git(tmp_path, "clone", "-q", "remote.git", "repo"); git(repo, "checkout", "-q", "-B", "main")
    for f in os.listdir(S):
        if f.endswith((".py", ".sh")): put(repo, "scripts/" + f, open(os.path.join(S, f), encoding="utf-8").read())
    put(repo, "LeanLab/LeanLab/T/A.lean", "theorem a : True := trivial\n"); git(repo, "add", "-A"); git(repo, "commit", "-qm", "base"); git(repo, "push", "-q", "origin", "main")
    put(repo, "LeanLab/LeanLab/T/Triad01.lean", "namespace T\ntheorem triad01_main : True := trivial\nend T\n")
    put(repo, "LeanLab/LeanLab/T/Triad01.md", "TWIN x\nPAGE 1\nINSTANCE y\n"); git(repo, "add", "-A"); git(repo, "commit", "-qm", "triad")
    put(tmp_path, "bin/lake", "#!/bin/sh\nif [ \"$1\" = env ]; then printf \"'T.triad01_main' depends on axioms: [propext,\\n sorryAx,\\n Classical.choice,\\n Quot.sound]\\n\"; fi\n", 0o755)
    env = dict(os.environ, HOME=str(tmp_path), PATH=str(tmp_path / "bin") + os.pathsep + os.environ["PATH"], PYTHONDONTWRITEBYTECODE="1")
    p = subprocess.run(["bash", "scripts/triad_gate.sh", "T", "01", "a"], cwd=repo, env=env, capture_output=True, text=True, timeout=120)
    assert "RESULT FAIL" in p.stdout, p.stdout + p.stderr


# ---------- closure_walk/mainwalk.py ----------
def test_mainwalk_does_not_cache_a_failed_read(tmp_path):
    repo = tmp_path / "lean-lab"; repo.mkdir(); git(repo, "init", "-q", "-b", "main")
    put(repo, "LeanLab/LeanLab/T.lean", "theorem t : True := by sorry\n"); git(repo, "add", "-A"); git(repo, "commit", "-qm", "a")
    mw = runpy.run_path(os.path.join(S, "closure_walk", "mainwalk.py")); g = mw["Main"].__init__.__globals__; g["CACHE"] = str(tmp_path / "cache")
    first = mw["Main"](repo=str(repo), ref="main"); first.blob = lambda sha: None
    with contextlib.suppress(Exception, SystemExit): first.module("LeanLab.T")
    r = mw["Main"](repo=str(repo), ref="main").walk("LeanLab.T", "t")
    assert [s["decl"] for s in r["sorry"]] == ["t"]


# ---------- the browser drivers, run whole on a fake page and a fast clock ----------
FAKE = r"""
const fs = require('fs'), RD = Date, T = RD.now(), X = 1500, now = () => T + (RD.now() - T) * X, st = setTimeout;
global.Date = class extends RD { constructor(...a) { if (a.length) super(...a); else super(now()); } static now() { return now(); } };
global.setTimeout = (f, ms, ...a) => st(f, (ms || 0) / X, ...a);
Object.defineProperty(process, 'platform', { value: 'win32' });
require('module').createRequire = () => () => ({ chromium: { connectOverCDP: async () => global.FAKE_BROWSER.browser } });
require('http').get = (u, a, b) => {   // the debug port of a Chrome that is already up
  const cb = typeof a === 'function' ? a : b, h = {}, r = { statusCode: 200, setEncoding() {}, resume() { return r; }, on(k, f) { h[k] = f; return r; } };
  st(() => { cb(r); st(() => { if (h.data) h.data('{}'); if (h.end) h.end(); }, 1); }, 1);
  return { on() { return this; }, setTimeout() { return this; }, destroy() {}, end() {} };
};
const SC = eval('(' + fs.readFileSync('scenario.js', 'utf8') + ')');
const none = { first() { return none; }, nth() { return none; }, filter() { return none; }, count: async () => 0, isVisible: async () => false, click: async () => {}, hover: async () => {}, evaluate: async () => {}, getAttribute: async () => null, innerText: async () => '', inputValue: async () => '' };
global.box = { ...none, first() { return box; }, nth() { return box; }, count: async () => 1, isVisible: async () => true, isEnabled: async () => true, text: '', fill: async t => { box.text = t; }, press: async () => {}, innerText: async () => box.text, inputValue: async () => box.text };
global.none = none;
function page() {
  const born = Date.now(); let u = 'about:blank';
  const p = { url: () => u, setUrl: x => { u = x; }, goto: async x => { u = x; if (SC.goto) SC.goto(p, x); }, reload: async () => {}, close: async () => {}, screenshot: async () => {}, title: async () => '', waitForSelector: async () => {},
    keyboard: { press: async () => {}, insertText: async t => { box.text = t; } }, $: async () => ({}), $$eval: async () => [],
    locator: (s, o) => (SC.locator && SC.locator(p, String(s), o)) || none, getByRole: (r, o) => (SC.role && SC.role(p, r, String((o || {}).name))) || none, getByText: () => none,
    evaluate: async (f, a) => { const r = await SC.evaluate(p, String(f), a, Date.now() - born); if (r !== undefined) return r; if (global.document && typeof f === 'function') return f(a); return undefined; } };
  return p;
}
const ctx = { newPage: async () => { if (SC.newPage) SC.newPage(); return page(); }, pages: () => [] };
global.FAKE_BROWSER = { ctx, browser: { contexts: () => [ctx], close: async () => {} }, open: SC.open };
"""


class Lab:
    """A throwaway lab folder with one driver in it. python and powershell.exe are stubs that log their arguments."""
    def __init__(self, tmp, script, scenario, job=None):
        self.dir, self.script = tmp, script
        for f in glob.glob(os.path.join(S, "*.js")): shutil.copy(f, put(tmp, "scripts/" + os.path.basename(f), ""))
        put(tmp, "scripts/drivers/play_client.js", "module.exports = { on: () => true, open: async () => { if (FAKE_BROWSER.open) FAKE_BROWSER.open(); return FAKE_BROWSER; } };\n")
        put(tmp, "fake.js", FAKE); put(tmp, "scenario.js", scenario)
        for d in ("RUNS", "Coordination", "old", "research/jobs/WAITING"): os.makedirs(tmp / d, exist_ok=True)
        if job:
            put(tmp, "claim.json", json.dumps([job])); put(tmp, "research/jobs/WAITING/J1.json", json.dumps(job))
        put(tmp, "bin/python", "#!/bin/sh\necho \"$@\" >> calls.log\ncase \"$*\" in *' claim '*) [ -f claim.json ] && cat claim.json && mv claim.json claimed.json || echo '[]';; *' order '*) echo CHECK EXPLORE;; *step_rank*) echo '[]';; esac\n", 0o755)
        put(tmp, "bin/powershell.exe", "#!/bin/sh\ncase \"$*\" in *ProcessId=*) echo '{\"name\":\"other.exe\",\"cmd\":\"other.exe\"}';; esac\n", 0o755)

    def run(self, *args, timeout=60):
        env = dict(os.environ, PATH=str(self.dir / "bin") + os.pathsep + os.environ["PATH"], HOME=str(self.dir))
        return subprocess.run(["node", "-r", "./fake.js", "scripts/" + self.script, *args], cwd=self.dir, env=env, capture_output=True, text=True, timeout=timeout)

    def calls(self):
        p = self.dir / "calls.log"; return p.read_text() if p.exists() else ""

    def plan(self, lane): return json.loads((self.dir / "RUNS/web_drip.json").read_text())[lane]


JOB = {"id": "J1", "type": "CHECK", "prompt": "Please check the constant in the lemma of the paper.", "output": "research/out/J1.md", "chars": 50}
LONG = "The constant in the lemma is correct as printed and the proof goes through line by line. " * 12

LOCKS = [("deepseek_play.js", ".deepseekplay/tick.lock", "deepseek"), ("perplexity_play.js", ".pplxplay/tick.lock", "perplexity"),
         ("gab_play.js", ".gabplay/tick.lock", "gab"), ("gemini_play.js", ".geminiplay/fill.lock", None)]


@pytest.mark.parametrize("script,lock,lane", LOCKS)
def test_stale_lock_with_a_reused_pid(tmp_path, script, lock, lane):
    lab = Lab(tmp_path, script, "{ evaluate: () => undefined }")
    if lane: put(tmp_path, "RUNS/web_drip.json", json.dumps({lane: {"paused": True}}))
    else: put(tmp_path, "RUNS/gemini_plan.json", json.dumps({"plan_id": "x", "written": ago(1), "not_before": "2999-01-01T00:00:00Z"}))
    other = subprocess.Popen(["sleep", "60"])
    try:
        p = put(tmp_path, "C:/Users/sthub/" + lock, str(other.pid)); old = time.time() - 5 * 3600; os.utime(p, (old, old))
        r = lab.run("tick")
        assert other.poll() is None, "the tick killed a program that is not its own"
        assert r.returncode == 0, "the tick stayed locked out: " + r.stdout + r.stderr
    finally: other.kill()


FAILS = {
    "copilot_play.js": "{ open: () => { throw new Error('hidden desktop launch failed'); }, evaluate: () => undefined }",
    "deepseek_play.js": "{ evaluate: (p, f) => f.includes('innerText') ? false : undefined, newPage: () => { throw new Error('page crashed'); } }",
    "gemini_play.js": "{ n: 0, evaluate: (p, f) => f.includes('Google Account') ? { p: '/u/1/app', l: 'sthubbar@gmail.com' } : f.includes('recaptcha') ? { href: p.url(), title: '', box: '', body: '', rc: false } : f.includes('document.body.innerText') ? '5 hour limit\\n10%\\nresets in 3 hr\\nWeekly limit\\n20%\\nresets in 3 days' : undefined, newPage: () => { if (fs.existsSync('claimed.json')) throw new Error('page crashed'); } }",
}


@pytest.mark.parametrize("script", sorted(FAILS))
def test_claimed_job_goes_back_when_the_visit_fails(tmp_path, script):
    lab = Lab(tmp_path, script, FAILS[script], JOB); put(tmp_path, "TARGETS.md", "")
    put(tmp_path, "scripts/drivers/gemini_batch.js", "")
    put(tmp_path, "RUNS/gemini_plan.json", json.dumps({"plan_id": "x", "written": ago(1), "budget_points": 50}))
    r = lab.run("tick")
    assert " claim " in lab.calls(), r.stdout + r.stderr
    assert "job_pool.py fail --id J1" in lab.calls(), r.stdout[-1500:]


def doc(body, blocks): return "global.document = { title: '', body: { innerText: %s }, querySelectorAll: s => /prose|markdown/.test(s) ? %s : [] };" % (
    json.dumps(body), json.dumps([{"innerText": b} for b in blocks]))


def test_perplexity_answer_that_mentions_restricted_access_is_kept(tmp_path):
    blocks = ["Access to the journal version is restricted, so the arXiv copy was used."] + ["Part %d of the answer is correct as printed in the paper." % i for i in range(30)]
    text = "\n\n".join(blocks)
    sc = """{ init: (() => { %s })(), locator: () => none, role: (p, r) => r === 'textbox' ? box : none,
      evaluate: (p, f) => f.includes('PROMPT') ? { text: %s, links: [], all: [], used: '.prose x31', url: p.url() } : f.includes('a[role=link]') ? [] : f.includes('body.innerText') ? undefined : null }""" % (doc(text, blocks), json.dumps(text))
    lab = Lab(tmp_path, "perplexity_play.js", sc)
    put(tmp_path, "RUNS/web_drip.json", json.dumps({"perplexity": {"per_day": 0, "inflight": {"job": "J1", "type": "CHECK", "url": "https://www.perplexity.ai/search/abc", "out": "research/out/J1.md", "sent_utc": ago(30), "ptail": ""}}}))
    r = lab.run("tick")
    assert (tmp_path / "research/out/J1.md").exists(), r.stdout[-1500:]
    assert not (tmp_path / "RUNS/perplexity_play.STOP").exists()


def test_perplexity_says_why_an_answer_is_not_taken(tmp_path):
    ask = "Please prove the bound on the window for every real number above the start, and name each source used. " * 6
    sc = """{ locator: () => none, role: (p, r) => r === 'textbox' ? box : none, evaluate: (p, f) => f.includes('PROMPT') ? { text: %s, links: [], all: [], used: '.prose x3', url: p.url() } : f.includes('a[role=link]') ? [] : f.includes('controls') ? { href: '', title: '', text: '', controls: [] } : f.includes('body.innerText') ? '' : null }""" % json.dumps(ask)
    lab = Lab(tmp_path, "perplexity_play.js", sc); put(tmp_path, "RUNS/p.txt", ask)
    put(tmp_path, "RUNS/web_drip.json", json.dumps({"perplexity": {"per_day": 0, "inflight": {"job": "J1", "type": "DESIGN", "pf": "RUNS/p.txt", "url": "https://www.perplexity.ai/session/abc", "out": "research/out/J1.md", "sent_utc": ago(30), "ptail": ""}}}))
    r = lab.run("tick")
    assert "not taken: .prose x3, the reply repeats the prompt" in r.stdout, r.stdout[-1500:] + r.stderr[-800:]


def test_webdrip_answer_is_saved_before_a_notice_stops_the_lane(tmp_path):
    sc = """{ locator: (p, s) => /textarea|submit/.test(s) ? box : none,
      evaluate: (p, f) => f.includes('iframe') ? { title: 'Challenges in the sieve bound', box: '', body: '' } : f.includes('message-content') ? [%s] : f.includes('innerText') ? 'Gab AI' : undefined }""" % json.dumps(LONG)
    lab = Lab(tmp_path, "gab_play.js", sc, JOB)
    r = lab.run("tick")
    assert (tmp_path / "research/out/J1.md").exists(), r.stdout[-1500:]


COPILOT = """{ locator: (p, s) => s.includes('m365') ? box : none, role: (p, r, n) => n.includes('send') ? box : none,
  goto: (p, u) => p.setUrl(u + 'conversation/abc'),
  evaluate: (p, f, a) => f.includes('signIn') ? { signIn: false, url: p.url(), hasComposer: true } : f.includes('aria-live') ? { href: p.url(), title: '', text: '', box: %s }
    : f.includes('annotation') ? { n: 1, text: %s, stop: false, copies: %d, used: '' } : f.includes('conversation') ? { conv: true, n: 1 } : undefined }"""


def test_copilot_answer_is_saved_when_the_page_text_looks_like_a_warning(tmp_path):
    sc = COPILOT.replace("box: %s", "box: box.text ? %s : ''") % (json.dumps("the limit is reached; the limit reached here is 2"), json.dumps(LONG), 1)
    sc = sc.replace("f.includes('aria-live') ?", "f.includes('aria-live') && (global.scans = (global.scans || 0) + 1) < 3 ? { href: '', title: '', text: '', box: '' } : f.includes('aria-live') ?")
    lab = Lab(tmp_path, "copilot_play.js", sc, JOB); r = lab.run("tick")
    assert (tmp_path / "research/out/J1.md").exists(), r.stdout[-1500:]


def test_deepseek_answer_is_saved_when_a_limit_notice_shows(tmp_path):
    lab = Lab(tmp_path, "deepseek_play.js", """{ evaluate: (p, f) => f.includes('ds-toast') ? { href: p.url(), title: '', text: '', box: 'Usage limit reached, try again in 3 hours' }
      : f.includes('__ds.running()') ? { id: 'c1', running: false, a: { n: 1, text: %s } } : true }""" % json.dumps(LONG))
    put(tmp_path, "RUNS/web_drip.json", json.dumps({"deepseek": {"inflight": {"job": "J1", "chat": "c1", "out": "research/out/J1.md", "mode": "x", "sent_utc": ago(400)}}}))
    r = lab.run("tick")
    assert (tmp_path / "research/out/J1.md").exists(), r.stdout[-1500:]


def test_copilot_timeout_keeps_the_text_and_the_chat_address(tmp_path):
    lab = Lab(tmp_path, "copilot_play.js", COPILOT % ('""', json.dumps(LONG), 0), JOB); r = lab.run("tick")   # no Copy Response button
    kept = [f for f in glob.glob(str(tmp_path / "research/**/*.md"), recursive=True) if LONG[:60] in open(f, encoding="utf-8").read()]
    sends = json.loads((tmp_path / "RUNS/copilot_state.json").read_text())["sends"]
    assert kept, r.stdout[-1500:]
    assert "conversation/abc" in (sends[-1].get("chat") or "")


def test_copilot_never_overwrites_an_output(tmp_path):
    lab = Lab(tmp_path, "copilot_play.js", COPILOT % ('""', json.dumps(LONG), 1), JOB)
    p = put(tmp_path, "research/out/J1.md", "an earlier answer\n"); r = lab.run("tick")
    assert open(p).read() == "an earlier answer\n", r.stdout[-1500:]
    assert len(os.listdir(tmp_path / "research/out")) == 2


@pytest.mark.parametrize("hours,visits", [(23.9, False), (24.1, True)])
def test_deepseek_makes_one_attempt_in_24_hours(tmp_path, hours, visits):   # Steve live 2026-12-25, no exception
    lab = Lab(tmp_path, "deepseek_play.js", "{ evaluate: () => undefined }", JOB)
    put(tmp_path, "RUNS/web_drip.json", json.dumps({"deepseek": {"last_visit_utc": ago(hours * 60), "min_gap_min": 1, "gap_factor": 0.1}}))
    r = lab.run("tick")
    assert (" claim " in lab.calls()) == visits, r.stdout + r.stderr


def test_deepseek_waits_for_a_slow_page_before_it_says_lost(tmp_path):
    lab = Lab(tmp_path, "deepseek_play.js", """{ evaluate: (p, f, a, age) => f.includes('ds-toast') ? { href: p.url(), title: '', text: '', box: '' }
      : f.includes('__ds.running()') ? { id: 'c1', running: false, a: { n: 1, text: age > 45000 ? %s : '' } } : true }""" % json.dumps(LONG))
    put(tmp_path, "RUNS/web_drip.json", json.dumps({"deepseek": {"inflight": {"job": "J1", "chat": "c1", "out": "research/out/J1.md", "mode": "x", "sent_utc": ago(400)}}}))
    r = lab.run("tick")
    assert (tmp_path / "research/out/J1.md").exists(), r.stdout[-1500:]


def test_perplexity_thread_that_never_opens_is_given_up(tmp_path):
    lab = Lab(tmp_path, "perplexity_play.js", "{ role: () => none, evaluate: (p, f) => f.includes('a[role=link]') ? [] : f.includes('controls') ? { href: '', title: '', text: '', controls: [] } : '' }")
    put(tmp_path, "RUNS/web_drip.json", json.dumps({"perplexity": {"per_day": 0, "inflight": {"job": "J1", "url": "https://www.perplexity.ai/search/gone", "out": "research/out/J1.md", "sent_utc": ago(3000)}}}))
    r = lab.run("tick")
    assert "inflight" not in lab.plan("perplexity"), r.stdout[-1500:]
    assert "job_pool.py fail --id J1" in lab.calls()


GEM = """{ evaluate: (p, f) => f.includes('Google Account') ? { p: '/u/1/app', l: 'sthubbar@gmail.com' } : f.includes('recaptcha') ? { href: p.url(), title: '', box: '', body: '', rc: false }
  : f.includes('An error occurred') ? { p: '/u/1/app/abcdef1234', stop: false, len: 900, txt: '', err: false } : f.includes('ghOut') ? { o: { st: 'DONE', cut: false, len: 900 }, text: %s } : f.includes('typeof window.gemBatch') ? true : null }""" % json.dumps(LONG)


def test_gemini_finished_answer_is_harvested_after_six_hours(tmp_path):
    lab = Lab(tmp_path, "gemini_play.js", GEM); put(tmp_path, "scripts/drivers/gemini_batch.js", "if(all){const b=new Blob"); put(tmp_path, "research/jobs/gemini-inflight.tsv", "")
    put(tmp_path, "RUNS/gemini_chain.json", json.dumps({"play": {"u": 1, "inflight": [{"tag": "J1", "id": "abcdef1234", "job": "J1", "out": "research/out/J1.md", "level": "Medium", "sent": ago(600)}]}}))
    r = lab.run("harvest")
    assert (tmp_path / "research/out/J1.md").exists(), r.stdout[-1500:]


def test_unreadable_gemini_state_is_not_replaced_by_an_empty_one(tmp_path):
    lab = Lab(tmp_path, "gemini_play.js", GEM); bad = '{"play": {"inflight": [{"tag": "J1", "id": "abcdef1234"}'
    p = put(tmp_path, "RUNS/gemini_chain.json", bad); lab.run("harvest")
    assert open(p).read() == bad


def test_unreadable_copilot_state_is_not_replaced_by_an_empty_one(tmp_path):
    lab = Lab(tmp_path, "copilot_play.js", "{ evaluate: () => undefined }"); put(tmp_path, "RUNS/web_drip.json", json.dumps({"copilot": {"paused": True}})); bad = '{"sends": [{"day": "2026-12-25"'
    p = put(tmp_path, "RUNS/copilot_state.json", bad); lab.run("tick")
    assert open(p).read() == bad


# ---------- no console windows on the PC, Steve live 2026-12-25 ----------
ELSEWHERE = {"gate_merge.py"}   # its owner carries the fix in another pull request; drop the name when that lands


def test_git_and_drivers_never_open_a_window():
    import ast, re
    bad = []
    for f in sum((glob.glob(os.path.join(ROOT, g), recursive=True) for g in ("*.py", "scripts/**/*.py", "research/tools/**/*.py")), []):
        rel = os.path.relpath(f, ROOT).replace(os.sep, "/")
        if "/old/" in rel or os.path.basename(f).startswith("test_") or rel in ELSEWHERE: continue
        for n in ast.walk(ast.parse(open(f, encoding="utf-8").read())):
            if not (isinstance(n, ast.Call) and n.args and "subprocess" in ast.unparse(n.func)): continue
            a = n.args[0]; first = a.elts[0] if isinstance(a, ast.List) and a.elts else a
            if ast.unparse(first).strip("\"'").split(" ")[0] == "git" and not any(k.arg == "creationflags" for k in n.keywords): bad.append(f"{rel}:{n.lineno}")
    for f in glob.glob(os.path.join(S, "*.js")):
        for i, l in enumerate(open(f, encoding="utf-8"), 1):
            if re.search(r"(execFileSync|spawn)\((?!\))", l) and "windowsHide" not in l: bad.append(f"{os.path.basename(f)}:{i}")
    assert not bad


def test_mountain_reads_through_one_git_process(tmp_path):
    git(tmp_path, "init", "-q", "-b", "main"); put(tmp_path, "LeanLab/LeanLab/T/A.lean", "theorem a (n : Nat) : n = n := by\n  sorry\n"); put(tmp_path, "LeanLab/LeanLab/T/B é.lean", "theorem b (n : Nat) : n = n := by\n  sorry\n")
    git(tmp_path, "add", "-A"); git(tmp_path, "commit", "-qm", "x")
    real = shutil.which("git"); put(tmp_path, "bin/git", f"#!/bin/sh\necho x >> '{tmp_path}/calls'\nexec '{real}' \"$@\"\n", 0o755)
    p = subprocess.run([sys.executable, os.path.join(S, "mountain.py"), "main"], cwd=tmp_path, env=dict(os.environ, PATH=f"{tmp_path}/bin" + os.pathsep + os.environ["PATH"]), capture_output=True, text=True, timeout=60)
    assert "OPEN 2" in p.stdout and "FILES 2" in p.stdout, p.stdout + p.stderr
    assert len((tmp_path / "calls").read_text().split()) == 2
