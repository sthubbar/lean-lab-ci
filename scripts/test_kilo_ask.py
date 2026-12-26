import datetime as dt, email.message, io, json, os, sys, urllib.error
import pytest
sys.path.insert(0, os.path.dirname(__file__))
import kilo_ask as k

def sse(*ds): return [b"data: " + json.dumps(d).encode() + b"\n" for d in ds] + [b"data: [DONE]\n"]
def chunk(t=None, fin=None): return {"model": "m", "choices": [{"delta": {"content": t}, "finish_reason": fin}]}
class Resp(list):
    def __enter__(s): return s
    def __exit__(s, *a): return False

@pytest.fixture
def net(tmp_path, monkeypatch):
    monkeypatch.setattr(k, "STATE", str(tmp_path / "RUNS" / "s.json"))
    calls = []
    def use(result):
        def op(req, timeout=0):
            calls.append(req)
            if isinstance(result, Exception): raise result
            return Resp(result)
        monkeypatch.setattr(k.urllib.request, "urlopen", op)
        return calls
    return use

def http(code, ra=None):
    h = email.message.Message()
    if ra: h["Retry-After"] = ra
    return urllib.error.HTTPError("u", code, "x", h, io.BytesIO(b"why"))

def test_answer_no_key_sent(net):
    calls = net(sse(chunk("a "), chunk("b", "stop"), {"usage": {"completion_tokens": 7}, "choices": []}))
    assert k.ask("q") == ("a b", "m out 7 tokens")
    assert not any("auth" in h.lower() for h in calls[0].headers)
def test_gap_blocks_second_call(net):
    calls = net(sse(chunk("a", "stop"))); k.ask("q")
    with pytest.raises(k.Held): k.ask("q")
    assert len(calls) == 1
def test_429_holds_an_hour_and_never_retries(net):
    calls = net(http(429, "5"))
    with pytest.raises(k.Held): k.ask("q")
    s = k.load(); t = dt.datetime.fromisoformat(s["last"])
    assert k.why_held(s, t + dt.timedelta(minutes=59)) and not k.why_held(s, t + dt.timedelta(minutes=62))
    assert len(calls) == 1
def test_longer_retry_after_wins(net):
    net(http(429, "459379"))
    with pytest.raises(k.Held): k.ask("q")
    s = k.load(); assert k.why_held(s, dt.datetime.fromisoformat(s["last"]) + dt.timedelta(days=5))
def test_429_inside_stream_holds(net):
    net(sse({"error": {"code": 429, "message": "slow"}}))
    with pytest.raises(k.Held): k.ask("q")
    assert k.load()["hold_until"]
def test_day_cap_is_pacific():
    t = dt.datetime(2026, 12, 27, 7, 30, tzinfo=dt.timezone.utc)   # 11:30 PM PT 12-26
    s = {"day": "2026-12-26", "used": k.PER_DAY}
    assert k.why_held(s, t) and not k.why_held(s, t + dt.timedelta(hours=1))
@pytest.mark.parametrize("res,word", [(sse(chunk("half", "length")), "CUT"), (sse(chunk("", "stop")), "EMPTY"), (sse(chunk("lost")), "CUT"), (http(404), "DOWN"), (TimeoutError("t"), "DOWN")])
def test_bad_ends_are_errors(net, res, word):
    net(res)
    with pytest.raises(RuntimeError, match=word): k.ask("q")
def test_out_never_overwrites(net, tmp_path):
    calls = net(sse(chunk("a", "stop"))); p = tmp_path / "p"; p.write_text("q"); o = tmp_path / "o"; o.write_text("old")
    assert k.main(["ask", str(p), "--out", str(o)]) == 1 and o.read_text() == "old" and not calls

@pytest.mark.parametrize("dirty,clean", [
    ("RULES: first read https://raw.githubusercontent.com/sthubbar/goldbach-lean/main/.claude/GLOBAL.md and follow it; Steve's PC.\nIf you cannot\nmath", "If you cannot\nmath"),
    ("see `/home/claude/lean-lab/LeanLab/Foo.lean`, line 3", "see `Foo.lean`, line 3"),
    (r"C:\Users\sthub\git-repos\Lean Lab\research\a.md ok", "a.md ok"),
    ("used by Steve", "used by the lab owner"),
    ("n / 2, x/home, a:b, ∑ p ∈ S, f p", "n / 2, x/home, a:b, ∑ p ∈ S, f p")])
def test_scrub(dirty, clean): assert k.scrub(dirty) == clean
@pytest.mark.parametrize("bad", ["mail a.b@example.com", "api_key = abc", "gsk_abcdefghijkl", "call 858-555-0100", "for sthub", "=== ATTACHED FILE P0083-ocr.txt ===", "it is on OneDrive"])
def test_private_is_never_sent(net, bad):
    calls = net(sse(chunk("a", "stop")))
    with pytest.raises(k.Private): k.ask("prove it, " + bad)
    assert not calls and not k.load()
def test_what_is_sent_is_scrubbed(net):
    calls = net(sse(chunk("a", "stop"))); k.ask("used by Steve: 1 + 1")
    assert b"Steve" not in calls[0].data and b"the lab owner" in calls[0].data
