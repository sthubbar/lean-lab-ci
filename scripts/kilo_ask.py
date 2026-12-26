#!/usr/bin/env python3
"""kilo_ask.py, headless command line chat on Kilo's free gateway, 0 Claude tokens, no browser, no account, no key. Written 2026-12-26 by Claude,
Steve live 12-26: he wanted duck.ai back with a command line tool. Duck.ai's own terms, last updated 2026-12-15, bar "automated querying" and its
bot check stopped scripts/duckai_play.js on 12-15, so that lane stays shut. This is the closest free route that allows a script: the gateway's
documentation says it "allows unauthenticated access for free models only", limited per IP address, kilo.ai/docs/gateway/authentication.

  python scripts/kilo_ask.py ask <prompt file, or - for stdin> [--out FILE] [--model ID] [--max-tokens N]
  python scripts/kilo_ask.py models      free models listed now
  python scripts/kilo_ask.py status      calls today, last call, any hold

Rules built in, do not loosen: one try a call, never a retry; a 429 writes a hold of at least an hour, or Retry-After if longer, and every call
before it ends is refused; calls sit GAP seconds apart and at most PER_DAY a Pacific day, EVEN SPREAD. No key is ever sent, so nothing can be billed.
The model's maker keeps prompts and may train on them: public math only, never a key, a private fact or a paper copy.
Exit codes: 0 answered, 3 held by a limit, 1 error. By hand only: as of 2026-12-26 no pool lane or schedule calls this."""
import argparse, datetime as dt, json, os, sys, urllib.error, urllib.request
from zoneinfo import ZoneInfo

BASE = "https://api.kilo.ai/api/gateway"
MODEL = "reflection/beam-contributor"   # Beam 1.0, 501B open weights; answered a Lean question from here on 2026-12-26
GAP, PER_DAY, HOLD = 120, 48, 3600      # our own numbers; Kilo publishes no count for anonymous callers
STATE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "RUNS", "kilo_calls.json")


class Held(RuntimeError):
    """a limit, ours or the gateway's: nothing is wrong with the prompt"""


def now():
    return dt.datetime.now(dt.timezone.utc)


def load():
    try:
        with open(STATE, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return {}


def save(s):
    os.makedirs(os.path.dirname(STATE), exist_ok=True)
    tmp = "%s.%d.tmp" % (STATE, os.getpid())
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(s, f, indent=1)
    os.replace(tmp, STATE)


def pt_day(t):
    return t.astimezone(ZoneInfo("America/Los_Angeles")).strftime("%Y-%m-%d")


def why_held(s, t):
    """the reason no call may go out at time t, or None"""
    if s.get("hold_until") and t < dt.datetime.fromisoformat(s["hold_until"]):
        return "the gateway said slow down, held until " + s["hold_until"]
    if s.get("day") == pt_day(t) and s.get("used", 0) >= PER_DAY:
        return "%d calls today, our cap" % PER_DAY
    if s.get("last"):
        gone = (t - dt.datetime.fromisoformat(s["last"])).total_seconds()
        if gone < GAP:
            return "%d s since the last call, our gap is %d" % (gone, GAP)
    return None


def read_stream(lines):
    """server-sent events to (text, finish reason, usage, model); an error inside the stream raises"""
    text, fin, usage, model = [], None, {}, None
    for raw in lines:
        line = raw.decode("utf-8", "replace").strip()
        if not line.startswith("data:") or line == "data: [DONE]":
            continue
        d = json.loads(line[5:])
        if d.get("error"):
            if str(d["error"].get("code")) == "429":
                raise Held("HTTP 429 in the stream: " + str(d["error"].get("message"))[:200])
            raise RuntimeError("error in the stream: " + str(d["error"])[:300])
        model, usage = d.get("model") or model, d.get("usage") or usage
        for c in d.get("choices") or []:
            text.append((c.get("delta") or {}).get("content") or "")
            fin = c.get("finish_reason") or fin
    return "".join(text).strip(), fin, usage, model


def hold(s, t, seconds):
    s["hold_until"] = (t + dt.timedelta(seconds=max(HOLD, seconds))).isoformat(timespec="seconds")
    save(s)


def ask(prompt, model=MODEL, max_tokens=32000, timeout=900):
    """one prompt to (answer, note). Raises Held for a limit and RuntimeError for anything else."""
    t, s = now(), load()
    why = why_held(s, t)
    if why:
        raise Held("KILO HELD: " + why)
    if s.get("day") != pt_day(t):
        s["day"], s["used"] = pt_day(t), 0
    s["used"], s["last"] = s["used"] + 1, t.isoformat(timespec="seconds")
    save(s)   # counted before the call, so a crash still counts
    body = {"model": model, "stream": True, "stream_options": {"include_usage": True}, "max_tokens": max_tokens,
            "messages": [{"role": "user", "content": prompt}]}
    req = urllib.request.Request(BASE + "/chat/completions", data=json.dumps(body).encode(),
                                 headers={"Content-Type": "application/json", "User-Agent": "kilo-ask/1.0"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            text, fin, usage, used = read_stream(r)
    except Held:
        hold(s, now(), 0)
        raise
    except urllib.error.HTTPError as e:
        msg = e.read().decode("utf-8", "replace")[:300]
        if e.code == 429:
            ra = e.headers.get("Retry-After") or ""
            hold(s, now(), int(ra) if ra.isdigit() else 0)
            raise Held("KILO HELD: HTTP 429 " + msg)
        raise RuntimeError("KILO DOWN: HTTP %d %s" % (e.code, msg))
    except OSError as e:   # URLError, a reset or a timeout
        raise RuntimeError("KILO DOWN: %s" % e)
    if not text:
        raise RuntimeError("KILO EMPTY: no answer text, finish %s" % fin)
    if fin != "stop":
        raise RuntimeError("KILO CUT: finish %s after %d chars, answer not used" % (fin, len(text)))
    return text, "%s out %s tokens" % (used or model, usage.get("completion_tokens", "?"))


def models():
    req = urllib.request.Request(BASE + "/models", headers={"User-Agent": "kilo-ask/1.0"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return [(m["id"], m.get("context_length")) for m in json.load(r)["data"] if m.get("isFree")]


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("ask")
    a.add_argument("prompt")
    a.add_argument("--out")
    a.add_argument("--model", default=MODEL)
    a.add_argument("--max-tokens", type=int, default=32000)
    sub.add_parser("models")
    sub.add_parser("status")
    o = p.parse_args(argv)
    for st in (sys.stdin, sys.stdout):
        if hasattr(st, "reconfigure"):
            st.reconfigure(encoding="utf-8")
    if o.cmd == "models":
        print("\n".join("%s\t%s" % m for m in models()))
        return 0
    if o.cmd == "status":
        s = load()
        print(json.dumps(dict(s, held=why_held(s, now())), indent=1))
        return 0
    if o.out and os.path.exists(o.out):
        print("refused, %s exists" % o.out, file=sys.stderr)
        return 1
    if o.prompt == "-":
        prompt = sys.stdin.read()
    else:
        with open(o.prompt, encoding="utf-8") as f:
            prompt = f.read()
    try:
        text, note = ask(prompt, o.model, o.max_tokens)
    except Held as e:
        print(e, file=sys.stderr)
        return 3
    except RuntimeError as e:
        print(e, file=sys.stderr)
        return 1
    if o.out:
        with open(o.out, "x", encoding="utf-8", newline="\n") as f:
            f.write(text + "\n")
    else:
        print(text)
    print(note, file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
