#!/usr/bin/env python3
"""unread_guard.py, lrefresh 20261213T2000Z, Lean Lab job pool design step 1: outputs landed in research/jobs/DONE and nobody
recorded reading them; J009835, the 12-13 Gemini sweep of free AI services, sat unread. A reader records a read with
job_pool.py consume, which writes RUNS/consumed.tsv. Checks, 0 Claude tokens, read only on the pool and the ledgers:
  1. DONE jobs finished after SHIP and in the last 14 days with no consumed.tsv row: AMBER at 24 h, RED at 48 h, one line each:
     RED UNREAD <job> <type> consumer <c> <output path> <age> h
  2. BACKLOG: one line counting DONE jobs of the last 14 days finished before SHIP with no consumed.tsv row.
  3. Every ledger named in research/LEDGERS.txt, one path per line: LEDGER <path> UNTRIAGED <n>, RED above 10.
  4. ORPHAN <path>: files in the top two levels of research/ newer than 48 h that no job output path and no ledger names.
SPEED: the mount takes about 20 ms a stat and 70 ms a job read, so the guard never walks all of DONE. RUNS/unread_baseline.tsv
lists every DONE job at SHIP with its mtime, and its output for the 72 h before SHIP; a job missing from it finished after SHIP.
RUNS/unread_guard_cache.json keeps type, consumer, output and done_at of jobs already read, the guard's only write. The orphan
walk opens only second level folders whose own mtime is within 48 h, smallest first under a time budget, so a file edited in place inside an
older folder is not seen. Usage: python scripts/unread_guard.py [--now ISO] [--ship ISO] [--no-orphans]"""
import os, sys, re, json, time, argparse, datetime as dt
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SHIP = "2026-12-13T22:22:42Z"  # step 1 ship time; RUNS/unread_baseline.tsv is the DONE folder at this moment
WINDOW_H, AMBER_H, RED_H, ORPHAN_H, LEDGER_RED = 14 * 24, 24, 48, 48, 10
READ_BUDGET_S, ORPHAN_BUDGET_S = 40, 45
SKIP_DIRS = ("jobs", "prompts", "digested", "old", "__pycache__", ".git")


def p(*parts): return os.path.join(HERE, *parts)


def when(text):
    text = str(text or "").strip()
    m = re.match(r"^(\d{4})(\d{2})(\d{2})T(\d{2})(\d{2})(\d{2})?Z$", text)
    if m:
        y, mo, d, h, mi, s = m.groups()
        return dt.datetime(int(y), int(mo), int(d), int(h), int(mi), int(s or 0), tzinfo=dt.timezone.utc)
    v = dt.datetime.fromisoformat(re.sub(r"[zZ]$", "+00:00", text))
    return (v if v.tzinfo else v.replace(tzinfo=dt.timezone.utc)).astimezone(dt.timezone.utc)


def rel(path):
    return str(path or "").replace("\\", "/").lstrip("./")


def consumed_ids():
    ids = set()
    try:
        for line in open(p("RUNS", "consumed.tsv"), encoding="utf-8", errors="replace"):
            cells = line.rstrip("\n").split("\t")
            if len(cells) > 1 and cells[1].startswith("J"): ids.add(cells[1])
    except OSError: pass
    return ids


def graded_ids():
    # GRADES ARE READ, lrefresh 20261219T1225Z: job_pool.py grade writes the grade to research/quality_log.tsv but no consumed row, so 126 finished grades read as RED
    try: return set(re.findall(r"\bJ\d{6}\b", open(p("research", "quality_log.tsv"), encoding="utf-8", errors="replace").read()))
    except OSError: return set()


def parked_ids():
    # PARKED, lrefresh 20261220T1210Z: RUNS/unread_parked.txt, "<job> <reason>" a line, holds outputs nobody is to open, such as after a safety stop. They print as one
    # PARKED line each, never RED or AMBER, and are counted in the SUMMARY; taking the line out of the file makes the job red again
    out = {}
    try:
        for l in open(p("RUNS", "unread_parked.txt"), encoding="utf-8", errors="replace"):
            m = re.match(r"(J\d{6})\s+(\S.*)", l)
            if m: out[m.group(1)] = m.group(2).strip()
    except OSError: pass
    return out


def baseline():
    base = {}
    try:
        for line in open(p("RUNS", "unread_baseline.tsv"), encoding="utf-8", errors="replace"):
            if line.startswith("#") or not line.strip(): continue
            c = line.rstrip("\n").split("\t") + ["", ""]
            base[c[0]] = (int(c[1] or 0), c[2])
    except OSError: pass
    return base


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--now", default="")
    ap.add_argument("--ship", default=SHIP)
    ap.add_argument("--no-orphans", action="store_true")
    a = ap.parse_args()
    now = when(a.now) if a.now else dt.datetime.now(dt.timezone.utc)
    ship = when(a.ship); ship_e = ship.timestamp(); now_e = now.timestamp(); win_e = now_e - WINDOW_H * 3600
    lines, reds = [], 0
    eaten = consumed_ids(); base = baseline()
    if not base: lines.append("RED UNREAD GUARD RUNS/unread_baseline.tsv missing, every DONE job reads as post-ship")
    try: names = sorted(n[:-5] for n in os.listdir(p("research", "jobs", "DONE")) if n.endswith(".json"))
    except OSError as e: names = []; lines.append("RED UNREAD GUARD cannot list research/jobs/DONE: %s" % e)
    # MOVED OUTPUT, lscout 20261220T1118Z: nim_pool.py and scout_api.py move an existing output into old/ beside it with a run prefix
    # before writing a new file at the same path, so a DONE job's recorded output can be absent while the answer is still on disk. A
    # reader that only stats the recorded path reports it missing and skips the answer; 38 answers were skipped that way on 12-20.
    # DIGESTED, lrefresh 20261220: the 41 jobs called FILE GONE on 12-20 were all in research/digested/<day>/, where research_digest.py apply moves
    # an answer after its DIGEST read it, one row each in RUNS/digested_to.tsv. Look there before old/. Copy old/*-unread_guard.py beside this file.
    digested = {}
    def moved_to(out):
        if not out: return ""
        try: full = p(*rel(out).split("/"))
        except Exception: return ""
        if os.path.exists(full): return ""
        if not digested:
            digested[""] = ""
            try:
                for l in open(p("RUNS", "digested_to.tsv"), encoding="utf-8", errors="replace"):
                    c = l.rstrip("\r\n").split("\t")
                    if len(c) > 3: digested[rel(c[2])] = rel(c[3])
            except OSError: pass
        to = digested.get(rel(out), "")
        if to and os.path.exists(p(*to.split("/"))): return " digested " + to
        d, b = os.path.dirname(full), os.path.basename(full)
        try: hits = sorted(n for n in os.listdir(os.path.join(d, "old")) if n.endswith("-" + b) or n == b)
        except OSError: return " FILE GONE"
        return (" moved " + rel(os.path.join(os.path.relpath(os.path.join(d, "old", hits[-1]), HERE)))) if hits else " FILE GONE"

    cache_path = p("RUNS", "unread_guard_cache.json")
    try: cache = json.load(open(cache_path, encoding="utf-8"))
    except (OSError, ValueError): cache = {}
    # 1. after SHIP: jobs absent from the baseline, plus baseline jobs modified after a --ship set back for a test
    cands = [n for n in names if n not in base] + [n for n, (m, _) in base.items() if m >= ship_e and n in names]
    cands = sorted(set(c for c in cands if c not in eaten), reverse=True)
    t0, unread, skipped, used = time.time(), [], 0, {}; graded = graded_ids()
    def read_job(jid):
        try: j = json.load(open(p("research", "jobs", "DONE", jid + ".json"), encoding="utf-8"))
        except (OSError, ValueError): return None
        meta = {"type": j.get("type") or "", "consumer": j.get("consumer") or "", "output": j.get("output") or "", "done_at": j.get("done_at") or ""}
        if not meta["done_at"]:
            try: meta["done_at"] = dt.datetime.fromtimestamp(os.stat(p("research", "jobs", "DONE", jid + ".json")).st_mtime, dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            except OSError: return None
        return meta
    for jid in cands:
        meta = cache.get(jid)
        if meta is None:
            if time.time() - t0 > READ_BUDGET_S: skipped += 1; continue
            meta = read_job(jid)
            if meta is None: continue
        used[jid] = meta
        try: done_e = when(meta["done_at"]).timestamp()
        except ValueError: continue
        if done_e <= ship_e or done_e < win_e or done_e > now_e: continue
        g = re.search(r"grade-(J\d{6})", str(meta["output"])) if meta["type"].startswith("QUALITY") else None
        if g and g.group(1) in graded: continue  # the grade is in quality_log.tsv, so it was read
        age = (now_e - done_e) / 3600
        if age >= AMBER_H: unread.append((age, jid, meta))
    # consumed jobs are never UNREAD, but their output paths are still named for the ORPHAN check; newest first, in what is left of the read budget
    for jid in sorted((n for n in names if n in eaten and n not in base), reverse=True):
        meta = cache.get(jid)
        if meta is None and time.time() - t0 <= READ_BUDGET_S: meta = read_job(jid)
        if meta is not None: used[jid] = meta
    park = parked_ids(); nparked = 0
    for age, jid, meta in sorted(unread, key=lambda x: (-x[0], x[1])):
        if jid in park:
            nparked += 1; lines.append("PARKED %s %s %.0f h, %s" % (jid, (meta["type"].split() or ["none"])[0], age, park[jid])); continue
        tag = "RED" if age >= RED_H else "AMBER"; reds += tag == "RED"
        lines.append("%s UNREAD %s %s consumer %s %s %.0f h%s" % (tag, jid, (meta["type"].split() or ["none"])[0], (meta["consumer"].split() or ["none"])[0].rstrip(",;"), rel(meta["output"]) or "no-output", age, moved_to(meta["output"])))
    if skipped: lines.append("RED UNREAD GUARD read budget %d s spent, %d post-ship jobs not read; run again, the cache keeps what was read" % (READ_BUDGET_S, skipped))
    try:
        if used != {k: cache.get(k) for k in used}:
            tmp = cache_path + ".new"; json.dump(used, open(tmp, "w", encoding="utf-8")); os.replace(tmp, cache_path)
    except OSError: pass
    # 2. BACKLOG before SHIP
    back = sum(1 for n, (m, _) in base.items() if win_e <= m < ship_e and m <= now_e and n not in eaten)
    lines.append("BACKLOG %d DONE jobs of the last 14 days finished before ship %s have no consumed.tsv row" % (back, ship.strftime("%Y-%m-%dT%H:%MZ")))
    # 3. LEDGERS
    ledgers, ledger_text = [], ""
    try: ledgers = [l.strip() for l in open(p("research", "LEDGERS.txt"), encoding="utf-8") if l.strip() and not l.startswith("#")]
    except OSError: lines.append("RED LEDGER research/LEDGERS.txt missing")
    for lg in ledgers:
        try: text = open(p(*rel(lg).split("/")), encoding="utf-8", errors="replace").read()
        except OSError: lines.append("RED LEDGER %s MISSING" % lg); reds += 1; continue
        ledger_text += text + "\n"
        n = sum(1 for l in text.splitlines() if l.lstrip().startswith("|") and "UNTRIAGED" in [c.strip() for c in l.split("|")])
        if n > LEDGER_RED: reds += 1
        lines.append("%sLEDGER %s UNTRIAGED %d" % ("RED " if n > LEDGER_RED else "", lg, n))
    # 4. ORPHANS
    if not a.no_orphans:
        named = set(rel(o) for _, o in base.values() if o) | set(rel(m.get("output")) for m in used.values() if m.get("output")) | set(rel(l) for l in ledgers) | {"research/LEDGERS.txt"}
        named |= set(rel(m.get("output")) for m in cache.values() if isinstance(m, dict) and m.get("output"))
        try:
            for n in os.listdir(p("research", "jobs", "RUNNING")):
                if n.endswith(".json"):
                    try: named.add(rel(json.load(open(p("research", "jobs", "RUNNING", n), encoding="utf-8")).get("output")))
                    except (OSError, ValueError): pass
        except OSError: pass
        cut, t1, orphans, dirs, walked, late = now_e - ORPHAN_H * 3600, time.time(), [], [], 0, 0
        def check(path, st):
            r = rel(os.path.relpath(path, HERE))
            if st.st_mtime >= cut and st.st_mtime <= now_e and r not in named and os.path.basename(r) not in ledger_text: orphans.append(r)
        try:
            for e in os.scandir(p("research")):
                if time.time() - t1 > ORPHAN_BUDGET_S: late += 1; continue
                if e.name in SKIP_DIRS or e.name.startswith("."): continue
                try: st = e.stat(follow_symlinks=False)
                except OSError: continue
                if e.is_dir(follow_symlinks=False):
                    if st.st_mtime >= cut:
                        try: dirs.append((len(os.listdir(e.path)), e.path))
                        except OSError: pass
                elif e.is_file(follow_symlinks=False): check(e.path, st)
        except OSError: pass
        for _, d in sorted(dirs):  # smallest folders first, so the budget covers the most folders
            if time.time() - t1 > ORPHAN_BUDGET_S: late += 1; continue
            walked += 1
            try:
                for e in os.scandir(d):
                    if time.time() - t1 > ORPHAN_BUDGET_S: break
                    if e.is_file(follow_symlinks=False):
                        try: check(e.path, e.stat(follow_symlinks=False))
                        except OSError: pass
            except OSError: pass
        for o in sorted(orphans)[:40]: lines.append("ORPHAN %s" % o)
        lines.append("ORPHANS %d, %d recent folders walked, %d left by the %d s budget%s" % (len(orphans), walked, late, ORPHAN_BUDGET_S, ", first 40 listed" if len(orphans) > 40 else ""))
    amber = sum(1 for l in lines if l.startswith("AMBER UNREAD"))
    lines.append("SUMMARY unread red %d amber %d, red lines %d, parked %d, now %s" % (sum(1 for l in lines if l.startswith("RED UNREAD J")), amber, sum(1 for l in lines if l.startswith("RED ")), nparked, now.strftime("%Y-%m-%dT%H:%MZ")))
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
