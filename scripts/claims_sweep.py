#!/usr/bin/env python3
"""Lean Lab CLAIMS SWEEP: close claims nobody closed. Written 2026-12-25 by Claude, asked for by Steve live, audit D6.
Adds one RELEASED line to every CLAIMS/**/CLAIM whose last line is not RELEASED and is over 48 hours old.
Moves nothing, deletes nothing, leaves CLAIMS/old alone. Works on the checkout it is given: pull main first, then
commit and push the result yourself. This script never runs git and is not scheduled.
A last line with no readable time is printed as NO TIME and left alone.
Usage:
  python3 scripts/claims_sweep.py --dry-run     only print what would be released
  python3 scripts/claims_sweep.py               write the RELEASED lines
  options: --root DIR   repo root, default the folder above scripts/
           --hold UNIT  leave this unit alone, may be repeated, for example --hold BHP1997/SPLIT-perron_input
           --hold-file F  tab separated hold list, default CLAIMS/HOLD.tsv under the root: unit, reason, date.
                          Lines starting with # and blank lines are ignored. A listed unit is never released, and a
                          missing default file means an empty list. An unreadable named file stops the run.
"""
import argparse, datetime, os, re, sys
LIMIT_H = 48
STAMP = re.compile(r"\d{4}-\d\d-\d\dT\d\d:\d\d(?=(?::\d\d)?Z)")

def load_hold(path, required=False):
    """Read the unit column of a hold file. Missing default file: empty set. Missing required file: SystemExit."""
    if not os.path.isfile(path):
        if required: raise SystemExit(f"hold file not found: {path}")
        return set()
    with open(path, encoding="utf-8") as f:
        return {l.split("\t")[0].strip() for l in f if l.strip() and not l.lstrip().startswith("#")}

def last_line(text):
    return next((l.strip() for l in reversed(text.splitlines()) if l.strip()), "")

def plan(root, now, hold=()):
    """Return (stale, no_time): stale is a list of (path, unit, last line, holder, age in hours)."""
    base = os.path.join(root, "CLAIMS"); stale, no_time = [], []
    for d, dirs, files in os.walk(base):
        if d == base and "old" in dirs: dirs.remove("old")
        dirs.sort()
        if "CLAIM" not in files or d == base: continue
        unit = os.path.relpath(d, base).replace(os.sep, "/"); p = os.path.join(d, "CLAIM")
        if unit in hold: continue
        with open(p, encoding="utf-8", errors="replace") as f: last = last_line(f.read())
        if not last or last.startswith("RELEASED"): continue
        m = STAMP.search(last)
        try: t = datetime.datetime.strptime(m.group(0), "%Y-%m-%dT%H:%M") if m else None
        except ValueError: t = None
        if t is None or not last[:m.start()].strip(): no_time.append((unit, last)); continue
        age = (now - t).total_seconds() / 3600
        if age > LIMIT_H: stale.append((p, unit, last, last[:m.start()].strip(), age))
    return stale, no_time

def release(path, last, holder, now):
    """Append the closing line, unless the last line changed since the plan was made. Existing bytes are never rewritten."""
    with open(path, "rb+") as f:
        old = f.read()
        if last_line(old.decode("utf-8", "replace")) != last: return False
        line = f"RELEASED {holder} {now:%Y-%m-%dT%H:%MZ} by claims_sweep, over {LIMIT_H} h\n"
        f.write((b"" if old.endswith(b"\n") else b"\n") + line.encode())
    return True

def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--dry-run", action="store_true"); a.add_argument("--hold", action="append", default=[])
    a.add_argument("--hold-file", default=None)
    a.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    a = a.parse_args()
    if not os.path.isdir(os.path.join(a.root, "CLAIMS")): print("no CLAIMS folder under", a.root); return 2
    now = datetime.datetime.now(datetime.timezone.utc).replace(tzinfo=None)
    hold = set(a.hold) | (load_hold(a.hold_file, True) if a.hold_file else load_hold(os.path.join(a.root, "CLAIMS", "HOLD.tsv")))
    stale, no_time = plan(a.root, now, hold); done = 0
    for p, unit, last, holder, age in stale:
        ok = a.dry_run or release(p, last, holder, now); done += ok
        print("WOULD RELEASE" if a.dry_run else "RELEASED" if ok else "SKIPPED, changed", unit, "|", last[:100], "|", f"{age:.0f} h")
    for unit, last in no_time: print("NO TIME, left alone", unit, "|", last[:100])
    print(f"held {len(hold)} units from the hold list")
    print(f"{'DRY RUN, would release' if a.dry_run else 'released'} {done}, no time {len(no_time)}")
    return 0

if __name__ == "__main__": sys.exit(main())
