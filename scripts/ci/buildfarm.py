#!/usr/bin/env python3
"""BUILD FARM helper (Q50 T39). Lean-check many candidate files in parallel and report axioms per file.
  buildfarm.py plan   --list F | --files "a.lean b.lean"  [--per-shard 8] [--max-shards 256] --out plan.json
  buildfarm.py shard  I --plan plan.json --out DIR
  buildfarm.py merge  --plan plan.json --in DIR --out DIR [--strict]
Run from the repo root (the folder that holds LeanLab/). Paths are relative to that root.
BUILDFARM_LAKE, a JSON list, replaces the lake command; used by the local tests.
Not a trust boundary against a hostile file: a candidate can redefine what Lean prints. Use comparator for that."""
import argparse, json, os, re, signal, subprocess, sys, tempfile, time

SHARD_CAP = 256
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
PATH_OK = re.compile(r"^LeanLab/[A-Za-z0-9_./-]+\.lean$")
MOD = r"(?:@\[[^\]]*\]|private|public|protected|noncomputable|nonrec|unsafe|partial|meta|scoped|local)"
DECL = re.compile(r"^\s*(?:(?:open|set_option)\b[^\n]*?\bin\s+)*(?:" + MOD + r"\s*)*"
                  r"(theorem|lemma|def|abbrev|instance|structure|class\s+inductive|class\s+abbrev|class|inductive|opaque|axiom)\b"
                  r"(?:\s*\(priority\s*:=[^)]*\))?[ \t]*(.*)$")
NS = re.compile(r"^\s*(?:(?:@\[[^\]]*\]|public|meta|noncomputable)\s+)*(namespace|section|mutual|end)\b[ \t]*([^\s]*)")
IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(LeanLab\.\S+)", re.M)
PART = re.compile(r"«[^»]*»|[^.«»]+")
AXIOMS = re.compile(r"depends on axioms:\s*\[(.*?)\]", re.S)
NOAXIOMS = re.compile(r"does not depend on any axioms")
SORRY_WARN = re.compile(r"declaration uses .sorry")

TOKEN = re.compile(r"""/-|-/|--|'"'|"|\\.|\n""", re.S)

def mask(text):
    """blank comments and string bodies, keeping line structure"""
    out, last, depth, instr, line_comment = [], 0, 0, False, False
    blank = lambda s: "\n" * s.count("\n")
    for m in TOKEN.finditer(text):
        t = m.group()
        if m.start() < last: continue
        gap = text[last:m.start()]
        out.append(blank(gap) if depth or instr or line_comment else gap)
        last = m.end()
        if line_comment:
            if t == "\n": line_comment = False; out.append(t)
            elif t.endswith("\n"): line_comment = False; out.append("\n")
            continue
        if depth:
            if t == "/-": depth += 1
            elif t == "-/": depth -= 1
            out.append(blank(t))
        elif instr:
            if t == '"': instr = False; out.append(t)
            else: out.append(blank(t))
        elif t == "/-": depth = 1
        elif t == "--": line_comment = True
        elif t == "'\"'": out.append("' '")
        else:
            if t == '"': instr = True
            out.append(t)
    tail = text[last:]
    out.append(blank(tail) if depth or instr or line_comment else tail)
    return "".join(out)

def name_token(rest):
    """the declaration name at the start of rest, or empty for an anonymous one"""
    m = re.match(r"((?:«[^»]*»|[^\s(){}\[\]:«»⦃⦄,])+)", rest)
    return m.group(1).split(".{")[0].rstrip(".") if m else ""

def declarations(text):
    """(full names in file order, count of anonymous ones, count of unbalanced end lines)"""
    stack, names, anon, bad = [], [], 0, 0
    for line in mask(text).split("\n"):
        m = NS.match(line)
        if m:
            kw, arg = m.groups(); parts = PART.findall(arg)
            if kw == "namespace": stack += [("ns", p) for p in parts]
            elif kw == "section": stack += [("sec", p) for p in parts] or [("sec", "")]
            elif kw == "mutual": stack.append(("sec", ""))
            else:
                k = max(1, len(parts))
                if k > len(stack): bad += 1
                del stack[max(0, len(stack) - k):]
            continue
        d = DECL.match(line)
        if not d: continue
        name = name_token(d.group(2))
        if not name: anon += 1; continue
        if name.startswith("_root_."): full = name[7:]
        else: full = ".".join([p for kind, p in stack if kind == "ns"] + [name])
        if full not in names: names.append(full)
    return names, anon, bad

def audit_copy(text):
    """the file plus one #print axioms line per declaration; returns (new text, {line number: name})"""
    names, anon, _ = declarations(text)
    body = text if text.endswith("\n") else text + "\n"
    first = body.count("\n") + 1
    return body + "".join(f"#print axioms _root_.{x}\n" for x in names), {first + i: x for i, x in enumerate(names)}, anon

def parse_messages(stdout):
    """(line, severity, text) from lean --json output; plain text lines are accepted as a fallback"""
    out = []
    for l in stdout.splitlines():
        l = l.strip()
        if l.startswith("{"):
            try: j = json.loads(l)
            except ValueError: continue
            out.append(((j.get("pos") or {}).get("line", 0), j.get("severity", ""), str(j.get("data", ""))))
        else:
            m = re.match(r".*?:(\d+):\d+: (error|warning|info|information):?\s*(.*)", l)
            if m: out.append((int(m.group(1)), m.group(2), m.group(3)))
    return out

def judge(msgs, at, rc):
    """status, per declaration axioms and error texts; only replies on our own #print lines count"""
    axioms, errors, warned = {}, [], 0
    first_audit = min(at) if at else 10 ** 9
    for line, sev, text in msgs:
        if line in at:
            m = AXIOMS.search(text)
            if m: axioms[at[line]] = sorted(a.strip() for a in m.group(1).split(",") if a.strip())
            elif NOAXIOMS.search(text): axioms[at[line]] = []
            continue
        if sev == "error" and (line < first_audit): errors.append(f"line {line}: {' '.join(text.split())[:200]}")
        elif sev == "warning" and SORRY_WARN.search(text): warned += 1
    unanswered = [x for x in at.values() if x not in axioms]
    used = {a for v in axioms.values() for a in v}
    if rc and not errors and not msgs: errors.append(f"lean exit {rc} with no messages")
    if errors: status = "ERROR"
    elif "sorryAx" in used or warned: status = "SORRY"
    elif used - STANDARD: status = "NONSTANDARD_AXIOMS"
    elif unanswered: status = "INCOMPLETE"
    elif not at: status = "NO_DECLS"
    else: status = "CLEAN"
    return {"status": status, "axioms": axioms, "errors": errors[:5], "unanswered": unanswered,
            "sorry_warnings": warned, "nonstandard": sorted(used - STANDARD - {"sorryAx"})}

def lake_cmd():
    v = os.environ.get("BUILDFARM_LAKE")
    return json.loads(v) if v else ["lake"]

def run(cmd, limit, cwd):
    """(exit code, stdout, stderr, timed out); kills the whole process group on timeout"""
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        p = subprocess.Popen(cmd, cwd=cwd, stdout=fo, stderr=fe, start_new_session=True)
        late = False
        try: p.wait(timeout=limit)
        except subprocess.TimeoutExpired:
            late = True
            if hasattr(os, "killpg"): os.killpg(p.pid, signal.SIGKILL)
            else: p.kill()
            p.wait()
        fo.seek(0); fe.seek(0)
        return p.returncode, fo.read().decode("utf-8", "replace"), fe.read().decode("utf-8", "replace"), late

def check_file(path, timeout, build_timeout):
    t0 = time.time()
    def done(r): r.update(file=path, seconds=round(time.time() - t0, 1)); return r
    if not PATH_OK.match(path) or ".." in path or "/old/" in path:
        return done({"status": "REFUSED", "errors": ["path must be LeanLab/....lean, no .. and no old/"]})
    if not os.path.isfile(path): return done({"status": "MISSING"})
    with open(path, encoding="utf-8") as f: text = f.read()
    mods = sorted(set(IMPORT.findall(mask(text))))
    if mods:
        rc, so, se, late = run(lake_cmd() + ["build"] + mods, build_timeout, "LeanLab")
        if late or rc:
            tail = [l for l in (so + se).splitlines() if "error" in l][:5]
            return done({"status": "IMPORT_TIMEOUT" if late else "IMPORT_FAIL", "errors": tail})
    new, at, anon = audit_copy(text)
    with tempfile.TemporaryDirectory() as td:
        copy = os.path.join(td, "Candidate.lean")
        with open(copy, "w", encoding="utf-8", newline="\n") as f: f.write(new)
        rc, so, se, late = run(lake_cmd() + ["env", "lean", "--json", copy], timeout, "LeanLab")
    if late: return done({"status": "TIMEOUT", "errors": [f"over {timeout} s"]})
    r = judge(parse_messages(so), at, rc)
    if rc and r["status"] in ("CLEAN", "NO_DECLS"): r["status"], r["errors"] = "ERROR", [f"lean exit {rc}: {(se or so)[-200:]}"]
    r["anonymous_decls"] = anon
    return done(r)

def split(paths, per_shard, max_shards):
    """largest first into the lightest bin; deterministic"""
    paths = list(dict.fromkeys(paths))
    if not paths: return []
    n = min(len(paths), max(1, -(-len(paths) // max(1, per_shard))), max(1, min(max_shards, SHARD_CAP)))
    size = lambda p: os.path.getsize(p) if PATH_OK.match(p) and os.path.isfile(p) else 0
    bins, load = [[] for _ in range(n)], [0] * n
    for p in sorted(paths, key=lambda p: (-size(p), p)):
        i = min(range(n), key=lambda k: (load[k], len(bins[k]), k))
        bins[i].append(p); load[i] += size(p) + 1
    return bins

def read_list(text):
    out = []
    for line in text.splitlines():
        out += re.split(r"[\s,]+", line.split("#")[0].strip())
    return [p for p in out if p]

def write_json(path, obj):
    with open(path + ".tmp", "w", encoding="utf-8") as f: json.dump(obj, f, indent=1)
    os.replace(path + ".tmp", path)

def cmd_plan(a):
    paths = read_list(a.files) if a.files.strip() else read_list(open(a.list, encoding="utf-8").read())
    shards = split(paths, a.per_shard, a.max_shards)
    write_json(a.out, {"shards": shards})
    print(f"matrix={json.dumps(list(range(len(shards))))}")
    print(f"PLAN {sum(map(len, shards))} files in {len(shards)} shards", file=sys.stderr)

def cmd_shard(a):
    files = json.load(open(a.plan, encoding="utf-8"))["shards"][a.index]
    os.makedirs(a.out, exist_ok=True)
    out, results, t0 = os.path.join(a.out, f"shard-{a.index}.json"), [], time.time()
    for p in files:
        if time.time() - t0 > a.deadline: r = {"file": p, "status": "NOT_RUN", "errors": ["shard deadline"]}
        else:
            try: r = check_file(p, a.timeout, a.build_timeout)
            except Exception as e: r = {"file": p, "status": "TOOL_ERROR", "errors": [f"{type(e).__name__}: {e}"[:200]]}
        results.append(r); write_json(out, {"results": results})
        print(f"BUILDFARM {r['status']} {p} {r.get('seconds', 0)} s", flush=True)

def cmd_merge(a):
    planned = [p for s in json.load(open(a.plan, encoding="utf-8"))["shards"] for p in s]
    got = {}
    for dp, _, fn in os.walk(a.indir):
        for f in fn:
            if re.fullmatch(r"shard-\d+\.json", f):
                for r in json.load(open(os.path.join(dp, f), encoding="utf-8"))["results"]: got[r["file"]] = r
    rows = [got.get(p, {"file": p, "status": "NOT_RUN", "errors": ["no result from its shard"]}) for p in sorted(planned)]
    counts = {}
    for r in rows: counts[r["status"]] = counts.get(r["status"], 0) + 1
    os.makedirs(a.out, exist_ok=True)
    write_json(os.path.join(a.out, "report.json"), {"counts": counts, "files": rows})
    cell = lambda s: s.replace("|", "\\|").replace("\n", " ")
    md = [f"Build farm: {len(rows)} files. " + ", ".join(f"{k} {v}" for k, v in sorted(counts.items())), "",
          "| File | Status | Decls | Axioms | Seconds | Note |", "|---|---|---|---|---|---|"]
    for r in rows:
        ax = r.get("axioms", {})
        md.append(f"| {cell(r['file'])} | {r['status']} | {len(ax)} | {cell(', '.join(sorted({x for v in ax.values() for x in v})) or '-')} | "
                  f"{r.get('seconds', '-')} | {cell('; '.join(r.get('errors', []) or r.get('unanswered', [])[:3]))[:200]} |")
    open(os.path.join(a.out, "report.md"), "w", encoding="utf-8").write("\n".join(md) + "\n")
    print("\n".join(md))
    bad = ["NOT_RUN", "TOOL_ERROR"] + ([k for k in counts if k != "CLEAN"] if a.strict else [])
    return 1 if not rows or any(counts.get(k) for k in bad) else 0

def main(argv=None):
    ap = argparse.ArgumentParser(); sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("plan"); p.add_argument("--list", default="buildfarm/files.txt"); p.add_argument("--files", default="")
    p.add_argument("--per-shard", type=int, default=8); p.add_argument("--max-shards", type=int, default=SHARD_CAP); p.add_argument("--out", required=True)
    s = sub.add_parser("shard"); s.add_argument("index", type=int); s.add_argument("--plan", required=True); s.add_argument("--out", required=True)
    s.add_argument("--timeout", type=int, default=600); s.add_argument("--build-timeout", type=int, default=1800); s.add_argument("--deadline", type=int, default=16200)
    m = sub.add_parser("merge"); m.add_argument("--plan", required=True); m.add_argument("--in", dest="indir", required=True)
    m.add_argument("--out", required=True); m.add_argument("--strict", action="store_true")
    a = ap.parse_args(argv)
    return {"plan": cmd_plan, "shard": cmd_shard, "merge": cmd_merge}[a.cmd](a) or 0

if __name__ == "__main__":
    sys.exit(main())
