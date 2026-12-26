#!/usr/bin/env python3
"""mainwalk.py, the closure walk as one reusable module, local session 20261213 for lrefresh, Steve live 12-12 INVISIBLE WORK AUDIT.

Reads ONLY origin/main blobs of the lean-lab clone through one `git cat-file --batch` process, never the PC working copy:
the 12-12 HelfgottMajor miss was a route table reading a stale PC file. walk.py, walk2.py and walk3.py stay as the research
originals; this file generalises walk3's namespace-aware resolution and adds native_decide, axioms and named hypotheses.

What a walk reports for a root (module, declaration):
  sorry     declarations reachable from the root whose body holds sorry or admit
  native    reachable declarations that use native_decide or decide +native
  axioms    axiom declarations anywhere in the root's import closure, with reached True or False
  hyps      the root's own binders whose type head is a Prop-valued declaration of the lab, the named hypotheses it takes
  implicit  sorry in an instance or a simp lemma of the closure that the static walk cannot see used, the one blind spot
Static, so it over-follows on name clashes and can miss what a tactic uses unnamed; a 0 here is a FINISH CANDIDATE, a build with
#print axioms is the proof. Never runs lake.

CLI, from Git Bash or PowerShell, python mainwalk.py [--fetch] <command>:
  find <name> [folder]          modules on main that declare <name>, dotted suffixes allowed
  root <name> [folder]          walk one root found by name; prints one JSON line
  batch <tsv>                   lines label<TAB>name[<TAB>folder]; one JSON line per root
Cache of parsed modules, keyed by blob sha: git-repos/_closure_cache, outside OneDrive. Safe to lose.
"""
import json, os, pickle, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
LAB = os.path.dirname(os.path.dirname(HERE))
GR = os.path.dirname(LAB)
REPO = os.path.join(GR, "lean-lab")
CACHE = os.path.join(GR, "_closure_cache")
NOWIN = 0x08000000 if os.name == "nt" else 0
TOKEN = os.path.join(GR, ".lean-lab-token")

HDR = re.compile(r"^[ \t]*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|nonrec|partial|unsafe)\s+)*"
                 r"(theorem|lemma|def|abbrev|structure|instance|class|inductive|axiom|opaque|example|namespace|end|section|open|#print|#check|#eval)\b[ \t]*([^\s:({\[]*)", re.M)
DECL_KINDS = ("theorem", "lemma", "def", "abbrev", "structure", "instance", "class", "inductive", "axiom", "opaque")
TOK = re.compile(r"[A-Za-z_Ͱ-Ͽ][A-Za-z0-9_'.Ͱ-Ͽ₀-₉]*")
SORRY = re.compile(r"\b(?:sorry|admit)\b")
NATIVE = re.compile(r"\bnative_decide\b|\bdecide\s*\+\s*native\b|\bdecide\s*\(\s*config\s*:=\s*\{\s*native")
IMP = re.compile(r"^import\s+(\S+)", re.M)
BASIC = {"Nat", "Int", "Real", "Complex", "Rat", "Prop", "Type", "Set", "Finset", "List", "Fin", "Bool", "True", "False",
         "Polynomial", "Matrix", "Function", "ArithmeticFunction", "Nat.Prime", "Even", "Odd", "Prime", "ZMod", "DirichletCharacter"}
CACHE_VER = "mw4"  # mw3 files can hold an empty module left by a failed read


def _git(args, t=120, repo=None):
    r = subprocess.run(["git", "-C", repo or REPO] + args, capture_output=True, timeout=t, creationflags=NOWIN)
    return r.returncode, r.stdout.decode("utf-8", "replace"), r.stderr.decode("utf-8", "replace")


def fetch(repo=None):
    """git fetch origin main with the token helper of labpaths.GITC; returns True on success."""
    helper = "!f(){ echo username=x-access-token; printf 'password=%s\\n' \"$(tr -d '\\r\\n ' < " + TOKEN.replace("\\", "/") + ")\"; }; f"
    rc, _, _ = _git(["-c", "credential.helper=", "-c", "credential.helper=" + helper, "fetch", "-q", "origin", "main"], t=150, repo=repo)
    return rc == 0


def strip_comments(t):
    out, i, n, depth = [], 0, len(t), 0
    while i < n:
        if t.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth:
            if t.startswith("-/", i): depth -= 1; i += 2
            else:
                if t[i] == "\n": out.append("\n")
                i += 1
            continue
        if t.startswith("--", i):
            j = t.find("\n", i); i = n if j < 0 else j; continue
        if t[i] == '"':  # skip string literals so -- inside them is kept as text
            j = i + 1
            while j < n and t[j] != '"' and t[j] != "\n":
                j += 2 if t[j] == "\\" else 1
            out.append(t[i:j + 1]); i = j + 1; continue
        out.append(t[i]); i += 1
    return "".join(out)


def signature(body):
    """text of a declaration header up to its top-level := or where or first | match arm"""
    d = 0
    for i, c in enumerate(body):
        if c in "([{⟨": d += 1
        elif c in ")]}⟩": d -= 1
        elif d == 0 and body.startswith(":=", i): return body[:i]
        elif d == 0 and re.match(r"\swhere\b", body[i:i + 7]): return body[:i]
        elif d == 0 and c == "|" and i > 0 and body[i - 1] == "\n": return body[:i]
    return body[:2000]


def binders(sig):
    """[(names, type)] for the top-level binder groups of a signature"""
    out, d, start, opener = [], 0, None, None
    pairs = {"(": ")", "[": "]", "{": "}", "⦃": "⦄"}
    for i, c in enumerate(sig):
        if c in pairs:
            if d == 0: start, opener = i, c
            d += 1
        elif c in pairs.values():
            d -= 1
            if d == 0 and start is not None:
                inner = sig[start + 1:i]
                if " : " in inner or ":" in inner:
                    a, b = inner.split(":", 1)
                    out.append((a.split(), b.strip()))
                start = None
        elif d == 0 and c == ":" and not sig.startswith(":=", i):
            break  # the statement itself begins
    return out


def parse(text):
    """module text -> dict imports, decls [(fullname, kind, ns, opens, has_sorry, has_native, tokens, sig, attrs)]"""
    t = strip_comments(text)
    imports = IMP.findall(t)
    hs = list(HDR.finditer(t)); ns, opens, decls = [], [], []
    for i, h in enumerate(hs):
        kw, name = h.group(1), h.group(2)
        body = t[h.start(): hs[i + 1].start() if i + 1 < len(hs) else len(t)]
        if kw == "namespace": ns.append(name); continue
        if kw == "end":
            if ns and name and ns[-1] == name: ns.pop()
            elif ns and name and ".".join(ns).endswith(name):
                k = len(name.split(".")); ns[:] = ns[:-k] if k <= len(ns) else []
            continue
        if kw == "open": opens += [w for w in body.split()[1:] if re.match(r"^[A-Z][\w.]*$", w)]; continue
        if kw in ("section", "#print", "#check", "#eval"): continue
        if kw == "example":
            if SORRY.search(body): pass  # examples are never reachable
            continue
        if not name and kw != "instance": continue
        cur = ".".join(ns)
        if not name: name = "_inst%d" % h.start()
        fn = (cur + "." + name) if cur else name
        attrs = h.group(0).split("]")[0] if "@[" in h.group(0) else ""
        bt = re.sub(r"type_of%\s*\(?@?[A-Za-z0-9_.']+", "", body)
        toks = frozenset(TOK.findall(bt[len(h.group(0)):]))
        decls.append((fn, kw, cur, tuple(opens), bool(SORRY.search(body)), bool(NATIVE.search(body)), toks,
                      signature(body)[:4000], attrs))
    return {"imports": imports, "decls": decls}


class Main:
    def __init__(self, repo=None, ref="origin/main"):
        self.repo = repo or REPO; self.ref = ref
        rc, out, err = _git(["rev-parse", ref], repo=self.repo)
        if rc: raise SystemExit("no %s in %s: %s" % (ref, self.repo, err.strip()))
        self.commit = out.strip()
        rc, out, _ = _git(["ls-tree", "-r", ref, "LeanLab/"], t=120, repo=self.repo)
        self.tree = {}
        for line in out.splitlines():
            meta, p = line.split("\t", 1)
            if p.endswith(".lean"): self.tree[p] = meta.split()[2]
        self._p = None; self._mem = {}
        os.makedirs(CACHE, exist_ok=True)

    def _batch(self):
        if self._p is None:
            self._p = subprocess.Popen(["git", "-C", self.repo, "cat-file", "--batch"], stdin=subprocess.PIPE,
                                       stdout=subprocess.PIPE, creationflags=NOWIN)
        return self._p

    def blob(self, sha):
        for _ in range(2):  # a dead cat-file process gets one restart
            try:
                p = self._batch(); p.stdin.write((sha + "\n").encode()); p.stdin.flush()
                head = p.stdout.readline().decode().split()
            except OSError: head = []
            if len(head) >= 3 and head[1] != "missing":
                n = int(head[2]); data = p.stdout.read(n); p.stdout.read(1)
                if len(data) == n: return data.decode("utf-8", "replace")
            self._p = None
        return None

    def path(self, mod):
        p = "LeanLab/" + mod.replace(".", "/") + ".lean"
        return p if p in self.tree else None

    def module(self, mod):
        """parsed module or None when the module is not on main"""
        if mod in self._mem: return self._mem[mod]
        p = self.path(mod)
        if p is None: self._mem[mod] = None; return None
        sha = self.tree[p]; cp = os.path.join(CACHE, CACHE_VER + "-" + sha + ".pkl")
        info = None
        if os.path.exists(cp):
            try: info = pickle.load(open(cp, "rb"))
            except Exception: info = None
        if info is None:
            txt = self.blob(sha)
            if txt is None: raise RuntimeError("cannot read blob %s of %s; no result, nothing cached" % (sha[:10], mod))
            info = parse(txt)
            try:
                with open(cp + ".%d.new" % os.getpid(), "wb") as f: pickle.dump(info, f)
                os.replace(cp + ".%d.new" % os.getpid(), cp)
            except Exception: pass
        self._mem[mod] = info
        return info

    def closure(self, root_mod):
        seen, order, missing, stack = set(), [], [], [root_mod]
        while stack:
            m = stack.pop()
            if m in seen: continue
            seen.add(m); info = self.module(m)
            if info is None:
                if m.startswith("LeanLab.") or self.path(m.split(".")[0] + ".X") is not None: missing.append(m)
                continue
            order.append(m)
            for x in info["imports"]:
                if self.path(x) is not None or x.startswith("LeanLab."): stack.append(x)
        return order, missing

    def find(self, name, folder=None):
        """[(module, fullname)] declaring a name whose dotted suffix is `name`, searched with git grep on main"""
        last = name.split(".")[-1]
        spec = ["LeanLab/LeanLab/%s/" % folder] if folder else ["LeanLab/"]
        rc, out, _ = _git(["grep", "-l", "-w", "-F", "-e", last, self.ref, "--"] + spec, t=120, repo=self.repo)
        hits = []
        for line in out.splitlines():
            p = line.split(":", 1)[1] if ":" in line else line
            if not p.endswith(".lean"): continue
            mod = p[len("LeanLab/"):-len(".lean")].replace("/", ".")
            info = self.module(mod)
            for d in (info or {}).get("decls", []):
                fn = d[0]
                if fn == name or fn.endswith("." + name) or (mod + "." + fn).endswith("." + name):
                    hits.append((mod, fn))
        return hits

    def walk(self, root_mod, root_decl):
        mods, missing = self.closure(root_mod)
        full, suffix = {}, {}
        for m in mods:
            for d in self.module(m)["decls"]:
                full.setdefault(d[0], []).append((m,) + d[1:])
        for fn in full:
            parts = fn.split(".")
            for k in range(1, len(parts) + 1): suffix.setdefault(".".join(parts[-k:]), set()).add(fn)

        def resolve(w, cur, opens):
            w = w.strip(".")
            c = suffix.get(w)
            if not c:
                # generalized field notation h.foo or x.1.foo: fall back to the longest resolvable suffix, over-following on purpose
                ps = w.split(".")
                for k in range(len(ps) - 1, 0, -1):
                    c = suffix.get(".".join(ps[-k:]))
                    if c: break
                if not c: return ()
            if len(c) == 1: return c
            parts = cur.split(".") if cur else []
            for k in range(len(parts), 0, -1):
                x = ".".join(parts[:k]) + "." + w
                if x in full: return (x,)
            if w in full: return (w,)
            for o in opens:
                for oo in (o, "LeanLab." + o):
                    if oo + "." + w in full: return (oo + "." + w,)
            return c

        roots = [fn for fn in full if fn == root_decl or fn.endswith("." + root_decl)]
        if not roots and "." in root_decl:
            roots = [fn for fn in full if fn.endswith("." + root_decl.split(".")[-1])]
        par = {r: None for r in roots}; stack = list(roots); sorry, native = [], []
        while stack:
            n = stack.pop()
            for (m, kind, cur, opens, hs, hn, toks, sig, attrs) in full[n]:
                if hs: sorry.append(n)
                if hn: native.append(n)
                for w in toks:
                    for s in resolve(w, cur, opens):
                        if s not in par: par[s] = n; stack.append(s)

        def path(x):
            p = []
            while x is not None and len(p) < 10: p.append(x.split(".")[-1]); x = par.get(x)
            return " <- ".join(p)
        axioms = sorted({(fn, fn in par) for fn, ds in full.items() for d in ds if d[1] == "axiom"})
        implicit = sorted({fn for fn, ds in full.items() for d in ds
                           if d[4] and fn not in par and (d[1] == "instance" or "simp" in d[8] or "instance" in d[8])})
        hyps = []
        if roots:
            r = roots[0]; m, kind, cur, opens, hs, hn, toks, sig, attrs = full[r][0]
            for names, ty in binders(sig):
                head = (TOK.findall(ty) or [""])[0]
                if not head or head in BASIC or head.split(".")[0] in BASIC: continue
                tgt = [x for x in resolve(head, cur, opens)]
                isprop = False
                for x in tgt:
                    for dd in full.get(x, []):
                        if dd[1] in ("structure", "class") or re.search(r":\s*Prop\b", dd[7]) or re.search(r"\bProp\s*$", dd[7].strip()):
                            isprop = True
                # invisible-work 20261213: an h-named binder whose head is a capitalized name from outside the lab (RiemannHypothesis) is a named hypothesis too
                if isprop or (any(n.startswith(("h", "H")) for n in names) and (tgt or head.split(".")[-1][:1].isupper())):
                    hyps.append({"names": names, "type": " ".join(ty.split())[:200], "head": tgt[0] if tgt else head})
        return {"commit": self.commit[:10], "module": root_mod, "decl": root_decl, "roots": roots,
                "found": bool(roots), "closure_mods": len(mods), "missing_mods": missing[:20], "reached": len(par),
                "sorry": [{"decl": s, "path": path(s)} for s in sorted(set(sorry))],
                "native_decide": sorted(set(native)),
                "axioms": [{"decl": a, "reached": r} for a, r in axioms],
                "hyps": hyps, "implicit_sorry": implicit[:50]}

    def walk_name(self, name, folder=None):
        hits = self.find(name, folder)
        if not hits and folder: hits = self.find(name)
        if not hits: return {"decl": name, "found": False, "why": "no declaration on main ends in " + name}
        # prefer the module whose path is in the folder, then the shortest name
        hits.sort(key=lambda h: (0 if folder and (".%s." % folder) in ("." + h[0] + ".") else 1, len(h[1])))
        mod, fn = hits[0]
        r = self.walk(mod, fn)
        if len(hits) > 1: r["other_hits"] = ["%s:%s" % h for h in hits[1:6]]
        return r


def main(argv):
    if argv and argv[0] == "--fetch":
        if not fetch(): print("git fetch failed; origin/main here may be stale, no walk run", file=sys.stderr); return 1
        argv = argv[1:]
    if not argv: print(__doc__); return 2
    M = Main()
    cmd = argv[0]
    if cmd == "find":
        for h in M.find(argv[1], argv[2] if len(argv) > 2 else None): print("%s\t%s" % h)
    elif cmd == "root":
        print(json.dumps(M.walk_name(argv[1], argv[2] if len(argv) > 2 else None), ensure_ascii=False))
    elif cmd == "batch":
        for line in open(argv[1], encoding="utf-8"):
            parts = line.rstrip("\n").split("\t")
            if len(parts) < 2 or line.startswith("#"): continue
            label, name, folder = parts[0], parts[1], (parts[2] if len(parts) > 2 and parts[2] else None)
            try: r = M.walk_name(name, folder)
            except Exception as e: r = {"decl": name, "found": False, "why": "error %s" % e}
            r["label"] = label; print(json.dumps(r, ensure_ascii=False)); sys.stdout.flush()
    else:
        print(__doc__); return 2
    return 0


if __name__ == "__main__":
    for s in (sys.stdout, sys.stderr): s.reconfigure(encoding="utf-8")   # a Windows console is cp1252 and has no ≤
    sys.exit(main(sys.argv[1:]))
