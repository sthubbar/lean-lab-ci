#!/usr/bin/env python3
"""TWIN finder: sorry declarations whose statement is already proved under another name. Static, no Lean run.

Usage: python3 scripts/twin_finder.py CHECKOUT [--json OUT.json] [--md TABLE.md] [--all]

Reuses the parser of scripts/finish_rank.py. The statement of every theorem and lemma, binders and type, becomes a key:
binder names are numbered in order of appearance, brackets, commas and the forall sign are dropped, and a dotted name
keeps only its last part. The lab names in the two statements must also resolve to the same declarations. A sorry declaration and a theorem with no sorry in its own body and the same key are a pair.
The key is loose on purpose, so a pair is a CANDIDATE and never a proof. Only Lean decides, with a file such as
  import <leaf module>
  import <twin module>
  example : type_of% @<leaf> := @<twin>
and #print axioms on the twin.
Columns. left: sorry declarations the twin still reaches, 0 is best. DIRECT: the leaf file can import the twin file.
CYCLE: the twin file already imports the leaf file, so consumers must be pointed at the twin instead. Pairs whose twin
reaches the leaf itself are dropped, and so are private twins, which no other file can name. By default only twins with left 0 are shown; --all shows the rest.
AI wrote this script. Binary Goldbach is open.
"""
import argparse, collections, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import finish_rank as fr

TOK = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*|\d+(?:\.\d+)?|[^\s\w]")
BIND = re.compile(r"[({⦃⟨\[]\s*((?:[^\W\d][\w'!?]*\s+)*[^\W\d][\w'!?]*)\s*:(?!=)|"
                  r"[∀∃λ∑∏∫⨆⨅]\s*ᶠ?\s*((?:[^\W\d][\w'!?]*\s+)*[^\W\d][\w'!?]*)\s*(?=[,:∈≤<>≥])|"
                  r"\bfun\s+((?:[^\W\d][\w'!?]*\s+)*[^\W\d][\w'!?]*)\s*(?==>|↦|:)")
LET = re.compile(r"(?:let|have)I?\b")
DROP = set("()[]{}⦃⦄,∀:")


def statement(d):
    """(binders, type) of a theorem. Unlike fr.split_signature, a := that belongs to a let or have inside the
    statement does not end it; that cut would make different statements look equal."""
    text = d.text; depth = 0; colon = -1; pending = 0; i = 0
    while i < len(text):
        c = text[i]
        if c in fr.OPENERS: depth += 1
        elif c in fr.CLOSERS: depth -= 1
        elif depth == 0:
            if text.startswith(":=", i):
                if not pending: return (text[:colon], text[colon + 1:i]) if colon >= 0 else (text[:i], "")
                pending -= 1; i += 2; continue
            m = LET.match(text, i) if c in "lh" and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'")) else None
            if m: pending += 1; i = m.end(); continue
            if c == ":" and colon < 0: colon = i
            elif c == "|" and text[i - 1] == "\n" and colon >= 0: break
        i += 1
    return (text[:colon], text[colon + 1:i]) if colon >= 0 else (text, "")


def key(d):
    binders, ty = statement(d)
    if not ty.strip(): return None
    s = binders + " : " + ty
    local = {n for m in BIND.finditer(s) for g in m.groups() if g for n in g.split()}
    num = {}; out = []
    for t in TOK.findall(s):
        if t in DROP: continue
        head, _, tail = t.partition(".")
        if head in local:
            out.append("#%d" % num.setdefault(head, len(num)) + ("." + tail if tail else ""))
        else:
            out.append(t.split(".")[-1] if t[0].isalpha() or t[0] == "_" else t)
    return " ".join(out)


def same_refs(ix, a, b):
    """True when the lab names used by the two statements resolve to the same declarations."""
    def names(d):
        binders, ty = statement(d); mod = ix.module(d.file); vis = ix.visible(mod); out = {}
        s = binders + " : " + ty
        local = {n for m in BIND.finditer(s) for g in m.groups() if g for n in g.split()}
        for t in set(fr.TOKEN_RE.findall(s)):
            t = t.lstrip(".")
            if t.split(".")[0] in local: continue
            hit = {x.name for x in ix.resolve(t, d, mod, vis)}
            if hit: out.setdefault(t.split(".")[-1], set()).update(hit)
        return out
    x, y = names(a), names(b)
    return x.keys() == y.keys() and all(x[k] & y[k] for k in x)


def is_private(d, cache={}):
    """A private theorem cannot be named from another file."""
    if d.file not in cache: cache[d.file] = open(d.file, encoding="utf8", errors="replace").read()
    raw = cache[d.file]; m = re.search(r"\b" + d.kind + r"\b", raw[d.start:])
    return m is not None and re.search(r"\bprivate\b", raw[d.start:d.start + m.start()]) is not None


def find_twins(ix):
    decls = [d for d in ix.decls if d.kind in ("theorem", "lemma") and d.named]
    leaves = collections.defaultdict(list)
    for d in decls:
        if d.sorry:
            k = key(d)
            if k: leaves[k].append(d)
    proved = collections.defaultdict(list)
    for d in decls:
        if not d.sorry:
            k = key(d)
            if k in leaves and not is_private(d): proved[k].append(d)
    out = []
    for k, ps in proved.items():
        for p in ps:
            same = [lf for lf in leaves[k] if same_refs(ix, lf, p)]
            if not same: continue
            seen = ix.closure(p); reach = [x for x, _ in seen.values() if x.sorry]
            pm = ix.module(p.file)
            for lf in same:
                if any(x is lf for x in reach): continue
                lm = ix.module(lf.file)
                out.append({"leaf": lf.name, "leaf_mod": lm, "cls": lf.cls, "line": lf.line, "twin": p.name, "twin_mod": pm,
                            "left": len({x.name for x in reach}), "wire": "CYCLE" if lm in ix.visible(pm) and lm != pm else "DIRECT",
                            "native": any(x.native for x, _ in seen.values()), "keylen": len(k.split()),
                            "vars": bool(lf.variables or p.variables)})
    return sorted(out, key=lambda r: (r["left"], r["leaf"], r["twin"]))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("checkout"); ap.add_argument("--json"); ap.add_argument("--md"); ap.add_argument("--all", action="store_true")
    a = ap.parse_args()
    ix = fr.Index(a.checkout); rows = find_twins(ix)
    if not a.all: rows = [r for r in rows if r["left"] == 0]
    print(f"pairs {len(rows)} distinct leaves {len({r['leaf'] for r in rows})}", file=sys.stderr)
    if a.json: json.dump(rows, open(a.json, "w", encoding="utf8"), ensure_ascii=False, indent=1)
    t = ["| leaf | class | twin | left | wire |", "|---|---|---|---|---|"]
    t += [f"| {r['leaf']} | {r['cls']} | {r['twin']} | {r['left']} | {r['wire']} |" for r in rows]
    if a.md: open(a.md, "w", encoding="utf8").write("\n".join(t) + "\n")
    elif not a.json: print("\n".join(t))


if __name__ == "__main__":
    main()
