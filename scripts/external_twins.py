#!/usr/bin/env python3
"""EXTERNAL TWIN finder: open lab leaves whose statement is already proved in another Lean project. Static, no Lean run.

Usage: python3 scripts/external_twins.py CHECKOUT EXTERNAL_DIR [EXTERNAL_DIR ...] [--json OUT.json] [--md TABLE.md]

CHECKOUT is a lean-lab checkout. Each EXTERNAL_DIR is a folder of .lean files from another project, for example
lean/Conjectures/Goldbach of github.com/CGandGameEngineLearner/goldbach-proofs, the goldbach.tech platform, Apache-2.0.
Every sorry theorem or lemma of the lab gets the loose key of scripts/twin_finder.py: binder names numbered, brackets
and the forall sign dropped, dotted names cut to their last part. Every external theorem or lemma whose own body has no
sorry gets the same key, from a light parser of its own. Equal keys make a CANDIDATE, never a proof.
A second, looser test, the fingerprint, catches statements written with other variable names, other binder
shapes or Nat.Prime p against p.Prime: the multiset of numerals and the set of constant names, last part only, with
bound variables and Lean keywords removed. Only leaves with two or more numerals other than 0, 1 and 2 take part, so the
numbers carry the match. Column how says key or fingerprint.
Column mathlib: yes when every name in the lab statement that is not a bound variable resolves to no lab declaration,
so the statement is in Mathlib's terms only; such a pair is the strongest candidate. A pair with lab names may still be
a false match, because two projects can use one short name for different things.
Only Lean decides. The other project may be on another Lean and Mathlib version, so a match is checked by porting the
proof file with its license notice and building `example : type_of% @leaf := @port` in the lab.
AI wrote this script. Binary Goldbach is open.
"""
import argparse, collections, json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import finish_rank as fr
import twin_finder as tf

DECL = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|noncomputable|nonrec)[ \t]+)*"
                  r"(theorem|lemma)[ \t]+([^\s:({\[⦃]+)", re.M)
NEXT = re.compile(r"^[ \t]*(?:@\[|theorem\b|lemma\b|def\b|abbrev\b|instance\b|example\b|structure\b|class\b|inductive\b|"
                  r"namespace\b|end\b|section\b|open\b|variable\b|noncomputable\b|private\b|protected\b|#)", re.M)


class X:
    __slots__ = ("name", "text", "file", "line", "private")


def external_decls(root):
    for dp, dn, fn in os.walk(root):
        dn.sort()
        for f in sorted(fn):
            if not f.endswith(".lean"): continue
            path = os.path.join(dp, f)
            raw = open(path, encoding="utf8", errors="replace").read(); code = fr.blank(raw)
            ns = []
            for m in DECL.finditer(code):
                nxt = NEXT.search(code, m.end()); end = nxt.start() if nxt else len(code)
                body = code[m.end():end]
                if re.search(r"(?<![\w.])sorry\b", body) or re.search(r"\badmit\b", body): continue
                x = X(); x.name = m.group(2); x.text = body; x.file = path; x.line = code.count("\n", 0, m.start()) + 1
                x.private = "private" in code[m.start():m.start(1)]
                yield x


KW = set("fun let have in if then else by at with match Type Prop Sort true false".split())
NUM = re.compile(r"\d+(?:\.\d+)?")


def fingerprint(d):
    binders, ty = tf.statement(d)
    if not ty.strip(): return None
    s = binders + " : " + ty
    local = {n for m in tf.BIND.finditer(s) for g in m.groups() if g for n in g.split()}
    nums = sorted(t for t in NUM.findall(s))
    if len([t for t in set(nums) if t not in ("0", "1", "2")]) < 2: return None
    names = set()
    for t in tf.TOK.findall(s):
        if not (t[0].isalpha() or t[0] == "_"): continue
        if t.split(".")[0] in local or t in KW: continue
        names.add(t.split(".")[-1])
    names -= {"Prime", "Nat", "Real", "Int", "Finset", "Set"}
    return (tuple(nums), tuple(sorted(names)))


def lab_names_in(ix, d):
    binders, ty = tf.statement(d); s = binders + " : " + ty
    local = {n for m in tf.BIND.finditer(s) for g in m.groups() if g for n in g.split()}
    mod = ix.module(d.file); vis = ix.visible(mod); out = set()
    for t in set(fr.TOKEN_RE.findall(s)):
        t = t.lstrip(".")
        if t.split(".")[0] in local: continue
        if ix.resolve(t, d, mod, vis): out.add(t)
    return sorted(out)


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("checkout"); ap.add_argument("external", nargs="+"); ap.add_argument("--json"); ap.add_argument("--md")
    a = ap.parse_args()
    ix = fr.Index(a.checkout)
    leaves = collections.defaultdict(list); prints = collections.defaultdict(list)
    for d in ix.decls:
        if d.kind in ("theorem", "lemma") and d.named and d.sorry:
            k = tf.key(d)
            if k and len(k.split()) >= 6: leaves[k].append(d)
            f = fingerprint(d)
            if f: prints[f].append(d)
    print(f"lab sorry leaves with a key: {sum(map(len, leaves.values()))}, with a fingerprint: {sum(map(len, prints.values()))}", file=sys.stderr)
    rows = []; n = 0
    for root in a.external:
        for x in external_decls(root):
            n += 1
            k = tf.key(x); hits = [(lf, "key") for lf in leaves.get(k, [])] if k else []
            if not hits:
                f = fingerprint(x)
                if f: hits = [(lf, "fingerprint") for lf in prints.get(f, [])]
            for lf, how in hits:
                names = lab_names_in(ix, lf)
                rows.append({"leaf": lf.name, "leaf_mod": ix.module(lf.file), "line": lf.line, "cls": lf.cls,
                             "ext": x.name, "ext_file": os.path.relpath(x.file, os.path.dirname(os.path.abspath(root))),
                             "ext_line": x.line, "private": x.private, "mathlib": not names, "lab_names": names,
                             "keylen": len(k.split()) if k else 0, "how": how})
    print(f"external theorems read: {n}; pairs {len(rows)}; distinct leaves {len({r['leaf'] for r in rows})}", file=sys.stderr)
    rows.sort(key=lambda r: (r["how"] != "key", not r["mathlib"], -r["keylen"], r["leaf"]))
    if a.json: json.dump(rows, open(a.json, "w"), indent=1, ensure_ascii=False)
    if a.md:
        with open(a.md, "w") as f:
            f.write("| how | mathlib | leaf | lab module | external theorem | external file |\n|---|---|---|---|---|---|\n")
            for r in rows:
                f.write(f"| {r['how']} | {'yes' if r['mathlib'] else 'no'} | `{r['leaf']}` | {r['leaf_mod']} | `{r['ext']}` | {r['ext_file']}:{r['ext_line']} |\n")
    for r in rows[:40]:
        print(("M " if r["mathlib"] else "  ") + r["leaf"], "<-", r["ext"], r["ext_file"])


if __name__ == "__main__":
    main()
