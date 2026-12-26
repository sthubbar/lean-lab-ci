#!/usr/bin/env python3
"""q50_loop_check.py: may this proof close this open leaf? Self-closure and axiom check, ROUTE-TRUTH-20261221 item 5.
Static, no Lean run; uses the parser and reference walk of finish_rank.py. NOT wired into the gate.

Usage, CHECKOUT holds LeanLab/LeanLab/...:
  python3 q50_loop_check.py CHECKOUT --pair OPEN_NAME=PROOF_NAME [...]
  python3 q50_loop_check.py CHECKOUT --pairs FILE.tsv          twins.tsv, harvest.tsv or circular.tsv layout
  python3 q50_loop_check.py CHECKOUT --closed-since BASE_DIR   every step sorry in BASE_DIR and not in CHECKOUT;
                                                               BASE_DIR may hold only the changed files, at their old text
  --axioms LOG   also read real `#print axioms` output and fail on what it shows
Exit 1 when any row FAILs.

Verdicts. FAIL: CIRCULAR (closure of the proof holds the open leaf, or a sorry with the same statement),
STILL_SORRY, AXIOM (lab axiom or native_decide), STATEMENT_CHANGED, LEAN_AXIOM, MISSING.
WARN: CONDITIONAL (closure holds other sorries), LOOKALIKE (same text, names resolve differently). OK: CLEAN.
Limits: "same statement" is textual up to binder names; reordered binders or an unfolded definition pass.
finish_rank does not follow notation or macro bodies."""
import argparse, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import finish_rank as fr

FAIL = ("CIRCULAR", "STILL_SORRY", "AXIOM", "STATEMENT_CHANGED", "LEAN_AXIOM", "MISSING")
WARN = ("CONDITIONAL", "LOOKALIKE")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def statement(d):
    """Binders (with the section variables used) and conclusion, bound names replaced by their position."""
    sig, ty, _ = fr.split_signature(d.text)
    words = set(re.findall(r"[^\W\d][\w'!?]*", sig + " " + ty))
    groups = [(o, i) for o, i in d.variables if o == "[" or (":" in i and words & set(i.split(":")[0].split()))]
    names, types = [], []
    for op, inner in groups + fr.split_binders(sig):
        if ":" in inner and op != "[":
            left, right = inner.split(":", 1)
            for n in left.split():
                names.append(n); types.append(op + right)
        else:
            types.append(op + inner)
    body = " | ".join(types) + " |- " + ty
    order = {}
    for n in names: order.setdefault(n, f"v{len(order)}")
    if order:
        pat = r"(?<![\w.'])(" + "|".join(sorted(map(re.escape, order), key=len, reverse=True)) + r")(?![\w'!?])"
        body = re.sub(pat, lambda m: order[m.group(1)], body)
    return re.sub(r"\s+", "", body)


def meaning(ix, d):
    """The lab declarations the statement names, to tell a real copy from equal text in another namespace."""
    sig, ty, _ = fr.split_signature(d.text); mod = ix.module(d.file); vis = ix.visible(mod)
    bound = {n for g in fr.BINDER_RE.findall(sig + " " + ty) for n in g.split()}
    out = set()
    for tok in set(fr.TOKEN_RE.findall(sig + " " + ty)) - fr.STOP - bound:
        out.update(x.name for x in ix.resolve(tok.lstrip("."), d, mod, vis))
    return out


def lean_axioms(path):
    """name -> set of axioms, from `#print axioms` output; Lean wraps long lists over lines."""
    text = open(path, encoding="utf8", errors="replace").read(); out = {}
    for m in re.finditer(r"'([^\n]+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        out[m.group(1)] = {a.strip() for a in (m.group(2) or "").split(",") if a.strip()}
    return out


def lookup(ix, name, file=None):
    """Exact full name only, with the file when given. A tail match would check the wrong declaration."""
    hits = [x for _, x in ix.names.get(name, ())] or [x for _, x in ix.names.get("LeanLab." + name, ())]
    if file:
        hits = [x for x in hits if rel(ix, x) == file + ".lean"] or hits
    return hits[0] if hits else None


def rel(ix, d): return os.path.relpath(d.file, ix.src).replace(os.sep, "/")


def check(ix, leaf, proof, logged=None):
    """(verdict, detail). leaf and proof are Decls; they are the same Decl for a step closed in place."""
    if proof.sorry: return "STILL_SORRY", proof.name
    seen = ix.closure(proof); items = [x for x, _ in seen.values()]
    via = lambda x: " > ".join(n.replace("LeanLab.", "", 1) for n in ix.path(seen, x))
    want = statement(leaf); alike = None
    for x in items:
        if not x.sorry: continue
        if x.name == leaf.name and x.file == leaf.file: return "CIRCULAR", "holds the leaf: " + via(x)
        if statement(x) == want:
            if meaning(ix, x) == meaning(ix, leaf): return "CIRCULAR", "same statement: " + via(x)
            alike = x
    bad = sorted({x.name for x in items if x.native})
    if bad: return "AXIOM", ", ".join(bad[:3])
    others = sorted({x.name for x in items if x.sorry})
    if logged is not None:
        ax = logged.get(proof.name)
        if ax is not None:
            foreign = ax - STANDARD - ({"sorryAx"} if others else set())
            if foreign: return "LEAN_AXIOM", ", ".join(sorted(foreign))
    if alike: return "LOOKALIKE", "same text as " + via(alike)
    if others: return "CONDITIONAL", f"{len(others)} other sorry: " + ", ".join(o.replace("LeanLab.", "", 1) for o in others[:3])
    return "CLEAN", "" if logged is None or proof.name in logged else "no #print axioms line"


def read_pairs(path):
    """(open_file, open_name, proved_file, proved_name) rows of the three lab layouts."""
    lines = open(path, encoding="utf8").read().splitlines(); head = lines[0].split("\t")
    for line in lines[1:]:
        c = line.split("\t")
        if head[2] == "proofs_that_rest_on_it":
            for p in c[2].split(" ; "):
                pf, pn = p.split(" ", 1)
                yield c[0], c[1], pf, pn
        elif len(c) >= 4 and c[2] and c[3]:
            yield tuple(c[:4])


def closed_since(ix, base):
    """(leaf at base, same declaration now) for every step that lost its sorry."""
    old = fr.Index(base)
    for o in old.decls:
        if not o.sorry: continue
        now = [x for _, x in ix.names.get(o.name, ()) if rel(ix, x) == rel(old, o)] or [x for _, x in ix.names.get(o.name, ())]
        if not now: yield old, o, None   # deleted or renamed, which also makes a sorry go away
        elif not now[0].sorry: yield old, o, now[0]


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("checkout"); ap.add_argument("--pair", action="append", default=[]); ap.add_argument("--pairs")
    ap.add_argument("--closed-since"); ap.add_argument("--axioms")
    a = ap.parse_args(argv)
    ix = fr.Index(a.checkout); logged = lean_axioms(a.axioms) if a.axioms else None; rows = []
    wanted = [(None, p.split("=", 1)[0], None, p.split("=", 1)[1]) for p in a.pair]
    if a.pairs: wanted += list(read_pairs(a.pairs))
    for of, on, pf, pn in wanted:
        o, p = lookup(ix, on, of), lookup(ix, pn, pf)
        v = check(ix, o, p, logged) if o and p else ("MISSING", "leaf" if not o else "proof")
        rows.append((v[0], on, pn, v[1]))
    if a.closed_since:
        for old, o, now in closed_since(ix, a.closed_since):
            v = ("MISSING", "no longer declared, was in " + rel(old, o)) if now is None else ("STATEMENT_CHANGED", rel(ix, now)) if statement(o) != statement(now) else check(ix, now, now, logged)
            rows.append((v[0], o.name, o.name, v[1]))
    for r in rows: print("\t".join(r))
    count = {}
    for r in rows: count[r[0]] = count.get(r[0], 0) + 1
    failed = sum(n for v, n in count.items() if v in FAIL)
    print(f"checked {len(rows)}: " + (", ".join(f"{v} {n}" for v, n in sorted(count.items())) or "nothing") + f"; FAIL {failed}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    for s in (sys.stdout, sys.stderr): s.reconfigure(encoding="utf-8")
    sys.exit(main())
