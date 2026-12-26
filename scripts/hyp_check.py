#!/usr/bin/env python3
"""Lean Lab HYPOTHESIS CHECK, job D4 20261225. Asks Lean itself, not the source text, what each new theorem assumes.
  CLOSED  a hypothesis that mentions no variable of the theorem, for example h : forall n, n < 10. It is a claim about the world: a cited
          input, or a false statement. A theorem that carries one must say CONDITIONAL in its own doc comment. No tool can decide its truth.
  CONTRADICTORY  Lean proved False from the hypotheses alone, so the theorem says nothing, whether or not its proof used that. A search that
          finds nothing proves nothing: the word is never a false alarm, silence is not a promise.
Usage, from the repository root, modules already built:  python3 scripts/hyp_check.py [BASE]
Prints HYP <word> <module> <theorem> <detail>, and last HYPOTHESES <held> held of <n>, <m> modules without a verdict. No last line means no verdict."""
import os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from seal_check import NOWIN, decls, sh
from vacuity_check import theorems
LEAN = r"""import Lean
import %s
open Lean Meta Elab
def names : List Name := [%s]
def tries : List String := ["contradiction", "omega", "(simp_all; done)", "linarith", "(norm_num at *; done)", "nlinarith"]
def clash (g : MVarId) (s : String) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s | return false
  let st ← saveState
  try
    let ok ← withOptions (maxHeartbeats.set · 20000) <| withCurrHeartbeats do
      let (gs, _) ← runTactic g stx
      let e ← instantiateMVars (.mvar g)
      if !gs.isEmpty || e.hasSorry || e.hasExprMVar then return false
      check e; return true
    st.restore; return ok
  catch _ => st.restore; return false
def one (n : Name) : MetaM Unit := do
  let some c := (← getEnv).find? n | IO.println s!"HYPLINE MISSING {n}"
  forallTelescope c.type fun xs concl => do
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if (← isProp t) && !t.hasFVar then IO.println s!"HYPLINE CLOSED {n} {(toString (← ppExpr t)).replace "\n" " "}"
    if !concl.isFalse then if ← xs.anyM fun x => do isProp (← inferType x) then
      for s in tries do
        let g ← mkFreshExprMVar (mkConst ``False)
        if ← clash g.mvarId! s then IO.println s!"HYPLINE CONTRADICTORY {n} by {s}"; break
  IO.println s!"HYPLINE DONE {n}"
run_meta names.forM one
"""
def quoted(n): return "`" + ".".join(p if re.fullmatch(r"[^\W\d][\w'!?]*", p) else f"«{p}»" for p in n.split("."))
def main():
    base = sys.argv[1] if len(sys.argv) > 1 else sh("git merge-base HEAD origin/main")[1].strip()
    held = total = lost = 0
    rc, files = sh(f"git -c core.quotepath=off diff --name-only --no-renames --diff-filter=d {base} HEAD -- 'LeanLab/LeanLab/*.lean'")
    if rc or not base: print("HYP ERROR git diff failed"); return
    known = {}
    for f in files.split():
        rc, old = sh(f"git show {base}:'{f}'")
        if rc == 0: known.update({k: s for k, s in decls(old, path=f).items()})
    for f in files.split():
        raw = open(f, encoding="utf-8", errors="replace").read(); mod = f[len("LeanLab/"):-5].replace("/", ".")
        d = {k: s for k, s in decls(raw, path=f).items() if k[1] in ("theorem", "lemma") and known.get(k) != s}
        d = [re.sub(r"\.\{.*$", "", k[0]).split("_root_.")[-1] for k, s in d.items() if not re.search(r"\bprivate\b", s.split("theorem")[0].split("lemma")[0])]
        if not d: continue
        docs = {}
        for t in theorems(raw)[0]:
            h = raw[:t.start].rstrip(); docs[t.name.split(".")[-1]] = h[h.rfind("/--"):] if h.endswith("-/") else ""
        p = os.path.join(tempfile.mkdtemp(prefix="hyp-"), "Hyp.lean")
        open(p, "w", encoding="utf-8").write(LEAN % (mod, ", ".join(quoted(n) for n in d)))
        try: out = subprocess.run(["lake", "env", "lean", p], cwd="LeanLab", capture_output=True, encoding="utf-8", errors="replace", timeout=1500, creationflags=NOWIN).stdout
        except (subprocess.TimeoutExpired, OSError) as e: out = f"no answer, {type(e).__name__}"
        lines = re.findall(r"HYPLINE (\w+) (\S+) ?(.*)", out); total += len(d); bad = set()
        for w, n, detail in lines:
            if w == "DONE" or w == "CLOSED" and re.search(r"\bCONDITIONAL\b", docs.get(n.split(".")[-1], "")): continue
            print(f"HYP {w} {mod} {n} {detail[:200]}"); bad.add(n)
        held += len(bad)
        if sum(w == "DONE" for w, *_ in lines) < len(d): lost += 1; print(f"HYP ERROR {mod} no verdict: {' '.join(out.split())[:200]}")
    print(f"HYPOTHESES {held} held of {total}, {lost} modules without a verdict")
if __name__ == "__main__": main()
