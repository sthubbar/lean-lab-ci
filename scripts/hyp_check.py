#!/usr/bin/env python3
"""Lean Lab HYPOTHESIS CHECK, job D4 20261225. Asks Lean itself, not the source text, what each new theorem assumes.
  CLOSED  a hypothesis that mentions no variable of the theorem, for example h : forall n, n < 10. It is a claim about the world: a cited
          input, or a false statement. A theorem that carries one must say CONDITIONAL in its own doc comment, unless a theorem on main already takes the same numbered result by name. No tool can decide its truth.
  ASSUMES  the same with the theorem's own numbers in it, for example h : forall s, 1/2 < re s -> L(s, chi) != 0, a Riemann hypothesis for one
          chi. Held in the same way. An assumption about a function, set or list of the theorem's own, or one of plain arithmetic, is an ordinary
          side condition and is not named. A claim behind a definition's name, h : GoodFor chi, is not opened up and not seen.
  CONTRADICTORY  Lean proved False from the hypotheses alone, so the theorem says nothing, whether or not its proof used that. A search that
          finds nothing proves nothing. It also fills in values, so h : forall n, n <= c is refuted at n = c + 1. The word
          is never a false alarm, silence is not a promise.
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
def tries : List String := ["contradiction", "omega", "(simp_all; done)", "linarith", "(norm_num at *; done)", "nlinarith", "(push_cast at *; linarith)"]
def clash (g : MVarId) (s : String) (beats : Nat) : MetaM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s | return false
  let st ← saveState
  tryCatchRuntimeEx (do
    let ok ← withTheReader Core.Context ({ · with maxHeartbeats := beats * 1000 }) <| withCurrHeartbeats do
      let (gs, _) ← runTactic g stx
      let e ← instantiateMVars (.mvar g)
      if !gs.isEmpty || e.hasSorry || e.hasExprMVar then return false
      check e; return true
    st.restore; return ok) fun _ => do st.restore; return false
partial def withFacts (ds : List (Name × Expr × Expr)) (k : MetaM Bool) : MetaM Bool := match ds with
  | [] => k
  | (n, t, _) :: r => withLocalDeclD n t fun _ => withFacts r k
/-- Values worth trying for a variable of type t: the theorem's own variables of that type, one more than each, twice each, a natural number above a real one, and 0, 1, 2. -/
def values (xs : Array Expr) (t : Expr) : MetaM (Array Expr) := do
  let mut o := #[]
  for x in xs do
    let tx ← inferType x
    if ← isProp tx then continue
    if ← isDefEq tx t then
      o := o.push x
      for y in [← mkNumeral t 1, x] do try o := o.push (← mkAppM ``HAdd.hAdd #[x, y]) catch _ => pure ()
    else if t.isConstOf ``Nat && (← getEnv).contains `Nat.ceil then
      try o := o.push (← mkAppM ``HAdd.hAdd #[← mkAppM `Nat.ceil #[x], mkNatLit 1]) catch _ => pure ()
  for k in [0, 1, 2] do try o := o.push (← mkNumeral t k) catch _ => pure ()
  return o
/-- What `h : forall y, P y` says about those values, at most 60 facts, through at most three variables. A premise that a hypothesis already gives is used up. -/
partial def cases (xs : Array Expr) (depth : Nat) (h : Expr) : MetaM (Array Expr) := do
  let t ← whnfR (← instantiateMVars (← inferType h))
  if t.isAppOfArity ``And 2 then return (← cases xs depth (← mkAppM ``And.left #[h])) ++ (← cases xs depth (← mkAppM ``And.right #[h]))
  let .forallE _ d _ _ := t | do
    if t.isAppOfArity ``Not 1 then if let some p := t.appArg!.app2? ``Exists then
      return ← cases xs depth (← withLocalDeclD `y p.1 fun y => do withLocalDeclD `k (p.2.beta #[y]) fun k => do mkLambdaFVars #[y, k] (.app h (← mkAppOptM ``Exists.intro #[none, some p.2, some y, some k])))
    return #[h]
  if ← isProp d then
    for x in xs do if ← isDefEq (← inferType x) d then return ← cases xs depth (.app h x)
    return #[h]
  if depth == 0 then return #[]
  let mut o := #[]
  for v in ← values xs d do
    if o.size < 60 then o := o ++ (← cases xs (depth - 1) (.app h v))
  return o
/-- Words of plain arithmetic. A claim made of these alone, 0 < D - b for all b in an interval, is a side condition; if it is false, filling in values is the tool for it. -/
def plain : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``HMod.hMod, ``Neg.neg, `Inv.inv, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Eq, ``Ne,
  ``Not, ``And, ``Or, ``Iff, ``Exists, ``True, ``False, ``OfNat.ofNat, ``OfScientific.ofScientific, ``Nat.cast, ``Int.cast, `Rat.cast, `Complex.ofReal, `abs, `Norm.norm, `Max.max, `Min.min, ``Dvd.dvd, ``Membership.mem,
  `Set.Icc, `Set.Ioc, `Set.Ico, `Set.Ioo, `Set.Ici, `Set.Ioi, `Set.Iic, `Set.Iio, `Finset.Icc, `Finset.Ioc, `Finset.Ico, `Finset.Ioo, `Finset.range, ``Nat, ``Int, `Real, `Complex, `Rat, ``Fin, `ZMod, `Units, `Units.val,
  `Nat.Prime, `Prime, `Nat.Coprime, `Squarefree, `IsSquare, `Odd, `Even, `Nat.primeFactors, `Nat.primeFactorsList, `Nat.divisors, `Nat.factorization, `Nat.floor, `Nat.ceil, `Int.floor, `Int.ceil]
/-- Does the statement speak of anything beyond plain arithmetic? Only arguments a reader sees count, not instances. -/
partial def deep (e : Expr) : MetaM Bool := do match e with
  | .forallE n d b _ | .lam n d b _ => return (← deep d) || (← withLocalDeclD n d fun x => deep (b.instantiate1 x))
  | .letE _ _ v b _ => deep (b.instantiate1 v)
  | .mdata _ b => deep b
  | .proj _ _ b => deep b
  | .const n _ => return !plain.contains n
  | .app .. => do
    let f := e.getAppFn; if ← deep f then return true
    let info := (← getFunInfo f).paramInfo
    for a in e.getAppArgs, i in [0:e.getAppNumArgs] do
      if (info[i]?.map (·.binderInfo.isExplicit)).getD true then if ← deep a then return true
    return false
  | _ => return false
/-- Does it speak about every y, under any premise, in either half of an and, or as: there is no y? -/
partial def general (t : Expr) : MetaM Bool := do match t.consumeMData with
  | .forallE n d b _ => if ← isProp d then withLocalDeclD n d fun x => general (b.instantiate1 x) else return true
  | t => if t.isAppOfArity ``And 2 then return (← general t.appFn!.appArg!) || (← general t.appArg!) else return t.isAppOfArity ``Not 1 && t.appArg!.isAppOfArity ``Exists 2
/-- A general statement about fixed objects, where only numbers and the like vary. With a function, set, list or type of the theorem's own in it, it is an ordinary side condition. -/
def claim (t : Expr) : MetaM Bool := do
  if !t.hasFVar || !(← isProp t) || !(← general t) then return false
  for f in (← getLCtx).getFVarIds do
    if t.containsFVar f then
      let u ← whnf (← f.getType)
      if u.isForall || u.isSort || [``List, ``Array, `Finset, `Multiset, `ZeroHom, `ArithmeticFunction, `Polynomial, `MeasureTheory.Measure, `Finsupp, `DFinsupp, `Equiv, `MonoidHom, `RingHom, `LinearMap].any u.getAppFn.isConstOf then return false
  deep t
def one (began : Nat) (n : Name) : MetaM Unit := do
  let some c := (← getEnv).find? n | IO.println s!"HYPLINE MISSING {n}"
  forallTelescope c.type fun xs concl => do
    for x in xs do
      let t ← instantiateMVars (← inferType x)
      if ← claim t then IO.println s!"HYPLINE ASSUMES {n} {(toString (← ppExpr t)).replace "\n" " "}"
      if (← isProp t) && !t.hasFVar then IO.println s!"HYPLINE CLOSED {n} {(toString (← ppExpr t)).replace "\n" " "}"
    if !concl.isFalse then if ← xs.anyM fun x => do isProp (← inferType x) then
      let spent := (← IO.monoMsNow) - began  -- the search is a help, not a duty: a file of many theorems must still get its verdict
      let hit (how : String) (beats : Nat) : MetaM Bool := do
        for s in tries do
          let g ← mkFreshExprMVar (mkConst ``False)
          if ← clash g.mvarId! s beats then IO.println s!"HYPLINE CONTRADICTORY {n} by {s}{how}"; return true
        return false
      if spent < 900000 then if !(← hit "" 20000) then if spent < 600000 then
        let mut fs := #[]
        for x in xs do
          let t ← whnfR (← inferType x)
          if (← isProp t) && (t.isForall || t.isAppOfArity ``And 2 || t.isAppOfArity ``Not 1) then
            fs := fs ++ (← tryCatchRuntimeEx (cases xs 3 x) fun _ => return #[])
        if fs.size > 0 then
          for x in xs do  -- what makes the natural number above a real one useful
            if (← getEnv).contains `Nat.le_ceil then try fs := fs.push (← mkAppM `Nat.le_ceil #[x]) catch _ => pure ()
          let ds : Array (Name × Expr × Expr) ← fs.mapM fun f => do return ((`k).appendIndexAfter 1, ← instantiateMVars (← inferType f), f)
          let _ ← withFacts ds.toList do hit " after filling in values" 60000
  IO.println s!"HYPLINE DONE {n}"
run_meta do
  let began ← IO.monoMsNow
  names.forM fun n => withCurrHeartbeats (one began n)
"""
def quoted(n): return "`" + ".".join(p if re.fullmatch(r"[^\W\d][\w'!?]*", p) else f"«{p}»" for p in n.split("."))
def carried(base, t):
    """Is t the lab's name for a numbered result of a paper, such as Thm4.Theorem4Paper, that a theorem on main already takes as a hypothesis? Then it is no new claim: 3 of the
    first 5 branches held here only passed on such a name. A branch cannot add to main, and seal_check.py names a new or changed definition by itself.
    Only numbered results: main also has theorems that assume RiemannHypothesis or False, and those must go on being held."""
    if not re.fullmatch(r"LeanLab[.](?:\w+[.])*(?:Theorem|Thm|Lemma|Prop|Proposition|Corollary|Cor)_?\d\w*", t): return False
    pat = r"[({][^(){}:]+ : ([A-Za-z0-9_']+[.])*" + re.escape(t.split(".")[-1]) + r"[)}]"
    return subprocess.run(["git", "grep", "-qE", "-e", pat, base, "--", "LeanLab/LeanLab/*.lean", ":!*/old/*"], capture_output=True, creationflags=NOWIN).returncode == 0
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
            if w == "DONE" or w in ("CLOSED", "ASSUMES") and re.search(r"(?i)\bconditional\b", docs.get(n.split(".")[-1], "")): continue
            if w == "CLOSED" and carried(base, detail): print(f"KNOWN INPUT {mod} {n} {detail[:200]}"); continue
            print(f"HYP {w} {mod} {n} {detail[:200]}"); bad.add(n)
        held += len(bad)
        if sum(w == "DONE" for w, *_ in lines) < len(d): lost += 1; print(f"HYP ERROR {mod} no verdict: {' '.join(out.split())[:200]}")
    print(f"HYPOTHESES {held} held of {total}, {lost} modules without a verdict")
if __name__ == "__main__": main()
