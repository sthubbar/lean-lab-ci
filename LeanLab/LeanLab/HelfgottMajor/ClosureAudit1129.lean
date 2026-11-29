import LeanLab.HelfgottMajor.MainRepairedTail1129

/-!
ROUTE BURST S3, burst fable-20261129, step tailrepoint, 2026-11-29. Wiring audit.

A small command that lists every declaration in the dependency closure of a theorem whose own
body or statement uses `sorryAx`, that is, the exact set of open LEAFs a theorem rests on.
`#print axioms` only says that some open admission is used; this says which ones. The traversal follows
every constant used in types and values, restricted to declarations of the `LeanLab` package
for speed, since Mathlib carries none.

The command is slow on the full frontier theorems, more than ten minutes each, so it is run
here only on the zero count input, where it prints the single open declaration
`ZeroCount1623.book_zero_count`. Together with `#print axioms` of
`MainRepairedTail1129.theorem_1_1_repaired_of_book`, which shows none, this proves that
the re-pointed frontier theorems rest on that one open LEAF and on nothing else, and in
particular not on `SplitGaussian123.tail_mass_of_corollary` or on
`SplitGaussian123.residue_log_derivative_bound`. The output is recorded in
build/CLAUDE-fable-20261129-tailrepoint.log.

This file states nothing and admits nothing. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.ClosureAudit1129
open Lean Elab Command

/-- Lists the declarations of the LeanLab package in the closure of the given constant that
use `sorryAx` directly. -/
elab "#sorry_closure " id:ident : command => do
  let env ← getEnv
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let inLab (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (env.header.moduleNames[idx.toNat]!).getRoot == `LeanLab
    | none => true
  let mut visited : NameSet := {}
  let mut todo : Array Name := #[name]
  let mut bad : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if visited.contains n then continue
    visited := visited.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      let used := ci.getUsedConstantsAsSet
      if used.contains ``sorryAx then bad := bad.push n
      for u in used do
        if !visited.contains u && inLab u then todo := todo.push u
  let sorted := bad.qsort (fun a b => a.toString < b.toString)
  logInfo m!"SORRY CLOSURE of {name}: {sorted.size} open declarations\n{
    MessageData.joinSep (sorted.toList.map (fun n => m!"  {n}")) "\n"}"

end LeanLab.HelfgottMajor.ClosureAudit1129

open LeanLab.HelfgottMajor.ClosureAudit1129 in
#sorry_closure LeanLab.HelfgottMajor.MainHyps123.book_zero_count_named_match

open LeanLab.HelfgottMajor.ClosureAudit1129 in
#sorry_closure LeanLab.HelfgottMajor.MainRepairedTail1129.repaired_tail_numeric
