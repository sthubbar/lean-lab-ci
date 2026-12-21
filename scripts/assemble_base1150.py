import io

base = r"C:\Users\sthub\git-repos\lean-lab-free-nv-11-home\LeanLab\LeanLab\ExceptionalSet"

def read(p):
    with io.open(p, encoding="utf-8", newline="") as f:
        return f.read().split("\n")

d72 = read(base + r"\SPLIT_knapowski_display72_1129.lean")
t814 = read(base + r"\SPLIT_KnapowskiSections78_1129_814.lean")

# display72 split: keep 55..452 (count leaf machinery) and 467..3020 (mellin,
# contour, shifted bound, tail82, display81 assembly). Skip the prachar sorry.
part1 = "\n".join(d72[54:452])
part2 = "\n".join(d72[466:3020])

# 814: keep 25..697 (task814 support lemmas + window_direct) and 749..1005
# (L_nonneg, display73_of_window, residue upper, glue). Skip the prachar route.
t1 = "\n".join(t814[24:697])
t2 = "\n".join(t814[748:1005])

glue_stmt = """    forall_const
    ∀ c₈ a b c₃₆ : ℝ,"""

explicit = """    ∀ c₈ a b c₃₆ : ℝ,
    0 < c₈ → 6 ≤ a → a ≤ b → 0 < c₃₆ →
    ∃ c₆ c₇ K : ℝ, 0 < c₆ ∧ 0 < c₇ ∧
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (β₁ : ℝ),
      K ≤ (m : ℝ) → β₁ < 1 → χ₁ ≠ 1 → χ₁ * χ₁ = 1 →
      χ₁.LFunction (β₁ : ℂ) = 0 →
        ∀ X lam : ℝ, (m : ℝ) ≤ X → c₈ ≤ lam →
          Real.exp (-(c₃₆ * lam)) < posPrimePowSum1129 χ₁ a b X →
          c₆ * Real.exp (-(c₇ * lam)) < (1 - β₁) * Real.log X"""

old_stmt = "    type_of% @leaf_knapowski_display72_to_21_1129 := by"
assert t2.count(old_stmt) == 1, t2.count(old_stmt)
t2 = t2.replace(old_stmt, explicit + " := by")

copy_def = """open scoped Classical in
/-- The prime power sum of Knapowski display (7.2), page 176. This is a
definitionally equal copy of the sealed definition `posPrimePowSum1129` in
`KnapowskiSections78_1129.lean`, so the route leaves below can be stated with
it and the sealed leaf can be closed without a circular import. The two
definitions have the same body, so they are interchangeable by `rfl`.
AI wrote the Lean code. Binary Goldbach is open. -/
noncomputable def posPrimePowSum1129 {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (a b X : ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
      (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 1),
    1 / (n : ℝ)"""

header = """import LeanLab.ExceptionalSet.KnapowskiSplit1129
import LeanLab.PNTSieve.MertensLower
import LeanLab.Linnik1951.Mellin473
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
Base file for closing the sealed leaf `leaf_knapowski_display72_to_21_1129`
of `KnapowskiSections78_1129.lean` without a circular import. The proved route
in `SPLIT_knapowski_display72_1129.lean` and
`SPLIT_KnapowskiSections78_1129_814.lean` sits above the sealed file in the
import order, so the sealed file cannot cite it. This file carries the same
proved material one step lower. It contains no new mathematics, no new sorry,
and no statement of an existing declaration. The only new definition is a
definitionally equal copy of `posPrimePowSum1129`, needed because the leaf
statement mentions it. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150

open Real Finset DirichletCharacter
open LeanLab.ExceptionalSet.UpJ200.KnapowskiSplit1129

"""

footer = "\nend LeanLab.ExceptionalSet.UpJ200.KnapowskiDisplay72Base1150\n"

middle = """
open Filter DirichletCharacter

"""

out = header + copy_def + "\n\n" + part1 + "\n" + part2 + middle + t1 + "\n" + t2 + footer

with io.open(base + r"\KnapowskiDisplay72Base1150.lean", "w", encoding="utf-8", newline="") as f:
    f.write(out)

print("lines:", out.count("\n"))
