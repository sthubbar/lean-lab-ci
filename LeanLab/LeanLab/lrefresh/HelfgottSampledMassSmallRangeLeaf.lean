import LeanLab.HelfgottMajor.Feed1122DecompJ1153
import LeanLab.HelfgottMajor.Decomp526a

/-!
Leaf file for the honest reopen of `leaf_middle_sampled_mass_small_range` in `LeanLab/LeanLab/HelfgottMajor/Feed1122J1153Sampled.lean`.
The proof that branch claude/lrefresh-honest-reopen-circular-1231 removed rested on the
unproved parent `leaf_middle_sampled_mass_le`; the statement is restored as an open LEAF here and
the existing theorem delegates to this leaf.
-/

namespace LeanLab.HelfgottMajor.Feed1122J1153Sampled
open Real MeasureTheory Set LeanLab.HelfgottArcs Decomp269a Decomp269b DecompJ1153
open Decomp389b Decomp526a ZeroCount1623

/-- LEAF: P0014 pages 38 to 40, displays 4.26 and 4.31 with the numerical verification of
zeros that P0014 takes from Platt for small conductor and height, compare display 4.42 on
page 43. Class HARD. The range `q T < exp 41`, where the additive constant 3.389 of the count
error in book display 16.21 is too large for partial summation, so the sampled mass must be
bounded from the actual low zeros. This is the target restricted to that bounded range. -/
theorem leaf_middle_sampled_mass_small_range_leaf (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T) (hsmall : (q : ℝ) * T < exp 41)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T},
        Set.indicator {ρ | |ρ.val.im| ≤ 1}ᶜ
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
            ‖gaussianMellin δ ρ.val‖ ^ 2) ρ ≤
      (Sec45.nTwo + Sec45.nLog) * log (q * T) := by
  sorry

end LeanLab.HelfgottMajor.Feed1122J1153Sampled
