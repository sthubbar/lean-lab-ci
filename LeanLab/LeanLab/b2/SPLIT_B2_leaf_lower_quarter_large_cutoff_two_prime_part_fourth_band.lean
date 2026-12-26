/-
B2 reduction for leaf_lower_quarter_large_cutoff_two_prime_part_fourth_band
from LeanLab.KumchevLiu2007.SPLIT_leaf_lower_quarter_large_cutoff_two_prime_part.

The fourth band [11Y / 32, 3Y / 8] lies inside the lower quarter [Y / 4, 3Y / 8]
and the integrand is a square, so the band integral is at most the quarter
integral. The quarter estimate is the existing lab result
leaf_lower_quarter_large_cutoff_two_prime_part, which still rests on its own
open leaves upstream; this file adds no hole of its own. AI wrote the Lean
code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_lower_quarter_large_cutoff_real

namespace LeanLab.KumchevLiu2007.B2.Eq33RouteD.SixthTwin1122.QuarterParts

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open LeanLab.KumchevLiu2007.Eq33RouteD.SixthTwin1122.QuarterParts
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Reduction of the fourth band estimate to the quarter estimate by
monotonicity of the integral in its interval. -/
theorem leaf_lower_quarter_large_cutoff_two_prime_part_fourth_band (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → windowY X ε ^ ((1 : ℝ) / 6) < z →
        z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (11 * windowY X ε / 32)..(3 * windowY X ε / 8),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (if m.Prime then 0 else roughWeight z m) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ :=
    leaf_lower_quarter_large_cutoff_two_prime_part A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY
  let Y := windowY X ε
  have hY : 0 ≤ Y := by
    dsimp [Y]
    unfold windowY
    exact Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  let F : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (if m.Prime then 0 else roughWeight z m) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2
  have hfi : IntervalIntegrable F volume (Y / 4) (3 * Y / 8) :=
    short_sum_sq_intervalIntegrable _ _ _ _ _
  have hmono : (∫ t in (11 * Y / 32)..(3 * Y / 8), F t) ≤
      ∫ t in (Y / 4)..(3 * Y / 8), F t :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) (le_refl _)
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) hfi
  change (∫ t in (11 * Y / 32)..(3 * Y / 8), F t) ≤
    C * H ^ 2 / Real.log X ^ A
  refine hmono.trans ?_
  simpa [Y, F] using
    k X H hX hH hHU α q a hcop hqP hqQ hclose z hz hz6 hzY

end LeanLab.KumchevLiu2007.B2.Eq33RouteD.SixthTwin1122.QuarterParts
