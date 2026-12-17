import LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral

/-!
Split of `positive_mass_window_tail_le` from
`LeanLab.HelfgottMajor.SPLIT_positive_mass_norm_sum_integral` into two LEAF lemmas plus an assembly.

The tail bounds the multiplicity weighted Mellin mass of the strip zeros whose ordinate exceeds four,
against one half of the shifted log weight derivative integral. The argument has two steps:

1. Drop the height-four indicator. Since every summand is a norm, hence nonnegative, the tail sum is at
   most the full low-zero Mellin mass. This is a pure termwise monotonicity estimate and carries no
   analytic content.
2. Bound the full low-zero Mellin mass by one half of the shifted log weight derivative integral. This is
   the analytic zero-to-integral estimate; it carries all quantitative content and is left open for the
   analytic workers.

The assembly proves the target from the two leaves with no gap of its own. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF. The tail sum is at most the full low-zero Mellin mass: dropping the indicator `4 < ρ.im` can only
increase each nonnegative summand, so this is a pure termwise monotonicity estimate with no analytic
content. -/
theorem LEAF_tail_le_full_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 4 < ρ.val.im} (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      ‖mellinMassTerm χ δ ρ.val‖) := by
  sorry

/-- LEAF. The full low-zero Mellin mass is at most one half of the shifted log weight derivative integral.
This analytic zero-to-integral estimate carries all quantitative content of the tail bound and is left
open for the analytic workers. -/
theorem LEAF_full_sum_le_derivative_integral {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      ‖mellinMassTerm χ δ ρ.val‖) ≤
    (1 / 2) * (∫ t in (1 : ℝ)..T,
      ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ * (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  sorry

/-- Assembly of the split. The statement of `positive_mass_window_tail_le` character for character,
proved from the two LEAF lemmas with no gap of its own: the tail is bounded by the full mass, and the
full mass is bounded by the derivative integral. -/
theorem positive_mass_window_tail_le_F10061 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 4 < ρ.val.im} (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
    (1 / 2) * (∫ t in (1 : ℝ)..T,
      ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ * (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  calc
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
      Set.indicator {ρ | 4 < ρ.val.im} (fun ρ => ‖mellinMassTerm χ δ ρ.val‖) ρ) ≤
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        ‖mellinMassTerm χ δ ρ.val‖) := by
      exact LEAF_tail_le_full_sum χ δ T hT
    _ ≤ (1 / 2) * (∫ t in (1 : ℝ)..T,
      ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ * (0.15 * log ((q : ℝ) * t) + 3.389)) := by
      exact LEAF_full_sum_le_derivative_integral χ δ T hT

end LeanLab.HelfgottMajor.Decomp431a
