/-
Prime weight removal in the square window.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_square_prime_vonMangoldt_energy

namespace LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval

open LeanLab.KumchevLiu2007.BlockSplit628
open Real MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- The fixed window square sum is a bounded measurable step function of t. -/
theorem wr_integrable (Y u : ℝ) (c : ℕ → ℂ) :
    IntervalIntegrable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2)
      volume (Y / 4) Y := by
  have hmeas : Measurable (fun t : ℝ => ‖∑ m ∈ (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u), c m‖ ^ 2) := by
    simp_rw [Finset.sum_filter]
    refine (Measurable.norm (Finset.measurable_sum _ fun m _ => ?_)).pow_const 2
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add measurable_const))
  refine (intervalIntegrable_const (c := (∑ m ∈ squareWindow Y, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- The fixed window energy of a sum is at most twice the sum of the two energies. -/
theorem wr_energy_add_le {Y : ℝ} (hY : 0 ≤ Y) (u : ℝ) (a b : ℕ → ℂ) :
    additiveSquareEnergy Y u (fun m => a m + b m) ≤
      2 * additiveSquareEnergy Y u a + 2 * additiveSquareEnergy Y u b := by
  unfold additiveSquareEnergy
  have ha := (wr_integrable Y u a).const_mul (2 : ℝ)
  have hb := (wr_integrable Y u b).const_mul (2 : ℝ)
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ha hb]
  refine intervalIntegral.integral_mono_on (by linarith)
    (wr_integrable Y u _) (ha.add hb) (fun t _ => ?_)
  let S := (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u)
  rw [Finset.sum_add_distrib]
  let p := ∑ m ∈ S, a m
  let q := ∑ m ∈ S, b m
  change ‖p + q‖ ^ 2 ≤ 2 * ‖p‖ ^ 2 + 2 * ‖q‖ ^ 2
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p q) 2).trans ?_
  nlinarith [sq_nonneg (‖p‖ - ‖q‖)]

/-- The fixed window energy is nonnegative. -/
theorem wr_energy_nonneg {Y : ℝ} (hY : 0 ≤ Y) (u : ℝ) (c : ℕ → ℂ) :
    0 ≤ additiveSquareEnergy Y u c := by
  unfold additiveSquareEnergy
  exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => sq_nonneg _)

end LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval
