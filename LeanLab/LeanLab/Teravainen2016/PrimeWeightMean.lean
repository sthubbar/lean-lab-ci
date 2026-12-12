/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SelbergIntervalMean
import LeanLab.Teravainen2016.NormalizationSplit
import LeanLab.Teravainen2016.ThresholdFalsifierF2551

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/--The prime weight in display 3.4 has bounded mean with an absolute constant. -/
theorem prime_weight_mass_from_selberg :
    ∃ K : ℝ, 0 < K ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
      0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ N : ℕ, 1 ≤ N →
        ∑ n ∈ range N, fW (WW J w) b N n ≤ K * N := by
  obtain ⟨c,hc,H⟩ := paper_enveloping_normalization_input_of_leaves
  refine ⟨2*c, by positivity, ?_⟩
  intro J w hJ hw b hb hbW hamen N hN
  have hw3 : 3 ≤ w := by
    have h : (10 : ℝ) ≤ wBig := by
      unfold wBig
      exact (by norm_num : (10 : ℝ) ≤ 10 ^ (1 : ℝ)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Real.one_le_rpow (by norm_num) (by positivity)))
    exact_mod_cast (show (3:ℝ) ≤ w by linarith)
  have hW : 0 < WW J w := lt_of_lt_of_le zero_lt_one hamen.1
  have hW6 : (6:ℤ) ≤ WW J w :=
    (by norm_num : (6:ℤ) ≤ 6^3).trans (Int.le_of_dvd hW hamen.2.1)
  calc
    _ ≤ ∑ n ∈ range N, c * envelopingBeta w (WW J w) b N n := by
      apply sum_le_sum
      intro n _
      by_cases hn : fW (WW J w) b N n = 0
      · rw [hn]; exact mul_nonneg hc.le (envelopingBeta_nonneg _ _ _ _ _)
      have h := fW_ne_zero hn
      have hn0 : n ≠ 0 := by
        intro hn'
        have hnneg : (N:ℝ) / 3 < 0 := by simpa [hn'] using h.1
        linarith [Nat.cast_nonneg (α := ℝ) N]
      rw [good_enveloping_plateau hN hw3 hn0 h.2.2
        (cross_scale_sieving_level_lt hW6 hb hN le_rfl (by omega) h.1)]
      simpa only [fW, ite_eq_left h] using H J w hJ hw N N hN le_rfl (by omega)
    _ = c * ∑ n ∈ range N, envelopingBeta w (WW J w) b N n := (mul_sum _ _ _).symm
    _ ≤ c * (2 * N) := mul_le_mul_of_nonneg_left (selberg_interval_mean_bound hJ hw hb hbW hamen hN) hc.le
    _ = _ := by ring

/--The universal quantifier on the density constant in the lab threshold
contradicts the bounded mean of the prime weight. -/
theorem universal_weighted_prime_threshold_false :
    ¬ type_of% @leaf_threshold_inequality_F2551 := by
  apply not_leaf_threshold_inequality_F2551_of_upper
  obtain ⟨K, _, H⟩ := prime_weight_mass_from_selberg
  intro J w hJ hw b hb hbW hamen
  refine ⟨K, 1, ?_⟩
  intro N hN
  refine le_trans ?_ (H J w hJ hw b hb hbW hamen N hN)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ =>
    fW_nonneg _ _ (lt_of_lt_of_le zero_lt_one hamen.1) N n)

end LeanLab.Teravainen2016
