import Mathlib

namespace LeanLab.BHP1997.DecompC165d

/-- Exponential contour savings dominate every prescribed logarithmic power. -/
theorem f11051_eventually_exp_neg_rpow_le (A a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ L : ℝ in Filter.atTop,
      1 ≤ L ∧ Real.exp (-(c * L ^ a)) ≤ L ^ (-A) := by
  have ht : Filter.Tendsto (fun L : ℝ => L ^ a) Filter.atTop Filter.atTop :=
    tendsto_rpow_atTop ha
  have hb := (isLittleO_rpow_exp_pos_mul_atTop (A / a) hc).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ), ht.eventually hb] with L hL hbound
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hpow : (L ^ a) ^ (A / a) = L ^ A := by
    rw [← Real.rpow_mul hLpos.le]
    congr 1
    field_simp
  have hpow_nonneg : 0 ≤ (L ^ a) ^ (A / a) :=
    Real.rpow_nonneg (Real.rpow_nonneg hLpos.le _) _
  rw [Real.norm_eq_abs, abs_of_nonneg hpow_nonneg, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), one_mul, hpow] at hbound
  refine ⟨hL, ?_⟩
  rw [Real.exp_neg, Real.rpow_neg hLpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hLpos A) hbound

/-- The lower height cutoff absorbs the reciprocal height into any logarithmic saving. -/
theorem f11051_height_log_saving (A : ℝ) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| →
        1 / |t| ≤ Real.log x ^ (-A) := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp
    (f11051_eventually_exp_neg_rpow_le A (1 / 3) 1 (by norm_num) zero_lt_one)
  refine ⟨Real.exp (max L₀ 1), ?_⟩
  intro x hx t ht
  have hlog : max L₀ 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hx
  have hdecay := (hL₀ (Real.log x) ((le_max_left L₀ 1).trans hlog)).2
  have hheight := inv_anti₀ (Real.exp_pos (Real.log x ^ (1 / 3 : ℝ))) ht
  rw [← Real.exp_neg] at hheight
  simpa only [one_div] using hheight.trans (by simpa only [one_mul] using hdecay)

#print axioms f11051_eventually_exp_neg_rpow_le
#print axioms f11051_height_log_saving

end LeanLab.BHP1997.DecompC165d
