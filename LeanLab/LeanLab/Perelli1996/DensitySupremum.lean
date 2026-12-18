/-
Perelli 1996, page 485. The supremum in equation 25.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Perelli1996.Character632

namespace LeanLab.Perelli1996.DensitySupremum

open Real LeanLab.Perelli1996.Decomp88


/-- Page 485 equation 25. Take the supremum of the pointwise density
majorants across the rectangle in equation 18. -/
theorem density_sup_saving (N k ε B d : ℝ)
    (hN : Real.exp 1 ≤ N) (hk : 0 < k) (hε : 0 < ε)
    (hd : d ≤ (12 * k - 1) * B) :
    Real.log N ^ d * sSup ((fun σ : ℝ =>
        N ^ (2 * σ - 1) * N ^ (12 * (5 / 6 - k * ε / 2) * (1 - σ) / 5)) ''
      Set.Icc (1 / 2) (1 - (10 * B / ε) * (Real.log (Real.log N) / Real.log N))) ≤
      N * Real.log N ^ (-B) := by
  have hN1 := (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hN
  have hN0 := zero_lt_one.trans hN1
  have hL := Real.log_pos hN1
  by_cases hstrip : (1 / 2 : ℝ) ≤ 1 - (10 * B / ε) * (Real.log (Real.log N) / Real.log N)
  · rw [mul_comm, ← le_div_iff₀ (Real.rpow_pos_of_pos hL d)]
    apply csSup_le ((Set.nonempty_Icc.mpr hstrip).image _)
    rintro y ⟨σ, hσ, rfl⟩
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hL d)).2
    change
      (N ^ (2 * σ - 1) * N ^ (12 * (5 / 6 - k * ε / 2) * (1 - σ) / 5)) * Real.log N ^ d ≤
        N * Real.log N ^ (-B)
    rw [mul_comm _ (Real.log N ^ d), ← Real.rpow_add hN0]
    exact density_good_character_saving N k ε B d σ hN hk hε hd hσ.2
  · rw [Set.Icc_eq_empty hstrip, Set.image_empty, Real.sSup_empty, mul_zero]
    positivity


end LeanLab.Perelli1996.DensitySupremum
