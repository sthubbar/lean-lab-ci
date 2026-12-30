import LeanLab.ExceptionalSet.SPLIT_leaf_vaaler_sawtooth_S133base

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)

/-- LEAF: Vaaler page 192 display 2.28 and page 210 Theorem 18.
The adjacent absolute value formula has the same coefficient bound. -/
theorem vaaler_coeff_bound_natAbs940 (H : ℕ) (hH : 1 ≤ H) :
    ∀ m ∈ Finset.Icc (-(H : ℤ)) H,
      ‖(if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1))))‖ ≤ 1 := by

  intro m hm
  have hb : |(m : ℝ)| ≤ (H : ℝ) := by
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
    exact abs_le.mpr ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have h := leaf_vaaler_coeff_bound H hH m
  by_cases hz : m = 0
  · simp [hz]
  rw [ite_eq_right hz, ite_eq_left hb] at h
  rw [ite_eq_right hz, Nat.cast_natAbs, Int.cast_abs]
  have hHr : (H : ℝ) + 1 ≠ 0 := by positivity
  have hHc : (H : ℂ) + 1 ≠ 0 := by exact_mod_cast hHr
  have hπc : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hshift :
      ((m + 1).natAbs : ℝ) - ((m - 1).natAbs : ℝ) = if (0 : ℤ) < m then 2 else -2 := by
    simp only [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_sub, Int.cast_one]
    by_cases hmpos : (0 : ℤ) < m
    · have hmr : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      rw [ite_eq_left hmpos, abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) + 1),
        abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) - 1)]
      ring
    · have hmr : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      rw [ite_eq_right hmpos, abs_of_nonpos (by linarith : (m : ℝ) + 1 ≤ 0),
        abs_of_nonpos (by linarith : (m : ℝ) - 1 ≤ 0)]
      ring


  push_cast at h ⊢
  by_cases hmpos : (0 : ℤ) < m <;> simp only [hmpos, ite_true, ite_false] at h hshift
  all_goals
    have hshiftC := congrArg Complex.ofReal hshift
    push_cast at hshiftC
    rw [hshiftC]
    generalize Complex.cos ((π : ℂ) * (m : ℂ) / ((H : ℂ) + 1)) /
      Complex.sin ((π : ℂ) * (m : ℂ) / ((H : ℂ) + 1)) = cotangent at h ⊢
    convert h using 2
    field_simp [hHc, hπc]
    ring

end LeanLab.ExceptionalSet.Decomp553b
