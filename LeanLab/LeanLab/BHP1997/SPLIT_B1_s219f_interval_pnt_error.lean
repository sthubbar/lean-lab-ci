/- Job B1 unit 9: proof of s219f_interval_pnt_error. AI wrote the Lean code. -/
import LeanLab.BHP1997.DecompF9758
import LeanLab.BHP1997.SPLIT_prime_count_interval_log_saving

/-!
The statement of `s219f_interval_pnt_error` is FALSE. This file gives an independent
refutation, simpler than `s219f_interval_pnt_error_refutation` in
DeletedCofactorIntervalAudit. At x = 1 and t = 1 the admissible set is empty, so the
degenerate pair (3, 2) may sit in the interval list, while the right side vanishes because
log 1 = 0 and 0 ^ (-1) = 0. The left side is the integral of 1 / log w over [2, 3], which is
positive. The PNT hypothesis is discharged by the lab lemma
`prime_count_interval_log_saving_proved`. Goldbach is open.
-/

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

private lemma b1u9_integral_pos : 0 < ∫ w in (2 : ℝ)..3, 1 / Real.log w := by
  have hcont : ContinuousOn (fun w : ℝ => 1 / Real.log w) (Set.uIcc 2 3) := by
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun w hw => by
        rw [Set.uIcc_of_le (by norm_num)] at hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hw.1])
    · intro w hw
      rw [Set.uIcc_of_le (by norm_num)] at hw
      exact (Real.log_pos (by linarith [hw.1])).ne'
  apply intervalIntegral.intervalIntegral_pos_of_pos_on hcont.intervalIntegrable
  · intro w hw
    exact one_div_pos.mpr (Real.log_pos (by linarith [hw.1]))
  · norm_num

/-- The target statement `s219f_interval_pnt_error` is refuted outright. -/
theorem s219f_interval_pnt_error_b1_false :
    ¬ (type_of% @s219f_interval_pnt_error) := by
  intro h
  obtain ⟨C, hC⟩ := h (ε := 1 / 10 ^ 8) (by norm_num) le_rfl
    prime_count_interval_log_saving_proved 1 one_pos
  have hr : ∀ v : ℝ, s219fAdm (1 / 10 ^ 8) 1 1 ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) ((2 : ℕ) : ℝ) v ↔
      ∃ iv ∈ ([(3, 2)] : List (ℝ × ℝ)), iv.1 < v ∧ v ≤ iv.2 := by
    intro v
    constructor
    · intro hv
      have h1 := hv.1
      have h2 := hv.2.1
      rw [Real.one_rpow] at h1
      exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
    · rintro ⟨iv, hiv, hl, hu⟩
      have heq : iv = (3, 2) := List.mem_singleton.mp hiv
      subst heq
      norm_num at hl hu
      linarith
  have hb := hC 1 1 one_pos (by rw [Real.one_rpow]) (by rw [Real.one_rpow]; norm_num)
    2 2 2 Nat.prime_two Nat.prime_two Nat.prime_two [(3, 2)] hr 3 2 (by simp)
  rw [Real.log_one, Real.zero_rpow (by norm_num), mul_zero] at hb
  have hN : ((Finset.Ioc ⌊(3 : ℝ)⌋₊ ⌊(2 : ℝ)⌋₊).filter Nat.Prime).card = 0 := by
    rw [Nat.floor_ofNat, Nat.floor_ofNat]
    decide
  rw [hN, Nat.cast_zero, zero_sub, abs_neg, intervalIntegral.integral_symm, abs_neg] at hb
  have := b1u9_integral_pos
  have h0 := abs_nonneg (∫ w in (2 : ℝ)..3, 1 / Real.log w)
  rw [abs_of_pos this] at hb
  linarith

end LeanLab.BHP1997.Upper312Route
