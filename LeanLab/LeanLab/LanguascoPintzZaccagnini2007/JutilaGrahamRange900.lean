import LeanLab.LanguascoPintzZaccagnini2007.JutilaCutoff856
import LeanLab.BhowmikGrimmelt2026.Minor84

/-!
Jutila 1977 pages 49 and 50, displays 2.4 to 2.6 and Lemma 4.
Graham 1978 page 84. The case where the lower cutoff includes only the unit
divisor and the upper cutoff includes every divisor uses von Mangoldt moments.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- At the extreme cutoffs the normalized Jutila weight is the difference
of the von Mangoldt function and the logarithm at the lower cutoff. -/
theorem jutA_mangoldt_small_cutoff900 {z₁ z₂ : ℝ} {n : ℕ}
    (h₁ : 1 < z₁) (h₂ : z₁ ≤ 2) (hn : 2 ≤ n) (h₃ : (n : ℝ) ≤ z₂) (h₁₂ : z₁ < z₂) :
    Real.log (z₂ / z₁) * jutA1129 z₁ z₂ n = Λ n - Real.log z₁ := by
  have hz₁ : 0 < z₁ := by linarith
  have hz₂ : 0 < z₂ := hz₁.trans h₁₂
  rw [jutA_log_difference856 hz₁ h₁₂]
  congr 1
  · have hμ : (∑ d ∈ n.divisors, (μ d : ℝ)) = 0 := by
      exact_mod_cast (show (∑ d ∈ n.divisors, μ d) = 0 by
        rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply, ite_eq_right (by omega : n ≠ 1)])
    calc
      _ = ∑ d ∈ n.divisors, (μ d : ℝ) * (Real.log z₂ - Real.log d) := by
        refine sum_congr rfl fun d hd => ?_
        have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
        have hdz : (d : ℝ) ≤ z₂ := (by exact_mod_cast Nat.divisor_le hd : (d : ℝ) ≤ n).trans h₃
        rw [max_eq_right (Real.log_nonneg ((one_le_div hdpos).2 hdz)),
          Real.log_div hz₂.ne' hdpos.ne']
      _ = _ := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hμ, zero_mul, zero_sub]
        simpa only [ArithmeticFunction.log_apply, neg_neg] using
          congrArg Neg.neg (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  · rw [sum_eq_single_of_mem 1 ((Nat.one_mem_divisors (n := n)).2 (by omega)) (fun d hd hne => by
      have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by
        have := Nat.pos_of_mem_divisors hd
        omega)
      have hdpos : (0 : ℝ) < d := by linarith
      rw [max_eq_left (Real.log_nonpos (div_nonneg hz₁.le hdpos.le)
        ((div_le_one hdpos).2 (h₂.trans hd₂))), mul_zero])]
    simp [max_eq_right (Real.log_nonneg h₁.le)]

/-- Jutila Lemma 4 on the range where the upper cutoff covers the sample and the
lower cutoff is at most two. The constant seven follows from the Chebyshev bound. -/
theorem jut_graham_small_lower_large_upper900 {z₁ z₂ : ℝ} {m : ℕ}
    (h₁ : 1 < z₁) (h₂ : z₁ ≤ 2) (h₁₂ : z₁ < z₂) (h₃ : (m : ℝ) ≤ z₂) :
    ∑ n ∈ Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
      7 * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by
  let L := Real.log (z₂ / z₁)
  have hz₁ : 0 < z₁ := by linarith
  have hz₂ := hz₁.trans h₁₂
  have hL : 0 < L := Real.log_pos ((one_lt_div hz₁).2 h₁₂)
  have hlog₁ : 0 ≤ Real.log z₁ := Real.log_nonneg h₁.le
  have hlog₁' : Real.log z₁ ≤ 1 := (Real.log_le_sub_one_of_pos hz₁).trans (by linarith)
  by_cases hm : 2 ≤ m
  · have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have hlogm : Real.log m ≤ L + 1 := by
      have h := Real.log_le_log hmpos h₃
      have he : L = Real.log z₂ - Real.log z₁ := Real.log_div hz₂.ne' hz₁.ne'
      linarith
    have hsum : (∑ n ∈ Icc 2 m, jutA1129 z₁ z₂ n ^ 2) * L ^ 2 ≤
        6 * (m : ℝ) * Real.log m + m := by
      calc
        _ = ∑ n ∈ Icc 2 m, (Λ n - Real.log z₁) ^ 2 := by
          rw [sum_mul]
          apply sum_congr rfl
          intro n hn
          obtain ⟨hn₂, hnm⟩ := mem_Icc.mp hn
          have hn₃ : (n : ℝ) ≤ z₂ := (by exact_mod_cast hnm : (n : ℝ) ≤ m).trans h₃
          rw [mul_comm, ← mul_pow, jutA_mangoldt_small_cutoff900 h₁ h₂ hn₂ hn₃ h₁₂]
        _ ≤ ∑ n ∈ Icc 2 m, (Λ n ^ 2 + 1) := by
          refine sum_le_sum fun n _ => ?_
          nlinarith only [mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)) hlog₁,
            pow_le_pow_left₀ hlog₁ hlog₁' 2]
        _ ≤ _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
          apply add_le_add
          · refine le_trans (sum_le_sum_of_subset_of_nonneg
              (Icc_subset_Icc_left (by decide : (1 : ℕ) ≤ 2)) (fun _ _ _ => sq_nonneg _)) ?_
            exact LeanLab.BhowmikGrimmelt2026.mangoldt_energy84 m
          · exact_mod_cast (show (Icc 2 m).card ≤ m by rw [Nat.card_Icc]; omega)
    change _ ≤ 7 * (m : ℝ) * (1 / L + 1 / L ^ 2)
    rw [show 7 * (m : ℝ) * (1 / L + 1 / L ^ 2) = (7 * m * (L + 1)) / L ^ 2 by
      field_simp]
    apply (le_div_iff₀ (sq_pos_of_pos hL)).2
    nlinarith only [hsum, mul_le_mul_of_nonneg_left hlogm hmpos.le, mul_nonneg hmpos.le hL.le]
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hm), sum_empty]
    positivity

#print axioms jutA_mangoldt_small_cutoff900
#print axioms jut_graham_small_lower_large_upper900

end LeanLab.LPZ2007
