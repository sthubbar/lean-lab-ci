import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129
import LeanLab.LanguascoPintzZaccagnini2007.GrahamMoments850

/-!
Jutila 1977 pages 49 and 50, displays 2.4 to 2.6 and Lemma 6.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

/-- Below the first cutoff the Möbius weights cancel at every index above one. -/
theorem jut_square_sum_below_cutoff856 {z₁ z₂ : ℝ} (h₁ : 1 < z₁) (h₂ : z₁ < z₂)
    {m : ℕ} (hm : (m : ℝ) ≤ z₁) :
    ∑ n ∈ Icc 2 m, jutA1129 z₁ z₂ n ^ 2 = 0 := by
  refine sum_eq_zero fun n hn => ?_
  obtain ⟨hn₂, hnm⟩ := mem_Icc.mp hn
  have hcut : (n : ℝ) ≤ z₁ := (by exact_mod_cast hnm : (n : ℝ) ≤ m).trans hm
  rw [jutA_small1129 z₁ z₂ (by linarith) h₂ n hcut, ite_eq_right (by omega : n ≠ 1)]
  norm_num

/-- Graham's two logarithmic weights differ by the Jutila weight multiplied
by the logarithm of the cutoff ratio. -/
theorem jutA_log_difference856 {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (h₂ : z₁ < z₂) (n : ℕ) :
    Real.log (z₂ / z₁) * jutA1129 z₁ z₂ n =
      (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max 0 (Real.log (z₂ / d))) -
        (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max 0 (Real.log (z₁ / d))) := by
  have hz₂ : 0 < z₂ := h₁.trans h₂
  have hlog : 0 < Real.log (z₂ / z₁) := Real.log_pos
    ((lt_div_iff₀ h₁).mpr (by simpa using h₂))
  rw [jutA1129, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hdpos : (0 : ℝ) < d := by
    exact_mod_cast (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)))
  have hlogpos {z : ℝ} (h : (d : ℝ) ≤ z) : 0 ≤ Real.log (z / d) :=
    Real.log_nonneg ((le_div_iff₀ hdpos).mpr (by simpa using h))
  have hlogneg {z : ℝ} (hz : 0 ≤ z) (h : z ≤ d) : Real.log (z / d) ≤ 0 :=
    Real.log_nonpos (div_nonneg hz hdpos.le) ((div_le_one hdpos).mpr h)
  unfold jutLam1129
  split_ifs with hd₁ hd₂
  · rw [max_eq_right (hlogpos (hd₁.trans h₂).le), max_eq_right (hlogpos hd₁.le),
      Real.log_div hz₂.ne' h₁.ne', Real.log_div hz₂.ne' hdpos.ne',
      Real.log_div h₁.ne' hdpos.ne']
    ring
  · rw [max_eq_right (hlogpos hd₂), max_eq_left (hlogneg h₁.le (le_of_not_gt hd₁)), mul_zero, sub_zero]
    field_simp
  · rw [max_eq_left (hlogneg hz₂.le (le_of_not_ge hd₂)),
      max_eq_left (hlogneg h₁.le (h₂.le.trans (le_of_not_ge hd₂)))]
    ring

/-- Graham's three moment bounds imply the stated Jutila square sum.
The upper cutoff in the third moment is clipped at the summation limit. -/
theorem jut_square_bound_of_moments856 {z₁ z₂ : ℝ} (h₁ : 1 < z₁) (h₂ : z₁ < z₂)
    (m : ℕ) (hm : z₁ < (m : ℝ)) (C : ℝ) (hC : 0 ≤ C) :
    let weight (z : ℝ) (n : ℕ) :=
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * max 0 (Real.log (z / d))
    let S := Icc 2 m
    let ℓ := Real.log (z₂ / z₁)
    (∑ n ∈ S, weight z₁ n ^ 2) ≤ (m : ℝ) * Real.log z₁ + C * m →
    (m : ℝ) * Real.log z₁ - C * m ≤ ∑ n ∈ S, weight z₁ n * weight z₂ n →
    (∑ n ∈ S, weight z₂ n ^ 2) ≤ (m : ℝ) * Real.log (min (m : ℝ) z₂) + C * m →
    (∑ n ∈ S, jutA1129 z₁ z₂ n ^ 2) ≤ (1 + 4 * C) * m * (1 / ℓ + 1 / ℓ ^ 2) := by
  intro weight S ℓ h11 h12 h22
  have hz₁ : 0 < z₁ := by linarith
  have hz₂ : 0 < z₂ := hz₁.trans h₂
  have hℓ : 0 < ℓ := Real.log_pos ((lt_div_iff₀ hz₁).mpr (by simpa using h₂))
  have hclip : Real.log (min (m : ℝ) z₂) - Real.log z₁ ≤ ℓ := by
    have hmin : 0 < min (m : ℝ) z₂ := lt_min (hz₁.trans hm) hz₂
    have h := Real.log_le_log hmin (min_le_right (m : ℝ) z₂)
    dsimp only [ℓ]
    rw [Real.log_div hz₂.ne' hz₁.ne']
    linarith
  have hexpand : (∑ n ∈ S, jutA1129 z₁ z₂ n ^ 2) =
      ((∑ n ∈ S, weight z₁ n ^ 2) + (∑ n ∈ S, weight z₂ n ^ 2) -
        2 * (∑ n ∈ S, weight z₁ n * weight z₂ n)) / ℓ ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div]
    refine sum_congr rfl fun n _ => ?_
    have hA : jutA1129 z₁ z₂ n = (weight z₂ n - weight z₁ n) / ℓ := by
      apply (eq_div_iff hℓ.ne').2
      rw [mul_comm]
      exact jutA_log_difference856 hz₁ h₂ n
    rw [hA, div_pow]
    congr 1
    ring
  rw [hexpand]
  exact graham_square_bound_of_moments_task850 (m : ℝ) (Real.log z₁)
    (Real.log (min (m : ℝ) z₂)) ℓ _ _ _ C (Nat.cast_nonneg m) hℓ hC hclip h11 h12 h22

end LeanLab.LPZ2007
