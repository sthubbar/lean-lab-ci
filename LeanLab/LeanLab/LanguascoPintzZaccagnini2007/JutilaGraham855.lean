import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_detect1129
import LeanLab.LanguascoPintzZaccagnini2007.GrahamMoments850

/-!
Graham page 84, display 4, and page 93. The mean square bridge is conditional
on the page 84 correlation theorem.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Filter
open scoped Topology

noncomputable section

/-- Graham page 84, display 3. Sum the truncated logarithmic Möbius weights over divisors. -/
def grahamLogDivisorSum855 (Z : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, if (d : ℝ) ≤ Z then (ArithmeticFunction.moebius d : ℝ) * Real.log (Z / d) else 0

/-- Graham page 84, display 4. The original log ratio times the sieve sum is the difference
of the two logarithmic divisor sums. -/
private theorem graham_weight_difference_task855 {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂)
    (n : ℕ) :
    Real.log (z₂ / z₁) * jutA1129 z₁ z₂ n = grahamLogDivisorSum855 z₂ n - grahamLogDivisorSum855 z₁ n := by
  have hz₂ := hz₁.trans hz₁₂
  rw [jutA1129, mul_sum, grahamLogDivisorSum855, grahamLogDivisorSum855, ← sum_sub_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have hℓ : Real.log (z₂ / z₁) ≠ 0 := (Real.log_pos ((one_lt_div hz₁).2 hz₁₂)).ne'
  by_cases h₁ : (d : ℝ) < z₁
  · rw [jutLam1129, ite_eq_left h₁, ite_eq_left (h₁.trans hz₁₂).le, ite_eq_left h₁.le]
    rw [Real.log_div hz₂.ne' hz₁.ne', Real.log_div hz₂.ne' hd₀.ne', Real.log_div hz₁.ne' hd₀.ne']
    ring
  · by_cases h₂ : (d : ℝ) ≤ z₂
    · rw [jutLam1129, ite_eq_right h₁, ite_eq_left h₂, ite_eq_left h₂]
      have hZ : (if (d : ℝ) ≤ z₁ then
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z₁ / d) else 0) = 0 := by
        split_ifs with h
        · rw [le_antisymm h (not_lt.mp h₁), div_self hz₁.ne', log_one, mul_zero]
        · rfl
      rw [hZ, sub_zero, ← mul_div_assoc, mul_comm (Real.log (z₂ / z₁)), div_mul_cancel₀ _ hℓ]
    · have hn₁ : ¬ (d : ℝ) ≤ z₁ := fun h => h₂ (h.trans hz₁₂.le)
      simp [jutLam1129, h₁, h₂, hn₁]

/-- Graham page 84 after the theorem and page 93. Once both cutoffs cover all divisors
of an integer above 1, the logarithmic divisor sum is independent of the cutoff. -/
private theorem graham_log_sum_eq_task855 {Z W : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hZ : (n : ℝ) ≤ Z) (hW : (n : ℝ) ≤ W) :
    grahamLogDivisorSum855 Z n = grahamLogDivisorSum855 W n := by
  have hn₀ : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hμ : ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
    have h : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
      rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
        ArithmeticFunction.one_apply]
    have h' := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h'
    simpa [show n ≠ 1 by omega] using h'
  apply sub_eq_zero.mp
  unfold grahamLogDivisorSum855
  rw [← sum_sub_distrib]
  calc
    _ = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * (Real.log Z - Real.log W) := by
      refine sum_congr rfl fun d hd => ?_
      have hdn : (d : ℝ) ≤ n := by exact_mod_cast Nat.divisor_le hd
      have hd₀ : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
      rw [ite_eq_left (hdn.trans hZ), ite_eq_left (hdn.trans hW),
        Real.log_div (hnR.trans_le hZ).ne' hd₀.ne', Real.log_div (hnR.trans_le hW).ne' hd₀.ne']
      ring
    _ = 0 := by rw [← sum_mul, hμ, zero_mul]

/-- Graham pages 84 and 93 give the upper bound form needed in Jutila page 49, Lemma 4.
CONDITIONAL ON Graham's logarithmic divisor correlation theorem. -/
theorem jutila_graham_upper_of_correlation_task855
    (hGraham : ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℕ) (x y : ℝ), 1 ≤ x → x ≤ y → y ≤ m →
      |(∑ n ∈ Icc 2 m, grahamLogDivisorSum855 x n * grahamLogDivisorSum855 y n) -
        m * Real.log x| ≤ C * m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ < z₂ → ∀ m : ℕ,
      ∑ n ∈ Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤
        C * m * (1 / Real.log (z₂ / z₁) + 1 / Real.log (z₂ / z₁) ^ 2) := by
  classical
  obtain ⟨C, hC, hG⟩ := hGraham
  refine ⟨1 + 4 * C, by positivity, ?_⟩
  intro z₁ z₂ hz₁ hz₁₂ m
  let ℓ := Real.log (z₂ / z₁)
  have hz₁₀ : 0 < z₁ := (by norm_num : (0 : ℝ) < 1).trans hz₁
  have hℓ : 0 < ℓ := Real.log_pos ((one_lt_div hz₁₀).2 hz₁₂)
  change ∑ n ∈ Icc 2 m, jutA1129 z₁ z₂ n ^ 2 ≤ (1 + 4 * C) * m * (1 / ℓ + 1 / ℓ ^ 2)
  rcases le_or_gt (m : ℝ) z₁ with hm | hm
  · have hsum : ∑ n ∈ Icc 2 m, jutA1129 z₁ z₂ n ^ 2 = 0 := by
      refine sum_eq_zero fun n hn => ?_
      obtain ⟨hn₁, hnm⟩ := mem_Icc.mp hn
      have hzn : (n : ℝ) ≤ z₁ := (by exact_mod_cast hnm : (n : ℝ) ≤ m).trans hm
      simp [jutA_small1129 _ _ hz₁₀ hz₁₂ n hzn, show n ≠ 1 by omega]
    rw [hsum]
    positivity
  let W := min z₂ (m : ℝ)
  have hW₁ : z₁ ≤ W := le_min hz₁₂.le hm.le
  have hW₂ : W ≤ (m : ℝ) := min_le_right _ _
  let A₁₁ := ∑ n ∈ Icc 2 m, grahamLogDivisorSum855 z₁ n * grahamLogDivisorSum855 z₁ n
  let A₁₂ := ∑ n ∈ Icc 2 m, grahamLogDivisorSum855 z₁ n * grahamLogDivisorSum855 W n
  let A₂₂ := ∑ n ∈ Icc 2 m, grahamLogDivisorSum855 W n * grahamLogDivisorSum855 W n
  have h₁₁ : A₁₁ ≤ m * Real.log z₁ + C * m := by
    have h := (abs_le.mp (hG m z₁ z₁ hz₁.le le_rfl hm.le)).2
    dsimp [A₁₁]
    linarith
  have h₁₂ : m * Real.log z₁ - C * m ≤ A₁₂ := by
    have h := (abs_le.mp (hG m z₁ W hz₁.le hW₁ hW₂)).1
    dsimp [A₁₂]
    linarith
  have h₂₂ : A₂₂ ≤ m * Real.log W + C * m := by
    have h := (abs_le.mp (hG m W W (hz₁.le.trans hW₁) le_rfl hW₂)).2
    dsimp [A₂₂]
    linarith
  have hclip : Real.log W - Real.log z₁ ≤ ℓ := by
    rw [show ℓ = Real.log (z₂ / z₁) from rfl,
      Real.log_div (hz₁₀.trans hz₁₂).ne' hz₁₀.ne']
    exact sub_le_sub_right (Real.log_le_log (hz₁₀.trans_le hW₁) (min_le_left _ _)) _
  have hterm (n : ℕ) (hn : n ∈ Icc 2 m) :
      ℓ * jutA1129 z₁ z₂ n = grahamLogDivisorSum855 W n - grahamLogDivisorSum855 z₁ n := by
    rw [graham_weight_difference_task855 hz₁₀ hz₁₂]
    congr 1
    rcases le_or_gt z₂ (m : ℝ) with h | h
    · rw [show W = z₂ from min_eq_left h]
    · rw [show W = (m : ℝ) from min_eq_right h.le]
      obtain ⟨hn₂, hnm⟩ := mem_Icc.mp hn
      have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact graham_log_sum_eq_task855 hn₂ (hnmR.trans h.le) hnmR
  have hsq (n : ℕ) (hn : n ∈ Icc 2 m) :
      jutA1129 z₁ z₂ n ^ 2 =
        (grahamLogDivisorSum855 W n ^ 2 + grahamLogDivisorSum855 z₁ n ^ 2 -
          2 * (grahamLogDivisorSum855 z₁ n * grahamLogDivisorSum855 W n)) / ℓ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero _ hℓ.ne')]
    have h := congrArg (fun x : ℝ => x ^ 2) (hterm n hn)
    nlinarith
  calc
    _ = (A₁₁ + A₂₂ - 2 * A₁₂) / ℓ ^ 2 := by
      rw [sum_congr rfl hsq, ← sum_div, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      simp only [A₁₁, A₂₂, A₁₂, pow_two, add_comm]
    _ ≤ _ := graham_square_bound_of_moments_task850 _ _ _ _ _ _ _ _
      (Nat.cast_nonneg _) hℓ hC hclip h₁₁ h₁₂ h₂₂

/-- Jutila pages 50 and 52. The unaveraged divisor-pair rounding majorant at the
detector scale grows faster than the length of the sum. -/
theorem jutila_graham_rounding_ratio_task855 {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun D : ℝ => jutZ2_1129 ε D ^ 2 / jutx1129 ε D) atTop atTop := by
  have h0 : Tendsto (fun D : ℝ => Real.log D / D ^ (2 * ε)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (show 0 < 2 * ε by positivity)).tendsto_div_nhds_zero
  have hpos : ∀ᶠ D : ℝ in atTop, Real.log D / D ^ (2 * ε) ∈ Set.Ioi 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
    exact div_pos (Real.log_pos hD) (Real.rpow_pos_of_pos (by linarith) _)
  have h0' := tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  have hinv : Tendsto (fun D : ℝ => (Real.log D / D ^ (2 * ε))⁻¹) atTop atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero h0'
  have h := (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hinv
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with D hD
  have h₀ : 0 < D := zero_lt_one.trans hD
  have hLog : 0 < Real.log D := Real.log_pos hD
  have hX : 0 < D ^ (1 + 12 * ε) := Real.rpow_pos_of_pos h₀ _
  change (Real.log D / D ^ (2 * ε))⁻¹ ^ 2 =
      (D ^ (1 / 2 + 8 * ε)) ^ 2 / (D ^ (1 + 12 * ε) * Real.log D ^ 2)
  rw [inv_div, div_pow]
  have hPow (r : ℝ) : (D ^ r) ^ 2 = D ^ (r * 2) := by
    rw [Real.rpow_mul h₀.le, Real.rpow_ofNat]
  rw [hPow, hPow]
  have hexp : (1 / 2 + 8 * ε) * 2 = 1 + 12 * ε + (2 * ε) * 2 := by ring
  rw [hexp, Real.rpow_add h₀]
  field_simp

#print axioms jutila_graham_rounding_ratio_task855
#print axioms graham_weight_difference_task855
#print axioms graham_log_sum_eq_task855
#print axioms jutila_graham_upper_of_correlation_task855

end

end LeanLab.LPZ2007
