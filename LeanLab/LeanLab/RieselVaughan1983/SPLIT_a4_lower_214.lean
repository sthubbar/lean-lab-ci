import LeanLab.RieselVaughan1983.S143SplitLemma3

/-!
Split of the lower bound leaf `a4_lower_214`.
The numerical lower bound on A4 is assembled from one-sided estimates of Euler's
constant, the first Stieltjes constant, log 2 squared over 4, the constant A3
and the prime sum A2.
-/

namespace LeanLab.RieselVaughan1983.S143SplitLemma3
open Real MeasureTheory
open LeanLab.RieselVaughan1983.Lemma2 LeanLab.RieselVaughan1983.Lemma3
noncomputable section

/-- LEAF: lower bound on Euler's constant to control its sign. -/
theorem leaf_gamma_lower : (5772156 / 10000000 : ℝ) < eulerMascheroniConstant := by
  sorry

/-- LEAF: upper bound on Euler's constant used through the negative square term. -/
theorem leaf_gamma_upper : eulerMascheroniConstant < (5772157 / 10000000 : ℝ) := by
  have hint : (∑ k ∈ Finset.range 2048, (((10 ^ 15 : ℕ) + k) / (k + 1))) = (8202078771818742 : ℕ) := by
    decide +kernel
  have hH : harmonic 2048 ≤ (8202078771818742 / 10 ^ 15 : ℚ) := by
    have hle : (∑ k ∈ Finset.range 2048, ((↑(k + 1) : ℚ))⁻¹) ≤
        ∑ k ∈ Finset.range 2048, ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 15) := by
      apply Finset.sum_le_sum
      intro k hk
      have hmod : (10 ^ 15 + k) % (k + 1) ≤ k := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos k))
      have hprod : (10 ^ 15 : ℕ) ≤ ((10 ^ 15 + k) / (k + 1)) * (k + 1) := by
        have h := Nat.div_add_mod' (10 ^ 15 + k) (k + 1); omega
      have hqprod : (10 ^ 15 : ℚ) ≤ ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ)) * (k + 1) := by exact_mod_cast hprod
      have hq := div_le_div_of_nonneg_right hqprod (by positivity : (0 : ℚ) ≤ (10 ^ 15 : ℚ) * (k + 1))
      have hkpos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
      have h15 : (10 ^ 15 : ℚ) ≠ 0 := by norm_num
      have e1 : (10 ^ 15 : ℚ) / (10 ^ 15 * (k + 1)) = ((k + 1 : ℕ) : ℚ)⁻¹ := by
        field_simp [hkpos.ne', h15]; push_cast; ring
      have e2 : (((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ)) * (k + 1)) / (10 ^ 15 * (k + 1)) =
          ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ)) / 10 ^ 15 := by field_simp [hkpos.ne', h15]
      rw [e1, e2] at hq
      exact hq
    have hsum_eq : (∑ k ∈ Finset.range 2048, ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 15)) =
        (8202078771818742 / 10 ^ 15 : ℚ) := by
      calc (∑ k ∈ Finset.range 2048, ((((10 ^ 15 + k) / (k + 1) : ℕ) : ℚ) / 10 ^ 15))
          = (((∑ k ∈ Finset.range 2048, ((10 ^ 15 + k) / (k + 1))) : ℕ) : ℚ) / 10 ^ 15 := by
              rw [Nat.cast_sum, Finset.sum_div]
        _ = (8202078771818742 : ℚ) / 10 ^ 15 := by rw [hint]; norm_num
        _ = (8202078771818742 / 10 ^ 15 : ℚ) := by norm_num
    unfold harmonic
    simpa [Nat.cast_sum] using hle.trans_eq hsum_eq
  have h := LeanLab.RieselVaughan1983.gamma_le_emSeq 2047
  have hHr : (harmonic 2048 : ℝ) ≤ ((8202078771818742 / 10 ^ 15 : ℚ) : ℝ) := by
    exact_mod_cast hH
  have hl : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
  have hn : (((2047 : ℕ) : ℝ) + 1) = (2048 : ℝ) := by norm_num
  have he : Real.log (2048 : ℝ) = 11 * Real.log 2 := by
    have h2 : (2048 : ℝ) = (2 : ℝ) ^ 11 := by norm_num
    rw [h2, Real.log_pow]; norm_num
  unfold LeanLab.RieselVaughan1983.emSeq at h
  rw [hn, he] at h
  have h' : eulerMascheroniConstant ≤ (harmonic 2048 : ℝ) - 11 * Real.log 2 -
      1 / (2 * (2048 : ℝ)) + 1 / (8 * (2048 : ℝ) ^ 2) := by
    simp only [Nat.reduceAdd] at h
    exact h
  have hlog2 : 11 * (0.6931471803 : ℝ) ≤ 11 * Real.log 2 :=
    mul_le_mul_of_nonneg_left hl (by norm_num)
  have hrat : ((8202078771818742 / 10 ^ 15 : ℚ) : ℝ) - 11 * (0.6931471803 : ℝ) -
      1 / (2 * (2048 : ℝ)) + 1 / (8 * (2048 : ℝ) ^ 2) < (5772157 / 10000000 : ℝ) := by
    norm_num
  linarith

/-- LEAF: upper bound on the first Stieltjes constant used in the term minus four times it. -/
theorem leaf_stieltjes1_upper : stieltjes1 < (-7281586 / 100000000 : ℝ) := by
  sorry

/-- LEAF: lower bound on log 2 squared over 4 as the constant term. -/
theorem leaf_log2_quarter_sq_lower :
    (12011325 / 100000000 : ℝ) < Real.log 2 ^ 2 / 4 := by
  sorry

/-- LEAF: lower bound on A3 to bound A3 squared over 4 from below. -/
theorem leaf_A3_lower : (602347628 / 100000000 : ℝ) ≤ A3 := by
  sorry

/-- LEAF: upper bound on the prime sum A2 subtracted in A4. -/
theorem leaf_A2_upper : A2 ≤ (7701514296324084 / 1000000000000000 : ℝ) := by
  sorry

/-- Lower bound A4 > 1.114073, assembled from the one-sided numeric estimates above. -/
theorem a4_lower_214_split : (1114073 / 1000000 : ℝ) < A4 := by
  have hA4 : A4 = A3 ^ 2 / 4 - 2 * eulerMascheroniConstant ^ 2 -
      4 * stieltjes1 + Real.log 2 ^ 2 / 4 - A2 := rfl
  have hgl := leaf_gamma_lower
  have hgu := leaf_gamma_upper
  have hg1 := leaf_stieltjes1_upper
  have hlog := leaf_log2_quarter_sq_lower
  have hA3l := leaf_A3_lower
  have hA2u := leaf_A2_upper
  have hA3sq : (602347628 / 100000000 : ℝ) ^ 2 / 4 ≤ A3 ^ 2 / 4 := by
    have hpos : (0 : ℝ) < (602347628 / 100000000 : ℝ) := by norm_num
    have hsq : (602347628 / 100000000 : ℝ) ^ 2 ≤ A3 ^ 2 := by
      nlinarith [hA3l, hpos]
    linarith
  have hgsq : eulerMascheroniConstant ^ 2 < (5772157 / 10000000 : ℝ) ^ 2 := by
    have hmul : (5772157 / 10000000 : ℝ) ^ 2 - eulerMascheroniConstant ^ 2 =
        ((5772157 / 10000000 : ℝ) - eulerMascheroniConstant) *
          ((5772157 / 10000000 : ℝ) + eulerMascheroniConstant) := by ring
    have hsum : 0 < (5772157 / 10000000 : ℝ) + eulerMascheroniConstant := by
      linarith
    nlinarith [hmul, mul_pos (sub_pos.mpr hgu) hsum]
  rw [hA4]
  nlinarith [hA3sq, hgsq, hg1, hlog, hA2u]
