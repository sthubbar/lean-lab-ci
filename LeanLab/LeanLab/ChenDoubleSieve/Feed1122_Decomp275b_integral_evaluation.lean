import LeanLab.ChenDoubleSieve.Decomp275b
import LeanLab.ChenDoubleSieve.Feed1122_Decomp275b_logint
import LeanLab.ChenDoubleSieve.Feed1122_Decomp275b_values_explicit
import LeanLab.ChenDoubleSieve.Decomp315e

/-!
SPLIT of `Task275.integral_evaluation` into the twelve six decimal values printed in the
final display of Wu 2004 Section 10, https://arxiv.org/pdf/0705.1652, page 42.
The weighted combination of the printed values equals 3344307/4000000 exactly, so the
parent follows by linear arithmetic. Each leaf is the paper's printed value, read as a
one sided bound in the direction the weight needs; the paper does not state its rounding
direction, so each leaf may need the last digit checked by certified integration.
This file imports Decomp275b because the parent's statement uses `weighted` and
`integralTerms` that live there; the original is not edited.
AI wrote the Lean code. Binary Goldbach is open.
-/

set_option maxHeartbeats 4000000

noncomputable section
namespace LeanLab.ChenDoubleSieve.Task275.Feed1122Int
open Real Set MeasureTheory intervalIntegral
open Wu04Functional (IsLinearSieve IsBuchstab)


/-- Partial sums of the log series, below the logarithm. -/
private theorem log_one_sub_le_partial (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) (n : ℕ) :
    Real.log (1 - y) ≤ -∑ i ∈ Finset.range n, y ^ (i + 1) / ((i : ℝ) + 1) := by
  set f : ℝ → ℝ := fun t => Real.log (1 - t) + ∑ i ∈ Finset.range n, t ^ (i + 1) / ((i : ℝ) + 1)
    with hf
  have hcont : ContinuousOn f (Icc 0 y) := by
    apply ContinuousOn.add
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      linarith [ht.2]
    · fun_prop
  have hderiv : ∀ t ∈ interior (Icc (0:ℝ) y), HasDerivAt f (-(t ^ n) / (1 - t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, hty⟩ := ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_id t).const_sub 1).log (by linarith : (1:ℝ) - t ≠ 0)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range n, t ^ (i + 1) / ((i : ℝ) + 1))
        (∑ i ∈ Finset.range n, t ^ i) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h := (hasDerivAt_pow (i + 1) t).div_const ((i : ℝ) + 1)
      have hval : ((↑(i + 1) : ℝ) * t ^ (i + 1 - 1)) / ((i : ℝ) + 1) = t ^ i := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hval] at h
      exact h
    have hsum : (∑ i ∈ Finset.range n, t ^ i) = (t ^ n - 1) / (t - 1) :=
      geom_sum_eq (by linarith : t ≠ 1) n
    have htot := h1.add h2
    rw [hsum] at htot
    have hnt : t - 1 ≠ 0 := by linarith
    have hno : (1:ℝ) - t ≠ 0 := by linarith
    have hval : -1 / (1 - t) + (t ^ n - 1) / (t - 1) = -(t ^ n) / (1 - t) := by
      field_simp
      ring
    rw [hval] at htot
    exact htot
  have hnonpos : ∀ t ∈ interior (Icc (0:ℝ) y), deriv f t ≤ 0 := by
    intro t ht
    rw [(hderiv t ht).deriv]
    have ht' := ht
    rw [interior_Icc] at ht'
    obtain ⟨ht0, hty⟩ := ht'
    have h1 : (0:ℝ) < 1 - t := by linarith
    apply div_nonpos_of_nonpos_of_nonneg _ h1.le
    have h2 : (0:ℝ) ≤ t ^ n := pow_nonneg ht0.le n
    linarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) y) hcont
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt) hnonpos
  have hle : f y ≤ f 0 := hanti ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0] at hle
  simp only [hf] at hle
  linarith

/-- Partial sums of the alternating log series, below the logarithm for even length. -/
private theorem log_one_add_ge_partial (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {n : ℕ} (hn : Even n) :
    ∑ i ∈ Finset.range n, (-1) ^ i * y ^ (i + 1) / ((i : ℝ) + 1) ≤ Real.log (1 + y) := by
  set f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (i + 1) / ((i : ℝ) + 1) with hf
  have hcont : ContinuousOn f (Icc 0 y) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      have : (0:ℝ) < 1 + t := by linarith [ht.1]
      linarith
    · fun_prop
  have hderiv : ∀ t ∈ interior (Icc (0:ℝ) y), HasDerivAt f ((-t) ^ n / (1 + t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, hty⟩ := ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_id t).const_add 1).log (by linarith : (1:ℝ) + t ≠ 0)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (i + 1) / ((i : ℝ) + 1))
        (∑ i ∈ Finset.range n, (-1) ^ i * t ^ i) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h := (((hasDerivAt_pow (i + 1) t).const_mul ((-1) ^ i)).div_const ((i : ℝ) + 1))
      have hval : ((-1) ^ i * ((↑(i + 1) : ℝ) * t ^ (i + 1 - 1))) / ((i : ℝ) + 1)
          = (-1) ^ i * t ^ i := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hval] at h
      exact h
    have hsum : (∑ i ∈ Finset.range n, (-1) ^ i * t ^ i) = (1 - (-t) ^ n) / (1 + t) := by
      have h2 : (∑ i ∈ Finset.range n, (-1) ^ i * t ^ i) = ∑ i ∈ Finset.range n, (-t) ^ i :=
        Finset.sum_congr rfl (fun i _ => (neg_pow t i).symm)
      rw [h2, geom_sum_eq (by linarith : (-t:ℝ) ≠ 1) n, hn.neg_pow]
      have hden : (-t - 1) ≠ 0 := by linarith
      have hden2 : (1 + t) ≠ 0 := by linarith
      rw [div_eq_div_iff hden hden2]
      ring
    have htot := h1.sub h2
    rw [hsum] at htot
    have hval : 1 / (1 + t) - (1 - (-t) ^ n) / (1 + t) = (-t) ^ n / (1 + t) := by
      field_simp
      ring
    rw [hval] at htot
    exact htot
  have hnonneg : ∀ t ∈ interior (Icc (0:ℝ) y), 0 ≤ deriv f t := by
    intro t ht
    rw [(hderiv t ht).deriv]
    have ht' := ht
    rw [interior_Icc] at ht'
    obtain ⟨ht0, hty⟩ := ht'
    have hpos : (0:ℝ) < 1 + t := by linarith
    have hnn : (0:ℝ) ≤ (-t) ^ n := by
      rw [hn.neg_pow]
      exact pow_nonneg ht0.le n
    exact div_nonneg hnn hpos.le
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0:ℝ) y) hcont
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt) hnonneg
  have hle : f 0 ≤ f y := hmono ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0] at hle
  simp only [hf] at hle
  linarith

/-- Partial sums of the alternating log series, above the logarithm for odd length. -/
private theorem log_one_add_le_partial (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y < 1) {n : ℕ} (hn : Odd n) :
    Real.log (1 + y) ≤ ∑ i ∈ Finset.range n, (-1) ^ i * y ^ (i + 1) / ((i : ℝ) + 1) := by
  set f : ℝ → ℝ := fun t =>
    Real.log (1 + t) - ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (i + 1) / ((i : ℝ) + 1) with hf
  have hcont : ContinuousOn f (Icc 0 y) := by
    apply ContinuousOn.sub
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      have : (0:ℝ) < 1 + t := by linarith [ht.1]
      linarith
    · fun_prop
  have hderiv : ∀ t ∈ interior (Icc (0:ℝ) y), HasDerivAt f ((-t) ^ n / (1 + t)) t := by
    intro t ht
    rw [interior_Icc] at ht
    obtain ⟨ht0, hty⟩ := ht
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_id t).const_add 1).log (by linarith : (1:ℝ) + t ≠ 0)
      simpa using h
    have h2 : HasDerivAt (fun t : ℝ => ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (i + 1) / ((i : ℝ) + 1))
        (∑ i ∈ Finset.range n, (-1) ^ i * t ^ i) t := by
      apply HasDerivAt.fun_sum
      intro i _
      have h := (((hasDerivAt_pow (i + 1) t).const_mul ((-1) ^ i)).div_const ((i : ℝ) + 1))
      have hval : ((-1) ^ i * ((↑(i + 1) : ℝ) * t ^ (i + 1 - 1))) / ((i : ℝ) + 1)
          = (-1) ^ i * t ^ i := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hval] at h
      exact h
    have hsum : (∑ i ∈ Finset.range n, (-1) ^ i * t ^ i) = (1 - (-t) ^ n) / (1 + t) := by
      have h2 : (∑ i ∈ Finset.range n, (-1) ^ i * t ^ i) = ∑ i ∈ Finset.range n, (-t) ^ i :=
        Finset.sum_congr rfl (fun i _ => (neg_pow t i).symm)
      rw [h2, geom_sum_eq (by linarith : (-t:ℝ) ≠ 1) n, hn.neg_pow]
      have hden : (-t - 1) ≠ 0 := by linarith
      have hden2 : (1 + t) ≠ 0 := by linarith
      rw [div_eq_div_iff hden hden2]
      ring
    have htot := h1.sub h2
    rw [hsum] at htot
    have hval : 1 / (1 + t) - (1 - (-t) ^ n) / (1 + t) = (-t) ^ n / (1 + t) := by
      field_simp
      ring
    rw [hval] at htot
    exact htot
  have hnonpos : ∀ t ∈ interior (Icc (0:ℝ) y), deriv f t ≤ 0 := by
    intro t ht
    rw [(hderiv t ht).deriv]
    have ht' := ht
    rw [interior_Icc] at ht'
    obtain ⟨ht0, hty⟩ := ht'
    have hpos : (0:ℝ) < 1 + t := by linarith
    have hneg : (-t) ^ n ≤ 0 := by
      rw [hn.neg_pow]
      exact neg_nonpos.mpr (pow_nonneg ht0.le n)
    exact div_nonpos_of_nonpos_of_nonneg hneg hpos.le
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0:ℝ) y) hcont
    (fun t ht => (hderiv t ht).differentiableAt.differentiableWithinAt) hnonpos
  have hle : f y ≤ f 0 := hanti ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
  have hf0 : f 0 = 0 := by simp [hf]
  rw [hf0] at hle
  simp only [hf] at hle
  linarith

/-- Antiderivative of `log (1 - x)`, with the chain-rule factor. -/
private theorem hasDerivAt_log_one_sub (q v : ℝ) (hq : q ≠ 0) (hv : 1 - q * v ≠ 0) :
    HasDerivAt (fun v => -(1/q) * ((1 - q*v) * Real.log (1 - q*v) - (1 - q*v)))
      (Real.log (1 - q * v)) v := by
  have hy : HasDerivAt (fun v : ℝ => 1 - q*v) (-q) v := by
    have h := ((hasDerivAt_id v).const_mul q).const_sub 1
    simpa using h
  have h1 : HasDerivAt (fun v => (1 - q*v) * Real.log (1 - q*v))
      ((-q) * Real.log (1 - q*v) + (1 - q*v) * ((-q)/(1 - q*v))) v :=
    hy.mul (hy.log hv)
  have h2 : HasDerivAt (fun v => (1 - q*v)) (-q) v := hy
  have h3 := (h1.sub h2).const_mul (-(1/q))
  have hval : -(1/q) * (-q * Real.log (1 - q*v) + (1 - q*v) * (-q / (1 - q*v)) - -q)
      = Real.log (1 - q*v) := by
    have hq' : q ≠ 0 := hq
    have hv' : (1 - q*v) ≠ 0 := hv
    field_simp
    ring
  rw [hval] at h3
  exact h3

/-- Antiderivative of `log (1 + x)`. -/
private theorem hasDerivAt_log_one_add (v : ℝ) (hv : 1 + v ≠ 0) :
    HasDerivAt (fun v => (1 + v) * Real.log (1 + v) - (1 + v)) (Real.log (1 + v)) v := by
  have hy : HasDerivAt (fun v : ℝ => 1 + v) 1 v := by
    have h := (hasDerivAt_id v).const_add 1
    simpa using h
  have h1 : HasDerivAt (fun v => (1 + v) * Real.log (1 + v))
      (1 * Real.log (1+v) + (1+v) * (1/(1+v))) v :=
    hy.mul (hy.log hv)
  have h2 : HasDerivAt (fun v : ℝ => 1 + v) 1 v := hy
  have h3 := h1.sub h2
  have hval : 1 * Real.log (1 + v) + (1 + v) * (1/(1+v)) - 1 = Real.log (1 + v) := by
    have hv' : (1 + v) ≠ 0 := hv
    field_simp
    ring
  rw [hval] at h3
  exact h3


/-- Certified upper bound for `log (359/141)`, from `log 2` and the alternating series. -/
private theorem log_359_141_le : Real.log ((359:ℝ)/141) ≤ 0.9345624984 := by
  have hsplit : Real.log ((359:ℝ)/141) = Real.log 2 + Real.log (1 + 77/282) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (1:ℝ) + 77/282 ≠ 0)]
    congr 1
    norm_num
  rw [hsplit]
  have h1 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have h2 := log_one_add_le_partial (77/282 : ℝ) (by norm_num) (by norm_num) (n := 23) (by decide)
  have h3 : (∑ i ∈ Finset.range 23, (-1:ℝ)^i * (77/282:ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.2414153176 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified upper bound for `log (31161/10411)`, from `log 3` and the log series. -/
private theorem log_31161_10411_le : Real.log ((31161:ℝ)/10411) ≤ 1.0963043736 := by
  have hsplit : Real.log ((31161:ℝ)/10411) = Real.log 3 + Real.log (1 - 24/10411) := by
    rw [← Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (1:ℝ) - 24/10411 ≠ 0)]
    congr 1
    norm_num
  rw [hsplit]
  have h1 : Real.log 3 ≤ 1.0986122888 := le_of_lt Real.log_three_lt_d9
  have h2 := log_one_sub_le_partial (24/10411 : ℝ) (by norm_num) (by norm_num) (n := 8)
  have h3 : (0.0023079151 : ℝ) ≤ ∑ i ∈ Finset.range 8, (24/10411:ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified upper bound for `log (84/41)`. -/
private theorem log_84_41_le : Real.log ((84:ℝ)/41) ≤ 0.7172447324 := by
  have hsplit : Real.log ((84:ℝ)/41) = Real.log 2 + Real.log (1 + 1/41) := by
    rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (1:ℝ) + 1/41 ≠ 0)]
    congr 1
    norm_num
  rw [hsplit]
  have h1 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have h2 := log_one_add_le_partial (1/41 : ℝ) (by norm_num) (by norm_num) (n := 9) (by decide)
  have h3 : (∑ i ∈ Finset.range 9, (-1:ℝ)^i * (1/41:ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0240975516 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified upper bound for `log (123/28)`. -/
private theorem log_123_28_le : Real.log ((123:ℝ)/28) ≤ 1.4799798457 := by
  have hsplit : Real.log ((123:ℝ)/28) = 2 * Real.log 2 + Real.log (1 + 11/112) := by
    rw [show (123:ℝ)/28 = 2 * (2 * (1 + 11/112)) by norm_num]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (2:ℝ) * (1 + 11/112) ≠ 0)]
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (1:ℝ) + 11/112 ≠ 0)]
    ring
  rw [hsplit]
  have h1 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have h2 := log_one_add_le_partial (11/112 : ℝ) (by norm_num) (by norm_num) (n := 13) (by decide)
  have h3 : (∑ i ∈ Finset.range 13, (-1:ℝ)^i * (11/112:ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0936854841 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified upper bound for `log (11/9)`. -/
private theorem log_11_9_le : Real.log ((11:ℝ)/9) ≤ 0.20067069547 := by
  have hsplit : Real.log ((11:ℝ)/9) = Real.log (1 + 2/9) := by
    congr 1
    norm_num
  rw [hsplit]
  have h2 := log_one_add_le_partial (2/9 : ℝ) (by norm_num) (by norm_num) (n := 15) (by decide)
  have h3 : (∑ i ∈ Finset.range 15, (-1:ℝ)^i * (2/9:ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.20067069547 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified lower bound for `log (924/883)`. -/
private theorem log_924_883_ge : (0.0453868710 : ℝ) ≤ Real.log (1 + 41/883) := by
  have h2 := log_one_add_ge_partial (41/883 : ℝ) (by norm_num) (by norm_num) (n := 14) (by decide)
  have h3 : (0.0453868710 : ℝ) ≤
      ∑ i ∈ Finset.range 14, (-1:ℝ)^i * (41/883:ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified upper bound for `log (756/715)`. -/
private theorem log_756_715_le : Real.log (1 + 41/715) ≤ 0.0557588335 := by
  have h2 := log_one_add_le_partial (41/715 : ℝ) (by norm_num) (by norm_num) (n := 9) (by decide)
  have h3 : (∑ i ∈ Finset.range 9, (-1:ℝ)^i * (41/715:ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0557588335 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified lower bound for `log (10/9)`. -/
private theorem log_10_9_ge : (0.1053605156 : ℝ) ≤ Real.log (1 + 1/9) := by
  have h2 := log_one_add_ge_partial (1/9 : ℝ) (by norm_num) (by norm_num) (n := 16) (by decide)
  have h3 : (0.1053605156 : ℝ) ≤
      ∑ i ∈ Finset.range 16, (-1:ℝ)^i * (1/9:ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Certified upper bound for `log (12/11)`. -/
private theorem log_12_11_le : Real.log (1 + 1/11) ≤ 0.0870113770 := by
  have h2 := log_one_add_le_partial (1/11 : ℝ) (by norm_num) (by norm_num) (n := 13) (by decide)
  have h3 : (∑ i ∈ Finset.range 13, (-1:ℝ)^i * (1/11:ℝ) ^ (i + 1) / ((i : ℝ) + 1)) ≤ 0.0870113770 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  linarith

/-- Leaf 9 of the integral evaluation, upper bound 5.468377. -/
private theorem leaf9_bound :
    8 * ∫ t in (29 / 250 : ℝ)..(141 / 500 : ℝ),
      Real.log ((359 - 500 * t) / 141) / (t * (1 - t)) ≤ 5.468377 := by
  set L : ℝ := Real.log ((359 : ℝ) / 141) with hL
  set V : ℝ → ℝ := fun t => t / (1 - t) with hV
  set A : ℕ → ℝ := fun i => (-(((141 : ℝ) / 359) ^ (i + 1)) - (-1 : ℝ) ^ i) / ((i : ℝ) + 1) with hA
  set Phi : ℝ → ℝ := fun t =>
    L * Real.log (V t) + ∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (V t) ^ (i + 1) with hPhi
  set D : ℝ → ℝ := fun t =>
    (L / V t + ∑ i ∈ Finset.range 24, A i * (V t) ^ i) * (1 / (1 - t) ^ 2) with hD
  have hab : (29 / 250 : ℝ) ≤ 141 / 500 := by norm_num
  have hVc : ContinuousOn V (uIcc (29 / 250 : ℝ) (141 / 500)) := by
    rw [uIcc_of_le hab, hV]
    exact ContinuousOn.div continuousOn_id (by fun_prop) (fun t ht => by linarith [ht.2])
  have hDc : ContinuousOn D (uIcc (29 / 250 : ℝ) (141 / 500)) := by
    rw [hD]
    apply ContinuousOn.mul
    · apply ContinuousOn.add
      · apply ContinuousOn.div continuousOn_const hVc
        intro t ht
        have h := ht
        rw [uIcc_of_le hab] at h
        have hp : (0:ℝ) < V t := by
          rw [hV]
          exact div_pos (by linarith [h.1]) (by linarith [h.2])
        exact hp.ne'
      · apply continuousOn_finsetSum
        intro i _
        exact continuousOn_const.mul (hVc.pow i)
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro t ht
      have h := ht
      rw [uIcc_of_le hab] at h
      have h1 : (1:ℝ) - t ≠ 0 := by linarith [h.2]
      exact pow_ne_zero 2 h1
  have hVderiv : ∀ t : ℝ, t ≠ 1 → HasDerivAt V (1 / (1 - t) ^ 2) t := by
    intro t ht
    have hne : (1:ℝ) - t ≠ 0 := by intro h; exact ht (by linarith)
    have hden : HasDerivAt (fun s : ℝ => (1:ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const (x := t) (1:ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s / (1 - s))
        ((1 * (1 - t) - t * (0 - 1)) / ((1 - t)) ^ 2) t :=
      (hasDerivAt_id t).div hden hne
    have hval : (1 * (1 - t) - t * (0 - 1)) / ((1 - t)) ^ 2 = 1 / (1 - t) ^ 2 := by
      field_simp
      ring
    rw [hval] at h2
    rw [hV]
    exact h2
  have hDderiv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Phi (D t) t := by
    intro t ht
    have htne : t ≠ 1 := ne_of_lt ht.2
    have hv : HasDerivAt V (1 / (1 - t) ^ 2) t := hVderiv t htne
    have hVp : 0 < V t := by rw [hV]; exact div_pos ht.1 (by linarith [ht.2])
    have hlogv : HasDerivAt (fun t => Real.log (V t)) ((1 / (1 - t) ^ 2) / V t) t :=
      hv.log hVp.ne'
    have h1 : HasDerivAt (fun t => L * Real.log (V t)) (L * ((1 / (1 - t) ^ 2) / V t)) t :=
      hlogv.const_mul L
    have h2 : ∀ i ∈ Finset.range 24,
        HasDerivAt (fun t => A i / ((i : ℝ) + 1) * (V t) ^ (i + 1))
          (A i * (V t) ^ i * (1 / (1 - t) ^ 2)) t := by
      intro i _
      have hp : HasDerivAt (fun t => (V t) ^ (i + 1))
          (((i : ℝ) + 1) * (V t) ^ i * (1 / (1 - t) ^ 2)) t := by
        have h := hv.pow (i + 1)
        convert h using 1
        push_cast
        ring
      have h3 := hp.const_mul (A i / ((i : ℝ) + 1))
      convert h3 using 1
      field_simp
    have hsum := HasDerivAt.fun_sum h2
    have htot := h1.add hsum
    have hval : L * ((1 / (1 - t) ^ 2) / V t)
        + ∑ i ∈ Finset.range 24, A i * V t ^ i * (1 / (1 - t) ^ 2)
        = (L / V t + ∑ i ∈ Finset.range 24, A i * V t ^ i) * (1 / (1 - t) ^ 2) := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      field_simp
    rw [hval] at htot
    rw [hD]
    exact htot
  have hpt : ∀ t ∈ Icc (29 / 250 : ℝ) (141 / 500),
      Real.log ((359 - 500 * t) / 141) / (t * (1 - t)) ≤ D t := by
    intro t ht
    have hta : (29 / 250 : ℝ) ≤ t := ht.1
    have htb : t ≤ 141 / 500 := ht.2
    have ht0 : (0:ℝ) < t := by linarith
    have ht1 : t < 1 := by linarith
    have h1mt : (0:ℝ) < 1 - t := by linarith
    have hv0 : (0:ℝ) < V t := by rw [hV]; exact div_pos ht0 h1mt
    have hv1 : V t < 1 := by
      rw [hV, div_lt_one h1mt]
      linarith
    have hcv : (141:ℝ)/359 * V t < 1 := by
      have he : (141:ℝ)/359 * V t = ((141:ℝ)/359 * t) / (1 - t) := by rw [hV]; ring
      rw [he, div_lt_one h1mt]
      linarith
    have hfac : (1 - (141:ℝ)/359 * V t) * ((359:ℝ)/141) * (1 - t) = (359 - 500 * t) / 141 := by
      rw [hV]
      field_simp
      ring
    have hlogeq : Real.log ((359 - 500 * t) / 141)
        = Real.log (1 - (141:ℝ)/359 * V t) + L + Real.log (1 - t) := by
      have hp1 : (0:ℝ) < 1 - (141:ℝ)/359 * V t := by linarith
      have hp2 : (0:ℝ) < (359:ℝ)/141 := by norm_num
      rw [← hfac, Real.log_mul (by positivity) h1mt.ne', Real.log_mul hp1.ne' hp2.ne', ← hL]
    have hlog1mt : Real.log (1 - t) = -Real.log (1 + V t) := by
      have h : (1:ℝ) + V t = (1 - t)⁻¹ := by
        rw [hV]
        field_simp
        ring
      rw [h, Real.log_inv]
      ring
    have hS1 := log_one_sub_le_partial ((141:ℝ)/359 * V t) (mul_nonneg (by norm_num) hv0.le) hcv
      (n := 24)
    have hS2 := log_one_add_ge_partial (V t) hv0.le hv1 (n := 24) (by norm_num)
    have hsumid : -(∑ i ∈ Finset.range 24, ((141:ℝ)/359 * V t) ^ (i + 1) / ((i : ℝ) + 1))
        - (∑ i ∈ Finset.range 24, (-1) ^ i * (V t) ^ (i + 1) / ((i : ℝ) + 1))
        = ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hA]
      rw [mul_pow]
      have hk : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hkey : Real.log ((359 - 500 * t) / 141)
        ≤ L + ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) := by
      rw [hlogeq, hlog1mt]
      linarith [hS1, hS2, hsumid]
    have hterm : ∀ i, A i * (V t) ^ i * (1 / (1 - t) ^ 2)
        = A i * (V t) ^ (i + 1) / (t * (1 - t)) := by
      intro i
      rw [hV, pow_succ, div_pow, div_pow]
      field_simp
      ring
    have hDV : D t = (L + ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1)) / (t * (1 - t)) := by
      rw [hD]
      show (L / V t + ∑ i ∈ Finset.range 24, A i * V t ^ i) * (1 / (1 - t) ^ 2)
        = (L + ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1)) / (t * (1 - t))
      rw [add_mul, Finset.sum_mul]
      have h1 : L / V t * (1 / (1 - t) ^ 2) = L / (t * (1 - t)) := by
        rw [hV]
        field_simp <;> ring
      rw [h1]
      have h2 : (∑ i ∈ Finset.range 24, A i * (V t) ^ i * (1 / (1 - t) ^ 2))
          = ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) / (t * (1 - t)) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
      simp only [h2, ← Finset.sum_div, add_div]
    rw [hDV]
    exact div_le_div_of_nonneg_right hkey (by positivity)
  have hcontF : ContinuousOn (fun t : ℝ => Real.log ((359 - 500 * t) / 141) / (t * (1 - t)))
      (uIcc (29 / 250 : ℝ) (141 / 500)) := by
    rw [uIcc_of_le hab]
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      exact (div_pos (by linarith [ht.2]) (by norm_num)).ne'
    · fun_prop
    · intro t ht
      have h1 : (0:ℝ) < t := by linarith [ht.1]
      have h2 : (0:ℝ) < 1 - t := by linarith [ht.2]
      exact (mul_pos h1 h2).ne'
  have hintF : IntervalIntegrable
      (fun t : ℝ => Real.log ((359 - 500 * t) / 141) / (t * (1 - t))) volume (29 / 250) (141 / 500) :=
    hcontF.intervalIntegrable
  have hintD : IntervalIntegrable D volume (29 / 250) (141 / 500) := hDc.intervalIntegrable
  have hmono : ∫ t in (29 / 250 : ℝ)..(141 / 500),
      Real.log ((359 - 500 * t) / 141) / (t * (1 - t)) ≤ ∫ t in (29 / 250 : ℝ)..(141 / 500), D t :=
    intervalIntegral.integral_mono_on hab hintF hintD (fun x hx => hpt x hx)
  have hFTC : ∫ t in (29 / 250 : ℝ)..(141 / 500), D t = Phi (141 / 500) - Phi (29 / 250) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact hDderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hintD
  rw [hFTC] at hmono
  have hV2 : V (141 / 500) = 141 / 359 := by rw [hV]; norm_num
  have hV1 : V (29 / 250) = 29 / 221 := by rw [hV]; norm_num
  have hdd : Phi (141 / 500) - Phi (29 / 250)
      = L * (Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221))
        + ∑ i ∈ Finset.range 24,
            A i / ((i : ℝ) + 1) * (((141:ℝ)/359) ^ (i + 1) - ((29:ℝ)/221) ^ (i + 1)) := by
    rw [hPhi]
    simp only [hV2, hV1]
    have hs : (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((141:ℝ) / 359) ^ (i + 1))
        - (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((29:ℝ) / 221) ^ (i + 1))
        = ∑ i ∈ Finset.range 24,
            A i / ((i : ℝ) + 1) * (((141:ℝ)/359) ^ (i + 1) - ((29:ℝ)/221) ^ (i + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have h1 : L * Real.log ((141:ℝ) / 359)
          + (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((141:ℝ) / 359) ^ (i + 1))
          - (L * Real.log ((29:ℝ) / 221)
            + ∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((29:ℝ) / 221) ^ (i + 1))
        = L * (Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221))
          + ((∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((141:ℝ) / 359) ^ (i + 1))
            - (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((29:ℝ) / 221) ^ (i + 1))) := by
      ring
    rw [h1, hs]
  rw [hdd] at hmono
  have hLle : L ≤ 0.9345624984 := by rw [hL]; exact log_359_141_le
  have hLnn : 0 ≤ L := by
    rw [hL]
    apply Real.log_nonneg
    norm_num
  have hlogdiff : Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221) ≤ 1.0963043736 := by
    have he : Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221)
        = Real.log (((141:ℝ) / 359) / ((29:ℝ) / 221)) :=
      (Real.log_div (by norm_num : ((141:ℝ)/359) ≠ 0) (by norm_num : ((29:ℝ)/221) ≠ 0)).symm
    rw [he]
    have h2 : ((141:ℝ) / 359) / ((29:ℝ) / 221) = (31161:ℝ) / 10411 := by norm_num
    rw [h2]
    exact log_31161_10411_le
  have hlogdiffnn : 0 ≤ Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221) := by
    apply sub_nonneg.mpr
    apply Real.log_le_log (by norm_num)
    norm_num
  have hmul : L * (Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221))
      ≤ 0.9345624984 * 1.0963043736 :=
    mul_le_mul hLle hlogdiff hlogdiffnn (by norm_num)
  have hfin : 8 * (L * (Real.log ((141:ℝ) / 359) - Real.log ((29:ℝ) / 221))
      + ∑ i ∈ Finset.range 24,
          A i / ((i : ℝ) + 1) * (((141:ℝ)/359) ^ (i + 1) - ((29:ℝ)/221) ^ (i + 1))) ≤ 5.468377 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA] at hmul ⊢
    norm_num at hmul ⊢
    linarith
  linarith

/-- Leaf 8, second piece: the integral over `1/10` to `41/125`, at most 0.53175583. -/
private theorem partB_int_le :
    ∫ t in (1 / 10 : ℝ)..(41 / 125 : ℝ),
      Real.log ((84 - 125 * t) / 41) / (t * (1 - t)) ≤ 0.53175583 := by
  set L : ℝ := Real.log ((84 : ℝ) / 41) with hL
  set V : ℝ → ℝ := fun t => t / (1 - t) with hV
  set A : ℕ → ℝ := fun i => (-(((41 : ℝ) / 84) ^ (i + 1)) - (-1 : ℝ) ^ i) / ((i : ℝ) + 1) with hA
  set Phi : ℝ → ℝ := fun t =>
    L * Real.log (V t) + ∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (V t) ^ (i + 1) with hPhi
  set D : ℝ → ℝ := fun t =>
    (L / V t + ∑ i ∈ Finset.range 24, A i * (V t) ^ i) * (1 / (1 - t) ^ 2) with hD
  have hab : (1 / 10 : ℝ) ≤ 41 / 125 := by norm_num
  have hVc : ContinuousOn V (uIcc (1 / 10 : ℝ) (41 / 125)) := by
    rw [uIcc_of_le hab, hV]
    exact ContinuousOn.div continuousOn_id (by fun_prop) (fun t ht => by linarith [ht.2])
  have hDc : ContinuousOn D (uIcc (1 / 10 : ℝ) (41 / 125)) := by
    rw [hD]
    apply ContinuousOn.mul
    · apply ContinuousOn.add
      · apply ContinuousOn.div continuousOn_const hVc
        intro t ht
        have h := ht
        rw [uIcc_of_le hab] at h
        have hp : (0:ℝ) < V t := by
          rw [hV]
          exact div_pos (by linarith [h.1]) (by linarith [h.2])
        exact hp.ne'
      · apply continuousOn_finsetSum
        intro i _
        exact continuousOn_const.mul (hVc.pow i)
    · apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro t ht
      have h := ht
      rw [uIcc_of_le hab] at h
      have h1 : (1:ℝ) - t ≠ 0 := by linarith [h.2]
      exact pow_ne_zero 2 h1
  have hVderiv : ∀ t : ℝ, t ≠ 1 → HasDerivAt V (1 / (1 - t) ^ 2) t := by
    intro t ht
    have hne : (1:ℝ) - t ≠ 0 := by intro h; exact ht (by linarith)
    have hden : HasDerivAt (fun s : ℝ => (1:ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const (x := t) (1:ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s / (1 - s))
        ((1 * (1 - t) - t * (0 - 1)) / ((1 - t)) ^ 2) t :=
      (hasDerivAt_id t).div hden hne
    have hval : (1 * (1 - t) - t * (0 - 1)) / ((1 - t)) ^ 2 = 1 / (1 - t) ^ 2 := by
      field_simp
      ring
    rw [hval] at h2
    rw [hV]
    exact h2
  have hDderiv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt Phi (D t) t := by
    intro t ht
    have hv : HasDerivAt V (1 / (1 - t) ^ 2) t := hVderiv t (by linarith [ht.2])
    have hVp : 0 < V t := by rw [hV]; exact div_pos ht.1 (by linarith [ht.2])
    have hlogv : HasDerivAt (fun t => Real.log (V t)) ((1 / (1 - t) ^ 2) / V t) t :=
      hv.log hVp.ne'
    have h1 : HasDerivAt (fun t => L * Real.log (V t)) (L * ((1 / (1 - t) ^ 2) / V t)) t :=
      hlogv.const_mul L
    have h2 : ∀ i ∈ Finset.range 24,
        HasDerivAt (fun t => A i / ((i : ℝ) + 1) * (V t) ^ (i + 1))
          (A i * (V t) ^ i * (1 / (1 - t) ^ 2)) t := by
      intro i _
      have hp : HasDerivAt (fun t => (V t) ^ (i + 1))
          (((i : ℝ) + 1) * (V t) ^ i * (1 / (1 - t) ^ 2)) t := by
        have h := hv.pow (i + 1)
        convert h using 1
        push_cast
        ring
      have h3 := hp.const_mul (A i / ((i : ℝ) + 1))
      convert h3 using 1
      field_simp
    have hsum := HasDerivAt.fun_sum h2
    have htot := h1.add hsum
    have hval : L * ((1 / (1 - t) ^ 2) / V t)
        + ∑ i ∈ Finset.range 24, A i * V t ^ i * (1 / (1 - t) ^ 2)
        = (L / V t + ∑ i ∈ Finset.range 24, A i * V t ^ i) * (1 / (1 - t) ^ 2) := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      field_simp
    rw [hval] at htot
    rw [hD]
    exact htot
  have hpt : ∀ t ∈ Icc (1 / 10 : ℝ) (41 / 125),
      Real.log ((84 - 125 * t) / 41) / (t * (1 - t)) ≤ D t := by
    intro t ht
    have hta : (1 / 10 : ℝ) ≤ t := ht.1
    have htb : t ≤ 41 / 125 := ht.2
    have ht0 : (0:ℝ) < t := by linarith
    have ht1 : t < 1 := by linarith
    have h1mt : (0:ℝ) < 1 - t := by linarith
    have hv0 : (0:ℝ) < V t := by rw [hV]; exact div_pos ht0 h1mt
    have hv1 : V t < 1 := by
      rw [hV, div_lt_one h1mt]
      linarith
    have hcv : (41:ℝ)/84 * V t < 1 := by
      have he : (41:ℝ)/84 * V t = ((41:ℝ)/84 * t) / (1 - t) := by rw [hV]; ring
      rw [he, div_lt_one h1mt]
      linarith
    have hfac : ((1 - (41:ℝ)/84 * V t) * ((84:ℝ)/41)) / (1 + V t) = (84 - 125 * t) / 41 := by
      rw [hV]
      field_simp
      ring
    have hlogeq : Real.log ((84 - 125 * t) / 41)
        = Real.log (1 - (41:ℝ)/84 * V t) + L - Real.log (1 + V t) := by
      have hp1 : (0:ℝ) < 1 - (41:ℝ)/84 * V t := by linarith
      have hp2 : (0:ℝ) < 1 + V t := by linarith
      rw [← hfac, Real.log_div (by positivity) hp2.ne', Real.log_mul hp1.ne' (by norm_num), ← hL]
    have hS1 := log_one_sub_le_partial ((41:ℝ)/84 * V t) (mul_nonneg (by norm_num) hv0.le) hcv
      (n := 24)
    have hS2 := log_one_add_ge_partial (V t) hv0.le hv1 (n := 24) (by norm_num)
    have hsumid : -(∑ i ∈ Finset.range 24, ((41:ℝ)/84 * V t) ^ (i + 1) / ((i : ℝ) + 1))
        - (∑ i ∈ Finset.range 24, (-1) ^ i * (V t) ^ (i + 1) / ((i : ℝ) + 1))
        = ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hA]
      rw [mul_pow]
      have hk : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hkey : Real.log ((84 - 125 * t) / 41)
        ≤ L + ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) := by
      rw [hlogeq]
      linarith [hS1, hS2, hsumid]
    have hterm : ∀ i, A i * (V t) ^ i * (1 / (1 - t) ^ 2)
        = A i * (V t) ^ (i + 1) / (t * (1 - t)) := by
      intro i
      rw [hV, pow_succ, div_pow, div_pow]
      field_simp
      ring
    have hDV : D t = (L + ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1)) / (t * (1 - t)) := by
      rw [hD]
      show (L / V t + ∑ i ∈ Finset.range 24, A i * V t ^ i) * (1 / (1 - t) ^ 2)
        = (L + ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1)) / (t * (1 - t))
      rw [add_mul, Finset.sum_mul]
      have h1 : L / V t * (1 / (1 - t) ^ 2) = L / (t * (1 - t)) := by
        rw [hV]
        field_simp <;> ring
      rw [h1]
      have h2 : (∑ i ∈ Finset.range 24, A i * (V t) ^ i * (1 / (1 - t) ^ 2))
          = ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) / (t * (1 - t)) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
      simp only [h2, ← Finset.sum_div, add_div]
    rw [hDV]
    exact div_le_div_of_nonneg_right hkey (by positivity)
  have hcontF : ContinuousOn (fun t : ℝ => Real.log ((84 - 125 * t) / 41) / (t * (1 - t)))
      (uIcc (1 / 10 : ℝ) (41 / 125)) := by
    rw [uIcc_of_le hab]
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      exact (div_pos (by linarith [ht.2]) (by norm_num)).ne'
    · fun_prop
    · intro t ht
      have h1 : (0:ℝ) < t := by linarith [ht.1]
      have h2 : (0:ℝ) < 1 - t := by linarith [ht.2]
      exact (mul_pos h1 h2).ne'
  have hintF : IntervalIntegrable
      (fun t : ℝ => Real.log ((84 - 125 * t) / 41) / (t * (1 - t))) volume (1 / 10) (41 / 125) :=
    hcontF.intervalIntegrable
  have hintD : IntervalIntegrable D volume (1 / 10) (41 / 125) := hDc.intervalIntegrable
  have hmono : ∫ t in (1 / 10 : ℝ)..(41 / 125),
      Real.log ((84 - 125 * t) / 41) / (t * (1 - t)) ≤ ∫ t in (1 / 10 : ℝ)..(41 / 125), D t :=
    intervalIntegral.integral_mono_on hab hintF hintD (fun x hx => hpt x hx)
  have hFTC : ∫ t in (1 / 10 : ℝ)..(41 / 125), D t = Phi (41 / 125) - Phi (1 / 10) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact hDderiv x ⟨by linarith [hx.1], by linarith [hx.2]⟩) hintD
  rw [hFTC] at hmono
  have hV2 : V (41 / 125) = 41 / 84 := by rw [hV]; norm_num
  have hV1 : V (1 / 10) = 1 / 9 := by rw [hV]; norm_num
  have hdd : Phi (41 / 125) - Phi (1 / 10)
      = L * (Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9))
        + ∑ i ∈ Finset.range 24,
            A i / ((i : ℝ) + 1) * (((41:ℝ)/84) ^ (i + 1) - ((1:ℝ)/9) ^ (i + 1)) := by
    rw [hPhi]
    simp only [hV2, hV1]
    have hs : (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((41:ℝ) / 84) ^ (i + 1))
        - (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((1:ℝ) / 9) ^ (i + 1))
        = ∑ i ∈ Finset.range 24,
            A i / ((i : ℝ) + 1) * (((41:ℝ)/84) ^ (i + 1) - ((1:ℝ)/9) ^ (i + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    have h1 : L * Real.log ((41:ℝ) / 84)
          + (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((41:ℝ) / 84) ^ (i + 1))
          - (L * Real.log ((1:ℝ) / 9)
            + ∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((1:ℝ) / 9) ^ (i + 1))
        = L * (Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9))
          + ((∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((41:ℝ) / 84) ^ (i + 1))
            - (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * ((1:ℝ) / 9) ^ (i + 1))) := by
      ring
    rw [h1, hs]
  rw [hdd] at hmono
  have hLle : L ≤ 0.7172447324 := by rw [hL]; exact log_84_41_le
  have hLnn : 0 ≤ L := by
    rw [hL]
    apply Real.log_nonneg
    norm_num
  have hlogdiff : Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9) ≤ 1.4799798457 := by
    have he : Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9)
        = Real.log (((41:ℝ) / 84) / ((1:ℝ) / 9)) :=
      (Real.log_div (by norm_num : ((41:ℝ)/84) ≠ 0) (by norm_num : ((1:ℝ)/9) ≠ 0)).symm
    rw [he]
    have h2 : ((41:ℝ) / 84) / ((1:ℝ) / 9) = (123:ℝ) / 28 := by norm_num
    rw [h2]
    exact log_123_28_le
  have hlogdiffnn : 0 ≤ Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9) := by
    apply sub_nonneg.mpr
    apply Real.log_le_log (by norm_num)
    norm_num
  have hmul : L * (Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9))
      ≤ 0.7172447324 * 1.4799798457 :=
    mul_le_mul hLle hlogdiff hlogdiffnn (by norm_num)
  have hfin : L * (Real.log ((41:ℝ) / 84) - Real.log ((1:ℝ) / 9))
      + ∑ i ∈ Finset.range 24,
          A i / ((i : ℝ) + 1) * (((41:ℝ)/84) ^ (i + 1) - ((1:ℝ)/9) ^ (i + 1)) ≤ 0.53175583 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA] at hmul ⊢
    norm_num at hmul ⊢
    linarith
  linarith

/-- Leaf 8, first piece: the integral over `1/12` to `1/10`, at most 0.12609689. -/
private theorem partA_int_le :
    ∫ t in (1 / 12 : ℝ)..(1 / 10 : ℝ),
      Real.log ((84 - 125 * t) / 41) / (t * (1 - t) ^ 2) ≤ 0.12609689 := by
  set L : ℝ := Real.log ((84 : ℝ) / 41) with hL
  set V : ℝ → ℝ := fun t => t / (1 - t) with hV
  set A : ℕ → ℝ := fun i => (-(((41 : ℝ) / 84) ^ (i + 1)) - (-1 : ℝ) ^ i) / ((i : ℝ) + 1) with hA
  set I0 : ℝ → ℝ := fun v =>
    -(1/((41:ℝ)/84)) * ((1 - (41:ℝ)/84 * v) * Real.log (1 - (41:ℝ)/84 * v) - (1 - (41:ℝ)/84 * v))
    with hI0
  set J0 : ℝ → ℝ := fun v => (1 + v) * Real.log (1 + v) - (1 + v) with hJ0
  set Psi : ℝ → ℝ := fun v =>
    L * Real.log v + L * v + ∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * v ^ (i + 1) + I0 v - J0 v
    with hPsi
  set Phi : ℝ → ℝ := fun t => Psi (V t) with hPhi
  set D : ℝ → ℝ := fun t =>
    (L / V t + L + ∑ i ∈ Finset.range 24, A i * (V t) ^ i
      + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) * (1 / (1 - t) ^ 2) with hD
  have hab : (1 / 12 : ℝ) ≤ 1 / 10 := by norm_num
  have hI0deriv : ∀ v : ℝ, 1 - (41:ℝ)/84 * v ≠ 0 → HasDerivAt I0 (Real.log (1 - (41:ℝ)/84 * v)) v := by
    intro v hv
    rw [hI0]
    exact hasDerivAt_log_one_sub ((41:ℝ)/84) v (by norm_num) hv
  have hJ0deriv : ∀ v : ℝ, 1 + v ≠ 0 → HasDerivAt J0 (Real.log (1 + v)) v := by
    intro v hv
    rw [hJ0]
    exact hasDerivAt_log_one_add v hv
  have hPsideriv : ∀ v ∈ Ioo (0:ℝ) 1, HasDerivAt Psi
      (L / v + L + ∑ i ∈ Finset.range 24, A i * v ^ i
        + Real.log (1 - (41:ℝ)/84 * v) - Real.log (1 + v)) v := by
    intro v hv
    have hv0 : 0 < v := hv.1
    have hq : (1:ℝ) - (41:ℝ)/84 * v ≠ 0 := by
      have hlt : (41:ℝ)/84 * v < 1 := by nlinarith [hv.2]
      linarith
    have hpv : (1:ℝ) + v ≠ 0 := by linarith
    have h1 : HasDerivAt (fun v => L * Real.log v) (L * (1/v)) v := by
      have h := (hasDerivAt_log hv0.ne').const_mul L
      simpa [one_div] using h
    have h2 : HasDerivAt (fun v => L * v) L v := by
      have h := (hasDerivAt_id v).const_mul L
      simpa using h
    have h3 : HasDerivAt (fun v => ∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * v ^ (i + 1))
        (∑ i ∈ Finset.range 24, A i * v ^ i) v := by
      apply HasDerivAt.fun_sum
      intro i _
      have hp := (hasDerivAt_pow (i + 1) v).const_mul (A i / ((i : ℝ) + 1))
      have hval : A i / ((i : ℝ) + 1) * ((↑(i + 1) : ℝ) * v ^ (i + 1 - 1)) = A i * v ^ i := by
        rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        field_simp
      rw [hval] at hp
      exact hp
    have h4 : HasDerivAt I0 (Real.log (1 - (41:ℝ)/84 * v)) v := hI0deriv v hq
    have h5 : HasDerivAt (fun v => -J0 v) (-Real.log (1 + v)) v := (hJ0deriv v hpv).neg
    have htot := (((h1.add h2).add h3).add h4).add h5
    have hval : L * (1/v) + L + (∑ i ∈ Finset.range 24, A i * v ^ i)
        + Real.log (1 - (41:ℝ)/84 * v) + -Real.log (1 + v)
        = L / v + L + ∑ i ∈ Finset.range 24, A i * v ^ i
          + Real.log (1 - (41:ℝ)/84 * v) - Real.log (1 + v) := by
      ring
    rw [hval] at htot
    rw [hPsi]
    exact htot
  have hVderiv : ∀ t : ℝ, t ≠ 1 → HasDerivAt V (1 / (1 - t) ^ 2) t := by
    intro t ht
    have hne : (1:ℝ) - t ≠ 0 := by intro h; exact ht (by linarith)
    have hden : HasDerivAt (fun s : ℝ => (1:ℝ) - s) (0 - 1) t :=
      (hasDerivAt_const (x := t) (1:ℝ)).sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun s : ℝ => s / (1 - s))
        ((1 * (1 - t) - t * (0 - 1)) / ((1 - t)) ^ 2) t :=
      (hasDerivAt_id t).div hden hne
    have hval : (1 * (1 - t) - t * (0 - 1)) / ((1 - t)) ^ 2 = 1 / (1 - t) ^ 2 := by
      field_simp
      ring
    rw [hval] at h2
    rw [hV]
    exact h2
  have hDderiv : ∀ t ∈ Icc (1/12 : ℝ) (1/10), HasDerivAt Phi (D t) t := by
    intro t ht
    have ht0 : (0:ℝ) < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have htne : t ≠ 1 := ne_of_lt ht1
    have hv : HasDerivAt V (1 / (1 - t) ^ 2) t := hVderiv t htne
    have hVp : 0 < V t := by rw [hV]; exact div_pos ht0 (by linarith [ht.1])
    have hVl : V t < 1 := by
      rw [hV, div_lt_one (by linarith [ht.2] : (0:ℝ) < 1 - t)]
      linarith [ht.2]
    have hcomp := (hPsideriv (V t) ⟨hVp, hVl⟩).comp t hv
    rw [hPhi, hD]
    exact hcomp
  have hpt : ∀ t ∈ Icc (1/12 : ℝ) (1/10),
      Real.log ((84 - 125 * t) / 41) / (t * (1 - t) ^ 2) ≤ D t := by
    intro t ht
    have hta : (1/12 : ℝ) ≤ t := ht.1
    have htb : t ≤ 1/10 := ht.2
    have ht0 : (0:ℝ) < t := by linarith [ht.1]
    have ht1 : t < 1 := by linarith [ht.2]
    have h1mt : (0:ℝ) < 1 - t := by linarith [ht.2]
    have hv0 : (0:ℝ) < V t := by rw [hV]; exact div_pos ht0 h1mt
    have hv1 : V t < 1 := by
      rw [hV, div_lt_one h1mt]
      linarith
    have hcv : (41:ℝ)/84 * V t < 1 := by
      have he : (41:ℝ)/84 * V t = ((41:ℝ)/84 * t) / (1 - t) := by rw [hV]; ring
      rw [he, div_lt_one h1mt]
      linarith
    have hfac : ((1 - (41:ℝ)/84 * V t) * ((84:ℝ)/41)) / (1 + V t) = (84 - 125 * t) / 41 := by
      rw [hV]
      field_simp
      ring
    have hlogeq : Real.log ((84 - 125 * t) / 41)
        = Real.log (1 - (41:ℝ)/84 * V t) + L - Real.log (1 + V t) := by
      have hp1 : (0:ℝ) < 1 - (41:ℝ)/84 * V t := by linarith
      have hp2 : (0:ℝ) < 1 + V t := by linarith
      rw [← hfac, Real.log_div (by positivity) hp2.ne', Real.log_mul hp1.ne' (by norm_num), ← hL]
    have hS1 := log_one_sub_le_partial ((41:ℝ)/84 * V t) (mul_nonneg (by norm_num) hv0.le) hcv
      (n := 24)
    have hS2 := log_one_add_ge_partial (V t) hv0.le hv1 (n := 24) (by norm_num)
    have hsumid : -(∑ i ∈ Finset.range 24, ((41:ℝ)/84 * V t) ^ (i + 1) / ((i : ℝ) + 1))
        - (∑ i ∈ Finset.range 24, (-1) ^ i * (V t) ^ (i + 1) / ((i : ℝ) + 1))
        = ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [hA]
      rw [mul_pow]
      have hk : ((i : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have h3 : Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)
        ≤ ∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1) := by
      rw [← hsumid]
      linarith [hS1, hS2]
    have h4 : (∑ i ∈ Finset.range 24, A i * (V t) ^ (i + 1))
        = (∑ i ∈ Finset.range 24, A i * (V t) ^ i) * V t := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by rw [pow_succ]; ring)
    have hkey : (1 + V t) * (L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t
        ≤ L / V t + L + ∑ i ∈ Finset.range 24, A i * (V t) ^ i
            + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t) := by
      have h5 : (Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t
          ≤ ∑ i ∈ Finset.range 24, A i * (V t) ^ i := by
        rw [div_le_iff₀ hv0, ← h4]
        exact h3
      have hexp : (1 + V t) * (L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t
          = (L / V t + L + ∑ i ∈ Finset.range 24, A i * (V t) ^ i
              + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t))
            - ((∑ i ∈ Finset.range 24, A i * (V t) ^ i)
              - (Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t) := by
        field_simp
        ring
      linarith
    have htveq : t = V t / (1 + V t) := by
      rw [hV]
      field_simp
      ring
    have h2t : ((1 + V t) * (L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t) * t
        = L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t) := by
      have hVt : (1 + V t) * t = V t := by
        rw [hV]
        field_simp
        ring
      calc ((1 + V t) * (L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t) * t
          = ((1 + V t) * t) * (L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t := by
            field_simp <;> ring
        _ = V t * (L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) / V t := by rw [hVt]
        _ = L + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t) := by
            field_simp
    have h1t := mul_le_mul_of_nonneg_right hkey ht0.le
    rw [h2t] at h1t
    have hg : Real.log ((84 - 125 * t) / 41) ≤
        (L / V t + L + ∑ i ∈ Finset.range 24, A i * (V t) ^ i
          + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) * t := by
      rw [hlogeq]
      linarith [h1t]
    rw [hD]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < t * (1 - t) ^ 2)]
    have hcoll : (L / V t + L + ∑ i ∈ Finset.range 24, A i * (V t) ^ i
          + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t))
        * (1 / (1 - t) ^ 2) * (t * (1 - t) ^ 2)
        = (L / V t + L + ∑ i ∈ Finset.range 24, A i * (V t) ^ i
          + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) * t := by
      field_simp
    rw [hcoll]
    exact hg
  have hcontF : ContinuousOn (fun t : ℝ => Real.log ((84 - 125 * t) / 41) / (t * (1 - t) ^ 2))
      (uIcc (1 / 12 : ℝ) (1 / 10)) := by
    rw [uIcc_of_le hab]
    apply ContinuousOn.div
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      exact (div_pos (by linarith [ht.2]) (by norm_num)).ne'
    · fun_prop
    · intro t ht
      have h1 : (0:ℝ) < t := by linarith [ht.1]
      have h2 : (0:ℝ) < 1 - t := by linarith [ht.2]
      exact (mul_pos h1 (pow_pos h2 2)).ne'
  have hcontD : ContinuousOn D (uIcc (1 / 12 : ℝ) (1 / 10)) := by
    rw [hD]
    show ContinuousOn (fun t => (L / V t + L + ∑ i ∈ Finset.range 24, A i * V t ^ i
      + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) * (1 / (1 - t) ^ 2))
      (uIcc (1 / 12 : ℝ) (1 / 10))
    rw [uIcc_of_le hab]
    have hVc : ContinuousOn V (Icc (1/12 : ℝ) (1/10)) := by
      rw [hV]
      exact ContinuousOn.div continuousOn_id (by fun_prop) (fun t ht => by linarith [ht.2])
    have hVpos' : ∀ t ∈ Icc (1/12 : ℝ) (1/10), (0:ℝ) < V t := by
      intro t ht
      rw [hV]
      exact div_pos (by linarith [ht.1]) (by linarith [ht.2])
    have hA1 : ContinuousOn (fun t => L / V t) (Icc (1/12 : ℝ) (1/10)) :=
      ContinuousOn.div continuousOn_const hVc (fun t ht => (hVpos' t ht).ne')
    have hA2 : ContinuousOn (fun t => (L:ℝ)) (Icc (1/12 : ℝ) (1/10)) := continuousOn_const
    have hA3 : ContinuousOn (fun t => ∑ i ∈ Finset.range 24, A i * V t ^ i)
        (Icc (1/12 : ℝ) (1/10)) :=
      continuousOn_finsetSum (s := Finset.range 24) (f := fun i t => A i * V t ^ i)
        (fun i _ => continuousOn_const.mul (hVc.pow i))
    have hA4 : ContinuousOn (fun t => Real.log (1 - (41:ℝ)/84 * V t)) (Icc (1/12 : ℝ) (1/10)) := by
      have hbase : ContinuousOn (fun t => (1:ℝ) - (41:ℝ)/84 * V t) (Icc (1/12 : ℝ) (1/10)) :=
        continuousOn_const.sub (continuousOn_const.mul hVc)
      refine hbase.log (fun t ht => ?_)
      have hVt : V t = t / (1 - t) := by rw [hV]
      have hlt : (41:ℝ)/84 * V t < 1 := by
        have he : (41:ℝ)/84 * V t = ((41:ℝ)/84 * t) / (1 - t) := by rw [hVt]; ring
        rw [he, div_lt_one (by linarith [ht.2] : (0:ℝ) < 1 - t)]
        nlinarith [ht.2]
      exact ne_of_gt (by linarith)
    have hA5 : ContinuousOn (fun t => Real.log (1 + V t)) (Icc (1/12 : ℝ) (1/10)) := by
      have hbase : ContinuousOn (fun t => (1:ℝ) + V t) (Icc (1/12 : ℝ) (1/10)) :=
        continuousOn_const.add hVc
      refine hbase.log (fun t ht => ?_)
      have hp := hVpos' t ht
      exact ne_of_gt (by linarith)
    have hsum : ContinuousOn (fun t => L / V t + L + ∑ i ∈ Finset.range 24, A i * V t ^ i
        + Real.log (1 - (41:ℝ)/84 * V t) - Real.log (1 + V t)) (Icc (1/12 : ℝ) (1/10)) :=
      ((hA1.add hA2).add hA3).add hA4 |>.sub hA5
    have hA6 : ContinuousOn (fun t => (1:ℝ) / (1 - t) ^ 2) (Icc (1/12 : ℝ) (1/10)) :=
      ContinuousOn.div continuousOn_const (by fun_prop)
        (fun t ht => pow_ne_zero 2 (by linarith [ht.2]))
    exact hsum.mul hA6
  have hintF : IntervalIntegrable
      (fun t : ℝ => Real.log ((84 - 125 * t) / 41) / (t * (1 - t) ^ 2)) volume (1/12) (1/10) :=
    hcontF.intervalIntegrable
  have hintD : IntervalIntegrable D volume (1/12) (1/10) := hcontD.intervalIntegrable
  have hmono : ∫ t in (1 / 12 : ℝ)..(1 / 10),
      Real.log ((84 - 125 * t) / 41) / (t * (1 - t) ^ 2) ≤ ∫ t in (1 / 12 : ℝ)..(1 / 10), D t :=
    intervalIntegral.integral_mono_on hab hintF hintD (fun x hx => hpt x hx)
  have hFTC : ∫ t in (1 / 12 : ℝ)..(1 / 10), D t = Phi (1 / 10) - Phi (1 / 12) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => by
      rw [uIcc_of_le hab] at hx
      exact hDderiv x hx) hintD
  rw [hFTC] at hmono
  have hV2 : V (1 / 10) = 1 / 9 := by rw [hV]; norm_num
  have hV1 : V (1 / 12) = 1 / 11 := by rw [hV]; norm_num
  have hP2 : Phi (1 / 10) = L * Real.log (1/9) + L * (1/9) +
      (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (1/9 : ℝ) ^ (i + 1))
      + I0 (1/9) - J0 (1/9) := by
    rw [hPhi, hPsi]
    simp only [hV2]
  have hP1 : Phi (1 / 12) = L * Real.log (1/11) + L * (1/11) +
      (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (1/11 : ℝ) ^ (i + 1))
      + I0 (1/11) - J0 (1/11) := by
    rw [hPhi, hPsi]
    simp only [hV1]
  have hdd : Phi (1 / 10) - Phi (1 / 12)
      = L * (Real.log (1/9) - Real.log (1/11)) + L * (1/9 - 1/11)
        + ((∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (1/9 : ℝ) ^ (i + 1))
            - (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (1/11 : ℝ) ^ (i + 1)))
        + (I0 (1/9) - I0 (1/11)) - (J0 (1/9) - J0 (1/11)) := by
    rw [hP2, hP1]
    ring
  rw [hdd] at hmono
  have hI0v2 : I0 (1/9) = -(84/41) * ((715/756) * Real.log (715/756) - (715/756)) := by
    rw [hI0]
    norm_num
  have hI0v1 : I0 (1/11) = -(84/41) * ((883/924) * Real.log (883/924) - (883/924)) := by
    rw [hI0]
    norm_num
  have hJ0v2 : J0 (1/9) = (10/9) * Real.log (10/9) - 10/9 := by
    rw [hJ0]
    norm_num
  have hJ0v1 : J0 (1/11) = (12/11) * Real.log (12/11) - 12/11 := by
    rw [hJ0]
    norm_num
  have hLle : L ≤ 0.7172447324 := by rw [hL]; exact log_84_41_le
  have hLnn : 0 ≤ L := by rw [hL]; apply Real.log_nonneg; norm_num
  have hlog119 : Real.log (1/9) - Real.log (1/11) ≤ 0.20067069547 := by
    have he : Real.log (1/9 : ℝ) - Real.log (1/11) = Real.log ((1/9) / (1/11)) :=
      (Real.log_div (by norm_num : ((1:ℝ)/9) ≠ 0) (by norm_num : ((1:ℝ)/11) ≠ 0)).symm
    rw [he]
    have h2 : ((1:ℝ)/9) / ((1:ℝ)/11) = (11:ℝ)/9 := by norm_num
    rw [h2]
    exact log_11_9_le
  have hlog119nn : 0 ≤ Real.log (1/9) - Real.log (1/11) := by
    apply sub_nonneg.mpr
    apply Real.log_le_log (by norm_num)
    norm_num
  have hA1 : L * (Real.log (1/9) - Real.log (1/11)) ≤ 0.7172447324 * 0.20067069547 :=
    mul_le_mul hLle hlog119 hlog119nn (by norm_num)
  have hA2 : L * ((1:ℝ)/9 - 1/11) ≤ 0.7172447324 * (2/99) := by
    have he : (1:ℝ)/9 - 1/11 = 2/99 := by norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_right hLle (by norm_num)
  have hlog883 : Real.log ((883:ℝ)/924) ≤ -0.0453868710 := by
    have he : (883:ℝ)/924 = ((924:ℝ)/883)⁻¹ := by norm_num
    rw [he, Real.log_inv]
    have h2 : Real.log ((924:ℝ)/883) = Real.log (1 + 41/883) := by
      have harg : ((924:ℝ)/883) = 1 + 41/883 := by norm_num
      rw [harg]
    linarith [log_924_883_ge, h2]
  have hlog715 : (-0.0557588335 : ℝ) ≤ Real.log ((715:ℝ)/756) := by
    have he : (715:ℝ)/756 = ((756:ℝ)/715)⁻¹ := by norm_num
    rw [he, Real.log_inv]
    have h2 : Real.log ((756:ℝ)/715) = Real.log (1 + 41/715) := by
      have harg : ((756:ℝ)/715) = 1 + 41/715 := by norm_num
      rw [harg]
    linarith [log_756_715_le, h2]
  have hA4 : I0 (1/9) - I0 (1/11)
      ≤ (84/41) * (((715/756 : ℝ) - 883/924) + (883/924) * (-0.0453868710)
          - (715/756) * (-0.0557588335)) := by
    rw [hI0v2, hI0v1]
    linarith [hlog883, hlog715]
  have hlog109 : (0.1053605156 : ℝ) ≤ Real.log ((10:ℝ)/9) := by
    have h2 : Real.log ((10:ℝ)/9) = Real.log (1 + 1/9) := by
      have harg : ((10:ℝ)/9) = 1 + 1/9 := by norm_num
      rw [harg]
    linarith [log_10_9_ge, h2]
  have hlog1211 : Real.log ((12:ℝ)/11) ≤ 0.0870113770 := by
    have h2 : Real.log ((12:ℝ)/11) = Real.log (1 + 1/11) := by
      have harg : ((12:ℝ)/11) = 1 + 1/11 := by norm_num
      rw [harg]
    linarith [log_12_11_le, h2]
  have hA5 : -((10/9) * Real.log ((10:ℝ)/9) - 10/9 - ((12/11) * Real.log ((12:ℝ)/11) - 12/11))
      ≤ -((10/9) * 0.1053605156 - 10/9 - ((12/11) * 0.0870113770 - 12/11)) := by
    linarith [hlog109, hlog1211]
  have hfin : L * (Real.log (1/9) - Real.log (1/11)) + L * (1/9 - 1/11)
      + ((∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (1/9 : ℝ) ^ (i + 1))
          - (∑ i ∈ Finset.range 24, A i / ((i : ℝ) + 1) * (1/11 : ℝ) ^ (i + 1)))
      + (I0 (1/9) - I0 (1/11)) - (J0 (1/9) - J0 (1/11)) ≤ 0.12609689 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, hA, hJ0v2, hJ0v1] at hA1 hA2 hA4 hA5 ⊢
    norm_num at hA1 hA2 hA4 hA5 ⊢
    linarith
  linarith

/-- SPLIT into leaf_explicit0 of Feed1122_Decomp275b_values_explicit: Wu 2004 page 42 final display, numerical value of F0, from equation 10.2, index 0 of integralTerms. -/
theorem leaf_value0 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    (13.473613 : ℝ) ≤ integralTerms F f ω 0 := by
  exact Feed1122ValuesExplicit.value0_of_explicit F f ω h hω

/-- SPLIT into leaf_explicit1 of Feed1122_Decomp275b_values_explicit: Wu 2004 page 42 final display, numerical value of F1, from equation 10.3, index 1 of integralTerms. -/
theorem leaf_value1 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 1 ≤ (3.891854 : ℝ) := by
  exact Feed1122ValuesExplicit.value1_of_explicit F f ω h hω

/-- SPLIT into leaf_explicit2 of Feed1122_Decomp275b_values_explicit: Wu 2004 page 42 final display, numerical value of F2, from equation 10.4, index 2 of integralTerms. -/
theorem leaf_value2 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 2 ≤ (20.432098 : ℝ) := by
  exact Feed1122ValuesExplicit.value2_of_explicit F f ω h hω

/-- SPLIT into leaf_explicit3 of Feed1122_Decomp275b_values_explicit: Wu 2004 page 42 final display, numerical value of F3, from equation 10.4, index 3 of integralTerms. -/
theorem leaf_value3 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 3 ≤ (17.327241 : ℝ) := by
  exact Feed1122ValuesExplicit.value3_of_explicit F f ω h hω

/-- SPLIT into leaf_explicit4 of Feed1122_Decomp275b_values_explicit: Wu 2004 page 42 final display, numerical value of F4, from equation 10.5, index 4 of integralTerms. -/
theorem leaf_value4 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    (0.697375 : ℝ) ≤ integralTerms F f ω 4 := by
  exact Feed1122ValuesExplicit.value4_of_explicit F f ω h hω

/-- SPLIT into leaf_explicit5 of Feed1122_Decomp275b_values_explicit: Wu 2004 page 42 final display, numerical value of F5, from equation 10.5, index 5 of integralTerms. -/
theorem leaf_value5 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    (2.118119 : ℝ) ≤ integralTerms F f ω 5 := by
  exact Feed1122ValuesExplicit.value5_of_explicit F f ω h hω

/-- PROVED from Feed1122_Decomp275b_logint: Wu 2004 page 42 final display, numerical value of F7, from equation 10.10, index 6 of integralTerms. -/
theorem leaf_value6 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 6 ≤ (0.004609 : ℝ) := by
  have h := Feed1122LogInt.logint_F7
  have he : (1 / sigma1 - 1 : ℝ) = 84 / 41 := by norm_num [sigma1]
  simp only [integralTerms, Matrix.cons_val]
  rw [he]
  exact h

/-- PROVED from Feed1122_Decomp275b_logint: Wu 2004 page 42 final display, numerical value of F8, from equation 10.11, index 7 of integralTerms. -/
theorem leaf_value7 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 7 ≤ (0.434368 : ℝ) := by
  have h := Feed1122LogInt.logint_F8
  have he : (1 / sigma2 - 1 : ℝ) = 359 / 141 := by norm_num [sigma2]
  simp only [integralTerms, Matrix.cons_val]
  rw [he]
  exact h

/-- PROVED: Wu 2004 page 42 final display, numerical value of F9, from equation 10.12, index 8 of
integralTerms. The two pieces are certified separately, in partA_int_le and partB_int_le. -/
theorem leaf_value8 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 8 ≤ (5.161945 : ℝ) := by
  have hk : (kappa1 : ℝ) = 1 / 12 := by norm_num [kappa1]
  have hs : (sigma1 : ℝ) = 41 / 125 := by norm_num [sigma1]
  have harg : ∀ t : ℝ, (1 / (41/125 : ℝ) - 1 - t / (41/125)) = (84 - 125 * t) / 41 := by
    intro t
    field_simp
    ring
  have hbridge : integralTerms F f ω 8
      = 36 / 5 * (∫ t in (1 / 12 : ℝ)..(1 / 10 : ℝ),
          Real.log ((84 - 125 * t) / 41) / (t * (1 - t) ^ 2))
        + 8 * (∫ t in (1 / 10 : ℝ)..(41 / 125 : ℝ),
          Real.log ((84 - 125 * t) / 41) / (t * (1 - t))) := by
    simp only [integralTerms, Matrix.cons_val]
    rw [hk, hs]
    simp only [harg]
  rw [hbridge]
  have hA := partA_int_le
  have hB := partB_int_le
  linarith

/-- PROVED: Wu 2004 page 42 final display, numerical value of F10, from equation 10.11, index 9 of
integralTerms, certified by the series majorant leaf9_bound. -/
theorem leaf_value9 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 9 ≤ (5.468377 : ℝ) := by
  have hk : (kappa2 : ℝ) = 29 / 250 := by norm_num [kappa2]
  have hs : (sigma2 : ℝ) = 141 / 500 := by norm_num [sigma2]
  have harg : ∀ t : ℝ, (1 / (141/500 : ℝ) - 1 - t / (141/500)) = (359 - 500 * t) / 141 := by
    intro t
    field_simp
    ring
  have hbridge : integralTerms F f ω 9
      = 8 * (∫ t in (29 / 250 : ℝ)..(141 / 500 : ℝ),
          Real.log ((359 - 500 * t) / 141) / (t * (1 - t))) := by
    simp only [integralTerms, Matrix.cons_val]
    rw [hk, hs]
    simp only [harg]
  rw [hbridge]
  exact leaf9_bound

/-- LEAF: Wu 2004 page 42 final display, numerical value of F13, from equation 10.12, using omega at most 0.561522 on u at least 3.5, index 10 of integralTerms. Class HARD. -/
theorem leaf_value10 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 10 ≤ (0.023310 : ℝ) := by
  exact LeanLab.ChenDoubleSieve.Task350.numerical_F13_supplied F f ω h hω

/-- LEAF: Wu 2004 page 42 final display, numerical value of F14, from equation 10.12, using omega at most 0.561522 on u at least 3.5, index 11 of integralTerms. Class HARD. -/
theorem leaf_value11 (F f ω : ℝ → ℝ) (h : IsLinearSieve F f) (hω : IsBuchstab ω) :
    integralTerms F f ω 11 ≤ (0.182860 : ℝ) := by
  exact LeanLab.ChenDoubleSieve.Task350.numerical_F14_supplied F f ω h hω

/-- The parent `integral_evaluation`, exactly as stated in Decomp275b, from the twelve leaves. -/
theorem integral_evaluation_of_leaves (F f ω : ℝ → ℝ) (h : IsLinearSieve F f)
    (hω : IsBuchstab ω) :
    (3344307 : ℝ) / 4000000 ≤ weighted (integralTerms F f ω) / 4 := by
  have h0 := leaf_value0 F f ω h hω
  have h1 := leaf_value1 F f ω h hω
  have h2 := leaf_value2 F f ω h hω
  have h3 := leaf_value3 F f ω h hω
  have h4 := leaf_value4 F f ω h hω
  have h5 := leaf_value5 F f ω h hω
  have h6 := leaf_value6 F f ω h hω
  have h7 := leaf_value7 F f ω h hω
  have h8 := leaf_value8 F f ω h hω
  have h9 := leaf_value9 F f ω h hω
  have h10 := leaf_value10 F f ω h hω
  have h11 := leaf_value11 F f ω h hω
  dsimp only [weighted]
  linarith

end LeanLab.ChenDoubleSieve.Task275.Feed1122Int
