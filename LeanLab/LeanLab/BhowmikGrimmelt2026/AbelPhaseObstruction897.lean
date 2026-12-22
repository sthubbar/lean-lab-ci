/-
An explicit counterexample to the unrestricted numerator inequality in the sharp Abel split.
The phase intervals are verified by rational logarithm bounds and the cosine inequality.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp84
import Mathlib.Analysis.Real.Pi.Bounds

namespace LeanLab.BhowmikGrimmelt2026

private noncomputable def phaseWitness897 : ℂ := ⟨1 / 100, 41453 / 2⟩

private theorem phase_projection897 (n : ℕ) (hn : 0 < n) :
    -((n : ℂ) ^ phaseWitness897 * ee ((n : ℝ) * (1 / 2))).re =
      (n : ℝ) ^ (1 / 100 : ℝ) *
        Real.cos ((41453 / 2) * Real.log n + ((n : ℝ) + 1) * Real.pi) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold ee
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_add, Complex.exp_re, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hnR.le]
  simp only [phaseWitness897, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, sub_zero, zero_mul, _root_.zero_sub, mul_one, add_zero, zero_add]
  norm_num
  rw [Real.rpow_def_of_pos hnR]
  rw [show (41453 / 2) * Real.log n + ((n : ℝ) + 1) * Real.pi =
      Real.log n * (41453 / 2) + 2 * Real.pi * ((n : ℝ) * (1 / 2)) + Real.pi by ring,
    Real.cos_add_pi]
  ring

private theorem phase_log_bracket897 {n j : ℕ} (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hn : (n : ℝ) = 2 ^ j * ((1 + z) / (1 - z))) :
    2 * (∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * i + 1)) + j * 0.6931471803 ≤ Real.log n ∧
    Real.log n ≤ 2 * ((∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * i + 1)) +
      z ^ 23 / (1 - z ^ 2)) + j * 0.6931471808 := by
  rw [hn, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  constructor
  · linarith only [Real.sum_range_le_log_div hz0 hz1 11,
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j)]
  · linarith only [Real.log_div_le_sum_range_add hz0 hz1 11,
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) j)]

private theorem phase_power_bracket897 {n : ℕ} (hn : 1 ≤ n) (hnhi : n ≤ 43) :
    (1 : ℝ) ≤ (n : ℝ) ^ (1 / 100 : ℝ) ∧ (n : ℝ) ^ (1 / 100 : ℝ) ≤ 21 / 20 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨Real.one_le_rpow hnR (by norm_num), ?_⟩
  have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ n by positivity)
    (show (n : ℝ) ≤ (21 / 20 : ℝ) ^ (100 : ℕ) by
      exact (show (n : ℝ) ≤ 43 by exact_mod_cast hnhi).trans (by norm_num))
    (show (0 : ℝ) ≤ 1 / 100 by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    show (↑(100 : ℕ) * (1 / 100 : ℝ)) = 1 by norm_num, Real.rpow_one] at h
  exact h

private theorem phase_good897 {n k : ℕ} {b : ℝ} (hn : 1 ≤ n)
    (hnhi : n ≤ 43) (hb : 0 ≤ b) (hbhi : b ≤ 7 / 5)
    (hpar : (-1 : ℝ) ^ (k + n + 1) = 1)
    (hphase : |(41453 / 2) * Real.log n - (k : ℝ) * Real.pi| ≤ b) :
    1 - b ^ 2 / 2 ≤ -((n : ℂ) ^ phaseWitness897 * ee ((n : ℝ) * (1 / 2))).re := by
  rw [phase_projection897 n hn]
  rw [show (41453 / 2) * Real.log n + ((n : ℝ) + 1) * Real.pi =
    (41453 / 2) * Real.log n - k * Real.pi + ((k + n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
    Real.cos_add_nat_mul_pi, hpar, one_mul]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hphase 2
  rw [sq_abs] at hsq
  have hcos := Real.one_sub_sq_div_two_le_cos (x := (41453 / 2) * Real.log n - k * Real.pi)
  have hlow : 0 ≤ 1 - b ^ 2 / 2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hbhi)]
  have hc : 0 ≤ Real.cos ((41453 / 2) * Real.log n - k * Real.pi) := by linarith
  calc
    _ ≤ Real.cos ((41453 / 2) * Real.log n - k * Real.pi) := by linarith
    _ ≤ _ := le_mul_of_one_le_left hc (phase_power_bracket897 hn hnhi).1

private theorem phase_bad897 {n : ℕ} (hn : 1 ≤ n) (hnhi : n ≤ 43) :
    -(21 / 20 : ℝ) ≤ -((n : ℂ) ^ phaseWitness897 * ee ((n : ℝ) * (1 / 2))).re := by
  rw [phase_projection897 n hn]
  have hw := (phase_power_bracket897 hn hnhi).2
  have hc := Real.neg_one_le_cos ((41453 / 2) * Real.log n + ((n : ℝ) + 1) * Real.pi)
  have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (n : ℝ) ^ (1 / 100 : ℝ))
  linarith

private theorem phase_abs_bound897 {n j k : ℕ} {b : ℝ} (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hn : (n : ℝ) = 2 ^ j * ((1 + z) / (1 - z)))
    (hlo : -b ≤ (41453 / 2) *
      (2 * (∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * i + 1)) + j * 0.6931471803) -
      k * 3.14159265358979323847)
    (hhi : (41453 / 2) *
      (2 * ((∑ i ∈ Finset.range 11, z ^ (2 * i + 1) / (2 * i + 1)) +
        z ^ 23 / (1 - z ^ 2)) + j * 0.6931471808) - k * 3.14159265358979323846 ≤ b) :
    |(41453 / 2) * Real.log n - k * Real.pi| ≤ b := by
  obtain ⟨hloglo, hloghi⟩ := phase_log_bracket897 z hz0 hz1 hn
  exact abs_le.mpr ⟨by linarith only [hlo, hloglo,
      mul_le_mul_of_nonneg_left Real.pi_lt_d20.le (Nat.cast_nonneg (α := ℝ) k)],
    by linarith only [hhi, hloghi,
      mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (Nat.cast_nonneg (α := ℝ) k)]⟩

-- Each nonzero entry gives a power of two for range reduction, a multiple of pi,
-- and an upper bound in thousandths for the residual phase.
private def phaseTable897 : ℕ → ℕ × ℕ × ℕ
  | 1 => (0, 0, 10)
  | 2 => (1, 4573, 22)
  | 3 => (1, 7248, 135)
  | 5 => (2, 10618, 595)
  | 6 => (2, 11821, 146)
  | 7 => (2, 12838, 151)
  | 8 => (3, 13719, 46)
  | 9 => (3, 14496, 259)
  | 10 => (3, 15191, 606)
  | 11 => (3, 15820, 30)
  | 13 => (3, 16922, 402)
  | 14 => (3, 17411, 163)
  | 15 => (3, 17866, 719)
  | 17 => (4, 18692, 64)
  | 18 => (4, 19069, 270)
  | 19 => (4, 19426, 675)
  | 21 => (4, 20086, 275)
  | 22 => (4, 20393, 18)
  | 23 => (4, 20686, 846)
  | 24 => (4, 20967, 170)
  | 25 => (4, 21236, 1179)
  | 26 => (4, 21495, 414)
  | 27 => (4, 21744, 383)
  | 29 => (4, 22216, 1376)
  | 30 => (4, 22439, 730)
  | 31 => (4, 22656, 1398)
  | 32 => (5, 22865, 70)
  | 33 => (5, 23068, 115)
  | 34 => (5, 23265, 52)
  | 35 => (5, 23456, 735)
  | 38 => (5, 23999, 663)
  | 39 => (5, 24170, 527)
  | 40 => (5, 24337, 630)
  | 41 => (5, 24500, 342)
  | 42 => (5, 24659, 287)
  | 43 => (5, 24814, 1045)
  | _ => (0, 0, 0)

private noncomputable def phaseLower897 (n : ℕ) : ℝ :=
  if n = 0 then 0 else if (phaseTable897 n).2.2 = 0 then -(21 / 20)
  else 1 - ((phaseTable897 n).2.2 / (1000 : ℝ)) ^ 2 / 2

private noncomputable def phaseLogZ897 (n : ℕ) : ℝ :=
  ((n : ℝ) - 2 ^ (phaseTable897 n).1) / (n + 2 ^ (phaseTable897 n).1)

set_option maxHeartbeats 15000000 in
private theorem phase_certificate897 {n : ℕ} (hn : n ≤ 43) (hgood : (phaseTable897 n).2.2 ≠ 0) :
    0 ≤ (phaseTable897 n).2.2 / (1000 : ℝ) ∧
    (phaseTable897 n).2.2 / (1000 : ℝ) ≤ 7 / 5 ∧
    (-1 : ℝ) ^ ((phaseTable897 n).2.1 + n + 1) = 1 ∧
    |(41453 / 2) * Real.log n - ((phaseTable897 n).2.1 : ℝ) * Real.pi| ≤
       (phaseTable897 n).2.2 / (1000 : ℝ) := by
  refine ⟨by positivity, ?_, ?_, phase_abs_bound897 (j := (phaseTable897 n).1)
    (k := (phaseTable897 n).2.1) (phaseLogZ897 n) ?_ ?_ ?_ ?_ ?_⟩ <;>
    interval_cases n <;> norm_num [phaseTable897] at hgood <;>
    norm_num [phaseTable897, phaseLogZ897, Finset.sum_range_succ]

private theorem phase_sum_term897 (n : ℕ) (hn : n ≤ 43) :
    phaseLower897 n ≤ -((n : ℂ) ^ phaseWitness897 * ee ((n : ℝ) * (1 / 2))).re := by
  unfold phaseLower897
  split
  · rename_i hzero
    subst n
    have hρ : phaseWitness897 ≠ 0 := by norm_num [phaseWitness897, Complex.ext_iff]
    simp [Complex.zero_cpow hρ]
  · rename_i hne
    have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hne
    split
    · exact phase_bad897 hpos hn
    · rename_i hgood
      obtain ⟨hb, hbhi, hp, harg⟩ := phase_certificate897 hn hgood
      exact phase_good897 hpos hn hb hbhi hp harg

private theorem ee_half897 : ee (1 / 2) = -1 := by
  unfold ee
  rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

set_option maxHeartbeats 1500000 in
/-- The unrestricted numerator inequality in the sharp Abel split fails at
length forty-three and frequency one half. The real part of the exponent is
one hundredth and the imaginary part is 41453 over two. -/
theorem not_leaf_numerator_bound_large_F6233_897 :
    ¬ (∀ {Θ : ℝ}, 1 / 2 ≤ Θ → ∀ {X : ℕ}, 1 ≤ X →
      ∀ {ρ : ℂ}, 0 < ρ.re → ρ.re ≤ Θ → ∀ {β : ℝ}, 1 ≤ |β| * (X : ℝ) →
        ‖(X : ℂ) ^ ρ * ee ((X : ℝ) * β) -
          (ee β - 1) * ∑ n ∈ Finset.range X, (n : ℂ) ^ ρ * ee ((n : ℝ) * β)‖ ≤
        8 * (X : ℝ) ^ ρ.re * Real.sqrt (|β| * (X : ℝ))) := by
  intro h
  let A (n : ℕ) := (n : ℂ) ^ phaseWitness897 * ee ((n : ℝ) * (1 / 2))
  have hA : ‖A 43 - (ee (1 / 2) - 1) * ∑ n ∈ Finset.range 43, A n‖ ≤
      8 * (43 : ℝ) ^ (1 / 100 : ℝ) * Real.sqrt (43 / 2) := by
    have ht := h (Θ := 1 / 2) (by norm_num) (X := 43) (by norm_num)
      (ρ := phaseWitness897) (by norm_num [phaseWitness897]) (by norm_num [phaseWitness897])
      (β := 1 / 2) (by norm_num)
    norm_num [A, phaseWitness897] at ht ⊢
    exact ht
  rw [ee_half897, show (-1 : ℂ) - 1 = -2 by norm_num, neg_mul, sub_neg_eq_add] at hA
  have hSum : ∑ n ∈ Finset.range 43, phaseLower897 n ≤ ∑ n ∈ Finset.range 43, -(A n).re :=
    Finset.sum_le_sum (fun n hn => phase_sum_term897 n (Nat.le_of_lt (Finset.mem_range.mp hn)))
  have hTerm : phaseLower897 43 ≤ -(A 43).re := phase_sum_term897 43 le_rfl
  have hRat : 44 < phaseLower897 43 + 2 * ∑ n ∈ Finset.range 43, phaseLower897 n := by
    norm_num [Finset.sum_range_succ, phaseLower897, phaseTable897]
  have hNorm := (neg_le_abs (A 43 + 2 * ∑ n ∈ Finset.range 43, A n).re).trans
    (Complex.abs_re_le_norm _)
  norm_num [Complex.add_re, Complex.mul_re, Complex.re_sum, Finset.sum_neg_distrib] at hNorm hSum
  have hSqrt : Real.sqrt (43 / 2) ≤ 47 / 10 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hProd := mul_le_mul
    (mul_le_mul_of_nonneg_left (phase_power_bracket897 (n := 43) (by norm_num) le_rfl).2
      (by norm_num : (0 : ℝ) ≤ 8)) hSqrt (Real.sqrt_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 8 * (21 / 20))
  have hUpper : 8 * (43 : ℝ) ^ (1 / 100 : ℝ) * Real.sqrt (43 / 2) ≤ 987 / 25 :=
    hProd.trans_eq (by norm_num)
  linarith only [hRat, hSum, hTerm, hNorm, hA, hUpper]

end LeanLab.BhowmikGrimmelt2026
