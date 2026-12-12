/-
P0059 arXiv 1407.7902v1, page 12 display 3.9.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.RosserScalar399
import LeanLab.KadiriLumley2014.RosserForms399
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LeanLab.KadiriLumley2014.Task807

open Real Finset Task259 Task399

/-- Rational certificates for logs used in the scalar calculation on page 12. -/
private theorem log_enclosure_of_scale {x l u : ℝ} {k : ℕ} (hx : 0 < x)
    (hclose : |1 - x / (2 : ℝ) ^ k| < 1)
    (hl : l ≤ k * 0.69314718 -
      (∑ i ∈ range 12, (1 - x / (2 : ℝ) ^ k) ^ (i + 1) / (↑i + 1)) -
      |1 - x / (2 : ℝ) ^ k| ^ 13 / (1 - |1 - x / (2 : ℝ) ^ k|))
    (hu : k * 0.69314719 -
      (∑ i ∈ range 12, (1 - x / (2 : ℝ) ^ k) ^ (i + 1) / (↑i + 1)) +
      |1 - x / (2 : ℝ) ^ k| ^ 13 / (1 - |1 - x / (2 : ℝ) ^ k|) ≤ u) :
    l ≤ Real.log x ∧ Real.log x ≤ u := by
  have hs := abs_le.mp (Real.abs_log_sub_add_sum_range_le hclose 12)
  simp only [sub_sub_cancel] at hs
  have hsplit : Real.log x = (k : ℝ) * Real.log 2 + Real.log (x / (2 : ℝ) ^ k) := by
    nth_rw 1 [show x = (2 : ℝ) ^ k * (x / (2 : ℝ) ^ k) by field_simp]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLo : (k : ℝ) * 0.69314718 ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  have hHi : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 0.69314719 :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  rw [hsplit]
  constructor <;> linarith [hs.1, hs.2]

/-- The value of the quotient defining c0 in display 3.9 on page 12 lies strictly
between 0.24 and 0.25 when evaluated with the coefficients in that paragraph. -/
theorem printed_c0_between :
    let T : ℝ := 1132491
    let t : ℝ := 10 ^ 9
    let L := Real.log t
    let A := 1 / (2 * π) + countQ T
    let w1 := A / 2
    let w2 := -Real.log (2 * π) * A
    let w3 := A * (-(Real.log T) ^ 2 / 2 + Real.log T * Real.log (2 * π)) + 2 * countRemainder T / T
    let D := 1 / (2 * π) + 0.137 / t + 0.443 * Real.log L / (t * L) + 2.463 / (t * L)
    let c0 := (w1 + w2 / L + w3 / L ^ 2) / D
    0.24 < c0 ∧ c0 < 0.25 := by
  dsimp only
  let T : ℝ := 1132491
  let t : ℝ := 10 ^ 9
  let L := Real.log t
  let P := Real.log T
  let J := Real.log (2 * π)
  let A := 1 / (2 * π) + countQ T
  let R := countRemainder T
  let D := 1 / (2 * π) + 0.137 / t + 0.443 * Real.log L / (t * L) + 2.463 / (t * L)
  let c0 := (A / 2 + (-J * A) / L + (A * (-P ^ 2 / 2 + P * J) + 2 * R / T) / L ^ 2) / D
  change 0.24 < c0 ∧ c0 < 0.25
  obtain ⟨hPl, hPu⟩ := log_enclosure_of_scale (x := T) (k := 20) (l := 13.93) (u := 13.95)
    (by norm_num [T]) (by norm_num [T]) (by norm_num [T, Finset.sum_range_succ])
    (by norm_num [T, Finset.sum_range_succ])
  obtain ⟨hLl, hLu⟩ := log_enclosure_of_scale (x := t) (k := 30) (l := 20.72) (u := 20.73)
    (by norm_num [t]) (by norm_num [t]) (by norm_num [t, Finset.sum_range_succ])
    (by norm_num [t, Finset.sum_range_succ])
  change 13.93 ≤ P at hPl
  change P ≤ 13.95 at hPu
  change 20.72 ≤ L at hLl
  change L ≤ 20.73 at hLu
  have hJl : 1.83 ≤ J := by
    have h := (log_enclosure_of_scale (x := 6.28) (k := 3) (l := 1.83) (u := 1.85)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
      (by norm_num [Finset.sum_range_succ])).1
    exact h.trans (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d6]))
  have hJu : J ≤ 1.85 := by
    have h := (log_enclosure_of_scale (x := 6.29) (k := 3) (l := 1.83) (u := 1.85)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
      (by norm_num [Finset.sum_range_succ])).2
    exact (Real.log_le_log (by positivity) (by linarith [Real.pi_lt_d6])).trans h
  have hπ : 0 < 2 * π := by positivity
  have hIlo : (0.1591 : ℝ) ≤ 1 / (2 * π) := by
    rw [le_div_iff₀ hπ]
    linarith [Real.pi_lt_d6]
  have hIhi : 1 / (2 * π) ≤ (0.159155 : ℝ) := by
    rw [div_le_iff₀ hπ]
    linarith [Real.pi_gt_d6]
  have hq0 : 0 ≤ countQ T := (countQ_pos (by norm_num [T])).le
  have hq : countQ T ≤ 1 / 10 ^ 6 := by
    have hshift : 1 ≤ Real.log (T / (2 * π)) := by
      rw [Real.log_div (by norm_num [T]) hπ.ne']
      linarith only [hPl, hJu]
    rw [countQ_factor (by norm_num [T]),
      div_le_iff₀ (mul_pos (by norm_num [T]) (by linarith))]
    have hs := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 0.443)
      (by norm_num : (0 : ℝ) < 1) (show 1 ≤ P by linarith)
    have hscale := mul_le_mul_of_nonneg_left hshift (show 0 ≤ T by norm_num [T])
    rw [mul_one] at hscale
    linarith only [hs, hscale, show T = 1132491 from rfl]
  have hAl : 0.1591 ≤ A := by dsimp [A]; linarith
  have hAu : A ≤ 0.1592 := by dsimp [A]; linarith
  have hR0 : 0 ≤ R := (countRemainder_pos (by norm_num [T])).le
  have hRu : R ≤ 10 := by
    have hp := Real.log_le_sub_one_of_pos (show 0 < P by linarith)
    change 0.137 * P + 0.443 * Real.log P + 1.588 ≤ 10
    linarith
  have hL0 : 0 < L := by linarith
  have ht0 : 0 < t := by norm_num [t]
  have hll : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hll' : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
  have hDl : 0.1591 ≤ D := by
    dsimp only [D]
    linarith [show 0 ≤ (0.137 : ℝ) / t by positivity,
      show 0 ≤ 0.443 * Real.log L / (t * L) by positivity,
      show 0 ≤ (2.463 : ℝ) / (t * L) by positivity]
  have hDu : D ≤ 0.16 := by
    have hterm : 0.443 * Real.log L / (t * L) ≤ 0.443 / t := by
      rw [div_le_div_iff₀ (mul_pos ht0 hL0) ht0]
      nlinarith [mul_le_mul_of_nonneg_left hll' ht0.le]
    have hc : 2.463 / (t * L) ≤ 2.463 / t := by
      apply div_le_div_of_nonneg_left (by norm_num) ht0
      exact le_mul_of_one_le_right ht0.le (by linarith)
    dsimp [D]
    norm_num [t] at hterm hc ⊢
    norm_num at hIhi
    linarith
  have hD0 : 0 < D := by linarith
  let N := A * (L - P) * ((L + P) / 2 - J) + 2 * R / T
  have hNlo : 16.65 ≤ N := by
    have h : (0.1591 : ℝ) * 6.77 * 15.47 ≤ A * (L - P) * ((L + P) / 2 - J) := by
      apply mul_le_mul
      · exact mul_le_mul hAl (by linarith) (by norm_num) (by linarith)
      · linarith
      · norm_num
      · exact mul_nonneg (by linarith) (by linarith)
    dsimp [N]
    linarith [show 0 ≤ 2 * R / T by positivity]
  have hNhi : N ≤ 16.8 := by
    have h : A * (L - P) * ((L + P) / 2 - J) ≤ (0.1592 : ℝ) * 6.80 * 15.51 := by
      apply mul_le_mul
      · exact mul_le_mul hAu (by linarith) (by linarith) (by norm_num)
      · linarith
      · linarith
      · norm_num
    have he : 2 * R / T ≤ (20 : ℝ) / T := div_le_div_of_nonneg_right (by linarith) (by norm_num [T])
    norm_num [T] at he
    dsimp only [N]
    norm_num [T]
    linarith
  have hRewrite : c0 = (N / L ^ 2) / D := by
    dsimp [c0, N]
    congr 1
    field_simp
    ring
  have hl2 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20.72) hLl 2
  have hu2 := pow_le_pow_left₀ hL0.le hLu 2
  have hquotl : 0.0387 ≤ N / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hquotu : N / L ^ 2 ≤ 0.0392 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [hRewrite]
  constructor
  · rw [lt_div_iff₀ hD0]
    linarith
  · rw [div_lt_iff₀ hD0]
    linarith

/-- P0059 page 12 display 3.7 with the constant 0.24.
The bound applies to the envelope S1 of display 2.40. CONDITIONAL ON Rosser's count. -/
theorem zeroS1_ge_count_scaled {T : ℝ} (hT : 10 ^ 9 ≤ T) (hCount : RosserCountBound) :
    0.24 * (Real.log T / T) * zeroCount T ≤ zeroS1 T := by
  let T0 : ℝ := 1132491
  let L := Real.log T
  let P := Real.log T0
  let J := Real.log (2 * π)
  let A := 1 / (2 * π) + countQ T0
  let W := -P ^ 2 / 2 + P * J
  have hT0 : 0 < T := by linarith
  have hπ : 0 < 2 * π := by positivity
  have hPlu : 13.93 ≤ P ∧ P ≤ 13.95 :=
    log_enclosure_of_scale (x := T0) (k := 20) (l := 13.93) (u := 13.95)
      (by norm_num [T0]) (by norm_num [T0]) (by norm_num [T0, Finset.sum_range_succ])
      (by norm_num [T0, Finset.sum_range_succ])
  have hL : 20.72 ≤ L := by
    have h := (log_enclosure_of_scale (x := 10 ^ 9) (k := 30) (l := 20.72) (u := 20.73)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
      (by norm_num [Finset.sum_range_succ])).1
    exact h.trans (Real.log_le_log (by norm_num) hT)
  have hL0 : 0 < L := by linarith
  have hJl : 1.83 ≤ J := by
    have h := (log_enclosure_of_scale (x := 6.28) (k := 3) (l := 1.83) (u := 1.85)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
      (by norm_num [Finset.sum_range_succ])).1
    exact h.trans (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d6]))
  have hJu : J ≤ 1.85 := by
    have h := (log_enclosure_of_scale (x := 6.29) (k := 3) (l := 1.83) (u := 1.85)
      (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ])
      (by norm_num [Finset.sum_range_succ])).2
    exact (Real.log_le_log (by positivity) (by linarith [Real.pi_lt_d6])).trans h
  have hAl : 0.1591 ≤ A := by
    have h : (0.1591 : ℝ) ≤ 1 / (2 * π) := by
      rw [le_div_iff₀ hπ]
      linarith [Real.pi_lt_d6]
    dsimp [A]
    linarith only [h, (countQ_pos (T := T0) (by norm_num [T0])).le]
  have hW : -71.82 ≤ W := by
    have h1 := pow_le_pow_left₀ (show 0 ≤ P by linarith [hPlu.1]) hPlu.2 2
    have h2 := mul_le_mul hPlu.1 hJl (by norm_num : 0 ≤ (1.83 : ℝ)) (by linarith [hPlu.1] : 0 ≤ P)
    dsimp only [W]
    linarith
  have hJL : J / L ≤ 1.85 / 20.72 := by
    apply div_le_div_iff₀ hL0 (by norm_num) |>.mpr
    linarith
  have hWL : -71.82 / 20.72 ^ 2 ≤ W / L ^ 2 := by
    have hp : (20.72 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL 2
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hnum : 0.0384 ≤ A * (1 / 2 - J / L + W / L ^ 2) := by
    have hb : 0.242 ≤ 1 / 2 - J / L + W / L ^ 2 := by linarith only [hJL, hWL]
    exact (by norm_num : (0.0384 : ℝ) ≤ 0.1591 * 0.242).trans
      (mul_le_mul hAl hb (by norm_num) (by linarith))
  have hTbig : T0 ≤ T := by linarith [show T0 = 1132491 from rfl]
  have hcoef : 0.0384 * L ^ 2 ≤ zeroS1 T := by
    have hR0 : 0 ≤ 2 * countRemainder T0 / T0 := by
      have := countRemainder_pos (by norm_num : 1132491 ≤ T0)
      positivity
    have heq : zeroS1 T = A * (L ^ 2 / 2 - J * L + W) + 2 * countRemainder T0 / T0 := by
      rw [zeroS1_integral hTbig, integral_log_reciprocal hπ (by norm_num [T0]) hTbig,
        Real.log_div hT0.ne' hπ.ne', Real.log_div (by norm_num [T0]) hπ.ne']
      dsimp only [A, L, P, J, W]
      ring
    have heq' : A * (1 / 2 - J / L + W / L ^ 2) * L ^ 2 = A * (L ^ 2 / 2 - J * L + W) := by
      field_simp
    have h := mul_le_mul_of_nonneg_right hnum (sq_nonneg L)
    rw [heq'] at h
    rw [heq]
    linarith
  have hden : zeroCount T ≤ (0.16 : ℝ) * T * L := by
    have hcount := (abs_le.mp (hCount T (by linarith))).2
    have hIhi : 1 / (2 * π) ≤ (0.159155 : ℝ) := by
      rw [div_le_iff₀ hπ]
      linarith [Real.pi_gt_d6]
    have hlog : Real.log (T / (2 * π)) ≤ L := by
      rw [Real.log_div hT0.ne' hπ.ne']
      linarith only [hJl, show Real.log (2 * π) = J from rfl, show Real.log T = L from rfl]
    have hlt : Real.log L ≤ L := by linarith [Real.log_le_sub_one_of_pos hL0]
    have hscaled : T / (2 * π) * Real.log (T / (2 * π)) ≤ (0.159155 : ℝ) * T * L := by
      calc
        _ ≤ T / (2 * π) * L := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (1 / (2 * π)) * (T * L) := by ring
        _ ≤ 0.159155 * (T * L) := mul_le_mul_of_nonneg_right hIhi (by positivity)
        _ = _ := by ring
    have hsmall : 0.137 * L + 0.443 * Real.log L + 2.463 ≤ (0.16 - 0.159155) * T * L := by
      have hmul := mul_le_mul_of_nonneg_right (show (3.043 : ℝ) ≤ (0.16 - 0.159155) * T by linarith) hL0.le
      linarith
    unfold countMain countRemainder at hcount
    change zeroCount T - (T / (2 * π) * Real.log (T / (2 * π)) - T / (2 * π) + 7 / 8) ≤
      0.137 * L + 0.443 * Real.log L + 1.588 at hcount
    linarith [show 0 ≤ T / (2 * π) by positivity]
  calc
    0.24 * (Real.log T / T) * zeroCount T ≤ 0.24 * (L / T) * (0.16 * T * L) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    _ = 0.0384 * L ^ 2 := by field_simp; ring
    _ ≤ zeroS1 T := hcoef

/-- P0059 page 6 display 2.32 and page 11 Theorem 3.2 part b.
The numerical Rosser inequality at T0 admits both neighboring integer counts. -/
theorem rosser_scalar_allows_neighbor_counts_at_T0 :
    |2001051 - countMain 1132491| ≤ countRemainder 1132491 ∧
      |2001053 - countMain 1132491| ≤ countRemainder 1132491 := by
  let T : ℝ := 1132491
  have hT : 0 < T := by norm_num [T]
  have hπ : 0 < 2 * π := by positivity
  obtain ⟨hTl, hTu⟩ := log_enclosure_of_scale (x := T) (k := 20) (l := 13.9399300) (u := 13.9399304)
    (by norm_num [T]) (by norm_num [T]) (by norm_num [T, Finset.sum_range_succ])
    (by norm_num [T, Finset.sum_range_succ])
  have hJl : 1.83787701 ≤ Real.log (2 * π) := by
    have h := (log_enclosure_of_scale (x := 6.28318530717958647692) (k := 3)
      (l := 1.83787701) (u := 1.83787712) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])).1
    exact h.trans (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_d20]))
  have hJu : Real.log (2 * π) ≤ 1.83787712 := by
    have h := (log_enclosure_of_scale (x := 6.28318530717958647694) (k := 3)
      (l := 1.83787701) (u := 1.83787712) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])).2
    exact (Real.log_le_log hπ (by linarith [Real.pi_lt_d20])).trans h
  have hRatioLo : 12.1020528 ≤ Real.log (T / (2 * π)) := by
    rw [Real.log_div hT.ne' hπ.ne']
    linarith only [hTl, hJu]
  have hRatioHi : Real.log (T / (2 * π)) ≤ 12.1020534 := by
    rw [Real.log_div hT.ne' hπ.ne']
    linarith only [hTu, hJl]
  have hxLo : T / (2 * 3.14159265358979323847) ≤ T / (2 * π) :=
    div_le_div_of_nonneg_left hT.le hπ (by linarith [Real.pi_lt_d20])
  have hxHi : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left hT.le (by norm_num) (by linarith [Real.pi_gt_d20])
  have hmain : 2001051 ≤ countMain T ∧ countMain T ≤ 2001053 := by
    have hl := mul_le_mul hxLo (sub_le_sub_right hRatioLo 1) (by norm_num) (by positivity)
    have hu := mul_le_mul hxHi (sub_le_sub_right hRatioHi 1) (by linarith) (by positivity)
    unfold countMain
    norm_num [T] at hl hu ⊢
    constructor <;> linarith only [hl, hu]
  have hloglog : 2 ≤ Real.log (Real.log T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have he : Real.exp (2 : ℝ) ≤ 2.72 ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    linarith
  have hR : 4 ≤ countRemainder T := by
    unfold countRemainder
    linarith only [hTl, hloglog]
  change |2001051 - countMain T| ≤ countRemainder T ∧ |2001053 - countMain T| ≤ countRemainder T
  exact ⟨abs_le.mpr ⟨by linarith [hmain.2], by linarith [hmain.1]⟩,
    abs_le.mpr ⟨by linarith [hmain.2], by linarith [hmain.1]⟩⟩

end LeanLab.KadiriLumley2014.Task807
