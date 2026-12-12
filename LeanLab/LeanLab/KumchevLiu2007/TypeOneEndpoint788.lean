/-
P0088 page 10 Lemma 3.1 and Liu and Zhan 1997 page 383 display 16.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_type_one_window_lower

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The endpoint of P0088 page 10 Lemma 3.1 admits arbitrarily large base points.
With the numerator one, the ceiling of the logarithmic cutoff gives a valid
denominator and the logarithmic saving can exceed any fixed constant. -/
theorem type_one_endpoint_parameters (A B C x0 : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∃ (x : ℝ) (q : ℕ), x0 ≤ x ∧ 100 ≤ x ∧ 0 < q ∧
      6 * C < Real.log x ^ A ∧ Real.log x ^ B ≤ (q : ℝ) ∧
      (q : ℝ) ≤ Real.sqrt x / Real.log x ^ B ∧
      1 ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
  have hlog := (tendsto_rpow_atTop hA).comp Real.tendsto_log_atTop
  have hsmall := (isLittleO_log_rpow_rpow_atTop (2 * B)
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1 / 2)
  have hparams : ∀ᶠ x : ℝ in atTop,
      x0 ≤ x ∧ 100 ≤ x ∧ 1 ≤ Real.log x ∧ 6 * C < Real.log x ^ A ∧
        ‖Real.log x ^ (2 * B)‖ ≤ (1 / 2 : ℝ) * ‖x ^ (1 / 4 : ℝ)‖ := by
    filter_upwards [eventually_ge_atTop x0, eventually_ge_atTop (100 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hlog.eventually_gt_atTop (6 * C),
      hsmall] with x hx0 hx hL hsave h using ⟨hx0, hx, hL, hsave, h⟩
  obtain ⟨x, hx0, hx, hL, hsave, h⟩ := hparams.exists
  let P := Real.log x ^ B
  let q := ⌈P⌉₊
  have hxpos : 0 < x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hL hB.le
  have hPpos : 0 < P := by linarith
  have hqP : P ≤ (q : ℝ) := Nat.le_ceil P
  have hqP' : (q : ℝ) < P + 1 := Nat.ceil_lt_add_one hPpos.le
  have hq : (0 : ℝ) < q := hPpos.trans_le hqP
  have hPP : Real.log x ^ (2 * B) = P * P := by
    rw [two_mul, Real.rpow_add hLpos]
  have hquarter : x ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hPP, Real.norm_eq_abs, abs_of_pos (mul_pos hPpos hPpos),
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hxpos _)] at h
  refine ⟨x, q, hx0, hx, by exact_mod_cast hq, hsave, hqP, ?_, ?_⟩
  · rw [le_div_iff₀ hPpos]
    have := mul_le_mul_of_nonneg_right hqP'.le hPpos.le
    nlinarith only [this, h, hquarter, mul_le_mul_of_nonneg_right hP hPpos.le]
  · rw [le_div_iff₀ hPpos, one_mul]
    nlinarith only [h, mul_le_mul_of_nonneg_right hP hPpos.le]

/-- The full range printed in P0088 page 10 Lemma 3.1 is false for unit
coefficients. At window length equal to the square root of the base point,
each short window holds at most one square and the mean square is at least
one sixth of the base point. This is the negation of the sealed statement. -/
theorem not_upper_half_type_one (A : ℝ) (hA : 0 < A) :
    ¬ (∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
              w d) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A) := by
  rintro ⟨B, hB, h⟩
  obtain ⟨C, x0, hC, _, hbound⟩ := h B le_rfl
  obtain ⟨x, q, hx0, hx, hq, hsave, hqlo, hqhi, hM⟩ :=
    type_one_endpoint_parameters A B C x0 hA hB
  have hxpos : 0 < x := by linarith
  have hsqrt : Real.sqrt x ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hα : |(1 : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    simp only [Int.cast_one, sub_self, abs_zero]
    positivity
  have hmain := hbound x (Real.sqrt x) hx0 le_rfl hsqrt (1 / (q : ℝ)) q 1
    isCoprime_one_left hqlo hqhi hα (fun _ => 1) (by simp) 1 le_rfl hM
  have hcomb := (type_one_window_lower x hx (1 / (q : ℝ))).trans hmain
  rw [Real.sq_sqrt hxpos.le, le_div_iff₀ (by linarith : 0 < Real.log x ^ A)] at hcomb
  nlinarith only [hcomb, mul_pos hxpos (sub_pos.mpr hsave)]

end LeanLab.KumchevLiu2007.BlockSplit628
