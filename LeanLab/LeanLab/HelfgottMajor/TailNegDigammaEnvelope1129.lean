import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_main_term_envelope

/-!
Burst fable-20261129, session S3, step digamma. Proof of the range LEAF
`Decomp457b.tail_neg_digamma_main_term_envelope_high`, the envelope of P0014, Helfgott,
Major arcs for Goldbach's problem, arXiv 1305.2897, page 34 display 4.10, on `3 ≤ |t|`.

Method: real and imaginary parts of the Stirling main term at `w = 5/2 + it` minus the three
recurrence terms are computed exactly. The real part lies between `0` and `log |w|`, and
`log |w| ≤ log |t| + δ`. The imaginary part is `arg w` plus `t` times a positive rational
function that decreases in `|t|`. On `3 ≤ |t| ≤ 9/2` one uses
`|arg w| ≤ arctan (9/5) = π/4 + arctan (2/7) ≤ π/4 + 2/7`; on `9/2 ≤ |t|` one uses
`|arg w| ≤ π/2`. No new definition, no open step. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129
open Complex

/-- Inverse of `c + it` in cartesian form, used for the terms of P0014 display 4.10. -/
theorem inv_form (c : ℂ) (a t : ℝ) (hc : c = (a : ℂ)) (h : 0 < a ^ 2 + t ^ 2) :
    (c + t * I)⁻¹ =
      ((a * (a ^ 2 + t ^ 2)⁻¹ : ℝ) : ℂ) + ((-t * (a ^ 2 + t ^ 2)⁻¹ : ℝ) : ℂ) * I := by
  subst hc
  apply inv_eq_of_mul_eq_one_right
  have h' := h.ne'
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im] <;> field_simp <;> ring

/-- Real part of the main term of P0014 display 4.10 in cartesian coordinates. -/
theorem re_form (z : ℂ) (p q p1 q1 p2 q2 p3 q3 : ℝ) :
    (z - (1 / 2) * ((p : ℂ) + q * I) - (1 / 12) * ((p : ℂ) + q * I) ^ 2 -
        (((p1 : ℂ) + q1 * I) + ((p2 : ℂ) + q2 * I) + ((p3 : ℂ) + q3 * I))).re =
      z.re - p / 2 - (p ^ 2 - q ^ 2) / 12 - (p1 + p2 + p3) := by
  simp [pow_two]; ring

/-- Imaginary part of the main term of P0014 display 4.10 in cartesian coordinates. -/
theorem im_form (z : ℂ) (p q p1 q1 p2 q2 p3 q3 : ℝ) :
    (z - (1 / 2) * ((p : ℂ) + q * I) - (1 / 12) * ((p : ℂ) + q * I) ^ 2 -
        (((p1 : ℂ) + q1 * I) + ((p2 : ℂ) + q2 * I) + ((p3 : ℂ) + q3 * I))).im =
      z.im - q / 2 - (2 * p * q) / 12 - (q1 + q2 + q3) := by
  simp [pow_two]; ring

/-- Structure of the main term of P0014 display 4.10 for `3 ≤ |t|`: the real part lies in
`[0, log |w|]` and the imaginary part is `arg w` plus an explicit decreasing correction. -/
theorem struct (t : ℝ) (h3 : 3 ≤ |t|) (E : ℂ)
    (hE : E = Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)) :
    0 ≤ E.re ∧ E.re ≤ Real.log ‖(5 / 2 : ℂ) + t * I‖ ∧
      |E.im| ≤ |arg ((5 / 2 : ℂ) + t * I)| +
        (|t| * (|t| ^ 2 + 25 / 4)⁻¹ / 2 + 5 / 12 * (|t| * (|t| ^ 2 + 25 / 4)⁻¹) *
            (|t| ^ 2 + 25 / 4)⁻¹ + 2 * (|t| * (|t| ^ 2 + 1 / 4)⁻¹) +
          |t| * (|t| ^ 2 + 9 / 4)⁻¹) := by
  have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have ha9 : 9 ≤ |t| ^ 2 := by nlinarith
  have i0 := inv_form (5 / 2) (5 / 2) t (by norm_num) (by nlinarith [sq_nonneg t])
  have i1 := inv_form (-1 / 2) (-1 / 2) t (by norm_num) (by nlinarith [sq_nonneg t])
  have i2 := inv_form (1 / 2) (1 / 2) t (by norm_num) (by nlinarith [sq_nonneg t])
  have i3 := inv_form (3 / 2) (3 / 2) t (by norm_num) (by nlinarith [sq_nonneg t])
  rw [show ((5 / 2 : ℝ)) ^ 2 + t ^ 2 = |t| ^ 2 + 25 / 4 by rw [sq_abs]; ring] at i0
  rw [show ((-1 / 2 : ℝ)) ^ 2 + t ^ 2 = |t| ^ 2 + 1 / 4 by rw [sq_abs]; ring] at i1
  rw [show ((1 / 2 : ℝ)) ^ 2 + t ^ 2 = |t| ^ 2 + 1 / 4 by rw [sq_abs]; ring] at i2
  rw [show ((3 / 2 : ℝ)) ^ 2 + t ^ 2 = |t| ^ 2 + 9 / 4 by rw [sq_abs]; ring] at i3
  have hE' : E = Complex.log ((5 / 2 : ℂ) + t * I) - (1 / 2) * ((5 / 2 : ℂ) + t * I)⁻¹ -
          (1 / 12) * (((5 / 2 : ℂ) + t * I)⁻¹) ^ 2 -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹) := by
    rw [hE, one_div, one_div, mul_inv, mul_inv, inv_pow]; ring
  have hre := congrArg Complex.re hE'
  have him := congrArg Complex.im hE'
  rw [i0, i1, i2, i3, re_form, Complex.log_re] at hre
  rw [i0, i1, i2, i3, im_form, Complex.log_im] at him
  set di := (|t| ^ 2 + 25 / 4)⁻¹ with hdi
  set ei := (|t| ^ 2 + 1 / 4)⁻¹ with hei
  set fi := (|t| ^ 2 + 9 / 4)⁻¹ with hfi
  have hdp : 0 < di := by positivity
  have hep : 0 < ei := by positivity
  have hfp : 0 < fi := by positivity
  have hd1 : di * (|t| ^ 2 + 25 / 4) = 1 := inv_mul_cancel₀ (by positivity)
  have hf1 : fi * (|t| ^ 2 + 9 / 4) = 1 := inv_mul_cancel₀ (by positivity)
  have hd9 : di ≤ 1 / 9 := by nlinarith
  have hf9 : fi ≤ 1 / 9 := by nlinarith
  have hdd : di ^ 2 ≤ 1 / 81 := by nlinarith
  have hx1 : |t| ^ 2 * di ≤ 1 := by nlinarith
  have hq : (-t * di) ^ 2 ≤ di := by
    rw [show (-t * di) ^ 2 = t ^ 2 * di * di by ring, ht2]
    exact mul_le_of_le_one_left hdp.le hx1
  have hq0 : 0 ≤ (-t * di) ^ 2 := sq_nonneg _
  have hp0 : 0 ≤ (5 / 2 * di) ^ 2 := sq_nonneg _
  have hpp : (5 / 2 * di) ^ 2 = 25 / 4 * di ^ 2 := by ring
  have hwim : |t| ≤ ‖(5 / 2 : ℂ) + t * I‖ := by
    simpa using Complex.abs_im_le_norm ((5 / 2 : ℂ) + t * I)
  have hlog1 : 1 ≤ Real.log ‖(5 / 2 : ℂ) + t * I‖ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hre]; linarith
  · rw [hre]; linarith
  · have him' : E.im = arg ((5 / 2 : ℂ) + t * I) +
        t * (di / 2 + 5 / 12 * di * di + 2 * ei + fi) := by rw [him]; ring
    have hP : 0 < di / 2 + 5 / 12 * di * di + 2 * ei + fi := by positivity
    rw [him']
    calc |arg ((5 / 2 : ℂ) + t * I) + t * (di / 2 + 5 / 12 * di * di + 2 * ei + fi)|
        ≤ |arg ((5 / 2 : ℂ) + t * I)| + |t * (di / 2 + 5 / 12 * di * di + 2 * ei + fi)| :=
          abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_pos hP]; ring

/-- `log |5/2 + it| ≤ log |t| + δ` once `25/4 ≤ 2 δ s^2` and `s ≤ |t|`; the comparison of
`log |w|` with `log |t|` behind P0014 display 4.10. -/
theorem log_norm_le (t s δ : ℝ) (hs : 0 < s) (hst : s ≤ |t|) (hδ : 0 ≤ δ)
    (h : 25 / 4 ≤ 2 * δ * s ^ 2) :
    Real.log ‖(5 / 2 : ℂ) + t * I‖ ≤ Real.log |t| + δ := by
  have ha : 0 < |t| := by linarith
  have hw2 : ‖(5 / 2 : ℂ) + t * I‖ ^ 2 = 25 / 4 + |t| ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq_abs]; simp; ring
  have hwim : |t| ≤ ‖(5 / 2 : ℂ) + t * I‖ := by
    simpa using Complex.abs_im_le_norm ((5 / 2 : ℂ) + t * I)
  have hs2 : s ^ 2 ≤ |t| ^ 2 := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hs2 (by linarith : (0 : ℝ) ≤ 2 * δ)
  have hwle : ‖(5 / 2 : ℂ) + t * I‖ ≤ |t| * (1 + δ) :=
    (abs_le_of_sq_le_sq' (by
      rw [hw2]; nlinarith [mul_nonneg (sq_nonneg δ) (sq_nonneg |t|)])
      (by nlinarith)).2
  calc Real.log ‖(5 / 2 : ℂ) + t * I‖ ≤ Real.log (|t| * (1 + δ)) :=
        Real.log_le_log (by linarith) hwle
    _ = Real.log |t| + Real.log (1 + δ) := Real.log_mul ha.ne' (by linarith)
    _ ≤ Real.log |t| + δ := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ by linarith)
        linarith

/-- `|arg (5/2 + it)| < π/2`, the crude argument bound for P0014 display 4.10. -/
theorem abs_arg_lt (t : ℝ) : |arg ((5 / 2 : ℂ) + t * I)| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp))

/-- `|arg (5/2 + it)| ≤ π/4 + 2/7` for `|t| ≤ 9/2`, from `arctan (9/5) = π/4 + arctan (2/7)`;
the argument bound for P0014 display 4.10 near height three. -/
theorem abs_arg_le_mid (t : ℝ) (h : |t| ≤ 9 / 2) :
    |arg ((5 / 2 : ℂ) + t * I)| ≤ Real.pi / 4 + 2 / 7 := by
  have hlt := abs_lt.mp (abs_arg_lt t)
  have harg : arg ((5 / 2 : ℂ) + t * I) = Real.arctan (t / (5 / 2)) := by
    have := Real.arctan_tan hlt.1 hlt.2
    rw [Complex.tan_arg] at this
    rw [← this]
    congr 1
    simp
  have h95 : Real.arctan (9 / 5) = Real.pi / 4 + Real.arctan (2 / 7) := by
    rw [← Real.arctan_one, Real.arctan_add (by norm_num)]
    congr 1
    norm_num
  have h27 : Real.arctan (2 / 7) ≤ 2 / 7 := Real.arctan_le_self (by norm_num)
  have ht := abs_le.mp h
  have hup : Real.arctan (t / (5 / 2)) ≤ Real.arctan (9 / 5) :=
    Real.arctan_strictMono.monotone (by rw [div_le_iff₀ (by norm_num)]; linarith)
  have hlo : Real.arctan (-(9 / 5)) ≤ Real.arctan (t / (5 / 2)) :=
    Real.arctan_strictMono.monotone (by rw [le_div_iff₀ (by norm_num)]; linarith)
  rw [Real.arctan_neg] at hlo
  rw [harg, abs_le]
  constructor <;> linarith

/-- `a / (a^2 + c)` decreases for `a ≥ s` when `c ≤ s^2`; used on the recurrence terms of
P0014 display 4.10. -/
theorem mono_term (a s c : ℝ) (hs : 0 < s) (hsa : s ≤ a) (hc : 0 ≤ c) (hcs : c ≤ s ^ 2) :
    a * (a ^ 2 + c)⁻¹ ≤ s / (s ^ 2 + c) := by
  have ha2 := pow_pos (lt_of_lt_of_le hs hsa) 2
  have hs2 := pow_pos hs 2
  rw [← div_eq_mul_inv, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hsa) (show 0 ≤ s * a - c by nlinarith)]

/-- Final comparison for P0014 display 4.10: from bounds on real and imaginary parts to the
bound `log |t| + 3/2` on the norm plus the budget `2/9375`. -/
theorem fin (n r i L δ B L0 : ℝ) (hn : n ^ 2 = r ^ 2 + i ^ 2) (hr0 : 0 ≤ r)
    (hr : r ≤ L + δ) (hi : |i| ≤ B) (hL : L0 ≤ L) (hL0 : 0 ≤ L0) (_hδ : 0 ≤ δ)
    (hδ' : δ ≤ 3 / 2 - 2 / 9375)
    (hnum : B ^ 2 ≤ (3 / 2 - 2 / 9375 - δ) * (2 * L0 + (3 / 2 - 2 / 9375) + δ)) :
    n + 2 / 9375 ≤ L + 3 / 2 := by
  have h1 : r ^ 2 ≤ (L + δ) ^ 2 := by nlinarith
  have h2 : i ^ 2 ≤ B ^ 2 := sq_le_sq' (neg_le_of_abs_le hi) (le_of_abs_le hi)
  have hm := mul_le_mul_of_nonneg_left
    (show 2 * L0 + (3 / 2 - 2 / 9375) + δ ≤ 2 * L + (3 / 2 - 2 / 9375) + δ by linarith)
    (show (0 : ℝ) ≤ 3 / 2 - 2 / 9375 - δ by linarith)
  have h3 : n ^ 2 ≤ (L + (3 / 2 - 2 / 9375)) ^ 2 := by nlinarith
  have := (abs_le_of_sq_le_sq' h3 (by linarith)).2
  linarith

/-- Twin of the LEAF `Decomp457b.tail_neg_digamma_main_term_envelope_high`: the envelope of
P0014 page 34 display 4.10 on the unbounded range `3 ≤ |t|`. -/
theorem tail_neg_digamma_main_term_envelope_high (t : ℝ) (h3 : 3 ≤ |t|) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log |t| + 3 / 2 := by
  obtain ⟨hr0, hr, hi⟩ := struct t h3 _ rfl
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hpi := Real.pi_lt_d4
  rcases le_total |t| (9 / 2) with h | h
  · have hl := log_norm_le t 3 (25 / 72) (by norm_num) h3 (by norm_num) (by norm_num)
    have ha := abs_arg_le_mid t h
    have m1 := (mono_term |t| 3 (25 / 4) (by norm_num) h3 (by norm_num) (by norm_num)).trans
      (show (3 : ℝ) / (3 ^ 2 + 25 / 4) ≤ 12 / 61 by norm_num)
    have m2 := (mono_term |t| 3 (1 / 4) (by norm_num) h3 (by norm_num) (by norm_num)).trans
      (show (3 : ℝ) / (3 ^ 2 + 1 / 4) ≤ 12 / 37 by norm_num)
    have m3 := (mono_term |t| 3 (9 / 4) (by norm_num) h3 (by norm_num) (by norm_num)).trans
      (show (3 : ℝ) / (3 ^ 2 + 9 / 4) ≤ 4 / 15 by norm_num)
    have hd : (|t| ^ 2 + 25 / 4)⁻¹ ≤ 4 / 61 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    have m4 : |t| * (|t| ^ 2 + 25 / 4)⁻¹ * (|t| ^ 2 + 25 / 4)⁻¹ ≤ 12 / 61 * (4 / 61) :=
      mul_le_mul m1 hd (by positivity) (by norm_num)
    have hlog3 : (1 : ℝ) ≤ Real.log |t| := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    refine fin _ _ _ _ (25 / 72)
      (3.1416 / 4 + 2 / 7 + (6 / 61 + 5 / 12 * (12 / 61 * (4 / 61)) + 24 / 37 + 4 / 15)) 1
      (hn _) hr0 (hr.trans hl) (hi.trans (by linarith)) hlog3 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have h92 : (0 : ℝ) < 9 / 2 := by norm_num
    have hl := log_norm_le t (9 / 2) (25 / 162) h92 h (by norm_num) (by norm_num)
    have ha := abs_arg_lt t
    have m1 := (mono_term |t| (9 / 2) (25 / 4) h92 h (by norm_num) (by norm_num)).trans
      (show (9 / 2 : ℝ) / ((9 / 2) ^ 2 + 25 / 4) ≤ 9 / 53 by norm_num)
    have m2 := (mono_term |t| (9 / 2) (1 / 4) h92 h (by norm_num) (by norm_num)).trans
      (show (9 / 2 : ℝ) / ((9 / 2) ^ 2 + 1 / 4) ≤ 9 / 41 by norm_num)
    have m3 := (mono_term |t| (9 / 2) (9 / 4) h92 h (by norm_num) (by norm_num)).trans
      (show (9 / 2 : ℝ) / ((9 / 2) ^ 2 + 9 / 4) ≤ 1 / 5 by norm_num)
    have hd : (|t| ^ 2 + 25 / 4)⁻¹ ≤ 2 / 53 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    have m4 : |t| * (|t| ^ 2 + 25 / 4)⁻¹ * (|t| ^ 2 + 25 / 4)⁻¹ ≤ 9 / 53 * (2 / 53) :=
      mul_le_mul m1 hd (by positivity) (by norm_num)
    have hlog4 : (2 * 0.6931471803 : ℝ) ≤ Real.log |t| := by
      have h2 := Real.log_two_gt_d9
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ |t| by linarith)
      linarith
    refine fin _ _ _ _ (25 / 162)
      (3.1416 / 2 + (9 / 106 + 5 / 12 * (9 / 53 * (2 / 53)) + 18 / 41 + 1 / 5))
      (2 * 0.6931471803)
      (hn _) hr0 (hr.trans hl) (hi.trans (by linarith)) hlog4 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

example : type_of% @tail_neg_digamma_main_term_envelope_high =
    type_of% @Decomp457b.tail_neg_digamma_main_term_envelope_high := rfl

end LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129

#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.inv_form
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.re_form
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.im_form
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.struct
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.log_norm_le
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.abs_arg_lt
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.abs_arg_le_mid
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.mono_term
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.fin
#print axioms LeanLab.HelfgottMajor.TailNegDigammaEnvelope1129.tail_neg_digamma_main_term_envelope_high
