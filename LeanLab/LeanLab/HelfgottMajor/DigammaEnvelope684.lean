import Mathlib
import LeanLab.HelfgottMajor.BookL1614

/-!
Explicit control of the Stirling main term above height three.
Derived support for P0014 page 34 display 4.10 and the lab Binet remainder route.
The bound separates real and imaginary parts and uses rational margins.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DigammaEnvelope684
open Real Complex Set
/-- The cubic Taylor lower bound for arctangent on the nonnegative half line.
Derived support for the argument bound in the P0014 page 34 Binet route. -/
lemma arctan_cubic_lower (x : ℝ) (hx : 0 ≤ x) : x - x ^ 3 / 3 ≤ Real.arctan x := by
  exact BookL1614.arctan_ge_sub_cube hx

/-- The argument on the line of real part five halves equals the corresponding arctangent.
Mathlib supplies the argument range and the tangent identity for this bridge. -/
lemma arg_on_line (t : ℝ) :
    Complex.arg ((5 / 2 : ℂ) + t * I) = Real.arctan (2 * t / 5) := by
  have hr : (0 : ℝ) < ((5 / 2 : ℂ) + t * I).re := by norm_num
  have hl := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hr)
  have hu := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have h := Real.arctan_tan hl hu
  rw [Complex.tan_arg] at h
  norm_num at h
  convert h.symm using 1 <;> congr 1 <;> ring
/-- A cubic arctangent estimate bounds the argument on the positive half of the line.
Derived support for the P0014 page 34 digamma envelope. -/
lemma arg_upper (t : ℝ) (ht : 0 < t) :
    Complex.arg ((5 / 2 : ℂ) + t * I) ≤
      Real.pi / 2 - 5 / (2 * t) + 125 / (24 * t ^ 3) := by
  rw [arg_on_line]
  have h := arctan_cubic_lower (5 / (2 * t)) (by positivity)
  have hinv := Real.arctan_inv_of_pos (by positivity : (0 : ℝ) < 2 * t / 5)
  have he : (2 * t / 5)⁻¹ = 5 / (2 * t) := by field_simp
  rw [he] at hinv
  have hc : (5 / (2 * t)) ^ 3 / 3 = 125 / (24 * t ^ 3) := by ring
  rw [hc] at h
  linarith
/-- Exact real and imaginary components of the Stirling main term after recurrence.
Derived algebraic support for P0014 page 34 display 4.10. -/
lemma main_term_parts (t : ℝ) :
    let w : ℂ := (5 / 2 : ℂ) + t * I
    let A : ℂ := Complex.log w - 1 / (2 * w) - 1 / (12 * w ^ 2) -
      (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)
    A.re = Real.log ‖w‖ - 5 / (4 * (t ^ 2 + 25 / 4)) +
      (t ^ 2 - 25 / 4) / (12 * (t ^ 2 + 25 / 4) ^ 2) - 3 / (2 * (t ^ 2 + 9 / 4)) ∧
    A.im = Complex.arg w + t / (2 * (t ^ 2 + 25 / 4)) +
      5 * t / (12 * (t ^ 2 + 25 / 4) ^ 2) +
      2 * t / (t ^ 2 + 1 / 4) + t / (t ^ 2 + 9 / 4) := by
  dsimp only
  constructor
  all_goals
    simp only [Complex.sub_re, Complex.sub_im, Complex.log_re, Complex.log_im,
      Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.normSq_apply, pow_two,
      Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im]
    norm_num
    ring_nf
    field_simp (disch := positivity)
    <;> ring

/-- The logarithmic radial correction on the line of real part five halves.
Derived support for the P0014 page 34 digamma envelope. -/
lemma log_norm_bounds (t : ℝ) (ht : 3 ≤ t) :
    Real.log t ≤ Real.log ‖(5 / 2 : ℂ) + t * I‖ ∧
    Real.log ‖(5 / 2 : ℂ) + t * I‖ ≤ Real.log t + 25 / (8 * t ^ 2) := by
  let w : ℂ := (5 / 2 : ℂ) + t * I
  have ht0 : 0 < t := by linarith
  have hn : ‖w‖ ^ 2 = t ^ 2 + 25 / 4 := by
    rw [Complex.sq_norm]
    norm_num [w, Complex.normSq]
    <;> ring
  have hnt : t ≤ ‖w‖ := by nlinarith [norm_nonneg w]
  have hn0 : 0 < ‖w‖ := lt_of_lt_of_le ht0 hnt
  constructor
  · exact Real.log_le_log ht0 hnt
  have hh := Real.log_le_sub_one_of_pos (div_pos hn0 ht0)
  rw [Real.log_div hn0.ne' ht0.ne'] at hh
  have hu : ‖w‖ / t - 1 ≤ 25 / (8 * t ^ 2) := by
    rw [div_sub_one ht0.ne', div_le_div_iff₀ ht0 (by positivity)]
    have hc : (‖w‖ - t) * (8 * t) ≤ 25 := by
      nlinarith [sq_nonneg (‖w‖ - t)]
    have hm := mul_le_mul_of_nonneg_right hc ht0.le
    nlinarith only [hm]
  change Real.log ‖w‖ ≤ Real.log t + 25 / (8 * t ^ 2)
  linarith only [hh, hu]

/-- The Stirling main term with its remainder budget satisfies the desired envelope above height three.
Derived support for P0014 page 34 display 4.10. -/
theorem positive_main_term_envelope_high (t : ℝ) (ht : 3 ≤ t) :
    ‖Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2) -
        (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)‖ +
      2 / 9375 ≤ Real.log t + 3 / 2 := by
  let w : ℂ := (5 / 2 : ℂ) + t * I
  let A : ℂ := Complex.log w - 1 / (2 * w) - 1 / (12 * w ^ 2) -
      (((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹)
  let D : ℝ := t ^ 2 + 25 / 4
  let E : ℝ := t ^ 2 + 9 / 4
  let F : ℝ := t ^ 2 + 1 / 4
  let r : ℝ := 1 / t ^ 2
  have ht0 : 0 < t := by linarith
  have ht2 : (9 : ℝ) ≤ t ^ 2 := by nlinarith
  have hD : t ^ 2 ≤ D := by dsimp [D]; linarith
  have hE : t ^ 2 ≤ E := by dsimp [E]; linarith
  have hF : t ^ 2 ≤ F := by dsimp [F]; linarith
  have hD0 : 0 < D := by dsimp [D]; positivity
  have hE0 : 0 < E := by dsimp [E]; positivity
  have hF0 : 0 < F := by dsimp [F]; positivity
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr9 : r ≤ 1 / 9 := one_div_le_one_div_of_le (by norm_num) ht2
  have hlog : (109 / 100 : ℝ) ≤ Real.log t := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 3) ht
    linarith [Real.log_three_gt_d9]
  obtain ⟨hloglo, hlogup⟩ := log_norm_bounds t ht
  have hlogup' : Real.log ‖w‖ ≤ Real.log t + (25 / 8) * r := by
    convert hlogup using 1 <;> dsimp [w, r] <;> ring
  obtain ⟨hRe, hIm⟩ := main_term_parts t
  change A.re = Real.log ‖w‖ - 5 / (4 * D) +
    (t ^ 2 - 25 / 4) / (12 * D ^ 2) - 3 / (2 * E) at hRe
  change A.im = Complex.arg w + t / (2 * D) +
    5 * t / (12 * D ^ 2) + 2 * t / F + t / E at hIm
  have hd : 0 ≤ 5 / (4 * D) ∧ 5 / (4 * D) ≤ (5 / 4) * r := by
    constructor
    · positivity
    · have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5)
        (by positivity : (0 : ℝ) < 4 * t ^ 2) (by linarith : 4 * t ^ 2 ≤ 4 * D)
      convert hh using 1 <;> dsimp [r] <;> ring
  have he : 0 ≤ 3 / (2 * E) ∧ 3 / (2 * E) ≤ (3 / 2) * r := by
    constructor
    · positivity
    · have hh := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 3)
        (by positivity : (0 : ℝ) < 2 * t ^ 2) (by linarith : 2 * t ^ 2 ≤ 2 * E)
      convert hh using 1 <;> dsimp [r] <;> ring
  have hc : |(t ^ 2 - 25 / 4) / (12 * D ^ 2)| ≤ (1 / 12) * r := by
    have habs : |t ^ 2 - 25 / 4| ≤ D := by
      rw [abs_le]
      dsimp [D]
      constructor <;> nlinarith [sq_nonneg t]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 12 * D ^ 2)]
    calc
      _ ≤ D / (12 * D ^ 2) := div_le_div_of_nonneg_right habs (by positivity)
      _ = 1 / (12 * D) := by field_simp
      _ ≤ 1 / (12 * t ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ = _ := by dsimp [r]; ring
  have hclo := (abs_le.mp hc).1
  have hcup := (abs_le.mp hc).2
  have hRlo : 0 ≤ A.re := by
    change Real.log t ≤ Real.log ‖w‖ at hloglo
    linarith only [hRe, hloglo, hlog, hd.2, he.2, hclo, hr9]
  have hRup : A.re ≤ Real.log t + 9 / 25 := by
    linarith only [hRe, hlogup', hd.1, he.1, hcup, hr9]
  have hDsq : t ^ 4 ≤ D ^ 2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg t) hD 2
    simpa only [← pow_mul] using hh
  have hi1 : t / (2 * D) ≤ (1 / 2 : ℝ) / t := by
    calc
      _ ≤ t / (2 * t ^ 2) := div_le_div_of_nonneg_left ht0.le (by positivity) (by linarith)
      _ = _ := by field_simp <;> ring
  have hi2 : 5 * t / (12 * D ^ 2) ≤ (5 / 12 : ℝ) / t ^ 3 := by
    calc
      _ ≤ 5 * t / (12 * t ^ 4) := div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = _ := by field_simp <;> ring
  have hi3 : 2 * t / F ≤ 2 / t := by
    calc
      _ ≤ 2 * t / t ^ 2 := div_le_div_of_nonneg_left (by positivity) (by positivity) hF
      _ = _ := by field_simp <;> ring
  have hi4 : t / E ≤ 1 / t := by
    calc
      _ ≤ t / t ^ 2 := div_le_div_of_nonneg_left ht0.le (by positivity) hE
      _ = _ := by field_simp <;> ring
  have hIlo : 0 ≤ A.im := by
    have harg : 0 ≤ Complex.arg w := Complex.arg_nonneg_iff.mpr (by dsimp [w]; simpa using ht0.le)
    rw [hIm]
    positivity
  have hIup : A.im ≤ 2113 / 1000 := by
    have ha := arg_upper t ht0
    change Complex.arg w ≤ _ at ha
    have hrt : 1 / t ≤ (1 / 3 : ℝ) := one_div_le_one_div_of_le (by norm_num) ht
    have hrt3 : 1 / t ^ 3 ≤ (1 / 27 : ℝ) :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t)])
    have hc1 : 5 / (2 * t) = (5 / 2 : ℝ) * (1 / t) := by ring
    have hc2 : 125 / (24 * t ^ 3) = (125 / 24 : ℝ) * (1 / t ^ 3) := by ring
    have hc3 : (1 / 2 : ℝ) / t = (1 / 2 : ℝ) * (1 / t) := by ring
    have hc4 : (5 / 12 : ℝ) / t ^ 3 = (5 / 12 : ℝ) * (1 / t ^ 3) := by ring
    have hc5 : (2 : ℝ) / t = 2 * (1 / t) := by ring
    rw [hc1, hc2] at ha
    rw [hc3] at hi1
    rw [hc4] at hi2
    rw [hc5] at hi3
    linarith only [hIm, ha, hi1, hi2, hi3, hi4, hrt, hrt3, Real.pi_lt_d4]
  have hnorm : ‖A‖ ≤ Real.log t + 1499 / 1000 := by
    have hs := Complex.sq_norm A
    simp only [Complex.normSq_apply] at hs
    have hRsq := mul_nonneg (sub_nonneg.mpr hRup) (show 0 ≤ Real.log t + 9 / 25 + A.re by linarith)
    have hIsq := mul_nonneg (sub_nonneg.mpr hIup) (show 0 ≤ 2113 / 1000 + A.im by linarith)
    apply (sq_le_sq₀ (norm_nonneg A) (show 0 ≤ Real.log t + 1499 / 1000 by linarith)).mp
    nlinarith only [hs, hRsq, hIsq, hlog]
  change ‖A‖ + 2 / 9375 ≤ Real.log t + 3 / 2
  linarith only [hnorm]

end LeanLab.HelfgottMajor.DigammaEnvelope684
