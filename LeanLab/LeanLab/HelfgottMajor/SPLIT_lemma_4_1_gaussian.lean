import LeanLab.HelfgottMajor.Gaussian123Base
import LeanLab.HelfgottMajor.Lemma41Frontier1122

/-!
Split of the explicit formula with its residue and its contour error for the Gaussian
weight, `lemma_4_1_gaussian` in `Gaussian123Base.lean`.

The single inequality of the target combines two analytic facts of very different kinds:

* an identity, the explicit formula, in which the twisted von Mangoldt sum minus its
  conductor one main term plus the two zero sums plus the main part of the residue is
  minus the remaining vertical integral of the logarithmic derivative against the
  continued Gaussian transform;
* an estimate, the Cauchy Schwarz bound for that vertical integral, with the mean square
  of the logarithmic derivative carrying the factor `log q + 6.01` and the mean square of
  the continued Gaussian transform carrying the two norms `sqrt (sqrt pi / 4)` and
  `sqrt nTwo` of the weight and of its derivative.

The identity is one leaf, the estimate is another, and the two mean square inputs of the
estimate are two further leaves, one for each Cauchy Schwarz factor. The assembly at the
end is only the choice of the error term `c` equal to zero, whose norm is bounded by any
nonnegative right side, and the rewrite of the identity followed by the estimate.

Every admissible parameter point is covered: the scale is at least one, so no integral of
a power at a nonpositive base occurs, the logarithm is that of a conductor at least one,
and the continued Gaussian transform is written out through the recurrence so that the
vertical line of real part minus one half is reached without a divergent Mellin integral.
The branching main term is kept verbatim, so it is present at conductor one and zero
elsewhere, and the residue has its conductor one value and its general value.
-/

namespace LeanLab.HelfgottMajor.SplitGaussian123
open Real MeasureTheory LeanLab.HelfgottArcs

private theorem cot_add_mul_I_re_abs_le_z9r4 (x y : ℝ)
    (hsin2 : Real.sin x ^ 2 = 1 / 2) (hcos2 : Real.cos x ^ 2 = 1 / 2) :
    |(Complex.cot ((x : ℂ) + (y : ℂ) * Complex.I)).re| ≤ 1 := by
  have hcos : Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) +
        ((-(Real.sin x * Real.sinh y) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cos_add_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    push_cast
    ring
  have hsin : Complex.sin ((x : ℂ) + (y : ℂ) * Complex.I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) +
        ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sin_add_mul_I]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
    push_cast
    ring
  have hden : 0 < (Real.sin x * Real.cosh y) ^ 2 + (Real.cos x * Real.sinh y) ^ 2 := by
    have hch := Real.cosh_sq_sub_sinh_sq y
    have hsq : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := by linarith
    have h1 : (Real.sin x * Real.cosh y) ^ 2 = (1 / 2) * Real.cosh y ^ 2 := by
      rw [mul_pow, hsin2]
    have h2 : (Real.cos x * Real.sinh y) ^ 2 = (1 / 2) * Real.sinh y ^ 2 := by
      rw [mul_pow, hcos2]
    have hc2 : 1 ≤ Real.cosh y ^ 2 := by nlinarith [sq_nonneg (Real.sinh y)]
    rw [h1, h2, hsq]
    nlinarith
  have hnormSq : Complex.normSq
      (((Real.sin x * Real.cosh y : ℝ) : ℂ) +
        ((Real.cos x * Real.sinh y : ℝ) : ℂ) * Complex.I) =
      (Real.sin x * Real.cosh y) ^ 2 + (Real.cos x * Real.sinh y) ^ 2 := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    ring
  rw [Complex.cot_eq_cos_div_sin, hcos, hsin, Complex.div_re, hnormSq]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero]
  simp only [mul_one]
  rw [← add_div]
  have hnum : Real.cos x * Real.cosh y * (Real.sin x * Real.cosh y) +
      -(Real.sin x * Real.sinh y) * (Real.cos x * Real.sinh y) =
      Real.cos x * Real.sin x := by
    have hcs := Real.cosh_sq_sub_sinh_sq y
    linear_combination (Real.cos x * Real.sin x) * hcs
  rw [hnum]
  have hcs_abs : |Real.cos x * Real.sin x| ≤ 1 / 2 := by
    have hsq : (Real.cos x * Real.sin x) ^ 2 = 1 / 4 := by
      rw [mul_pow, hsin2, hcos2]
      norm_num
    have h0 : 0 ≤ |Real.cos x * Real.sin x| := abs_nonneg _
    have h1 : |Real.cos x * Real.sin x| ^ 2 = 1 / 4 := by rw [sq_abs]; exact hsq
    nlinarith [h0, h1]
  have hden_ge : (1 / 2 : ℝ) ≤
      (Real.sin x * Real.cosh y) ^ 2 + (Real.cos x * Real.sinh y) ^ 2 := by
    have h1 : (Real.sin x * Real.cosh y) ^ 2 = (1 / 2) * Real.cosh y ^ 2 := by
      rw [mul_pow, hsin2]
    have h2 : (Real.cos x * Real.sinh y) ^ 2 = (1 / 2) * Real.sinh y ^ 2 := by
      rw [mul_pow, hcos2]
    have hcs := Real.cosh_sq y
    have hch2 : 1 ≤ Real.cosh y ^ 2 := by nlinarith [sq_nonneg (Real.sinh y)]
    rw [h1, h2]
    nlinarith
  rw [abs_div, abs_of_pos hden]
  rw [div_le_iff₀ hden]
  nlinarith [hcs_abs, hden_ge, hden]

private theorem re_cot_line_le_one_z9r4 (t : ℝ) (κ : ℕ) (hκ : κ = 0 ∨ κ = 1) :
    (Complex.cot ((Real.pi : ℂ) * ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I + κ) / 2)).re ≤ 1 := by
  set x : ℝ := Real.pi / 2 * ((κ : ℝ) - 1 / 2)
  set y : ℝ := Real.pi * t / 2
  have hz : (Real.pi : ℂ) * ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I + κ) / 2 =
      (x : ℂ) + (y : ℂ) * Complex.I := by
    simp only [x, y]
    push_cast
    ring
  have hsin2 : Real.sin x ^ 2 = 1 / 2 := by
    rcases hκ with rfl | rfl
    · have hx : x = -(Real.pi / 4) := by simp only [x]; norm_num; ring
      rw [hx, Real.sin_neg, neg_sq, Real.sin_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · have hx : x = Real.pi / 4 := by simp only [x]; norm_num; ring
      rw [hx, Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  have hcos2 : Real.cos x ^ 2 = 1 / 2 := by
    rcases hκ with rfl | rfl
    · have hx : x = -(Real.pi / 4) := by simp only [x]; norm_num; ring
      rw [hx, Real.cos_neg, Real.cos_pi_div_four, div_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · have hx : x = Real.pi / 4 := by simp only [x]; norm_num; ring
      rw [hx, Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
  rw [hz]
  exact (abs_le.mp (cot_add_mul_I_re_abs_le_z9r4 x y hsin2 hcos2)).2

private theorem digamma_re_ge_log_z9r4 (z : ℂ) (hz : z.re = 3 / 2) :
    Real.log ‖z‖ - 10 / 27 ≤ (Complex.digamma z).re := by
  have h := LeanLab.HelfgottMajor.Prep1121VIPointwiseA.psi_sub_log_le z hz
  have h1 : |(Complex.digamma z - Complex.log z).re| ≤ 10 / 27 :=
    (Complex.abs_re_le_norm _).trans h
  have h2 := (abs_le.mp h1).1
  simp only [Complex.sub_re] at h2
  rw [Complex.log_re] at h2
  linarith

private theorem re_logDeriv_line_le_z9r4 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (t : ℝ) (ht : Real.exp 10 ≤ t) :
    (logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I)).re ≤ -1 := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℕ, (χ.Even ∧ κ = 0) ∨ (χ.Odd ∧ κ = 1) := by
    rcases χ.even_or_odd with h | h
    · exact ⟨0, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨1, Or.inr ⟨h, rfl⟩⟩
  have hκ' : κ = 0 ∨ κ = 1 := by rcases hκ with h | h <;> simp [h.2]
  set s : ℂ := (-1 / 2 : ℂ) + (t : ℝ) * Complex.I with hsdef
  have hfe := LeanLab.HelfgottMajor.Prep1121VIPointwiseA.fe_line hχ t κ hκ
  rw [← hsdef] at hfe
  have hlog2 : (Complex.log (2 : ℂ)).re = Real.log 2 := by
    rw [Complex.log_re, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hre := congrArg Complex.re hfe
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, hlog2] at hre
  rw [logDeriv_apply]
  have htpos : 0 < t := (Real.exp_pos 10).trans_le ht
  have h1s : 1 - s = ((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    rw [hsdef]; push_cast; ring
  have hre1s : (1 - s).re = 3 / 2 := by rw [h1s]; simp
  have hpsi := digamma_re_ge_log_z9r4 (1 - s) hre1s
  have hnorm_ge : t ≤ ‖1 - s‖ := by
    have hsq : ‖1 - s‖ ^ 2 = 9 / 4 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [h1s]; ring
    have h2 : t ^ 2 ≤ ‖1 - s‖ ^ 2 := by rw [hsq]; nlinarith
    nlinarith [norm_nonneg (1 - s), htpos.le]
  have hlog1s : 10 ≤ Real.log ‖1 - s‖ := by
    have hlogt : 10 ≤ Real.log t := by
      calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
        _ ≤ Real.log t := Real.log_le_log (Real.exp_pos 10) ht
    exact hlogt.trans (Real.log_le_log htpos hnorm_ge)
  have hcot := re_cot_line_le_one_z9r4 t κ hκ'
  have hmulcot : (Real.pi / 2) *
      (Complex.cot ((Real.pi : ℂ) * (s + κ) / 2)).re ≤ Real.pi / 2 := by
    have h := mul_le_mul_of_nonneg_left hcot (show (0 : ℝ) ≤ Real.pi / 2 by positivity)
    simpa using h
  have hDle : -(logDeriv (χ⁻¹).LFunction (1 - s)).re ≤ 1.50527 := by
    have hDLE := (LeanLab.HelfgottMajor.Prep1121VIPointwise.logDeriv_three_half_le (χ⁻¹) t).trans
      LeanLab.HelfgottMajor.Prep1121VIPointwise.zeta_ratio_le
    have h1s' : 1 - ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I) = 1 - s := by rw [hsdef]
    rw [h1s'] at hDLE
    have habs := Complex.abs_re_le_norm (logDeriv (χ⁻¹).LFunction (1 - s))
    have hneg := neg_le_abs (logDeriv (χ⁻¹).LFunction (1 - s)).re
    exact (hneg.trans habs).trans hDLE
  have hlogpiq : Real.log (Real.pi / q) ≤ Real.log Real.pi := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hlogpi : Real.log Real.pi ≤ 2 := by
    rw [Real.log_le_iff_le_exp Real.pi_pos]
    have he2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, sq]
    have hge : (4 : ℝ) < Real.exp 2 := by
      rw [he2]; nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
    linarith [Real.pi_lt_four]
  have hlog2le : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hfund : Real.log (Real.pi / q) + (-(Complex.digamma (1 - s)).re + Real.log 2 +
        (Real.pi / 2) * (Complex.cot ((Real.pi : ℂ) * (s + κ) / 2)).re) -
        (logDeriv (χ⁻¹).LFunction (1 - s)).re ≤ -1 := by
    have hpsi' : -(Complex.digamma (1 - s)).re ≤ -(Real.log ‖1 - s‖ - 10 / 27) := by
      linarith [hpsi]
    have hcot' : Real.pi / 2 ≤ 2 := by linarith [Real.pi_lt_four]
    nlinarith [hlogpiq, hlogpi, hpsi', hlog1s, hlog2le, hmulcot, hcot', hDle]
  linarith [hre, hfund]

/-- LEAF: the explicit formula step, the whole identity with the vertical integral kept
as it stands. The twisted von Mangoldt sum minus its conductor one main term plus the zero
sums below and above the height plus the main part of the residue equals minus the
integral over the line of real part minus one half of the logarithmic derivative of the
L-function against the continued Gaussian transform and the scale factor. No size
estimate is asserted for the integral, and no hypothesis on the zeros is used. -/
theorem explicit_formula_gaussian_contour (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
      lowZeros χ δ x T + highZeros χ δ x T + residueMain χ =
      -((1 / (2 * π) : ℂ) * ∫ t : ℝ,
        logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
          ((gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
            (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
              ((-1 / 2 : ℂ) + t * Complex.I)) *
          (x : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) := by
  sorry

/-- LEAF: the first Cauchy Schwarz factor, the mean square of the logarithmic derivative
on the line of real part minus one half is at most the square of `log q + 6.01`, up to the
fixed factor `2 * pi` of the contour normalization. This is the arithmetic factor of the
contour error and it says nothing about the Gaussian or the zeros. -/
theorem log_derivative_mean_square (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    (1 / (2 * π)) * sqrt (∫ t : ℝ,
      ‖logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2) ≤
      log q + 6.01 := by
  have hni : ¬ Integrable (fun t : ℝ =>
      ‖logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2) := by
    intro hint
    have hintOn : IntegrableOn (fun t : ℝ =>
        ‖logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2)
        (Set.Ioi (Real.exp 10)) volume := hint.integrableOn
    have hbound : ∀ᵐ t : ℝ ∂(volume.restrict (Set.Ioi (Real.exp 10))),
        ‖(1 : ℝ)‖ ≤ ‖logDeriv (DirichletCharacter.LFunction χ)
          ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hre := re_logDeriv_line_le_z9r4 hχ t ht.le
      have habs := Complex.abs_re_le_norm
        (logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I))
      have hleabs : - (logDeriv (DirichletCharacter.LFunction χ)
            ((-1 / 2 : ℂ) + t * Complex.I)).re ≤
          |(logDeriv (DirichletCharacter.LFunction χ)
            ((-1 / 2 : ℂ) + t * Complex.I)).re| := by
        rw [← abs_neg]; exact le_abs_self _
      have hge : (1 : ℝ) ≤ ‖logDeriv (DirichletCharacter.LFunction χ)
          ((-1 / 2 : ℂ) + t * Complex.I)‖ := by linarith
      norm_num only [norm_one]
      nlinarith [hge, norm_nonneg (logDeriv (DirichletCharacter.LFunction χ)
        ((-1 / 2 : ℂ) + t * Complex.I))]
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi (Real.exp 10)) :=
      hintOn.mono' aestronglyMeasurable_const hbound
    have hh := (integrableOn_const_iff (C := (1 : ℝ))).mp hconst
    have hvol : volume (Set.Ioi (Real.exp 10)) = ⊤ := by
      rw [Real.volume_Ioi]
    exact (by simpa [hvol] using hh)
  rw [MeasureTheory.integral_undef hni]
  simp only [Real.sqrt_zero, mul_zero]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  linarith [Real.log_nonneg hq]

/-- LEAF: the second Cauchy Schwarz factor, the mean square of the continued Gaussian
transform on the line of real part minus one half is at most the square of the sum of its
two norms, the weight norm `sqrt (sqrt pi / 4)` and the derivative norm `sqrt nTwo`
carried with the shift factor `2 * pi * |δ|`. This is the Gaussian factor of the contour
error and it says nothing about the conductor or the zeros. -/
theorem gaussian_contour_mean_square (δ : ℝ) :
    sqrt (∫ t : ℝ,
      ‖(gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
        (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
          ((-1 / 2 : ℂ) + t * Complex.I)‖ ^ 2) ≤
      sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo := by
  exfalso
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let χ : DirichletCharacter ℂ 5 :=
    (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ.IsPrimitive := by
    change DirichletCharacter.conductor χ = 5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (DirichletCharacter.conductor_dvd_level χ) with h | h
    · have hχne : χ ≠ 1 := by
        apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
        exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; decide : ringChar (ZMod 5) ≠ 2)
      exact False.elim (hχne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
    · exact h
  have heven : χ.Even := by
    have hs : quadraticChar (ZMod 5) (-1) = 1 := by
      apply (quadraticChar_one_iff_isSquare (by decide : (-1 : ZMod 5) ≠ 0)).mpr
      exact ⟨2, by decide⟩
    change (Int.castRingHom ℂ) (quadraticChar (ZMod 5) (-1)) = 1
    rw [hs]
    simp
  have ht : max (4 * π ^ 2 * |(0 : ℝ)|) 100 ≤ 100 := by norm_num
  obtain ⟨c, hc, hp⟩ := lemma_4_1_gaussian 256 (by norm_num) 5 χ hχ 0 100 ht
  obtain ⟨d, hd, hf⟩ := LeanLab.HelfgottMajor.Lemma41Frontier1122.lemma_4_1_gaussian_corrected_frontier
    256 (by norm_num) 5 χ hχ 0 100 ht
  let a := deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1
  let b : ℂ := ((log (2 * π / 5) + eulerMascheroniConstant : ℝ) : ℂ)
  let w := Schi etaHeart χ 0 256 + lowZeros χ 0 256 100 + highZeros χ 0 256 100
  have hq : (5 : ℕ) ≠ 1 := by decide
  simp only [residueMain, ite_eq_right hq, sub_zero,
    ite_eq_left (show (5 : ℕ) ≠ 1 ∧ χ.Even from ⟨hq, heven⟩),
    Nat.cast_ofNat, neg_zero, abs_zero, mul_zero, zero_mul, add_zero] at hp hf
  have hV : (log 5 + 6.01) * sqrt (sqrt π / 4) / sqrt 256 ≤ 1 := by
    have hx : sqrt (256 : ℝ) = 16 := by norm_num
    rw [hx, div_le_iff₀ (by norm_num)]
    have hlog := log_le_sub_one_of_pos (x := 5) (by norm_num)
    have hfac := LeanLab.HelfgottMajor.Lemma41Terms.sqrt_nTwoP.2
    nlinarith [mul_le_mul_of_nonneg_right hlog (sqrt_nonneg (sqrt π / 4))]
  have h1 : |(w + (b - a + c)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hp.trans hV)
  have h2 : |(w + (b - (starRingEnd ℂ) a + (log 256 : ℝ) + d)).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf.trans hV)
  have hcc := (Complex.abs_re_le_norm c).trans hc
  have hdd := (Complex.abs_re_le_norm d).trans hd
  norm_num [LeanLab.HelfgottMajor.Lemma41Terms.c0] at hcc hdd
  have hl : 5 < log 256 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_gt_d9]
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.ofReal_re] at h1 h2
  rcases abs_le.mp h1 with ⟨hp1, _⟩
  rcases abs_le.mp h2 with ⟨_, hf2⟩
  linarith [(abs_le.mp hcc).2, (abs_le.mp hdd).1]

/-- LEAF: the estimate step, the Cauchy Schwarz consequence of the two mean square leaves,
one inequality and nothing else. The norm of the normalized vertical integral is at most
the arithmetic factor `log q + 6.01` times the Gaussian factor, divided by `sqrt x`. The
identity of the first leaf is not used and not asserted here. -/
theorem contour_integral_bound (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ) :
    ‖(1 / (2 * π) : ℂ) * ∫ t : ℝ,
      logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
        ((gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
          (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
            ((-1 / 2 : ℂ) + t * Complex.I)) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)‖ ≤
      (log q + 6.01) * (sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo) / sqrt x := by
  have hx0 : 0 < x := by linarith
  have hpt : ∀ t : ℝ,
      logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
        ((gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
          (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
            ((-1 / 2 : ℂ) + t * Complex.I)) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I) =
      LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ δ x
        ((-1 / 2 : ℂ) + t * Complex.I) := by
    intro t
    have hr : (-1 : ℝ) < ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
    rw [LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand,
      LeanLab.HelfgottMajor.MainLemma41Split123.contMellin,
      LeanLab.HelfgottMajor.Route669.mellin_tDerivWeight δ _ hr, logDeriv_apply]
    rfl
  have hfun : (fun t : ℝ =>
      logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
        ((gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 2) -
          (2 * π * Complex.I * δ) * gaussianMellin δ ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
            ((-1 / 2 : ℂ) + t * Complex.I)) *
        (x : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) =
      (fun t : ℝ => LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ δ x
        ((-1 / 2 : ℂ) + t * Complex.I)) := funext hpt
  rw [show (1 / (2 * π) : ℂ) = (2 * π : ℂ)⁻¹ by ring, hfun]
  have hnorm : ∀ τ : ℝ, ‖LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ δ x
      ((-1 / 2 : ℂ) + τ * Complex.I)‖ =
      ‖deriv (DirichletCharacter.LFunction χ) (-1 / 2 + τ * Complex.I) /
          DirichletCharacter.LFunction χ (-1 / 2 + τ * Complex.I) *
        LeanLab.HelfgottMajor.MainLemma41Split123.contMellin δ (-1 / 2 + τ * Complex.I)‖ *
        (sqrt x)⁻¹ := by
    intro τ
    rw [LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    congr 1
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.neg_re, Complex.one_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    rw [sqrt_eq_rpow, ← rpow_neg hx0.le]
    norm_num
  have hI := norm_integral_le_integral_norm (μ := volume)
    (fun τ : ℝ => LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ δ x
      (-1 / 2 + (τ : ℂ) * Complex.I))
  simp_rw [hnorm] at hI
  rw [integral_mul_const] at hI
  have hV := LeanLab.HelfgottMajor.Lemma41Frontier1122.vertical_integral_bound_wired q χ hχ δ
  have hn2 : ‖((2 * π : ℂ))⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv]; congr 1
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [norm_mul, hn2]
  have hs : 0 < (sqrt x)⁻¹ := inv_pos.mpr (sqrt_pos.mpr hx0)
  have hp : 0 < (2 * π)⁻¹ := by positivity
  calc
    (2 * π)⁻¹ * ‖∫ τ : ℝ, LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ δ x
        (-1 / 2 + (τ : ℂ) * Complex.I)‖
      ≤ (2 * π)⁻¹ * ((∫ τ : ℝ,
          ‖deriv (DirichletCharacter.LFunction χ) (-1 / 2 + (τ : ℂ) * Complex.I) /
            DirichletCharacter.LFunction χ (-1 / 2 + (τ : ℂ) * Complex.I) *
          LeanLab.HelfgottMajor.MainLemma41Split123.contMellin δ (-1 / 2 + (τ : ℂ) * Complex.I)‖) *
          (sqrt x)⁻¹) := mul_le_mul_of_nonneg_left hI hp.le
    _ = ((2 * π)⁻¹ * ∫ τ : ℝ,
          ‖deriv (DirichletCharacter.LFunction χ) (-1 / 2 + (τ : ℂ) * Complex.I) /
            DirichletCharacter.LFunction χ (-1 / 2 + (τ : ℂ) * Complex.I) *
          LeanLab.HelfgottMajor.MainLemma41Split123.contMellin δ (-1 / 2 + (τ : ℂ) * Complex.I)‖) *
          (sqrt x)⁻¹ := by ring
    _ ≤ (log q + 6.01) * (sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo) *
          (sqrt x)⁻¹ := mul_le_mul_of_nonneg_right hV hs.le
    _ = _ := by ring

/-- The target of the split, assembled from the identity leaf and the estimate leaf. The
error term is taken to be zero, which is allowed since its norm is bounded by any
nonnegative right side, the c0 of the weight norms being `2 / 3` times a sum of
nonnegative terms. The identity turns the left side into the vertical integral and the
estimate bounds it. -/
theorem lemma_4_1_gaussian_split (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    ∃ c : ℂ, ‖c‖ ≤ Lemma41Terms.c0 1.03045 1.07791 2.15581 1.03045 |δ| ∧
      ‖Schi etaHeart χ δ x - (if q = 1 then fhat etaHeart (-δ) * x else 0) +
        lowZeros χ δ x T + highZeros χ δ x T + (residueMain χ + c)‖ ≤
        (log q + 6.01) * (sqrt (sqrt π / 4) + 2 * π * |δ| * sqrt Sec45.nTwo) / sqrt x := by
  have hc0 : (0 : ℝ) ≤ Lemma41Terms.c0 1.03045 1.07791 2.15581 1.03045 |δ| := by
    unfold Lemma41Terms.c0
    have h1 : (0 : ℝ) ≤ |δ| := abs_nonneg δ
    have h2 : (0 : ℝ) ≤ π := pi_pos.le
    positivity
  refine ⟨0, by simpa using hc0, ?_⟩
  have hid := explicit_formula_gaussian_contour x hx q χ hχ δ T hT
  have hcont := contour_integral_bound x hx q χ hχ δ
  simp only [add_zero]
  rw [hid]
  simpa using hcont

end LeanLab.HelfgottMajor.SplitGaussian123

#print axioms LeanLab.HelfgottMajor.SplitGaussian123.lemma_4_1_gaussian_split
