import LeanLab.HelfgottMajor.SPLIT_lemma_4_1_gaussian
import LeanLab.HelfgottMajor.Route669

/-!
Counterexample to the printed Gaussian explicit formula with its residue, P0014 Lemma 4.1
as stated in `SPLIT_lemma_4_1_gaussian.explicit_formula_gaussian_contour`.
The identity fails for the even primitive character modulo five, delta zero, x equal to 256
and cutoff one hundred, because the residue at zero omits the `log x` term of the double pole.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real LeanLab.HelfgottArcs LeanLab.HelfgottMajor.SplitGaussian123

private theorem exists_even_primitive_mod_five_z9r4 :
    ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ χ ≠ 1 ∧ χ.Even := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let χ : DirichletCharacter ℂ 5 :=
    (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)
  have hχ : χ ≠ 1 := by
    apply (MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α := ℂ))).mpr
    exact quadraticChar_ne_one (by rw [ZMod.ringChar_zmod_n]; decide : ringChar (ZMod 5) ≠ 2)
  have heven : χ.Even := by
    have hs : quadraticChar (ZMod 5) (-1) = 1 := by
      apply (quadraticChar_one_iff_isSquare (by decide : (-1 : ZMod 5) ≠ 0)).mpr
      exact ⟨2, by decide⟩
    change (Int.castRingHom ℂ) (quadraticChar (ZMod 5) (-1)) = 1
    rw [hs]
    simp
  refine ⟨χ, ?_, hχ, heven⟩
  change DirichletCharacter.conductor χ = 5
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
    (DirichletCharacter.conductor_dvd_level χ) with h | h
  · exact False.elim (hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
  · exact h

/-- The printed explicit formula with `residueMain` is false at the even primitive character
modulo five, shift zero, scale 256 and cutoff 100: the corrected residue at zero carries
`log 256` plus the conjugate of `L'(1, χ)/L(1, χ)`, and the missing real term `log 256`
contradicts the norm bound on the Laurent constant. -/
theorem not_explicit_formula_gaussian_contour :
    ¬ (type_of% @SplitGaussian123.explicit_formula_gaussian_contour) := by
  intro hprinted
  obtain ⟨χ, hχ, _, he⟩ := exists_even_primitive_mod_five_z9r4
  have hx : (1 : ℝ) ≤ 256 := by norm_num
  have ht : max (4 * π ^ 2 * |(0 : ℝ)|) 100 ≤ 100 := by norm_num
  have hq5 : (5 : ℕ) ≠ 1 := by decide
  have hid := hprinted 256 hx 5 χ hχ 0 100 ht
  obtain ⟨r, hr, hF, hshift⟩ :=
    LeanLab.HelfgottMajor.Lemma41Frontier1122.contour_shift_wired 256 hx 5 χ hχ 0 100
  have hres := LeanLab.HelfgottMajor.MainLemma41Split123.residue_at_zero
    256 hx 5 χ hχ 0 r hr hF
  have hpt : ∀ t : ℝ,
      logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
        ((gaussianMellin 0 ((-1 / 2 : ℂ) + t * Complex.I + 2) -
          (2 * π * Complex.I * (0 : ℝ)) * gaussianMellin 0 ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
            ((-1 / 2 : ℂ) + t * Complex.I)) *
        ((256 : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I) =
      LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ 0 256
        ((-1 / 2 : ℂ) + t * Complex.I) := by
    intro t
    have hr' : (-1 : ℝ) < ((-1 / 2 : ℂ) + (t : ℝ) * Complex.I).re := by
      simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
    rw [LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand,
      LeanLab.HelfgottMajor.MainLemma41Split123.contMellin,
      LeanLab.HelfgottMajor.Route669.mellin_tDerivWeight 0 _ hr', logDeriv_apply]
    rfl
  have hfun : (fun t : ℝ =>
      logDeriv (DirichletCharacter.LFunction χ) ((-1 / 2 : ℂ) + t * Complex.I) *
        ((gaussianMellin 0 ((-1 / 2 : ℂ) + t * Complex.I + 2) -
          (2 * π * Complex.I * (0 : ℝ)) * gaussianMellin 0 ((-1 / 2 : ℂ) + t * Complex.I + 1)) /
            ((-1 / 2 : ℂ) + t * Complex.I)) *
        ((256 : ℝ) : ℂ) ^ ((-1 / 2 : ℂ) + t * Complex.I)) =
      (fun t : ℝ => LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ 0 256
        ((-1 / 2 : ℂ) + t * Complex.I)) := funext hpt
  rw [show (1 / (2 * π) : ℂ) = (2 * π : ℂ)⁻¹ by ring, hfun, if_neg hq5] at hid
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at hid
  rw [if_neg hq5] at hshift
  simp only [sub_zero] at hshift
  rw [if_neg hq5, if_pos (show (5 : ℕ) ≠ 1 ∧ χ.Even from ⟨hq5, he⟩)] at hres
  have hsub : Schi etaHeart χ 0 256 + lowZeros χ 0 256 100 +
      highZeros χ 0 256 100 + residueMain χ =
    Schi etaHeart χ 0 256 + lowZeros χ 0 256 100 +
      highZeros χ 0 256 100 +
      (2 * π * Complex.I)⁻¹ * circleIntegral
        (LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ 0 256) 0 r := by
    rw [hid, hshift]
  have hresMain : residueMain χ =
      (2 * π * Complex.I)⁻¹ * circleIntegral
        (LeanLab.HelfgottMajor.MainLemma41Split123.contourIntegrand χ 0 256) 0 r := by
    linear_combination hsub
  rw [hres] at hresMain
  simp only [residueMain, if_neg hq5] at hresMain
  have hre := congrArg Complex.re hresMain
  simp only [Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re] at hre
  have hzero : Real.log 256 + (LeanLab.HelfgottMajor.MainLemma41Split123.laurentC0 0).re = 0 := by
    linarith
  have hc0 := LeanLab.HelfgottMajor.MainLemma41Split123.laurent_c0_bound 0
  have hc0' : ‖LeanLab.HelfgottMajor.MainLemma41Split123.laurentC0 0‖ ≤ 1.42 := by
    refine hc0.trans ?_
    rw [Lemma41Terms.c0]
    norm_num
  have hre_abs : |(LeanLab.HelfgottMajor.MainLemma41Split123.laurentC0 0).re| ≤ 1.42 :=
    (Complex.abs_re_le_norm _).trans hc0'
  have hlog256 : (2 : ℝ) < Real.log 256 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9]
  have habs := abs_le.mp hre_abs
  linarith

end LeanLab.HelfgottMajor

#print axioms LeanLab.HelfgottMajor.not_explicit_formula_gaussian_contour
