/-
P0076 analytic leaves for the four main theorem assemblies.
The unresolved analytic leaves remain CONDITIONAL. Elementary deductions are proved.
No leaf is certified by its cited source or by compilation with sorryAx.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SelbergRestrictionProof
import LeanLab.Teravainen2016.TernaryFourier
import LeanLab.Teravainen2016.BinaryBridge
import LeanLab.Teravainen2016.ProgressionLifting
import LeanLab.Teravainen2016.DyadicApproximation
import LeanLab.Teravainen2016.MainInputsRestriction

namespace LeanLab.Teravainen2016

section Teravainen2016_chiExists

open Finset
open scoped Classical

/-! ## The character `eC` -/

private theorem eC_norm_one (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [Complex.norm_exp]
  have h : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by simp
  rw [h, Real.exp_zero]

private theorem eC_add' (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem eC_conj' (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private theorem eC_nat_mul' (k : ℕ) (x : ℝ) : eC ((k : ℝ) * x) = (eC x) ^ k := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem eC_int_one (m : ℤ) : eC ((m : ℝ)) = 1 := by
  rw [show eC ((m : ℝ)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) from rfl]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) =
    (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem eC_add_int (y : ℝ) (m : ℤ) : eC (y + (m : ℝ)) = eC y := by
  rw [eC_add', eC_int_one, mul_one]


private theorem Kf_nonneg (J : ℕ) (x : ℝ) : 0 ≤ ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2) := by
  have h : (0 : ℝ) ≤ ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2 := sq_nonneg _
  positivity

private theorem continuous_eC_mul (c : ℝ) : Continuous fun x : ℝ => eC (c * x) := by
  have h1 : Continuous fun x : ℝ => ((c * x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)
  exact Complex.continuous_exp.comp (continuous_const.mul h1)

private theorem continuous_Kf (J : ℕ) : Continuous ((fun x : ℝ => ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2))) := by
  have hsum : Continuous fun x : ℝ => ∑ k : Fin J, eC ((k : ℝ) * x) := by
    have h := continuous_finsetSum (M := ℂ) (X := ℝ)
      (f := fun k : Fin J => fun x : ℝ => eC ((k : ℝ) * x)) Finset.univ
      (fun k _ => continuous_eC_mul ((k : ℝ)))
    simpa using h
  exact continuous_const.mul (hsum.norm.pow 2)

private theorem Kf_periodic (J : ℕ) (x : ℝ) : ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * (x + 1)))‖ ^ 2) = ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2) := by
  have h : ∀ k : Fin J, eC ((k : ℝ) * (x + 1)) = eC ((k : ℝ) * x) := by
    intro k
    rw [show ((k : ℝ) * (x + 1)) = ((k : ℝ) * x + ((k : ℤ) : ℝ)) by push_cast; ring,
      eC_add_int]
  simp only [h]

private theorem Kf_even (J : ℕ) (x : ℝ) : ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * (-x)))‖ ^ 2) = ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2) := by
  have h : (∑ k : Fin J, eC ((k : ℝ) * (-x))) =
      (starRingEnd ℂ) (∑ k : Fin J, eC ((k : ℝ) * x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [eC_conj']
    congr 1
    ring
  rw [h, Complex.norm_conj]

/-! ## Formulas for the two characters -/

private theorem eC_exp_form (m : ℤ) (u : ℝ) :
    eC ((m : ℝ) * u) =
      Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (u : ℂ)) := by
  unfold eC
  congr 1
  push_cast
  ring

private theorem eC_coef_ne (m : ℤ) (hm : m ≠ 0) :
    (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
  exact mul_ne_zero h1 (by exact_mod_cast (Int.cast_ne_zero.mpr hm))

/-- The integral of a character over a symmetric interval about `x`. -/
private theorem integral_eC (m : ℤ) (x a : ℝ) :
    ∫ u in (x - a)..(x + a), eC ((m : ℝ) * u) =
      eC ((m : ℝ) * x) *
        (if m = 0 then (2 * a : ℂ)
         else (eC ((m : ℝ) * a) - eC (-((m : ℝ) * a))) /
           (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ))) := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [if_pos rfl]
    have hzero : ∀ u : ℝ, eC (((0 : ℤ) : ℝ) * u) = 1 := by
      intro u; simp [eC]
    simp only [hzero, intervalIntegral.integral_const, one_mul]
    rw [show (x + a - (x - a) : ℝ) = 2 * a by ring, Complex.real_smul]
    push_cast
    ring
  · rw [if_neg hm]
    have heq : (fun u : ℝ => eC ((m : ℝ) * u)) =
        (fun u : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (u : ℂ))) :=
      funext (eC_exp_form m)
    rw [heq, integral_exp_mul_complex (eC_coef_ne m hm)]
    have h1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * ((x + a : ℝ) : ℂ)) =
        eC ((m : ℝ) * (x + a)) := (eC_exp_form m (x + a)).symm
    have h2 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * ((x - a : ℝ) : ℂ)) =
        eC ((m : ℝ) * (x - a)) := (eC_exp_form m (x - a)).symm
    rw [h1, h2, show (m : ℝ) * (x + a) = (m : ℝ) * x + (m : ℝ) * a by ring,
      show (m : ℝ) * (x - a) = (m : ℝ) * x + (-((m : ℝ) * a)) by ring, eC_add', eC_add']
    ring

/-- The integral of a character over a full period. -/
private theorem integral_eC_unit (m : ℤ) :
    ∫ u in (0 : ℝ)..1, eC ((m : ℝ) * u) = if m = 0 then 1 else 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [if_pos rfl]
    have hzero : ∀ u : ℝ, eC (((0 : ℤ) : ℝ) * u) = 1 := by
      intro u; simp [eC]
    simp only [hzero, intervalIntegral.integral_const]
    norm_num
  · rw [if_neg hm]
    have heq : (fun u : ℝ => eC ((m : ℝ) * u)) =
        (fun u : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * (u : ℂ))) :=
      funext (eC_exp_form m)
    rw [heq, integral_exp_mul_complex (eC_coef_ne m hm)]
    have h1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← eC_exp_form m 1, show (m : ℝ) * (1 : ℝ) = (m : ℝ) by ring, eC_int_one]
    have h0 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [h1, h0, sub_self, zero_div]

/-! ## The Dirichlet bound and the Fejér tail
(copied verbatim from `results/Teravainen2016-MainInputs-wip-flattop.lean`, session 20261105T2014Z) -/

private theorem eC_re_w (t : ℝ) : (eC t).re = Real.cos (2 * Real.pi * t) := by
  unfold eC
  have h : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      (((2 * Real.pi * t : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_re]

private theorem eC_im_w (t : ℝ) : (eC t).im = Real.sin (2 * Real.pi * t) := by
  unfold eC
  have h : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) =
      (((2 * Real.pi * t : ℝ)) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_ofReal_mul_I_im]

private theorem norm_one_sub_eC (t : ℝ) : ‖1 - eC t‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hsq : ‖1 - eC t‖ ^ 2 = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (1 - eC t).re = 1 - Real.cos (2 * Real.pi * t) := by
      simp [eC_re_w]
    have h2 : (1 - eC t).im = -Real.sin (2 * Real.pi * t) := by
      simp [eC_im_w]
    rw [h1, h2]
    have hc := Real.cos_two_mul' (Real.pi * t)
    have hs := Real.sin_two_mul (Real.pi * t)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring]
    have hsq1 : (2 * |Real.sin (Real.pi * t)|) ^ 2 = 4 * Real.sin (Real.pi * t) ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    have h1c : 1 - Real.cos (2 * (Real.pi * t)) = 2 * Real.sin (Real.pi * t) ^ 2 := by
      linarith [hc, hsc]
    rw [h1c, hsq1, hs]
    nlinarith [hsc]
  have h1 : 0 ≤ ‖1 - eC t‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (Real.pi * t)| := by positivity
  nlinarith [hsq, h1, h2]

private theorem norm_dirichlet_le {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) (J : ℕ) :
    ‖∑ k ∈ range J, eC ((k : ℝ) * x)‖ ≤ 1 / |Real.sin (Real.pi * x)| := by
  have hne_norm : ‖(1 : ℂ) - eC x‖ = 2 * |Real.sin (Real.pi * x)| := norm_one_sub_eC x
  have hpos : 0 < 2 * |Real.sin (Real.pi * x)| := by
    have : |Real.sin (Real.pi * x)| ≠ 0 := abs_ne_zero.mpr hx
    positivity
  have hne : (1 : ℂ) - eC x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hne_norm
    linarith
  have h1e : eC x ≠ 1 := by
    intro h0
    exact hne (by rw [h0, sub_self])
  rw [Finset.sum_congr rfl (fun k (_ : k ∈ range J) => eC_nat_mul' k x)]
  rw [geom_sum_eq h1e]
  have hden : ‖eC x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
    rw [← norm_neg, neg_sub, hne_norm]
  rw [norm_div, hden]
  have hnum : ‖(eC x) ^ J - 1‖ ≤ 2 := by
    calc ‖(eC x) ^ J - 1‖ ≤ ‖(eC x) ^ J‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, eC_norm_one, norm_one]; norm_num
  calc ‖(eC x) ^ J - 1‖ / (2 * |Real.sin (Real.pi * x)|)
      ≤ 2 / (2 * |Real.sin (Real.pi * x)|) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 1 / |Real.sin (Real.pi * x)| := by
        field_simp

private theorem two_mul_distInt_le_abs_sin (x : ℝ) (hx : distInt x ≤ 1 / 2) :
    2 * distInt x ≤ |Real.sin (Real.pi * x)| := by
  set s := distInt x with hs
  have hs0 : 0 ≤ s := by
    rw [hs]; exact abs_nonneg _
  have hs1 : s ≤ 1 / 2 := by rw [hs]; exact hx
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * s) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · positivity
    · nlinarith [Real.pi_pos, hs1]
  have hval : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * s) := by
    have hround : |x - (round x : ℝ)| = s := by rw [hs]; rfl
    have hpi : Real.pi * x = Real.pi * (x - (round x : ℝ)) + (round x : ℝ) * Real.pi := by ring
    have hsign : |Real.sin (Real.pi * x)|
        = |Real.sin (Real.pi * (x - (round x : ℝ)))| := by
      rw [hpi, Real.sin_add_int_mul_pi, abs_mul]
      have h1 : |((-1 : ℝ) ^ (round x))| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [h1, one_mul]
    rw [hsign]
    rcases (abs_eq hs0).mp hround with h | h
    · rw [h, abs_of_nonneg hsin_nonneg]
    · rw [h, mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hsin_nonneg]
  have hle : Real.pi * s ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos, hx, hs0]
  have h0 : 0 ≤ Real.pi * s := by positivity
  have hmul := Real.mul_le_sin h0 hle
  have hpi := Real.pi_pos
  have : 2 / Real.pi * (Real.pi * s) = 2 * s := by field_simp
  linarith [hmul, this.le, this.ge]

private theorem distInt_pos_of_sin_ne {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) : 0 < distInt x := by
  rcases lt_or_eq_of_le (abs_nonneg (x - (round x : ℝ))) with h | h
  · simpa [distInt] using h
  · exfalso
    apply hx
    have hxr : x = (round x : ℝ) := by
      have h0 : |x - (round x : ℝ)| = 0 := h.symm
      have h1 := abs_eq_zero.mp h0
      linarith
    rw [hxr]
    have hpi : Real.pi * (round x : ℝ) = ((round x : ℤ) : ℝ) * Real.pi := by ring
    rw [hpi, Real.sin_int_mul_pi]

private theorem sin_ne_of_distInt_pos {x : ℝ} (hx : 0 < distInt x) : Real.sin (Real.pi * x) ≠ 0 := by
  intro h0
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp h0
  have hxr : x = (n : ℝ) := by
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp at hn
    linarith
  have : distInt x = 0 := by
    rw [hxr]
    unfold distInt
    rw [show round ((n : ℝ)) = n by simp]
    simp
  linarith

private theorem fejer_tail_w {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) (hx' : distInt x ≤ 1 / 2)
    (J : ℕ) (hJ : 1 ≤ J) :
    (1 / (J : ℝ)) * ‖∑ k ∈ range J, eC ((k : ℝ) * x)‖ ^ 2
      ≤ 1 / ((J : ℝ) * (2 * distInt x) ^ 2) := by
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hs : 0 < 2 * distInt x := by
    have h := distInt_pos_of_sin_ne hx
    linarith
  have hD := norm_dirichlet_le hx J
  have hsin := two_mul_distInt_le_abs_sin x hx'
  have hinv : 1 / |Real.sin (Real.pi * x)| ≤ 1 / (2 * distInt x) :=
    one_div_le_one_div_of_le hs hsin
  have hle : ‖∑ k ∈ range J, eC ((k : ℝ) * x)‖ ≤ 1 / (2 * distInt x) := le_trans hD hinv
  have hsq : ‖∑ k ∈ range J, eC ((k : ℝ) * x)‖ ^ 2 ≤ (1 / (2 * distInt x)) ^ 2 := by
    have h := mul_self_le_mul_self (norm_nonneg _) hle
    simpa [pow_two] using h
  calc (1 / (J : ℝ)) * ‖∑ k ∈ range J, eC ((k : ℝ) * x)‖ ^ 2
      ≤ (1 / (J : ℝ)) * (1 / (2 * distInt x)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 1 / ((J : ℝ) * (2 * distInt x) ^ 2) := by
        field_simp

/-! ## `Kf` as a range sum, and its total mass -/


private theorem Kf_tail {x : ℝ} (hx : Real.sin (Real.pi * x) ≠ 0) (hx' : distInt x ≤ 1 / 2)
    (J : ℕ) (hJ : 1 ≤ J) :
    ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2) ≤ 1 / ((J : ℝ) * (2 * distInt x) ^ 2) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => eC ((k : ℝ) * x)) J]
  exact fejer_tail_w hx hx' J hJ

private theorem Kf_expand (J : ℕ) (x : ℝ) :
    ((((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2) : ℝ) : ℂ) =
      (1 / (J : ℂ)) * ∑ p : Fin J × Fin J, eC (((p.2 : ℝ) - (p.1 : ℝ)) * x) := by
  have hsq : (((‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ : ℝ) : ℂ)) ^ 2 = (starRingEnd ℂ) ((∑ k : Fin J, eC ((k : ℝ) * x))) * (∑ k : Fin J, eC ((k : ℝ) * x)) := by
    rw [← Complex.ofReal_pow, Complex.sq_norm]
    exact Complex.normSq_eq_conj_mul_self
  have hconj : (starRingEnd ℂ) ((∑ k : Fin J, eC ((k : ℝ) * x))) = ∑ k : Fin J, eC (((k : ℝ) * (-x))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [eC_conj']
    congr 1
    ring
  push_cast
  rw [hsq, hconj]
  rw [Finset.sum_mul_sum]
  have hterm : ∀ k k' : Fin J,
      eC (((k : ℝ) * (-x))) * eC (((k' : ℝ) * x)) =
        eC (((k' : ℝ) - (k : ℝ)) * x) := by
    intro k k'
    rw [← eC_add']
    congr 1
    ring
  simp only [hterm]
  rw [Fintype.sum_prod_type]

private theorem sum_ite_diag (J : ℕ) :
    ∑ p : Fin J × Fin J, (if p.1 = p.2 then (1 : ℂ) else 0) = (J : ℂ) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  have hinner : ∀ a : Fin J, ∑ b : Fin J, (if a = b then (1 : ℂ) else 0) = 1 := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private theorem Kf_mass (J : ℕ) (hJ : 1 ≤ J) : ∫ u in (0 : ℝ)..1, ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) = 1 := by
  have hcomplex : ((∫ u in (0 : ℝ)..1, ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) : ℝ) : ℂ) = 1 := by
    rw [← intervalIntegral.integral_ofReal]
    have hexp : ∀ u : ℝ, ((((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) : ℝ) : ℂ) =
        (1 / (J : ℂ)) * ∑ p : Fin J × Fin J, eC (((p.2 : ℝ) - (p.1 : ℝ)) * u) :=
      Kf_expand J
    simp only [hexp]
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ p : Fin J × Fin J,
          (∫ u in (0 : ℝ)..1, eC (((p.2 : ℝ) - (p.1 : ℝ)) * u)) =
            if p.1 = p.2 then 1 else 0 := by
        intro p
        have hcoe : ((p.2 : ℝ) - (p.1 : ℝ)) = (((p.2 : ℤ) - (p.1 : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [hcoe, integral_eC_unit]
        by_cases h : p.1 = p.2
        · rw [if_pos h]
          have hm : ((p.2 : ℤ) - (p.1 : ℤ)) = 0 := by rw [h]; simp
          rw [if_pos hm]
        · rw [if_neg h]
          have hm : ((p.2 : ℤ) - (p.1 : ℤ)) ≠ 0 := by
            intro h0
            apply h
            have h1 : (p.2 : ℤ) = (p.1 : ℤ) := by omega
            exact Fin.ext (by omega)
          rw [if_neg hm]
      rw [Finset.sum_congr rfl (fun p _ => hinner p), sum_ite_diag]
      have hJne : (J : ℂ) ≠ 0 := by
        have : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
        exact_mod_cast (ne_of_gt this)
      field_simp
    · intro p _
      exact Continuous.intervalIntegrable (by unfold eC; fun_prop) 0 1
  exact Complex.ofReal_injective hcomplex

/-! ## The interval integral of a periodic function -/

private theorem Kf_periodic_fn (J : ℕ) : Function.Periodic ((fun x : ℝ => ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2))) 1 := fun x => Kf_periodic J x

private theorem integral_shift_one (J : ℕ) (c d : ℝ) :
    ∫ u in (c + 1)..(d + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) = ∫ u in c..d, ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) := by
  have h := intervalIntegral.integral_comp_add_left (f := fun u => ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) 1 (a := c) (b := d)
  rw [show (1 + c : ℝ) = c + 1 by ring, show (1 + d : ℝ) = d + 1 by ring] at h
  rw [← h]
  have hper : ∀ y : ℝ, ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * (1 + y)))‖ ^ 2) = ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * y))‖ ^ 2) := by
    intro y
    rw [add_comm]
    exact Kf_periodic J y
  simp only [hper]

private theorem Kf_interval_one (J : ℕ) (hJ : 1 ≤ J) (c : ℝ) :
    ∫ u in c..c + 1, ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) = 1 := by
  have h := (Kf_periodic_fn J).intervalIntegral_add_eq c 0
  rw [show ((0 : ℝ) + 1) = 1 by norm_num, Kf_mass J hJ] at h
  exact h

/-- The pointwise bound off the set of integers: `Kf` is `O(1/(J r²))` at distance `r`. -/
private theorem Kf_le_of_away (J : ℕ) (hJ : 1 ≤ J) {u r : ℝ} (hr : 0 < r) (h : r ≤ distInt u) :
    ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) ≤ 1 / ((J : ℝ) * (2 * r) ^ 2) := by
  have hd0 : 0 < distInt u := lt_of_lt_of_le hr h
  have hsin : Real.sin (Real.pi * u) ≠ 0 := sin_ne_of_distInt_pos hd0
  have hhalf : distInt u ≤ 1 / 2 := abs_sub_round u
  refine (Kf_tail hsin hhalf J hJ).trans ?_
  have hpos : 0 < (J : ℝ) * (2 * r) ^ 2 := by
    have : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    positivity
  have hle : (2 * r) ^ 2 ≤ (2 * distInt u) ^ 2 := by
    have h2r : (0:ℝ) ≤ 2 * r := by linarith
    exact pow_le_pow_left₀ h2r (by linarith) 2
  have h2 : (J : ℝ) * (2 * r) ^ 2 ≤ (J : ℝ) * (2 * distInt u) ^ 2 := by
    apply mul_le_mul_of_nonneg_left hle (by positivity)
  exact one_div_le_one_div_of_le hpos h2


/-! ## The bump `g(x) = ∫_{x-a}^{x+a} Kf` -/

/-- Distance to the nearest integer is 1-Lipschitz. -/
private theorem distInt_le_distInt_add_abs (x y : ℝ) : distInt y ≤ distInt x + |y - x| := by
  have h1 : distInt y ≤ |y - ((round x : ℤ) : ℝ)| := by
    unfold distInt
    exact round_le y (round x)
  have h2 : |y - ((round x : ℤ) : ℝ)| ≤ |y - x| + |x - ((round x : ℤ) : ℝ)| := by
    have h3 : y - ((round x : ℤ) : ℝ) = (y - x) + (x - ((round x : ℤ) : ℝ)) := by ring
    rw [h3]
    exact abs_add_le _ _
  have h3 : |x - ((round x : ℤ) : ℝ)| = distInt x := rfl
  rw [h3] at h2
  linarith


private theorem bump_nonneg (J : ℕ) (a x : ℝ) (ha : 0 ≤ a) : 0 ≤ (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro u _
  exact Kf_nonneg J u

private theorem bump_int' (J : ℕ) (a x : ℝ) : IntervalIntegrable ((fun x : ℝ => ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2))) MeasureTheory.volume (x - a) (x + a) :=
  (continuous_Kf J).intervalIntegrable _ _

private theorem bump_le_one (J : ℕ) (hJ : 1 ≤ J) {a : ℝ} (ha : 0 ≤ a) (h2a : 2 * a ≤ 1) (x : ℝ) :
    (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) ≤ 1 := by
  have hmono : (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) ≤ ∫ u in (x - a)..(x - a + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) := by
    refine intervalIntegral.integral_mono_interval le_rfl (by linarith)
      (show x + a ≤ x - a + 1 by linarith)
      (Filter.Eventually.of_forall (fun u => Kf_nonneg J u)) ?_
    exact (continuous_Kf J).intervalIntegrable _ _
  refine hmono.trans ?_
  rw [show (x - a + 1 : ℝ) = (x - a) + 1 by ring]
  exact le_of_eq (Kf_interval_one J hJ (x - a))

private theorem bump_even (J : ℕ) (a x : ℝ) : (∫ u in ((-x) - a)..((-x) + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) = (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) := by
  have h := intervalIntegral.integral_comp_neg (f := fun u => ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) (a := x - a) (b := x + a)
  rw [show (-(x + a) : ℝ) = -x - a by ring, show (-(x - a) : ℝ) = -x + a by ring] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun u _ => ?_)
  exact Kf_even J u

private theorem bump_periodic (J : ℕ) (a x : ℝ) : (∫ u in ((x + 1) - a)..((x + 1) + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) = (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) := by
  have h := integral_shift_one J (x - a) (x + a)
  rw [show (x - a + 1 : ℝ) = x + 1 - a by ring,
    show (x + a + 1 : ℝ) = x + 1 + a by ring] at h
  exact h

/-- `distInt` is invariant under integer translation. -/
private theorem distInt_intCast_add (t : ℝ) (n : ℤ) : distInt ((n : ℝ) + t) = distInt t := by
  have h : ((n : ℝ) + t) = t + (n : ℝ) := by ring
  rw [h, distInt, round_add_intCast]
  push_cast
  rw [show t + (n : ℝ) - ((round t : ℝ) + (n : ℝ)) = t - (round t : ℝ) by ring]
  rfl

/-- On `[0, 1]` the distance to the nearest integer is `min t (1 - t)`. -/
private theorem distInt_eq_min {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : distInt t = min t (1 - t) := by
  unfold distInt
  rw [abs_sub_round_eq_min]
  have hlt : t < 1 ∨ t = 1 := lt_or_eq_of_le h1
  rcases hlt with hlt | rfl
  · have hf : Int.fract t = t := by
      rw [Int.fract_eq_self]
      exact ⟨h0, hlt⟩
    rw [hf]
  · have hf1 : Int.fract (1 : ℝ) = 0 := by simp
    rw [hf1]
    norm_num

/-- A point at distance at least `a - η` from `x`, with `x` within `η` of an integer, is at
distance at least `a - η` from the integers. -/
private theorem distInt_ge_of_near_int {x u η a : ℝ} (hx : distInt x ≤ η) (haη : η < a)
    (ha : a ≤ 1 / 2 + η) (hu1 : x + a ≤ u) (hu2 : u ≤ x - a + 1) : a - η ≤ distInt u := by
  set n : ℤ := round x with hn
  have hxn : |x - (n : ℝ)| ≤ η := hx
  have hxn1 : x - (n : ℝ) ≤ η := (abs_le.mp hxn).2
  have hxn2 : -(η) ≤ x - (n : ℝ) := (abs_le.mp hxn).1
  set t : ℝ := u - (n : ℝ) with ht
  have ht0 : a - η ≤ t := by
    have : x + a - (n : ℝ) ≤ u - (n : ℝ) := by linarith
    linarith
  have ht1 : t ≤ 1 - (a - η) := by
    have : u - (n : ℝ) ≤ x - a + 1 - (n : ℝ) := by linarith
    linarith
  have hδ0 : 0 < a - η := by linarith
  have hδ : a - η ≤ 1 / 2 := by linarith
  have ht_nonneg : 0 ≤ t := by linarith
  have ht_le_one : t ≤ 1 := by linarith
  have hkey : distInt u = distInt t := by
    rw [show u = (n : ℝ) + t by rw [ht]; ring]
    exact distInt_intCast_add t n
  rw [hkey, distInt_eq_min ht_nonneg ht_le_one]
  exact le_min ht0 (by linarith)

/-- In the `2η`-separated regime the bump is at most `2a/(J η²)`. -/
private theorem bump_far {J : ℕ} (hJ : 1 ≤ J) {a η x : ℝ} (ha : 0 < a) (hη : 0 < η)
    (ha2 : a ≤ 2 * η) (ha3 : a ≤ 3 * η / 2) (h2η : 2 * η < distInt x) :
    (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) ≤ 2 * a / ((J : ℝ) * η ^ 2) := by
  set C : ℝ := 1 / ((J : ℝ) * η ^ 2) with hC
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hηC : 0 < (J : ℝ) * η ^ 2 := by positivity
  have hpt : ∀ u ∈ Set.Icc (x - a) (x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) ≤ C := by
    intro u hu
    have h1 : |u - x| ≤ a := by
      rw [abs_sub_le_iff]
      constructor
      · linarith [hu.2]
      · linarith [hu.1]
    have h2 : 2 * η - a ≤ distInt u := by
      have h3 := distInt_le_distInt_add_abs u x
      have h4 : |x - u| = |u - x| := abs_sub_comm x u
      linarith
    have h4 : η / 2 ≤ distInt u := by linarith
    have h5 := Kf_le_of_away J hJ (u := u) (r := η / 2) (by linarith) (by linarith)
    rw [hC]
    refine h5.trans (le_of_eq ?_)
    congr 2
    ring
  have hmono : (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) ≤ ∫ _u in (x - a)..(x + a), C := by
    exact intervalIntegral.integral_mono_on (by linarith) (bump_int' J a x)
      intervalIntegrable_const (μ := MeasureTheory.volume) hpt
  refine hmono.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hlen : x + a - (x - a) = 2 * a := by ring
  rw [hlen, hC]
  field_simp

/-- In the `η`-regime the bump is at least `1 - 1/(J η²)`. -/
private theorem bump_near_one {J : ℕ} (hJ : 1 ≤ J) {a η x : ℝ} (ha : 0 < a) (hη : 0 < η)
    (h2a : 2 * a ≤ 1) (h3η2 : 3 * η / 2 ≤ a) (hx : distInt x ≤ η) :
    1 - 1 / ((J : ℝ) * η ^ 2) ≤ (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) := by
  set C : ℝ := 1 / ((J : ℝ) * η ^ 2) with hC
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hηC : 0 < (J : ℝ) * η ^ 2 := by positivity
  have hηa : η < a := by linarith
  have ha12 : a ≤ 1 / 2 + η := by linarith
  have hpt : ∀ u ∈ Set.Icc (x + a) (x - a + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) ≤ C := by
    intro u hu
    have h1 : a - η ≤ distInt u :=
      distInt_ge_of_near_int hx hηa ha12 hu.1 hu.2
    have h4 : η / 2 ≤ distInt u := by linarith
    have h5 := Kf_le_of_away J hJ (u := u) (r := η / 2) (by linarith) (by linarith)
    rw [hC]
    refine h5.trans (le_of_eq ?_)
    congr 2
    ring
  have htail : ∫ u in (x + a)..(x - a + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) ≤ (1 - 2 * a) * C := by
    have hmono : ∫ u in (x + a)..(x - a + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) ≤ ∫ _u in (x + a)..(x - a + 1), C :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_Kf J).intervalIntegrable _ _) intervalIntegrable_const (μ := MeasureTheory.volume) hpt
    refine hmono.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : x - a + 1 - (x + a) = 1 - 2 * a := by ring
    rw [this]
  have hsplit : (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) + ∫ u in (x + a)..(x - a + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) = 1 := by
    have hint : ∀ p q : ℝ, IntervalIntegrable ((fun x : ℝ => ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * x))‖ ^ 2))) MeasureTheory.volume p q :=
      fun p q => (continuous_Kf J).intervalIntegrable p q
    have h := intervalIntegral.integral_add_adjacent_intervals (a := x - a) (b := x + a)
      (c := x - a + 1) (hint _ _) (hint _ _)
    have hm : (∫ u in (x - a)..(x - a + 1), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) = 1 := by
      have h2 := Kf_interval_one J hJ (x - a)
      rw [show (x - a + 1 : ℝ) = (x - a) + 1 from by ring] at h2
      exact h2
    rw [hm] at h
    rw [show (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) = ∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) from rfl]
    linarith
  have hC1 : (1 - 2 * a) * C ≤ C := by
    apply mul_le_of_le_one_left (by rw [hC]; positivity)
    linarith
  nlinarith [hsplit, htail, hC1]


/-! ## The bump as an exponential sum -/

/-- The Fourier coefficient of the bump at the integer frequency `m`. -/
private theorem bump_coeff_int (J : ℕ) {a x : ℝ} (c : ℝ) :
    (∫ u in (x - a)..(x + a), eC (c * u)) =
      eC (c * x) * (∫ y in (-a)..a, eC (c * y)) := by
  have h := intervalIntegral.integral_comp_add_left (f := fun u => eC (c * u)) x
    (a := -a) (b := a)
  rw [show (x + -a : ℝ) = x - a by ring, show (x + a : ℝ) = x + a by ring] at h
  rw [← h]
  have hpt : ∀ y : ℝ, eC (c * (x + y)) = eC (c * x) * eC (c * y) := by
    intro y
    rw [← eC_add']
    congr 1
    ring
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul]

private theorem bump_expand (J : ℕ) (a x : ℝ) :
    (((∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) : ℝ) : ℂ) = ∑ p : Fin J × Fin J,
      ((1 / (J : ℂ)) * (∫ y in (-a)..a, eC (((p.2 : ℝ) - (p.1 : ℝ)) * y))) *
        eC (((p.2 : ℝ) - (p.1 : ℝ)) * x) := by
  have hint : ∀ p : Fin J × Fin J,
      IntervalIntegrable (fun u : ℝ => eC (((p.2 : ℝ) - (p.1 : ℝ)) * u))
        MeasureTheory.volume (x - a) (x + a) :=
    fun p => Continuous.intervalIntegrable
      (continuous_eC_mul ((p.2 : ℝ) - (p.1 : ℝ))) _ _
  rw [← intervalIntegral.integral_ofReal]
  have hexp : ∀ u : ℝ, ((((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2) : ℝ) : ℂ) =
      (1 / (J : ℂ)) * ∑ p : Fin J × Fin J, eC (((p.2 : ℝ) - (p.1 : ℝ)) * u) :=
    Kf_expand J
  simp only [hexp, Finset.sum_apply]
  rw [intervalIntegral.integral_const_mul (𝕜 := ℂ) (r := (1 / (J : ℂ)))]
  have hsum : (∫ u in (x - a)..(x + a),
        ∑ p : Fin J × Fin J, eC (((p.2 : ℝ) - (p.1 : ℝ)) * u))
      = ∑ p : Fin J × Fin J, ∫ u in (x - a)..(x + a), eC (((p.2 : ℝ) - (p.1 : ℝ)) * u) :=
    intervalIntegral.integral_finsetSum (fun p _ => hint p)
  rw [hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [bump_coeff_int J ((p.2 : ℝ) - (p.1 : ℝ))]
  ring

/-- The coefficients of the bump expansion have norm at most one. -/
private theorem bump_coeff_norm_le (J : ℕ) (hJ : 1 ≤ J) {a : ℝ} (ha0 : 0 ≤ a) (haJ : 2 * a ≤ J)
    (c : ℝ) :
    ‖(1 / (J : ℂ)) * (∫ y in (-a)..a, eC (c * y))‖ ≤ 1 := by
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hnorm : ‖∫ y in (-a)..a, eC (c * y)‖ ≤ 2 * a := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => eC (c * y)) (a := -a) (b := a)
      (C := 1) (fun y _ => le_of_eq (eC_norm_one (c * y)))
    refine h.trans (le_of_eq ?_)
    rw [one_mul, show |a - -a| = 2 * a from by
      rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring]
  have h1 : ‖(1 / (J : ℂ))‖ = 1 / (J : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [norm_mul, h1]
  have h2 : 1 / (J : ℝ) * (2 * a) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    linarith
  calc 1 / (J : ℝ) * ‖∫ y in (-a)..a, eC (c * y)‖ ≤ 1 / (J : ℝ) * (2 * a) := by
        apply mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ ≤ 1 := h2


/-! ## The flat top

The bump at `a = 3η/2` with `J` chosen from `k, η` is a flat-top trigonometric polynomial
with threshold `(η ^ 2 / 16) ^ k`.  Note the quantifier order: **one** bump per `(k, η)`,
carrying the threshold `(η ^ 2 / 16) ^ k` fixed by `k` and `η`.  Asking for one set of
coefficients that works for every `θ > 0` at once is not satisfiable for `η < 1/4`:
the far set `{x | 2η < distInt x}` is then a nonempty open set, `∀ θ > 0` forces the bump
to vanish on it, and a trigonometric polynomial vanishing on an open set is identically
zero, contradicting `1/2 ≤ g` near the origin. -/

private theorem flat_top_exists (k : ℕ) (η : ℝ) (hη : 0 < η) (hη4 : η < 1 / 4) :
    ∃ (Cc : ℕ) (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ j, ‖c j‖ ≤ (Cc : ℝ)) ∧
      ∃ g : ℝ → ℝ, (∀ x, (g x : ℂ) = ∑ j, c j * eC (α j * x)) ∧
        (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
        (∀ x, g (-x) = g x) ∧ (∀ x, g (x + 1) = g x) ∧
        (∀ x, distInt x ≤ η → 1 / 2 ≤ g x) ∧
        (∀ x, 2 * η < distInt x → g x ≤ (η ^ 2 / 16) ^ k) := by
  set θ : ℝ := (η ^ 2 / 16) ^ k with hθ_eq
  have hθ0 : 0 < θ := by
    rw [hθ_eq]
    have : 0 < η ^ 2 / 16 := by positivity
    positivity
  have hηθ : 0 < η * θ := mul_pos hη hθ0
  have hη2 : 0 < η ^ 2 := by positivity
  -- choose `J` with `J η ^ 2 ≥ 2` and `3 ≤ J η θ` and `1 ≤ J`
  obtain ⟨J, hJ⟩ := exists_nat_gt (max (2 / η ^ 2) (max (3 / (η * θ)) 1))
  have hJ1 : 1 ≤ J := by
    have h1 : (1 : ℝ) < J := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hJ
    exact le_of_lt (by exact_mod_cast h1)
  have hJa : 2 ≤ (J : ℝ) * η ^ 2 := by
    have h1 : 2 / η ^ 2 < (J : ℝ) := lt_of_le_of_lt (le_max_left _ _) hJ
    rw [div_lt_iff₀ hη2] at h1
    linarith
  have hJb : 3 ≤ (J : ℝ) * η * θ := by
    have h1 : 3 / (η * θ) < (J : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hJ
    rw [div_lt_iff₀ hηθ] at h1
    linarith
  have hJ0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ1
  set a : ℝ := 3 * η / 2 with ha_eq
  have ha0 : 0 < a := by rw [ha_eq]; positivity
  have ha_nn : 0 ≤ a := le_of_lt ha0
  have h2a : 2 * a ≤ 1 := by rw [ha_eq]; linarith
  have ha_le : a ≤ 3 * η / 2 := le_rfl
  have ha2 : a ≤ 2 * η := by rw [ha_eq]; linarith
  have haJ : 2 * a ≤ (J : ℝ) := by
    have : 2 * a = 3 * η := by rw [ha_eq]; ring
    rw [this]
    nlinarith
  -- the Fourier data
  refine ⟨J * J,
    fun j => (1 / (J : ℂ)) *
      (∫ y in (-a)..a, eC (((((finProdFinEquiv (m := J) (n := J)).symm j).2 : ℝ) -
        (((finProdFinEquiv (m := J) (n := J)).symm j).1 : ℝ)) * y)),
    fun j => (((finProdFinEquiv (m := J) (n := J)).symm j).2 : ℝ) -
      (((finProdFinEquiv (m := J) (n := J)).symm j).1 : ℝ), ?_, (fun x : ℝ => (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2))), ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
  · -- coefficient bound
    intro j
    set p : Fin J × Fin J := (finProdFinEquiv (m := J) (n := J)).symm j with hp
    have h := bump_coeff_norm_le J hJ1 ha_nn haJ ((p.2 : ℝ) - (p.1 : ℝ))
    have hle : (1 : ℝ) ≤ ((J * J : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ J * J := by nlinarith
      exact_mod_cast this
    refine h.trans ?_
    exact_mod_cast hle
  · -- exponential sum identity
    intro x
    have hexp := bump_expand J a x
    rw [hexp]
    rw [← Equiv.sum_comp (finProdFinEquiv (m := J) (n := J)).symm]
  · intro x
    exact bump_nonneg J a x ha_nn
  · intro x
    exact bump_le_one J hJ1 ha_nn h2a x
  · intro x
    exact bump_even J a x
  · intro x
    exact bump_periodic J a x
  · -- the good range
    intro x hx
    have h3 : 3 * η / 2 ≤ a := by rw [ha_eq]
    have h := bump_near_one (J := J) hJ1 ha0 hη h2a h3 hx
    have h1 : 1 / ((J : ℝ) * η ^ 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hJa
    linarith
  · -- the far range
    intro x hx
    have h := bump_far (J := J) hJ1 ha0 hη ha2 ha_le hx
    have heq : 2 * a / ((J : ℝ) * η ^ 2) = 3 / ((J : ℝ) * η) := by
      rw [ha_eq]
      field_simp
    have hfin : 3 / ((J : ℝ) * η) ≤ (η ^ 2 / 16) ^ k := by
      have h2 : 3 / ((J : ℝ) * η) ≤ θ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hJb]
      rw [← hθ_eq]
      exact h2
    calc (∫ u in (x - a)..(x + a), ((1 / (J : ℝ)) * ‖(∑ k : Fin J, eC ((k : ℝ) * u))‖ ^ 2)) ≤ 2 * a / ((J : ℝ) * η ^ 2) := h
      _ = 3 / ((J : ℝ) * η) := heq
      _ ≤ (η ^ 2 / 16) ^ k := hfin


/-! ## The product cut-off `χ n = ∏ ξ ∈ Ω, 2 g (ξ n / N)`

The product of the bump over the frequencies of `Ω`, scaled by `2`, is nonnegative, even,
`N`-periodic, at least `1` on the Bohr set `B(Ω, η)` and at most `(η²/8)^|Ω|` off `B(Ω, 2η)`.
The mean clause of `ChiProps` is the one place where the size of the Bohr set enters, so it is
carried as a hypothesis. -/

private theorem prod_le_one_of {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
      have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      exact mul_le_one₀ ha1 (Finset.prod_nonneg hs0) (ih hs0 hs1)

private theorem prod_ge_const {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, C ≤ f i) : C ^ s.card ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have ha' : C ≤ f a := h a (Finset.mem_insert_self a s)
      have hs : ∀ i ∈ s, C ≤ f i := fun i hi => h i (Finset.mem_insert_of_mem hi)
      have ih' : C ^ s.card ≤ ∏ i ∈ s, f i := ih hs
      exact mul_le_mul ha' ih' (pow_nonneg hC _) (le_trans hC ha')

private theorem prod_le_of_mem_le {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ} {θ : ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) {a : ι} (ha : a ∈ s) (hθ : 0 ≤ θ)
    (hfa : f a ≤ θ) : ∏ i ∈ s, f i ≤ θ := by
  classical
  have h0' : ∀ i ∈ s.erase a, 0 ≤ f i := fun i hi => h0 i (Finset.mem_of_mem_erase hi)
  have h1' : ∀ i ∈ s.erase a, f i ≤ 1 := fun i hi => h1 i (Finset.mem_of_mem_erase hi)
  have hprod : ∏ i ∈ s.erase a, f i ≤ 1 := prod_le_one_of _ h0' h1'
  have hnn : 0 ≤ ∏ i ∈ s.erase a, f i := Finset.prod_nonneg h0'
  rw [← Finset.mul_prod_erase s f ha]
  calc f a * ∏ i ∈ s.erase a, f i ≤ θ * 1 := mul_le_mul hfa hprod hnn hθ
    _ = θ := by ring

/-- A `1`-periodic function is periodic with any natural period. -/
private theorem g_add_nat {g : ℝ → ℝ} (h : ∀ x, g (x + 1) = g x) :
    ∀ (m : ℕ) (x : ℝ), g (x + m) = g x := by
  intro m
  induction m with
  | zero => intro x; simp
  | succ m ih =>
      intro x
      rw [show x + ((m + 1 : ℕ) : ℝ) = (x + m) + 1 by push_cast; ring, h, ih]

private theorem prod_nonneg_of_bump {Ω : Finset ℕ} {N : ℕ} {g : ℝ → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (n : ℤ) : 0 ≤ ∏ ξ ∈ Ω, 2 * g ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) :=
  Finset.prod_nonneg (fun ξ _ => by
    have h := h0 ((ξ : ℝ) * (n : ℝ) / (N : ℝ)); linarith)

private theorem prod_ge_one_of_bohr {Ω : Finset ℕ} {N : ℕ} {η : ℝ} {g : ℝ → ℝ}
    (hgood : ∀ x, distInt x ≤ η → 1 / 2 ≤ g x) {n : ℤ}
    (hnB : ∀ ξ ∈ Ω, distInt ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) ≤ η) :
    1 ≤ ∏ ξ ∈ Ω, 2 * g ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) := by
  have h1 : ∀ ξ ∈ Ω, (1 : ℝ) ≤ 2 * g ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) := by
    intro ξ hξ
    have h := hgood _ (hnB ξ hξ)
    linarith
  have := prod_ge_const Ω (zero_le_one : (0 : ℝ) ≤ 1) h1
  simpa using this

private theorem prod_far_le {Ω : Finset ℕ} {N : ℕ} {η θ : ℝ} {g : ℝ → ℝ} (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ 1) (hfar : ∀ x, 2 * η < distInt x → g x ≤ θ) (hθ0 : 0 ≤ θ)
    {n : ℤ} (hbad : ∃ ξ ∈ Ω, 2 * η < distInt ((ξ : ℝ) * (n : ℝ) / (N : ℝ))) :
    ∏ ξ ∈ Ω, 2 * g ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) ≤ (2 : ℝ) ^ Ω.card * θ := by
  obtain ⟨ξ₀, hξ₀, hfar₀⟩ := hbad
  have hsplit : ∏ ξ ∈ Ω, 2 * g ((ξ : ℝ) * (n : ℝ) / (N : ℝ))
      = (2 : ℝ) ^ Ω.card * ∏ ξ ∈ Ω, g ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    simp
  have hfa : g ((ξ₀ : ℝ) * (n : ℝ) / (N : ℝ)) ≤ θ := hfar _ hfar₀
  have hgood : ∏ ξ ∈ Ω, g ((ξ : ℝ) * (n : ℝ) / (N : ℝ)) ≤ θ :=
    prod_le_of_mem_le Ω (fun ξ _ => h0 _) (fun ξ _ => h1 _) hξ₀ hθ0 hfa
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left hgood (by positivity)

/-- **`ChiProps` for the product cut-off**, from the properties of the bump and the size of the Bohr set. -/
private theorem chiProps_prod {N : ℕ} (hN : 0 < N) {Ω : Finset ℕ} {η : ℝ} {g : ℝ → ℝ}
    (hgnonneg : ∀ x, 0 ≤ g x) (hgle1 : ∀ x, g x ≤ 1) (hgeven : ∀ x, g (-x) = g x)
    (hgper : ∀ x, g (x + 1) = g x) (hggood : ∀ x, distInt x ≤ η → 1 / 2 ≤ g x)
    {θ : ℝ} (hθ0 : 0 < θ) (hgbad : ∀ x, 2 * η < distInt x → g x ≤ θ)
    (hθ : (2 : ℝ) ^ Ω.card * θ ≤ (η ^ 2 / 8) ^ Ω.card)
    (hmean : (η / 2) ^ Ω.card
      ≤ (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ) / ((N : ℕ) : ℝ)) :
    ChiProps N Ω η (fun n => ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)))) := by
  have hNpos : (0 : ℝ) < ((N : ℕ) : ℝ) := by exact_mod_cast hN
  have hNne : ((N : ℝ)) ≠ 0 := hNpos.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact prod_nonneg_of_bump hgnonneg n
  · intro n
    refine Finset.prod_congr rfl (fun ξ _ => ?_)
    rw [show (ξ : ℝ) * ((-n : ℤ) : ℝ) / ((N : ℕ) : ℝ)
        = -((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)) by push_cast; ring, hgeven]
  · intro n
    refine Finset.prod_congr rfl (fun ξ _ => ?_)
    have harg : (ξ : ℝ) * ((n + (N : ℤ) : ℤ) : ℝ) / ((N : ℕ) : ℝ)
        = ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)) + (ξ : ℝ) := by
      push_cast
      field_simp
    rw [harg, g_add_nat hgper ξ ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))]
  · intro n _ hnB
    exact prod_ge_one_of_bohr hggood (fun ξ hξ => hnB ξ hξ)
  · intro n _ hnB
    have hnB' : ∃ ξ ∈ Ω, 2 * η < distInt ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)) := by
      by_contra hcon
      push Not at hcon
      exact hnB (by simpa [Bohr] using hcon)
    refine (prod_far_le hgnonneg hgle1 hgbad hθ0.le hnB').trans hθ
  · -- the mean clause
    have hstep : ∀ n ∈ (range N).filter (fun n => n ∈ Bohr N Ω η),
        (1 : ℝ) ≤ ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * ((n : ℕ) : ℝ) / ((N : ℕ) : ℝ))) := by
      intro n hn
      have hnB : n ∈ Bohr N Ω η := (Finset.mem_filter.mp hn).2
      exact prod_ge_one_of_bohr hggood (fun ξ hξ => hnB ξ hξ)
    have hnn : ∀ n ∈ range N,
        (0 : ℝ) ≤ ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))) :=
      fun n _ => prod_nonneg_of_bump hgnonneg (n : ℤ)
    unfold chiNorm
    simp only [Int.cast_natCast]
    have h1 : (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ)
        ≤ ∑ n ∈ range N, ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))) := by
      have hsum1 : (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ)
          = ∑ n ∈ (range N).filter (fun n => n ∈ Bohr N Ω η), (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum1]
      refine le_trans (Finset.sum_le_sum (fun n hn => hstep n hn)) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun n _ _ => hnn n ‹n ∈ range N›)
    have h3 : (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ) / ((N : ℕ) : ℝ)
        ≤ ((N : ℝ))⁻¹ * ∑ n ∈ range N,
          ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

/-! ## Fourier complexity of the product cut-off

The following seven lemmas are copied from `results/Teravainen2016-MainInputs-wip-prior-20261105.lean`
(session 20261105T1044Z), unchanged apart from the line wrapping of this file: a product of
exponential sums is an exponential sum, the term count multiplies, and padding `Fin m` to
`Fin M` finishes `FourierComplexityLE`. -/

private theorem prod_eC {ι : Type*} [Fintype ι] (z : ι → ℝ) : ∏ i, eC (z i) = eC (∑ i, z i) := by
  classical
  simp only [eC]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

/-- **A product of exponential sums is an exponential sum.**  With one factor per `i : ι`,
`d` terms per factor, frequencies `α i j` scaled by `β i`, the product expands over the
`d ^ |ι|`-fold index set `ι → Fin d`; the linear term of the product is the sum of the
individual linear terms. -/

private theorem prod_expSum {ι : Type*} [Fintype ι] {d : ℕ}
    (c : ι → Fin d → ℂ) (α : ι → Fin d → ℝ) (β : ι → ℝ) (x : ℝ) :
    ∏ i, (∑ j, c i j * eC (α i j * (β i * x)))
      = ∑ t : (ι → Fin d), (∏ i, c i (t i)) * eC ((∑ i, α i (t i) * β i) * x) := by
  classical
  rw [show (∏ i, ∑ j : Fin d, c i j * eC (α i j * (β i * x)))
      = ∏ i, ∑ j ∈ (univ : Finset (Fin d)), c i j * eC (α i j * (β i * x)) from rfl]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  have harg : (∑ i, α i (t i) * (β i * x)) = (∑ i, α i (t i) * β i) * x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.prod_mul_distrib, prod_eC, harg]

/-- The product of exponential sums in the shape `FourierComplexityLE` asks for: the index
set `ι → Fin d` reindexed as `Fin (d ^ |ι|)`, coefficients of norm at most the number of
terms. -/

private theorem exists_expSum_prod {ι : Type*} [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    (c : ι → Fin d → ℂ) (α : ι → Fin d → ℝ) (β : ι → ℝ) (hc : ∀ i j, ‖c i j‖ ≤ 1) :
    ∃ (C : Fin (d ^ Fintype.card ι) → ℂ) (A : Fin (d ^ Fintype.card ι) → ℝ),
      (∀ j, ‖C j‖ ≤ ((d ^ Fintype.card ι : ℕ) : ℝ)) ∧
      ∀ x : ℝ,
        ∏ i, (∑ j, c i j * eC (α i j * (β i * x))) = ∑ j, C j * eC (A j * x) := by
  classical
  have hcard : Fintype.card (ι → Fin d) = d ^ Fintype.card ι := by
    rw [Fintype.card_pi]
    simp
  let e : (ι → Fin d) ≃ Fin (d ^ Fintype.card ι) :=
    (Fintype.equivFin (ι → Fin d)).trans (finCongr hcard)
  refine ⟨fun j => ∏ i, c i ((e.symm j) i),
    fun j => ∑ i, α i ((e.symm j) i) * β i, ?_, ?_⟩
  · intro j
    have h1 : ‖∏ i, c i ((e.symm j) i)‖ ≤ 1 :=
      le_trans (Finset.norm_prod_le _ _)
        (prod_le_one_of Finset.univ (fun i _ => norm_nonneg _) (fun i _ => hc i _))
    have h2 : (1 : ℝ) ≤ ((d ^ Fintype.card ι : ℕ) : ℝ) := by
      have h3 : (1 : ℝ) ≤ ((d : ℕ) : ℝ) := by exact_mod_cast hd
      have h4 : (1 : ℝ) ^ Fintype.card ι ≤ ((d : ℕ) : ℝ) ^ Fintype.card ι :=
        pow_le_pow_left₀ (by norm_num) h3 _
      simpa using h4
    linarith
  · intro x
    rw [prod_expSum]
    refine Fintype.sum_equiv e _ _ (fun t => ?_)
    simp only [Equiv.symm_apply_apply]

private theorem prod_le_const {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ} (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∀ i ∈ s, f i ≤ C) (hC : 0 ≤ C) : ∏ i ∈ s, f i ≤ C ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      have h0a : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
      have h1a : f a ≤ C := h1 a (Finset.mem_insert_self a s)
      have h0s : ∀ i ∈ s, 0 ≤ f i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
      have h1s : ∀ i ∈ s, f i ≤ C := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
      have ih' : ∏ i ∈ s, f i ≤ C ^ s.card := ih h0s h1s
      exact mul_le_mul h1a ih' (Finset.prod_nonneg h0s) hC

/-- One small factor makes the whole product small. -/

private theorem exists_expSum_prod_le {ι : Type*} [Fintype ι] {d : ℕ} (_hd : 1 ≤ d) {C : ℝ} (hC : 0 ≤ C)
    (c : ι → Fin d → ℂ) (α : ι → Fin d → ℝ) (β : ι → ℝ) (hc : ∀ i j, ‖c i j‖ ≤ C) :
    ∃ (C' : Fin (d ^ Fintype.card ι) → ℂ) (A : Fin (d ^ Fintype.card ι) → ℝ),
      (∀ j, ‖C' j‖ ≤ C ^ Fintype.card ι) ∧
      ∀ x : ℝ,
        ∏ i, (∑ j, c i j * eC (α i j * (β i * x))) = ∑ j, C' j * eC (A j * x) := by
  classical
  have hcard : Fintype.card (ι → Fin d) = d ^ Fintype.card ι := by
    rw [Fintype.card_pi]
    simp
  let e : (ι → Fin d) ≃ Fin (d ^ Fintype.card ι) :=
    (Fintype.equivFin (ι → Fin d)).trans (finCongr hcard)
  refine ⟨fun j => ∏ i, c i ((e.symm j) i),
    fun j => ∑ i, α i ((e.symm j) i) * β i, ?_, ?_⟩
  · intro j
    calc ‖∏ i, c i ((e.symm j) i)‖ ≤ ∏ i, ‖c i ((e.symm j) i)‖ := Finset.norm_prod_le _ _
      _ ≤ C ^ Fintype.card ι := by
          have h := prod_le_const Finset.univ (f := fun i => ‖c i ((e.symm j) i)‖) (C := C)
            (fun i _ => norm_nonneg _) (fun i _ => hc i _) hC
          simpa using h
  · intro x
    rw [prod_expSum]
    refine Fintype.sum_equiv e _ _ (fun t => ?_)
    simp only [Equiv.symm_apply_apply]

/-- Pad an exponential sum to a larger number of terms by adding zero coefficients. -/

private theorem fourierComplexityLE_of_fin_le {χ : ℤ → ℝ} {m M : ℕ} (h : m ≤ M) (c : Fin m → ℂ)
    (α : Fin m → ℝ) (hc : ∀ j, ‖c j‖ ≤ (M : ℝ))
    (hsum : ∀ n : ℤ, (χ n : ℂ) = ∑ j, c j * eC (α j * (n : ℝ))) :
    FourierComplexityLE χ M := by
  classical
  have key : ∀ n : ℤ,
      (∑ j : Fin M, (if hj : (j : ℕ) < m then c ⟨(j : ℕ), hj⟩ else 0)
          * eC ((if hj : (j : ℕ) < m then α ⟨(j : ℕ), hj⟩ else 0) * (n : ℝ)))
        = ∑ i : Fin m, c i * eC (α i * (n : ℝ)) := by
    intro n
    set F : ℕ → ℂ := fun j =>
      (if hj : j < m then c ⟨j, hj⟩ else 0) * eC ((if hj : j < m then α ⟨j, hj⟩ else 0) * (n : ℝ))
      with hF
    have h1 : (∑ j : Fin M, (if hj : (j : ℕ) < m then c ⟨(j : ℕ), hj⟩ else 0)
          * eC ((if hj : (j : ℕ) < m then α ⟨(j : ℕ), hj⟩ else 0) * (n : ℝ)))
        = ∑ j ∈ Finset.range M, F j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => F j) M]
    have h2 : (∑ i : Fin m, c i * eC (α i * (n : ℝ))) = ∑ j ∈ Finset.range m, F j := by
      have e1 : (∑ i : Fin m, c i * eC (α i * (n : ℝ))) = ∑ i : Fin m, F (i : ℕ) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : (i : ℕ) < m := i.isLt
        simp only [hF, dif_pos hi]
      rw [e1, Fin.sum_univ_eq_sum_range (fun j => F j) m]
    have h3 : (∑ j ∈ Finset.range M, F j) = ∑ j ∈ Finset.range m, F j := by
      refine Eq.symm ?_
      refine Finset.sum_subset (Finset.range_subset_range.mpr h) ?_
      intro j _ hj'
      have hj'' : ¬ j < m := by simpa using hj'
      simp only [hF, dif_neg hj'', zero_mul]
    rw [h1, h3, h2]
  refine ⟨fun j => if hj : (j : ℕ) < m then c ⟨(j : ℕ), hj⟩ else 0,
    fun j => if hj : (j : ℕ) < m then α ⟨(j : ℕ), hj⟩ else 0, ?_, ?_⟩
  · intro j
    dsimp only
    by_cases hj : (j : ℕ) < m
    · rw [dif_pos hj]
      exact hc _
    · rw [dif_neg hj]
      simp
  · intro n
    rw [hsum]
    exact (key n).symm

/-- A product of terms each at least `C ≥ 0` is at least `C ^ card`. -/

private theorem fourierComplexityLE_chi {k d : ℕ} (hd : 1 ≤ d) (c : Fin d → ℂ) (α : Fin d → ℝ)
    (hc : ∀ j, ‖c j‖ ≤ (d : ℝ)) {g : ℝ → ℝ}
    (hg : ∀ x, (g x : ℂ) = ∑ j, c j * eC (α j * x))
    {Ω : Finset ℕ} (hΩ : Ω.card ≤ k) (N : ℕ) :
    FourierComplexityLE
      (fun n => ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)))) ((2 * d) ^ k) := by
  classical
  have hcardι : Fintype.card {x // x ∈ Ω} = Ω.card := by simp
  obtain ⟨C', A, hC', hsum⟩ := exists_expSum_prod_le (ι := {x // x ∈ Ω}) (d := d) hd
    (C := 2 * (d : ℝ)) (by positivity)
    (fun (i : {x // x ∈ Ω}) j => 2 * c j) (fun (i : {x // x ∈ Ω}) j => α j)
    (fun (i : {x // x ∈ Ω}) => (i.1 : ℝ) / ((N : ℕ) : ℝ))
    (fun i j => by
      rw [norm_mul]
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h2]
      nlinarith [hc j])
  have hkey : ∀ n : ℤ,
      (((∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)))) : ℝ) : ℂ)
        = ∑ j : Fin (d ^ Fintype.card {x // x ∈ Ω}), C' j * eC (A j * (n : ℝ)) := by
    intro n
    have h0 : (((∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ)))) : ℝ) : ℂ)
        = ∏ ξ ∈ Ω, ((2 : ℂ) * ((g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))) : ℂ)) := by
      push_cast
      ring
    have h1 : (∏ ξ ∈ Ω, ((2 : ℂ) * ((g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))) : ℂ)))
        = ∏ i : {x // x ∈ Ω},
            (∑ j, (2 * c j) * eC (α j * (((i.1 : ℝ) / ((N : ℕ) : ℝ)) * (n : ℝ)))) := by
      rw [← Finset.prod_attach Ω
        (f := fun ξ => (2 : ℂ) * ((g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))) : ℂ))]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [hg, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have harg : α j * ((i.1 : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))
          = α j * (((i.1 : ℝ) / ((N : ℕ) : ℝ)) * (n : ℝ)) := by ring
      rw [harg]
      ring
    rw [h0, h1]
    exact hsum ((n : ℤ) : ℝ)
  -- the term count: `d ^ Ω.card ≤ (2 * d) ^ k`
  have hle : d ^ Fintype.card {x // x ∈ Ω} ≤ (2 * d) ^ k := by
    rw [hcardι]
    have hnat : d ^ Ω.card ≤ (2 * d) ^ k := by
      have h1 : d ^ Ω.card ≤ d ^ k := Nat.pow_le_pow_right hd hΩ
      have h2 : d ^ k ≤ (2 * d) ^ k := Nat.pow_le_pow_left (by omega) k
      exact le_trans h1 h2
    exact hnat
  refine fourierComplexityLE_of_fin_le (m := d ^ Fintype.card {x // x ∈ Ω}) (M := (2 * d) ^ k)
    hle C' A (fun j => ?_) hkey
  -- coefficient bound
  refine le_trans (hC' j) ?_
  rw [hcardι]
  have hnat : (2 * d) ^ Ω.card ≤ (2 * d) ^ k := by
    have h1 : (2 * d) ^ Ω.card ≤ (2 * d) ^ k := Nat.pow_le_pow_right (by omega) hΩ
    exact h1
  have hcast : (((2 * d) ^ Ω.card : ℕ) : ℝ) ≤ (((2 * d) ^ k : ℕ) : ℝ) := by
    exact_mod_cast hnat
  simpa [Nat.cast_pow] using hcast


/-! ## Leaf 1 from the two inputs

`ChiExists` follows from (a) the flat top of `flat_top_exists` -- in the `θ`-fixed form, one
bump per `(k, η)` with threshold `(η ^ 2 / 16) ^ k` -- and (b) the size of the Bohr set, which
is the only analytic input left.  For `η ≥ 1 / 4` the constant `1` is a cut-off, because every
point is within `1/2` of an integer, so the smallness clause of `ChiProps` is vacuous. -/

private theorem fourierComplexity_one_one : FourierComplexityLE (fun _ : ℤ => (1 : ℝ)) 1 := by
  refine ⟨fun _ => 1, fun _ => 0, fun _ => ?_, fun n => ?_⟩
  · simp
  · simp [eC]

/-- `ChiProps` for the constant `1` when `2 η ≥ 1 / 2`: the smallness clause is vacuous. -/
private theorem chiProps_one_of_quarter (N : ℕ) (hN : 0 < N) (Ω : Finset ℕ) {η : ℝ} (_hη : 0 < η)
    (_hηq : 1 / 4 ≤ η) (hcard : (η / 2) ^ Ω.card ≤ 1) : ChiProps N Ω η (fun _ => 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun _ => zero_le_one, fun _ => rfl, fun _ => rfl, fun _ _ _ => le_rfl, ?_, ?_⟩
  · intro n _ hnb
    exfalso
    apply hnb
    intro ξ _
    have h := distInt_le_half (((ξ : ℝ) * (n : ℝ)) / ((N : ℕ) : ℝ))
    linarith
  · unfold chiNorm
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [inv_mul_cancel₀ hN0.ne']
    exact hcard

/-- **Leaf 1 from a flat top and the Bohr-set count.** -/
private theorem chiExists_of_flatTop_and_bohr
    (hflat : ∀ (k : ℕ) (η : ℝ), 0 < η → η < 1 / 4 →
      ∃ (d : ℕ) (c : Fin d → ℂ) (α : Fin d → ℝ) (g : ℝ → ℝ),
        1 ≤ d ∧ (∀ j, ‖c j‖ ≤ (d : ℝ)) ∧
        (∀ x, (g x : ℂ) = ∑ j, c j * eC (α j * x)) ∧
        (∀ x, 0 ≤ g x) ∧ (∀ x, g x ≤ 1) ∧
        (∀ x, g (-x) = g x) ∧ (∀ x, g (x + 1) = g x) ∧
        (∀ x, distInt x ≤ η → 1 / 2 ≤ g x) ∧
        (∀ x, 2 * η < distInt x → g x ≤ (η ^ 2 / 16) ^ k))
    (hbohr : ∀ (N : ℕ) (Ω : Finset ℕ) (η : ℝ), 1 ≤ N → 0 < η → η ≤ 1 / 2 →
      (∀ ξ ∈ Ω, ξ < N) →
      (η / 2) ^ Ω.card * (N : ℝ) ≤ (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ)) :
    ChiExists := by
  intro k η hη hη'
  rcases lt_or_ge η (1 / 4) with hsmall | hbig
  · -- the flat-top regime
    obtain ⟨d, c, α, g, hd, hc, hg, hg0, hg1, hgsym, hgper, hggood, hgbad⟩ := hflat k η hη hsmall
    refine ⟨(2 * d) ^ k, fun N hN Ω hΩ hk => ?_⟩
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hNle : 1 ≤ N := hN
    have hηpos : 0 < η := hη
    have hηhalf : η ≤ 1 / 2 := le_of_lt hη'
    have hbohr' := hbohr N Ω η hNle hηpos hηhalf (fun ξ hξ => by
      have := hΩ hξ
      simpa using this)
    have hmean : (η / 2) ^ Ω.card
        ≤ (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ) / ((N : ℕ) : ℝ) := by
      rw [le_div_iff₀ hN0]
      linarith [hbohr']
    have hθ0 : 0 < (η ^ 2 / 16) ^ k := by
      have : 0 < η ^ 2 / 16 := by positivity
      positivity
    have hθ : (2 : ℝ) ^ Ω.card * (η ^ 2 / 16) ^ k ≤ (η ^ 2 / 8) ^ Ω.card := by
      have hsq : η ^ 2 ≤ 1 / 16 := by nlinarith [hη, hsmall]
      have hbase1 : η ^ 2 / 8 ≤ 1 := by linarith
      have hstep1 : (2 : ℝ) ^ Ω.card * (η ^ 2 / 16) ^ k
          ≤ (2 : ℝ) ^ k * (η ^ 2 / 16) ^ k :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) (by positivity)
      have hstep2 : (2 : ℝ) ^ k * (η ^ 2 / 16) ^ k = (η ^ 2 / 8) ^ k := by
        rw [← mul_pow]
        congr 1
        ring
      have hstep3 : (η ^ 2 / 8) ^ k ≤ (η ^ 2 / 8) ^ Ω.card :=
        pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ η ^ 2 / 8) hbase1 hk
      calc (2 : ℝ) ^ Ω.card * (η ^ 2 / 16) ^ k
          ≤ (2 : ℝ) ^ k * (η ^ 2 / 16) ^ k := hstep1
        _ = (η ^ 2 / 8) ^ k := hstep2
        _ ≤ (η ^ 2 / 8) ^ Ω.card := hstep3
    refine ⟨fun n => ∏ ξ ∈ Ω, (2 * g ((ξ : ℝ) * (n : ℝ) / ((N : ℕ) : ℝ))),
      chiProps_prod hN hg0 hg1 hgsym hgper hggood hθ0 hgbad hθ hmean, ?_⟩
    exact fourierComplexityLE_chi hd c α hc hg hk N
  · -- the vacuous regime `η ≥ 1 / 4`
    refine ⟨1, fun N hN Ω hΩ hk => ?_⟩
    have hcard : (η / 2) ^ Ω.card ≤ 1 := by
      have h0 : (0 : ℝ) ≤ η / 2 := by linarith
      have h1 : η / 2 ≤ 1 := by linarith
      simpa using pow_le_pow_left₀ h0 h1 Ω.card
    exact ⟨fun _ => 1, chiProps_one_of_quarter N hN Ω hη hbig hcard,
      fourierComplexity_one_one⟩


/-- **Leaf 1 reduces to the size of the Bohr set alone.**  With the flat top proved above, the
only input left for `paper_smooth_cutoff_input : ChiExists` is the count
`(η / 2) ^ |Ω| * N ≤ |B(Ω, η)|`. -/
private theorem chiExists_of_bohr
    (hbohr : ∀ (N : ℕ) (Ω : Finset ℕ) (η : ℝ), 1 ≤ N → 0 < η → η ≤ 1 / 2 →
      (∀ ξ ∈ Ω, ξ < N) →
      (η / 2) ^ Ω.card * (N : ℝ) ≤ (((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℝ)) :
    ChiExists := by
  refine chiExists_of_flatTop_and_bohr ?_ hbohr
  intro k η hη hη4
  obtain ⟨d, c, α, hc, g, hg, hg0, hg1, hgsym, hgper, hggood, hgbad⟩ :=
    flat_top_exists k η hη hη4
  have hd : 1 ≤ d := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le d) with h | h
    · subst h
      have h1 : (g 0 : ℂ) = 0 := by
        rw [hg 0]
        simp
      have h2 : g 0 = 0 := by exact_mod_cast h1
      have h3 : (1 : ℝ) / 2 ≤ g 0 := hggood 0 (by rw [distInt]; simp; linarith)
      linarith
    · omega
  exact ⟨d, c, α, g, hd, hc, hg, hg0, hg1, hgsym, hgper, hggood, hgbad⟩

/-! ## The size of the Bohr set

Ported from `results/Teravainen2016-MainInputs-wip-prior-20261105.lean` (session 20261105T1044Z),
where it is `bohr_card_lower`: Tao-Vu, *Additive Combinatorics*, Lemma 4.20 (Matomaki-Shao
[15, Lemma 3.1(i)]), by pigeon-holing the torus into `m = floor (1/eta) + 1` boxes per
coordinate.  It introduces no new declaration, so it goes into the lab file unchanged. -/

private theorem distInt_add_int_b (x : ℝ) (k : ℤ) : distInt (x + (k : ℝ)) = distInt x := by
  unfold distInt
  rw [round_add_intCast]
  congr 1
  push_cast
  ring

private theorem distInt_le_self_b {x : ℝ} (hx : 0 ≤ x) : distInt x ≤ x := by
  rcases lt_or_ge x (1 / 2) with h | h
  · have h0 : round x = 0 := by
      rw [round_eq_zero_iff]
      exact ⟨by linarith, h⟩
    unfold distInt
    rw [h0]
    simp only [Int.cast_zero, sub_zero, abs_of_nonneg hx]
    exact le_rfl
  · exact (abs_sub_round x).trans h

private theorem distInt_le_abs_b (x : ℝ) : distInt x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · exact (distInt_le_self_b h).trans (le_abs_self x)
  · rw [← distInt_neg x, ← abs_neg x]
    exact (distInt_le_self_b (by linarith)).trans (le_abs_self _)

private theorem lt_div_succ_mul {x k : ℕ} (hk : 0 < k) : x < (x / k + 1) * k := by
  have h1 : x % k < k := Nat.mod_lt _ hk
  calc x = k * (x / k) + x % k := (Nat.div_add_mod x k).symm
    _ < k * (x / k) + k := by omega
    _ = (x / k + 1) * k := by ring

private theorem abs_sub_mul_lt_of_div_eq {N m a b : ℕ} (hN : 0 < N) (hm : 0 < m)
    (h : a * m / N = b * m / N) : |(a : ℤ) - (b : ℤ)| * (m : ℤ) < (N : ℤ) := by
  set t := a * m / N with ht
  have hh : b * m / N = t := h.symm
  have h1 : t * N ≤ a * m := by rw [ht]; exact Nat.div_mul_le_self _ _
  have h2 : t * N ≤ b * m := by rw [← hh]; exact Nat.div_mul_le_self _ _
  have h3 : a * m < (t + 1) * N := by rw [ht]; exact lt_div_succ_mul hN
  have h4 : b * m < (t + 1) * N := by rw [← hh]; exact lt_div_succ_mul hN
  have i1 : ((t * N : ℕ) : ℤ) ≤ ((a * m : ℕ) : ℤ) := by exact_mod_cast h1
  have i2 : ((t * N : ℕ) : ℤ) ≤ ((b * m : ℕ) : ℤ) := by exact_mod_cast h2
  have i3 : ((a * m : ℕ) : ℤ) < (((t + 1) * N : ℕ) : ℤ) := by exact_mod_cast h3
  have i4 : ((b * m : ℕ) : ℤ) < (((t + 1) * N : ℕ) : ℤ) := by exact_mod_cast h4
  push_cast at i1 i2 i3 i4
  have key : |(a : ℤ) * (m : ℤ) - (b : ℤ) * (m : ℤ)| < (N : ℤ) := by
    rw [abs_lt]
    constructor <;> [skip; skip] <;> nlinarith
  rw [← sub_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ))] at key
  exact key


/-- **Tao–Vu, Additive Combinatorics, Lemma 4.20** (Matomäki–Shao, [15, Lemma 3.1(i)]):
the size of the Bohr set.  Pure pigeon-holing: split the torus into `m = ⌊1/η⌋ + 1` boxes per
coordinate, two multiples of the frequency vector in one box differ by a point of the Bohr set,
and each box difference gives an injection into `Bohr`. -/
private theorem bohr_card_lower (N : ℕ) (Ω : Finset ℕ) (η : ℝ) (hN : 1 ≤ N) (hη : 0 < η)
    (hη' : η ≤ 1 / 2) :
    (η / 2) ^ Ω.card * (N : ℝ) ≤
      ((((range N).filter (fun n => n ∈ Bohr N Ω η)).card : ℕ) : ℝ) := by
  classical
  have hNpos : 0 < N := by omega
  set m : ℕ := ⌊1 / η⌋₊ + 1 with hm_eq
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have hmpos : 0 < m := hm1
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hfloor : 1 / η < (m : ℝ) := by
    have h := Nat.lt_floor_add_one (1 / η)
    simpa [hm_eq] using h
  have hm_le : (m : ℝ) ≤ 2 / η := by
    have h1 : ((⌊1 / η⌋₊ : ℕ) : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / η := by
      rw [le_div_iff₀ hη]; linarith
    have he : (m : ℝ) = ((⌊1 / η⌋₊ : ℕ) : ℝ) + 1 := by simp [hm_eq]
    have h3 : 2 / η = 1 / η + 1 / η := by ring
    rw [he, h3]; linarith
  have hinv : 1 / (m : ℝ) ≤ η := by
    rw [div_le_iff₀ hmR]
    have h : 1 < η * (m : ℝ) := by
      have h' := hfloor
      rw [div_lt_iff₀ hη] at h'
      linarith
    linarith
  -- the box index of the pair (frequency, n)
  set box : ℕ → ℕ → ℕ := fun ξ n => ξ * n % N * m / N with hbox_eq
  have hbox_lt : ∀ ξ n, box ξ n < m := by
    intro ξ n
    have hlt : ξ * n % N < N := Nat.mod_lt _ hNpos
    simp only [hbox_eq]
    rw [Nat.div_lt_iff_lt_mul hNpos]
    calc ξ * n % N * m < N * m := (Nat.mul_lt_mul_right hmpos).mpr hlt
      _ = m * N := by ring
  let key : ℕ → (↥Ω → Fin m) := fun n ξ => ⟨box ξ.1 n, hbox_lt ξ.1 n⟩
  -- pigeon-hole
  have huniv : (Finset.univ : Finset (↥Ω → Fin m)).Nonempty :=
    ⟨fun _ => ⟨0, hmpos⟩, Finset.mem_univ _⟩
  obtain ⟨k0, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (↥Ω → Fin m))
    (fun k => ((range N).filter (fun n => key n = k)).card) huniv
  set F : Finset ℕ := (range N).filter (fun n => key n = k0) with hF_eq
  have hFsub : F ⊆ range N := fun n hn => (Finset.mem_filter.mp hn).1
  have hFmem : ∀ n, n ∈ F ↔ n ∈ range N ∧ key n = k0 := fun n => Finset.mem_filter
  have hNsum : N = ∑ k : (↥Ω → Fin m), ((range N).filter (fun n => key n = k)).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := range N)
      (t := (Finset.univ : Finset (↥Ω → Fin m))) (f := key) (fun n _ => Finset.mem_univ _)
    rw [Finset.card_range] at h
    exact h
  have hsum : (N : ℝ) =
      ∑ k : (↥Ω → Fin m), (((range N).filter (fun n => key n = k)).card : ℝ) := by
    conv_lhs => rw [hNsum]
    push_cast
    rfl
  have hbound : (N : ℝ) ≤ ((m : ℝ) ^ Ω.card) * (F.card : ℝ) := by
    rw [hsum]
    calc ∑ k : (↥Ω → Fin m), (((range N).filter (fun n => key n = k)).card : ℝ)
        ≤ ∑ _k : (↥Ω → Fin m), (F.card : ℝ) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          exact_mod_cast hmax k (Finset.mem_univ k)
      _ = (Fintype.card (↥Ω → Fin m) : ℝ) * (F.card : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((m : ℝ) ^ Ω.card) * (F.card : ℝ) := by
          rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
          push_cast
          rfl
  have hFbound : (η / 2) ^ Ω.card * (N : ℝ) ≤ (F.card : ℝ) := by
    have hdiv : (N : ℝ) / ((m : ℝ) ^ Ω.card) ≤ (F.card : ℝ) := by
      rw [div_le_iff₀ (pow_pos hmR _), mul_comm]
      exact hbound
    refine le_trans ?_ hdiv
    have hbase : η / 2 ≤ 1 / (m : ℝ) := by
      have hmul : η * (m : ℝ) ≤ 2 := by
        have := mul_le_mul_of_nonneg_left hm_le (le_of_lt hη)
        have hsub : η * (2 / η) = 2 := by field_simp
        linarith
      rw [le_div_iff₀ hmR]
      linarith
    have hp : (η / 2) ^ Ω.card ≤ (1 / (m : ℝ)) ^ Ω.card :=
      pow_le_pow_left₀ (by positivity) hbase _
    calc (η / 2) ^ Ω.card * (N : ℝ) ≤ (1 / (m : ℝ)) ^ Ω.card * N :=
          mul_le_mul_of_nonneg_right hp (by positivity)
      _ = (N : ℝ) / ((m : ℝ) ^ Ω.card) := by
          rw [div_pow, one_pow]; ring
  refine hFbound.trans ?_
  -- the injection `n ↦ (n + (N - n0)) % N` from the maximal fibre into the Bohr set
  have hpos : 0 < F.card := by
    have h0 : (0 : ℕ) ∈ range N := Finset.mem_range.mpr hNpos
    have hle : ((range N).filter (fun n => key n = key 0)).card ≤ F.card :=
      hmax (key 0) (Finset.mem_univ _)
    have h1 : 0 < ((range N).filter (fun n => key n = key 0)).card :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨h0, rfl⟩⟩
    omega
  obtain ⟨n0, hn0⟩ := Finset.card_pos.mp hpos
  have hn0lt : n0 < N := Finset.mem_range.mp (hFsub hn0)
  have hk0 : key n0 = k0 := ((hFmem n0).mp hn0).2
  have hexp : ∀ n ∈ F, n < N ∧ key n = key n0 := by
    intro n hn
    obtain ⟨hr, hk⟩ := (hFmem n).mp hn
    exact ⟨Finset.mem_range.mp hr, by rw [hk, hk0]⟩
  have hFBnat : F.card ≤ ((range N).filter (fun n => n ∈ Bohr N Ω η)).card := by
    refine Finset.card_le_card_of_injOn (fun n => (n + (N - n0)) % N) ?_ ?_
    · intro n hn
      obtain ⟨hnlt, hkey⟩ := hexp n hn
      have hplt : (n + (N - n0)) % N < N := Nat.mod_lt _ hNpos
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hplt, ?_⟩
      intro ξ hξ
      -- the two residues of `ξ * n` and `ξ * n0` lie in the same box
      have hboxeq : box ξ n = box ξ n0 := by
        have hcon := congrFun hkey ⟨ξ, hξ⟩
        have hval := congrArg Fin.val hcon
        simpa [key] using hval
      have hclose : |((ξ * n % N : ℕ) : ℤ) - ((ξ * n0 % N : ℕ) : ℤ)| * (m : ℤ) < (N : ℤ) :=
        abs_sub_mul_lt_of_div_eq hNpos hmpos hboxeq
      -- write `ξ p / N = (a - b) / N + an integer`, with `a = ξ n % N`, `b = ξ n0 % N`, `p` the residue
      set p : ℕ := (n + (N - n0)) % N with hp_eq
      set a : ℕ := ξ * n % N with ha_eq
      set b : ℕ := ξ * n0 % N with hb_eq
      have hpn : ∃ t : ℤ, ((p : ℕ) : ℤ) = ((n : ℕ) : ℤ) - ((n0 : ℕ) : ℤ) + t * (N : ℤ) := by
        set q : ℕ := (n + (N - n0)) / N with hq_eq
        have hdm : N * q + p = n + (N - n0) := by
          rw [hp_eq, hq_eq]
          exact Nat.div_add_mod _ _
        have hcast : ((n + (N - n0) : ℕ) : ℤ) = (n : ℤ) + ((N : ℤ) - (n0 : ℤ)) := by
          have hsub : ((N - n0 : ℕ) : ℤ) = (N : ℤ) - (n0 : ℤ) :=
            Nat.cast_sub (by omega : n0 ≤ N)
          push_cast
          rw [hsub]
        have hdmZ : (N : ℤ) * (q : ℤ) + (p : ℤ) = (n : ℤ) + ((N : ℤ) - (n0 : ℤ)) := by
          rw [← hcast]; exact_mod_cast hdm
        refine ⟨1 - (q : ℤ), ?_⟩
        linear_combination hdmZ
      obtain ⟨t, ht⟩ := hpn
      have han : (ξ : ℤ) * (n : ℤ) = (N : ℤ) * ((ξ * n / N : ℕ) : ℤ) + (a : ℤ) := by
        have hdm : N * (ξ * n / N) + ξ * n % N = ξ * n := Nat.div_add_mod _ _
        have hd2 : ((N * (ξ * n / N) + ξ * n % N : ℕ) : ℤ) = ((ξ * n : ℕ) : ℤ) := by rw [hdm]
        have expand : ((N * (ξ * n / N) + ξ * n % N : ℕ) : ℤ)
            = (N : ℤ) * ((ξ * n / N : ℕ) : ℤ) + ((ξ * n % N : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_mul]
        rw [expand, ← ha_eq] at hd2
        have hc : ((ξ * n : ℕ) : ℤ) = (ξ : ℤ) * (n : ℤ) := by simp only [Nat.cast_mul]
        rw [hc] at hd2
        linarith
      have hbn : (ξ : ℤ) * (n0 : ℤ) = (N : ℤ) * ((ξ * n0 / N : ℕ) : ℤ) + (b : ℤ) := by
        have hdm : N * (ξ * n0 / N) + ξ * n0 % N = ξ * n0 := Nat.div_add_mod _ _
        have hd2 : ((N * (ξ * n0 / N) + ξ * n0 % N : ℕ) : ℤ) = ((ξ * n0 : ℕ) : ℤ) := by rw [hdm]
        have expand : ((N * (ξ * n0 / N) + ξ * n0 % N : ℕ) : ℤ)
            = (N : ℤ) * ((ξ * n0 / N : ℕ) : ℤ) + ((ξ * n0 % N : ℕ) : ℤ) := by
          simp only [Nat.cast_add, Nat.cast_mul]
        rw [expand, ← hb_eq] at hd2
        have hc : ((ξ * n0 : ℕ) : ℤ) = (ξ : ℤ) * (n0 : ℤ) := by simp only [Nat.cast_mul]
        rw [hc] at hd2
        linarith
      -- the integer `t'` with `ξ p / N = (a - b) / N + t'`
      have hkey2 : ∃ t' : ℤ, (ξ : ℝ) * (p : ℝ) / (N : ℝ)
          = ((a : ℝ) - (b : ℝ)) / (N : ℝ) + (t' : ℝ) := by
        refine ⟨(ξ : ℤ) * t + ((ξ * n / N : ℕ) : ℤ) - ((ξ * n0 / N : ℕ) : ℤ), ?_⟩
        have hN0 : (N : ℝ) ≠ 0 := by positivity
        field_simp
        -- reduce to an ℤ identity
        have : (ξ : ℤ) * (p : ℤ) = ((a : ℤ) - (b : ℤ)) +
            (N : ℤ) * ((ξ : ℤ) * t + ((ξ * n / N : ℕ) : ℤ) - ((ξ * n0 / N : ℕ) : ℤ)) := by
          linear_combination (ξ : ℤ) * ht + han - hbn
        have hcast2 := congrArg (fun z : ℤ => (z : ℝ)) this
        push_cast at hcast2 ⊢
        linarith
      obtain ⟨t', ht'⟩ := hkey2
      rw [ht']
      have hdist : distInt (((a : ℝ) - (b : ℝ)) / (N : ℝ) + (t' : ℝ))
          = distInt (((a : ℝ) - (b : ℝ)) / (N : ℝ)) := distInt_add_int_b _ _
      rw [hdist]
      have hNa : (0 : ℝ) < (N : ℝ) := by positivity
      refine le_trans (distInt_le_abs_b _) ?_
      rw [abs_div, abs_of_pos hNa, div_le_iff₀ hNa]
      have habs : |((a : ℝ) - (b : ℝ))| * (m : ℝ) < (N : ℝ) := by
        have h2 : ((|(a : ℤ) - (b : ℤ)| * (m : ℤ) : ℤ) : ℝ) < ((N : ℤ) : ℝ) := by
          exact_mod_cast hclose
        push_cast at h2
        exact h2
      have hlt : |((a : ℝ) - (b : ℝ))| * (m : ℝ) / (m : ℝ) < (N : ℝ) / (m : ℝ) := by
        rw [div_lt_div_iff_of_pos_right hmR]
        exact habs
      have heq : |((a : ℝ) - (b : ℝ))| * (m : ℝ) / (m : ℝ) = |((a : ℝ) - (b : ℝ))| := by
        field_simp
      have hle : (N : ℝ) / (m : ℝ) ≤ (N : ℝ) * η := by
        have h1 : (1 : ℝ) ≤ η * (m : ℝ) := by
          have h' := mul_le_mul_of_nonneg_right hinv (le_of_lt hmR)
          rw [one_div] at h'
          rwa [inv_mul_cancel₀ (ne_of_gt hmR)] at h'
        rw [div_le_iff₀ hmR]
        nlinarith [h1, show (0 : ℝ) < (N : ℝ) by positivity]
      calc |((a : ℝ) - (b : ℝ))| = |((a : ℝ) - (b : ℝ))| * (m : ℝ) / (m : ℝ) := heq.symm
        _ ≤ (N : ℝ) / (m : ℝ) := le_of_lt hlt
        _ ≤ (N : ℝ) * η := hle
        _ = η * N := by ring
    · intro a1 ha1 b1 hb1 hab
      have ha1' : a1 < N := (hexp a1 ha1).1
      have hb1' : b1 < N := (hexp b1 hb1).1
      have hN0 : 0 < N := hNpos
      -- both are congruent mod N and lie in `[0, 2N)`
      have hma : (a1 + (N - n0)) % N = (b1 + (N - n0)) % N := hab
      have ha2 : a1 + (N - n0) < 2 * N := by omega
      have hb2 : b1 + (N - n0) < 2 * N := by omega
      have hca := Nat.mod_eq_of_lt ha2
      have hcb := Nat.mod_eq_of_lt hb2
      -- `x % N = y % N` for `x, y < 2N` implies `x = y`
      have hmod : (a1 + (N - n0)) ≡ (b1 + (N - n0)) [MOD N] := by
        rw [Nat.ModEq, hma]
      have := Nat.ModEq.add_right_cancel' (N - n0) hmod
      exact Nat.ModEq.eq_of_lt_of_lt this ha1' hb1'

  exact_mod_cast hFBnat

/-- **Leaf 1**: `paper_smooth_cutoff_input`, with the Bohr count supplied. -/
private theorem chiExists_proved : ChiExists :=
  chiExists_of_bohr (fun N Ω η hN hη hη' _ => bohr_card_lower N Ω η hN hη hη')

/-- Page 11, separation of the shorter interval from the bump centre five twelfths. -/
theorem half_interval_separation {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hout : ¬ (1 / 3 < x ∧ x < 1 / 2)) :
    1 / 24 < distInt (x - 5 / 12) := by
  by_cases hx : 0 ≤ x - 5 / 12
  · rw [distInt_eq_min hx (by linarith)]
    have hbig : 1 / 2 ≤ x := by
      by_contra h
      exact hout ⟨by linarith, by linarith⟩
    exact lt_min (by linarith) (by linarith)
  · rw [← distInt_neg (x - 5 / 12), distInt_eq_min (by linarith) (by linarith)]
    have hsmall : x ≤ 1 / 3 := by
      by_contra h
      exact hout ⟨by linarith, by linarith⟩
    exact lt_min (by linarith) (by linarith)

private theorem fejer_integral_le_of_away {m : ℕ} (hm : 1 ≤ m) {h c d : ℝ}
    (hh : 0 < h) (hcd : c ≤ d) (haway : ∀ u ∈ Set.Icc c d, h ≤ distInt u) :
    (∫ u in c..d, (1 / (m : ℝ)) * ‖∑ k : Fin m, eC ((k : ℝ) * u)‖ ^ 2) ≤
      (d - c) / ((m : ℝ) * (2 * h) ^ 2) := by
  have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hcd
    ((continuous_Kf m).intervalIntegrable c d) intervalIntegrable_const
    (fun u hu => Kf_le_of_away m hm hh (haway u hu))
  simpa only [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, one_mul] using hle

/-- Page 11. Integrating the Fejér kernel over a trimmed interval gives a Fourier test
with explicit complexity, an inner plateau and a uniform exterior bound. -/
theorem half_interval_bump_quantitative (m N : ℕ) (hm : 1 ≤ m) (hN : 0 < N)
    (h : ℝ) (hh : 0 < h) (hh' : h ≤ 1 / 24) :
    ∃ ψ : ℤ → ℝ, FourierComplexityLE ψ (m * m) ∧ (∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1) ∧
      (∀ n : ℤ, |(n : ℝ) / N - 5 / 12| ≤ 1 / 12 - 2 * h →
        1 - 1 / ((m : ℝ) * (2 * h) ^ 2) ≤ ψ n) ∧
      (∀ n : ℕ, n < N → n ∉ half N → ψ n ≤ 1 / ((m : ℝ) * (2 * h) ^ 2)) := by
  let a : ℝ := 1 / 12 - h
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : 2 * a ≤ 1 := by dsimp [a]; linarith
  let x (n : ℤ) : ℝ := (n : ℝ) / N - 5 / 12
  let ψ (n : ℤ) : ℝ :=
    ∫ u in (x n - a)..(x n + a), (1 / (m : ℝ)) * ‖∑ k : Fin m, eC ((k : ℝ) * u)‖ ^ 2
  refine ⟨ψ, ?_, fun n => ⟨bump_nonneg m a (x n) ha.le, bump_le_one m hm ha.le ha' (x n)⟩,
    ?_, ?_⟩
  · let phase (p : Fin m × Fin m) : ℝ := (p.2 : ℝ) - (p.1 : ℝ)
    let c (p : Fin m × Fin m) : ℂ :=
      (1 / (m : ℂ)) * ∫ u in (-a)..a, eC (phase p * u)
    let e : Fin m × Fin m ≃ Fin (m * m) := finProdFinEquiv
    refine ⟨fun i => c (e.symm i) * eC (-(phase (e.symm i) * (5 / 12))),
      fun i => phase (e.symm i) / N, ?_, ?_⟩
    · intro i
      rw [norm_mul, eC_norm_one, mul_one]
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc := bump_coeff_norm_le m hm ha.le (ha'.trans hmR) (phase (e.symm i))
      exact hc.trans (by exact_mod_cast (show 1 ≤ m * m from Nat.mul_pos hm hm))
    · intro n
      change (ψ n : ℂ) = _
      rw [show (ψ n : ℂ) = ∑ p : Fin m × Fin m, c p * eC (phase p * x n) from
        bump_expand m a (x n)]
      refine Fintype.sum_equiv e _ _ (fun p => ?_)
      simp only [Equiv.symm_apply_apply]
      rw [mul_assoc (c p), ← eC_add']
      congr 2
      dsimp [x]
      ring
  · intro n hn
    have hclose : distInt (x n) ≤ a - h := by
      have := (distInt_le_abs_b (x n)).trans hn
      dsimp [a]
      linarith
    have haway (u : ℝ) (hu : u ∈ Set.Icc (x n + a) (x n - a + 1)) :
        h ≤ distInt u := by
      have hra : a - h < a := by linarith
      have h₁ := distInt_ge_of_near_int hclose hra (by linarith : a ≤ 1 / 2 + (a - h))
        hu.1 hu.2
      linarith
    have htail := fejer_integral_le_of_away hm hh (by linarith : x n + a ≤ x n - a + 1) haway
    have htail' : (∫ u in (x n + a)..(x n - a + 1),
          (1 / (m : ℝ)) * ‖∑ k : Fin m, eC ((k : ℝ) * u)‖ ^ 2) ≤
          1 / ((m : ℝ) * (2 * h) ^ 2) := by
      refine htail.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      linarith
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (bump_int' m a (x n)) ((continuous_Kf m).intervalIntegrable (x n + a) (x n - a + 1))
    change ψ n + _ = _ at hsplit
    rw [Kf_interval_one m hm (x n - a)] at hsplit
    linarith
  · intro n hn hnot
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hz0 : 0 ≤ (n : ℝ) / N := by positivity
    have hz1 : (n : ℝ) / N ≤ 1 :=
      (div_le_one hNr).mpr (by exact_mod_cast hn.le)
    have hout : ¬ (1 / 3 < (n : ℝ) / N ∧ (n : ℝ) / N < 1 / 2) := by
      intro hmem
      refine hnot (mem_filter.mpr ⟨mem_range.mpr hn, ?_, ?_⟩)
      · linarith [(lt_div_iff₀ hNr).mp hmem.1]
      · linarith [(div_lt_iff₀ hNr).mp hmem.2]
    have hsep : 1 / 12 ≤ distInt (x n) := by
      have hx : x n = (n : ℝ) / N - 5 / 12 := by simp [x]
      by_cases hsign : 0 ≤ x n
      · rw [distInt_eq_min hsign (by linarith)]
        have hr : 1 / 2 ≤ (n : ℝ) / N := by
          by_contra! hr
          exact hout ⟨by linarith, hr⟩
        exact le_min (by linarith) (by linarith)
      · rw [← distInt_neg (x n), distInt_eq_min (by linarith) (by linarith)]
        have hl : (n : ℝ) / N ≤ 1 / 3 := by
          by_contra! hl
          exact hout ⟨hl, by linarith⟩
        exact le_min (by linarith) (by linarith)
    have haway (u : ℝ) (hu : u ∈ Set.Icc (x n - a) (x n + a)) : h ≤ distInt u := by
      have habs : |x n - u| ≤ a := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have := distInt_le_distInt_add_abs u (x n)
      dsimp [a] at habs
      linarith
    refine (fejer_integral_le_of_away hm hh (by linarith : x n - a ≤ x n + a) haway).trans
      (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith

#print axioms fejer_integral_le_of_away
#print axioms half_interval_bump_quantitative

/-- Page 11, the elementary bump for the shorter interval route.
Its Fourier complexity is independent of N and its tail is uniformly at most epsilon.
The polynomial has a small tail rather than exact compact support. -/
theorem half_interval_bump (ε : ℝ) (hε : 0 < ε) :
    ∃ Cc : ℕ, ∀ N : ℕ, 0 < N → ∃ ψ : ℤ → ℝ,
      FourierComplexityLE ψ Cc ∧
      (∀ n, 0 ≤ ψ n ∧ ψ n ≤ 1) ∧
      (∀ n : ℤ, |(n : ℝ) / N - 5 / 12| ≤ 1 / 48 → 1 / 2 ≤ ψ n) ∧
      (∀ n : ℕ, n < N → n ∉ half N → ψ n ≤ ε) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 : ℝ) / 36864 < 1)
  obtain ⟨d, c, α, hc, g, hg, hg0, hg1, hgsym, hgper, hgood, hfar⟩ :=
    flat_top_exists k (1 / 48) (by norm_num) (by norm_num)
  refine ⟨d, fun N hN => ⟨fun n => g ((n : ℝ) / N - 5 / 12), ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨fun j => c j * eC (-(α j * (5 / 12))), fun j => α j / N, ?_, ?_⟩
    · intro j
      simpa only [norm_mul, eC_norm_one, mul_one] using hc j
    · intro n
      rw [hg]
      apply Finset.sum_congr rfl
      intro j hj
      rw [mul_assoc, ← eC_add']
      congr 2
      ring
  · intro n
    exact ⟨hg0 _, hg1 _⟩
  · intro n hn
    exact hgood _ ((distInt_le_abs_b _).trans hn)
  · intro n hn hnout
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hx0 : 0 ≤ (n : ℝ) / N := div_nonneg (Nat.cast_nonneg n) hNr.le
    have hx1 : (n : ℝ) / N ≤ 1 := (div_le_one hNr).mpr (by exact_mod_cast hn.le)
    have hout : ¬ (1 / 3 < (n : ℝ) / N ∧ (n : ℝ) / N < 1 / 2) := by
      intro hx
      apply hnout
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, ?_⟩
      have hleft := (lt_div_iff₀ hNr).mp hx.1
      have hright := (div_lt_iff₀ hNr).mp hx.2
      constructor <;> nlinarith
    have hsep := half_interval_separation hx0 hx1 hout
    have htail := hfar ((n : ℝ) / N - 5 / 12) (by norm_num at hsep ⊢; exact hsep)
    change g ((n : ℝ) / N - 5 / 12) ≤ ε
    apply htail.trans
    norm_num at hk ⊢
    exact hk.le

/-- Display 2.2, bounded Fourier complexity gives a uniform pointwise bound. -/
theorem fourierComplexity_abs_le {χ : ℤ → ℝ} {Cc : ℕ}
    (hχ : FourierComplexityLE χ Cc) (n : ℤ) : |χ n| ≤ (Cc : ℝ) ^ 2 := by
  obtain ⟨c, α, hc, hrep⟩ := hχ
  have hn : ‖(χ n : ℂ)‖ ≤ (Cc : ℝ) ^ 2 := by
    rw [hrep n]
    calc ‖∑ j, c j * eC (α j * (n : ℝ))‖
        ≤ ∑ j, ‖c j * eC (α j * (n : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin Cc, (Cc : ℝ) := by
        apply Finset.sum_le_sum
        intro j hj
        simpa only [norm_mul, eC_norm_one, mul_one] using hc j
      _ = (Cc : ℝ) ^ 2 := by simp [pow_two]
  simpa only [Complex.norm_real, Real.norm_eq_abs] using hn

/-- Page 11, a uniform weighted tail bound for the shorter interval bump.
The total mass premise is explicit and supplies the needed analytic input. -/
theorem half_interval_weighted_tail (N Cc : ℕ) (f : ℕ → ℝ) (χ ψ : ℤ → ℝ)
    (t : ℤ) {ε K : ℝ} (hε : 0 ≤ ε) (hf : ∀ n, 0 ≤ f n)
    (hχ0 : ∀ n, 0 ≤ χ n) (hχ : FourierComplexityLE χ Cc)
    (htail : ∀ n : ℕ, n < N → n ∉ half N → ψ n ≤ ε)
    (hmass : ∑ n ∈ range N, f n ≤ K * N) :
    ∑ n ∈ (range N).filter (fun n => n ∉ half N), f n * χ (t - n) * ψ n
      ≤ ε * (Cc : ℝ) ^ 2 * K * N := by
  let S := (range N).filter (fun n => n ∉ half N)
  have hpoint : ∀ n ∈ S, f n * χ (t - n) * ψ n ≤ (ε * (Cc : ℝ) ^ 2) * f n := by
    intro n hn
    obtain ⟨hn, hnout⟩ := mem_filter.mp hn
    have h1 := mul_le_mul_of_nonneg_left (htail n (mem_range.mp hn) hnout)
      (mul_nonneg (hf n) (hχ0 (t - (n : ℤ))))
    have h2 := mul_le_mul_of_nonneg_left ((le_abs_self (χ (t - n))).trans (fourierComplexity_abs_le hχ (t - (n : ℤ))))
      (hf n)
    have h3 := mul_le_mul_of_nonneg_right h2 hε
    nlinarith
  calc ∑ n ∈ S, f n * χ (t - n) * ψ n
      ≤ ∑ n ∈ S, (ε * (Cc : ℝ) ^ 2) * f n := sum_le_sum hpoint
    _ = (ε * (Cc : ℝ) ^ 2) * ∑ n ∈ S, f n := (mul_sum _ _ _).symm
    _ ≤ (ε * (Cc : ℝ) ^ 2) * ∑ n ∈ range N, f n :=
      mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hf n)) (by positivity)
    _ ≤ (ε * (Cc : ℝ) ^ 2) * (K * N) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = ε * (Cc : ℝ) ^ 2 * K * N := by ring

#print axioms half_interval_separation
#print axioms half_interval_bump
#print axioms fourierComplexity_abs_le
#print axioms half_interval_weighted_tail

/-- Page 11, localization to the shorter interval from a bumped lower bound.
The total mass and bumped prime lower bounds remain explicit premises. -/
theorem half_interval_lower_of_bump (N Cc : ℕ) (f : ℕ → ℝ) (χ ψ : ℤ → ℝ)
    (t : ℤ) {ε K A : ℝ} (hε : 0 ≤ ε) (hf : ∀ n, 0 ≤ f n)
    (hχ0 : ∀ n, 0 ≤ χ n) (hχ : FourierComplexityLE χ Cc)
    (hψ1 : ∀ n : ℕ, n < N → ψ n ≤ 1)
    (htail : ∀ n : ℕ, n < N → n ∉ half N → ψ n ≤ ε)
    (hmass : ∑ n ∈ range N, f n ≤ K * N)
    (hlower : A + ε * (Cc : ℝ) ^ 2 * K * N ≤
      ∑ n ∈ range N, f n * χ (t - n) * ψ n) :
    A ≤ ∑ n ∈ half N, f n * χ (t - n) := by
  have hsub : half N ⊆ range N := filter_subset _ _
  have hins : (range N).filter (fun n => n ∈ half N) = half N := by
    ext n
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
  have hsplit := sum_filter_add_sum_filter_not (s := range N)
    (p := fun n => n ∈ half N) (f := fun n => f n * χ (t - n) * ψ n)
  rw [hins] at hsplit
  have hfirst : (∑ n ∈ half N, f n * χ (t - n) * ψ n) ≤
      ∑ n ∈ half N, f n * χ (t - n) := by
    apply sum_le_sum
    intro n hn
    have h := mul_le_mul_of_nonneg_left (hψ1 n (mem_range.mp (hsub hn)))
      (mul_nonneg (hf n) (hχ0 (t - n)))
    simpa only [mul_one] using h
  have htail' := half_interval_weighted_tail N Cc f χ ψ t hε hf hχ0 hχ htail hmass
  linarith

#print axioms half_interval_lower_of_bump

/-- Matomaki Shao Section 4, the dense pair count inside the quarter intervals. -/
theorem ternary_dense_pair_lower (N a : ℕ) (hN : 200 ≤ N)
    (ha0 : N ≤ 10 * a) (ha1 : 5 * a ≤ 2 * N) (g₂ g₃ : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hg₂ : ∀ n, 0 ≤ g₂ n) (hg₃ : ∀ n, 0 ≤ g₃ n)
    (hl₂ : ∀ n, N ≤ 4 * n → 2 * n < N → δ ≤ g₂ n)
    (hl₃ : ∀ n, N ≤ 4 * n → 2 * n < N → δ ≤ g₃ n) :
    δ ^ 2 * N / 50 ≤ ∑ k ∈ range N, g₂ k * g₃ ((N + 2 * N - a - k) % N) := by
  let S := Ico ((N - a) / 2) ((N - a) / 2 + N / 25)
  have hwindow : ∀ k ∈ S,
      k < N ∧ N ≤ 4 * k ∧ 2 * k < N ∧
      N ≤ 4 * (N - a - k) ∧ 2 * (N - a - k) < N := by
    intro k hk
    obtain ⟨hk0, hk1⟩ := mem_Ico.mp hk
    omega
  have hsub : S ⊆ range N := fun k hk => mem_range.mpr (hwindow k hk).1
  have hcard : (N : ℝ) / 50 ≤ (S.card : ℝ) := by
    have hnat : N ≤ 50 * (N / 25) := by omega
    have hcast : (N : ℝ) ≤ 50 * (N / 25 : ℕ) := by exact_mod_cast hnat
    have hs : S.card = N / 25 := by simp [S]
    rw [hs]
    linarith
  have hpoint : ∀ k ∈ S, δ ^ 2 ≤ g₂ k * g₃ ((N + 2 * N - a - k) % N) := by
    intro k hk
    obtain ⟨hkN, hk0, hk1, hj0, hj1⟩ := hwindow k hk
    have hsmall : N - a - k < N := by omega
    have he : N + 2 * N - a - k = 2 * N + (N - a - k) := by omega
    have hmod : (N + 2 * N - a - k) % N = N - a - k := by
      rw [he]
      simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hsmall]
    rw [hmod, pow_two]
    exact mul_le_mul (hl₂ k hk0 hk1) (hl₃ _ hj0 hj1) hδ (hg₂ k)
  calc δ ^ 2 * N / 50 = δ ^ 2 * ((N : ℝ) / 50) := by ring
    _ ≤ δ ^ 2 * (S.card : ℝ) := mul_le_mul_of_nonneg_left hcard (sq_nonneg δ)
    _ = ∑ _k ∈ S, δ ^ 2 := by simp [mul_comm]
    _ ≤ ∑ k ∈ S, g₂ k * g₃ ((N + 2 * N - a - k) % N) := sum_le_sum hpoint
    _ ≤ ∑ k ∈ range N, g₂ k * g₃ ((N + 2 * N - a - k) % N) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => mul_nonneg (hg₂ k) (hg₃ _))

/-- Matomaki Shao Section 4, a dense triple lower bound before the Fourier error terms. -/
theorem ternary_dense_lower (N : ℕ) (hN : 200 ≤ N) (f₁ g₂ g₃ : ℕ → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hf₁ : ∀ n, 0 ≤ f₁ n) (hg₂ : ∀ n, 0 ≤ g₂ n) (hg₃ : ∀ n, 0 ≤ g₃ n)
    (hl₂ : ∀ n, N ≤ 4 * n → 2 * n < N → δ ≤ g₂ n)
    (hl₃ : ∀ n, N ≤ 4 * n → 2 * n < N → δ ≤ g₃ n)
    (hmass : δ * N ≤ ∑ n ∈ (range N).filter (fun n => N ≤ 10 * n ∧ 5 * n ≤ 2 * N), f₁ n) :
    δ ^ 3 / 50 ≤ conv3 N f₁ g₂ g₃ N := by
  let D := (range N).filter (fun n => N ≤ 10 * n ∧ 5 * n ≤ 2 * N)
  let R : ℝ := δ ^ 2 * N / 50
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hpoint : ∀ n ∈ D, R * f₁ n ≤
      ∑ k ∈ range N, f₁ n * g₂ k * g₃ ((N + 2 * N - n - k) % N) := by
    intro n hn
    obtain ⟨_, hn0, hn1⟩ := mem_filter.mp hn
    have h := mul_le_mul_of_nonneg_left
      (ternary_dense_pair_lower N n hN hn0 hn1 g₂ g₃ hδ hg₂ hg₃ hl₂ hl₃) (hf₁ n)
    calc R * f₁ n = f₁ n * (δ ^ 2 * N / 50) := by dsimp [R]; ring
      _ ≤ f₁ n * ∑ k ∈ range N, g₂ k * g₃ ((N + 2 * N - n - k) % N) := h
      _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro k hk; ring
  have htotal : (δ ^ 3 / 50) * (N : ℝ) ^ 2 ≤
      ∑ n ∈ range N, ∑ k ∈ range N, f₁ n * g₂ k * g₃ ((N + 2 * N - n - k) % N) := by
    calc (δ ^ 3 / 50) * (N : ℝ) ^ 2 = R * (δ * N) := by dsimp [R]; ring
      _ ≤ R * ∑ n ∈ D, f₁ n := mul_le_mul_of_nonneg_left hmass hR
      _ = ∑ n ∈ D, R * f₁ n := mul_sum _ _ _
      _ ≤ ∑ n ∈ D, ∑ k ∈ range N, f₁ n * g₂ k * g₃ ((N + 2 * N - n - k) % N) := sum_le_sum hpoint
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun n _ _ => sum_nonneg (fun k _ => mul_nonneg (mul_nonneg (hf₁ n) (hg₂ k)) (hg₃ _)))
  unfold conv3
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
  exact htotal

#print axioms ternary_dense_pair_lower
#print axioms ternary_dense_lower

example : (1 : ℝ) / 50 ≤ conv3 200 (fun _ => 4) (fun _ => 1) (fun _ => 1) 200 := by
  have hcard : ((range 200).filter (fun n => 200 ≤ 10 * n ∧ 5 * n ≤ 2 * 200)).card = 61 := by decide
  have hmass : (1 : ℝ) * 200 ≤ ∑ n ∈ (range 200).filter
      (fun n => 200 ≤ 10 * n ∧ 5 * n ≤ 2 * 200), (4 : ℝ) := by
    simp only [sum_const, hcard, nsmul_eq_mul]
    norm_num
  simpa only [one_pow] using ternary_dense_lower 200 (by decide) (fun _ => 4) (fun _ => 1) (fun _ => 1)
    (by norm_num : (0 : ℝ) ≤ 1) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by norm_num) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) hmass

example : (1 : ℝ) ≤ ∑ n ∈ half 12, (1 : ℝ) := by
  let ψ : ℤ → ℝ := fun n => if n = 5 then 1 else 0
  have hψ : ∀ n : ℕ, n < 12 → ψ n ≤ 1 := by
    intro n hn
    dsimp [ψ]
    split_ifs <;> norm_num
  have htail : ∀ n : ℕ, n < 12 → n ∉ half 12 → ψ n ≤ 0 := by
    intro n hn hout
    by_cases he : n = 5
    · subst n
      exact (hout (by norm_num [half])).elim
    · have he' : (n : ℤ) ≠ 5 := by exact_mod_cast he
      simp [ψ, he']
  have hmass : ∑ n ∈ range 12, (1 : ℝ) ≤ 1 * 12 := by norm_num
  have hlower : (1 : ℝ) + 0 * (1 : ℝ) ^ 2 * 1 * 12 ≤
      ∑ n ∈ range 12, (1 : ℝ) * 1 * ψ n := by
    norm_num [ψ, sum_range_succ]
    exact ⟨5, by norm_num⟩
  simpa only [one_mul] using half_interval_lower_of_bump 12 1 (fun _ => 1) (fun _ => 1) ψ 0
    (by norm_num : (0 : ℝ) ≤ 0) (fun _ => by norm_num) (fun _ => by norm_num)
    fourierComplexity_one hψ htail hmass (by simpa using hlower)

/-- A Fejér test for the fixed width version of the rotation problem on
pages 44 and 45. The finite Fourier expansion has an explicit diagonal. -/
theorem fejer_test_data {m : ℕ} (hm : 1 ≤ m) :
    ∃ F : ℝ → ℝ, (∀ x, 0 ≤ F x) ∧
      (∀ x, (F x : ℂ) = (1/(m:ℂ))*∑ p : Fin m × Fin m,
        eC (((p.2:ℝ)-(p.1:ℝ))*x)) ∧
      ∀ {x ε : ℝ}, 0 < ε → ε ≤ distInt x → F x ≤ 1/((m:ℝ)*(2*ε)^2) := by
  exact ⟨_,Kf_nonneg m,Kf_expand m,fun hε h => Kf_le_of_away m hm hε h⟩

end Teravainen2016_chiExists

/-- LEAF. Page 6, the cutoff existence quoted from Matomaki and Shao Lemma 3.1.
CONDITIONAL ON that published cutoff construction. -/
theorem paper_smooth_cutoff_input : ChiExists := chiExists_proved

/-
Private helper block copied from LeanLab.Teravainen2016.WeightedPrimeSplit
(local lab branch state 2026-12-16, assembly section lines 2112-2350, 0 sorry there).
It reduces Prop32On R to the inline Section 5 inputs and introduces no definitions.
-/
section Teravainen2016_wps_helpers

open Finset
open scoped Classical

/-- `(log N)^r` is eventually at most `√N / K`. -/
private theorem wps_eventually_log_rpow_le_sqrt (K r : ℝ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → K * Real.log N ^ r ≤ Real.sqrt N := by
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have h := ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0 : ℝ) < 1 / 2)).bound hc)
  have h' := tendsto_natCast_atTop_atTop.eventually h
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp h'
  refine ⟨N₁, fun N hN => ?_⟩
  have hb := hN₁ N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : Real.sqrt N = (N : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hN0 _)] at hb
  rw [hsq]
  have hK1 : 0 < |K| + 1 := by positivity
  calc K * Real.log N ^ r ≤ |K| * |Real.log N ^ r| := by
        calc K * Real.log N ^ r ≤ |K * Real.log N ^ r| := le_abs_self _
          _ = |K| * |Real.log N ^ r| := abs_mul _ _
    _ ≤ (|K| + 1) * |Real.log N ^ r| := by
        apply mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * (N : ℝ) ^ ((1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hb hK1.le
    _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by field_simp

/-- Splitting into residue classes `c₀ ∈ 𝒬 ⊆ [0, Q)` loses nothing for nonnegative terms. -/
private theorem wps_sum_residue_le (s 𝒬 : Finset ℕ) (Q : ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ c ∈ 𝒬, ∑ n ∈ s.filter (fun n => n % Q = c), f n ≤ ∑ n ∈ s, f n := by
  have h1 : ∑ c ∈ 𝒬, ∑ n ∈ s.filter (fun n => n % Q = c), f n =
      ∑ n ∈ s.filter (fun n => n % Q ∈ 𝒬), f n := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s.filter (fun n => n % Q ∈ 𝒬)) (t := 𝒬)
      (g := fun n => n % Q) (fun n hn => (mem_filter.mp hn).2)]
    apply sum_congr rfl
    intro c hc
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, rfl⟩; exact ⟨⟨hn, hc⟩, rfl⟩
    · rintro ⟨⟨hn, -⟩, h⟩; exact ⟨hn, h⟩
  rw [h1]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => hf n)



set_option maxHeartbeats 1000000 in
/-- Reduction of `Prop32On R` (and thus `Prop32`/`Prop32Half`) to the inline
Section 5 inputs: a residue-class set `QR` in `range Q`, Proposition 5.1 (`h51`),
Lemma 5.2 (`h52`), Lemma 5.3 (`h53`) and nonemptiness (`hne`).  No new definitions. -/
private theorem wps_prop32On_of_split
    (QR : ℕ → ℤ → ℤ → Finset ℕ)
    (hQRsub : ∀ Q W b, QR Q W b ⊆ range Q)
    (R : ℕ → Finset ℕ)
    (hR : ∀ N : ℕ, ∃ m : ℕ, ∀ n ∈ R N, n ≠ m → (N : ℝ) / 3 < n ∧ (n : ℝ) < 2 * N / 3)
    (h51 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ B : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) → FourierComplexityLE χ Cc →
      ∀ N : ℕ, N₀ ≤ N → ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log N ^ B ∧
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QR Q (WW J w) b,
        δ₁ * ((Q : ℝ) / #(QR Q (WW J w) b)) *
            (∑ n ∈ (R N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
          Real.log N ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / WW J w) ^ ((3 : ℝ) / 2) *
            ∑ n ∈ ((R N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
              (fun n => n % Q = c₀), χ (t - n))
    (h52 : ∃ C' : ℝ, 0 < C' ∧ ∀ (Cc : ℕ) (χ : ℤ → ℝ), (∀ n, 0 ≤ χ n) → FourierComplexityLE χ Cc →
      ∀ N Q : ℕ, 1 ≤ Q → 6 * Q ^ 2 ≤ N → ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ range Q → 𝒬.Nonempty →
      ∀ η₀ : ℝ, 0 < η₀ → (∀ q a : ℕ, q ∣ Q → q ≠ 1 → 0 < a → a.Coprime q →
          ‖∑ c₀ ∈ 𝒬, eC ((a : ℝ) * c₀ / q)‖ ≤ η₀ * #𝒬) →
      ∀ t : ℤ, (∑ n ∈ R N, χ (t - n)) - C' * (η₀ * (Cc : ℝ) ^ 2 * N + Q * (Cc : ℝ) ^ 2 * Real.sqrt N) ≤
        (Q : ℝ) / #𝒬 * ∑ c₀ ∈ 𝒬, ∑ n ∈ (R N).filter (fun n => n % Q = c₀), χ (t - n))
    (h53 : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q q a : ℕ, 1 ≤ Q → q ∣ Q → q ≠ 1 → 0 < a → a.Coprime q →
        ‖∑ c₀ ∈ QR Q (WW J w) b, eC ((a : ℝ) * c₀ / q)‖ ≤
          (w : ℝ) ^ (-(1 : ℝ) / 2) * #(QR Q (WW J w) b))
    (hne : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → (QR Q (WW J w) b).Nonempty) :
    Prop32On R := by
  obtain ⟨δ₁, hδ₁, H51⟩ := h51
  obtain ⟨C', hC', H52⟩ := h52
  refine ⟨δ₁, C' + 3, hδ₁, by linarith, ?_⟩
  intro Cc J w hJ hw hCw
  obtain ⟨B, HB⟩ := H51 Cc
  have hw1 : (1 : ℝ) ≤ w := by
    have : (1 : ℝ) ≤ wBig := Real.one_le_rpow (by norm_num) (by positivity)
    linarith
  have hw0 : (0 : ℝ) < w := by linarith
  set u : ℝ := (w : ℝ) ^ ((1 : ℝ) / 3) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hw0 _
  have hε : 0 < 1 / u := by positivity
  obtain ⟨N₀', HN⟩ := HB J w hJ hw hCw (1 / u) hε
  obtain ⟨N₁, A1⟩ := wps_eventually_log_rpow_le_sqrt (C' * (Cc : ℝ) ^ 2 * u) (B : ℝ)
  obtain ⟨N₂, A2⟩ := wps_eventually_log_rpow_le_sqrt (Real.sqrt 6) (B : ℝ)
  obtain ⟨N₃, A3⟩ := wps_eventually_log_rpow_le_sqrt ((Cc : ℝ) ^ 2 * u / δ₁) ((3 : ℝ) / 2)
  refine ⟨max (max N₀' 1) (max N₁ (max N₂ N₃)), ?_⟩
  intro χ hχ0 hχC b hb0 hbW hamen N hN t ht1 ht2
  have hN0' : N₀' ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1' : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN₂ : N₂ ≤ N := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  have hNN₃ : N₃ ≤ N := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hN
  obtain ⟨Q, hQ1, hQB, HQ⟩ := HN χ hχ0 hχC N hN0'
  set W : ℤ := WW J w with hW
  set 𝒬 := QR Q W b with h𝒬
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  have hNr0 : (0 : ℝ) ≤ N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hNr
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have h𝒬ne : 𝒬.Nonempty := hne J w hJ hw b hamen Q hQ1
  have h𝒬pos : (0 : ℝ) < #𝒬 := by exact_mod_cast h𝒬ne.card_pos
  have hsqN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr0
  have hsqN1 : Real.sqrt N ≤ N := by
    have h1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hNr
    nlinarith
  have hlogB : Real.log N ^ (B : ℝ) = Real.log N ^ B := Real.rpow_natCast _ _
  -- 6 Q² ≤ N
  have h6 : 6 * Q ^ 2 ≤ N := by
    have a2 := A2 N hNN₂
    rw [hlogB] at a2
    have hp0 : 0 ≤ Real.log N ^ B := pow_nonneg hlog0 _
    have hs6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
    have : (6 : ℝ) * Q ^ 2 ≤ N := by
      have hQ2 : (Q : ℝ) ^ 2 ≤ (Real.log N ^ B) ^ 2 := pow_le_pow_left₀ (by linarith) hQB 2
      have hsq0 : 0 ≤ Real.sqrt 6 * Real.log N ^ B := by positivity
      have := mul_self_le_mul_self hsq0 a2
      nlinarith
    exact_mod_cast this
  -- Lemma 5.3 supplies the premise of Lemma 5.2 with `η₀ = w^{-1/2}`.
  have hη : (0 : ℝ) < (w : ℝ) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hw0 _
  have H2 := H52 Cc χ hχ0 hχC N Q hQ1 h6 𝒬 (hQRsub Q W b) h𝒬ne _ hη
    (fun q a hq hq1 ha hco => h53 J w hJ hw b hamen Q q a hQ1 hq hq1 ha hco) t
  -- sum Proposition 5.1 over `c₀ ∈ 𝒬`
  have htabs : |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  set wt : ℝ := Real.log N ^ ((3 : ℝ) / 2) *
    ((Nat.totient W.toNat : ℝ) / W) ^ ((3 : ℝ) / 2) with hwt
  set T : ℕ → ℝ := fun c => ∑ n ∈ (R N).filter (fun n => n % Q = c), χ (t - n) with hT
  set G : ℝ := ∑ n ∈ (R N).filter (fun n : ℕ => Good (W * (n : ℤ) + b)), χ (t - n) with hG
  have hsum : ∑ c ∈ 𝒬, δ₁ * ((Q : ℝ) / #𝒬) * (T c - 1 / u * N / Q) ≤
      ∑ c ∈ 𝒬, wt * ∑ n ∈ ((R N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c), χ (t - n) :=
    sum_le_sum (fun c hc => HQ b hb0 hbW hamen t htabs c hc)
  have hW1 : (1 : ℤ) ≤ W := hamen.1
  have hWr : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
  have hphi0 : (0 : ℝ) ≤ (Nat.totient W.toNat : ℝ) / W := by positivity
  have hphi1 : (Nat.totient W.toNat : ℝ) / W ≤ 1 := by
    rw [div_le_one (by linarith)]
    have h1 : (Nat.totient W.toNat : ℝ) ≤ (W.toNat : ℝ) := by
      exact_mod_cast Nat.totient_le _
    have h2 : ((W.toNat : ℕ) : ℝ) = (W : ℝ) := by
      have : ((W.toNat : ℕ) : ℤ) = W := Int.toNat_of_nonneg (by linarith)
      exact_mod_cast this
    linarith
  have hwt0 : 0 ≤ wt := mul_nonneg (Real.rpow_nonneg hlog0 _) (Real.rpow_nonneg hphi0 _)
  have hwtle : wt ≤ Real.log N ^ ((3 : ℝ) / 2) := by
    have := Real.rpow_le_one hphi0 hphi1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    calc wt ≤ Real.log N ^ ((3 : ℝ) / 2) * 1 :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hlog0 _)
      _ = _ := mul_one _
  have hL : ∑ c ∈ 𝒬, δ₁ * ((Q : ℝ) / #𝒬) * (T c - 1 / u * N / Q) =
      δ₁ * ((Q : ℝ) / #𝒬 * ∑ c ∈ 𝒬, T c - 1 / u * N) := by
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul]
    field_simp
  have hRgt : ∑ c ∈ 𝒬, wt * ∑ n ∈ ((R N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c), χ (t - n) ≤ wt * G := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (wps_sum_residue_le _ 𝒬 Q (fun n => χ (t - n)) (fun n => hχ0 _)) hwt0
  -- boundary point
  obtain ⟨m, hm⟩ := hR N
  have hχb : ∀ n, χ n ≤ (Cc : ℝ) ^ 2 := fun n => (le_abs_self _).trans
    (fourierComplexity_abs_le hχC n)
  have hF : wt * G - wt * (Cc : ℝ) ^ 2 ≤ ∑ n ∈ R N, fW W b N n * χ (t - n) := by
    have hpt : ∀ n ∈ R N, wt * (if Good (W * (n : ℤ) + b) then χ (t - n) else 0) -
        (if n = m then wt * (Cc : ℝ) ^ 2 else 0) ≤ fW W b N n * χ (t - n) := by
      intro n hn
      by_cases hnm : n = m
      · have hfW : 0 ≤ fW W b N n := by unfold fW; split_ifs <;> [exact hwt0; exact le_refl _]
        have h1 : wt * (if Good (W * (n : ℤ) + b) then χ (t - n) else 0) ≤ wt * (Cc : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hwt0
          split_ifs
          · exact hχb _
          · positivity
        rw [if_pos hnm]
        have := mul_nonneg hfW (hχ0 (t - n))
        linarith
      · obtain ⟨ha, hb'⟩ := hm n hn hnm
        rw [if_neg hnm, sub_zero]
        unfold fW
        by_cases hg : Good (W * (n : ℤ) + b)
        · rw [if_pos hg, if_pos ⟨ha, hb', hg⟩]
        · rw [if_neg hg, if_neg (fun h => hg h.2.2)]; simp
    have hs := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum, ← sum_filter, sum_ite_eq'] at hs
    have : (if m ∈ R N then wt * (Cc : ℝ) ^ 2 else 0) ≤ wt * (Cc : ℝ) ^ 2 := by
      split_ifs
      · exact le_refl _
      · positivity
    linarith
  -- the three error terms
  have hCc2 : (Cc : ℝ) ^ 2 * u ≤ (w : ℝ) ^ ((1 : ℝ) / 2) := by
    have hc0 : (0 : ℝ) ≤ Cc := Nat.cast_nonneg _
    have e1 : (Cc : ℝ) ^ 2 = ((Cc : ℝ) ^ 20) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast (Cc : ℝ) 20, ← Real.rpow_mul hc0,
        show ((20 : ℕ) : ℝ) * (1 / 10) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e2 : ((Cc : ℝ) ^ 20) ^ ((1 : ℝ) / 10) ≤ (w : ℝ) ^ ((1 : ℝ) / 10) :=
      Real.rpow_le_rpow (by positivity) hCw (by norm_num)
    have e3 : (w : ℝ) ^ ((1 : ℝ) / 10) * u = (w : ℝ) ^ ((1 : ℝ) / 10 + 1 / 3) := by
      rw [hu, ← Real.rpow_add hw0]
    have e4 : (w : ℝ) ^ ((1 : ℝ) / 10 + 1 / 3) ≤ (w : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hw1 (by norm_num)
    rw [e1]
    calc ((Cc : ℝ) ^ 20) ^ ((1 : ℝ) / 10) * u ≤ (w : ℝ) ^ ((1 : ℝ) / 10) * u :=
          mul_le_mul_of_nonneg_right e2 hu0.le
      _ ≤ _ := by rw [e3]; exact e4
  have hη1 : (w : ℝ) ^ (-(1 : ℝ) / 2) * (w : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hw0]; norm_num
  have E1 : (w : ℝ) ^ (-(1 : ℝ) / 2) * (Cc : ℝ) ^ 2 * N ≤ 1 / u * N := by
    have : (w : ℝ) ^ (-(1 : ℝ) / 2) * (Cc : ℝ) ^ 2 * u ≤ 1 := by
      calc (w : ℝ) ^ (-(1 : ℝ) / 2) * (Cc : ℝ) ^ 2 * u
          = (w : ℝ) ^ (-(1 : ℝ) / 2) * ((Cc : ℝ) ^ 2 * u) := by ring
        _ ≤ (w : ℝ) ^ (-(1 : ℝ) / 2) * (w : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hCc2 hη.le
        _ = 1 := hη1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hu0]
    nlinarith
  have E2 : C' * ((Q : ℝ) * (Cc : ℝ) ^ 2 * Real.sqrt N) ≤ 1 / u * N := by
    have a1 := A1 N hNN₁
    rw [hlogB] at a1
    have hsq0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
    have : C' * (Cc : ℝ) ^ 2 * u * Q ≤ Real.sqrt N :=
      le_trans (mul_le_mul_of_nonneg_left hQB (by positivity)) a1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hu0]
    calc C' * ((Q : ℝ) * (Cc : ℝ) ^ 2 * Real.sqrt N) * u
        = (C' * (Cc : ℝ) ^ 2 * u * Q) * Real.sqrt N := by ring
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_right this hsq0
      _ = N := hsqN
  have E3 : wt * (Cc : ℝ) ^ 2 ≤ δ₁ * (1 / u * N) := by
    have a3 := A3 N hNN₃
    have h1 : (Cc : ℝ) ^ 2 * u / δ₁ * Real.log N ^ ((3 : ℝ) / 2) ≤ N := le_trans a3 hsqN1
    have h2 : wt * (Cc : ℝ) ^ 2 ≤ Real.log N ^ ((3 : ℝ) / 2) * (Cc : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hwtle (by positivity)
    have h3 : Real.log N ^ ((3 : ℝ) / 2) * (Cc : ℝ) ^ 2 ≤ δ₁ * (1 / u * N) := by
      have : Real.log N ^ ((3 : ℝ) / 2) * (Cc : ℝ) ^ 2 =
          ((Cc : ℝ) ^ 2 * u / δ₁ * Real.log N ^ ((3 : ℝ) / 2)) * (δ₁ / u) := by
        field_simp
      rw [this]
      calc ((Cc : ℝ) ^ 2 * u / δ₁ * Real.log N ^ ((3 : ℝ) / 2)) * (δ₁ / u)
          ≤ N * (δ₁ / u) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = δ₁ * (1 / u * N) := by ring
    linarith
  -- combine
  have hS := H2
  have hkey : C' * ((w : ℝ) ^ (-(1 : ℝ) / 2) * (Cc : ℝ) ^ 2 * N + Q * (Cc : ℝ) ^ 2 * Real.sqrt N)
      + 1 / u * N ≤ (C' + 2) * (1 / u * N) := by
    have := mul_le_mul_of_nonneg_left E1 hC'.le
    have e := mul_add C' ((w : ℝ) ^ (-(1 : ℝ) / 2) * (Cc : ℝ) ^ 2 * N)
      ((Q : ℝ) * (Cc : ℝ) ^ 2 * Real.sqrt N)
    linarith only [this, e, E2]
  have hmain : δ₁ * ((∑ n ∈ R N, χ (t - n)) - (C' + 2) * (1 / u * N)) ≤ wt * G := by
    have h1 : δ₁ * ((∑ n ∈ R N, χ (t - n)) - (C' + 2) * (1 / u * N)) ≤
        δ₁ * ((Q : ℝ) / #𝒬 * ∑ c ∈ 𝒬, T c - 1 / u * N) := by
      apply mul_le_mul_of_nonneg_left _ hδ₁.le
      linarith only [H2, hkey]
    linarith only [h1, hsum, hL, hRgt]
  have hfinal : (C' + 3) * N / u = (C' + 2) * (1 / u * N) + 1 / u * N := by
    field_simp; ring
  rw [hfinal]
  linarith only [hmain, hF, E3]

set_option maxHeartbeats 1000000 in
private theorem wps_prop32_of_inputs
    (QR : ℕ → ℤ → ℤ → Finset ℕ)
    (hQRsub : ∀ Q W b, QR Q W b ⊆ range Q)
    (h51 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ B : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) → FourierComplexityLE χ Cc →
      ∀ N : ℕ, N₀ ≤ N → ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log N ^ B ∧
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QR Q (WW J w) b,
        δ₁ * ((Q : ℝ) / #(QR Q (WW J w) b)) *
            (∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
          Real.log N ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / WW J w) ^ ((3 : ℝ) / 2) *
            ∑ n ∈ ((dyad N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
              (fun n => n % Q = c₀), χ (t - n))
    (h52 : ∃ C' : ℝ, 0 < C' ∧ ∀ (Cc : ℕ) (χ : ℤ → ℝ), (∀ n, 0 ≤ χ n) → FourierComplexityLE χ Cc →
      ∀ N Q : ℕ, 1 ≤ Q → 6 * Q ^ 2 ≤ N → ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ range Q → 𝒬.Nonempty →
      ∀ η₀ : ℝ, 0 < η₀ → (∀ q a : ℕ, q ∣ Q → q ≠ 1 → 0 < a → a.Coprime q →
          ‖∑ c₀ ∈ 𝒬, eC ((a : ℝ) * c₀ / q)‖ ≤ η₀ * #𝒬) →
      ∀ t : ℤ, (∑ n ∈ dyad N, χ (t - n)) - C' * (η₀ * (Cc : ℝ) ^ 2 * N + Q * (Cc : ℝ) ^ 2 * Real.sqrt N) ≤
        (Q : ℝ) / #𝒬 * ∑ c₀ ∈ 𝒬, ∑ n ∈ (dyad N).filter (fun n => n % Q = c₀), χ (t - n))
    (h53 : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q q a : ℕ, 1 ≤ Q → q ∣ Q → q ≠ 1 → 0 < a → a.Coprime q →
        ‖∑ c₀ ∈ QR Q (WW J w) b, eC ((a : ℝ) * c₀ / q)‖ ≤
          (w : ℝ) ^ (-(1 : ℝ) / 2) * #(QR Q (WW J w) b))
    (hne : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → (QR Q (WW J w) b).Nonempty) :
    Prop32 := by
  apply wps_prop32On_of_split QR hQRsub dyad _ h51 h52 h53 hne
  intro N
  refine ⟨Nat.ceil ((N : ℝ) / 3), fun n hn hnm => ?_⟩
  simp only [dyad, mem_filter] at hn
  refine ⟨lt_of_le_of_ne hn.2.1 ?_, hn.2.2⟩
  intro h
  apply hnm
  rw [h, Nat.ceil_natCast]

set_option maxHeartbeats 1000000 in
private theorem wps_prop32Half_of_inputs
    (QR : ℕ → ℤ → ℤ → Finset ℕ)
    (hQRsub : ∀ Q W b, QR Q W b ⊆ range Q)
    (h51 : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ B : ℕ, ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) → FourierComplexityLE χ Cc →
      ∀ N : ℕ, N₀ ≤ N → ∃ Q : ℕ, 1 ≤ Q ∧ (Q : ℝ) ≤ Real.log N ^ B ∧
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QR Q (WW J w) b,
        δ₁ * ((Q : ℝ) / #(QR Q (WW J w) b)) *
            (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
          Real.log N ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / WW J w) ^ ((3 : ℝ) / 2) *
            ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
              (fun n => n % Q = c₀), χ (t - n))
    (h52 : ∃ C' : ℝ, 0 < C' ∧ ∀ (Cc : ℕ) (χ : ℤ → ℝ), (∀ n, 0 ≤ χ n) → FourierComplexityLE χ Cc →
      ∀ N Q : ℕ, 1 ≤ Q → 6 * Q ^ 2 ≤ N → ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ range Q → 𝒬.Nonempty →
      ∀ η₀ : ℝ, 0 < η₀ → (∀ q a : ℕ, q ∣ Q → q ≠ 1 → 0 < a → a.Coprime q →
          ‖∑ c₀ ∈ 𝒬, eC ((a : ℝ) * c₀ / q)‖ ≤ η₀ * #𝒬) →
      ∀ t : ℤ, (∑ n ∈ half N, χ (t - n)) - C' * (η₀ * (Cc : ℝ) ^ 2 * N + Q * (Cc : ℝ) ^ 2 * Real.sqrt N) ≤
        (Q : ℝ) / #𝒬 * ∑ c₀ ∈ 𝒬, ∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n))
    (h53 : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q q a : ℕ, 1 ≤ Q → q ∣ Q → q ≠ 1 → 0 < a → a.Coprime q →
        ‖∑ c₀ ∈ QR Q (WW J w) b, eC ((a : ℝ) * c₀ / q)‖ ≤
          (w : ℝ) ^ (-(1 : ℝ) / 2) * #(QR Q (WW J w) b))
    (hne : ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ, Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → (QR Q (WW J w) b).Nonempty) :
    Prop32Half := by
  apply wps_prop32On_of_split QR hQRsub half _ h51 h52 h53 hne
  intro N
  refine ⟨0, fun n hn _ => ?_⟩
  simp only [half, mem_filter] at hn
  refine ⟨hn.2.1, ?_⟩
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  linarith [hn.2.2]


end Teravainen2016_wps_helpers

/-- LEAF. Page 9, Proposition 3.2, with the bounded shift reading in Transference.lean.
CONDITIONAL ON the weighted prime distribution estimate proved in Sections 5 through 10. -/
theorem paper_weighted_prime_input : Prop32 := by sorry

/-- Page 9, Proposition 3.3, and pages 13 to 17. The capped Selberg restriction estimate applies on comparable scales. -/
theorem paper_cross_scale_restriction_input : Prop33Cross := cross_scale_prime_restriction

open Finset in
/-- Pages 9 to 12, Remark 3.6. Matomäki and Shao Theorem 2.3 follows
from the dense count and the normalized Fourier smoothing bound. -/
theorem paper_ternary_transference_input : MSThm23 := by
  classical
  intro K δ hK hδ
  let q := (5 : ℝ) / 2
  let t := δ ^ 3 / (1000 * K)
  let η := min (1 / 40 : ℝ) (t / (60 * K))
  have hK0 : 0 < K := by linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η < 1 / 20 := (min_le_left _ _).trans_lt (by norm_num)
  have hpar : 60 * η * K ≤ t := by
    have h : η * (60 * K) ≤ t := (le_div_iff₀ (by positivity : 0 < 60 * K)).mp (min_le_right (1 / 40 : ℝ) _)
    linarith
  let B := ⌈K / ((t ^ 2) ^ q)⌉₊ + 1
  obtain ⟨Cc, hcut⟩ := paper_smooth_cutoff_input B η hη (by linarith)
  refine ⟨η, hη, hη', B, Cc, 200, ?_⟩
  intro N hN f₁ hf₁
  have hN0 : 0 < N := by omega
  let : NeZero N := ⟨hN0.ne'⟩
  let A := fun ξ => ‖fhat N f₁ ξ‖
  let S := (range N).filter (fun ξ => t ^ 2 ≤ A ξ)
  by_cases h₁ : ∑ ξ ∈ range N, A ξ ^ q ≤ K
  · let Ω := insert (1 % N) S
    have hΩ : Ω ⊆ range N :=
      insert_subset (mem_range.mpr (Nat.mod_lt _ hN0)) (filter_subset _ _)
    have hc : S.card ≤ ⌈K / ((t ^ 2) ^ q)⌉₊ := by
      have hc' : (S.card : ℝ) * (t ^ 2) ^ q ≤ K := calc
        _ = ∑ ξ ∈ S, (t ^ 2) ^ q := by simp
        _ ≤ ∑ ξ ∈ S, A ξ ^ q := sum_le_sum fun ξ hξ =>
          Real.rpow_le_rpow (sq_nonneg _) (mem_filter.mp hξ).2 (by norm_num [q])
        _ ≤ ∑ ξ ∈ range N, A ξ ^ q := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun ξ _ _ => Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ K := h₁
      exact_mod_cast ((le_div_iff₀ (Real.rpow_pos_of_pos (sq_pos_of_pos ht) _)).mpr hc').trans
        (Nat.le_ceil _)
    have hcard : Ω.card ≤ B := (card_insert_le _ _).trans (Nat.add_le_add_right hc 1)
    obtain ⟨χ,hχ,hcomp⟩ := hcut N hN0 Ω hΩ hcard
    refine ⟨Ω,hΩ,mem_insert_self _ _,hcard,χ,hχ,hcomp,?_⟩
    intro f₂ f₃ hf₂ hf₃ hlocal hmass hmom
    let g (f : ℕ → ℝ) := fun n => (chiNorm N χ)⁻¹ * conv N f (fun k => χ k) n
    let u := fun ξ => fhat N (fun k => χ k) ξ / (chiNorm N χ : ℂ)
    have hm := chiNorm_pos hη hχ
    have hg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (n : ℕ) : 0 ≤ g f n :=
      mul_nonneg (inv_nonneg.mpr hm.le) (conv_nonneg _ _ _ hf (fun k => hχ.1 k) n)
    have hl (n : ℕ) (hn₁ : N ≤ 4*n) (hn₂ : 2*n < N) : δ ≤ g f₂ n ∧ δ ≤ g f₃ n := by
      have e₁ : (N : ℝ) ≤ 4 * n := by exact_mod_cast hn₁
      have e₂ : (2:ℝ)*n < N := by exact_mod_cast hn₂
      have H := hlocal (n : ℤ) (by push_cast; linarith) (by push_cast; linarith)
      dsimp [g]
      simp only [conv_cutoff_eq N hN0 _ χ hχ.2.2.1, inv_mul_eq_div, le_div_iff₀ hm]
      exact H
    have hset : (range (N+1)).filter (fun n : ℕ => (N : ℝ)/10 ≤ n ∧ (n : ℝ) ≤ 2*N/5) =
        (range N).filter (fun n : ℕ => N ≤ 10*n ∧ 5*n ≤ 2*N) := by
      ext n
      simp only [mem_filter, mem_range]
      constructor
      · rintro ⟨_,h,j⟩
        have hn : 5*n ≤ 2*N := by exact_mod_cast (show (5:ℝ)*n ≤ 2*N by linarith)
        exact ⟨by omega, by exact_mod_cast (show (N:ℝ) ≤ 10*n by linarith), hn⟩
      · rintro ⟨hn,h,j⟩
        have e₁ : (N:ℝ) ≤ 10*n := by exact_mod_cast h
        have e₂ : (5:ℝ)*n ≤ 2*N := by exact_mod_cast j
        exact ⟨by omega, by linarith, by linarith⟩
    rw [hset] at hmass
    have hdense := ternary_dense_lower N hN f₁ (g f₂) (g f₃) hδ.le hf₁ (hg _ hf₂) (hg _ hf₃)
      (fun n a b => (hl n a b).1) (fun n a b => (hl n a b).2) hmass
    have hgf (f : ℕ → ℝ) (ξ : ℕ) : fhat N (g f) ξ = fhat N f ξ * u ξ := by
      dsimp [g,u]
      rw [fhat_real_smul, fhat_conv]
      push_cast
      ring
    let b := fun ξ => ‖fhat N f₂ ξ‖
    let c := fun ξ => ‖fhat N f₃ ξ‖
    have hu (ξ : ℕ) : ‖u ξ‖ ≤ 1 := chi_fourier_norm_le hη hχ ξ
    have hscale (ξ : ℕ) (hξ : ξ ∈ range N) :
        Real.sqrt (A ξ) * ‖1 - (u ξ)^2‖ ≤ 2*t := by
      by_cases hlarge : t ^ 2 ≤ A ξ
      · have hA : A ξ ^ q ≤ K := (single_le_sum
            (f := fun i => A i ^ q) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _) hξ).trans h₁
        have hs : Real.sqrt (A ξ) ≤ K := by
          by_cases h1 : 1 ≤ A ξ
          · rw [Real.sqrt_eq_rpow]
            exact (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num [q])).trans hA
          · exact (Real.sqrt_le_one.mpr (by linarith)).trans hK
        have hin : ξ ∈ Ω := mem_insert_of_mem (mem_filter.mpr ⟨hξ,hlarge⟩)
        have he := chi_fourier_defect hN0 hη (by linarith) hχ hin
        have hp : ‖1 + u ξ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hu ξ])
        rw [show (1 : ℂ) - u ξ ^ 2 = (1-u ξ)*(1+u ξ) by ring, norm_mul]
        calc
          _ ≤ K * ((30*η) * 2) := by gcongr
          _ ≤ 2*t := by linarith
      · have hs : Real.sqrt (A ξ) ≤ t := (Real.sqrt_le_iff).mpr ⟨ht.le, by linarith⟩
        have hv : ‖(u ξ)^2‖ ≤ 1 := by rw [norm_pow]; exact (pow_le_pow_left₀ (norm_nonneg _) (hu ξ) 2).trans (by norm_num)
        have hd : ‖1-(u ξ)^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
        nlinarith [mul_le_mul hs hd (norm_nonneg _) ht.le]
    let P := fun ξ => fhat N f₁ ξ * fhat N f₂ ξ * fhat N f₃ ξ
    have herr : ‖∑ ξ ∈ range N, P ξ * (1 - (u ξ)^2)‖ ≤ 2*t*(K+K+K) := calc
      _ ≤ ∑ ξ ∈ range N, ‖P ξ * (1-(u ξ)^2)‖ := norm_sum_le _ _
      _ ≤ ∑ ξ ∈ range N, 2*t*(A ξ^q + b ξ^q + c ξ^q) := by
        apply sum_le_sum
        intro ξ hξ
        simp only [P, norm_mul]
        change A ξ * b ξ * c ξ * _ ≤ _
        calc
          _ = (Real.sqrt (A ξ) * ‖1-u ξ^2‖) * (Real.sqrt (A ξ)*b ξ*c ξ) := by
            conv_lhs => rw [← Real.sq_sqrt (show 0 ≤ A ξ from norm_nonneg _)]
            ring
          _ ≤ _ := mul_le_mul (hscale ξ hξ)
            (ternary_moment_product _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
            (by positivity) (by positivity)
      _ = 2*t*((∑ ξ ∈ range N, A ξ^q) + (∑ ξ ∈ range N, b ξ^q) + ∑ ξ ∈ range N, c ξ^q) := by
        simp only [mul_add, sum_add_distrib, mul_sum]
      _ ≤ _ := by gcongr <;> first | exact hmom.2.1 | exact hmom.2.2
    have heq : ((conv3 N f₁ f₂ f₃ N - conv3 N f₁ (g f₂) (g f₃) N : ℝ) : ℂ) =
        ∑ ξ ∈ range N, P ξ * (1-u ξ^2) := by
      rw [Complex.ofReal_sub, conv3_at_modulus_fourier, conv3_at_modulus_fourier, ← sum_sub_distrib]
      apply sum_congr rfl
      intro ξ _
      simp only [hgf, P]
      ring
    rw [← heq, Complex.norm_real, Real.norm_eq_abs] at herr
    have hparam : 2*t*(K+K+K) = 6 * δ^3/1000 := by dsimp [t]; field_simp; ring
    rw [hparam] at herr
    linarith [(abs_le.mp herr).1, pow_pos hδ 3]
  · have hsub : {1 % N} ⊆ range N := singleton_subset_iff.mpr (mem_range.mpr (Nat.mod_lt _ hN0))
    have hc : ({1 % N} : Finset ℕ).card ≤ B := by simp [B]
    obtain ⟨χ,hχ,hcomp⟩ := hcut N hN0 _ hsub hc
    refine ⟨_, hsub, mem_singleton_self _, hc, χ, hχ, hcomp, ?_⟩
    intro _ _ _ _ _ _ H
    exact (h₁ H.1).elim

/-
Private helper block copied from LeanLab.Teravainen2016.DenseModularSplit
(local lab branch commit 44028/dafb8605 era, 0 sorry in that module).
It proves the dense modular progression input from paper_weighted_prime_input,
paper_smooth_cutoff_input and paper_cross_scale_restriction_input.
-/
section Teravainen2016_dense_helpers

open Finset
open scoped Classical

/-! ### Counting helpers for the middle-third step (leaf 1)

`dms_win` is the integer window `{n | M < 3 n ∧ 3 n < 2 M}`, the middle third of the scale `M`;
it is the interval `[M/3 + 1, (2M-1)/3]`.  The density transfer runs down a halving chain of
scales `ch (k+1) = ⌈(3 ⌊ch k / 3⌋ + 1)/2⌉`, whose windows abut and overlap at most twice. -/

private theorem dms_hi_iff (M n : ℕ) (hn : 1 ≤ n) :
    3 * n < 2 * M ↔ n ≤ (2 * M - 1) / 3 := by
  omega

private theorem dms_lo_iff (M n : ℕ) (hn : 1 ≤ n) :
    M < 3 * n ↔ M / 3 + 1 ≤ n := by
  omega

/-- The window of scale `M` over a set `A`, written with an interval. -/
private theorem dms_win_eq (A : Set ℕ) (M : ℕ) :
    ((range M).filter (fun n => M < 3 * n ∧ 3 * n < 2 * M ∧ n ∈ A))
      = ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ A)) := by
  ext n
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨-, h1, h2, h3⟩
    exact ⟨⟨by omega, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, by omega, by omega, h3⟩

/-- The halving step of the scale chain. -/
private theorem dms_prev_lt {m : ℕ} (hm : 2 ≤ m) : (3 * (m / 3) + 2) / 2 < m := by
  omega

/-- The top of the next window down is the bottom of this window minus one. -/
private theorem dms_prev_top {m : ℕ} :
    (2 * ((3 * (m / 3) + 2) / 2) - 1) / 3 = m / 3 := by
  omega

/-- Every element of the next window down lies below the next scale's middle third. -/
private theorem dms_prev_bound {m n : ℕ} (hn : 1 ≤ n) :
    3 * n < 2 * ((3 * (m / 3) + 2) / 2) → n ≤ m / 3 := by
  intro h
  have := (dms_hi_iff _ _ hn).mp h
  omega

/-- The halving step, monotone. -/
private theorem dms_prev_le {m : ℕ} (hm : 1 ≤ m) : (3 * (m / 3) + 2) / 2 ≤ m := by
  omega

/-- Two halving steps shrink the scale by at least a factor two. -/
private theorem dms_two_step {m : ℕ} (hm : 2 ≤ m) :
    2 * ((3 * (((3 * (m / 3) + 2) / 2) / 3) + 2) / 2) ≤ m := by
  omega

/-- The scale chain is the iterate of the halving step. -/
private theorem dms_iter_succ (M k : ℕ) :
    ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 1]) M
      = (3 * ((((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) / 3) + 2) / 2 := by
  rw [Function.iterate_succ_apply']

/-- The scale chain, composed form. -/
private theorem dms_iter_succ' (M k : ℕ) :
    ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 1]) M
      = ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) ((3 * (M / 3) + 2) / 2) := by
  rw [Function.iterate_succ_apply]

/-- The scale chain stays positive. -/
private theorem dms_iter_ge (M : ℕ) (hM : 1 ≤ M) :
    ∀ k, 1 ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k
  induction k with
  | zero => simpa using hM
  | succ k ih => rw [dms_iter_succ]; omega

/-- The scale chain is nonincreasing. -/
private theorem dms_iter_mono (M : ℕ) (hM : 1 ≤ M) :
    ∀ k, ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 1]) M
      ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k
  rw [dms_iter_succ]
  exact dms_prev_le (dms_iter_ge M hM k)

/-- Two steps of the scale chain shrink it by a factor two. -/
private theorem dms_iter_two (M : ℕ) (hM : 1 ≤ M) :
    ∀ k, 2 ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M →
      2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 2]) M)
        ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k hk
  have e : ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k + 2]) M
      = ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[2])
          (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) := by
    rw [show k + 2 = 2 + k by omega, Function.iterate_add_apply]
  rw [e]
  have h2 : ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[2])
      (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M)
      = (3 * (((3 * ((((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) / 3) + 2) / 2) / 3)
          + 2) / 2 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id_eq]
  rw [h2]
  exact dms_two_step hk

/-- **The tiling of a middle third by halved scales.** Every `m` in the middle third of `M`
lies in the middle third of one of the halved scales `M, ⌊M/2⌋, …`. -/
private theorem dms_cover (M : ℕ) :
    ∀ m : ℕ, 1 ≤ m → m ≤ (2 * M - 1) / 3 →
      ∃ k : ℕ, k ≤ M ∧
        (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) / 3 + 1 ≤ m ∧
        m ≤ (2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M) - 1) / 3 := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro m hm1 hm2
    rcases Nat.lt_or_ge m (M / 3 + 1) with h | h
    · have hM2 : 2 ≤ M := by omega
      obtain ⟨k, hk, h1, h2⟩ := ih ((3 * (M / 3) + 2) / 2) (dms_prev_lt hM2) m hm1 (by
        rw [dms_prev_top]
        omega)
      refine ⟨k + 1, by omega, ?_, ?_⟩
      · rw [dms_iter_succ']; exact h1
      · rw [dms_iter_succ']; exact h2
    · refine ⟨0, by omega, ?_, ?_⟩
      · simpa using h
      · simpa using hm2

/-- The middle third of the scale `(3N+2)/2` ends at `N`. -/
private theorem dms_top (N : ℕ) (hN : 1 ≤ N) : (2 * ((3 * N + 2) / 2) - 1) / 3 = N := by
  omega

/-- `N` itself lies in that middle third. -/
private theorem dms_top_mem (N : ℕ) (hN : 1 ≤ N) : 3 * N < 2 * ((3 * N + 2) / 2) := by
  omega

/-- The scale chain is monotone in its index. -/
private theorem dms_iter_le_of_le (M : ℕ) (hM : 1 ≤ M) :
    ∀ k k' : ℕ, k ≤ k' → ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k']) M
      ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M := by
  intro k k' h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => simp
  | succ d ih =>
    refine le_trans ?_ ih
    rw [show k + (d + 1) = (k + d) + 1 by omega]
    exact dms_iter_mono M hM (k + d)

/-- Two middle thirds of scales at least two halving steps apart are disjoint. -/
private theorem dms_disj (M : ℕ) (hM : 1 ≤ M) (n i j : ℕ) (hn : 1 ≤ n) (hij : j + 2 ≤ i)
    (h1 : (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[i]) M) / 3 + 1 ≤ n)
    (h2 : n ≤ (2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[i]) M) - 1) / 3)
    (h3 : (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M) / 3 + 1 ≤ n)
    (h4 : n ≤ (2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M) - 1) / 3) : False := by
  have hA : 3 * n < 2 * (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[i]) M) :=
    (dms_hi_iff _ n hn).mpr h2
  have hB : (((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M) < 3 * n :=
    (dms_lo_iff _ n hn).mpr h3
  have hB2 : 2 ≤ ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[j]) M := by
    have := (dms_hi_iff _ n hn).mpr h4
    omega
  have hle := dms_iter_le_of_le M hM (j + 2) i hij
  have htwo := dms_iter_two M hM j hB2
  omega

/-- Elements of `𝒫*` are at least two. -/
private theorem dms_pStar_ge_two {n : ℕ} (hn : n ∈ PStar) : 2 ≤ n := by
  obtain ⟨hp, -⟩ := hn
  exact hp.two_le

/-- Initial-segment counts are monotone. -/
private theorem dms_seg_mono (S : Set ℕ) (M M' : ℕ) (h : M ≤ M') :
    ((Icc 1 M).filter (fun n => n ∈ S)).card ≤ ((Icc 1 M').filter (fun n => n ∈ S)).card := by
  apply Finset.card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, le_trans hn.1.2 h⟩, hn.2⟩

/-- LEAF: page 17, proof of Theorem 1.3, first sentence. If `A ⊆ 𝒫*` has positive upper density
in `𝒫*`, there is `δ > 0` with `|A ∩ (N/3, 2N/3)| ≥ δ |𝒫* ∩ (N/3, 2N/3)|` for `N` in an infinite
set of positive integers. Class HARD: passing from initial segments to middle thirds uses the
order of magnitude of the count of `𝒫*` up to `x`. -/
private theorem leaf_middle_third_density_T13 (A : Set ℕ) (hA : A ⊆ PStar)
    (hδ : PosUpperDensityIn A PStar) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      δ * (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar} : ℝ) ≤
        (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A} : ℝ) := by
  obtain ⟨c, hc0, hc⟩ := hδ
  set d : ℝ := min (c / 4) (1 / 2) with hd
  have hd0 : 0 < d := by rw [hd]; exact lt_min (by linarith) (by norm_num)
  have hdle : d ≤ c / 4 := by rw [hd]; exact min_le_left _ _
  have hd1 : d < 1 := by rw [hd]; exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hcd : 0 < c - 2 * d := by linarith
  refine ⟨d, hd0, hd1, ?_⟩
  intro X
  by_contra hcon
  push_neg at hcon
  set winA : ℕ → ℕ := fun M => ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ A)).card with hwinA
  set winP : ℕ → ℕ := fun M => ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ PStar)).card with hwinP
  set segA : ℕ → ℕ := fun M => ((Icc 1 M).filter (fun n => n ∈ A)).card with hsegA
  set segP : ℕ → ℕ := fun M => ((Icc 1 M).filter (fun n => n ∈ PStar)).card with hsegP
  have hcntP : ∀ M : ℕ, countIn PStar M = segP M := fun M => by rw [hsegP]; rfl
  have hcntA : ∀ M : ℕ, countIn A M = segA M := fun M => by rw [hsegA]; rfl
  have hconA : ∀ M : ℕ, X ≤ M → (winA M : ℝ) < d * (winP M : ℝ) := by
    intro M hM
    have h1 := hcon M hM
    have eA : ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ A)).card = winA M := by
      rw [hwinA]
    have eP : ((Icc (M / 3 + 1) ((2 * M - 1) / 3)).filter (fun n => n ∈ PStar)).card = winP M := by
      rw [hwinP]
    rw [dms_win_eq A M, dms_win_eq PStar M, eA, eP] at h1
    exact h1
  -- the main estimate at one scale
  have key : ∀ N : ℕ, 2 ≤ N → (segA N : ℝ) ≤ 2 * d * (segP N : ℝ) + 2 * X := by
    intro N hN
    set M0 : ℕ := (3 * N + 2) / 2 with hM0
    set ch : ℕ → ℕ := fun k => ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M0 with hch
    have hchk : ∀ k, ch k = ((fun x : ℕ => (3 * (x / 3) + 2) / 2)^[k]) M0 := fun k => by rw [hch]
    have hM01 : 1 ≤ M0 := by omega
    set win : ℕ → Finset ℕ := fun M => Icc (M / 3 + 1) ((2 * M - 1) / 3) with hwin
    have hwinmem : ∀ (M n : ℕ), n ∈ win M ↔ M / 3 + 1 ≤ n ∧ n ≤ (2 * M - 1) / 3 := by
      intro M n
      rw [hwin]
      exact mem_Icc
    have hwinA' : ∀ M, winA M = ((win M).filter (fun n => n ∈ A)).card := by
      intro M; rw [hwinA, hwin]
    have hwinP' : ∀ M, winP M = ((win M).filter (fun n => n ∈ PStar)).card := by
      intro M; rw [hwinP, hwin]
    have htop : (2 * M0 - 1) / 3 = N := by rw [hM0]; exact dms_top N (by omega)
    have hsub : (Icc 1 N).filter (fun n => n ∈ A) ⊆
        (range (M0 + 1)).biUnion (fun k => (win (ch k)).filter (fun n => n ∈ A)) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn
      obtain ⟨⟨hn1, hn2⟩, hnA⟩ := hn
      obtain ⟨k, hk, h1, h2⟩ := dms_cover M0 n hn1 (by rw [htop]; exact hn2)
      have e1 : ch k / 3 + 1 ≤ n := by rw [hchk k]; exact h1
      have e2 : n ≤ (2 * ch k - 1) / 3 := by rw [hchk k]; exact h2
      refine mem_biUnion.mpr ⟨k, ?_, ?_⟩
      · simp only [mem_range]; omega
      · simp only [mem_filter, hwinmem]; exact ⟨⟨e1, e2⟩, hnA⟩
    have hstep1 : segA N ≤ ∑ k ∈ range (M0 + 1), winA (ch k) := by
      have h0 : segA N ≤
          ((range (M0 + 1)).biUnion (fun k => (win (ch k)).filter (fun n => n ∈ A))).card := by
        rw [hsegA]; exact Finset.card_le_card hsub
      refine le_trans h0 (le_trans (Finset.card_biUnion_le
        (s := range (M0 + 1)) (t := fun k => (win (ch k)).filter (fun n => n ∈ A))) ?_)
      exact le_of_eq (Finset.sum_congr rfl (fun k _ => (hwinA' (ch k)).symm))
    have hdw : ∀ a ∈ range (M0 + 1), ∀ b ∈ range (M0 + 1), a ≠ b → a % 2 = b % 2 →
        Disjoint (win (ch a)) (win (ch b)) := by
      intro a ha b hb hab hpar
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [hwinmem] at hn1 hn2
      obtain ⟨ha1, ha2⟩ := hn1
      obtain ⟨hb1, hb2⟩ := hn2
      rw [hchk a] at ha1 ha2
      rw [hchk b] at hb1 hb2
      have hch1 : 1 ≤ ch a := by
        have h := dms_iter_ge M0 hM01 a
        rwa [← hchk a] at h
      have hn1' : 1 ≤ n := by omega
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · have hp2 : a + 2 ≤ b := by
          rcases Nat.lt_or_ge b (a + 2) with h | h
          · have hb' : b = a + 1 := by omega
            omega
          · exact h
        exact dms_disj M0 hM01 n b a hn1' hp2 hb1 hb2 ha1 ha2
      · have hp2 : b + 2 ≤ a := by
          rcases Nat.lt_or_ge a (b + 2) with h | h
          · have ha' : a = b + 1 := by omega
            omega
          · exact h
        exact dms_disj M0 hM01 n a b hn1' hp2 ha1 ha2 hb1 hb2
    have hdisj : ∀ a ∈ range (M0 + 1), ∀ b ∈ range (M0 + 1), a ≠ b → a % 2 = b % 2 →
        Disjoint ((win (ch a)).filter (fun n => n ∈ PStar))
          ((win (ch b)).filter (fun n => n ∈ PStar)) := by
      intro a ha b hb hab hpar
      exact (hdw a ha b hb hab hpar).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hpar : ∀ S : Finset ℕ, S ⊆ range (M0 + 1) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a % 2 = b % 2) →
        ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) ≤ (segP N : ℝ) := by
      intro S hS hpp
      have hpd : (S : Set ℕ).PairwiseDisjoint (fun k => (win (ch k)).filter (fun n => n ∈ PStar)) := by
        intro a ha b hb hab
        exact hdisj a (hS ha) b (hS hb) hab (hpp a ha b hb hab)
      have h1 : (∑ k ∈ S, winP (ch k))
          = (S.biUnion (fun k => (win (ch k)).filter (fun n => n ∈ PStar))).card := by
        rw [Finset.card_biUnion hpd]
      have h2 : (S.biUnion (fun k => (win (ch k)).filter (fun n => n ∈ PStar))).card
          ≤ segP N := by
        rw [hsegP]
        apply Finset.card_le_card
        intro n hn
        simp only [mem_biUnion, mem_filter, hwinmem] at hn
        obtain ⟨k, -, ⟨hk1, hk2⟩, hnP⟩ := hn
        have hchge : 1 ≤ ch k := by
          have h := dms_iter_ge M0 hM01 k
          rwa [← hchk k] at h
        have hchle : ch k ≤ M0 := by
          have h := dms_iter_le_of_le M0 hM01 0 k (by omega)
          rw [hchk k]
          simpa using h
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, ?_⟩, hnP⟩
        calc n ≤ (2 * ch k - 1) / 3 := hk2
          _ ≤ (2 * M0 - 1) / 3 := by omega
          _ = N := htop
      rw [h1]
      exact_mod_cast h2
    have hthr : ∀ S : Finset ℕ, S ⊆ range (M0 + 1) →
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a % 2 = b % 2) →
        ((∑ k ∈ S, winA (ch k) : ℕ) : ℝ)
          ≤ d * ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) + X := by
      intro S hS hpp
      have hsplit2 := Finset.sum_filter_add_sum_filter_not S (fun k => X ≤ ch k)
        (fun k => winA (ch k))
      have hbig : ((∑ k ∈ S.filter (fun k => X ≤ ch k), winA (ch k) : ℕ) : ℝ)
          ≤ d * ((∑ k ∈ S.filter (fun k => X ≤ ch k), winP (ch k) : ℕ) : ℝ) := by
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        exact le_of_lt (hconA (ch k) (mem_filter.mp hk).2)
      have hsmall : ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k) : ℕ) : ℝ) ≤ X := by
        have hlt : ∀ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), ch k < X := by
          intro k hk
          simpa using (mem_filter.mp hk).2
        have hle1 : (∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k))
            ≤ ∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), (win (ch k)).card := by
          apply Finset.sum_le_sum
          intro k hk
          rw [hwinA']
          exact Finset.card_le_card (Finset.filter_subset _ _)
        have hpd : ((S.filter (fun k => ¬ (X ≤ ch k)) : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun k => win (ch k)) := by
          intro a ha b hb hab
          have ha' : a ∈ S := (mem_filter.mp ha).1
          have hb' : b ∈ S := (mem_filter.mp hb).1
          exact hdw a (hS ha') b (hS hb') hab (hpp a ha' b hb' hab)
        have h2 : (∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), (win (ch k)).card)
            = ((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card := by
          rw [Finset.card_biUnion hpd]
        have h3 : ((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card ≤ X := by
          have hsubx : (S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))
              ⊆ range X := by
            intro n hn
            simp only [mem_biUnion, hwinmem] at hn
            obtain ⟨k, hk, h1, h2⟩ := hn
            have hltk : ch k < X := hlt k hk
            have h2' : (2 * ch k - 1) / 3 ≤ ch k := by omega
            exact mem_range.mpr (lt_of_le_of_lt h2 (lt_of_le_of_lt h2' hltk))
          calc ((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card
              ≤ (range X).card := Finset.card_le_card hsubx
            _ = X := Finset.card_range X
        calc ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k) : ℕ) : ℝ)
            ≤ ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), (win (ch k)).card : ℕ) : ℝ) := by
              exact_mod_cast hle1
          _ = (((S.filter (fun k => ¬ (X ≤ ch k))).biUnion (fun k => win (ch k))).card : ℝ) := by
              rw [h2]
          _ ≤ X := by exact_mod_cast h3
      have hsum : ((∑ k ∈ S, winA (ch k) : ℕ) : ℝ)
          = ((∑ k ∈ S.filter (fun k => X ≤ ch k), winA (ch k) : ℕ) : ℝ)
            + ((∑ k ∈ S.filter (fun k => ¬ (X ≤ ch k)), winA (ch k) : ℕ) : ℝ) := by
        rw [← hsplit2, Nat.cast_add]
      have hmono : ((∑ k ∈ S.filter (fun k => X ≤ ch k), winP (ch k) : ℕ) : ℝ)
          ≤ ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
      have hmul : d * ((∑ k ∈ S.filter (fun k => X ≤ ch k), winP (ch k) : ℕ) : ℝ)
          ≤ d * ((∑ k ∈ S, winP (ch k) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hmono hd0.le
      linarith
    set Se : Finset ℕ := (range (M0 + 1)).filter (fun k => k % 2 = 0) with hSe
    set So : Finset ℕ := (range (M0 + 1)).filter (fun k => ¬ (k % 2 = 0)) with hSo
    have hsum2 : ((∑ k ∈ range (M0 + 1), winA (ch k) : ℕ) : ℝ)
        = ((∑ k ∈ Se, winA (ch k) : ℕ) : ℝ) + ((∑ k ∈ So, winA (ch k) : ℕ) : ℝ) := by
      have h := Finset.sum_filter_add_sum_filter_not (range (M0 + 1)) (fun k => k % 2 = 0)
        (fun k => winA (ch k))
      rw [← hSe, ← hSo] at h
      rw [← h, Nat.cast_add]
    have hSeS : Se ⊆ range (M0 + 1) := by rw [hSe]; exact Finset.filter_subset _ _
    have hSoS : So ⊆ range (M0 + 1) := by rw [hSo]; exact Finset.filter_subset _ _
    have hSeP : ∀ a ∈ Se, ∀ b ∈ Se, a ≠ b → a % 2 = b % 2 := by
      intro a ha b hb _
      simp only [hSe, mem_filter] at ha hb
      rw [ha.2, hb.2]
    have hSoP : ∀ a ∈ So, ∀ b ∈ So, a ≠ b → a % 2 = b % 2 := by
      intro a ha b hb _
      simp only [hSo, mem_filter] at ha hb
      omega
    have hAe := hthr Se hSeS hSeP
    have hAo := hthr So hSoS hSoP
    have hPe := hpar Se hSeS hSeP
    have hPo := hpar So hSoS hSoP
    have hm1 : d * ((∑ k ∈ Se, winP (ch k) : ℕ) : ℝ) ≤ d * (segP N : ℝ) :=
      mul_le_mul_of_nonneg_left hPe hd0.le
    have hm2 : d * ((∑ k ∈ So, winP (ch k) : ℕ) : ℝ) ≤ d * (segP N : ℝ) :=
      mul_le_mul_of_nonneg_left hPo hd0.le
    have hcast : (segA N : ℝ) ≤ ((∑ k ∈ range (M0 + 1), winA (ch k) : ℕ) : ℝ) := by
      exact_mod_cast hstep1
    rw [hsum2] at hcast
    linarith
  -- the density points force the number of elements of `𝒫*` to be bounded
  set Kb : ℝ := 2 * X / (c - 2 * d) with hKb
  have hbdd : ∀ M : ℕ, (segP M : ℝ) < Kb := by
    intro M
    obtain ⟨N, hN, hNc⟩ := hc (max M (max 2 X))
    rw [hcntP, hcntA] at hNc
    have hNM : M ≤ N := le_trans (le_max_left _ _) hN
    have hN2 : 2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hXN : X ≤ (3 * N + 2) / 2 := by
      have : X ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      omega
    have hkey := key N hN2
    have hseg : (segP M : ℝ) ≤ (segP N : ℝ) := by
      exact_mod_cast dms_seg_mono PStar M N hNM
    have hlt : (c - 2 * d) * (segP N : ℝ) < 2 * (X : ℝ) := by linarith
    have hres : (segP N : ℝ) < Kb := by
      rw [hKb, lt_div_iff₀ hcd]
      linarith
    linarith
  have hfin : PStar.Finite := by
    by_contra hinf
    have hinf' : PStar.Infinite := hinf
    obtain ⟨t, ht, htc⟩ := hinf'.exists_subset_card_eq ⌈Kb⌉₊
    have hcardle : (t.card : ℝ) < Kb := by
      have hbound : ∀ n ∈ t, 2 ≤ n := fun n hn => dms_pStar_ge_two (ht (by simpa using hn))
      have hsub2 : (t : Set ℕ) ⊆ Icc 1 (t.sup id) := by
        intro n hn
        simp only [Finset.mem_coe, mem_Icc]
        exact ⟨by have h := hbound n (by simpa using hn); omega,
          Finset.le_sup (f := id) (by simpa using hn)⟩
      have hle : t.card ≤ segP (t.sup id) := by
        rw [hsegP]
        apply Finset.card_le_card
        intro n hn
        rw [mem_filter]
        exact ⟨hsub2 (by simpa using hn), ht (by simpa using hn)⟩
      have h1 : (t.card : ℝ) ≤ (segP (t.sup id) : ℝ) := by exact_mod_cast hle
      have h2 := hbdd (t.sup id)
      linarith
    rw [htc] at hcardle
    have h2 : Kb ≤ ((⌈Kb⌉₊ : ℕ) : ℝ) := Nat.le_ceil Kb
    linarith
  obtain ⟨B, hB⟩ := Set.Finite.bddAbove hfin
  have hpz : winP (max X (3 * B + 1)) = 0 := by
    rw [hwinP, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := hn
    have h4 := hB h3
    have h5 : 3 * B + 1 ≤ max X (3 * B + 1) := le_max_right _ _
    omega
  have hlast := hconA (max X (3 * B + 1)) (le_max_left _ _)
  rw [hpz] at hlast
  push_cast at hlast
  have hnn : (0 : ℝ) ≤ (winA (max X (3 * B + 1)) : ℝ) := Nat.cast_nonneg _
  linarith

/-! ### The amenable residue class of an element of `𝒫*` (input to display (4.6))

Page 17 of the paper: if `n = x² + y² + 1 ∈ (N/3, 2N/3)` is a prime with `(x, y) = 1` and
`N ≥ 10 W`, then `(n, W) = (n - 1, s(W)) = 1` and `4 ∤ n - 1`; consequently `n` lies in
exactly one amenable class `W n' + B` with `1 ≤ B ≤ W`.  That is the decomposition behind

`∑_{1 ≤ B ≤ W, W n + B amenable} |A_B ∩ (N/3, 2N/3)| = |A ∩ (N/3, 2N/3)|`

of the proof of Theorem 1.3.  Lemmas 1 to 5 below finish this step; display (4.6) itself still
needs the lower bound for `|𝒫* ∩ (N/3, 2N/3)|` (Proposition 3.2 with `χ ≡ 1`). -/

/-- `W = 2^J · 27 · ∏_{5 ≤ p ≤ w} p` is positive. -/
private theorem dms_W_pos (J w : ℕ) : 0 < WW J w := by
  have h2 : (0 : ℤ) < 2 ^ J := by positivity
  have hP : (0 : ℤ) < ∏ p ∈ Sw w, (p : ℤ) :=
    Finset.prod_pos (fun p hp => by have := (Sw_spec w p hp).2; positivity)
  rw [WW, Wmod]
  exact mul_pos (mul_pos h2 (by norm_num)) hP

/-- `27 ∣ W`. -/
private theorem dms_W_dvd_27 (J w : ℕ) : (27 : ℤ) ∣ WW J w :=
  ⟨2 ^ J * ∏ p ∈ Sw w, (p : ℤ), by rw [WW, Wmod]; ring⟩

/-- `3 ∣ W`. -/
private theorem dms_W_dvd_3 (J w : ℕ) : (3 : ℤ) ∣ WW J w :=
  (by norm_num : (3 : ℤ) ∣ 27).trans (dms_W_dvd_27 J w)

/-- `J ≥ 3` splits the factor `2^J` as `8 · 2^(J-3)`. -/
private theorem dms_two_pow_split (J : ℕ) (hJ : 3 ≤ J) :
    ∃ c : ℤ, (2 : ℤ) ^ J = 8 * c := by
  have h1 : (2 : ℤ) ^ J = 2 ^ (3 + (J - 3)) := by
    congr 1
    omega
  refine ⟨2 ^ (J - 3), ?_⟩
  rw [h1, pow_add]
  norm_num

/-- `8 ∣ W`. -/
private theorem dms_W_dvd_8 (J w : ℕ) (hJ : 5 ≤ J) : (8 : ℤ) ∣ WW J w := by
  obtain ⟨c, hc⟩ := dms_two_pow_split J (by omega)
  exact ⟨c * 27 * ∏ p ∈ Sw w, (p : ℤ), by rw [WW, Wmod, hc]; ring⟩

/-- `(6 : ℤ)^3 = 216 ∣ W`, the hypothesis (i) of amenability. -/
private theorem dms_W_dvd_216 (J w : ℕ) (hJ : 5 ≤ J) : ((6 : ℤ) ^ 3) ∣ WW J w := by
  obtain ⟨c, hc⟩ := dms_two_pow_split J (by omega)
  refine ⟨c * ∏ p ∈ Sw w, (p : ℤ), ?_⟩
  have h216 : ((6 : ℤ) ^ 3) = 8 * 27 := by norm_num
  rw [h216, WW, Wmod, hc]
  ring

/-- `24 ∣ W`, the `2^(j+2) 3^(2t+1)` of amenability for `j = 1`, `t = 0`. -/
private theorem dms_W_dvd_24 (J w : ℕ) (hJ : 5 ≤ J) : (24 : ℤ) ∣ WW J w := by
  obtain ⟨c, hc⟩ := dms_two_pow_split J (by omega)
  refine ⟨c * 9 * ∏ p ∈ Sw w, (p : ℤ), ?_⟩
  rw [WW, Wmod, hc]
  ring

/-- A primitive sum of two squares is not divisible by `4`. -/
private theorem dms_not_four_dvd {x y : ℤ} (hxy : Int.gcd x y = 1) :
    ¬ (4 : ℤ) ∣ x ^ 2 + y ^ 2 := by
  intro hd
  have hm := Int.emod_eq_zero_of_dvd hd
  rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four] at hm
  have hx : x % 2 = 0 := by omega
  have hy : y % 2 = 0 := by omega
  have hdg := Int.dvd_gcd (Int.dvd_of_emod_eq_zero hx) (Int.dvd_of_emod_eq_zero hy)
  rw [hxy] at hdg
  norm_num at hdg

/-- A prime `≡ 3 (mod 4)` does not divide a primitive sum of two squares. -/
private theorem dms_no_sq_sum_dvd {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    {x y : ℤ} (hxy : Int.gcd x y = 1) : ¬ (p : ℤ) ∣ x ^ 2 + y ^ 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  intro hdvd
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hzero : ((x : ZMod p)) ^ 2 + ((y : ZMod p)) ^ 2 = 0 := by
    have h : ((x ^ 2 + y ^ 2 : ℤ) : ZMod p) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdvd
    simpa using h
  have hxsq : ((x : ZMod p)) ^ 2 = -(((y : ZMod p)) ^ 2) := by
    linear_combination hzero
  by_cases hy : (y : ZMod p) = 0
  · have hpy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
    have hy2 : (p : ℤ) ∣ y ^ 2 := by
      obtain ⟨c, hc⟩ := hpy
      exact ⟨c * y, by rw [hc]; ring⟩
    have hpx2 : (p : ℤ) ∣ x ^ 2 := by
      obtain ⟨c1, h1⟩ := hdvd
      obtain ⟨c2, h2⟩ := hy2
      exact ⟨c1 - c2, by linear_combination h1 - h2⟩
    have hpx : (p : ℤ) ∣ x := hpZ.dvd_of_dvd_pow hpx2
    have hg : (p : ℤ) ∣ ((Int.gcd x y : ℕ) : ℤ) := by
      exact_mod_cast Int.dvd_gcd hpx hpy
    rw [hxy] at hg
    have h1 : (p : ℤ) ∣ (1 : ℤ) := by simpa using hg
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
  · exact (ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy hxsq) hp4

/-- The predecessor of an element of `𝒫*` is not divisible by `3`. -/
private theorem dms_pstar_three_not_dvd {n : ℕ} (hn : n ∈ PStar) :
    ¬ (3 : ℤ) ∣ (n : ℤ) - 1 := by
  obtain ⟨-, x, y, hxy, he⟩ := hn
  have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
  rw [hpred]
  exact dms_no_sq_sum_dvd (p := 3) (by norm_num) (by norm_num) hxy

/-- The predecessor of a large element of `𝒫*` is `2` mod `8`. -/
private theorem dms_pstar_pred_mod_eight {n : ℕ} (hn : n ∈ PStar) (hn3 : 3 ≤ n) :
    (n : ℤ) - 1 ≡ 2 [ZMOD 8] := by
  obtain ⟨hp, x, y, hxy, he⟩ := hn
  have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
  have hnd4 := dms_not_four_dvd hxy
  have hnodd : (n : ℤ) % 2 = 1 := by
    have h2 : n % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega
  have heven : (x ^ 2 + y ^ 2) % 2 = 0 := by
    rw [← hpred]
    omega
  have hfour : (x ^ 2 + y ^ 2) % 4 = 2 := by
    have hne : (x ^ 2 + y ^ 2) % 4 ≠ 0 := fun h =>
      hnd4 (Int.dvd_of_emod_eq_zero h)
    omega
  have hsum : (x % 2 + y % 2) % 4 = 2 := by
    have h3 : (x ^ 2 + y ^ 2) % 4 = (x % 2 + y % 2) % 4 := by
      rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four]
    omega
  have hx1 : x % 2 = 1 := by
    have := Int.emod_two_eq_zero_or_one x
    have := Int.emod_two_eq_zero_or_one y
    omega
  have hy1 : y % 2 = 1 := by
    have := Int.emod_two_eq_zero_or_one x
    have := Int.emod_two_eq_zero_or_one y
    omega
  rw [hpred]
  have h8 : (8 : ℤ) ∣ x ^ 2 + y ^ 2 - 2 := by
    obtain ⟨a, ha⟩ := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hx1)
    obtain ⟨b, hb⟩ := Int.eight_dvd_sq_sub_one_of_odd (Int.odd_iff.mpr hy1)
    exact ⟨a + b, by linear_combination ha + hb⟩
  have h2 : (8 : ℤ) ∣ 2 - (x ^ 2 + y ^ 2) := by
    have := dvd_neg.mpr h8
    simpa [neg_sub] using this
  exact Int.modEq_iff_dvd.mpr h2

/-- **The amenable class of an element of `𝒫*`.** Every `n ∈ 𝒫*` above `W = WW J w` is
`W m + B` with `1 ≤ m`, `1 ≤ B ≤ W` and `W n' + B` amenable.  This is the decomposition behind
`∑_{1 ≤ B ≤ W, W n + B amenable} |A_B ∩ (N/3, 2N/3)| = |A ∩ (N/3, 2N/3)|` in the proof of
Theorem 1.3 on page 17. -/
private theorem dms_class (J w : ℕ) (hJ : 5 ≤ J) {n : ℕ} (hn : n ∈ PStar)
    (hnW : WW J w < n) :
    ∃ m : ℕ, ∃ B : ℤ, 1 ≤ m ∧ 1 ≤ B ∧ B ≤ WW J w ∧ (n : ℤ) = WW J w * m + B ∧
      Amenable (WW J w) B := by
  obtain ⟨hnp, x, y, hxy, he⟩ := hn
  have hPn : n ∈ PStar := ⟨hnp, x, y, hxy, he⟩
  have hW0 : (0 : ℤ) < WW J w := dms_W_pos J w
  have hW216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hW0 (dms_W_dvd_216 J w hJ)
  have hn3 : 3 ≤ n := by
    have h1 : (3 : ℤ) < (n : ℤ) := by linarith
    omega
  set K : ℕ := (WW J w).toNat with hK
  have hKW : (K : ℤ) = WW J w := by rw [hK]; exact Int.toNat_of_nonneg hW0.le
  have hKpos : 0 < K := by
    have h1 : (0 : ℤ) < (K : ℤ) := by rw [hKW]; exact hW0
    omega
  have hKn : K < n := by
    have h1 : (K : ℤ) < (n : ℤ) := by rw [hKW]; exact hnW
    omega
  set B : ℕ := n % K with hB
  have hBlt : B < K := by rw [hB]; exact Nat.mod_lt _ hKpos
  have hBne : B ≠ 0 := by
    intro h0
    rw [hB] at h0
    have hdvd : K ∣ n := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.dvd_prime hnp).mp hdvd with h1 | h1
    · omega
    · omega
  have hB1 : 1 ≤ B := by omega
  have hBK : (B : ℤ) ≤ WW J w := by
    have h1 : B ≤ K := by omega
    have h2 : (B : ℤ) ≤ (K : ℤ) := by exact_mod_cast h1
    rwa [hKW] at h2
  have hdec : n = K * (n / K) + B := by
    rw [hB]
    exact (Nat.div_add_mod n K).symm
  have hZ : (n : ℤ) = WW J w * ((n / K : ℕ) : ℤ) + (B : ℤ) := by
    have hcast : ((n : ℕ) : ℤ) = ((K * (n / K) + B : ℕ) : ℤ) := by exact_mod_cast hdec
    rw [Nat.cast_add, Nat.cast_mul, hKW] at hcast
    exact hcast
  have hdiv : ∀ q : ℕ, (q : ℤ) ∣ WW J w → (q : ℤ) ∣ (n : ℤ) - (B : ℤ) := by
    intro q hq
    have h1 : (WW J w) ∣ (n : ℤ) - (B : ℤ) := by
      refine ⟨((n / K : ℕ) : ℤ), ?_⟩
      linarith [hZ]
    exact hq.trans h1
  refine ⟨n / K, (B : ℤ), ?_, by exact_mod_cast hB1, hBK, hZ, (by omega : (1 : ℤ) ≤ WW J w),
    dms_W_dvd_216 J w hJ, ?_, ?_, ?_⟩
  · rw [Nat.one_le_div_iff hKpos]
    omega
  · rw [Int.isCoprime_iff_nat_coprime]
    have h1 : ((B : ℤ)).natAbs = B := Int.natAbs_natCast B
    have h2 : (WW J w).natAbs = K := by rw [← hKW]; simp
    rw [h1, h2, Nat.coprime_iff_gcd_eq_one]
    by_contra hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
    have hqB : q ∣ B := hqd.trans (Nat.gcd_dvd_left B K)
    have hqK : q ∣ K := hqd.trans (Nat.gcd_dvd_right B K)
    have hqn : q ∣ n := by
      rw [hdec]
      exact Nat.dvd_add (hqK.mul_right (n / K)) hqB
    have hqe : q = n := (Nat.prime_dvd_prime_iff_eq hq hnp).mp hqn
    have hnK : n ∣ K := hqe ▸ hqK
    have hle : n ≤ K := Nat.le_of_dvd hKpos hnK
    omega
  · intro q hq hq4 hq3 hqd hqB1
    have h1 : (q : ℤ) ∣ (n : ℤ) - (B : ℤ) := hdiv q hqd
    have h2 : (q : ℤ) ∣ ((n : ℤ) - (B : ℤ)) + ((B : ℤ) - 1) := dvd_add h1 hqB1
    have h3 : (q : ℤ) ∣ (n : ℤ) - 1 := by
      convert h2 using 2
      ring
    have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
    rw [hpred] at h3
    exact dms_no_sq_sum_dvd hq hq4 hxy h3
  · have hcong8 : (B : ℤ) ≡ (n : ℤ) [ZMOD 8] :=
      Int.modEq_iff_dvd.mpr (hdiv 8 (dms_W_dvd_8 J w hJ))
    have hB8 : (B : ℤ) - 1 ≡ 2 [ZMOD 8] := by
      have h1 : (B : ℤ) - 1 ≡ (n : ℤ) - 1 [ZMOD 8] := hcong8.sub (Int.ModEq.refl 1)
      exact h1.trans (dms_pstar_pred_mod_eight hPn hn3)
    obtain ⟨h, hh⟩ : ∃ h : ℤ, (B : ℤ) - 1 = 2 + 8 * h := by
      have hd : (8 : ℤ) ∣ 2 - ((B : ℤ) - 1) := Int.modEq_iff_dvd.mp hB8
      obtain ⟨c, hc⟩ := hd
      exact ⟨-c, by linarith⟩
    refine ⟨1, 0, h, ?_, ?_, dms_W_dvd_24 J w hJ⟩
    · have e : ((2 : ℤ) ^ 1 * 3 ^ (2 * 0) * (4 * h + 1)) = 2 * (4 * h + 1) := by norm_num
      rw [e]
      linarith
    · intro hthree
      have hB3 : (3 : ℤ) ∣ (B : ℤ) - 1 := by
        have hm : (3 : ℤ) ∣ 2 * (4 * h + 1) := dvd_mul_of_dvd_right hthree 2
        have e : 2 * (4 * h + 1) = (B : ℤ) - 1 := by linarith
        rwa [e] at hm
      have h1 : (3 : ℤ) ∣ (n : ℤ) - (B : ℤ) := hdiv 3 (dms_W_dvd_3 J w)
      have h2 : (3 : ℤ) ∣ ((n : ℤ) - (B : ℤ)) + ((B : ℤ) - 1) := dvd_add h1 hB3
      have h3 : (3 : ℤ) ∣ (n : ℤ) - 1 := by
        convert h2 using 2
        ring
      exact dms_pstar_three_not_dvd hPn h3

/-! ### The Mertens product bound `φ(W)/W ≤ 1/log w`

The pigeonhole step needs `log w ≤ W/φ(W)`, equivalently `φ(W)/W ≤ 1/log w`; Mathlib has no
Mertens product theorem.  The three lemmas below are the proof of
`LeanLab.AlmostPrimes.Decomp1528b.harmonic_mul_prod_le`,
`LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_upper` and
`LeanLab.Teravainen2016.NormalizationSplit.totient_ratio_le_inv_log`, reproduced here as private
lemmas so that the leaf closes on the imports of this file alone.  They are sorry-free there and
sorry-free here. -/

/-- `Nat.primesLE N` is already a finset of primes. -/
private theorem dms_primesLE_filter (N : ℕ) :
    (Nat.primesLE N).filter Nat.Prime = Nat.primesLE N := by
  ext p
  simp [Nat.mem_primesLE]

/-- Euler product against the harmonic sum: `H_N · ∏_{p ≤ N} (1 - 1/p) ≤ 1`, because
`∏_{p ≤ N} (1 - 1/p)⁻¹ = ∏_{p ≤ N} Σ_k p^{-k} ≥ Σ_{n ≤ N} 1/n`. -/
private theorem dms_harmonic_mul_prod_le (N : ℕ) :
    (harmonic N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) ≤ 1 := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_comm] }
  have hsmall : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hseries := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := f) hsmall (Nat.primesLE N)
  have hfilter : (Nat.primesLE N).filter Nat.Prime = Nat.primesLE N := dms_primesLE_filter N
  have hmem : ∀ n ∈ Icc 1 N, n ∈ Nat.factoredNumbers (Nat.primesLE N) := by
    intro n hn
    rw [Nat.mem_factoredNumbers_iff_forall_le]
    refine ⟨by have := (mem_Icc.mp hn).1; omega, ?_⟩
    intro p hpn hp _
    exact Nat.mem_primesLE.mpr ⟨le_trans hpn (mem_Icc.mp hn).2, hp⟩
  have hsum := sum_le_hasSum
    ((Icc 1 N).subtype (fun n => n ∈ Nat.factoredNumbers (Nat.primesLE N)))
    (fun n _ => show 0 ≤ f n by dsimp [f]; positivity) hseries.2
  rw [hfilter] at hsum
  have hH : (harmonic N : ℝ) ≤ ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p)⁻¹ := by
    change (∑ n ∈ (Icc 1 N).subtype (fun n => n ∈ Nat.factoredNumbers (Nat.primesLE N)),
      ((n : ℕ) : ℝ)⁻¹) ≤ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)⁻¹ at hsum
    rw [sum_subtype_of_mem (fun n : ℕ => (n : ℝ)⁻¹) hmem] at hsum
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using hsum
  have hP : 0 < ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) := by
    apply prod_pos
    intro p hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    exact sub_pos.mpr ((div_lt_one hp0).2 hp1)
  rw [prod_inv_distrib] at hH
  calc (harmonic N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p)
      ≤ (∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p))⁻¹ *
          ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) :=
        mul_le_mul_of_nonneg_right hH hP.le
    _ = 1 := inv_mul_cancel₀ hP.ne'

/-- Elementary Mertens product upper bound: `∏_{p ≤ x} (1 - 1/p) ≤ 1/log x` for real `x ≥ 2`. -/
private theorem dms_mertens_prod_upper {x : ℝ} (hx : 2 ≤ x) :
    ∏ p ∈ Nat.primesLE ⌊x⌋₊, (1 - (1 : ℝ) / p) ≤ 1 / Real.log x := by
  set N := ⌊x⌋₊
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hxN : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hl1 : Real.log x ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
    push_cast; exact Real.log_le_log (by linarith) hxN.le
  have hH := log_add_one_le_harmonic N
  have hP := dms_harmonic_mul_prod_le N
  have hP0 : 0 ≤ ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) := by
    refine prod_nonneg fun p hp => ?_
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  rw [le_div_iff₀ hlx]
  have : Real.log x * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) ≤
      (harmonic N : ℝ) * ∏ p ∈ Nat.primesLE N, (1 - (1 : ℝ) / p) :=
    mul_le_mul_of_nonneg_right (le_trans hl1 hH) hP0
  linarith

/-- `w` is at least `10`. -/
private theorem dms_wBig_ge_ten : (10 : ℝ) ≤ wBig := by
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Real.one_le_rpow (by norm_num) (by positivity))

/-- `φ(W)/W ≤ 1/log w` for `W = 2^J · 27 · ∏_{5 ≤ p ≤ w} p`. -/
private theorem dms_phi_ratio_le (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) :
    (Nat.totient (WW J w).toNat : ℝ) / WW J w ≤ 1 / Real.log w := by
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  push_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : Nat.primesLE w ⊆ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpw : p ≤ w := Nat.le_of_mem_primesLE hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hn0⟩
    rw [hn]
    by_cases h2 : p = 2
    · subst h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
    by_cases h3 : p = 3
    · subst h3
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
    have h5 : 5 ≤ p := by
      have := hpp.two_le
      rcases (show p = 4 ∨ 5 ≤ p by omega) with h4 | h4
      · subst h4; exact absurd hpp (by decide)
      · exact h4
    apply Dvd.dvd.mul_left
    apply dvd_prod_of_mem
    simp only [Sw, mem_filter, mem_Icc]
    exact ⟨⟨h5, hpw⟩, hpp⟩
  have hfac : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hle : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) := by
    rw [← prod_sdiff hsub]
    have h1 : ∏ p ∈ n.primeFactors \ Nat.primesLE w, (1 - (p : ℝ)⁻¹) ≤ 1 :=
      prod_le_one₀ (fun p hp => (hfac p (sdiff_subset hp)).1)
        (fun p hp => (hfac p (sdiff_subset hp)).2)
    have h2 : 0 ≤ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) :=
      prod_nonneg fun p hp => (hfac p (hsub hp)).1
    nlinarith
  have hm := dms_mertens_prod_upper (x := (w : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hm
  simp only [one_div] at hm ⊢
  exact hle.trans hm

/-- `log w ≤ W/φ(W)`. -/
private theorem dms_log_le_W_phi (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) :
    Real.log w ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hW0 : (0 : ℤ) < WW J w := dms_W_pos J w
  have hpos : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by
    have : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr (by omega)
    exact_mod_cast this
  have hle := dms_phi_ratio_le J w hJ hw
  have hBpos : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hW0
  rw [le_div_iff₀ hpos]
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos hBpos hlw))
  have e1 : (Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ) * ((WW J w : ℝ) * Real.log w) =
      (Nat.totient (WW J w).toNat : ℝ) * Real.log w := by
    field_simp
  have e2 : (1 / Real.log w) * ((WW J w : ℝ) * Real.log w) = (WW J w : ℝ) := by
    field_simp
  rw [e1, e2] at hmul
  simpa [mul_comm] using hmul



/-! ### Elementary counting lemmas for the pigeonhole step (display (4.6)) -/

/-- `N/3 < n` in the integer form used by `dyad` and `fW`. -/
private theorem dms_win_lo (N n : ℕ) : (N : ℝ) / 3 < (n : ℝ) ↔ N < 3 * n := by
  have key : (N : ℝ) < (n : ℝ) * 3 ↔ (N : ℝ) < 3 * (n : ℝ) := by rw [mul_comm]
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3), key]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `n < 2N/3` in the integer form used by `dyad` and `fW`. -/
private theorem dms_win_hi (N n : ℕ) : (n : ℝ) < 2 * N / 3 ↔ 3 * n < 2 * N := by
  have key : (n : ℝ) * 3 < 2 * (N : ℝ) ↔ 3 * (n : ℝ) < 2 * (N : ℝ) := by rw [mul_comm]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3), key]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

/-- `dyad M` has at least `M/6` elements for `M ≥ 12`. -/
private theorem dms_dyad_card_ge (M : ℕ) (hM : 12 ≤ M) :
    (M : ℝ) / 6 ≤ ((dyad M).card : ℝ) := by
  have hsub : Finset.Ico (M / 3 + 1) (2 * M / 3) ⊆ dyad M := by
    intro n hn
    simp only [dyad, mem_filter, mem_range, mem_Ico] at hn ⊢
    obtain ⟨h1, h2⟩ := hn
    refine ⟨by omega, ?_, (dms_win_hi M n).mpr (by omega)⟩
    have h3 : M ≤ 3 * n := by omega
    have h4 : (M : ℝ) ≤ 3 * n := by exact_mod_cast h3
    linarith
  have hle : (Finset.Ico (M / 3 + 1) (2 * M / 3)).card ≤ (dyad M).card :=
    Finset.card_le_card hsub
  have hgt : M / 3 + 1 ≤ 2 * M / 3 := by omega
  have hcard : ((Finset.Ico (M / 3 + 1) (2 * M / 3)).card : ℝ)
      = ((2 * M / 3 : ℕ) : ℝ) - (((M / 3 + 1) : ℕ) : ℝ) := by
    rw [Nat.card_Ico, Nat.cast_sub hgt]
  have hB : 2 * (M / 3) ≤ 2 * M / 3 := by omega
  have hB' : (2 : ℝ) * ((M / 3 : ℕ) : ℝ) ≤ ((2 * M / 3 : ℕ) : ℝ) := by exact_mod_cast hB
  have hA : (M : ℝ) / 3 - 2 / 3 ≤ ((M / 3 : ℕ) : ℝ) := by
    have hmod : M % 3 ≤ 2 := by
      have h := Nat.mod_lt M (by norm_num : 0 < 3); omega
    have hdec : 3 * (M / 3) + M % 3 = M := Nat.div_add_mod M 3
    have hdecR : 3 * ((M / 3 : ℕ) : ℝ) + ((M % 3 : ℕ) : ℝ) = (M : ℝ) := by exact_mod_cast hdec
    have hmodR : ((M % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hmod
    linarith
  have hA1 : ((M / 3 + 1 : ℕ) : ℝ) = ((M / 3 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hM' : (12 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h6 : (M : ℝ) / 6 ≤ ((2 * M / 3 : ℕ) : ℝ) - (((M / 3 + 1) : ℕ) : ℝ) := by
    rw [hA1]; linarith
  calc (M : ℝ) / 6
      ≤ ((Finset.Ico (M / 3 + 1) (2 * M / 3)).card : ℝ) := by rw [hcard]; exact h6
    _ ≤ ((dyad M).card : ℝ) := by exact_mod_cast hle

/-- The constant function `1` has Fourier complexity one. -/
private theorem dms_fourier_one : FourierComplexityLE (fun _ => (1 : ℝ)) 1 := by
  refine ⟨fun _ => 1, fun _ => 0, ?_, ?_⟩
  · intro k; simp
  · intro n
    simp [eC]

/-- A pigeonhole principle with real weights: if every `p b` is at least `x` and the sum of the
`c b` is at least `δ` times the sum of the `p b`, then some `c b` is at least `δ x`. -/
private theorem dms_pigeonhole {α : Type*} (s : Finset α) (c p : α → ℝ) (δ x : ℝ)
    (hne : s.Nonempty) (hx : ∀ b ∈ s, x ≤ p b) (hδ : 0 ≤ δ)
    (h : δ * (∑ b ∈ s, p b) ≤ ∑ b ∈ s, c b) :
    ∃ b ∈ s, δ * x ≤ c b := by
  by_contra hcon
  push_neg at hcon
  have hlt : ∑ b ∈ s, c b < δ * (∑ b ∈ s, p b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_lt_sum_of_nonempty hne ?_
    intro b hb
    have h1 : c b < δ * x := hcon b hb
    have h2 : δ * x ≤ δ * p b := mul_le_mul_of_nonneg_left (hx b hb) hδ
    linarith
  linarith

/-- `(log N)^(3/2) ≤ 6 √N`, the only growth estimate the pigeonhole step needs. -/
private theorem dms_log_pow_le_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.log N ^ ((3 : ℝ) / 2) ≤ 6 * Real.sqrt (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log (N : ℝ) ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h := Real.log_le_rpow_div (x := (N : ℝ)) hN0.le (by norm_num : (0 : ℝ) < 1 / 3)
    calc Real.log (N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) / (1 / 3) := h
      _ = 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by field_simp
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1 : Real.log (N : ℝ) ^ ((3 : ℝ) / 2) ≤ (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) := by
    refine Real.rpow_le_rpow hlog0 hlog (by norm_num)
  have h2 : (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 2) =
      3 ^ ((3 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [← Real.rpow_mul hN0.le]
    norm_num
  have h3 : (3 : ℝ) ^ ((3 : ℝ) / 2) ≤ 6 := by
    have h : (3 : ℝ) ^ ((3 : ℝ) / 2) = 3 * Real.sqrt 3 := by
      rw [show ((3 : ℝ) / 2) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [h]
    have : Real.sqrt 3 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have h4 : (N : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_eq_rpow]
  rw [h2, h4] at h1
  have h5 : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  rw [h4] at h5
  nlinarith


/-- An element of `𝒫*` has predecessor not divisible by `4`. -/
private theorem dms_pstar_four_not_dvd {n : ℕ} (hn : n ∈ PStar) : ¬ (4 : ℤ) ∣ (n : ℤ) - 1 := by
  obtain ⟨-, x, y, hxy, he⟩ := hn
  have hpred : (n : ℤ) - 1 = x ^ 2 + y ^ 2 := by linarith
  rw [hpred]
  exact dms_not_four_dvd hxy

/-- An element of `𝒫*` has predecessor not divisible by `9`. -/
private theorem dms_pstar_nine_not_dvd {n : ℕ} (hn : n ∈ PStar) : ¬ (9 : ℤ) ∣ (n : ℤ) - 1 := by
  intro h9
  refine dms_pstar_three_not_dvd hn ?_
  exact (show (3 : ℤ) ∣ 9 by norm_num).trans h9

/-- `4 ∣ W`. -/
private theorem dms_W_dvd_four (J w : ℕ) (hJ : 5 ≤ J) : (4 : ℤ) ∣ WW J w :=
  (by norm_num : (4 : ℤ) ∣ 8).trans (dms_W_dvd_8 J w hJ)

/-- `9 ∣ W`. -/
private theorem dms_W_dvd_nine (J w : ℕ) : (9 : ℤ) ∣ WW J w :=
  (by norm_num : (9 : ℤ) ∣ 27).trans (dms_W_dvd_27 J w)

/-- In a class `b` with `4 ∤ b - 1` and `9 ∤ b - 1`, a `Good` value `W m + b` is a prime of `𝒫*`:
the representation `W m + b - 1 = a² + c²` is primitive, since a common factor `2` or `3` of `a`
and `c` would force `4` or `9` to divide `W m + b - 1`. -/
private theorem dms_good_pstar (J w : ℕ) (hJ : 5 ≤ J) {b : ℤ}
    (hb4 : ¬ (4 : ℤ) ∣ b - 1) (hb9 : ¬ (9 : ℤ) ∣ b - 1)
    {m : ℕ} (hm : 1 ≤ m) (hg : Good (WW J w * (m : ℤ) + b)) :
    (WW J w * (m : ℤ) + b).toNat ∈ PStar := by
  obtain ⟨hpos, hpr, a, c, he, k, hk⟩ := hg
  have hgcd : Int.gcd a c = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq6 : q ∣ 6 := by
      have h1 : q ∣ 6 ^ k := hqd.trans (Int.natCast_dvd_natCast.mp hk)
      exact hq.dvd_of_dvd_pow h1
    have hq23 : q = 2 ∨ q = 3 := by
      have h2 : q ∣ 2 * 3 := by simpa using hq6
      rcases hq.dvd_mul.mp h2 with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h)
    have hqa : (q : ℤ) ∣ a :=
      (Int.natCast_dvd_natCast.mpr hqd).trans (Int.gcd_dvd_left a c)
    have hqc : (q : ℤ) ∣ c :=
      (Int.natCast_dvd_natCast.mpr hqd).trans (Int.gcd_dvd_right a c)
    have hq2dvd : (q : ℤ) ^ 2 ∣ a ^ 2 + c ^ 2 := by
      obtain ⟨a', ha'⟩ := hqa
      obtain ⟨c', hc'⟩ := hqc
      exact ⟨a' ^ 2 + c' ^ 2, by rw [ha', hc']; ring⟩
    have hxd : (q : ℤ) ^ 2 ∣ WW J w * (m : ℤ) + b - 1 := by
      rw [he]; exact hq2dvd
    rcases hq23 with rfl | rfl
    · have hxd4 : (4 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 := by simpa using hxd
      have h4W : (4 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_four J w hJ) _
      have hb1 : (4 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := dvd_sub hxd4 h4W
      have heq : b - 1 = WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := by ring
      exact hb4 (by rw [heq]; exact hb1)
    · have hxd9 : (9 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 := by simpa using hxd
      have h9W : (9 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_nine J w) _
      have hb1 : (9 : ℤ) ∣ WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := dvd_sub hxd9 h9W
      have heq : b - 1 = WW J w * (m : ℤ) + b - 1 - WW J w * (m : ℤ) := by ring
      exact hb9 (by rw [heq]; exact hb1)
  have hx : (((WW J w * (m : ℤ) + b).toNat : ℕ) : ℤ) = WW J w * (m : ℤ) + b :=
    Int.toNat_of_nonneg hpos.le
  refine ⟨hpr, a, c, hgcd, ?_⟩
  linarith


/-- Covering: every element of `𝒫*` above `W` lies in exactly one of the classes of `dmsCls`,
i.e. it is `W m + b` with `1 ≤ m`, `1 ≤ b < W`, `W m + b` amenable and `4 ∤ b - 1`, `9 ∤ b - 1`. -/
private theorem dms_cls_cover (J w : ℕ) (hJ : 5 ≤ J) {n : ℕ} (hn : n ∈ PStar)
    (hnW : (WW J w).toNat < n) :
    ∃ b ∈ (Finset.Ico 1 (WW J w).toNat).filter (fun b : ℕ =>
        Amenable (WW J w) (b : ℤ) ∧ ¬ (4 : ℤ) ∣ (b : ℤ) - 1 ∧ ¬ (9 : ℤ) ∣ (b : ℤ) - 1),
      ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ) := by
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWn : WW J w < (n : ℤ) := by
    have h1 : (((WW J w).toNat : ℕ) : ℤ) < (n : ℤ) := by exact_mod_cast hnW
    rwa [Int.toNat_of_nonneg hWpos.le] at h1
  obtain ⟨m, B, hm, hB1, hBW, hdec, ham⟩ := dms_class J w hJ hn hWn
  have hBW' : B < WW J w := by
    rcases lt_or_eq_of_le hBW with h | h
    · exact h
    · exfalso
      have hdvd : (WW J w : ℤ) ∣ (n : ℤ) := ⟨(m : ℤ) + 1, by rw [hdec, h]; ring⟩
      have hdvd' : (((WW J w).toNat : ℕ) : ℤ) ∣ ((n : ℕ) : ℤ) := by
        rwa [Int.toNat_of_nonneg hWpos.le]
      have hnat : (WW J w).toNat ∣ n := Int.natCast_dvd_natCast.mp hdvd'
      have hpr : n.Prime := hn.1
      have h2 : 2 ≤ (WW J w).toNat := by
        have h216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hWpos (dms_W_dvd_216 J w hJ)
        omega
      rcases (Nat.dvd_prime hpr).mp hnat with h1 | h1 <;> omega
  have hB0 : (0 : ℤ) ≤ B := by linarith
  have hbZ : ((B.toNat : ℕ) : ℤ) = B := Int.toNat_of_nonneg hB0
  have hb1 : 1 ≤ B.toNat := by
    have h : (1 : ℤ) ≤ ((B.toNat : ℕ) : ℤ) := by rw [hbZ]; exact hB1
    omega
  have hbW : B.toNat < (WW J w).toNat := by
    have h : ((B.toNat : ℕ) : ℤ) < (((WW J w).toNat : ℕ) : ℤ) := by
      rw [hbZ, Int.toNat_of_nonneg hWpos.le]; exact hBW'
    omega
  have h4 : ¬ (4 : ℤ) ∣ ((B.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    intro h4d
    refine dms_pstar_four_not_dvd hn ?_
    have h4W : (4 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_four J w hJ) _
    have e : (n : ℤ) - 1 = WW J w * (m : ℤ) + (B - 1) := by linarith
    rw [e]
    exact dvd_add h4W h4d
  have h9 : ¬ (9 : ℤ) ∣ ((B.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    intro h9d
    refine dms_pstar_nine_not_dvd hn ?_
    have h9W : (9 : ℤ) ∣ WW J w * (m : ℤ) := Dvd.dvd.mul_right (dms_W_dvd_nine J w) _
    have e : (n : ℤ) - 1 = WW J w * (m : ℤ) + (B - 1) := by linarith
    rw [e]
    exact dvd_add h9W h9d
  refine ⟨B.toNat, ?_, m, hm, ?_⟩
  · simp only [mem_filter, mem_Ico]
    exact ⟨⟨hb1, hbW⟩, by rw [hbZ]; exact ham, h4, h9⟩
  · rw [hdec, hbZ]

/-- Two different classes are disjoint: `W m₁ + b₁ = W m₂ + b₂` with `0 ≤ bᵢ < W` forces
`b₁ = b₂`. -/
private theorem dms_cls_no_both (J w : ℕ) {b₁ b₂ : ℕ} {n : ℕ}
    (hb₁ : (b₁ : ℤ) < WW J w) (hb₂ : (b₂ : ℤ) < WW J w)
    (h₁ : ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b₁ : ℤ))
    (h₂ : ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b₂ : ℤ)) : b₁ = b₂ := by
  obtain ⟨m₁, -, he₁⟩ := h₁
  obtain ⟨m₂, -, he₂⟩ := h₂
  have hW : (0 : ℤ) < WW J w := dms_W_pos J w
  have hdvd : (WW J w : ℤ) ∣ (b₂ : ℤ) - (b₁ : ℤ) :=
    ⟨(m₁ : ℤ) - (m₂ : ℤ), by linarith⟩
  have hb1' : (0 : ℤ) ≤ (b₁ : ℤ) := Nat.cast_nonneg _
  have hb2' : (0 : ℤ) ≤ (b₂ : ℤ) := Nat.cast_nonneg _
  rcases le_total (b₁ : ℤ) (b₂ : ℤ) with h | h
  · have h0 : (0 : ℤ) ≤ (b₂ : ℤ) - (b₁ : ℤ) := by linarith
    have hlt : (b₂ : ℤ) - (b₁ : ℤ) < WW J w := by linarith
    have := Int.emod_eq_of_lt h0 hlt
    rw [Int.emod_eq_zero_of_dvd hdvd] at this
    omega
  · have h0 : (0 : ℤ) ≤ (b₁ : ℤ) - (b₂ : ℤ) := by linarith
    have hlt : (b₁ : ℤ) - (b₂ : ℤ) < WW J w := by linarith
    have hdvd' : (WW J w : ℤ) ∣ (b₁ : ℤ) - (b₂ : ℤ) := by
      rw [show (b₁ : ℤ) - (b₂ : ℤ) = -((b₂ : ℤ) - (b₁ : ℤ)) by ring]
      exact dvd_neg.mpr hdvd
    have := Int.emod_eq_of_lt h0 hlt
    rw [Int.emod_eq_zero_of_dvd hdvd'] at this
    omega

/-- There is an amenable class `b` with `1 ≤ b < W`, `4 ∤ b - 1` and `9 ∤ b - 1`: take
`b ≡ 3 (mod 8)`, `b ≡ 2 (mod 3)` and `b ≢ 0, 1 (mod p)` for `5 ≤ p ≤ w`. -/
private theorem dms_exists_cls (J w : ℕ) (hJ : 5 ≤ J) :
    ((Finset.Ico 1 (WW J w).toNat).filter (fun b : ℕ =>
        Amenable (WW J w) (b : ℤ) ∧ ¬ (4 : ℤ) ∣ (b : ℤ) - 1 ∧ ¬ (9 : ℤ) ∣ (b : ℤ) - 1)).Nonempty := by
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hSwP : ∀ q ∈ Sw w, q.Prime := fun q hq => (Sw_spec w q hq).1
  have hSw5 : ∀ q ∈ Sw w, 5 ≤ q := fun q hq => (Sw_spec w q hq).2
  obtain ⟨b, hb⟩ := exists_avoid (Sw w) (fun q hq => Sw_spec w q hq) 2
  obtain ⟨B₀, hB0a, hB0b⟩ := crt2 (by norm_num : IsCoprime (8 : ℤ) 3) (3 : ℤ) (2 : ℤ)
  have hcP : IsCoprime ((24 : ℤ)) (∏ p ∈ Sw w, (p : ℤ)) := by
    apply isCoprime_of_primes
    intro p hp hp24 hprod
    have hmem : p ∈ Sw w := prime_dvd_prod hSwP hp hprod
    have h5 := hSw5 p hmem
    have hp24' : p ∣ 24 := Int.natCast_dvd_natCast.mp hp24
    have h24 : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
    rw [h24] at hp24'
    rcases hp.dvd_mul.mp hp24' with h | h
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow h
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      omega
  obtain ⟨B, hBa, hBb⟩ := crt2 hcP B₀ b
  set Bf : ℤ := B % WW J w with hBf
  have hBfl : 0 ≤ Bf := Int.emod_nonneg _ hWpos.ne'
  have hBfu : Bf < WW J w := Int.emod_lt_of_pos _ hWpos
  have hW1 : ∀ d : ℤ, d ∣ WW J w → Bf ≡ B [ZMOD d] :=
    fun d hd => (Int.mod_modEq B (WW J w)).of_dvd hd
  have hB8 : Bf ≡ (3 : ℤ) [ZMOD 8] :=
    ((hW1 8 (dms_W_dvd_8 J w hJ)).trans
      (hBa.of_dvd (show (8 : ℤ) ∣ 24 by norm_num))).trans hB0a
  have hB3 : Bf ≡ (2 : ℤ) [ZMOD 3] :=
    ((hW1 3 (dms_W_dvd_3 J w)).trans
      (hBa.of_dvd (show (3 : ℤ) ∣ 24 by norm_num))).trans hB0b
  have hB3' : Bf - 1 ≡ (1 : ℤ) [ZMOD 3] := by
    have h := hB3.sub_right 1
    norm_num at h
    exact h
  have hB27 : ¬ (3 : ℤ) ∣ Bf - 1 := by
    intro hcon
    have h1 : (3 : ℤ) ∣ (1 : ℤ) := dvd_of_modEq hB3' hcon
    norm_num at h1
  have hbZ : ((Bf.toNat : ℕ) : ℤ) = Bf := Int.toNat_of_nonneg hBfl
  have hneq0 : Bf ≠ 0 := by
    intro h0
    have hd : (8 : ℤ) ∣ (3 : ℤ) := by
      rw [h0] at hB8
      exact dvd_of_modEq hB8 (dvd_zero (8 : ℤ))
    norm_num at hd
  have hb1 : 1 ≤ Bf.toNat := by
    have h : (0 : ℤ) < ((Bf.toNat : ℕ) : ℤ) := by rw [hbZ]; omega
    omega
  have hbW : Bf.toNat < (WW J w).toNat := by
    have h : ((Bf.toNat : ℕ) : ℤ) < (((WW J w).toNat : ℕ) : ℤ) := by
      rw [hbZ, Int.toNat_of_nonneg hWpos.le]; exact hBfu
    omega
  have ham : Amenable (WW J w) ((Bf.toNat : ℕ) : ℤ) := by
    rw [hbZ]
    refine amenable_of_local (J := J) (S := Sw w) (by omega) hSwP (j := 1) (by omega) (by omega) ?_
      ?_ ?_ ?_ ?_
    · have h := hB8.sub_right 1
      norm_num at h ⊢
      exact h
    · intro hcon
      have h1 : (3 : ℤ) ∣ (2 : ℤ) := dvd_of_modEq hB3 hcon
      norm_num at h1
    · intro hcon
      exact hB27 ((show (3 : ℤ) ∣ 27 by norm_num).trans hcon)
    · intro hcon
      exact absurd hcon hB27
    · intro p hp
      have ep : Bf ≡ b [ZMOD (p : ℤ)] :=
        (hW1 _ (dvd_Wmod_of_mem hp)).trans
          (hBb.of_dvd (show (p : ℤ) ∣ ∏ q ∈ Sw w, (q : ℤ) from dvd_prod_of_mem _ hp))
      exact ⟨fun h => (hb p hp).1 (dvd_of_modEq ep h),
        fun h => (hb p hp).2.1 (dvd_of_modEq (ep.sub_right 1) h)⟩
  have h4 : ¬ (4 : ℤ) ∣ ((Bf.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    intro hcon
    have h4mod : Bf - 1 ≡ (2 : ℤ) [ZMOD 4] := by
      have h' : Bf - 1 ≡ ((3 : ℤ) - 1) [ZMOD 8] := hB8.sub_right 1
      have e : ((3 : ℤ) - 1) = (2 : ℤ) := by norm_num
      rw [e] at h'
      exact h'.of_dvd (show (4 : ℤ) ∣ 8 by norm_num)
    have h4d : (4 : ℤ) ∣ (2 : ℤ) := dvd_of_modEq h4mod hcon
    norm_num at h4d
  have h9 : ¬ (9 : ℤ) ∣ ((Bf.toNat : ℕ) : ℤ) - 1 := by
    rw [hbZ]
    exact fun h => hB27 ((show (3 : ℤ) ∣ 9 by norm_num).trans h)
  refine ⟨Bf.toNat, ?_⟩
  simp only [mem_filter, mem_Ico]
  exact ⟨⟨hb1, hbW⟩, ham, h4, h9⟩


/-- The `χ ≡ 1` sum of Proposition 3.2 over `dyad M` is `#dyad M`. -/
private theorem dms_sum_one (M : ℕ) (t : ℤ) :
    ∑ n ∈ dyad M, (fun _ => (1 : ℝ)) (t - (n : ℤ)) = ((dyad M).card : ℝ) := by
  simp

/-- The `fW` sum of Proposition 3.2 over `dyad M` is the constant `(log M)^(3/2) (φ(W)/W)^(3/2)`
times the number of `n` in it with `Good (W n + b)`. -/
private theorem dms_sum_fW (J w : ℕ) (b : ℤ) (M : ℕ) :
    ∑ n ∈ dyad M, fW (WW J w) b M n =
      (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
        ((((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
            Good (WW J w * (n : ℤ) + b))).card : ℕ) : ℝ) := by
  simp only [fW]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A `Good` prime in a class counted by Proposition 3.2 gives a prime of `𝒫*` in the window of
the outer scale `N`, provided `W M ≤ N < W (M+1)`: the index window of `dyad M` sits inside the
window of `N`, except for at most one index at its top end. -/
private theorem dms_index_to_class (J w : ℕ) (hJ : 5 ≤ J) {M N : ℕ}
    (hWN : (WW J w).toNat * M ≤ N) (hWN' : N < (WW J w).toNat * (M + 1))
    {b : ℕ} (hb1 : 1 ≤ b) (hbW : (b : ℤ) < WW J w)
    (hb4 : ¬ (4 : ℤ) ∣ (b : ℤ) - 1) (hb9 : ¬ (9 : ℤ) ∣ (b : ℤ) - 1) :
    ((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
        Good (WW J w * (n : ℤ) + (b : ℤ)))).card
      ≤ ((range N).filter (fun p => N < 3 * p ∧ 3 * p < 2 * N ∧ p ∈ PStar ∧
          ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) = WW J w * (m : ℤ) + (b : ℤ))).card + 1 := by
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWnat : 0 < (WW J w).toNat := by omega
  set I : Finset ℕ := (dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
    Good (WW J w * (n : ℤ) + (b : ℤ))) with hI
  set Js : Finset ℕ := (range N).filter (fun p : ℕ => N < 3 * p ∧ 3 * p < 2 * N ∧ p ∈ PStar ∧
    ∃ m : ℕ, 1 ≤ m ∧ (p : ℤ) = WW J w * (m : ℤ) + (b : ℤ)) with hJs
  -- members of `I` give positive integers
  have hmemI : ∀ n ∈ I, (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
      Good (WW J w * (n : ℤ) + (b : ℤ)) := by
    intro n hn; rw [hI] at hn; exact (Finset.mem_filter.mp hn).2
  have hIge : ∀ n ∈ I, 1 ≤ n := by
    intro n hn
    have h1 := (hmemI n hn).1
    have h2 : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity : (0:ℝ) ≤ (M:ℝ)/3) h1
    have : 0 < n := by exact_mod_cast h2
    omega
  have hpos : ∀ n ∈ I, (0 : ℤ) < WW J w * (n : ℤ) + (b : ℤ) := by
    intro n hn
    have hn1 : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hIge n hn
    have hb1' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
    nlinarith [hWpos]
  have htoNat : ∀ n ∈ I, (((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℕ) : ℤ) =
      WW J w * (n : ℤ) + (b : ℤ) := fun n hn => Int.toNat_of_nonneg (hpos n hn).le
  -- the good part of `I` maps into `Js`
  set Ip : Finset ℕ := I.filter (fun n : ℕ => 3 * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * N) with hIp
  have hmap : Set.MapsTo (fun (n : ℕ) => (WW J w * (n : ℤ) + (b : ℤ)).toNat) ↑Ip ↑Js := by
    intro n hn
    simp only []
    rw [hIp, Finset.mem_coe, Finset.mem_filter] at hn
    obtain ⟨hnI, hgood⟩ := hn
    obtain ⟨hlo, hhi, hGood⟩ := hmemI n hnI
    have hn1 : 1 ≤ n := hIge n hnI
    have hz := htoNat n hnI
    have hp1 : 1 ≤ (WW J w * (n : ℤ) + (b : ℤ)).toNat := by
      have h := hpos n hnI; omega
    rw [hJs, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_, hgood, dms_good_pstar J w hJ hb4 hb9 hn1 hGood, n, hn1, by rw [hz]⟩
    · -- `(Wn+b).toNat < N`
      have hz' : (3 : ℤ) * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * (N : ℤ) := by
        exact_mod_cast hgood
      have hnn : (0 : ℤ) ≤ ((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
      have : ((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℤ) < (N : ℤ) := by linarith
      exact_mod_cast this
    · -- `N < 3 (Wn+b).toNat`
      have hM3 : (M : ℝ) < 3 * (n : ℝ) := by linarith
      have hM3' : M < 3 * n := (dms_win_lo M n).mp (by linarith)
      have h3n : M + 1 ≤ 3 * n := by omega
      have h3nZ : (M : ℤ) + 1 ≤ 3 * (n : ℤ) := by exact_mod_cast h3n
      have hWNZ : ((WW J w).toNat : ℤ) * (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hWN
      have hWNZ' : (N : ℤ) < ((WW J w).toNat : ℤ) * ((M : ℤ) + 1) := by exact_mod_cast hWN'
      have hWeq : (((WW J w).toNat : ℕ) : ℤ) = WW J w := Int.toNat_of_nonneg hWpos.le
      rw [hWeq] at hWNZ hWNZ'
      have hb1' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
      have hgoal : (N : ℤ) < 3 * (((WW J w * (n : ℤ) + (b : ℤ)).toNat : ℕ) : ℤ) := by
        rw [hz]
        nlinarith [h3nZ, hWpos]
      exact_mod_cast hgoal
  have hinj : Set.InjOn (fun (n : ℕ) => (WW J w * (n : ℤ) + (b : ℤ)).toNat) ↑Ip := by
    intro a ha c hc heq
    simp only [] at heq
    have h1 := htoNat a (by rw [hIp] at ha; exact (Finset.mem_filter.mp ha).1)
    have h2 := htoNat c (by rw [hIp] at hc; exact (Finset.mem_filter.mp hc).1)
    have : WW J w * (a : ℤ) + (b : ℤ) = WW J w * (c : ℤ) + (b : ℤ) := by
      rw [← h1, ← h2, heq]
    have h3 : (a : ℤ) = (c : ℤ) := by
      have := hWpos
      nlinarith
    exact_mod_cast h3
  have hcardIp : Ip.card ≤ Js.card := Finset.card_le_card_of_injOn _ hmap hinj
  -- the bad part of `I` has at most one element
  have hbad1 : (I.filter (fun n : ℕ => ¬ 3 * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * N)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha c hc
    rw [Finset.mem_filter] at ha hc
    obtain ⟨haI, haneg⟩ := ha
    obtain ⟨hcI, hcneg⟩ := hc
    push_neg at haneg hcneg
    have hza := htoNat a haI
    have hzc := htoNat c hcI
    have hla : (M : ℝ) / 3 < (a : ℝ) := (hmemI a haI).1
    have hlc : (M : ℝ) / 3 < (c : ℝ) := (hmemI c hcI).1
    have hua : (a : ℝ) < 2 * M / 3 := (hmemI a haI).2.1
    have huc : (c : ℝ) < 2 * M / 3 := (hmemI c hcI).2.1
    -- integral forms
    have ha3 : 2 * (N : ℤ) ≤ 3 * ((WW J w * (a : ℤ) + (b : ℤ)).toNat) := by exact_mod_cast haneg
    have hc3 : 2 * (N : ℤ) ≤ 3 * ((WW J w * (c : ℤ) + (b : ℤ)).toNat) := by exact_mod_cast hcneg
    have haU : 3 * (a : ℤ) < 2 * (M : ℤ) := by
      have := (dms_win_hi M a).mp (by linarith)
      exact_mod_cast this
    have hcU : 3 * (c : ℤ) < 2 * (M : ℤ) := by
      have := (dms_win_hi M c).mp (by linarith)
      exact_mod_cast this
    have hWNZ : ((WW J w).toNat : ℤ) * (M : ℤ) ≤ (N : ℤ) := by exact_mod_cast hWN
    have hWeq : (((WW J w).toNat : ℕ) : ℤ) = WW J w := Int.toNat_of_nonneg hWpos.le
    rw [hWeq] at hWNZ
    have hb1' : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
    have hlt1 : (a : ℤ) - (c : ℤ) < 1 := by
      rw [← hza] at *
      nlinarith
    have hlt2 : (c : ℤ) - (a : ℤ) < 1 := by
      rw [← hzc] at *
      nlinarith
    have h1 : (a : ℤ) ≤ (c : ℤ) := by linarith
    have h2 : (c : ℤ) ≤ (a : ℤ) := by linarith
    omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := I)
    (fun n : ℕ => 3 * ((WW J w * (n : ℤ) + (b : ℤ)).toNat) < 2 * N)
  have : Ip.card ≤ Js.card := hcardIp
  rw [hIp] at this
  omega


/-- The numerical core of the pigeonhole step: with `M ≍ N/W`, `Lw = (log w)^(3/2)`,
`LM = (log M)^(3/2) ≤ LN = (log N)^(3/2)` and `φ ≤ 1/log w`, the per-class lower bound
`δ₀ (M/16)/(LM φ^(3/2)) - 1` dominates `(δ₀/64) Lw N/(W (log N)^(3/2))`. -/
private theorem dms_arith {δ₀ lw Lw LM LN WN M N φ : ℝ}
    (hδ₀ : 0 < δ₀) (hWN : 0 < WN) (hN : 0 < N)
    (hlw1 : 1 ≤ lw) (hLw : Lw = lw ^ ((3 : ℝ) / 2))
    (hφ0 : 0 < φ) (hφ : φ ≤ 1 / lw)
    (hLM0 : 0 < LM) (hLNL : LM ≤ LN)
    (hM : N / (2 * WN) ≤ M)
    (hbig : 64 * WN * LN ≤ δ₀ * N) :
    δ₀ / 64 * (Lw * N / (WN * LN)) ≤ δ₀ * (M / 16) / (LM * φ ^ ((3 : ℝ) / 2)) - 1 := by
  have hlwpos : (0 : ℝ) < lw := by linarith
  have hφ32 : 0 < φ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hφ0 _
  have hLw1 : 1 ≤ Lw := by rw [hLw]; exact Real.one_le_rpow hlw1 (by norm_num)
  have hLN0 : 0 < LN := lt_of_lt_of_le hLM0 hLNL
  have hWLN : 0 < WN * LN := mul_pos hWN hLN0
  -- `(log w)^(3/2) φ^(3/2) ≤ 1`
  have hlw32φ : lw ^ ((3 : ℝ) / 2) * φ ^ ((3 : ℝ) / 2) ≤ 1 := by
    have h1 : lw * φ ≤ 1 := by
      rw [le_div_iff₀ hlwpos] at hφ
      linarith
    calc lw ^ ((3 : ℝ) / 2) * φ ^ ((3 : ℝ) / 2) = (lw * φ) ^ ((3 : ℝ) / 2) :=
          (Real.mul_rpow hlwpos.le hφ0.le).symm
      _ ≤ (1 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = 1 := Real.one_rpow _
  -- `N ≤ 2 W M`
  have hNLN : N ≤ 2 * WN * M := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * WN)] at hM
    linarith
  -- the key product inequality
  have hkey : Lw * N * LM * φ ^ ((3 : ℝ) / 2) ≤ 2 * M * WN * LN := by
    calc Lw * N * LM * φ ^ ((3 : ℝ) / 2)
        = (lw ^ ((3 : ℝ) / 2) * φ ^ ((3 : ℝ) / 2)) * (N * LM) := by rw [hLw]; ring
      _ ≤ 1 * (N * LM) := mul_le_mul_of_nonneg_right hlw32φ (by positivity)
      _ = N * LM := one_mul _
      _ ≤ N * LN := mul_le_mul_of_nonneg_left hLNL (by positivity)
      _ ≤ (2 * WN * M) * LN := mul_le_mul_of_nonneg_right hNLN (by positivity)
      _ = 2 * M * WN * LN := by ring
  -- hence half of the left side is below the per-class bound
  have hhalf : δ₀ * (Lw * N / (WN * LN)) / 32 ≤ δ₀ * (M / 16) / (LM * φ ^ ((3 : ℝ) / 2)) := by
    have hdiv : Lw * N * LM * φ ^ ((3 : ℝ) / 2) / (WN * LN) ≤ 2 * M := by
      rw [div_le_iff₀ hWLN]; linarith
    have heq : Lw * N / (WN * LN) * (16 * LM * φ ^ ((3 : ℝ) / 2)) =
        16 * (Lw * N * LM * φ ^ ((3 : ℝ) / 2) / (WN * LN)) := by
      field_simp
    have h16 : Lw * N / (WN * LN) * (16 * LM * φ ^ ((3 : ℝ) / 2)) ≤ M * 32 := by
      rw [heq]; linarith
    have hgoal : Lw * N / (WN * LN) / 32 ≤ M / (16 * LM * φ ^ ((3 : ℝ) / 2)) :=
      (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 32)
        (by positivity : (0 : ℝ) < 16 * LM * φ ^ ((3 : ℝ) / 2))).mpr (by linarith)
    calc δ₀ * (Lw * N / (WN * LN)) / 32 = δ₀ * (Lw * N / (WN * LN) / 32) := by ring
      _ ≤ δ₀ * (M / (16 * LM * φ ^ ((3 : ℝ) / 2))) := by
          exact mul_le_mul_of_nonneg_left hgoal hδ₀.le
      _ = δ₀ * (M / 16) / (LM * φ ^ ((3 : ℝ) / 2)) := by
          field_simp
  -- `δ₀ Lw N/(W log N^(3/2)) ≥ 64`
  have h64 : 64 ≤ δ₀ * (Lw * N / (WN * LN)) := by
    have h1 : N / (WN * LN) ≤ Lw * N / (WN * LN) := by
      rw [show Lw * N / (WN * LN) = Lw * (N / (WN * LN)) by ring]
      nlinarith [hLw1, show (0 : ℝ) ≤ N / (WN * LN) by positivity]
    have h2 : (64 : ℝ) ≤ δ₀ * (N / (WN * LN)) := by
      have hdiv : (64 : ℝ) ≤ δ₀ * N / (WN * LN) := by
        rw [le_div_iff₀ hWLN]; linarith
      calc (64 : ℝ) ≤ δ₀ * N / (WN * LN) := hdiv
        _ = δ₀ * (N / (WN * LN)) := by ring
    nlinarith
  linarith

/-- LEAF: page 17, proof of Theorem 1.3, display (4.6). With `W`, `w`, `J` as in (3.3) and
`J = ⌊10/δ⌋`, the pigeonhole principle over the amenable residues `1 ≤ B ≤ W`, the lower bound
for `|𝒫* ∩ (N/3, 2N/3)|` from Proposition 3.2 with `χ ≡ 1`, and the Chinese remainder count
of at most `10^10 W (log w)^(-3/2)` amenable residues give one amenable `B` and an infinite
set `𝒩'` with `|A_B ∩ (N/3, 2N/3)| ≥ δ₁ δ (log w)^(3/2) N / (W (log N)^(3/2))`, where
`A_B = A ∩ {W n + B : n ≥ 1}` and `δ₁ > 0` is absolute. Class HARD. -/
private theorem leaf_pigeonhole_4_6_T13 :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (A : Set ℕ), A ⊆ PStar → ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
        δ * (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar} : ℝ) ≤
          (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A} : ℝ)) →
      ∃ w₁ : ℝ, ∀ w : ℕ, wBig ≤ w → w₁ ≤ w →
        ∃ B : ℤ, 1 ≤ B ∧ B ≤ WW (⌊10 / δ⌋₊) w ∧ Amenable (WW (⌊10 / δ⌋₊) w) B ∧
          ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
            δ₁ * δ * Real.log w ^ ((3 : ℝ) / 2) * N /
                ((WW (⌊10 / δ⌋₊) w : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
              (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A ∧
                  ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW (⌊10 / δ⌋₊) w * m + B} : ℝ) := by
  obtain ⟨δ₀, C₀, hδ₀, hC₀, hP32⟩ := paper_weighted_prime_input
  refine ⟨δ₀ / 64, by positivity, ?_⟩
  intro A hA δ hδ0 hδ1 hdense
  have hJ5 : 5 ≤ ⌊10 / δ⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hδ0]
    push_cast
    linarith
  refine ⟨max wBig ((24 * C₀) ^ 3 + 1), ?_⟩
  intro w hwBig hw1
  have hw10 : (10 : ℝ) ≤ (w : ℝ) := dms_wBig_ge_ten.trans hwBig
  have hwpos : (0 : ℝ) < (w : ℝ) := by linarith
  have hwC : C₀ / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 / 24 := by
    have h24 : 24 * C₀ ≤ (w : ℝ) ^ ((1 : ℝ) / 3) := by
      have h1 : (24 * C₀) ^ 3 ≤ (w : ℝ) := by
        have h0 : (24 * C₀) ^ 3 + 1 ≤ max wBig ((24 * C₀) ^ 3 + 1) := le_max_right _ _
        linarith
      have h2 : ((24 * C₀) ^ 3) ^ ((1 : ℝ) / 3) ≤ (w : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      have h3 : ((24 * C₀) ^ 3) ^ ((1 : ℝ) / 3) = 24 * C₀ := by
        rw [← Real.rpow_natCast (24 * C₀) 3, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hwpos _)]
    nlinarith
  set J : ℕ := ⌊10 / δ⌋₊ with hJdef
  have hJ5' : 5 ≤ J := by rw [hJdef]; exact hJ5
  set Wn : ℕ := (WW J w).toNat with hWndef
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWnZ : ((Wn : ℕ) : ℤ) = WW J w := by
    rw [hWndef]; exact Int.toNat_of_nonneg hWpos.le
  have hWn216 : 216 ≤ Wn := by
    have h216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hWpos (dms_W_dvd_216 J w hJ5')
    have h2 : (216 : ℤ) ≤ ((Wn : ℕ) : ℤ) := by rwa [hWnZ]
    exact_mod_cast h2
  have hWnpos : 0 < Wn := by omega
  have hWnR : (0 : ℝ) < (Wn : ℝ) := by exact_mod_cast hWnpos
  have hφ0 : 0 < (Nat.totient (WW J w).toNat : ℝ) / (WW J w) := by
    have h1 : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr (by omega)
    have h2 : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by exact_mod_cast h1
    have h3 : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hWpos
    exact div_pos h2 h3
  have hφle : (Nat.totient (WW J w).toNat : ℝ) / (WW J w) ≤ 1 / Real.log w :=
    dms_phi_ratio_le J w hJ5' hwBig
  have hlogw1 : (1 : ℝ) ≤ Real.log w := by
    rw [Real.le_log_iff_exp_le hwpos]
    have h := Real.exp_one_lt_d9
    linarith
  obtain ⟨N₀, hN₀⟩ := hP32 1 J w hJ5' hwBig (by
    have h1 : ((1 : ℕ) : ℝ) ^ 20 = 1 := by norm_num
    rw [h1]; linarith)
  set Cls : Finset ℕ := (Finset.Ico 1 Wn).filter (fun b : ℕ =>
    Amenable (WW J w) (b : ℤ) ∧ ¬ (4 : ℤ) ∣ (b : ℤ) - 1 ∧ ¬ (9 : ℤ) ∣ (b : ℤ) - 1) with hCls
  have hClsne : Cls.Nonempty := by
    have h := dms_exists_cls J w hJ5'
    rwa [hCls, hWndef]
  have hWnreal : ((Wn : ℕ) : ℝ) = ((WW J w : ℤ) : ℝ) := by
    rw [← hWnZ]; push_cast; ring
  -- the count set of a class
  let Count : ℕ → ℕ → Finset ℕ := fun b N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ))
  let PCount : ℕ → ℕ → Finset ℕ := fun b N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar ∧ ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ))
  let Pwin : ℕ → Finset ℕ := fun N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ PStar)
  let Awin : ℕ → Finset ℕ := fun N => (range N).filter (fun n : ℕ =>
    N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A)
  -- MAIN: every threshold admits a scale and a class with the required count
  have hmain : ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧ ∃ b ∈ Cls,
      δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N / ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
        ((Count b N).card : ℝ) := by
    intro X
    set Θ : ℕ := max ((N₀ + 1) * Wn) (max (16 * Wn) (max (3 * Wn + 1)
      (⌈(((384 : ℝ) * Wn) / δ₀) ^ 2⌉₊ + 1))) with hΘ
    obtain ⟨N, hNX, hdens⟩ := hdense (max X Θ)
    have hXN : X ≤ N := le_trans (le_max_left _ _) hNX
    have hΘN : Θ ≤ N := le_trans (le_max_right _ _) hNX
    have hN1 : (N₀ + 1) * Wn ≤ N := le_trans (le_max_left _ _) hΘN
    have hN2 : 16 * Wn ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hΘN
    have hN3 : 3 * Wn + 1 ≤ N :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hΘN
    have hN4 : ⌈(((384 : ℝ) * Wn) / δ₀) ^ 2⌉₊ + 1 ≤ N :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hΘN
    set M : ℕ := N / Wn with hMdef
    have hNpos : 0 < N := by omega
    have hMpos : 0 < M := by
      rw [hMdef]; exact Nat.div_pos (by omega : Wn ≤ N) hWnpos
    have hMle : M ≤ N := Nat.div_le_self N Wn
    have hMgeN₀ : N₀ ≤ M := by
      rw [hMdef, Nat.le_div_iff_mul_le hWnpos]
      calc N₀ * Wn ≤ (N₀ + 1) * Wn := Nat.mul_le_mul_right _ (Nat.le_succ N₀)
        _ ≤ N := hN1
    have hMge16 : 16 ≤ M := by
      rw [hMdef, Nat.le_div_iff_mul_le hWnpos]
      exact hN2
    have hWM : Wn * M ≤ N := by rw [hMdef, mul_comm]; exact Nat.div_mul_le_self N Wn
    have hWM' : N < Wn * (M + 1) := by
      have h1 : N / Wn < M + 1 := by rw [hMdef]; exact Nat.lt_succ_self M
      have h2 := (Nat.div_lt_iff_lt_mul hWnpos).mp h1
      rwa [mul_comm] at h2
    -- every element of the window exceeds `W`
    have hwinlarge : ∀ n ∈ Pwin N, Wn < n := by
      intro n hn
      simp only [Pwin, Finset.mem_filter, Finset.mem_range] at hn
      omega
    have hmemcls : ∀ n ∈ Pwin N, ∃ b ∈ Cls, ∃ m : ℕ, 1 ≤ m ∧
        (n : ℤ) = WW J w * (m : ℤ) + (b : ℤ) := by
      intro n hn
      have hn' := hn
      simp only [Pwin, Finset.mem_filter, Finset.mem_range] at hn'
      obtain ⟨-, -, -, hnP⟩ := hn'
      have h2 : (WW J w).toNat < n := by rw [← hWndef]; exact hwinlarge n hn
      exact dms_cls_cover J w hJ5' hnP h2
    have hb_lt : ∀ b ∈ Cls, (b : ℤ) < WW J w := by
      intro b hb
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hb
      have h1 : (b : ℤ) < ((Wn : ℕ) : ℤ) := by exact_mod_cast hb.1.2
      rwa [hWnZ] at h1
    -- the class sets partition the `A`-window
    have hAW : Awin N = Cls.biUnion (fun b => Count b N) := by
      ext n
      simp only [Awin, Count, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨h0, h1, h2, hnA⟩
        obtain ⟨b, hb, m, hm, he⟩ := hmemcls n (by
          simp only [Pwin, Finset.mem_filter, Finset.mem_range]
          exact ⟨h0, h1, h2, hA hnA⟩)
        exact ⟨b, hb, h0, h1, h2, hnA, m, hm, he⟩
      · rintro ⟨b, -, h0, h1, h2, hnA, -⟩
        exact ⟨h0, h1, h2, hnA⟩
    have hdisjC : (Cls : Set ℕ).PairwiseDisjoint (fun b => Count b N) := by
      intro b1 hb1 b2 hb2 hne
      show Disjoint (Count b1 N) (Count b2 N)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Count, Finset.mem_filter] at hn1 hn2
      obtain ⟨-, -, -, -, m1, hm1, he1⟩ := hn1
      obtain ⟨-, -, -, -, m2, hm2, he2⟩ := hn2
      exact hne (dms_cls_no_both J w (hb_lt b1 hb1) (hb_lt b2 hb2)
        ⟨m1, hm1, he1⟩ ⟨m2, hm2, he2⟩)
    have hdisjP : (Cls : Set ℕ).PairwiseDisjoint (fun b => PCount b N) := by
      intro b1 hb1 b2 hb2 hne
      show Disjoint (PCount b1 N) (PCount b2 N)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [PCount, Finset.mem_filter] at hn1 hn2
      obtain ⟨-, -, -, -, m1, hm1, he1⟩ := hn1
      obtain ⟨-, -, -, -, m2, hm2, he2⟩ := hn2
      exact hne (dms_cls_no_both J w (hb_lt b1 hb1) (hb_lt b2 hb2)
        ⟨m1, hm1, he1⟩ ⟨m2, hm2, he2⟩)
    have hPsub : Cls.biUnion (fun b => PCount b N) ⊆ Pwin N := by
      intro n hn
      simp only [Finset.mem_biUnion, PCount, Pwin, Finset.mem_filter, Finset.mem_range] at hn ⊢
      obtain ⟨b, -, h0, h1, h2, hnP, -⟩ := hn
      exact ⟨h0, h1, h2, hnP⟩
    have hPwge : (∑ b ∈ Cls, ((PCount b N).card : ℝ)) ≤ ((Pwin N).card : ℝ) := by
      have h1 : (Cls.biUnion (fun b => PCount b N)).card ≤ (Pwin N).card :=
        Finset.card_le_card hPsub
      rw [Finset.card_biUnion hdisjP] at h1
      exact_mod_cast h1
    have hAwcard : ((Awin N).card : ℝ) = ∑ b ∈ Cls, ((Count b N).card : ℝ) := by
      rw [hAW, Finset.card_biUnion hdisjC, Nat.cast_sum]
    -- the per-class lower bound
    have hcls : ∀ b ∈ Cls, δ₀ * ((M : ℝ) / 16) /
        (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2))
        - 1 ≤ ((PCount b N).card : ℝ) := by
      intro b hb
      have hbmem : b ∈ Cls := hb
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hb
      obtain ⟨⟨hb1, hbW⟩, ham, hb4, hb9⟩ := hb
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := by exact_mod_cast (show 0 ≤ b by omega)
      have ht1 : (M : ℝ) / 3 < (((M / 2 : ℕ)) : ℝ) := by
        have h : M < 3 * (M / 2) := by omega
        have h' : (M : ℝ) < 3 * (((M / 2 : ℕ)) : ℝ) := by exact_mod_cast h
        linarith
      have ht2 : (((M / 2 : ℕ)) : ℝ) < 2 * (M : ℝ) / 3 := by
        have h : (((M / 2 : ℕ)) : ℝ) ≤ (M : ℝ) / 2 := Nat.cast_div_le
        linarith
      have hP := hN₀ (fun _ => (1 : ℝ)) (fun _ => zero_le_one) dms_fourier_one (b : ℤ) hb0
        (hb_lt b hbmem) ham M hMgeN₀ (((M / 2 : ℕ)) : ℤ) ht1 ht2
      rw [dms_sum_one M (((M / 2 : ℕ)) : ℤ)] at hP
      have hone : ∀ n : ℕ, (fun _ => (1 : ℝ)) ((((M / 2 : ℕ)) : ℤ) - (n : ℤ)) = 1 := fun n => rfl
      simp only [hone, mul_one] at hP
      rw [dms_sum_fW J w (b : ℤ) M] at hP
      have hdyad : (M : ℝ) / 6 ≤ ((dyad M).card : ℝ) := dms_dyad_card_ge M (by omega)
      have hCw : C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3) ≤ (M : ℝ) / 24 := by
        have h1 : (0 : ℝ) ≤ (M : ℝ) := by positivity
        calc C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3)
            = (C₀ / (w : ℝ) ^ ((1 : ℝ) / 3)) * (M : ℝ) := by ring
          _ ≤ (1 / 24) * (M : ℝ) := mul_le_mul_of_nonneg_right hwC h1
          _ = (M : ℝ) / 24 := by ring
      have hstep : δ₀ * ((M : ℝ) / 16) ≤
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
            (((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
              Good (WW J w * (n : ℤ) + (b : ℤ)))).card : ℝ) := by
        have hkey : (M : ℝ) / 16 ≤ ((dyad M).card : ℝ) - C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3) := by
          linarith
        calc δ₀ * ((M : ℝ) / 16)
            ≤ δ₀ * (((dyad M).card : ℝ) - C₀ * (M : ℝ) / (w : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hkey hδ₀.le
          _ ≤ _ := hP
      have hidx : ((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
          Good (WW J w * (n : ℤ) + (b : ℤ)))).card ≤ (PCount b N).card + 1 :=
        dms_index_to_class (J := J) (w := w) hJ5' hWM hWM' (b := b) hb1 (hb_lt b hbmem) hb4 hb9
      have hcpos : 0 < Real.log M ^ ((3 : ℝ) / 2) *
          ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2) := by
        have h1 : 0 < Real.log M := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
        positivity
      have hfin : δ₀ * ((M : ℝ) / 16) ≤
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
            (((PCount b N).card : ℝ) + 1) := by
        refine le_trans hstep ?_
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        have h' : (((dyad M).filter (fun n : ℕ => (M : ℝ) / 3 < (n : ℝ) ∧ (n : ℝ) < 2 * M / 3 ∧
            Good (WW J w * (n : ℤ) + (b : ℤ)))).card : ℝ) ≤ ((PCount b N).card : ℝ) + 1 := by
          exact_mod_cast hidx
        linarith
      have hfin2 : δ₀ * ((M : ℝ) / 16) /
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2))
          ≤ ((PCount b N).card : ℝ) + 1 := by
        rw [div_le_iff₀ hcpos]
        calc δ₀ * ((M : ℝ) / 16)
            ≤ (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) *
                (((PCount b N).card : ℝ) + 1) := hfin
          _ = (((PCount b N).card : ℝ) + 1) *
                (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) := by
              ring
      linarith
    -- pigeonhole over the classes
    have hpig : ∃ b ∈ Cls, δ * (δ₀ * ((M : ℝ) / 16) /
        (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) - 1)
        ≤ ((Count b N).card : ℝ) := by
      have hsumP : δ * (∑ b ∈ Cls, ((PCount b N).card : ℝ)) ≤ ((Awin N).card : ℝ) := by
        have h2 : δ * (∑ b ∈ Cls, ((PCount b N).card : ℝ)) ≤ δ * ((Pwin N).card : ℝ) :=
          mul_le_mul_of_nonneg_left hPwge hδ0.le
        linarith [hdens]
      have hsumC : ((Awin N).card : ℝ) = ∑ b ∈ Cls, ((Count b N).card : ℝ) := hAwcard
      exact dms_pigeonhole Cls (fun b => ((Count b N).card : ℝ)) (fun b => ((PCount b N).card : ℝ))
        δ (δ₀ * ((M : ℝ) / 16) /
          (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) - 1)
        hClsne (fun b hb => hcls b hb) hδ0.le (by
          rw [← hsumC]
          exact hsumP)
    obtain ⟨b, hbCls, hbC⟩ := hpig
    refine ⟨N, hXN, b, hbCls, ?_⟩
    -- the numerical step
    have hNbig : (N : ℝ) < (Wn : ℝ) * ((M : ℝ) + 1) := by exact_mod_cast hWM'
    have hMleR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hMle
    have hMhalf : (N : ℝ) / (2 * (Wn : ℝ)) ≤ (M : ℝ) := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (Wn : ℝ))]
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      nlinarith [hNbig, hM1, hWnR]
    have hLM0 : 0 < Real.log M ^ ((3 : ℝ) / 2) := by
      have h1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
      exact Real.rpow_pos_of_pos (Real.log_pos h1) _
    have hLMle : Real.log M ^ ((3 : ℝ) / 2) ≤ Real.log N ^ ((3 : ℝ) / 2) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      refine Real.rpow_le_rpow (Real.log_nonneg hM1) ?_ (by norm_num)
      exact Real.log_le_log (by positivity) hMleR
    have hbig : 64 * (Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2) ≤ δ₀ * (N : ℝ) := by
      have hceil : (((384 : ℝ) * Wn) / δ₀) ^ 2 ≤ (N : ℝ) := by
        have h5 : ⌈(((384 : ℝ) * Wn) / δ₀) ^ 2⌉₊ ≤ N := by omega
        exact Nat.le_of_ceil_le h5
      have hlog := dms_log_pow_le_sqrt (N := N) (by omega)
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hlow : (384 : ℝ) * Wn / δ₀ ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (by positivity) (by positivity)]
        exact hceil
      have hlow2 : (384 : ℝ) * Wn ≤ δ₀ * Real.sqrt (N : ℝ) := by
        have h6 := mul_le_mul_of_nonneg_right hlow hδ₀.le
        rw [div_mul_cancel₀ _ hδ₀.ne'] at h6
        linarith
      have hstep1 : 64 * (Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2) ≤
          64 * (Wn : ℝ) * (6 * Real.sqrt (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      calc 64 * (Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)
          ≤ 64 * (Wn : ℝ) * (6 * Real.sqrt (N : ℝ)) := hstep1
        _ = ((384 : ℝ) * Wn) * Real.sqrt (N : ℝ) := by ring
        _ ≤ (δ₀ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_right hlow2 (Real.sqrt_nonneg _)
        _ = δ₀ * (N : ℝ) := by
            rw [show (δ₀ * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ)
                = δ₀ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) by ring, hsq]
    have harith := dms_arith (δ₀ := δ₀) (lw := Real.log w) (Lw := Real.log w ^ ((3 : ℝ) / 2))
      (LM := Real.log M ^ ((3 : ℝ) / 2)) (LN := Real.log N ^ ((3 : ℝ) / 2)) (WN := (Wn : ℝ))
      (M := (M : ℝ)) (N := (N : ℝ)) (φ := (Nat.totient (WW J w).toNat : ℝ) / (WW J w))
      hδ₀ hWnR (by exact_mod_cast hNpos) hlogw1 rfl hφ0 hφle hLM0 hLMle hMhalf hbig
    have hsplit : δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N /
        ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2))
        = δ * (δ₀ / 64 * (Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
            ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)))) := by
      field_simp
    calc δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N / ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2))
        = δ * (δ₀ / 64 * (Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
            ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)))) := hsplit
      _ ≤ δ * (δ₀ * ((M : ℝ) / 16) /
            (Real.log M ^ ((3 : ℝ) / 2) * ((Nat.totient (WW J w).toNat : ℝ) / (WW J w)) ^ ((3 : ℝ) / 2)) - 1) :=
          mul_le_mul_of_nonneg_left harith hδ0.le
      _ ≤ ((Count b N).card : ℝ) := hbC
  -- finite pigeonhole over the classes
  have hfix : ∃ b ∈ Cls, ∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
      δ₀ / 64 * δ * Real.log w ^ ((3 : ℝ) / 2) * N / ((Wn : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
        ((Count b N).card : ℝ) := by
    by_contra hcon
    push_neg at hcon
    choose f hf using hcon
    let g : ℕ → ℕ := fun b => if h : b ∈ Cls then f b h else 0
    obtain ⟨N, hNX, b, hb, hbN⟩ := hmain (Cls.sup g + 1)
    have h1 : g b ≤ Cls.sup g := Finset.le_sup hb
    have h2 : g b = f b hb := by simp only [g]; rw [dif_pos hb]
    rw [h2] at h1
    exact not_le.mpr (hf b hb N (le_trans (le_trans h1 (Nat.le_succ _)) hNX)) hbN
  obtain ⟨b, hbCls, hbX⟩ := hfix
  refine ⟨(b : ℤ), ?_, ?_, ?_, ?_⟩
  · have hb1 : 1 ≤ b := by
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hbCls
      exact hbCls.1.1
    exact_mod_cast hb1
  · have hbW : b < Wn := by
      simp only [hCls, Finset.mem_filter, Finset.mem_Ico] at hbCls
      exact hbCls.1.2
    have h1 : (b : ℤ) < ((Wn : ℕ) : ℤ) := by exact_mod_cast hbW
    rw [hWnZ] at h1
    exact le_of_lt h1
  · simp only [hCls, Finset.mem_filter] at hbCls
    exact hbCls.2.1
  · intro X
    obtain ⟨N, hNX, hbound⟩ := hbX X
    refine ⟨N, hNX, ?_⟩
    rw [hWnreal] at hbound
    rw [hJdef] at hbound
    exact hbound


/-- A positive integer in `PStar` is `Good` as an integer. -/
private theorem dms_good_of_pstar {n : ℕ} (hn : n ∈ PStar) : Good (n : ℤ) := by
  obtain ⟨hp, x, y, hxy, he⟩ := hn
  have hpos : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hp.pos
  have hto : ((n : ℤ)).toNat = n := Int.toNat_natCast n
  refine ⟨hpos, ?_, ?_⟩
  · rw [hto]; exact hp
  · refine ⟨x, y, ?_, 0, ?_⟩
    · linarith
    · rw [hxy]; norm_num

/-- The dyadic block `[2^k, 2^(k+1)-1]` lies in the middle third window of `3 * 2^k - 1`. -/
private theorem dms_block_lo (k m : ℕ) (hm : 2 ^ k ≤ m) : 3 * 2 ^ k - 1 < 3 * m := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

private theorem dms_block_hi (k m : ℕ) (hm : m ≤ 2 ^ (k + 1) - 1) :
    3 * m < 2 * (3 * 2 ^ k - 1) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

private theorem dms_block_lt (k m : ℕ) (hm : m ≤ 2 ^ (k + 1) - 1) : m < 3 * 2 ^ k - 1 := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  omega

/-- The mass bound for one amenable residue class bounds the number of good values in the
dyadic block `[2^k, 2^(k+1)-1]` by `K * (3 * 2^k - 1)` divided by the logarithmic weight. -/
private theorem dms_block_count_le
    (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w)
    (K : ℝ) (hK : 0 < K)
    (hmass : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
       ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ))
    (B : ℤ) (hB0 : 0 ≤ B) (hBW : B < WW J w) (hBam : Amenable (WW J w) B) (k : ℕ) :
    (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        (Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) *
          ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
  set W0 : ℤ := WW J w with hW0
  set Nk : ℕ := 3 * 2 ^ k - 1 with hNk
  set Lw : ℝ := Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) *
      ((Nat.totient W0.toNat : ℝ) / (W0 : ℝ)) ^ ((3 : ℝ) / 2) with hLw
  have hWpos : (0 : ℤ) < W0 := hW0 ▸ dms_W_pos J w
  have hWreal : (0 : ℝ) < (W0 : ℝ) := by exact_mod_cast hWpos
  have hWnatpos : 0 < W0.toNat := by
    have h1 : (0 : ℤ) < (W0.toNat : ℤ) := by rw [Int.toNat_of_nonneg hWpos.le]; exact hWpos
    omega
  have htotpos : (0 : ℝ) < (Nat.totient W0.toNat : ℝ) := by
    have : 0 < Nat.totient W0.toNat := Nat.totient_pos.mpr hWnatpos
    exact_mod_cast this
  have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNk2 : 2 ≤ Nk := by rw [hNk]; omega
  have hNkpos : (0 : ℝ) < (Nk : ℝ) := by exact_mod_cast (by omega : 0 < Nk)
  have hlogpos : 0 < Real.log (Nk : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Nk))
  have hrpos : 0 < (Nat.totient W0.toNat : ℝ) / (W0 : ℝ) := div_pos htotpos hWreal
  have hLwpos : 0 < Lw := by
    rw [hLw]
    exact mul_pos (Real.rpow_pos_of_pos hlogpos _) (Real.rpow_pos_of_pos hrpos _)
  set S : Finset ℕ := (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
      (fun m => Good (W0 * (m : ℤ) + B)) with hS
  have hSsub : S ⊆ range Nk := by
    intro m hm
    simp only [hS, mem_filter, mem_Icc] at hm
    rw [mem_range]
    have hlt := dms_block_lt k m hm.1.2
    rw [hNk]; exact hlt
  have hsup : ∀ m ∈ S, (Nk : ℝ) / 3 < (m : ℝ) ∧ (m : ℝ) < 2 * Nk / 3 := by
    intro m hm
    simp only [hS, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hm2⟩, hgood⟩ := hm
    have hlo : Nk < 3 * m := by rw [hNk]; exact dms_block_lo k m hm1
    have hhi : 3 * m < 2 * Nk := by rw [hNk]; exact dms_block_hi k m hm2
    exact ⟨(dms_win_lo Nk m).mpr hlo, (dms_win_hi Nk m).mpr hhi⟩
  have hfweq : ∀ m ∈ S, fW W0 B Nk m = Lw := by
    intro m hm
    obtain ⟨h1, h2⟩ := hsup m hm
    have hgood : Good (W0 * (m : ℤ) + B) := (mem_filter.mp hm).2
    unfold fW
    rw [if_pos ⟨h1, h2, hgood⟩]
  have hsumS : ∑ m ∈ S, fW W0 B Nk m = (S.card : ℝ) * Lw := by
    calc ∑ m ∈ S, fW W0 B Nk m = ∑ m ∈ S, Lw :=
          Finset.sum_congr rfl (fun m hm => hfweq m hm)
      _ = (S.card : ℝ) * Lw := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hle : ∑ m ∈ S, fW W0 B Nk m ≤ ∑ n ∈ range Nk, fW W0 B Nk n := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hSsub
    intro x hx hxnot
    exact fW_nonneg W0 B hWpos Nk x
  have hmassN : ∑ n ∈ range Nk, fW W0 B Nk n ≤ K * (Nk : ℝ) := by
    simpa [hW0] using hmass B hB0 hBW hBam Nk (by omega)
  have hbound : (S.card : ℝ) * Lw ≤ K * (Nk : ℝ) := by
    rw [← hsumS]; exact le_trans hle hmassN
  have hbound' : (S.card : ℝ) ≤ K * (Nk : ℝ) / Lw := by
    rw [le_div_iff₀ hLwpos]
    simpa [mul_comm] using hbound
  have hfinal : (S.card : ℝ) ≤ K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) /
      (Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) *
        ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
    simpa [hNk, hLw, hW0] using hbound'
  have hcard : (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) = (S.card : ℝ) := by
    simp only [hS, hW0]
  rw [hcard]
  simpa [hNk, hLw] using hfinal

private theorem dms_geom_two (K : ℕ) :
    ∑ k ∈ range (K + 1), ((2 : ℝ) ^ k) = (2 : ℝ) ^ (K + 1) - 1 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

private theorem dms_dyadic_term_le {k : ℕ} (hk : 1 ≤ k) :
    (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) ≤
      (3 / (Real.log 2) ^ ((3 : ℝ) / 2)) * (2 : ℝ) ^ k := by
  set N : ℕ := 3 * 2 ^ k - 1 with hN
  have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNge : 2 ^ k ≤ N := by rw [hN]; omega
  have hNle : N ≤ 3 * 2 ^ k := by rw [hN]; omega
  have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  have hNreal_le : (N : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
    have hcast : (N : ℝ) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := by exact_mod_cast hNle
    calc (N : ℝ) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := hcast
      _ = 3 * ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
      _ = 3 * (2 : ℝ) ^ k := by rw [hpowcast]
  have hlogN : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hle : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
    have h1 := Real.log_le_log (by positivity) hle
    rw [hpowcast, Real.log_pow] at h1
    exact h1
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_right hkR hlog2pos.le]
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlog2pos hlog2_le
  have hpow_le : (Real.log 2) ^ ((3 : ℝ) / 2) ≤ (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hlog2pos.le hlog2_le (by norm_num)
  have hdenpos : 0 < (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogNpos _
  have hden2pos : 0 < (Real.log 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2pos _
  calc (N : ℝ) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)
      ≤ (3 * (2 : ℝ) ^ k) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_right hNreal_le hdenpos.le
    _ ≤ (3 * (2 : ℝ) ^ k) / (Real.log 2) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) hden2pos hpow_le
    _ = (3 / (Real.log 2) ^ ((3 : ℝ) / 2)) * (2 : ℝ) ^ k := by
        field_simp

private theorem dms_dyadic_term_high {X k : ℕ} (hX : 2 ≤ X)
    (hk : Nat.log 2 X / 2 < k) :
    (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ 8 * (((3 * 2 ^ k - 1 : ℕ) : ℝ)) /
          (Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) := by
  set K : ℕ := Nat.log 2 X with hK
  set N : ℕ := 3 * 2 ^ k - 1 with hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogXpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact Nat.log_pos (by norm_num) (by exact_mod_cast hX)
  have hk1 : 1 ≤ k := by omega
  have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hNge : 2 ^ k ≤ N := by rw [hN]; omega
  have hpowcast : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; ring
  have hlogN : (k : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hle : ((2 ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
    have h1 := Real.log_le_log (by positivity) hle
    rw [hpowcast, Real.log_pow] at h1
    exact h1
  have hXlt : X < 2 ^ (K + 1) := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by norm_num : 1 < 2) X
    rwa [← hK] at h
  have hpowcastX : ((2 ^ (K + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (K + 1) := by push_cast; ring
  have hXltR : (X : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hXlt
  have hlogX_le : Real.log (X : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log hXpos hXltR.le
    rw [hpowcastX, Real.log_pow] at h1
    exact h1
  have h2k : K + 1 ≤ 2 * k := by omega
  have hK1R : ((K + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
  have hlogX_le_k : Real.log (X : ℝ) ≤ 2 * (k : ℝ) * Real.log 2 := by
    have h3 : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (k : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hK1R hlog2pos.le
    linarith
  have hknonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hklog_nonneg : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg hknonneg hlog2pos.le
  have hlog_ge4 : Real.log (X : ℝ) / 4 ≤ Real.log (N : ℝ) := by nlinarith
  have hden_ge : (Real.log (X : ℝ) / 4) ^ ((3 : ℝ) / 2) ≤
      (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (div_nonneg hlogXpos.le (by norm_num)) hlog_ge4 (by norm_num)
  have hlogX4pos : 0 < Real.log (X : ℝ) / 4 := div_pos hlogXpos (by norm_num)
  have hden4pos : 0 < (Real.log (X : ℝ) / 4) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogX4pos _
  have hlogNpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogX4pos hlog_ge4
  have h4eq : ((4 : ℝ) ^ ((3 : ℝ) / 2)) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_natCast]
  calc (N : ℝ) / (Real.log (N : ℝ)) ^ ((3 : ℝ) / 2)
      ≤ (N : ℝ) / (Real.log (X : ℝ) / 4) ^ ((3 : ℝ) / 2) :=
        div_le_div_of_nonneg_left (by positivity) hden4pos hden_ge
    _ = 8 * (N : ℝ) / (Real.log (X : ℝ)) ^ ((3 : ℝ) / 2) := by
        rw [Real.div_rpow hlogXpos.le (by norm_num : (0 : ℝ) ≤ 4), h4eq]
        field_simp

private theorem dms_dyadic_sum_le (X : ℕ) (hX : 2 ≤ X) :
    (∑ k ∈ range (Nat.log 2 X + 1),
      (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)))
    ≤ (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
        (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
  set K : ℕ := Nat.log 2 X with hK
  set c2 : ℝ := 3 / (Real.log 2) ^ ((3 : ℝ) / 2) with hc2
  let T : ℕ → ℝ := fun k => (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
  let low : Finset ℕ := (range (K + 1)).filter (fun k => k ≤ K / 2)
  let high : Finset ℕ := (range (K + 1)).filter (fun k => ¬ k ≤ K / 2)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc2pos : 0 < c2 := by rw [hc2]; positivity
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogXpos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpowK_nat : 2 ^ K ≤ X := by rw [hK]; exact Nat.pow_log_le_self 2 (by omega)
  have hpowK_cast : ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ K := by push_cast; ring
  have hpowK : (2 : ℝ) ^ K ≤ (X : ℝ) := by
    rw [← hpowK_cast]; exact_mod_cast hpowK_nat
  have h2sq_nat : (2 ^ (K / 2) : ℕ) ^ 2 ≤ 2 ^ K := by
    have hle : (K / 2) * 2 ≤ K := by omega
    calc (2 ^ (K / 2) : ℕ) ^ 2 = 2 ^ ((K / 2) * 2) := by rw [← pow_mul]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hle
  have h2sqR : (((2 ^ (K / 2) : ℕ) : ℝ)) ^ 2 ≤ (X : ℝ) := by
    have h1 : (((2 ^ (K / 2) : ℕ) : ℝ)) ^ 2 =
        (((2 ^ (K / 2) : ℕ) ^ 2 : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    exact_mod_cast le_trans h2sq_nat hpowK_nat
  have hsqrt_le : ((2 ^ (K / 2) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) :=
    Real.le_sqrt_of_sq_le h2sqR
  have hsplit : ∑ k ∈ range (K + 1), T k = ∑ k ∈ low, T k + ∑ k ∈ high, T k := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (K + 1)) (fun k => k ≤ K / 2) T]
  have hlow : ∑ k ∈ low, T k ≤ c2 * (2 * Real.sqrt (X : ℝ)) := by
    have hterm : ∀ k ∈ low, T k ≤ c2 * (2 : ℝ) ^ k := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0
        have hT : T 0 = 2 / (Real.log 2) ^ ((3 : ℝ) / 2) := by
          dsimp [T]
        rw [hT, hc2, pow_zero, mul_one]
        have hpos2 : 0 < (Real.log 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2pos _
        exact div_le_div_of_nonneg_right (by norm_num) hpos2.le
      · have hle := dms_dyadic_term_le hpos
        simpa [T, hc2] using hle
    calc ∑ k ∈ low, T k ≤ ∑ k ∈ low, c2 * (2 : ℝ) ^ k := Finset.sum_le_sum hterm
      _ = c2 * ∑ k ∈ low, (2 : ℝ) ^ k := by rw [← Finset.mul_sum]
      _ ≤ c2 * ∑ k ∈ range (K / 2 + 1), (2 : ℝ) ^ k := by
          apply mul_le_mul_of_nonneg_left _ hc2pos.le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro k hk
            simp only [low, mem_filter, mem_range] at hk ⊢
            omega
          · intro x hx hxnot; positivity
      _ = c2 * ((2 : ℝ) ^ (K / 2 + 1) - 1) := by rw [dms_geom_two]
      _ ≤ c2 * (2 * Real.sqrt (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hc2pos.le
          have h2K1 : (2 : ℝ) ^ (K / 2 + 1) = 2 * (2 : ℝ) ^ (K / 2) := by
            rw [pow_succ]; ring
          have hcast : (2 : ℝ) ^ (K / 2) = ((2 ^ (K / 2) : ℕ) : ℝ) := by push_cast; ring
          rw [h2K1, hcast]
          linarith
  have hhigh : ∑ k ∈ high, T k ≤ 48 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    have hterm : ∀ k ∈ high, T k ≤
        8 * (((3 * 2 ^ k - 1 : ℕ) : ℝ)) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
      intro k hk
      have hkgt : K / 2 < k := by
        have := (mem_filter.mp hk).2
        simpa [high] using this
      have hkgt' : Nat.log 2 X / 2 < k := by
        rw [← hK]; exact hkgt
      exact dms_dyadic_term_high hX hkgt'
    have hsum_le : ∑ k ∈ high, T k ≤
        (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) *
          ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := by
      calc ∑ k ∈ high, T k
          ≤ ∑ k ∈ high, 8 * (((3 * 2 ^ k - 1 : ℕ) : ℝ)) /
              Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Finset.sum_le_sum hterm
        _ = (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) *
            ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
    have hsumN : ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ 6 * (X : ℝ) := by
      have hsub : high ⊆ range (K + 1) := by
        intro k hk; simp only [high, mem_filter, mem_range] at hk ⊢; exact hk.1
      have h1 : ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤
          ∑ k ∈ range (K + 1), (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro x hx hxnot; positivity
      have h2 : ∑ k ∈ range (K + 1), (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ 6 * (X : ℝ) := by
        have htermN : ∀ k ∈ range (K + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ 3 * (2 : ℝ) ^ k := by
          intro k hk
          have hA1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          have hnat : 3 * 2 ^ k - 1 ≤ 3 * 2 ^ k := by omega
          have hcast : (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := by
            exact_mod_cast hnat
          calc (((3 * 2 ^ k - 1 : ℕ) : ℝ)) ≤ ((3 * 2 ^ k : ℕ) : ℝ) := hcast
            _ = 3 * (2 : ℝ) ^ k := by push_cast; ring
        calc ∑ k ∈ range (K + 1), (((3 * 2 ^ k - 1 : ℕ) : ℝ))
            ≤ ∑ k ∈ range (K + 1), 3 * (2 : ℝ) ^ k := Finset.sum_le_sum htermN
          _ = 3 * ∑ k ∈ range (K + 1), (2 : ℝ) ^ k := by rw [← Finset.mul_sum]
          _ = 3 * ((2 : ℝ) ^ (K + 1) - 1) := by rw [dms_geom_two]
          _ ≤ 6 * (X : ℝ) := by
              have hpow : (2 : ℝ) ^ (K + 1) ≤ 2 * (X : ℝ) := by
                rw [pow_succ]; nlinarith
              linarith
      linarith
    have hlogpos : 0 < Real.log (X : ℝ) ^ ((3 : ℝ) / 2) :=
      Real.rpow_pos_of_pos hlogXpos _
    calc ∑ k ∈ high, T k
        ≤ (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) *
            ∑ k ∈ high, (((3 * 2 ^ k - 1 : ℕ) : ℝ)) := hsum_le
      _ ≤ (8 / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) * (6 * (X : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hsumN
          positivity
      _ = 48 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
          field_simp; ring
  have hlog_le := dms_log_pow_le_sqrt (N := X) (by omega : 1 ≤ X)
  have hsqrt_nonneg : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
  have hsix : Real.sqrt (X : ℝ) ≤ 6 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    have hdenpos : 0 < Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogXpos _
    rw [le_div_iff₀ hdenpos]
    have hmul : Real.sqrt (X : ℝ) * Real.log (X : ℝ) ^ ((3 : ℝ) / 2) ≤
        Real.sqrt (X : ℝ) * (6 * Real.sqrt (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_le hsqrt_nonneg
    have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    have hmul2 : Real.sqrt (X : ℝ) * (6 * Real.sqrt (X : ℝ)) = 6 * (X : ℝ) := by
      calc Real.sqrt (X : ℝ) * (6 * Real.sqrt (X : ℝ))
          = 6 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by ring
        _ = 6 * (X : ℝ) := by rw [hsq]
    linarith [hmul, hmul2]
  have hlow_final : ∑ k ∈ low, T k ≤
      12 * c2 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    have htwo : 2 * Real.sqrt (X : ℝ) ≤
        12 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
      calc 2 * Real.sqrt (X : ℝ)
          ≤ 2 * (6 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) := by linarith
        _ = 12 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by ring
    calc ∑ k ∈ low, T k ≤ c2 * (2 * Real.sqrt (X : ℝ)) := hlow
      _ ≤ c2 * (12 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left htwo hc2pos.le
      _ = 12 * c2 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by ring
  rw [hsplit]
  have hlogpos : 0 < Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlogXpos _
  have hsum := add_le_add hlow_final hhigh
  have hrewrite : 12 * c2 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) +
      48 * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) =
      (48 + 12 * c2) * (X : ℝ) / Real.log (X : ℝ) ^ ((3 : ℝ) / 2) := by
    field_simp; ring
  rw [← hrewrite]
  exact hsum

/-- Lower Mertens product bound: `φ(W)/W ≥ 1/(1500 log w)` for `W = WW J w`. -/
private theorem dms_phi_ratio_ge (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w) :
    (1 : ℝ) / (1500 * Real.log w) ≤ (Nat.totient (WW J w).toNat : ℝ) / WW J w := by
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hw2 : (2 : ℝ) ≤ w := by linarith
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, Int.cast_natCast, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : Nat.primesLE w ⊆ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpw : p ≤ w := Nat.le_of_mem_primesLE hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hn0⟩
    rw [hn]
    by_cases h2 : p = 2
    · subst h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
    by_cases h3 : p = 3
    · subst h3
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
    have h5 : 5 ≤ p := by
      have := hpp.two_le
      rcases (show p = 4 ∨ 5 ≤ p by omega) with h4 | h4
      · subst h4; exact absurd hpp (by decide)
      · exact h4
    apply Dvd.dvd.mul_left
    apply dvd_prod_of_mem
    simp only [Sw, mem_filter, mem_Icc]
    exact ⟨⟨h5, hpw⟩, hpp⟩
  have hsup : n.primeFactors ⊆ Nat.primesLE w := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpdZ : (p : ℤ) ∣ Wmod J (Sw w) := by
      have h1 : (p : ℤ) ∣ (n : ℤ) := by exact_mod_cast hpd
      rw [← hWn] at h1
      simpa only [WW] using h1
    rcases prime_dvd_Wmod (fun q hq => (Sw_spec w q hq).1) hpp hpdZ with h2 | h3 | hSw
    · subst h2
      have hw10' : 10 ≤ w := by exact_mod_cast hw10
      exact Nat.mem_primesLE.mpr ⟨by omega, hpp⟩
    · subst h3
      have hw10' : 10 ≤ w := by exact_mod_cast hw10
      exact Nat.mem_primesLE.mpr ⟨by omega, hpp⟩
    · have hpw : p ≤ w := by
        simp only [Sw, mem_filter, mem_Icc] at hSw
        exact hSw.1.2
      exact Nat.mem_primesLE.mpr ⟨hpw, hpp⟩
  have hset : n.primeFactors = Nat.primesLE w := Finset.Subset.antisymm hsup hsub
  rw [hset]
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_lower (x := (w : ℝ)) hw2
  rw [Nat.floor_natCast] at hm
  simpa only [one_div] using hm

/-- Block count with the reciprocal totient ratio replaced by `2250000 (log w)^(3/2)`. -/
private theorem dms_good_count_block_le
    (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w)
    (K : ℝ) (hK : 0 < K)
    (hmass : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
       ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ))
    (B : ℤ) (hB0 : 0 ≤ B) (hBW : B < WW J w) (hBam : Amenable (WW J w) B) (k : ℕ) :
    (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
        Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) := by
  have hb := dms_block_count_le J w hJ hw K hK hmass B hB0 hBW hBam k
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hlwpos : 0 < Real.log w := Real.log_pos (by linarith)
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWreal : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hWpos
  have hWnatpos : 0 < (WW J w).toNat := by
    have h1 : (0 : ℤ) < ((WW J w).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hWpos.le]; exact hWpos
    omega
  have htotpos : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by
    have : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr hWnatpos
    exact_mod_cast this
  have hphipos : 0 < (Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ) :=
    div_pos htotpos hWreal
  have hphi_ge := dms_phi_ratio_ge J w hJ hw
  have hcpos : 0 < (1 : ℝ) / (1500 * Real.log w) := by positivity
  have hphi_pow : ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) ≤
      ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hcpos.le hphi_ge (by norm_num)
  have hcpowpos : 0 < ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hcpos _
  have hcpow_eq : ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) =
      1 / (1500 * Real.log w) ^ ((3 : ℝ) / 2) := by
    rw [one_div, Real.inv_rpow (by positivity : (0 : ℝ) ≤ 1500 * Real.log w), one_div]
  have hstep1 : 1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)
      ≤ 1 / ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) :=
    one_div_le_one_div_of_le hcpowpos hphi_pow
  have hstep2 : 1 / ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2)
      = (1500 * Real.log w) ^ ((3 : ℝ) / 2) := by
    rw [hcpow_eq, one_div, one_div, inv_inv]
  have h1500 : (1500 : ℝ) ^ ((3 : ℝ) / 2) ≤ 2250000 := by
    have hsquare : (1500 : ℝ) ^ ((3 : ℝ) / 2) = 1500 * Real.sqrt 1500 := by
      rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
        Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hsquare]
    have hle : Real.sqrt 1500 ≤ 1500 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  have hstep3 : (1500 * Real.log w) ^ ((3 : ℝ) / 2) ≤
      2250000 * Real.log w ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) hlwpos.le]
    have hlwnn : (0 : ℝ) ≤ Real.log w ^ ((3 : ℝ) / 2) :=
      (Real.rpow_pos_of_pos hlwpos _).le
    nlinarith
  have hinv : 1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2) ≤
      2250000 * Real.log w ^ ((3 : ℝ) / 2) := by
    calc 1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)
        ≤ 1 / ((1 : ℝ) / (1500 * Real.log w)) ^ ((3 : ℝ) / 2) := hstep1
      _ = (1500 * Real.log w) ^ ((3 : ℝ) / 2) := hstep2
      _ ≤ 2250000 * Real.log w ^ ((3 : ℝ) / 2) := hstep3
  set Nk : ℕ := 3 * 2 ^ k - 1 with hNk
  have hNkposn : 0 < Nk := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [hNk]; omega
  have hNkpos : (0 : ℝ) < (Nk : ℝ) := by exact_mod_cast hNkposn
  have hlogNkpos : 0 < Real.log (Nk : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Nk))
  have hdenpos : 0 < Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogNkpos _
  have hfactor : 0 ≤ K * ((Nk : ℝ) / Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2)) :=
    mul_nonneg hK.le (div_nonneg hNkpos.le hdenpos.le)
  have hb' : (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      K * ((Nk : ℝ)) / (Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) *
            ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
    simpa only [hNk] using hb
  calc (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ)
      ≤ K * ((Nk : ℝ)) / (Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2) *
            ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := hb'
    _ = (K * ((Nk : ℝ) / Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2))) *
          (1 / ((Nat.totient (WW J w).toNat : ℝ) / (WW J w : ℝ)) ^ ((3 : ℝ) / 2)) := by
          field_simp
    _ ≤ (K * ((Nk : ℝ) / Real.log (Nk : ℝ) ^ ((3 : ℝ) / 2))) *
          (2250000 * Real.log w ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hinv hfactor
    _ = 2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [hNk]; field_simp

/-- Count of `Good (W m + B)` in an initial segment `[1, Q]`, summing the block bounds. -/
private theorem dms_good_count_class_le
    (J w : ℕ) (hJ : 5 ≤ J) (hw : wBig ≤ w)
    (K : ℝ) (hK : 0 < K)
    (hmass : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
       ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ))
    (B : ℤ) (hB0 : 0 ≤ B) (hBW : B < WW J w) (hBam : Amenable (WW J w) B)
    (Q : ℕ) (hQ : 2 ≤ Q) :
    (((Finset.Icc 1 Q).filter (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
        Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
  set L : ℕ := Nat.log 2 Q with hL
  have hw10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
  have hlwpos : 0 < Real.log w := Real.log_pos (by linarith)
  have hlwnn : 0 ≤ Real.log w ^ ((3 : ℝ) / 2) := (Real.rpow_pos_of_pos hlwpos _).le
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogQpowpos : 0 < Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogQpos _
  have hsub : Finset.Icc 1 Q ⊆
      (Finset.range (L + 1)).biUnion
        (fun k => Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨hm1, hm2⟩ := hm
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 m, Finset.mem_range.mpr ?_, ?_⟩
    · have hmono : Nat.log 2 m ≤ L := by
        rw [hL]; exact Nat.log_mono_right (b := 2) hm2
      omega
    · rw [Finset.mem_Icc]
      refine ⟨Nat.pow_log_le_self 2 (by omega), ?_⟩
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
      omega
  have hsub2 : (Finset.Icc 1 Q).filter (fun m : ℕ => Good (WW J w * (m : ℤ) + B)) ⊆
      (Finset.range (L + 1)).biUnion
        (fun k => (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B))) := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmI, hmG⟩ := hm
    have := hsub hmI
    rw [Finset.mem_biUnion] at this ⊢
    obtain ⟨k, hk, hkI⟩ := this
    exact ⟨k, hk, by rw [Finset.mem_filter]; exact ⟨hkI, hmG⟩⟩
  have hcard : (((Finset.Icc 1 Q).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
      ∑ k ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) := by
    have h1 := Finset.card_le_card hsub2
    have h2 := Finset.card_biUnion_le (s := Finset.range (L + 1))
      (t := fun k => (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B)))
    have h3 : (((Finset.Icc 1 Q).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ) ≤
        ((∑ k ∈ Finset.range (L + 1),
          ((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
            (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℕ) : ℝ) := by
      exact_mod_cast le_trans h1 h2
    rw [Nat.cast_sum] at h3
    exact h3
  have hsumle : ∑ k ∈ Finset.range (L + 1),
        (((Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ)
      ≤ ∑ k ∈ Finset.range (L + 1),
        (2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := by
    apply Finset.sum_le_sum
    intro k hk
    exact dms_good_count_block_le J w hJ hw K hK hmass B hB0 hBW hBam k
  have hfac : ∑ k ∈ Finset.range (L + 1),
        (2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      = 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hdyad := dms_dyadic_sum_le Q hQ
  have hLQ : L + 1 = Nat.log 2 Q + 1 := by rw [hL]
  have hdyad' : ∑ k ∈ Finset.range (L + 1),
      (((3 * 2 ^ k - 1 : ℕ) : ℝ) / Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hLQ]; exact hdyad
  have hconstnn : 0 ≤ 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) := by
    have := mul_nonneg (show (0:ℝ) ≤ 2250000 by norm_num) hK.le
    exact mul_nonneg this hlwnn
  have hbound2 : 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
      ≤ 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    calc 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2))
        ≤ 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ((48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
            (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hdyad' hconstnn
      _ = 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
          field_simp
  calc (((Finset.Icc 1 Q).filter
        (fun m : ℕ => Good (WW J w * (m : ℤ) + B))).card : ℝ)
      ≤ ∑ k ∈ Finset.range (L + 1),
        (2250000 * K * ((3 * 2 ^ k - 1 : ℕ) : ℝ) * Real.log w ^ ((3 : ℝ) / 2) /
          Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := le_trans hcard hsumle
    _ = 2250000 * K * Real.log w ^ ((3 : ℝ) / 2) *
          ∑ k ∈ Finset.range (L + 1),
            (((3 * 2 ^ k - 1 : ℕ) : ℝ) /
              Real.log (((3 * 2 ^ k - 1 : ℕ)) : ℝ) ^ ((3 : ℝ) / 2)) := hfac
    _ ≤ 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) *
          Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := hbound2

private theorem dms_small_squarefree_dvd_W {J w q : ℕ} (hJ : 1 ≤ J) (hq : Squarefree q) (hqw : q ≤ w) :
    (q : ℤ) ∣ WW J w := by
  have hprod : (∏ p ∈ q.primeFactors, (p:ℤ)) = q := by rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hq]
  rw [← hprod]
  apply Finset.prod_dvd_of_coprime
  · intro a ha b hb hab
    exact Nat.isCoprime_iff_coprime.mpr ((Nat.prime_of_mem_primeFactors ha).coprime_iff_not_dvd.mpr
      (fun hd => hab (((Nat.dvd_prime (Nat.prime_of_mem_primeFactors hb)).mp hd).resolve_left (Nat.prime_of_mem_primeFactors ha).ne_one)))
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    by_cases h2 : p = 2
    · subst p
      obtain ⟨c,hc⟩ := two_pow_dvd_Wmod (Sw w) hJ
      exact ⟨c,by simpa [WW] using hc⟩
    by_cases h3 : p = 3
    · subst p
      obtain ⟨c,hc⟩ := dvd27_Wmod J (Sw w)
      exact ⟨9*c,by change Wmod J (Sw w) = _; rw [hc]; ring⟩
    apply dvd_Wmod_of_mem
    simp only [Sw,mem_filter,mem_Icc]
    exact ⟨⟨by have := hpp.two_le; have h4 : p ≠ 4 := by rintro rfl; norm_num at hpp
               omega, (Nat.le_of_dvd (Nat.pos_of_ne_zero hq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)).trans hqw⟩,hpp⟩

/-- The Fourier coefficients of the uncapped majorant approximate those of the
constant function. Green and Tao, Lemma 6.1, pages 165 to 166. -/
private theorem dms_enveloping_fourier_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ M : ℕ, 1 ≤ M → ∀ ξ < M,
        ‖fhat M (envelopingBeta w (WW J w) b M) ξ - (if ξ = 0 then 1 else 0)‖ ≤
          K*((w:ℝ)^(-(1:ℝ)/2) + (M:ℝ)^(-(1:ℝ)/5)) := by
  obtain ⟨D,hD,H⟩ := paper_enveloping_fourier_decay_input
  let s : ℝ := 1/2
  have hs : 0 < s := by norm_num [s]
  refine ⟨3*D s,by linarith [hD s hs],?_⟩
  intro J w hJ hw b hb hbW ham M hM ξ hξ
  have hw1 : 1 ≤ w := by have := hw.trans' (show (1:ℝ) ≤ wBig by unfold wBig; exact Real.one_le_rpow (by norm_num) (by positivity)); exact_mod_cast this
  have hM0 : (0:ℝ)<M := by exact_mod_cast hM
  have hM1 : (1:ℝ)≤M := by exact_mod_cast hM
  let Q := ⌊(M:ℝ)^((1:ℝ)/5)⌋₊
  have hQ : 1 ≤ Q := Nat.le_floor (by simpa using Real.one_le_rpow hM1 (by norm_num : 0 ≤ (1:ℝ)/5))
  let F (q : ℕ) := (range q).filter (fun a => Nat.Coprime a q)
  let U (q a : ℕ) := (M:ℂ)⁻¹ * ∑ n ∈ range M,
    eC (-((a:ℝ)*(if n=0 then M else n)/q)) * eC ((-(ξ:ℝ))*n/M)
  obtain ⟨v,hv1,hvzero,hv,hex⟩ := H J w hJ hw b hb hbW ham M hM
  let S (q : ℕ) := ∑ a ∈ F q, v q a * U q a
  have heq : fhat M (envelopingBeta w (WW J w) b M) ξ = ∑ q ∈ Icc 1 Q, S q := by
    unfold fhat
    rw [mul_sum]
    calc _ = ∑ n ∈ range M, ∑ q ∈ Icc 1 Q, ∑ a ∈ F q,
        (M:ℂ)⁻¹ * (v q a*eC (-((a:ℝ)*(if n=0 then M else n)/q))*eC ((-(ξ:ℝ))*n/M)) := by
          apply sum_congr rfl; intro n hn
          rw [hex n (mem_range.mp hn)]
          simp only [Q,F,sum_mul,mul_sum,neg_mul,neg_div]
         _ = ∑ q ∈ Icc 1 Q, ∑ n ∈ range M, ∑ a ∈ F q, _ := sum_comm
         _ = _ := by
           apply sum_congr rfl; intro q hq
           rw [sum_comm]
           apply sum_congr rfl; intro a ha
           simp only [U,mul_sum]
           apply sum_congr rfl; intro n hn
           ring
  have hOne : S 1 = if ξ=0 then 1 else 0 := by
    have he (n:ℕ) : (-(ξ:ℝ))*n/M = (n:ℝ)*((-(ξ:ℤ):ℤ):ℝ)/M := by push_cast; ring
    have he0 : eC 0 = 1 := by simp [eC]
    have hF : F 1 = {0} := by decide
    simp only [S,hF,sum_singleton,hv1,one_mul,U,Nat.cast_zero,zero_mul,zero_div,neg_zero,he0]
    simp_rw [he]
    rw [lss_orth M (by omega)]
    simp only [dvd_neg,Int.natCast_dvd_natCast]
    by_cases hz : ξ = 0
    · simp [hz,show (M:ℂ) ≠ 0 by exact_mod_cast (show M ≠ 0 by omega)]
    · have hnd : ¬ M ∣ ξ := fun h => hξ.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      simp [hz,hnd]
  have hdis : Disjoint (Icc 1 (min w Q)) (Ioc w Q) := disjoint_left.mpr fun q h1 h2 =>
    (not_lt_of_ge ((mem_Icc.mp h1).2.trans (min_le_left _ _))) (mem_Ioc.mp h2).1
  have hsplit : Icc 1 Q = Icc 1 (min w Q) ∪ Ioc w Q := by ext q; simp; omega
  have hone : ∑ q ∈ Icc 1 (min w Q), S q = S 1 := by
    apply sum_eq_single 1
    · intro q hq hn
      apply sum_eq_zero; intro a _
      have hqw := (mem_Icc.mp hq).2.trans (min_le_left _ _)
      rw [hvzero q a (by by_cases h : Squarefree q; exact Or.inr (dms_small_squarefree_dvd_W (by omega) h hqw); exact Or.inl h) hn,zero_mul]
    · intro hn; exact (hn (mem_Icc.mpr ⟨le_rfl,le_min hw1 hQ⟩)).elim
  rw [heq,hsplit,sum_union hdis,hone,hOne,add_sub_cancel_left]
  let T (q a : ℕ) := 1/max 1 (2*M*LeanLab.PNTPort.LargeSieve.dist0 ((-(ξ:ℝ))/M-a/q))
  have hterms q (hq : q ∈ Ioc w Q) a (ha : a ∈ F q) :
      ‖v q a*U q a‖ ≤ D s*((q:ℝ)^(s-1)*T q a + 2/M) := by
    have hq1 : 1 ≤ q := by have := (mem_Ioc.mp hq).1; omega
    have hwq := hv s hs q hq1 a (mem_range.mp (mem_filter.mp ha).1) (mem_filter.mp ha).2
    have hU := GT42SmallSet1122d.kernel_pointwise M q a hM hq1 (-(ξ:ℝ))
    change ‖U q a‖ ≤ T q a+2/M at hU
    have hqw : (q:ℝ)^(s-1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1) (by norm_num [s])
    rw [norm_mul]
    calc _ ≤ _ := mul_le_mul hwq hU (norm_nonneg _) (mul_nonneg (hD s hs).le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hqw (show 0 ≤ D s*(2/M) by have := hD s hs; positivity)]
  have hfrac := large_denominator_kernel M Q w hM hQ hw1 s ((-(ξ:ℝ))/M) (by norm_num [s])
  have hcount : ∑ q ∈ Ioc w Q, ∑ _a ∈ F q, (2/(M:ℝ)) ≤ (Q:ℝ)^2*(2/M) := by
    calc _ ≤ ∑ _q ∈ Ioc w Q, (Q:ℝ)*(2/M) := by
              apply sum_le_sum; intro q hq
              simp only [sum_const,nsmul_eq_mul]
              gcongr
              exact_mod_cast ((card_filter_le _ _).trans_eq (card_range q)).trans (mem_Ioc.mp hq).2
         _ ≤ _ := by
           simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
           have h : ((Q-w:ℕ):ℝ) ≤ Q := by exact_mod_cast Nat.sub_le Q w
           nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (Q:ℝ)*(2/M) by positivity)]
  have hQf : (Q:ℝ) ≤ (M:ℝ)^((1:ℝ)/5) := Nat.floor_le (by positivity)
  have hQt (k : ℕ) (hk : k ≤ 4) : (Q:ℝ)^k/M ≤ (M:ℝ)^(-(1:ℝ)/5) := by
    rw [div_le_iff₀ hM0]
    calc (Q:ℝ)^k ≤ ((M:ℝ)^((1:ℝ)/5))^k := pow_le_pow_left₀ (by positivity) hQf _
         _ = (M:ℝ)^((1:ℝ)/5*k) := by rw [Real.rpow_mul hM0.le,Real.rpow_natCast]
         _ ≤ (M:ℝ)^(-(1:ℝ)/5)*(M:ℝ) := by
           rw [← Real.rpow_add_one hM0.ne']
           apply Real.rpow_le_rpow_of_exponent_le hM1
           have : (k:ℝ) ≤ 4 := by exact_mod_cast hk
           linarith
  have hD0 := (hD s hs).le
  calc _ ≤ _ := norm_sum_le _ _
       _ ≤ ∑ q ∈ Ioc w Q, ∑ a ∈ F q, ‖v q a*U q a‖ := sum_le_sum fun q _ => norm_sum_le _ _
       _ ≤ _ := sum_le_sum fun q hq => sum_le_sum fun a ha => hterms q hq a ha
       _ = D s*((∑ q ∈ Ioc w Q, ∑ a ∈ F q, (q:ℝ)^(s-1)*T q a)+ ∑ q ∈ Ioc w Q, ∑ _a ∈ F q, 2/(M:ℝ)) := by
           simp only [← mul_sum,sum_add_distrib]
       _ ≤ D s*((w:ℝ)^(s-1)+(Q:ℝ)^4/M+(Q:ℝ)^2*(2/M)) :=
         mul_le_mul_of_nonneg_left (add_le_add hfrac hcount) hD0
       _ ≤ _ := by
         have hws : s-1 = -(1:ℝ)/2 := by norm_num [s]
         rw [hws]
         have h4 := hQt 4 le_rfl
         have h2 := hQt 2 (by decide)
         have hwpos := Real.rpow_nonneg (Nat.cast_nonneg w) (-(1:ℝ)/2)
         have he : (Q:ℝ)^2*(2/M) = 2*((Q:ℝ)^2/M) := by ring
         rw [he]
         calc _ ≤ D s*((w:ℝ)^(-(1:ℝ)/2)+(M:ℝ)^(-(1:ℝ)/5)+2*(M:ℝ)^(-(1:ℝ)/5)) := by gcongr
              _ ≤ _ := by nlinarith [mul_nonneg hD0 hwpos]

private theorem dms_compression_count (A : Set ℕ) (N W B p : ℕ) (hW : 0 < W) (hB : B ≤ W)
    (hp : N/W ≤ p) :
    #{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B} ≤
      ((range p).filter (fun m => N/W < 3*m ∧ 3*m < 2*(N/W) ∧ N < 3*(W*m+B) ∧
        3*(W*m+B) < 2*N ∧ W*m+B ∈ A)).card + 2*(W+2) := by
  let L := N/W
  let S := (range p).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ N < 3*(W*m+B) ∧
    3*(W*m+B) < 2*N ∧ W*m+B ∈ A)
  let lo := Icc (N/3) (N/3+W+1)
  let hi := Icc (2*N/3-W-1) (2*N/3)
  have hWL : W*L ≤ N := Nat.mul_div_le N W
  have hWL' : N < W*L+W := by
    dsimp [L]
    have := Nat.div_add_mod N W
    have := Nat.mod_lt N hW
    omega
  have hsub : {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+B} ⊆
      (S.image (fun m => W*m+B) ∪ lo) ∪ hi := by
    intro n hn
    obtain ⟨_,hlo,hhi,hA,m,_,rfl⟩ := mem_filter.mp hn
    by_cases h1 : L < 3*m
    · by_cases h2 : 3*m < 2*L
      · exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨m,mem_filter.mpr
          ⟨mem_range.mpr (by change L ≤ p at hp; omega),h1,h2,hlo,hhi,hA⟩,rfl⟩))
      · apply mem_union_right _ (mem_Icc.mpr ⟨?_,by omega⟩)
        have h := Nat.mul_le_mul_left W (Nat.le_of_not_gt h2)
        have h0 : 2*N ≤ 3*(W*m+B)+2*W := by nlinarith
        omega
    · apply mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨by omega,?_⟩))
      have h := Nat.mul_le_mul_left W (Nat.le_of_not_gt h1)
      have h0 : 3*(W*m+B) ≤ N+3*W := by nlinarith
      omega
  have h1 : lo.card ≤ W+2 := by simp [lo,Nat.card_Icc]; omega
  have h2 : hi.card ≤ W+2 := by simp [hi,Nat.card_Icc]; omega
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc' := card_union_le (S.image (fun m => W*m+B)) lo
  have hh : (S.image (fun m => W*m+B)).card ≤ S.card := card_image_le
  change _ ≤ S.card+2*(W+2)
  omega

private theorem dms_no_wrap {L p x y z : ℕ} (hp : L ≤ p) (hx : L < 3*x ∧ 3*x < 2*L)
    (hy : L < 3*y ∧ 3*y < 2*L) (hz : L < 3*z ∧ 3*z < 2*L)
    (he : (x : ZMod p) + z = 2*y) : x+z=2*y := by
  let d : ℤ := (x:ℤ)+z-2*y
  have hd : (p:ℤ) ∣ d := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp
    dsimp [d]; push_cast; linear_combination he
  have h1 : -(p:ℤ) < d := by dsimp [d]; omega
  have h2 : d < (p:ℤ) := by dsimp [d]; omega
  have h3 : d.natAbs < (p:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    omega
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd h3
  dsimp [d] at h0
  omega

private theorem dms_nondiagonal {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (a c : ℝ)
    (ha : 0 ≤ a) (hc : a^3 < c*p)
    (H : c*(p:ℝ)^2 ≤ ∑ x : ZMod p, ∑ y : ZMod p,
        (if x.val ∈ S then a else 0)*(if y.val ∈ S then a else 0)*
          (if (2*y-x).val ∈ S then a else 0)) :
    ∃ x y : ZMod p, x ≠ y ∧ x.val ∈ S ∧ y.val ∈ S ∧ (2*y-x).val ∈ S := by
  by_contra! hn
  have hxy (x y : ZMod p) :
      (if x.val ∈ S then a else 0)*(if y.val ∈ S then a else 0)*
        (if (2*y-x).val ∈ S then a else 0) ≤ if y=x then a^3 else 0 := by
    by_cases he : x=y
    · subst y; rw [if_pos rfl]; split_ifs <;> first | positivity | nlinarith [pow_nonneg ha 3]
    · specialize hn x y he
      split_ifs <;> simp_all
  have hsum := sum_le_sum (s:=univ) fun x _ => sum_le_sum (s:=univ) fun y _ => hxy x y
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hsum
  have hp : (0:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).pos
  nlinarith [mul_lt_mul_of_pos_left hc hp]


private theorem dms_eventual_log_small (r ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (Real.log N)^r ≤ ε*N := by
  have h := ((isLittleO_log_rpow_rpow_atTop r (by norm_num : (0:ℝ)<1)).bound hε)
  obtain ⟨N₀,H⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N₀,fun N hN => ?_⟩
  have hh := H N hN
  simpa only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    abs_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)] using hh

private theorem dms_eventual_decay (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (n:ℝ)^(-a) ≤ ε := by
  obtain ⟨n₀,H⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop).eventually_lt_const hε)
  exact ⟨n₀,fun n hn => (H n hn).le⟩

private theorem dms_amplitude_bound {w L N : ℕ} {r C u d : ℝ} (hu : u = (3:ℝ)/2)
    (hr : 0 ≤ r) (hC : 1 ≤ C) (hd : d = (r/2)^u/C)
    (hl : 0 < Real.log w) (hNL : Real.log N ≤ 2*Real.log L)
    {v : ℝ} (hv : 0 ≤ v) (h : r ≤ Real.log w*v) :
    (d*(Real.log N)^u/(Real.log w)^u)*C ≤ (Real.log L)^u*v^u := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  rw [hd]
  have ht : r/2 * Real.log N ≤ Real.log L*v*Real.log w := by
    have hh := mul_le_mul_of_nonneg_left hNL (show 0 ≤ r/2 by positivity)
    have hh' := mul_le_mul_of_nonneg_left h (Real.log_natCast_nonneg L)
    nlinarith
  have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) (Real.log_natCast_nonneg N)) ht (by rw [hu]; norm_num : 0 ≤ u)
  rw [Real.mul_rpow (by positivity) (Real.log_natCast_nonneg _),
    Real.mul_rpow (mul_nonneg (Real.log_natCast_nonneg _) hv) hl.le,
    Real.mul_rpow (Real.log_natCast_nonneg _) hv] at hpow
  have hw0 : 0 < Real.log w ^ u := Real.rpow_pos_of_pos hl _
  calc _ = ((r/2)^u*(Real.log N)^u)/(Real.log w)^u := by field_simp
       _ ≤ _ := (div_le_iff₀ hw0).mpr hpow

private theorem dms_sufficient_mass {δ δ₁ d u : ℝ} {N W w p s : ℕ} (hd : 0 < d)
    (hW : 0 < W) (hw : 0 < Real.log w) (hN : 0 < Real.log N)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (hp : (p:ℝ)*W ≤ 2*N)
    (hcount : δ₁*δ*Real.log w^u*N/((W:ℝ)*Real.log N^u) ≤ s+ (2*(W+2):ℕ))
    (hlarge : (Real.log N)^u ≤ (δ₁*δ*Real.log w^u/(2*(2*(W+2):ℕ)*W))*N) :
    (δ₁*δ*d/4)*(p:ℝ) ≤ s*(d*(Real.log N)^u/(Real.log w)^u) := by
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hwr := Real.rpow_pos_of_pos hw u
  have hNr := Real.rpow_pos_of_pos hN u
  have hE : (0:ℝ)<(2*(W+2):ℕ) := by positivity
  let E : ℝ := (2*(W+2):ℕ)
  have he : 2*E*W*Real.log N^u ≤ δ₁*δ*Real.log w^u*N := by
    change _ ≤ (_/(2*E*W))*_ at hlarge
    rw [div_mul_eq_mul_div,le_div_iff₀ (by dsimp [E]; positivity)] at hlarge
    linarith
  rw [div_le_iff₀ (mul_pos hWr hNr)] at hcount
  change _ ≤ ((s:ℝ)+E)*_ at hcount
  have hbase : δ₁*δ*Real.log w^u*N ≤ 2*s*W*Real.log N^u := by linarith
  rw [← mul_div_assoc,le_div_iff₀ hwr]
  have huu := mul_le_mul_of_nonneg_left hp (show 0 ≤ δ₁*δ*d*Real.log w^u by positivity)
  have hvv := mul_le_mul_of_nonneg_right hbase hd.le
  apply le_of_mul_le_mul_right (a:= (W:ℝ)) ?_ hWr
  nlinarith

/-- Lower bound for the totient normalization of `W = WW J w`, `3 ≤ w`: the product over the
prime divisors of `W` dominates the Mertens product over all primes up to `w`. -/
private theorem dms_totient_log_lower : ∃ c : ℝ, 0 < c ∧ ∀ J w : ℕ, 3 ≤ w →
    c ≤ Real.log w * ((Nat.totient (WW J w).toNat : ℝ) / WW J w) := by
  refine ⟨1 / 1500, by norm_num, ?_⟩
  intro J w hw
  have hlw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  push_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : n.primeFactors ⊆ Nat.primesLE w := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.mem_primesLE]
    refine ⟨?_, hpp⟩
    rw [hn] at hd
    rcases hpp.dvd_mul.mp hd with hd | hd
    · rcases hpp.dvd_mul.mp hd with hd | hd
      · have hp2 : p = 2 :=
          (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp (hpp.dvd_of_dvd_pow hd)
        omega
      · have hp3 := hpp.dvd_of_dvd_pow (n := 3) (m := 3) (by norm_num at hd ⊢; exact hd)
        have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_three).mp hp3
        omega
    · obtain ⟨q, hq, hpq⟩ := ((Nat.prime_iff.mp hpp).dvd_finsetProd_iff (fun q : ℕ => q)).mp hd
      have := (Nat.prime_dvd_prime_iff_eq hpp (Sw_spec w q hq).1).mp hpq
      exact le_trans (le_of_eq this) (mem_Icc.mp (mem_filter.mp hq).1).2
  have hfac : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hfacW : ∀ p ∈ Nat.primesLE w, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hge : ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    rw [← prod_sdiff hsub]
    have h1 : ∏ p ∈ Nat.primesLE w \ n.primeFactors, (1 - (p : ℝ)⁻¹) ≤ 1 :=
      prod_le_one₀ (fun p hp => (hfacW p (sdiff_subset hp)).1)
        (fun p hp => (hfacW p (sdiff_subset hp)).2)
    have h2 : 0 ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
      prod_nonneg fun p hp => (hfac p hp).1
    calc (∏ p ∈ Nat.primesLE w \ n.primeFactors, (1 - (p : ℝ)⁻¹)) *
          ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)
        ≤ 1 * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_right h1 h2
      _ = ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := one_mul _
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_lower (x := (w : ℝ))
    (by exact_mod_cast (show 2 ≤ w by omega))
  rw [Nat.floor_natCast] at hm
  have hm2 : (1500 * Real.log w)⁻¹ ≤
      ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) := by
    simpa only [one_div] using hm
  have hm' : (1500 * Real.log w)⁻¹ ≤
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := le_trans hm2 hge
  calc (1 : ℝ) / 1500 = Real.log w * (1500 * Real.log w)⁻¹ := by field_simp [hlw.ne']
    _ ≤ Real.log w * (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hm' hlw.le

/-- Upper bound for the initial-segment count of `𝒫*`: of order `(log w)^(3/2) N/(log N)^(3/2)`.
Obtained from the first-moment mass bound `paper_prime_weight_mass_bound`, the amenable class
decomposition `dms_class`, and the Mertens product lower bound. -/
private theorem dms_pstar_count_upper
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (w : ℕ) (hw : wBig ≤ w) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (countIn PStar N : ℝ) ≤
        C * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
  set J : ℕ := ⌊10 / δ⌋₊ with hJdef
  have hJ : 5 ≤ J := by
    have h10 : (10 : ℝ) < 10 / δ := by
      rw [lt_div_iff₀ hδ]; nlinarith
    have hJ10 : 10 ≤ J := by
      rw [hJdef]; exact Nat.le_floor (le_of_lt h10)
    omega
  obtain ⟨K, hKpos, hmass⟩ := paper_prime_weight_mass_bound
  have hmassJ : ∀ (B : ℤ), 0 ≤ B → B < WW J w → Amenable (WW J w) B → ∀ N : ℕ, 1 ≤ N →
      ∑ n ∈ range N, fW (WW J w) B N n ≤ K * (N : ℝ) :=
    fun B hB0 hBW hBam N hN => hmass J w hJ hw B hB0 hBW hBam N hN
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow2pos : (0 : ℝ) < (2 : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have h48pos : (0 : ℝ) < 48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2)) := by
    have h1 : 0 < (Real.log 2) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog2pos _
    positivity
  set C1 : ℝ := 2250000 * K * (48 + 12 * (3 / (Real.log 2) ^ ((3 : ℝ) / 2))) with hC1def
  have hC1pos : 0 < C1 := by
    rw [hC1def]
    have h1 : (0 : ℝ) < 2250000 * K := by positivity
    exact mul_pos h1 h48pos
  set C0 : ℝ := C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) + 1 with hC0def
  have hC0pos : 0 < C0 := by
    rw [hC0def]
    have h1 : 0 < C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) := mul_pos hC1pos hpow2pos
    linarith
  set Wn : ℕ := (WW J w).toNat with hWndef
  have hWpos : (0 : ℤ) < WW J w := dms_W_pos J w
  have hWnZ : (Wn : ℤ) = WW J w := by rw [hWndef]; exact Int.toNat_of_nonneg hWpos.le
  have hWnpos : 0 < Wn := by
    have h1 : (0 : ℤ) < (Wn : ℤ) := by rw [hWnZ]; exact hWpos
    omega
  have hWnR : (0 : ℝ) < (Wn : ℝ) := by exact_mod_cast hWnpos
  have hWn216 : 216 ≤ Wn := by
    have h216 : (216 : ℤ) ≤ WW J w := Int.le_of_dvd hWpos (dms_W_dvd_216 J w hJ)
    have h216' : (216 : ℤ) ≤ (Wn : ℤ) := by rwa [hWnZ]
    exact_mod_cast h216'
  have hlwpos : 0 < Real.log w := by
    have h10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
    exact Real.log_pos (by linarith)
  have hlwpowpos : 0 < Real.log w ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlwpos _
  refine ⟨C0, hC0pos, max (36 * Wn * Wn + 2) 2, ?_⟩
  intro N hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN36 : 36 * Wn * Wn + 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogNpowpos : 0 < Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogNpos _
  set Q : ℕ := N / Wn with hQdef
  have hNdec : N = Wn * Q + N % Wn := by
    rw [hQdef]
    exact (Nat.div_add_mod N Wn).symm
  have hmodlt : N % Wn < Wn := Nat.mod_lt N hWnpos
  have hNle : N ≤ Wn * (Q + 1) := by
    rw [hNdec]; nlinarith
  have hQ2Wn : 2 * Wn ≤ Q := by
    have h2' : 36 * Wn * Wn ≤ N := by omega
    have h4' : 36 * Wn * Wn ≤ Wn * (Q + 1) := le_trans h2' hNle
    have h1 : Wn * (36 * Wn) ≤ Wn * (Q + 1) := by
      calc Wn * (36 * Wn) = 36 * Wn * Wn := by ring
        _ ≤ Wn * (Q + 1) := h4'
    have h4 : 36 * Wn ≤ Q + 1 := Nat.le_of_mul_le_mul_left h1 hWnpos
    omega
  have hQ2 : 2 ≤ Q := by omega
  have hQposR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hlogQpos : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Q))
  have hlogQpowpos : 0 < Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos hlogQpos _
  have hC1nn : 0 ≤ C1 := hC1pos.le
  let S : Finset ℕ := (Finset.Icc 1 N).filter (fun n => n ∈ PStar)
  have hcountS : countIn PStar N = S.card := rfl
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun n => n ≤ Wn)
  let Acl : Finset ℕ := (Finset.range Wn).filter (fun b => Amenable (WW J w) (b : ℤ))
  let Sbig : Finset ℕ := S.filter (fun n => ¬ n ≤ Wn)
  have hsmall : (S.filter (fun n => n ≤ Wn)).card ≤ Wn := by
    have hsub : S.filter (fun n => n ≤ Wn) ⊆ Finset.Icc 1 Wn := by
      intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1.1.1, hn.2⟩
    have hle := Finset.card_le_card hsub
    have hcard : (Finset.Icc 1 Wn).card = Wn := by
      rw [Nat.card_Icc]; omega
    rwa [hcard] at hle
  have hbigmem : ∀ n ∈ Sbig, n % Wn ∈ Acl := by
    intro n hn
    simp only [Sbig, S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hnN⟩, hnP⟩, hnW⟩ := hn
    have hnW' : Wn < n := by omega
    obtain ⟨m, B, hm1, hB1, hBWle, hneq, hBam⟩ :=
      dms_class J w hJ hnP (by
        have h1 : (Wn : ℤ) < (n : ℤ) := by exact_mod_cast hnW'
        rwa [hWnZ] at h1)
    have hBpos : (0 : ℤ) < B := by omega
    have hBne : B ≠ (Wn : ℤ) := by
      intro hBeq
      have hdvd : Wn ∣ n := by
        have hZ : (n : ℤ) = (Wn : ℤ) * ((m : ℤ) + 1) := by
          have h1 : (n : ℤ) = WW J w * (m : ℤ) + B := hneq
          rw [← hWnZ, hBeq] at h1
          linarith [h1]
        have h2 : (Wn : ℤ) ∣ (n : ℤ) := ⟨(m : ℤ) + 1, by linarith⟩
        exact Int.natCast_dvd_natCast.mp h2
      rcases (Nat.dvd_prime hnP.1).mp hdvd with h1 | h1
      · omega
      · omega
    have hBltW : B < (Wn : ℤ) := by
      have hle : B ≤ (Wn : ℤ) := by rw [hWnZ]; exact hBWle
      exact lt_of_le_of_ne hle hBne
    set b : ℕ := B.toNat with hbdef
    have hb : (b : ℤ) = B := Int.toNat_of_nonneg hBpos.le
    have hbW : b < Wn := by
      have h1 : (b : ℤ) < (Wn : ℤ) := by rw [hb]; exact hBltW
      exact_mod_cast h1
    have hnEqZ : (n : ℤ) = (Wn : ℤ) * (m : ℤ) + (b : ℤ) := by
      rw [hb, hWnZ]; exact hneq
    have hnEq : n = Wn * m + b := by exact_mod_cast hnEqZ
    have hmod : n % Wn = b := by
      rw [hnEq, Nat.mul_add_mod, Nat.mod_eq_of_lt hbW]
    simp only [Acl, Finset.mem_filter, Finset.mem_range]
    exact ⟨by rw [hmod]; exact hbW, by rw [hmod, hb]; exact hBam⟩
  have hbigcard : Sbig.card = ∑ b ∈ Acl, (Sbig.filter (fun n => n % Wn = b)).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun n => n % Wn) (s := Sbig) (t := Acl)
      (by simpa [Set.MapsTo] using hbigmem)
  have hfiber_le : ∀ b ∈ Acl,
      (Sbig.filter (fun n => n % Wn = b)).card ≤
        ((Finset.Icc 1 Q).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + (b : ℤ)))).card := by
    intro b hb
    simp only [Acl, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbW, hbAm⟩ := hb
    refine Finset.card_le_card_of_injOn (fun n : ℕ => n / Wn) ?_ ?_
    · intro n hn
      have hn' : n ∈ Sbig.filter (fun n => n % Wn = b) := by simpa using hn
      simp only [Sbig, S, Finset.mem_filter, Finset.mem_Icc] at hn'
      obtain ⟨⟨⟨⟨hn1, hnN⟩, hnP⟩, hnW⟩, hnb⟩ := hn'
      have hnW' : Wn < n := by omega
      have hm1 : 1 ≤ n / Wn := by
        have hpos : 0 < n / Wn := Nat.div_pos (by omega : Wn ≤ n) hWnpos
        omega
      have hmQ : n / Wn ≤ Q := by
        rw [hQdef]; exact Nat.div_le_div_right hnN
      have hnEq : n = Wn * (n / Wn) + b := by
        rw [← hnb]
        exact (Nat.div_add_mod n Wn).symm
      have hgood : Good (WW J w * (((n / Wn : ℕ) : ℤ)) + (b : ℤ)) := by
        have heq : WW J w * (((n / Wn : ℕ) : ℤ)) + (b : ℤ) = (n : ℤ) := by
          rw [← hWnZ]
          exact_mod_cast hnEq.symm
        rw [heq]
        exact dms_good_of_pstar hnP
      have hmem : n / Wn ∈ (Finset.Icc 1 Q).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + (b : ℤ))) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hm1, hmQ⟩, hgood⟩
      simpa using hmem
    · intro n1 hn1 n2 hn2 hEq
      have hn1' : n1 ∈ Sbig.filter (fun n => n % Wn = b) := by simpa using hn1
      have hn2' : n2 ∈ Sbig.filter (fun n => n % Wn = b) := by simpa using hn2
      simp only [Sbig, S, Finset.mem_filter] at hn1' hn2'
      have hb1 : n1 % Wn = b := hn1'.2
      have hb2 : n2 % Wn = b := hn2'.2
      have e1 : n1 = Wn * (n1 / Wn) + b := by
        rw [← hb1]
        exact (Nat.div_add_mod n1 Wn).symm
      have e2 : n2 = Wn * (n2 / Wn) + b := by
        rw [← hb2]
        exact (Nat.div_add_mod n2 Wn).symm
      rw [e1, e2]
      have hEq' : n1 / Wn = n2 / Wn := hEq
      rw [hEq']
  have hAcl_card : Acl.card ≤ Wn := by
    have hsubA : Acl ⊆ Finset.range Wn := by
      intro b hb; simp only [Acl, Finset.mem_filter] at hb; exact hb.1
    calc Acl.card ≤ (Finset.range Wn).card := Finset.card_le_card hsubA
      _ = Wn := Finset.card_range Wn
  have hconstnn : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
      Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) := mul_nonneg hC1nn hlwpowpos.le
    exact div_nonneg (mul_nonneg h1 hQposR.le) hlogQpowpos.le
  have hpoint : ∀ b ∈ Acl,
      ((Sbig.filter (fun n => n % Wn = b)).card : ℝ) ≤
        C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
    intro b hb
    simp only [Acl, Finset.mem_filter, Finset.mem_range] at hb
    obtain ⟨hbW, hbAm⟩ := hb
    have h1 : ((Sbig.filter (fun n => n % Wn = b)).card : ℝ) ≤
        (((Finset.Icc 1 Q).filter
          (fun m : ℕ => Good (WW J w * (m : ℤ) + (b : ℤ)))).card : ℝ) := by
      exact_mod_cast hfiber_le b (by simp only [Acl, Finset.mem_filter, Finset.mem_range]; exact ⟨hbW, hbAm⟩)
    have hb0Z : (0 : ℤ) ≤ (b : ℤ) := by positivity
    have hbBW : (b : ℤ) < WW J w := by
      have h1' : (b : ℤ) < (Wn : ℤ) := by exact_mod_cast hbW
      rwa [hWnZ] at h1'
    have h2 := dms_good_count_class_le J w hJ hw K hKpos hmassJ (b : ℤ) hb0Z hbBW hbAm Q hQ2
    exact le_trans h1 (by simpa only [hC1def] using h2)
  have hsum_big : (Sbig.card : ℝ) ≤
      (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
        Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [hbigcard, Nat.cast_sum]
    have hsum_le : ∑ b ∈ Acl,
        ((Sbig.filter (fun n => n % Wn = b)).card : ℝ) ≤
        ∑ b ∈ Acl, (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := Finset.sum_le_sum hpoint
    have hsum_const : ∑ b ∈ Acl, (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) =
        (Acl.card : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    calc ∑ b ∈ Acl, ((Sbig.filter (fun n => n % Wn = b)).card : ℝ)
        ≤ (Acl.card : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
            Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) := by rw [← hsum_const]; exact hsum_le
      _ ≤ (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
            Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hAcl_card) hconstnn
  have hNleQ2 : N ≤ Q * Q := by
    have h1 : Q + 1 ≤ 2 * Q := by omega
    have h2 : Wn * (Q + 1) ≤ Wn * (2 * Q) := Nat.mul_le_mul_left Wn h1
    have h3 : Wn * (2 * Q) = 2 * Wn * Q := by ring
    have h5 : 2 * Wn * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ2Wn
    calc N ≤ Wn * (Q + 1) := hNle
      _ ≤ Wn * (2 * Q) := h2
      _ = 2 * Wn * Q := h3
      _ ≤ Q * Q := h5
  have hNleQ2R : (N : ℝ) ≤ (Q : ℝ) * (Q : ℝ) := by exact_mod_cast hNleQ2
  have hlogN_le : Real.log (N : ℝ) ≤ 2 * Real.log (Q : ℝ) := by
    have h1 : Real.log (N : ℝ) ≤ Real.log ((Q : ℝ) ^ 2) :=
      Real.log_le_log hNpos (by simpa [pow_two] using hNleQ2R)
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogQ_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (Q : ℝ) := by linarith
  have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) * Real.log (N : ℝ) := by linarith
  have hpow_ge : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ ((3 : ℝ) / 2) ≤
      Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow hhalfpos.le hlogQ_ge (by norm_num)
  have hhalf_pow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hinvQ : 1 / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
      (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2) ≤
        Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hlogNpos.le]
      exact hpow_ge
    have h2 : 1 / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
        1 / ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) :=
      one_div_le_one_div_of_le (mul_pos hhalf_pow_pos hlogNpowpos) h1
    have h3 : 1 / ((1 / 2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) =
        (2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have e : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      rw [e, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, mul_inv_rev,
        inv_inv, div_eq_mul_inv]
      ring
    rw [h3] at h2
    exact h2
  have hWnQ_le : (Wn : ℝ) * (Q : ℝ) ≤ (N : ℝ) := by
    have h1 : Wn * Q ≤ N := by
      have h2 := Nat.div_mul_le_self N Wn
      rw [hQdef]; simpa [mul_comm] using h2
    exact_mod_cast h1
  have hmain : (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
        Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) ≤
      C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
        Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hstep1 : (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2)) =
        (C1 * Real.log w ^ ((3 : ℝ) / 2) * ((Wn : ℝ) * (Q : ℝ))) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      field_simp
    have hstep2 : (C1 * Real.log w ^ ((3 : ℝ) / 2) * ((Wn : ℝ) * (Q : ℝ))) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
        (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := by
      apply div_le_div_of_nonneg_right _ hlogQpowpos.le
      have hcoef : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) := mul_nonneg hC1nn hlwpowpos.le
      exact mul_le_mul_of_nonneg_left hWnQ_le hcoef
    have hstep3 : (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) ≤
        (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) *
          ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) := by
      rw [div_eq_mul_inv]
      have h' : (Real.log (Q : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤
          (2 : ℝ) ^ ((3 : ℝ) / 2) * (Real.log (N : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        simpa only [one_div, one_mul, div_eq_mul_inv] using hinvQ
      have hcoef : 0 ≤ C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) :=
        mul_nonneg (mul_nonneg hC1nn hlwpowpos.le) hNpos.le
      have hres := mul_le_mul_of_nonneg_left h' hcoef
      simpa only [div_eq_mul_inv, mul_assoc] using hres
    have hstep4 : (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) *
          ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) =
        C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
          Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      field_simp
    calc (Wn : ℝ) * (C1 * Real.log w ^ ((3 : ℝ) / 2) * (Q : ℝ) /
          Real.log (Q : ℝ) ^ ((3 : ℝ) / 2))
        = (C1 * Real.log w ^ ((3 : ℝ) / 2) * ((Wn : ℝ) * (Q : ℝ))) /
            Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := hstep1
      _ ≤ (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) / Real.log (Q : ℝ) ^ ((3 : ℝ) / 2) := hstep2
      _ ≤ (C1 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ)) *
            ((2 : ℝ) ^ ((3 : ℝ) / 2) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) := hstep3
      _ = C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
            Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := hstep4
  have hsix_le : 6 * (Wn : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have hnat : (6 * Wn) ^ 2 ≤ N := by
      have h2 : 36 * Wn * Wn + 2 ≤ N := hN36
      have h3 : (6 * Wn) ^ 2 = 36 * Wn * Wn := by ring
      rw [h3]; omega
    have hsq : (6 * (Wn : ℝ)) ^ 2 ≤ (N : ℝ) := by exact_mod_cast hnat
    exact Real.le_sqrt_of_sq_le hsq
  have hsmall_le : (Wn : ℝ) ≤
      Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hlog_le := dms_log_pow_le_sqrt (N := N) (by omega : 1 ≤ N)
    have h1 : Real.sqrt (N : ℝ) / 6 ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [le_div_iff₀ hlogNpowpos]
      have hsqrt_nn : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (div_nonneg hsqrt_nn (by norm_num : (0 : ℝ) ≤ 6))
      have hval : Real.sqrt (N : ℝ) / 6 * (6 * Real.sqrt (N : ℝ)) = (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
          Real.mul_self_sqrt hNpos.le
        calc Real.sqrt (N : ℝ) / 6 * (6 * Real.sqrt (N : ℝ))
            = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by ring
          _ = (N : ℝ) := hsq
      calc Real.sqrt (N : ℝ) / 6 * Real.log (N : ℝ) ^ ((3 : ℝ) / 2)
          ≤ Real.sqrt (N : ℝ) / 6 * (6 * Real.sqrt (N : ℝ)) := hmul
        _ = (N : ℝ) := hval
    have h2 : (Wn : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have h3 := hsix_le
      have h4 := h1
      linarith
    have hlw_ge1 : 1 ≤ Real.log w ^ ((3 : ℝ) / 2) := by
      have h10 : (10 : ℝ) ≤ w := dms_wBig_ge_ten.trans hw
      have hlog10 : 1 ≤ Real.log (10 : ℝ) := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 10)]
        linarith [Real.exp_one_lt_d9]
      have hlogw : 1 ≤ Real.log w := le_trans hlog10 (Real.log_le_log (by norm_num) h10)
      calc (1 : ℝ) = (1 : ℝ) ^ ((3 : ℝ) / 2) := by rw [Real.one_rpow]
        _ ≤ Real.log w ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hlogw (by norm_num)
    have hA_nn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
      div_nonneg hNpos.le hlogNpowpos.le
    calc (Wn : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := h2
      _ = 1 * ((N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) := by ring
      _ ≤ Real.log w ^ ((3 : ℝ) / 2) * ((N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hlw_ge1 hA_nn
      _ = Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by ring
  have htotal : (S.card : ℝ) ≤ (Wn : ℝ) + (Sbig.card : ℝ) := by
    have hsplitN : S.card = (S.filter (fun n => n ≤ Wn)).card + Sbig.card := by
      simpa [Sbig] using hsplit.symm
    rw [hsplitN, Nat.cast_add]
    have hsmallR : ((S.filter (fun n => n ≤ Wn)).card : ℝ) ≤ (Wn : ℝ) := by
      exact_mod_cast hsmall
    linarith
  have hC0eq : (1 : ℝ) + C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) = C0 := by rw [hC0def]; ring
  have hfinal : (S.card : ℝ) ≤
      C0 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (S.card : ℝ) ≤ (Wn : ℝ) + (Sbig.card : ℝ) := htotal
      _ ≤ (Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2)) +
            C1 * (2 : ℝ) ^ ((3 : ℝ) / 2) * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) /
              Real.log (N : ℝ) ^ ((3 : ℝ) / 2) :=
          add_le_add hsmall_le (le_trans hsum_big hmain)
      _ = C0 * Real.log w ^ ((3 : ℝ) / 2) * (N : ℝ) / Real.log (N : ℝ) ^ ((3 : ℝ) / 2) := by
          rw [← hC0eq]; ring
  rw [hcountS]
  exact hfinal

/- The relative transference argument is kept local to this helper: the four
   auxiliary functions are local `let`s, not new declarations. -/
private theorem dms_relative_progressions (δ K : ℝ) (hδ : 0 < δ) (hK : 1 ≤ K) :
    ∃ c τ : ℝ, 0 < c ∧ 0 < τ ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
      ∀ f ν : ZMod p → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ ν x) →
      δ*p ≤ ∑ x, f x →
      (∑ i, ‖normalizedDFT (fun x => (f x:ℂ)) i‖^((5:ℝ)/2) ≤ K) →
      (∀ i, ‖normalizedDFT (fun x => (ν x:ℂ)) i - (if i=0 then 1 else 0)‖ ≤ τ) →
      c*(p:ℝ)^2 ≤ ∑ x, ∑ y, f x*f y*f (2*y-x) := by
  have dense_set_pairs (δ : ℝ) (hδ : 0 < δ) :
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], K ≤ p →
        ∀ A : Finset (ZMod p), δ*p ≤ A.card →
        c*(p:ℝ)^2 ≤ ((Finset.univ.filter (fun v : ZMod p × ZMod p =>
          v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)).card : ℝ) := by
    let K := max 1 (cornersTheoremBound ((δ/2)/3))
    have hk : 0 < K := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    have hkr : (0:ℝ) < K := by exact_mod_cast hk
    refine ⟨δ/(2*(K:ℝ)^2),by positivity,K,?_⟩
    intro p inst hK A hA
    let T := ZMod p × ZMod p
    let w (v : T) (i : ℕ) : ZMod p := v.1 + i*v.2
    let S (v : T) := (range K).filter (fun i => w v i ∈ A)
    let G := univ.filter (fun v : T => δ/2*K ≤ ((S v).card:ℝ))
    let P := univ.filter (fun v : T => v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)
    have htot : ∑ v : T, (S v).card = K*A.card*p := by
      simp only [S,card_filter]
      rw [sum_comm]
      have he (i : ℕ) : ∑ v : T, (if w v i ∈ A then 1 else 0 : ℕ) = A.card*p := by
        rw [Fintype.sum_prod_type]
        rw [sum_comm]
        have he' (d : ZMod p) : (∑ a : ZMod p, if a+(i:ZMod p)*d ∈ A then 1 else 0 : ℕ) = A.card := by
          calc _ = ∑ a : ZMod p, if a ∈ A then 1 else 0 :=
                 Equiv.sum_comp (Equiv.addRight ((i:ZMod p)*d)) _
               _ = _ := by simp
        simp only [w, he',sum_const,card_univ,ZMod.card,nsmul_eq_mul]
        exact Nat.mul_comm _ _
      simp only [he,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
      ring
    have hG : δ/2*(p:ℝ)^2 ≤ G.card := by
      have hu (v : T) : ((S v).card:ℝ) ≤ (if v ∈ G then (K:ℝ) else 0) + δ/2*K := by
        split_ifs with h
        · have hS : (S v).card ≤ K := (card_filter_le _ _).trans_eq (card_range _)
          linarith [show ((S v).card:ℝ) ≤ K by exact_mod_cast hS, mul_nonneg hδ.le hkr.le]
        · have h' : ¬ δ/2*K ≤ ((S v).card:ℝ) := by simpa [G] using h
          linarith
      have H := sum_le_sum (s:=univ) (fun v _ => hu v)
      have heq : ∑ v : T, ((S v).card:ℝ) = (K:ℝ)*A.card*p := by exact_mod_cast htot
      rw [heq,sum_add_distrib] at H
      simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,ZMod.card,Nat.cast_mul] at H
      apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ hkr
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hkr.le) (show 0 ≤ (p:ℝ) by positivity)
      simp only [T,Fintype.card_prod,ZMod.card,Nat.cast_mul] at H
      nlinarith [H]
    have hex (v : {v // v ∈ G}) : ∃ i j : Fin K, i ≠ j ∧
        (w v i,w v j) ∈ P := by
      have hn := roth_3ap_theorem_nat (δ/2) (by positivity) (le_max_right 1 _) (S v)
        (filter_subset _ _) (mem_filter.mp v.property).2
      unfold ThreeAPFree at hn
      push_neg at hn
      obtain ⟨i,hi,j,hj,l,hl,heq,hne⟩ := hn
      obtain ⟨hiK,hiA⟩ := mem_filter.mp hi
      obtain ⟨hjK,hjA⟩ := mem_filter.mp hj
      obtain ⟨_,hlA⟩ := mem_filter.mp hl
      refine ⟨⟨i,mem_range.mp hiK⟩,⟨j,mem_range.mp hjK⟩,fun h => hne (congrArg Fin.val h),mem_filter.mpr ⟨mem_univ _,hiA,hjA,?_⟩⟩
      have hcast : (i:ZMod p) + l = (j:ZMod p) + j := by simpa using congrArg (fun t : ℕ => (t:ZMod p)) heq
      have h : 2*w v j - w v i = w v l := by dsimp [w]; linear_combination -v.val.2 * hcast
      rwa [h]
    choose i j hij hmem using hex
    let E (v : {v // v ∈ G}) : {v // v ∈ P} × (Fin K × Fin K) :=
      (⟨(w v (i v), w v (j v)),hmem v⟩,i v,j v)
    have hE : Function.Injective E := by
      intro v v' hv
      have hi : i v = i v' := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.2.1) hv
      have hj : j v = j v' := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.2.2) hv
      have h1 : w v (i v) = w v' (i v') := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.1.val.1) hv
      have h2 : w v (j v) = w v' (j v') := congrArg (fun e : {v // v ∈ P} × (Fin K × Fin K) => e.1.val.2) hv
      rw [← hi] at h1; rw [← hj] at h2
      have hne : ((i v:ℕ):ZMod p) ≠ ((j v:ℕ):ZMod p) := by
        intro h
        apply hij v
        apply Fin.ext
        simpa [ZMod.val_natCast_of_lt ((i v).isLt.trans_le hK),ZMod.val_natCast_of_lt ((j v).isLt.trans_le hK)] using congrArg ZMod.val h
      have hprod : (((i v:ℕ):ZMod p) - ((j v:ℕ):ZMod p))*(v.val.2-v'.val.2) = 0 := by
        dsimp [w] at h1 h2
        linear_combination h1-h2
      have hd := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne))
      apply Subtype.ext
      apply Prod.ext _ hd
      dsimp [w] at h1
      rw [hd] at h1
      exact add_right_cancel h1
    have hcard := Fintype.card_le_of_injective E hE
    simp only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin] at hcard
    have hc : (G.card:ℝ) ≤ (P.card:ℝ)*((K:ℝ)*K) := by exact_mod_cast hcard
    change _ ≤ (P.card:ℝ)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  have dense_weighted_progressions (δ : ℝ) (hδ : 0 < δ) :
      ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ (p : ℕ) [Fact p.Prime], K ≤ p →
        ∀ f : ZMod p → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → δ*p ≤ ∑ x, f x →
        c*(p:ℝ)^2 ≤ ∑ x, ∑ y, f x*f y*f (2*y-x) := by
    obtain ⟨c,hc,K,H⟩ := dense_set_pairs (δ/2) (by positivity)
    refine ⟨c*(δ/2)^3,by positivity,K,?_⟩
    intro p inst hp f hf hav
    let A := univ.filter (fun x => δ/2 ≤ f x)
    have hA : δ/2*(p:ℝ) ≤ A.card := by
      have hu x : f x ≤ (if x ∈ A then 1 else 0 : ℝ)+δ/2 := by
        by_cases h : x ∈ A
        · rw [if_pos h]; linarith [(hf x).2]
        · rw [if_neg h]; have h' : ¬ δ/2 ≤ f x := by simpa [A] using h
          linarith
      have hh := sum_le_sum (s:=univ) (fun x _ => hu x)
      rw [sum_add_distrib] at hh
      simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_one] at hh
      linarith
    have hpair := H p hp A hA
    let P := univ.filter (fun v : ZMod p × ZMod p => v.1 ∈ A ∧ v.2 ∈ A ∧ 2*v.2-v.1 ∈ A)
    let F (v : ZMod p × ZMod p) := f v.1*f v.2*f (2*v.2-v.1)
    have hsum : (δ/2)^3*P.card ≤ ∑ v, F v := by
      calc _ = ∑ _v ∈ P, (δ/2)^3 := by simp [mul_comm]
           _ ≤ ∑ v ∈ P, F v := by
             apply sum_le_sum
             intro v hv
             obtain ⟨hx,hy,hz⟩ := (mem_filter.mp hv).2
             have h1 := (mem_filter.mp hx).2
             have h2 := (mem_filter.mp hy).2
             have h3 := (mem_filter.mp hz).2
             dsimp [F]
             rw [pow_succ,sq]
             exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (hf _).1) h3 (by positivity) (mul_nonneg (hf _).1 (hf _).1)
           _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
             mul_nonneg (mul_nonneg (hf _).1 (hf _).1) (hf _).1)
    change c*(p:ℝ)^2 ≤ P.card at hpair
    rw [Fintype.sum_prod_type] at hsum
    dsimp [F] at hsum
    nlinarith [mul_le_mul_of_nonneg_left hpair (show 0 ≤ (δ/2)^3 by positivity)]
  have half_product_bound {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      Real.sqrt a*b*c ≤ a^((5:ℝ)/2)+b^((5:ℝ)/2)+c^((5:ℝ)/2) := by
    let v := max a (max b c)
    have ha' : a ≤ v := le_max_left _ _
    have hb' : b ≤ v := (le_max_left b c).trans (le_max_right _ _)
    have hc' : c ≤ v := (le_max_right b c).trans (le_max_right _ _)
    have hv := ha.trans ha'
    have hmax : v^((5:ℝ)/2) ≤ a^((5:ℝ)/2)+b^((5:ℝ)/2)+c^((5:ℝ)/2) := by
      have hvals : v = a ∨ v = b ∨ v = c := by
        dsimp [v]
        rcases le_total b c with h|h
        · rw [max_eq_right h]
          rcases le_total a c with h|h
          · exact Or.inr (Or.inr (max_eq_right h))
          · exact Or.inl (max_eq_left h)
        · rw [max_eq_left h]
          rcases le_total a b with h|h
          · exact Or.inr (Or.inl (max_eq_right h))
          · exact Or.inl (max_eq_left h)
      rcases hvals with h|h|h <;> rw [h] <;> linarith [Real.rpow_nonneg ha ((5:ℝ)/2),Real.rpow_nonneg hb ((5:ℝ)/2),Real.rpow_nonneg hc ((5:ℝ)/2)]
    calc _ ≤ Real.sqrt v*v*v := by gcongr
         _ = v^((5:ℝ)/2) := by
           rw [show (5:ℝ)/2 = 1/2+2 by norm_num, Real.rpow_add_of_nonneg hv (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_two]; ring
         _ ≤ _ := hmax
  let ft {p : ℕ} [NeZero p] (f : ZMod p → ℝ) := normalizedDFT (fun x => (f x:ℂ))
  let avg {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ := (p:ℝ)⁻¹ * ∑ x, f x
  let convR {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (x : ZMod p) : ℝ :=
    (p:ℝ)⁻¹ * ∑ y, f y * g (x-y)
  let tri {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ℝ :=
    (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * ∑ x, ∑ y, f x*f y*f (2*y-x))
  have ft_zero {p : ℕ} [NeZero p] (f : ZMod p → ℝ) : ft f 0 = (avg f : ℝ) := by
    unfold ft normalizedDFT avg
    rw [ZMod.dft_apply_zero]
    push_cast
    ring
  have ft_norm {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (hf : ∀ x, 0 ≤ f x) (ξ : ZMod p) :
      ‖ft f ξ‖ ≤ avg f := by
    have hh := fhat_norm_le_mean p (fun n : ℕ => f n) (fun n => hf _) ξ.val
    rw [fhat_eq_normalizedDFT] at hh
    simp only [ZMod.natCast_zmod_val] at hh
    convert hh using 1
    unfold avg
    rw [← sum_zmod_val (fun n : ℕ => f n)]
    simp
  have ft_invert {p : ℕ} [NeZero p] (f : ZMod p → ℝ) (x : ZMod p) :
      (f x:ℂ) = ∑ ξ, ft f ξ * ZMod.stdAddChar (x*ξ) := by
    let F (y : ZMod p) : ℂ := f y
    have hi := congrFun (ZMod.dft_dft F) (-x)
    rw [ZMod.dft_apply] at hi
    simp only [neg_neg,smul_eq_mul] at hi
    have hx (j : ZMod p) : -(j * -x) = x*j := by ring
    simp_rw [hx] at hi
    unfold ft normalizedDFT
    calc (f x : ℂ) = (p:ℂ)⁻¹ * ((p:ℂ) * F x) := by simp [F,show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]
         _ = _ := by
           rw [← hi,mul_sum]
           apply sum_congr rfl
           intro i _
           dsimp [F]
           ring
  have ft_conv {p : ℕ} [NeZero p] (f g : ZMod p → ℝ) (ξ : ZMod p) :
      ft (convR f g) ξ = ft f ξ * ft g ξ := by
    have h : (fun x => (convR f g x:ℂ)) = cyclicConv (fun x => (f x:ℂ)) (fun x => (g x:ℂ)) := by
      funext x; simp [convR,cyclicConv]
    unfold ft
    rw [h, normalizedDFT_conv]
  have tri_fourier {p : ℕ} [NeZero p] (f : ZMod p → ℝ) :
      (tri f:ℂ) = ∑ ξ, (ft f ξ)^2 * ft f (-2*ξ) := by
    let c (t : ZMod p) : ℂ := ZMod.stdAddChar t
    have hc (ξ x y : ZMod p) : c ((2*y-x)*ξ) = c (-(x*ξ))*c (-(y*(-2*ξ))) := by
      unfold c
      rw [← AddChar.map_add_eq_mul]; congr 1; ring
    have hft (ξ : ZMod p) : ∑ x, (f x:ℂ)*c (-(x*ξ)) = (p:ℂ) * ft f ξ := by
      unfold c ft normalizedDFT
      rw [ZMod.dft_apply]
      simp only [smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p),one_mul]
      exact sum_congr rfl fun x _ => mul_comm _ _
    have ht (x y : ZMod p) : (f (2*y-x):ℂ) = ∑ ξ, ft f ξ * (c (-(x*ξ))*c (-(y*(-2*ξ)))) := by
      rw [ft_invert f (2*y-x)]
      exact sum_congr rfl fun ξ _ => congrArg (ft f ξ * ·) (hc ξ x y)
    unfold tri
    push_cast
    simp_rw [ht,mul_sum]
    have swap (u : ZMod p → ZMod p → ZMod p → ℂ) :
        ∑ x, ∑ y, ∑ ξ, u x y ξ = ∑ ξ, ∑ x, ∑ y, u x y ξ := by
      calc _ = ∑ x, ∑ ξ, ∑ y, u x y ξ := sum_congr rfl fun x _ => sum_comm
           _ = _ := sum_comm
    rw [swap]
    apply sum_congr rfl
    intro ξ _
    have he (x y : ZMod p) :
        (p:ℂ)⁻¹*((p:ℂ)⁻¹*((f x:ℂ)*f y * (ft f ξ * (c (-(x*ξ))*c (-(y*(-2*ξ))))))) =
        (p:ℂ)⁻¹*((p:ℂ)⁻¹*ft f ξ)*((f x:ℂ)*c (-(x*ξ)))*((f y:ℂ)*c (-(y*(-2*ξ)))) := by ring
    simp_rw [he,← mul_sum]
    rw [← sum_mul,← mul_sum,hft,hft]
    field_simp [show (p:ℂ) ≠ 0 by exact_mod_cast NeZero.ne p]
  have convolution_nonneg {p : ℕ} [NeZero p] {f g : ZMod p → ℝ}
      (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod p) : 0 ≤ convR f g x :=
    mul_nonneg (by positivity) (sum_nonneg fun y _ => mul_nonneg (hf _) (hg _))
  have convolution_mono {p : ℕ} [NeZero p] {f g b : ZMod p → ℝ}
      (h : ∀ x, f x ≤ g x) (hb : ∀ x, 0 ≤ b x) (x : ZMod p) : convR f b x ≤ convR g b x :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h _) (hb _)) (by positivity)
  have fourier_approx_upper {p : ℕ} [NeZero p] (ν b : ZMod p → ℝ) {η L : ℝ} (hη : 0 ≤ η)
      (hm : avg b = 1) (hE : ∑ ξ, ‖ft b ξ‖^2 ≤ L)
      (hν : ∀ ξ, ‖ft ν ξ - (if ξ=0 then 1 else 0)‖ ≤ η) (x : ZMod p) :
      convR (convR ν b) b x ≤ 1 + η*L := by
    let ch (ξ : ZMod p) : ℂ := ZMod.stdAddChar (x*ξ)
    have hi := ft_invert (convR (convR ν b) b) x
    simp only [ft_conv] at hi
    have hzero : ∑ ξ : ZMod p, (if ξ=0 then (1:ℂ) else 0) * ft b ξ^2 * ch ξ = 1 := by
      simp [ch,ft_zero,hm]
    have he : (convR (convR ν b) b x:ℂ)-1 = ∑ ξ, (ft ν ξ-(if ξ=0 then 1 else 0)) * ft b ξ^2 * ch ξ := by
      calc
       _ = (∑ ξ, ft ν ξ * ft b ξ * ft b ξ * ch ξ) - ∑ ξ : ZMod p, (if ξ=0 then (1:ℂ) else 0) * ft b ξ^2 * ch ξ := congrArg₂ (· - ·) hi hzero.symm
       _ = _ := ?_
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro ξ _
      dsimp [ch]
      ring
    have hnorm : ‖(convR (convR ν b) b x:ℂ)-1‖ ≤ η*L := by
      rw [he]
      calc _ ≤ _ := norm_sum_le _ _
           _ ≤ ∑ ξ, η*‖ft b ξ‖^2 := by
             apply sum_le_sum
             intro ξ _
             simp only [norm_mul,norm_pow,ch,ZMod.stdAddChar_apply,Circle.norm_coe,mul_one]
             exact mul_le_mul_of_nonneg_right (hν _) (sq_nonneg _)
           _ ≤ _ := by rw [← mul_sum]; gcongr
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hnorm
    linarith [(abs_le.mp hnorm).2]
  have smoothing_error {p : ℕ} [Fact p.Prime] (hp : 2 < p)
      (f b : ZMod p → ℝ) {t K : ℝ} (ht : 0 ≤ t)
      (hm : ∀ i, ‖ft b i‖ ≤ 1)
      (hs : ∀ i, ‖ft f i‖*‖1-(ft b i)^2‖ ≤ t^2)
      (hK : ∑ i, ‖ft f i‖^((5:ℝ)/2) ≤ K) :
      |tri f - tri (convR (convR f b) b)| ≤ 18*t*K := by
    let F := ft f
    let g := convR (convR f b) b
    let G := ft g
    have hG i : G i = F i*(ft b i)^2 := by dsimp [G,g,F]; rw [ft_conv,ft_conv]; ring
    have hm2 i : ‖(ft b i)^2‖ ≤ 1 := by simpa only [norm_pow,one_pow] using
      (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2)
    have hle i : ‖G i‖ ≤ ‖F i‖ := by rw [hG,norm_mul]; simpa using mul_le_mul_of_nonneg_left (hm2 i) (norm_nonneg (F i))
    have hsmall i : ‖F i-G i‖ ≤ t^2 := by rw [hG,← mul_one_sub,norm_mul]; exact hs i
    have hdiff i : ‖F i-G i‖ ≤ 2*‖F i‖ := (norm_sub_le _ _).trans (by linarith [hle i])
    have hsqrt i : ‖F i-G i‖ ≤ 2*t*Real.sqrt ‖F i‖ := by
      let d := ‖F i-G i‖
      have h1 : d*d ≤ t^2*(2*‖F i‖) := mul_le_mul (hsmall i) (hdiff i) (norm_nonneg _) (sq_nonneg _)
      have h2 : (2*t*Real.sqrt ‖F i‖)^2 = 4*t^2*‖F i‖ := by rw [mul_pow,Real.sq_sqrt]; ring; positivity
      have h3 : d^2 ≤ (2*t*Real.sqrt ‖F i‖)^2 := by rw [h2]; nlinarith [mul_nonneg (sq_nonneg t) (norm_nonneg (F i))]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h3
    let A i := ‖F i‖^((5:ℝ)/2)
    have he (i j : ZMod p) : ‖F i^2*F j-G i^2*G j‖ ≤ 6*t*(2*A i+A j) := by
      have hi := half_product_bound (norm_nonneg (F i)) (norm_nonneg (F i)) (norm_nonneg (F j))
      have hj := half_product_bound (norm_nonneg (F j)) (norm_nonneg (F i)) (norm_nonneg (F i))
      change Real.sqrt ‖F i‖ * ‖F i‖ * ‖F j‖ ≤ A i + A i + A j at hi
      change Real.sqrt ‖F j‖ * ‖F i‖ * ‖F i‖ ≤ A j + A i + A i at hj
      have u : ‖(F i-G i)*F i*F j‖ ≤ 2*t*(2*A i+A j) := by
        simp only [norm_mul]
        calc _ ≤ (2*t*Real.sqrt ‖F i‖)*‖F i‖*‖F j‖ := by gcongr; exact hsqrt _
             _ = (2*t)*(Real.sqrt ‖F i‖*‖F i‖*‖F j‖) := by ring
             _ ≤ _ := by gcongr; linarith
      have v : ‖(F i-G i)*G i*F j‖ ≤ 2*t*(2*A i+A j) := by
        refine le_trans ?_ u
        simp only [norm_mul]; gcongr; exact hle _
      have w : ‖(F j-G j)*G i*G i‖ ≤ 2*t*(2*A i+A j) := by
        simp only [norm_mul]
        calc _ ≤ (2*t*Real.sqrt ‖F j‖)*‖F i‖*‖F i‖ := by gcongr <;> first | apply hsqrt | apply hle
             _ = (2*t)*(Real.sqrt ‖F j‖*‖F i‖*‖F i‖) := by ring
             _ ≤ _ := by gcongr; linarith
      rw [show F i^2*F j-G i^2*G j = (F i-G i)*F i*F j + (F i-G i)*G i*F j + (F j-G j)*G i*G i by ring]
      linarith [norm_add_le ((F i-G i)*F i*F j) ((F i-G i)*G i*F j),
        norm_add_le ((F i-G i)*F i*F j+(F i-G i)*G i*F j) ((F j-G j)*G i*G i)]
    have h2 : (-2 : ZMod p) ≠ 0 := by
      rw [neg_ne_zero]; change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact Nat.not_dvd_of_pos_of_lt (by decide) hp
    have hperm : ∑ i, A (-2*i) = ∑ i, A i := Equiv.sum_comp (Equiv.mulLeft₀ (-2:ZMod p) h2) A
    have H : ‖(tri f:ℂ)-(tri g:ℂ)‖ ≤ 18*t*K := by
      rw [tri_fourier,tri_fourier,← sum_sub_distrib]
      calc _ ≤ _ := norm_sum_le _ _
           _ ≤ ∑ i, 6*t*(2*A i + A (-2*i)) := sum_le_sum fun i _ => he i _
           _ = (6*t)*(2*(∑ i,A i)+∑ i,A i) := by rw [← mul_sum,sum_add_distrib,← mul_sum,hperm]
           _ ≤ _ := by change (∑ i,A i) ≤ K at hK; nlinarith [mul_le_mul_of_nonneg_left hK ht]
    simpa only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using H
  obtain ⟨c,hc,p₀,H⟩ := dense_weighted_progressions (δ/2) (by positivity)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  let t := c/(18*K)
  have ht : 0 < t := by dsimp [t]; positivity
  let s := t^2/2
  have hs : 0 < s := by dsimp [s]; positivity
  let η := min (1/4:ℝ) (t^2/120)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  let k := ⌈K/s^((5:ℝ)/2)⌉₊
  obtain ⟨C,HC⟩ := paper_smooth_cutoff_input k η hη hη'
  let L := 1+((C:ℝ)^2/(η/2)^k)^2
  have hL : 1 ≤ L := le_add_of_nonneg_right (sq_nonneg _)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨c,L⁻¹,hc,inv_pos.mpr hL0,max p₀ 3,?_⟩
  intro p inst hp f ν hf hd hF hν
  change ∑ i, ‖ft f i‖^((5:ℝ)/2) ≤ K at hF
  change ∀ i, ‖ft ν i - (if i=0 then 1 else 0)‖ ≤ L⁻¹ at hν
  have hp3 : 2 < p := by omega
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hτ : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hν0 := hν 0
  rw [if_pos rfl, ft_zero] at hν0
  simp only [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hν0
  have hav : avg f ≤ 2 := by
    have hh : avg f ≤ avg ν := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => (hf x).2) (by positivity)
    linarith [(abs_le.mp hν0).2]
  let S := univ.filter (fun i : ZMod p => s ≤ ‖ft f i‖)
  let Ω := S.image ZMod.val
  have hΩ : Ω ⊆ range p := by
    intro n hn
    obtain ⟨i,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr i.val_lt
  have hSc : (S.card:ℝ)*s^((5:ℝ)/2) ≤ K := by
    calc _ = ∑ _i ∈ S,s^((5:ℝ)/2) := by simp
         _ ≤ ∑ i ∈ S,‖ft f i‖^((5:ℝ)/2) := sum_le_sum fun i hi =>
           Real.rpow_le_rpow hs.le (mem_filter.mp hi).2 (by norm_num)
         _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => Real.rpow_nonneg (norm_nonneg _) _)).trans hF
  have hΩc : Ω.card ≤ k := by
    refine card_image_le.trans ?_
    exact_mod_cast ((le_div_iff₀ (Real.rpow_pos_of_pos hs _)).mpr hSc).trans (Nat.le_ceil _)
  obtain ⟨χ,hχ,hC⟩ := HC p (by omega) Ω hΩ hΩc
  let b (x : ZMod p) := (chiNorm p χ)⁻¹*χ x.val
  have hχ0 := chiNorm_pos hη hχ
  have hb x : 0 ≤ b x := mul_nonneg (inv_nonneg.mpr hχ0.le) (hχ.1 _)
  have hbm : avg b = 1 := by
    unfold avg b
    rw [← mul_sum,sum_zmod_val (fun n => χ (n:ℤ))]
    change (p:ℝ)⁻¹*((chiNorm p χ)⁻¹*_) = 1
    rw [mul_left_comm,← chiNorm,inv_mul_cancel₀ hχ0.ne']
  have hbF i : ft b i = fhat p (fun n => χ n) i.val / (chiNorm p χ : ℂ) := by
    have he := fhat_eq_normalizedDFT p (fun n => (chiNorm p χ)⁻¹*χ n) i.val
    rw [ZMod.natCast_zmod_val] at he
    change fhat p _ i.val = ft b i at he
    rw [← he]
    rw [fhat_real_smul]; push_cast; simp [div_eq_inv_mul]
  have hbm1 i : ‖ft b i‖ ≤ 1 := (ft_norm b hb i).trans_eq hbm
  have boundb x : b x ≤ (C:ℝ)^2/(η/2)^k := by
    have hden : (η/2)^k ≤ chiNorm p χ :=
      (pow_le_pow_of_le_one (by positivity) (by linarith) hΩc).trans hχ.2.2.2.2.2
    dsimp [b]; rw [inv_mul_eq_div]
    exact div_le_div₀ (by positivity) ((le_abs_self _).trans (fourierComplexity_abs_le hC _)) (by positivity) hden
  have hE : ∑ i, ‖ft b i‖^2 ≤ L := by
    have hh := normalized_parseval (fun x : ZMod p => (b x:ℂ))
    change ∑ x, ‖(b x:ℂ)‖^2 = (p:ℝ)*∑ i, ‖ft b i‖^2 at hh
    let U := (C:ℝ)^2/(η/2)^k
    have hv : ∑ x, ‖(b x:ℂ)‖^2 ≤ ∑ _x : ZMod p, U^2 := by
      apply sum_le_sum
      intro x _
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hb x)]
      exact pow_le_pow_left₀ (hb x) (boundb x) 2
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hv
    rw [hh] at hv
    exact (le_of_mul_le_mul_left hv hp0).trans (by dsimp [L,U]; linarith)
  have hdef i : ‖ft f i‖*‖1-(ft b i)^2‖ ≤ t^2 := by
    by_cases hi : i ∈ S
    · have h1 := chi_fourier_defect (N:=p) (by omega) hη (by linarith) hχ (mem_image_of_mem ZMod.val hi)
      rw [← hbF] at h1
      have hplus : ‖1+ft b i‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith [hbm1 i])
      rw [show (1:ℂ)-ft b i^2 = (1-ft b i)*(1+ft b i) by ring,norm_mul]
      have hηt := min_le_right (1/4:ℝ) (t^2/120)
      change η ≤ t^2/120 at hηt
      have hFn := (ft_norm f (fun x => (hf x).1) i).trans hav
      nlinarith [mul_le_mul h1 hplus (norm_nonneg _) (by positivity : 0 ≤ 30*η),
        mul_le_mul_of_nonneg_right hFn (mul_nonneg (norm_nonneg (1-ft b i)) (norm_nonneg (1+ft b i)))]
    · have hi' : ‖ft f i‖ ≤ s := by simpa [S,not_le] using (lt_of_not_ge (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).le
      have h2 : ‖1-ft b i^2‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one,norm_pow]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) (hbm1 i) 2])
      exact (mul_le_mul hi' h2 (norm_nonneg _) hs.le).trans (by dsimp [s]; linarith)
  let g := convR (convR f b) b
  have hg x : 0 ≤ g x := convolution_nonneg (convolution_nonneg (fun x => (hf x).1) hb) hb x
  have hg2 x : g x ≤ 2 := by
    have h := fourier_approx_upper ν b (inv_nonneg.mpr hL0.le) hbm hE hν x
    rw [inv_mul_cancel₀ hL0.ne'] at h
    exact (convolution_mono (convolution_mono (fun x => (hf x).2) hb) hb x).trans (by linarith)
  have hag : avg g = avg f := by
    have h : ft g 0 = ft f 0 := by dsimp [g]; rw [ft_conv,ft_conv,ft_zero b,hbm]; simp
    simpa only [ft_zero,Complex.ofReal_inj] using h
  have hdg : δ/2*p ≤ ∑ x, g x/2 := by
    unfold avg at hag
    have eq := mul_left_cancel₀ (inv_ne_zero hp0.ne') hag
    rw [← sum_div,eq]; linarith
  have hmain := H p (by omega) (fun x => g x/2) (fun x => ⟨div_nonneg (hg x) (by norm_num), by linarith [hg2 x]⟩) hdg
  have hmain' : 8*c ≤ tri g := by
    have eq (x y : ZMod p) : g x/2*(g y/2)*(g (2*y-x)/2) = (g x*g y*g (2*y-x))/8 := by ring
    simp_rw [eq,← sum_div] at hmain
    unfold tri
    rw [← mul_assoc,← mul_inv_rev,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith
  have herr := smoothing_error hp3 f b ht.le hbm1 hdef hF
  have htc : 18*t*K = c := by dsimp [t]; field_simp
  rw [htc] at herr
  change |tri f - tri g| ≤ c at herr
  have hfin : c ≤ tri f := by linarith [(abs_le.mp herr).1]
  unfold tri at hfin
  rw [← mul_assoc,← mul_inv_rev,inv_mul_eq_div,le_div_iff₀ (by positivity)] at hfin
  nlinarith

set_option maxHeartbeats 1000000 in
/-- LEAF: page 17, proof of Theorem 1.3, last paragraph. For the weight
`g = δ₂ (log N)^(3/2) (log w)^(-3/2) 1_{A_B ∩ (N/3, 2N/3)}` and the majorant
`ν = β 1_[1,N]` of Proposition 4.1, extended periodically to `ℤ_N`, the conditions (5.3) to
(5.6) of Green and Tao, Restriction theory of the Selberg sieve, Proposition 5.1, hold: (5.3)
from Proposition 4.1, (5.6) from Proposition 3.3, (5.5) from properties (i) to (v) of `β`, and
(5.4) from display (4.6). That proposition then yields, for `N` in `𝒩'`, a nontrivial three
term progression of `ℤ_N` inside `A_B ∩ (N/3, 2N/3)`. Class HARD: this is the cited transference
principle together with the majorant checks of Section 4. -/
private theorem leaf_transference_T13 (A : Set ℕ) (hA : A ⊆ PStar) (δ δ₁ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ < 1) (hδ₁ : 0 < δ₁) :
    ∃ w₂ : ℝ, ∀ w : ℕ, wBig ≤ w → w₂ ≤ w → ∀ B : ℤ, 1 ≤ B → B ≤ WW (⌊10 / δ⌋₊) w →
      Amenable (WW (⌊10 / δ⌋₊) w) B →
      (∀ X : ℕ, ∃ N : ℕ, X ≤ N ∧
        δ₁ * δ * Real.log w ^ ((3 : ℝ) / 2) * N /
            ((WW (⌊10 / δ⌋₊) w : ℝ) * Real.log N ^ ((3 : ℝ) / 2)) ≤
          (#{n ∈ range N | N < 3 * n ∧ 3 * n < 2 * N ∧ n ∈ A ∧
              ∃ m : ℕ, 1 ≤ m ∧ (n : ℤ) = WW (⌊10 / δ⌋₊) w * m + B} : ℝ)) →
      ∀ X : ℕ, ∃ N a b c : ℕ, X ≤ N ∧
        a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
        N < 3 * a ∧ 3 * a < 2 * N ∧
        N < 3 * b ∧ 3 * b < 2 * N ∧
        N < 3 * c ∧ 3 * c < 2 * N ∧
        a ≠ b ∧ (a : ZMod N) + c = 2 * b := by
  let u : ℝ := 3/2
  obtain ⟨r,hr,Hr⟩ := dms_totient_log_lower
  obtain ⟨C₀,hC₀,HC⟩ := paper_enveloping_domination_input
  let C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let d := (r/2)^u/C
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨K,hK,HK⟩ := paper_cross_scale_restriction_input ((5:ℝ)/2) (by norm_num)
  obtain ⟨c,τ,hc,hτ,p₀,H⟩ := dms_relative_progressions (δ₁*δ*d/4) (max K 1) (by positivity) (le_max_right _ _)
  obtain ⟨U,hU,HU⟩ := dms_enveloping_fourier_uniform
  have hε : 0 < τ/(2*U) := by positivity
  obtain ⟨w₀,hw₀⟩ := dms_eventual_decay (1/2) _ (by norm_num) hε
  obtain ⟨p₁,hp₁⟩ := dms_eventual_decay (1/5) _ (by norm_num) hε
  refine ⟨max (w₀:ℝ) 3,?_⟩
  intro w hw hw' B hB hBW ham hmass X
  let J := ⌊10/δ⌋₊
  let W := (WW J w).toNat
  let b := B.toNat
  have hJ : 5 ≤ J := Nat.le_floor ((le_div_iff₀ hδ).mpr (by push_cast; linarith))
  have hw3 : 3 ≤ w := by exact_mod_cast (le_max_right (w₀:ℝ) 3).trans hw'
  have hw0 : w₀ ≤ w := by exact_mod_cast (le_max_left (w₀:ℝ) 3).trans hw'
  have hWz : 0 < WW J w := ham.1
  have hWe : (W:ℤ) = WW J w := Int.toNat_of_nonneg hWz.le
  have hbe : (b:ℤ) = B := Int.toNat_of_nonneg (by omega)
  have hW : 0 < W := by exact_mod_cast (show (0:ℤ)<W by rw [hWe]; exact hWz)
  have hbW : b ≤ W := by exact_mod_cast (show (b:ℤ)≤W by rw [hWe,hbe]; exact hBW)
  have hBW' : B < WW J w := by
    apply lt_of_le_of_ne hBW
    intro e
    have hdiv : (6:ℤ)^3 ∣ 1 := (ham.2.2.1.isUnit_of_dvd' (e ▸ ham.2.1) ham.2.1).dvd
    norm_num at hdiv
  have hlw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (show 1<w by omega))
  let v := (Nat.totient W:ℝ)/(WW J w:ℝ)
  have hv : 0 ≤ v := div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hWz.le)
  have hrv : r ≤ Real.log w*v := Hr J w hw3
  let E : ℝ := (2*(W+2):ℕ)
  have hWr : (0:ℝ)<W := by exact_mod_cast hW
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨N₀,H₀⟩ := dms_eventual_log_small u (δ₁*δ*Real.log w^u/(2*E*W)) (by positivity)
  let k := (d/(Real.log w)^u)^3
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N₁,H₁⟩ := dms_eventual_log_small (u*3) (c/(4*W*k)) (by positivity)
  let T := max (max (max p₀ p₁) (2*W+4)) 3
  obtain ⟨N,hNX,hcount⟩ := hmass (max (max (max N₀ N₁) (W*T)) X)
  let L := N/W
  have hL : T ≤ L := (Nat.le_div_iff_mul_le hW).mpr (by rw [Nat.mul_comm]; omega)
  have hL0 : 1 ≤ L := by dsimp [T] at hL; omega
  have hN0 : 1 < N := by
    have := (Nat.mul_div_le N W)
    change W*L ≤ N at this
    dsimp [T] at hL
    nlinarith
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN0)
  obtain ⟨p,hprime,hLp,hpL⟩ := Nat.exists_prime_lt_and_le_two_mul L (by omega)
  letI : Fact p.Prime := ⟨hprime⟩
  have hNW : W*L ≤ N := Nat.mul_div_le _ _
  have hNW' : N < W*L+W := by dsimp [L]; have := Nat.div_add_mod N W; have := Nat.mod_lt N hW; omega
  have hNL : N ≤ L^2 := by
    have hLW : 2*W+4 ≤ L := by dsimp [T] at hL; omega
    nlinarith [Nat.mul_le_mul_right L hLW]
  have hlogNL : Real.log N ≤ 2*Real.log L := by
    have H := Real.log_le_log (by positivity : 0 < (N:ℝ)) (show (N:ℝ) ≤ (L:ℝ)^2 by exact_mod_cast hNL)
    simpa only [Real.log_pow,Nat.cast_ofNat] using H
  have hpW : (p:ℝ)*W ≤ 2*N := by
    exact_mod_cast (show p*W ≤ 2*N by nlinarith [Nat.mul_le_mul_right W hpL])
  have hNWp : N < 2*W*p := by nlinarith [Nat.mul_le_mul_left W hLp]
  let S := (range p).filter (fun m => L < 3*m ∧ 3*m < 2*L ∧ N < 3*(W*m+b) ∧
    3*(W*m+b) < 2*N ∧ W*m+b ∈ A)
  have hei : {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+B} =
      {n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ n = W*m+b} := by
    ext n
    simp only [mem_filter, ← hWe,← hbe, ← Nat.cast_mul,← Nat.cast_add,Nat.cast_inj]
  have hcount' : δ₁*δ*Real.log w^u*N/((W:ℝ)*Real.log N^u) ≤ S.card+E := by
    change _ ≤ (#{n ∈ range N | N < 3*n ∧ 3*n < 2*N ∧ n ∈ A ∧ ∃ m : ℕ, 1 ≤ m ∧ (n:ℤ) = WW J w*m+B}:ℝ) at hcount
    rw [hei,← hWe] at hcount
    push_cast at hcount
    exact hcount.trans (by dsimp only [S,L,E]; exact_mod_cast dms_compression_count A N W b p hW hbW hLp.le)
  let a := d*Real.log N^u/(Real.log w)^u
  have ha : 0 < a := by dsimp [a]; positivity
  let g (n : ℕ) := if n ∈ S then a else 0
  let f (x : ZMod p) := g x.val
  let ν (x : ZMod p) := envelopingBeta w (WW J w) B p x.val
  have hg n : 0 ≤ g n := by dsimp [g]; split_ifs <;> positivity
  have hdom (n : ℕ) : g n*C ≤ fW (WW J w) B L n := by
    by_cases hn : n ∈ S
    · obtain ⟨_,hm₁,hm₂,_,_,hmA⟩ := mem_filter.mp hn
      have hpstar := hA hmA
      obtain ⟨hpp,x,y,hxy,hp⟩ := hpstar
      have hy : Good (WW J w*n+B) := by
        rw [← hWe,← hbe,← Nat.cast_mul,← Nat.cast_add]
        refine ⟨by exact_mod_cast hpp.pos,by change (Int.toNat ((W*n+b:ℕ):ℤ)).Prime; simpa only [Int.toNat_natCast] using hpp,x,y,by linarith,0,?_⟩
        simp [hxy]
      have hwin : (L:ℝ)/3 < n ∧ (n:ℝ)<2*L/3 := by
        constructor
        · rw [div_lt_iff₀ (by norm_num)]; exact_mod_cast (by omega : L<n*3)
        · rw [lt_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : n*3<2*L)
      rw [show g n = a by simp [g,hn],fW,if_pos ⟨hwin.1,hwin.2,hy⟩]
      exact dms_amplitude_bound rfl hr.le hC rfl hlw hlogNL hv hrv
    · simpa [g,hn] using fW_nonneg (WW J w) B hWz L n
  have hgW n : g n ≤ fW (WW J w) B L n :=
    (by simpa using mul_le_mul_of_nonneg_left hC (hg n) : g n ≤ g n*C).trans (hdom n)
  have hft (h : ℕ → ℝ) (ξ : ZMod p) :
      normalizedDFT (fun x : ZMod p => (h x.val:ℂ)) ξ = fhat p h ξ.val := by
    rw [fhat_eq_normalizedDFT,ZMod.natCast_zmod_val]
  have hF : ∑ i, ‖normalizedDFT (fun x => (f x:ℂ)) i‖^((5:ℝ)/2) ≤ max K 1 := by
    simp only [f,hft]
    rw [sum_zmod_val (fun i => ‖fhat p g i‖^((5:ℝ)/2))]
    exact (HK J w hJ hw B (by omega) hBW' ham L p hL0 hLp.le hpL g hg (fun n _ => hgW n)).trans (le_max_left _ _)
  have hν ξ : ‖normalizedDFT (fun x => (ν x:ℂ)) ξ - (if ξ=0 then 1 else 0)‖ ≤ τ := by
    rw [show normalizedDFT (fun x => (ν x:ℂ)) ξ = _ from hft _ ξ]
    have hh := HU J w hJ hw B (by omega) hBW' ham p (by omega) ξ.val ξ.val_lt
    simp only [ZMod.val_eq_zero] at hh
    refine hh.trans ?_
    have h1 := hw₀ w hw0
    have h2 := hp₁ p (by dsimp [T] at hL; omega)
    rw [le_div_iff₀ (by positivity)] at h1 h2
    convert (show U*((w:ℝ)^(-(1/2:ℝ))+(p:ℝ)^(-(1/5:ℝ))) ≤ τ by linarith) using 1 <;> norm_num
  have hfv x : 0 ≤ f x ∧ f x ≤ ν x := by
    refine ⟨hg _,?_⟩
    have h := HC J w hJ hw B (by omega) hBW' ham L p hL0 hLp.le hpL x.val x.val_lt
    have hβ := envelopingBeta_nonneg w (WW J w) B p x.val
    have hh := mul_le_mul_of_nonneg_left (min_le_left (envelopingBeta w (WW J w) B p x.val) (envelopingCap p)) hC₀.le
    have h' := (hdom x.val).trans (h.trans (hh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hβ)))
    exact le_of_mul_le_mul_right (by simpa [mul_comm,C,ν,f] using h') hC0
  have hfsum : ∑ x, f x = S.card*a := by
    unfold f; rw [sum_zmod_val]; dsimp [g]; rw [← sum_filter]
    have heq : (range p).filter (fun n => n ∈ S) = S :=
      filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
    rw [heq]; simp
  have hden : (δ₁*δ*d/4)*(p:ℝ) ≤ ∑ x, f x := by
    rw [hfsum]
    exact dms_sufficient_mass hd hW hlw hlN hδ hδ₁ hpW hcount' (H₀ N (by omega))
  have Hmain := H p (by dsimp [T] at hL; omega) f ν hfv hden hF hν
  have ha3 : a^3 < c*p := by
    have hh := H₁ N (by omega)
    have hea : a^3 = k*Real.log N^(u*3) := by
      rw [show a = (d/Real.log w^u)*Real.log N^u by dsimp [a]; ring, mul_pow,← Real.rpow_mul_natCast hlN.le u 3]; norm_num [k]
    rw [hea]
    have hh2 : Real.log N^(u*3)*(4*W*k) ≤ c*N := (le_div_iff₀ (by positivity)).mp (hh.trans_eq (by ring))
    have hn : (N:ℝ)<2*W*p := by exact_mod_cast hNWp
    exact lt_of_mul_lt_mul_left (a:= (4:ℝ)*W) (by nlinarith [mul_lt_mul_of_pos_left hn hc]) (by positivity)
  obtain ⟨x,y,hne,hx,hy,hz⟩ := dms_nondiagonal S a c ha.le ha3 Hmain
  let z := 2*y-x
  obtain ⟨_,hx₁,hx₂,hx₃,hx₄,hxA⟩ := mem_filter.mp hx
  obtain ⟨_,hy₁,hy₂,hy₃,hy₄,hyA⟩ := mem_filter.mp hy
  obtain ⟨_,hz₁,hz₂,hz₃,hz₄,hzA⟩ := mem_filter.mp hz
  have hxz : x.val+z.val = 2*y.val := dms_no_wrap hLp.le ⟨hx₁,hx₂⟩ ⟨hy₁,hy₂⟩ ⟨hz₁,hz₂⟩ (by simp [z])
  refine ⟨N,W*x.val+b,W*y.val+b,W*z.val+b,by omega,hxA,hyA,hzA,hx₃,hx₄,hy₃,hy₄,hz₃,hz₄,?_,?_⟩
  · intro he
    exact hne (ZMod.val_injective p (Nat.eq_of_mul_eq_mul_left hW (by omega)))
  · have e : W*x.val+b+(W*z.val+b)=2*(W*y.val+b) := by rw [show W*x.val+b+(W*z.val+b)=W*(x.val+z.val)+2*b by ring,hxz]; ring
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ZMod N)) e

/-- The sealed modular output of Section 4, assembled from the three LEAF steps above.
CONDITIONAL ON those leaves. -/
private theorem paper_dense_modular_progressions_input_of_leaves (A : Set ℕ)
    (hA : A ⊆ PStar) (hδ : PosUpperDensityIn A PStar) :
    ∀ X : ℕ, ∃ N a b c : ℕ, X ≤ N ∧
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
      N < 3 * a ∧ 3 * a < 2 * N ∧
      N < 3 * b ∧ 3 * b < 2 * N ∧
      N < 3 * c ∧ 3 * c < 2 * N ∧
      a ≠ b ∧ (a : ZMod N) + c = 2 * b := by
  obtain ⟨δ, hδ0, hδ1, hmid⟩ := leaf_middle_third_density_T13 A hA hδ
  obtain ⟨δ₁, hδ₁, hpig⟩ := leaf_pigeonhole_4_6_T13
  obtain ⟨w₁, hw₁⟩ := hpig A hA δ hδ0 hδ1 hmid
  obtain ⟨w₂, hw₂⟩ := leaf_transference_T13 A hA δ δ₁ hδ0 hδ1 hδ₁
  obtain ⟨w, hw⟩ := exists_nat_ge (max wBig (max w₁ w₂))
  have hwB : wBig ≤ w := le_trans (le_max_left _ _) hw
  have hw1 : w₁ ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw
  have hw2 : w₂ ≤ w := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hw
  obtain ⟨B, hB1, hBW, hBam, hcount⟩ := hw₁ w hwB hw1
  exact hw₂ w hwB hw2 B hB1 hBW hBam hcount

end Teravainen2016_dense_helpers

/-- LEAF. Page 17, the Section 4 dense model and Green Tao transference argument.
CONDITIONAL ON that analytic modular progression output.
This is its modular output before the elementary lifting step. -/
theorem paper_dense_modular_progressions_input (A : Set ℕ)
    (hA : A ⊆ PStar) (hδ : PosUpperDensityIn A PStar) :
    ∀ X : ℕ, ∃ N a b c : ℕ, X ≤ N ∧
      a ∈ A ∧ b ∈ A ∧ c ∈ A ∧
      N < 3 * a ∧ 3 * a < 2 * N ∧
      N < 3 * b ∧ 3 * b < 2 * N ∧
      N < 3 * c ∧ 3 * c < 2 * N ∧
      a ≠ b ∧ (a : ZMod N) + c = 2 * b :=
  paper_dense_modular_progressions_input_of_leaves A hA hδ

/-
Private helper block copied from LeanLab.Teravainen2016.DyadicApproxSplit
(local lab branch state 2026-12-16; only leaf_lower_bound_11_1 is sorry there).
The Vinogradov cutoff and its elementary Fourier estimates are sorry-free; the
last theorem reduces paper_dyadic_approximation_input to display (11.1) inline.
-/
section Teravainen2016_dyadic_helpers

open Finset Complex MeasureTheory
open scoped Classical FourierTransform

private lemma dya_ind1_apply (x : ℝ) :
    (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) = (Set.Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (1 : ℝ)) x := by
  rw [Set.indicator_apply]
  congr 1
  simp only [Set.mem_Icc, abs_le]

private lemma dya_ind1_nonneg (x : ℝ) : 0 ≤ (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) := by
  split <;> norm_num

private lemma dya_ind1_support {x : ℝ} (h : (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) ≠ 0) : |x| ≤ 1 / 2 := by
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

private lemma dya_ind1_integrable :
    Integrable (fun x : ℝ => (if |x| ≤ 1 / 2 then (1 : ℝ) else 0)) volume := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 2 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact dya_ind1_apply x
  rw [hfun]
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (by rw [Real.volume_Icc]; simp)

private lemma dya_ind1_integral : ∫ x : ℝ, (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) = 1 := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 2 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 2)) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact dya_ind1_apply x
  rw [hfun, integral_indicator_const (1 : ℝ) measurableSet_Icc, measureReal_def, Real.volume_Icc]
  norm_num

private lemma dya_ind2_apply (x : ℝ) :
    (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) = (Set.Icc (-(1 / 4)) (1 / 4)).indicator (fun _ => (1 : ℝ)) x := by
  rw [Set.indicator_apply]
  congr 1
  simp only [Set.mem_Icc, abs_le]

private lemma dya_ind2_nonneg (x : ℝ) : 0 ≤ (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) := by
  split <;> norm_num

private lemma dya_ind2_le_one (x : ℝ) : (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) ≤ 1 := by
  split <;> norm_num

private lemma dya_ind2_support {x : ℝ} (h : (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) ≠ 0) : |x| ≤ 1 / 4 := by
  by_contra hc
  rw [if_neg hc] at h
  exact h rfl

private lemma dya_ind2_integrable :
    Integrable (fun x : ℝ => (if |x| ≤ 1 / 4 then (1 : ℝ) else 0)) volume := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 4 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 4)) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact dya_ind2_apply x
  rw [hfun]
  refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
  exact integrableOn_const (by rw [Real.volume_Icc]; simp)

private lemma dya_ind2_integral : ∫ x : ℝ, (if |x| ≤ 1 / 4 then (1 : ℝ) else 0) = 1 / 2 := by
  have hfun : (fun x : ℝ => (if |x| ≤ 1 / 4 then (1 : ℝ) else 0))
      = (Set.Icc (-(1 / 4)) (1 / 4)).indicator (fun _ => (1 : ℝ)) := by
    funext x; exact dya_ind2_apply x
  rw [hfun, integral_indicator_const (1 : ℝ) measurableSet_Icc, measureReal_def, Real.volume_Icc]
  norm_num

/-! ### Fourier transform of an interval indicator -/

private lemma dya_exp_neg_two_pi_mul_I (u : ℝ) :
    Complex.exp (((-(2 * Real.pi * u)) : ℝ) * Complex.I) =
      (Real.cos (2 * Real.pi * u) : ℂ) - (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  ring

private lemma dya_exp_two_pi_mul_I (u : ℝ) :
    Complex.exp (((2 * Real.pi * u) : ℝ) * Complex.I) =
      (Real.cos (2 * Real.pi * u) : ℂ) + (Real.sin (2 * Real.pi * u) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma dya_cosine_pair (a y : ℝ) (ha : 0 < a) (hy : y ≠ 0) :
    ((Real.cos (2 * Real.pi * (a * y)) : ℂ) - (Real.sin (2 * Real.pi * (a * y)) : ℂ) * Complex.I
        - ((Real.cos (2 * Real.pi * (a * y)) : ℂ)
            + (Real.sin (2 * Real.pi * (a * y)) : ℂ) * Complex.I))
      / (((-(2 * Real.pi * y)) : ℝ) * Complex.I)
      = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero h2 hpi
  have h2pia : (2 * Real.pi * a : ℝ) ≠ 0 := mul_ne_zero h2pi (ne_of_gt ha)
  have hay : (2 * Real.pi * a * y : ℝ) ≠ 0 := mul_ne_zero h2pia hy
  have hpiy : (2 * Real.pi * y : ℝ) ≠ 0 := mul_ne_zero h2pi hy
  have harg : (2 * Real.pi * (a * y) : ℝ) = 2 * Real.pi * a * y := by ring
  have hs : Real.sin (2 * Real.pi * (a * y))
      = Real.sinc (2 * Real.pi * a * y) * (2 * Real.pi * (a * y)) := by
    rw [harg, Real.sinc_of_ne_zero hay]; field_simp
  have key : ((Real.sin (2 * Real.pi * (a * y)) : ℝ) : ℂ)
      = (Real.sinc (2 * Real.pi * a * y) : ℂ) * ((2 * Real.pi * (a * y) : ℝ) : ℂ) := by
    rw [hs]; push_cast; ring
  have hden : (((-(2 * Real.pi * y)) : ℝ) : ℂ) * Complex.I
      = -(↑(2 * Real.pi * y) * Complex.I) := by push_cast; ring
  rw [key, hden]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hq : ((2 * Real.pi * y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpiy
  have harg' : (((2 * Real.pi * (a * y)) : ℝ) : ℂ) = ((2 * Real.pi * a * y : ℝ) : ℂ) := by
    rw [harg]
  have hsplit : (((2 * Real.pi * a * y) : ℝ) : ℂ)
      = ((2 * Real.pi * y : ℝ) : ℂ) * ((a : ℝ) : ℂ) := by push_cast; ring
  rw [harg', hsplit]
  push_cast
  have hyc : ((y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp
  ring

private lemma dya_integral_cexp_interval (a : ℝ) (ha : 0 < a) (y : ℝ) :
    ∫ v in (-a : ℝ)..a, Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)
      = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, smul_eq_mul, mul_one]
    rw [intervalIntegral.integral_const, Real.sinc_zero, Complex.real_smul]
    push_cast
    ring
  · have h2 : (2 * Real.pi * y : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hy
    have h : ((-(2 * Real.pi * y)) : ℝ) ≠ 0 := by
      simpa [neg_eq_zero] using h2
    have hc : (((-(2 * Real.pi * y)) : ℝ) * Complex.I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have hcongr : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)
        = Complex.exp ((((-(2 * Real.pi * y)) : ℝ) * Complex.I) * ↑v) := by
      intro v; congr 1; push_cast; ring
    simp only [hcongr]
    rw [integral_exp_mul_complex (a := (-a : ℝ)) (b := a) hc]
    rw [show (((-(2 * Real.pi * y)) : ℝ) * Complex.I) * ((a : ℝ) : ℂ)
        = (((-(2 * Real.pi * (a * y))) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [show (((-(2 * Real.pi * y)) : ℝ) * Complex.I) * (((-a : ℝ)) : ℂ)
        = (((2 * Real.pi * (a * y))) : ℝ) * Complex.I by push_cast; ring]
    rw [dya_exp_neg_two_pi_mul_I (a * y), dya_exp_two_pi_mul_I (a * y)]
    exact dya_cosine_pair a y ha hy

private lemma dya_fourier_indicator_Icc (a : ℝ) (ha : 0 < a) (y : ℝ) :
    𝓕 (fun x : ℝ => ((if |x| ≤ a then (1 : ℝ) else 0) : ℂ)) y
      = ((2 * a * Real.sinc (2 * Real.pi * a * y) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ v : ℝ, Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)
      • ((if |v| ≤ a then (1 : ℝ) else 0) : ℂ)
      = (Set.Icc (-a) a).indicator
          (fun v => Complex.exp (↑(-2 * Real.pi * v * y) * Complex.I)) v := by
    intro v
    by_cases hv : |v| ≤ a
    · have hv' : v ∈ Set.Icc (-a) a := by
        rw [Set.mem_Icc]; exact abs_le.mp hv
      rw [if_pos hv, Set.indicator_of_mem hv']
      simp
    · have hv' : v ∉ Set.Icc (-a) a := by
        rw [Set.mem_Icc]; exact fun h => hv (abs_le.mpr h)
      rw [if_neg hv, Set.indicator_of_notMem hv']
      simp
  simp only [hpt]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : (-a : ℝ) ≤ a)]
  exact dya_integral_cexp_interval a ha y

/-! ### Real B-splines and their Fourier transforms -/

private lemma dya_conv_real_coe (f g : ℝ → ℝ) (x : ℝ) :
    ((MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x : ℝ) : ℂ)
      = MeasureTheory.convolution (fun t => ((f t : ℝ) : ℂ)) (fun t => ((g t : ℝ) : ℂ))
          (ContinuousLinearMap.mul ℂ ℂ) volume x := by
  simp only [MeasureTheory.convolution]
  have h := integral_ofReal (𝕜 := ℂ) (μ := volume)
    (f := fun t => ((ContinuousLinearMap.mul ℝ ℝ) (f t)) (g (x - t)))
  refine h.symm.trans ?_
  congr 1 with t
  rw [ContinuousLinearMap.mul_apply', ContinuousLinearMap.mul_apply']
  push_cast
  rfl

private lemma dya_spline_data :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ n, Integrable (u n) volume) ∧
      (∀ n, (∫ x, u n x) = 1) ∧
      (∀ n x, 0 ≤ u n x) ∧
      (∀ n x, u n x ≠ 0 → |x| ≤ ((n : ℝ) + 1) / 2) ∧
      (∀ n y, 𝓕 (fun x => Complex.ofReal (u n x)) y = (Real.sinc (Real.pi * y) : ℂ) ^ (n + 1)) := by
  classical
  let J : ℝ → ℝ := fun x => if |x| ≤ 1 / 2 then (1 : ℝ) else 0
  let u : ℕ → ℝ → ℝ := fun n =>
    Nat.rec J (fun _ prev => MeasureTheory.convolution prev J (ContinuousLinearMap.mul ℝ ℝ) volume) n
  have h0 : u 0 = J := rfl
  have hstep : ∀ k : ℕ, u (k + 1)
      = MeasureTheory.convolution (u k) J (ContinuousLinearMap.mul ℝ ℝ) volume := fun k => rfl
  have hJ : Integrable J volume := dya_ind1_integrable
  have hInt : ∀ n, Integrable (u n) volume := by
    intro n
    induction n with
    | zero => rw [h0]; exact hJ
    | succ k ih => rw [hstep]; exact ih.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hJ
  have hIJ : ∀ n, (∫ x, u n x) = 1 := by
    intro n
    induction n with
    | zero => rw [h0]; exact dya_ind1_integral
    | succ k ih =>
      rw [hstep, MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
        (f := u k) (g := J) (μ := volume) (ν := volume) (hInt k) hJ]
      have hJint : (∫ x, J x) = 1 := dya_ind1_integral
      rw [ih, hJint]
      norm_num
  refine ⟨u, hInt, hIJ, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero => intro x; rw [h0]; exact dya_ind1_nonneg x
    | succ k ih =>
      intro x
      rw [hstep]
      exact integral_nonneg (fun t => mul_nonneg (ih t) (dya_ind1_nonneg (x - t)))
  · intro n
    induction n with
    | zero =>
      intro x hx
      rw [h0] at hx
      have h := dya_ind1_support hx
      push_cast
      linarith
    | succ k ih =>
      intro x hx
      rw [hstep] at hx
      have hne : ∃ t, u k t * J (x - t) ≠ 0 := by
        by_contra hc
        push Not at hc
        refine hx ?_
        show (∫ t, ((ContinuousLinearMap.mul ℝ ℝ) (u k t)) (J (x - t))) = 0
        have hzero : (fun t => ((ContinuousLinearMap.mul ℝ ℝ) (u k t)) (J (x - t)))
            = fun _ => (0 : ℝ) := by
          funext t
          rw [ContinuousLinearMap.mul_apply']
          exact hc t
        rw [hzero]; simp
      obtain ⟨t, ht⟩ := hne
      have h1 : u k t ≠ 0 := fun hz => ht (by rw [hz, zero_mul])
      have h2 : J (x - t) ≠ 0 := fun hz => ht (by rw [hz, mul_zero])
      have hk := ih t h1
      have hj := dya_ind1_support h2
      have h3 : |x| ≤ |t| + |x - t| := by
        calc |x| = |t + (x - t)| := by ring_nf
          _ ≤ |t| + |x - t| := abs_add_le _ _
      push_cast at hk ⊢
      linarith
  · intro n
    induction n with
    | zero =>
      intro y
      have h1 : (fun x => Complex.ofReal (u 0 x))
          = fun x => ((if |x| ≤ 1 / 2 then (1 : ℝ) else 0) : ℂ) := by
        funext x
        have hux : u 0 x = (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) := by rw [h0]
        rw [hux]
        by_cases hx : |x| ≤ 1 / 2
        · rw [if_pos hx, if_pos hx, Complex.ofReal_one]
        · rw [if_neg hx, if_neg hx, Complex.ofReal_zero]
      rw [h1, dya_fourier_indicator_Icc (1 / 2) (by norm_num)]
      have harg : (2 * (1 / 2 : ℝ) * Real.sinc (2 * Real.pi * (1 / 2) * y) : ℝ)
          = Real.sinc (Real.pi * y) := by
        norm_num
        congr 1
        ring
      rw [harg, pow_one]
    | succ k ih =>
      intro y
      have hcoe : (fun x => ((u (k + 1) x : ℝ) : ℂ))
          = MeasureTheory.convolution (fun t => Complex.ofReal (u k t))
              (fun t => Complex.ofReal (J t)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
        rw [hstep]
        funext x
        exact dya_conv_real_coe (u k) J x
      have hJc : (fun t => Complex.ofReal (J t))
          = fun x => ((if |x| ≤ 1 / 2 then (1 : ℝ) else 0) : ℂ) := by
        funext x
        have hJx : J x = (if |x| ≤ 1 / 2 then (1 : ℝ) else 0) := rfl
        rw [hJx]
        by_cases hx : |x| ≤ 1 / 2
        · rw [if_pos hx, if_pos hx, Complex.ofReal_one]
        · rw [if_neg hx, if_neg hx, Complex.ofReal_zero]
      rw [hcoe, Real.fourier_mul_convolution_eq (f₁ := fun t => Complex.ofReal (u k t))
        (f₂ := fun t => Complex.ofReal (J t)) (hInt k).ofReal (hJ.ofReal) y, ih y,
        hJc, dya_fourier_indicator_Icc (1 / 2) (by norm_num)]
      have harg : (2 * (1 / 2 : ℝ) * Real.sinc (2 * Real.pi * (1 / 2) * y) : ℝ)
          = Real.sinc (Real.pi * y) := by
        norm_num
        congr 1
        ring
      rw [harg, ← pow_succ]

/-! ### The flat bump and its Fourier transform -/

private lemma dya_fourier_spline_scaled (u : ℝ → ℝ) (d : ℕ) (hd : 0 < d) (y : ℝ) :
    𝓕 (fun x : ℝ => Complex.ofReal ((2 * d : ℝ) * u (2 * d * x))) y
      = 𝓕 (fun x : ℝ => Complex.ofReal (u x)) (y / (2 * d)) := by
  have hc : (0 : ℝ) < 2 * d := by positivity
  have hdne : ((2 * d : ℝ)) ≠ 0 := ne_of_gt hc
  have hreal : ∀ (r : ℝ) (z : ℂ), r • z = (r : ℂ) * z := fun r z => rfl
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have hpt : ∀ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
        • Complex.ofReal ((2 * d : ℝ) * u (2 * d * x))
      = ((2 * d : ℝ) : ℂ) * (Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
          * Complex.ofReal (u (2 * d * x))) := by
    intro x
    rw [smul_eq_mul]
    push_cast
    ring
  simp only [hpt, integral_const_mul]
  have hsub : (∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
        * Complex.ofReal (u (2 * d * x)))
      = ((2 * d : ℝ)⁻¹ : ℂ) * ∫ v : ℝ,
          Complex.exp (↑(-2 * Real.pi * v * (y / (2 * d))) * Complex.I) * Complex.ofReal (u v) := by
    have key : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I)
          * Complex.ofReal (u (2 * d * x)))
        = fun x : ℝ => (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * (s / (2 * d)) * y) * Complex.I)
            * Complex.ofReal (u s)) (2 * d * x) := by
      funext x
      have h1 : (2 * d * x / (2 * d) : ℝ) = x := by field_simp
      simp only [h1]
    rw [key]
    refine (MeasureTheory.Measure.integral_comp_mul_left
      (g := fun s : ℝ => Complex.exp (↑(-2 * Real.pi * (s / (2 * d)) * y) * Complex.I)
        * Complex.ofReal (u s)) (a := 2 * d)).trans ?_
    rw [abs_of_pos (inv_pos.mpr hc), hreal, Complex.ofReal_inv]
    congr 1
    apply integral_congr_ae
    filter_upwards with v
    have harg : (-2 * Real.pi * (v / (2 * d)) * y) = (-2 * Real.pi * v * (y / (2 * d))) := by
      ring
    rw [harg]
  rw [hsub]
  rw [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hdne), one_mul]
  apply integral_congr_ae
  filter_upwards with v
  rw [smul_eq_mul]

/-! ### A unit kernel supported in a quarter interval -/

private lemma dya_scaled_spline_data (u : ℕ → ℝ → ℝ)
    (hInt : ∀ n, Integrable (u n) volume) (hIJ : ∀ n, (∫ x, u n x) = 1)
    (hnonneg : ∀ n x, 0 ≤ u n x)
    (hsupp : ∀ n x, u n x ≠ 0 → |x| ≤ ((n : ℝ) + 1) / 2)
    (hF : ∀ n y, 𝓕 (fun x => Complex.ofReal (u n x)) y =
      (Real.sinc (Real.pi * y) : ℂ) ^ (n + 1)) (n : ℕ) :
    ∃ κ : ℝ → ℝ, Integrable κ volume ∧ (∫ x, κ x) = 1 ∧
      (∀ x, 0 ≤ κ x) ∧ (∀ x, κ x ≠ 0 → |x| ≤ 1 / 4) ∧
      (∀ y, 𝓕 (fun x => Complex.ofReal (κ x)) y =
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hD : (0 : ℝ) < 2 * (n + 1) := by positivity
  refine ⟨fun x => (2 * (n + 1) : ℝ) * u n ((2 * (n + 1) : ℝ) * x), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hInt n).comp_mul_left' hD.ne').const_mul _
  · rw [integral_const_mul, MeasureTheory.Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hD), hIJ n]
    simp only [smul_eq_mul, mul_one]
    field_simp
  · intro x
    exact mul_nonneg hD.le (hnonneg n _)
  · intro x hx
    have hu : u n ((2 * (n + 1) : ℝ) * x) ≠ 0 := by
      intro h
      apply hx
      dsimp
      rw [h, mul_zero]
    have hb := hsupp n _ hu
    calc
      |x| = |(2 * (n + 1) : ℝ) * x| / (2 * (n + 1) : ℝ) := by
        rw [abs_mul, abs_of_pos hD]
        field_simp
      _ ≤ (((n : ℝ) + 1) / 2) / (2 * (n + 1) : ℝ) :=
        div_le_div_of_nonneg_right hb hD.le
      _ = 1 / 4 := by field_simp; ring
  · intro y
    have hf := dya_fourier_spline_scaled (u n) (n + 1) (Nat.succ_pos n) y
    simp only [Nat.cast_add, Nat.cast_one] at hf
    change 𝓕 (fun x => Complex.ofReal ((2 * (n + 1 : ℝ)) * u n ((2 * (n + 1 : ℝ)) * x))) y = _
    rw [hf, hF n]
    congr 2
    ring

/-! ### The flat bump and its exact Fourier transform -/

private lemma dya_convolution_ind2_apply (κ : ℝ → ℝ) (x : ℝ) :
    MeasureTheory.convolution κ (fun x => if |x| ≤ 1 / 4 then (1 : ℝ) else 0)
        (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∫ t in (x - 1 / 4)..(x + 1 / 4), κ t := by
  have hpt : ∀ t : ℝ, κ t * (if |x - t| ≤ 1 / 4 then (1 : ℝ) else 0) =
      (Set.Icc (x - 1 / 4) (x + 1 / 4)).indicator κ t := by
    intro t
    by_cases ht : |x - t| ≤ 1 / 4
    · have ht' : t ∈ Set.Icc (x - 1 / 4) (x + 1 / 4) := by
        rw [Set.mem_Icc]
        have h := abs_le.mp ht
        constructor <;> linarith
      rw [if_pos ht, Set.indicator_of_mem ht', mul_one]
    · have ht' : t ∉ Set.Icc (x - 1 / 4) (x + 1 / 4) := by
        intro h
        apply ht
        rw [abs_le]
        rw [Set.mem_Icc] at h
        constructor <;> linarith
      rw [if_neg ht, Set.indicator_of_notMem ht', mul_zero]
  change (∫ t, κ t * (if |x - t| ≤ 1 / 4 then (1 : ℝ) else 0)) = _
  simp only [hpt]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : x - 1 / 4 ≤ x + 1 / 4)]

private lemma dya_convolution_ind2_continuous (κ : ℝ → ℝ) (hκ : Integrable κ volume) :
    Continuous (MeasureTheory.convolution κ (fun x => if |x| ≤ 1 / 4 then (1 : ℝ) else 0)
      (ContinuousLinearMap.mul ℝ ℝ) volume) := by
  have hprimitive := hκ.continuous_primitive (μ := volume) 0
  have hc : Continuous (fun x : ℝ => (∫ t in (0 : ℝ)..(x + 1 / 4), κ t) -
      ∫ t in (0 : ℝ)..(x - 1 / 4), κ t) :=
    (hprimitive.comp (continuous_id.add continuous_const)).sub
      (hprimitive.comp (continuous_id.sub continuous_const))
  apply hc.congr
  intro x
  rw [intervalIntegral.integral_interval_sub_left hκ.intervalIntegrable hκ.intervalIntegrable]
  exact (dya_convolution_ind2_apply κ x).symm

private lemma dya_bump_data (n : ℕ) :
    ∃ W : ℝ → ℝ, Continuous W ∧ Integrable W volume ∧ (∫ x, W x) = 1 / 2 ∧
      (∀ x, 0 ≤ W x) ∧ (∀ x, W x ≤ 1) ∧
      (∀ x, W x ≠ 0 → |x| ≤ 1 / 2) ∧
      (∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
        ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
          (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1)) := by
  obtain ⟨u, hInt, hIJ, hnonneg, hsupp, hF⟩ := dya_spline_data
  obtain ⟨κ, hκInt, hκint, hκnonneg, hκsupp, hκF⟩ :=
    dya_scaled_spline_data u hInt hIJ hnonneg hsupp hF n
  let J : ℝ → ℝ := fun x => if |x| ≤ 1 / 4 then 1 else 0
  let W : ℝ → ℝ := MeasureTheory.convolution κ J (ContinuousLinearMap.mul ℝ ℝ) volume
  have hJint : Integrable J volume := dya_ind2_integrable
  have hJ0 : ∀ x, 0 ≤ J x := dya_ind2_nonneg
  have hJ1 : ∀ x, J x ≤ 1 := dya_ind2_le_one
  have hJsupp : ∀ x, J x ≠ 0 → |x| ≤ 1 / 4 := fun x => dya_ind2_support
  refine ⟨W, ?_, hκInt.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hJint,
    ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [W, J]
    exact dya_convolution_ind2_continuous κ hκInt
  · dsimp [W]
    rw [MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
      (f := κ) (g := J) (μ := volume) (ν := volume) hκInt hJint]
    rw [hκint]
    change 1 * (∫ x, J x) = 1 / 2
    rw [show (∫ x, J x) = 1 / 2 from dya_ind2_integral]
    norm_num
  · intro x
    dsimp [W]
    exact integral_nonneg (fun t => mul_nonneg (hκnonneg t) (hJ0 (x - t)))
  · intro x
    dsimp [W]
    change (∫ t, κ t * J (x - t)) ≤ 1
    calc
      (∫ t, κ t * J (x - t)) ≤ ∫ t, κ t := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall (fun t => mul_nonneg (hκnonneg t) (hJ0 (x - t)))
        · exact hκInt
        · exact Filter.Eventually.of_forall (fun t => mul_le_of_le_one_right (hκnonneg t) (hJ1 (x - t)))
      _ = 1 := hκint
  · intro x hx
    dsimp [W] at hx
    change (∫ t, κ t * J (x - t)) ≠ 0 at hx
    have hex : ∃ t, κ t * J (x - t) ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hx
      have hzero : (fun t => κ t * J (x - t)) = fun _ => (0 : ℝ) := by
        funext t
        exact hc t
      rw [hzero]
      exact integral_zero ℝ ℝ
    obtain ⟨t, ht⟩ := hex
    have hκ : κ t ≠ 0 := fun hz => ht (by rw [hz, zero_mul])
    have hJ : J (x - t) ≠ 0 := fun hz => ht (by rw [hz, mul_zero])
    have h1 := hκsupp t hκ
    have h2 := hJsupp (x - t) hJ
    calc
      |x| = |t + (x - t)| := by ring_nf
      _ ≤ |t| + |x - t| := abs_add_le _ _
      _ ≤ 1 / 2 := by linarith
  · intro y
    have hcoe : (fun x => Complex.ofReal (W x)) =
        MeasureTheory.convolution (fun t => Complex.ofReal (κ t))
          (fun t => Complex.ofReal (J t)) (ContinuousLinearMap.mul ℂ ℂ) volume := by
      funext x
      exact dya_conv_real_coe κ J x
    rw [hcoe, Real.fourier_mul_convolution_eq (f₁ := fun t => Complex.ofReal (κ t))
      (f₂ := fun t => Complex.ofReal (J t)) hκInt.ofReal hJint.ofReal y, hκF y]
    have hJcoe : (fun t => Complex.ofReal (J t)) =
        fun x => ((if |x| ≤ 1 / 4 then (1 : ℝ) else 0) : ℂ) := by
      funext x
      dsimp [J]
      split_ifs <;> simp
    rw [hJcoe, dya_fourier_indicator_Icc (1 / 4) (by norm_num)]
    have harg : 2 * Real.pi * (1 / 4 : ℝ) * y = Real.pi * y / 2 := by ring
    rw [harg]
    push_cast
    ring

private lemma dya_fourier_comp_div_real (W : ℝ → ℝ) {η : ℝ} (hη : 0 < η) (y : ℝ) :
    𝓕 (fun x : ℝ => Complex.ofReal (W (x / η))) y =
      (η : ℂ) * 𝓕 (fun x : ℝ => Complex.ofReal (W x)) (η * y) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hkey : (fun x : ℝ => Complex.exp (↑(-2 * Real.pi * x * y) * Complex.I) *
        Complex.ofReal (W (x / η))) = fun x : ℝ =>
      (fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * (η * y)) * Complex.I) *
        Complex.ofReal (W s)) (η⁻¹ * x) := by
    funext x
    have hw : η⁻¹ * x = x / η := by field_simp
    rw [hw]
    congr 1
    push_cast
    field_simp [hη.ne']
  rw [hkey]
  refine (MeasureTheory.Measure.integral_comp_mul_left
    (g := fun s : ℝ => Complex.exp (↑(-2 * Real.pi * s * (η * y)) * Complex.I) *
      Complex.ofReal (W s)) (a := η⁻¹)).trans ?_
  rw [inv_inv, abs_of_pos hη, Complex.real_smul]

private lemma dya_abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div]
  apply (div_le_iff₀ (abs_pos.mpr hx)).2
  rw [inv_mul_cancel₀ (abs_ne_zero.mpr hx)]
  exact Real.abs_sin_le_one x

private lemma dya_bump_fourier_norm_le (W : ℝ → ℝ) (n : ℕ)
    (hWF : ∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
      ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1))
    {y : ℝ} (hy : y ≠ 0) :
    ‖𝓕 (fun x => Complex.ofReal (W x)) y‖ ≤
      (2 * (n + 1) : ℝ) ^ (n + 1) / (Real.pi ^ (n + 2) * |y| ^ (n + 2)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hA : Real.pi * y / 2 ≠ 0 := by positivity
  have hB : Real.pi * y / (2 * (n + 1)) ≠ 0 := by positivity
  rw [hWF y, norm_mul, norm_pow]
  calc
    ‖((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ)‖ *
        ‖(Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ)‖ ^ (n + 1) =
        (1 / 2 * |Real.sinc (Real.pi * y / 2)|) *
          |Real.sinc (Real.pi * y / (2 * (n + 1)))| ^ (n + 1) := by
            simp [abs_mul]
    _ ≤ (1 / 2 * |Real.pi * y / 2|⁻¹) *
          |Real.pi * y / (2 * (n + 1))|⁻¹ ^ (n + 1) := by
            gcongr
            · exact dya_abs_sinc_le_inv_abs hA
            · exact dya_abs_sinc_le_inv_abs hB
    _ = (2 * (n + 1) : ℝ) ^ (n + 1) / (Real.pi ^ (n + 2) * |y| ^ (n + 2)) := by
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hn]
      norm_num
      simp only [div_pow, mul_pow]
      field_simp [hy, Real.pi_ne_zero, abs_ne_zero.mpr hy]
      ring

private lemma dya_scaled_fourier_bounds (W : ℝ → ℝ) (n : ℕ)
    (hWInt : Integrable W volume) (hWint : (∫ x, W x) = 1 / 2)
    (hW0 : ∀ x, 0 ≤ W x)
    (hWF : ∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
      ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1))
    {η : ℝ} (hη : 0 < η) {r : ℤ} (hr : r ≠ 0) :
    ‖𝓕 (fun x : ℝ => Complex.ofReal (W (x / η))) (r : ℝ)‖ ≤
        (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
          (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2)) ∧
      ‖𝓕 (fun x : ℝ => Complex.ofReal (W (x / η))) (r : ℝ)‖ ≤ η / 2 := by
  have hrc : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
  have hnorm : ∀ x : ℝ, ‖Complex.ofReal (W x)‖ = W x := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW0 x)]
  constructor
  · rw [dya_fourier_comp_div_real W hη, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη]
    calc
      η * ‖𝓕 (fun x : ℝ => Complex.ofReal (W x)) (η * (r : ℝ))‖ ≤
          η * ((2 * (n + 1) : ℝ) ^ (n + 1) /
            (Real.pi ^ (n + 2) * |η * (r : ℝ)| ^ (n + 2))) := by
              gcongr
              exact dya_bump_fourier_norm_le W n hWF (mul_ne_zero hη.ne' hrc)
      _ = (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
            (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2)) := by
              rw [abs_mul, abs_of_pos hη, mul_pow]
              field_simp [hη.ne', Real.pi_ne_zero, hrc]
              ring
  · rw [dya_fourier_comp_div_real W hη, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hη]
    calc
      η * ‖𝓕 (fun x : ℝ => Complex.ofReal (W x)) (η * (r : ℝ))‖ ≤
          η * ∫ x : ℝ, ‖Complex.ofReal (W x)‖ := by
            gcongr
            exact Real.norm_fourier_le_integral_norm _ _
      _ = η * (1 / 2) := by simp_rw [hnorm]; rw [hWint]
      _ = η / 2 := by ring

private lemma dya_fourier_unit_apply (m : ℤ) (t : ℝ) :
    fourier m (t : UnitAddCircle) = exp (2 * Real.pi * I * m * t) := by
  rw [fourier_coe_apply]
  norm_num

private lemma dya_cutoff_except_tail (W : ℝ → ℝ) (n : ℕ)
    (hWcont : Continuous W) (hWInt : Integrable W volume)
    (hWint : (∫ x, W x) = 1 / 2) (hW0 : ∀ x, 0 ≤ W x)
    (hWsupp : ∀ x, W x ≠ 0 → |x| ≤ 1 / 2)
    (hWF : ∀ y, 𝓕 (fun x => Complex.ofReal (W x)) y =
      ((1 / 2 * Real.sinc (Real.pi * y / 2) : ℝ) : ℂ) *
        (Real.sinc (Real.pi * y / (2 * (n + 1))) : ℂ) ^ (n + 1))
    {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ c : ℤ → ℂ, c 0 = 0 ∧ Summable (fun r => ‖c r‖) ∧
      (∀ t : ℝ, (W ((t - round t) / η) : ℂ) = ((η / 2 : ℝ) : ℂ) +
        ∑' r : ℤ, c r * exp (2 * Real.pi * I * r * t)) ∧
      (∀ r, ‖c r‖ ≤ η / 2) ∧
      (∀ {r : ℤ}, r ≠ 0 → ‖c r‖ ≤
        (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
          (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2))) := by
  let f : ℝ → ℂ := fun x => Complex.ofReal (W (x / η))
  let c : ℤ → ℂ := fun r => if r = 0 then 0 else 𝓕 f (r : ℝ)
  let K : ℝ := (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
    (Real.pi ^ (n + 2) * η ^ (n + 2))
  have hbase : Summable (fun r : ℤ => 1 / |(r : ℝ)| ^ (n + 2)) := by
    have hb : (1 : ℝ) < ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hs := Real.summable_abs_int_rpow hb
    have heq : (fun r : ℤ => |(r : ℝ)| ^ (-((n + 2 : ℕ) : ℝ))) =
        fun r : ℤ => 1 / |(r : ℝ)| ^ (n + 2) := by
      funext r
      rw [Real.rpow_neg (abs_nonneg _), Real.rpow_natCast, one_div]
    exact heq ▸ hs
  have hpow : Summable (fun r : ℤ => K * (1 / |(r : ℝ)| ^ (n + 2))) :=
    hbase.mul_left K
  have hbound : ∀ {r : ℤ}, r ≠ 0 → ‖𝓕 f (r : ℝ)‖ ≤ K * (1 / |(r : ℝ)| ^ (n + 2)) := by
    intro r hr
    have hrc : (r : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr
    calc
      ‖𝓕 f (r : ℝ)‖ ≤ (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
          (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2)) := by
            simpa [f, norm_norm] using
              (dya_scaled_fourier_bounds W n hWInt hWint hW0 hWF hη hr).1
      _ = K * (1 / |(r : ℝ)| ^ (n + 2)) := by
        dsimp [K]
        field_simp [hη.ne', hrc, Real.pi_ne_zero]
  have hFf : Summable (fun r : ℤ => 𝓕 f (r : ℝ)) := by
    apply hpow.of_norm_bounded_eventually
    filter_upwards [Filter.eventually_cofinite_ne 0] with r hr
    simpa using hbound hr
  have hcnorm : Summable (fun r : ℤ => ‖c r‖) := by
    apply Summable.of_nonneg_of_le (fun r => norm_nonneg (c r)) _ hpow
    intro r
    by_cases hr : r = 0
    · subst r
      simp [c]
    · simpa [c, hr] using hbound hr
  have hcont : Continuous f := by
    exact Complex.continuous_ofReal.comp (hWcont.comp (continuous_id.div_const η))
  have hzero_of_abs : ∀ {x : ℝ}, η / 2 < |x| → f x = 0 := by
    intro x hx
    have hw : W (x / η) = 0 := by
      by_contra hne
      have hb := hWsupp _ hne
      rw [abs_div, abs_of_pos hη] at hb
      have hle := (div_le_iff₀ hη).mp hb
      linarith
    simp [f, hw]
  have hfO : f =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-2 : ℝ) := by
    apply Asymptotics.IsBigO.of_bound'
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
    constructor
    · filter_upwards [Filter.eventually_lt_atBot (-(η / 2))] with x hx
      have hxa : η / 2 < |x| := by
        rw [abs_of_neg (by linarith : x < 0)]
        linarith
      rw [hzero_of_abs hxa]
      simpa using norm_nonneg (|x| ^ (-2 : ℝ))
    · filter_upwards [Filter.eventually_gt_atTop (η / 2)] with x hx
      have hxa : η / 2 < |x| := by
        rw [abs_of_pos (by linarith : 0 < x)]
        exact hx
      rw [hzero_of_abs hxa]
      simpa using norm_nonneg (|x| ^ (-2 : ℝ))
  have hFzero : 𝓕 f 0 = ((η / 2 : ℝ) : ℂ) := by
    rw [dya_fourier_comp_div_real W hη]
    have hWzero : 𝓕 (fun x : ℝ => Complex.ofReal (W x)) 0 = ((1 / 2 : ℝ) : ℂ) := by
      rw [Real.fourier_real_eq_integral_exp_smul]
      simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
      have hcast : (∫ v : ℝ, (W v : ℂ)) = ((∫ v : ℝ, W v : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := volume) (f := W)
      rw [hcast, hWint]
    rw [mul_zero, hWzero]
    push_cast
    ring
  refine ⟨c, by simp [c], hcnorm, ?_, ?_, ?_⟩
  · intro t
    have hleft : ∑' m : ℤ, f (t + m) = f (t - round t) := by
      rw [tsum_eq_single (-round t)]
      · congr 2
        push_cast
        ring
      · intro m hm
        by_contra hne
        have hw : W ((t + (m : ℝ)) / η) ≠ 0 := by
          simpa [f] using hne
        have hb := hWsupp _ hw
        rw [abs_div, abs_of_pos hη] at hb
        have hle := (div_le_iff₀ hη).mp hb
        have hsmall : |t + (m : ℝ)| < 1 / 2 := by linarith
        have hcenter : |t - (round t : ℝ)| ≤ 1 / 2 := abs_sub_round t
        have hdiff : ((m + round t : ℤ) : ℝ) =
            (t + (m : ℝ)) - (t - (round t : ℝ)) := by
          push_cast
          ring
        have hlt : |((m + round t : ℤ) : ℝ)| < 1 := by
          rw [hdiff]
          calc
            |(t + (m : ℝ)) - (t - (round t : ℝ))| ≤
                |t + (m : ℝ)| + |t - (round t : ℝ)| := by
              rw [sub_eq_add_neg]
              calc
                |(t + (m : ℝ)) + -(t - (round t : ℝ))| ≤
                    |t + (m : ℝ)| + |-(t - (round t : ℝ))| := abs_add_le _ _
                _ = |t + (m : ℝ)| + |t - (round t : ℝ)| := by rw [abs_neg]
            _ < 1 := by linarith
        have hz : m + round t = 0 := by
          have hzabs : |m + round t| < 1 := by exact_mod_cast hlt
          have hzrange := abs_lt.mp hzabs
          omega
        exact hm (by omega)
    have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
      hcont (by norm_num : (1 : ℝ) < 2) hfO hFf t
    calc
      (W ((t - round t) / η) : ℂ) = f (t - round t) := rfl
      _ = ∑' m : ℤ, f (t + m) := hleft.symm
      _ = ∑' m : ℤ, 𝓕 f m * fourier m (t : UnitAddCircle) := hpois
      _ = 𝓕 f 0 + ∑' m : ℤ, c m * exp (2 * Real.pi * I * m * t) := by
        have hfour : Summable (fun m : ℤ => 𝓕 f m * fourier m (t : UnitAddCircle)) := by
          apply hpow.of_norm_bounded_eventually
          filter_upwards [Filter.eventually_cofinite_ne 0] with m hm
          rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
          simpa using hbound hm
        rw [hfour.tsum_eq_add_tsum_ite 0]
        congr 1
        · simp [dya_fourier_unit_apply]
        · apply tsum_congr
          intro m
          by_cases hm : m = 0
          · subst m
            simp [c, dya_fourier_unit_apply]
          · simp [c, hm, dya_fourier_unit_apply]
      _ = ((η / 2 : ℝ) : ℂ) + ∑' m : ℤ, c m * exp (2 * Real.pi * I * m * t) := by
        rw [hFzero]
  · intro r
    by_cases hr : r = 0
    · subst r
      simp [c]
      positivity
    · simpa [c, hr] using (dya_scaled_fourier_bounds W n hWInt hWint hW0 hWF hη hr).2
  · intro r hr
    simpa [c, hr] using (dya_scaled_fourier_bounds W n hWInt hWint hW0 hWF hη hr).1

/-! ### An integer power-series tail -/

private lemma dya_int_rpow_tail_le {p R : ℝ} (hp : 1 < p) (hR : 0 ≤ R) :
    (∑' r : ℤ, if R < |(r : ℝ)| then |(r : ℝ)| ^ (-p) else 0) ≤
      (2 + 2 / (p - 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - p) := by
  let g : ℤ → ℝ := fun r => if R < |(r : ℝ)| then |(r : ℝ)| ^ (-p) else 0
  have hfull : Summable (fun r : ℤ => |(r : ℝ)| ^ (-p)) := Real.summable_abs_int_rpow hp
  have hg : Summable g := by
    apply Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hfull
    · dsimp [g]
      split_ifs <;> positivity
    · dsimp [g]
      split_ifs
      · exact le_rfl
      · positivity
  have hgNat : Summable (fun n : ℕ => g n) := hg.comp_injective Nat.cast_injective
  have hgNeg : Summable (fun n : ℕ => g (-(n + 1))) := by
    apply hg.comp_injective
    intro a b hab
    have hc : (a : ℤ) = b := by linarith
    exact_mod_cast hc
  have hg0 : g 0 = 0 := by simp [g, hR]
  have hneg_sum : (∑' n : ℕ, g (-(n + 1))) = ∑' n : ℕ, g (n + 1) := by
    apply tsum_congr
    intro n
    dsimp [g]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_one, abs_neg]
  have hneg_full : (∑' n : ℕ, g (-(n + 1))) = ∑' n : ℕ, g n := by
    rw [hneg_sum]
    have hg1 : Summable (fun n : ℕ => g (n + 1)) :=
      (hgNat.comp_injective Nat.succ_injective)
    have h := hgNat.tsum_eq_zero_add
    convert h.symm using 1 <;> simp [hg0]
  have hsign : (∑' r : ℤ, g r) = 2 * ∑' n : ℕ, g n := by
    rw [tsum_of_nat_of_neg_add_one hgNat hgNeg, hneg_full]
    ring
  have hg_of_le {n : ℕ} {N : ℕ} (hn : n < N + 1) (hNR : (N : ℝ) ≤ (⌊R⌋₊ : ℝ)) :
      g n = 0 := by
    have hnf : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
    have hnc : (n : ℝ) ≤ N := by exact_mod_cast (Nat.lt_succ_iff.mp hn)
    have hnR : ¬ R < (n : ℝ) := by linarith
    simp [g, hnR]
  have htail (N : ℕ) (hNR : (N : ℝ) ≤ (⌊R⌋₊ : ℝ)) :
      (∑' n : ℕ, g n) = ∑' n : ℕ, g (n + N + 1) := by
    have h := hgNat.sum_add_tsum_nat_add (N + 1)
    have hz : ∑ n ∈ Finset.range (N + 1), g n = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      exact hg_of_le (Finset.mem_range.mp hn) hNR
    rw [hz, zero_add] at h
    exact h.symm
  have hIntegral (N : ℕ) (hN : 0 < N) (hRN : R < (N : ℝ) + 1) :
      (∑' n : ℕ, g (n + N + 1)) ≤ ((N : ℝ)) ^ (1 - p) / (p - 1) := by
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Ici (N : ℝ)) := by
      exact (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith)).mono
        (fun x hx => lt_of_lt_of_le hNr hx)
    have hint : IntegrableOn (fun x : ℝ => x ^ (-p)) (Set.Ioi (N : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) hNr
    have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ t ^ (-p) := by
      intro t ht
      have ht' : (N : ℝ) < t := ht
      exact Real.rpow_nonneg (hNr.trans ht').le _
    calc
      (∑' n : ℕ, g (n + N + 1)) =
          ∑' n : ℕ, ((n + N + 1 : ℕ) : ℝ) ^ (-p) := by
            apply tsum_congr
            intro n
            have hn : R < ((n + N + 1 : ℕ) : ℝ) := by
              have hnn : ((N : ℝ) + 1) ≤ ((n + N + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : N + 1 ≤ n + N + 1)
              exact hRN.trans_le hnn
            let m : ℤ := (n + N + 1 : ℕ)
            have hm : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
            have hRm : R < (m : ℝ) := hn
            change g m = (m : ℝ) ^ (-p)
            dsimp [g]
            rw [abs_of_pos hm, if_pos hRm]
      _ ≤ ∫ x in Set.Ioi (N : ℝ), x ^ (-p) :=
        hanti.tsum_comp_add_le_integral N hint hnonneg
      _ = ((N : ℝ)) ^ (1 - p) / (p - 1) := by
        rw [integral_Ioi_rpow_of_lt (by linarith) hNr]
        have he : -p + 1 = 1 - p := by ring
        rw [he]
        field_simp [show p - 1 ≠ 0 by linarith, show 1 - p ≠ 0 by linarith]
        ring
  change (∑' r : ℤ, g r) ≤ _
  rw [hsign]
  by_cases hR1 : R < 1
  · have hN0 : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR1
    have htail1 : (∑' n : ℕ, g n) = g 0 + ∑' n : ℕ, g (n + 1) := hgNat.tsum_eq_zero_add
    have hg1 : Summable (fun n : ℕ => g (n + 1)) :=
      (hgNat.comp_injective Nat.succ_injective)
    have htail2 : (∑' n : ℕ, g (n + 1)) = g 1 + ∑' n : ℕ, g (n + 2) := by
      have h := hg1.tsum_eq_zero_add
      convert h using 1 <;> simp [add_assoc]
    have hg1le : g 1 ≤ 1 := by
      dsimp [g]
      split_ifs <;> simp
    have hint1 : (∑' n : ℕ, g (n + 2)) ≤ 1 / (p - 1) := by
        have hh := hIntegral 1 (by norm_num) (by norm_num; linarith)
        calc
          (∑' n : ℕ, g (n + 2)) = ∑' n : ℕ, g ((n : ℤ) + (1 : ℕ) + 1) := by
            apply tsum_congr
            intro n
            exact congrArg g (by push_cast; ring)
          _ ≤ 1 / (p - 1) := by simpa using hh
    have hmax : (max 1 (⌊R⌋₊ : ℝ)) = 1 := by rw [hN0]; norm_num
    rw [hmax, Real.one_rpow, mul_one]
    calc
      2 * ∑' n : ℕ, g n = 2 * (0 + (g 1 + ∑' n : ℕ, g (n + 2))) := by
        rw [htail1, htail2, hg0]
      _ ≤ 2 * (0 + (1 + 1 / (p - 1))) := by gcongr
      _ = 2 + 2 / (p - 1) := by ring
  · have hRge : 1 ≤ R := le_of_not_gt hR1
    have hN : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hRge
    have hNR : (⌊R⌋₊ : ℝ) ≤ (⌊R⌋₊ : ℝ) := le_rfl
    have hRN : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
    have hmax : (max 1 (⌊R⌋₊ : ℝ)) = (⌊R⌋₊ : ℝ) := max_eq_right (by exact_mod_cast hN)
    rw [hmax, htail ⌊R⌋₊ hNR]
    have hi := hIntegral ⌊R⌋₊ hN hRN
    calc
      2 * ∑' n : ℕ, g (↑n + ↑⌊R⌋₊ + 1) ≤
          2 * ((⌊R⌋₊ : ℝ) ^ (1 - p) / (p - 1)) :=
        mul_le_mul_of_nonneg_left hi (by norm_num)
      _ ≤ (2 + 2 / (p - 1)) * (⌊R⌋₊ : ℝ) ^ (1 - p) := by
        have hA : 0 ≤ (⌊R⌋₊ : ℝ) ^ (1 - p) := by positivity
        have hq : 0 < p - 1 := by linarith
        rw [show (2 + 2 / (p - 1)) * (⌊R⌋₊ : ℝ) ^ (1 - p) =
          2 * ((⌊R⌋₊ : ℝ) ^ (1 - p) / (p - 1)) + 2 * (⌊R⌋₊ : ℝ) ^ (1 - p) by ring]
        nlinarith [hA]

private lemma dya_integer_tail_bound_of_coefficients {K R : ℝ} {n : ℕ} {c : ℤ → ℂ}
    (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hc : ∀ r : ℤ, r ≠ 0 → ‖c r‖ ≤ K / |(r : ℝ)| ^ (n + 2)) :
    (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤
      K * (2 + 2 / ((n : ℝ) + 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) := by
  let a : ℤ → ℝ := fun r => if R < |(r : ℝ)| then |(r : ℝ)| ^ (-((n : ℝ) + 2)) else 0
  let b : ℤ → ℝ := fun r => if R < |(r : ℝ)| then ‖c r‖ else 0
  have hfull : Summable (fun r : ℤ => |(r : ℝ)| ^ (-((n : ℝ) + 2))) := by
    have hb : (1 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 1 < n + 2)
    exact Real.summable_abs_int_rpow hb
  have hpoint : ∀ r, b r ≤ K * a r := by
    intro r
    dsimp [a, b]
    by_cases hrR : R < |(r : ℝ)|
    · have hr : r ≠ 0 := by
        intro hr
        subst r
        simp at hrR
        linarith
      rw [if_pos hrR, if_pos hrR]
      have h := hc r hr
      calc
        ‖c r‖ ≤ K / |(r : ℝ)| ^ (n + 2) := h
        _ = K * (|(r : ℝ)| ^ ((n : ℝ) + 2))⁻¹ := by
          rw [div_eq_mul_inv]
          congr 2
          rw [← Real.rpow_natCast]
          congr 3
          push_cast
          ring
        _ = K * |(r : ℝ)| ^ (-((n : ℝ) + 2)) := by
          rw [Real.rpow_neg (abs_nonneg _)]
    · rw [if_neg hrR, if_neg hrR]
      positivity
  have ha0 : Summable a := by
    apply Summable.of_nonneg_of_le (fun r => ?_) (fun r => ?_) hfull
    · dsimp [a]
      split_ifs <;> positivity
    · dsimp [a]
      split_ifs
      · exact le_rfl
      · positivity
  have ha : Summable (fun r => K * a r) := ha0.mul_left K
  have hb : Summable b := by
    apply Summable.of_nonneg_of_le (fun r => ?_) hpoint ha
    dsimp [b]
    positivity
  calc
    (∑' r : ℤ, b r) ≤ ∑' r : ℤ, K * a r := hb.tsum_le_tsum hpoint ha
    _ = K * ∑' r : ℤ, a r := tsum_mul_left
    _ ≤ K * ((2 + 2 / (((n : ℝ) + 2) - 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^
        (1 - ((n : ℝ) + 2))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      exact dya_int_rpow_tail_le (by exact_mod_cast (by omega : 1 < n + 2)) hR
    _ = K * (2 + 2 / ((n : ℝ) + 1)) * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) := by
      ring

private lemma dya_large_tail_envelope (C s L η : ℝ) (hC : 2 ≤ C) (hs : 32 ≤ s)
    (hL : L = s ^ C) (hη : η = Real.exp (-s)) :
    let d := Nat.ceil s + 3
    (2 + 2 / (d : ℝ)) / Real.pi * (4 * (d : ℝ) / (Real.pi * L)) ^ d * L / η ≤
      32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s := by
  let d := Nat.ceil s + 3
  let U : ℝ := 2 + 2 / (d : ℝ)
  let q : ℝ := 4 * (d : ℝ) / (Real.pi * L)
  have hs0 : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hLpos : 0 < L := by rw [hL]; positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hLge : s ^ 2 ≤ L := by
    calc
      s ^ 2 = s ^ (2 : ℝ) := (Real.rpow_two s).symm
      _ ≤ s ^ C := Real.rpow_le_rpow_of_exponent_le hs1 hC
      _ = L := hL.symm
  have hdpos : (0 : ℝ) < d := by dsimp [d]; positivity
  have hds : (d : ℝ) ≤ 2 * s := by
    have hc : (Nat.ceil s : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
    dsimp [d]
    push_cast
    linarith
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hU : U ≤ 4 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega)
    have hq : 2 / (d : ℝ) ≤ 2 := by
      apply (div_le_iff₀ hdpos).2
      nlinarith
    dsimp [U]
    linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hb0 : 0 < 8 / (Real.pi * s) := by positivity
  have hb1 : 0 < 4 / s := by positivity
  have hq : q ≤ 8 / (Real.pi * s) := by
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * L)
      (by positivity : 0 < Real.pi * s)).2
    calc
      (4 * (d : ℝ)) * (Real.pi * s) ≤ (8 * s) * (Real.pi * s) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [hds]
      _ = 8 * (Real.pi * s ^ 2) := by ring
      _ ≤ 8 * (Real.pi * L) := by gcongr
  have hb01 : 8 / (Real.pi * s) < 1 := by
    have hb14 : 4 / s < 1 := (div_lt_one hs0).2 (by norm_num; linarith)
    apply lt_of_le_of_lt _ hb14
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * s) hs0).2
    nlinarith [Real.pi_gt_three, hs0]
  have hb_le : 8 / (Real.pi * s) ≤ 4 / s := by
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * s) hs0).2
    nlinarith [Real.pi_gt_three, hs0]
  have h14 : (4 : ℝ) / s ≤ 1 / 4 := by
    apply (div_le_iff₀ hs0).2
    norm_num
    linarith
  have hb1one : (4 : ℝ) / s < 1 := (div_lt_one hs0).2 (by norm_num; linarith)
  have hqL : q * L = 4 * (d : ℝ) / Real.pi := by
    dsimp [q]
    field_simp [hLpos.ne']
  have hqpow : q ^ d * L = q ^ (d - 1) * (q * L) := by
    calc
      q ^ d * L = q ^ (d - 1) * q * L := by
        rw [show d = d - 1 + 1 by omega, pow_succ]
        congr 1
      _ = q ^ (d - 1) * (q * L) := by ring
  have hceil : Nat.ceil s ≤ d - 1 := by dsimp [d]; omega
  have hp0 : (8 / (Real.pi * s)) ^ (d - 1) ≤ (8 / (Real.pi * s)) ^ Nat.ceil s :=
    pow_le_pow_of_le_one hb0.le hb01.le hceil
  have hp1 : (8 / (Real.pi * s)) ^ Nat.ceil s ≤ (4 / s) ^ Nat.ceil s := by gcongr
  have hp2 : (4 / s) ^ Nat.ceil s ≤ (4 / s) ^ s := by
    calc
      (4 / s) ^ Nat.ceil s = (4 / s) ^ ((Nat.ceil s : ℝ)) :=
        (Real.rpow_natCast (4 / s) (Nat.ceil s)).symm
      _ ≤ (4 / s) ^ s := Real.rpow_le_rpow_of_exponent_ge hb1 hb1one.le (Nat.le_ceil s)
  have hp3 : (4 / s) ^ s ≤ (1 / 4 : ℝ) ^ s :=
    Real.rpow_le_rpow hb1.le h14 hs0.le
  have heta : L / η = L * Real.exp s := by
    rw [hη, Real.exp_neg]
    field_simp [Real.exp_ne_zero s]
  change U / Real.pi * q ^ d * L / η ≤ _
  calc
    U / Real.pi * q ^ d * L / η = U / Real.pi * (q ^ (d - 1) * (q * L)) / η := by
      rw [← hqpow]
      ring
    _ = U / Real.pi * q ^ (d - 1) * (4 * (d : ℝ) / Real.pi) / η := by
      rw [hqL]
      ring
    _ ≤ 4 / Real.pi * (8 / (Real.pi * s)) ^ (d - 1) * (8 * s / Real.pi) / η := by
      apply div_le_div_of_nonneg_right _ hηpos.le
      calc
        U / Real.pi * q ^ (d - 1) * (4 * (d : ℝ) / Real.pi) ≤
            U / Real.pi * (8 / (Real.pi * s)) ^ (d - 1) * (8 * s / Real.pi) := by
              have hqpow' : q ^ (d - 1) ≤ (8 / (Real.pi * s)) ^ (d - 1) := by gcongr
              have hd : 4 * (d : ℝ) / Real.pi ≤ 8 * s / Real.pi := by
                apply div_le_div_of_nonneg_right _ Real.pi_pos.le
                nlinarith [hds]
              gcongr
        _ ≤ 4 / Real.pi * (8 / (Real.pi * s)) ^ (d - 1) * (8 * s / Real.pi) := by
              gcongr
    _ = 32 / Real.pi ^ 2 * s * (8 / (Real.pi * s)) ^ (d - 1) / η := by
      field_simp [Real.pi_ne_zero, hηpos.ne']
      ring
    _ ≤ 32 / Real.pi ^ 2 * s * (8 / (Real.pi * s)) ^ Nat.ceil s / η := by gcongr
    _ ≤ 32 / Real.pi ^ 2 * s * (4 / s) ^ Nat.ceil s / η := by gcongr
    _ ≤ 32 / Real.pi ^ 2 * s * (4 / s) ^ s / η := by gcongr
    _ ≤ 32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s / η := by gcongr
    _ = 32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s := by
      rw [hη, Real.exp_neg]
      field_simp [Real.exp_ne_zero s]

private lemma dya_cutoff_tail_simplified {n : ℕ} {η L R : ℝ} {c : ℤ → ℂ}
    (hη : 0 < η) (hL : 0 < L) (hR : 1 ≤ R) (hRL : R = η⁻¹ * L)
    (hc : ∀ r : ℤ, r ≠ 0 → ‖c r‖ ≤
      (η * (2 * (n + 1) : ℝ) ^ (n + 1)) /
        (Real.pi ^ (n + 2) * η ^ (n + 2) * |(r : ℝ)| ^ (n + 2))) :
    (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤
      (2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1) := by
  let K : ℝ := (η * (2 * (n + 1) : ℝ) ^ (n + 1)) / (Real.pi ^ (n + 2) * η ^ (n + 2))
  let U : ℝ := 2 + 2 / (n + 1 : ℝ)
  let q : ℝ := 4 * (n + 1 : ℝ) / (Real.pi * L)
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hN : 0 < ⌊R⌋₊ := Nat.floor_pos.mpr hR
  have hNpos : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hN
  have hNle : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR0.le
  have hRN : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
  have hRtwo : R ≤ 2 * (⌊R⌋₊ : ℝ) := by
    have hN1 : (1 : ℝ) ≤ ⌊R⌋₊ := by exact_mod_cast hN
    nlinarith
  have hpow : (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) ≤
      (2 : ℝ) ^ (n + 1) * R ^ (-((n : ℝ) + 1)) := by
    have hmax : (max 1 (⌊R⌋₊ : ℝ)) = (⌊R⌋₊ : ℝ) :=
      max_eq_right (by exact_mod_cast hN)
    rw [hmax]
    have hexp : 1 - ((n : ℝ) + 2) = -((n : ℝ) + 1) := by ring
    rw [hexp]
    have hanti : (⌊R⌋₊ : ℝ) ^ (-((n : ℝ) + 1)) ≤ (R / 2) ^ (-((n : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
    calc
      (⌊R⌋₊ : ℝ) ^ (-((n : ℝ) + 1)) ≤ (R / 2) ^ (-((n : ℝ) + 1)) := hanti
      _ = (2 : ℝ) ^ (n + 1) * R ^ (-((n : ℝ) + 1)) := by
        rw [Real.div_rpow hR0.le (by norm_num : (0 : ℝ) ≤ 2)]
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [show ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℝ)) by push_cast; ring,
          Real.rpow_natCast, div_eq_mul_inv, inv_inv]
        ring
  have htail := dya_integer_tail_bound_of_coefficients (K := K) (R := R) (n := n)
    (c := c) (by dsimp [K]; positivity) hR0.le (by simpa [K, div_div] using hc)
  calc
    (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤
        K * U * (max 1 (⌊R⌋₊ : ℝ)) ^ (1 - ((n : ℝ) + 2)) := by
          simpa [U] using htail
    _ ≤ K * U * ((2 : ℝ) ^ (n + 1) * R ^ (-((n : ℝ) + 1))) := by
      have hK0 : 0 ≤ K * U := by dsimp [K, U]; positivity
      exact mul_le_mul_of_nonneg_left hpow hK0
    _ = U / Real.pi * q ^ (n + 1) := by
      rw [show -((n : ℝ) + 1) = -(((n + 1 : ℕ) : ℝ)) by push_cast; ring,
        Real.rpow_neg hR0.le, Real.rpow_natCast]
      dsimp [K, U, q]
      rw [hRL]
      simp only [div_pow, mul_pow, inv_pow]
      field_simp [hη.ne', hL.ne', Real.pi_ne_zero]
      have hp : ((2 : ℝ) ^ (n + 1)) ^ 2 = 4 ^ (n + 1) := by
        rw [← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega
      rw [hp]
      ring

private lemma dya_finite_tail_envelope (C s L η S : ℝ) (hC : 2 ≤ C) (hs1 : 1 ≤ s)
    (hsS : s ≤ S) (hS : 32 ≤ S) (hL : L = s ^ C) (hη : η = Real.exp (-s)) :
    let d := Nat.ceil s + 3
    (2 + 2 / (d : ℝ)) / Real.pi * (4 * (d : ℝ) / (Real.pi * L)) ^ d * L / η ≤
      4 / Real.pi * (4 * ((Nat.ceil S : ℝ) + 3) / Real.pi) ^ (Nat.ceil S + 3) *
        S ^ C * Real.exp S := by
  let d := Nat.ceil s + 3
  let D := Nat.ceil S + 3
  let U : ℝ := 2 + 2 / (d : ℝ)
  let q : ℝ := 4 * (d : ℝ) / (Real.pi * L)
  let B : ℝ := 4 * ((Nat.ceil S : ℝ) + 3) / Real.pi
  have hs0 : 0 < s := by linarith
  have hS0 : 0 < S := by linarith
  have hLpos : 0 < L := by rw [hL]; positivity
  have hηpos : 0 < η := by rw [hη]; positivity
  have hLge : 1 ≤ L := by
    rw [hL]
    exact Real.one_le_rpow hs1 (show 0 ≤ C by linarith)
  have hLle : L ≤ S ^ C := by
    rw [hL]
    exact Real.rpow_le_rpow (by linarith) hsS (by linarith)
  have hcs : Nat.ceil s ≤ Nat.ceil S := Nat.ceil_le.2 (hsS.trans (Nat.le_ceil S))
  have hdD : d ≤ D := by dsimp [d, D]; omega
  have hU0 : 0 ≤ U := by dsimp [U]; positivity
  have hU : U ≤ 4 := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by dsimp [d]; omega)
    have hq : 2 / (d : ℝ) ≤ 2 := by
      apply (div_le_iff₀ (by dsimp [d] at hd1 ⊢; positivity)).2
      nlinarith
    dsimp [U]
    linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq : q ≤ 4 * (d : ℝ) / Real.pi := by
    dsimp [q]
    apply (div_le_div_iff₀ (by positivity : 0 < Real.pi * L) Real.pi_pos).2
    have hmul := mul_le_mul_of_nonneg_left hLge
      (show 0 ≤ 4 * (d : ℝ) * Real.pi by positivity)
    nlinarith
  have hbase : 4 * (d : ℝ) / Real.pi ≤ B := by
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    have hdD' : (d : ℝ) ≤ D := by exact_mod_cast hdD
    dsimp [d, D] at hdD' ⊢
    push_cast at hdD' ⊢
    exact mul_le_mul_of_nonneg_left hdD' (by norm_num : (0 : ℝ) ≤ 4)
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hB1 : 1 ≤ B := by
    apply (le_div_iff₀ Real.pi_pos).2
    nlinarith [show (0 : ℝ) ≤ Nat.ceil S from Nat.cast_nonneg _, Real.pi_lt_d2]
  have heta : L / η = L * Real.exp s := by
    rw [hη, Real.exp_neg]
    field_simp [Real.exp_ne_zero s]
  change U / Real.pi * q ^ d * L / η ≤ 4 / Real.pi * B ^ D * S ^ C * Real.exp S
  calc
    U / Real.pi * q ^ d * L / η = U / Real.pi * q ^ d * L * Real.exp s := by
      rw [hη, Real.exp_neg]
      field_simp [Real.exp_ne_zero s]
    _ ≤ 4 / Real.pi * q ^ d * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * (4 * (d : ℝ) / Real.pi) ^ d * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ d * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ D * L * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ D * S ^ C * Real.exp s := by gcongr
    _ ≤ 4 / Real.pi * B ^ D * S ^ C * Real.exp S := by gcongr

/-- LEAF: page 44, the cutoff `χ₀` chosen before display (11.1) as in the cited reference [14],
going back to Vinogradov. For each constant `C ≥ 2` there is `A₀ > 0` such that for every
`0 < η < 1` some `χ₀` satisfies `0 ≤ χ₀ ≤ 1`, `χ₀ (t) = 0` when `‖t‖ > η / 2`,
`χ₀ (t) = η / 2 + ∑_{r ≠ 0} c(r) e(r t)` with `c(r) ≪ η`, and
`∑_{|r| > R} |c(r)| ≪ R⁻¹` for `R = η⁻¹ (log η⁻¹)^C`. Class MEDIUM: a Vinogradov smoothing
with smoothness order of size `log η⁻¹`. -/
private theorem dya_leaf_vinogradov_cutoff_S11 (C : ℝ) (hC : 2 ≤ C) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ η : ℝ, 0 < η → η < 1 →
      ∃ (χ₀ : ℝ → ℝ) (c : ℤ → ℂ),
        (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) ∧
        (∀ t, η / 2 < distInt t → χ₀ t = 0) ∧
        c 0 = 0 ∧ Summable (fun r => ‖c r‖) ∧
        (∀ t, (χ₀ t : ℂ) = ((η / 2 : ℝ) : ℂ) + ∑' r : ℤ, c r * exp (2 * Real.pi * I * r * t)) ∧
        (∀ r, ‖c r‖ ≤ A₀ * η) ∧
        (∑' r : ℤ, (if η⁻¹ * Real.log η⁻¹ ^ C < |(r : ℝ)| then ‖c r‖ else 0)) ≤
          A₀ / (η⁻¹ * Real.log η⁻¹ ^ C) := by
  have hlog₄ : 1 < Real.log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hb : 0 < Real.log 4 - 1 := by linarith
  have hg : Filter.Tendsto (fun s : ℝ => s * ((1 / 4 : ℝ) ^ s) * Real.exp s)
      Filter.atTop (nhds 0) := by
    have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s := (1 : ℝ))
      (b := Real.log 4 - 1) hb
    apply ht.congr'
    filter_upwards with s
    have hbase : ((1 / 4 : ℝ) ^ s) = Real.exp (-Real.log 4 * s) := by
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (1 / 4 : ℝ)),
        show (1 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
    change s ^ (1 : ℝ) * Real.exp (-(Real.log 4 - 1) * s) =
      s * ((1 / 4 : ℝ) ^ s) * Real.exp s
    calc
      s ^ (1 : ℝ) * Real.exp (-(Real.log 4 - 1) * s) =
          s ^ (1 : ℝ) * Real.exp ((-Real.log 4 * s) + s) := by congr 1; ring
      _ = s ^ (1 : ℝ) * (Real.exp (-Real.log 4 * s) * Real.exp s) := by rw [Real.exp_add]
      _ = s * ((1 / 4 : ℝ) ^ s) * Real.exp s := by rw [← hbase]; simp [Real.rpow_one, mul_comm, mul_assoc]
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.1 (hg.eventually (Iio_mem_nhds zero_lt_one))
  let T : ℝ := max 32 S
  let AF : ℝ := 4 / Real.pi * (4 * ((Nat.ceil T : ℝ) + 3) / Real.pi) ^ (Nat.ceil T + 3) *
    T ^ C * Real.exp T
  let A₀ : ℝ := 1000000 + 32 / Real.pi ^ 2 + AF
  have hT32 : 32 ≤ T := le_max_left _ _
  have hTS : S ≤ T := le_max_right _ _
  have hgT : ∀ s : ℝ, T ≤ s → s * ((1 / 4 : ℝ) ^ s) * Real.exp s ≤ 1 := by
    intro s hs
    exact (hS s (hTS.trans hs)).le
  have hA0pos : 0 < A₀ := by dsimp [A₀, AF]; positivity
  have hA100 : (100000 : ℝ) ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 32 / Real.pi ^ 2 + AF by dsimp [AF]; positivity]
  have hAconst : 32 / Real.pi ^ 2 ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 1000000 + AF by dsimp [AF]; positivity]
  have hAAF : AF ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 1000000 + 32 / Real.pi ^ 2 by positivity]
  have hAmillion : (1000000 : ℝ) ≤ A₀ := by
    dsimp [A₀]
    nlinarith [show 0 ≤ 32 / Real.pi ^ 2 + AF by dsimp [AF]; positivity]
  refine ⟨A₀, hA0pos, ?_⟩
  intro η hη hη1
  let s : ℝ := Real.log η⁻¹
  let L : ℝ := s ^ C
  let R : ℝ := η⁻¹ * L
  let n : ℕ := Nat.ceil s + 2
  have hn : (n : ℝ) + 1 = (Nat.ceil s : ℝ) + 3 := by dsimp [n]; push_cast; ring
  have hnNat : (n + 1 : ℕ) = Nat.ceil s + 3 := by dsimp [n]
  have hs0 : 0 < s := by
    dsimp [s]
    exact Real.log_pos ((one_lt_inv₀ hη).2 hη1)
  have hηinv : η⁻¹ = Real.exp s := by
    dsimp [s]
    exact (Real.exp_log (inv_pos.mpr hη)).symm
  have hηe : η = Real.exp (-s) := by
    calc
      η = (η⁻¹)⁻¹ := by rw [inv_inv]
      _ = (Real.exp s)⁻¹ := by rw [hηinv]
      _ = Real.exp (-s) := by rw [Real.exp_neg]
  have hLpos : 0 < L := by dsimp [L]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hηinv1 : 1 < η⁻¹ := (one_lt_inv₀ hη).2 hη1
  obtain ⟨W, hWcont, hWInt, hWint, hW0, hW1, hWsupp, hWF⟩ := dya_bump_data n
  obtain ⟨c, hc0, hcsum, hexp, hcη, hc⟩ := dya_cutoff_except_tail W n hWcont hWInt hWint hW0
    hWsupp hWF hη hη1
  let χ₀ : ℝ → ℝ := fun t => W ((t - round t) / η)
  let K : ℝ := (η * (2 * (n + 1) : ℝ) ^ (n + 1)) / (Real.pi ^ (n + 2) * η ^ (n + 2))
  let U : ℝ := 2 + 2 / (n + 1 : ℝ)
  refine ⟨χ₀, c, ?_, ?_, hc0, hcsum, hexp, ?_, ?_⟩
  · intro t
    exact ⟨hW0 _, hW1 _⟩
  · intro t ht
    have hw : W ((t - round t) / η) = 0 := by
      by_contra hne
      have hb := hWsupp _ hne
      rw [abs_div, abs_of_pos hη] at hb
      have hle := (div_le_iff₀ hη).mp hb
      change η / 2 < |t - (round t : ℝ)| at ht
      linarith
    exact hw
  · intro r
    apply (hcη r).trans
    calc
      η / 2 = (1 / 2 : ℝ) * η := by ring
      _ ≤ A₀ * η := mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ A₀ by linarith [hA100]) hη.le
  · change (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤ A₀ / R
    by_cases hR1 : R < 1
    · have hs1 : s < 1 := by
        by_contra hn
        have hs1' : 1 ≤ s := le_of_not_gt hn
        have hLge : 1 ≤ L := by
          dsimp [L]
          exact Real.one_le_rpow hs1' (by linarith)
        have hRge : 1 ≤ R := by
          change 1 ≤ η⁻¹ * L
          calc
            1 ≤ η⁻¹ := hηinv1.le
            _ = η⁻¹ * 1 := (mul_one _).symm
            _ ≤ η⁻¹ * L := mul_le_mul_of_nonneg_left hLge (inv_pos.mpr hη).le
        exact hn (by linarith)
      have hcs : Nat.ceil s = 1 := by
        rw [Nat.ceil_eq_iff one_ne_zero]
        norm_num
        exact ⟨hs0, hs1.le⟩
      have hn3 : n = 3 := by dsimp [n]; rw [hcs]
      have hN0 : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR1
      have htail := dya_integer_tail_bound_of_coefficients (K := K) (R := R) (n := n)
        (c := c) (by dsimp [K]; positivity) hRpos.le (by
          intro r hr
          dsimp [K]
          rw [div_div]
          exact hc hr)
      have htsimple : (∑' r : ℤ, (if R < |(r : ℝ)| then ‖c r‖ else 0)) ≤ K * U := by
        rw [hN0] at htail
        simpa [U] using htail
      have hKeq : K = 8 ^ 4 / (Real.pi ^ 5 * η ^ 4) := by
        dsimp [K]
        rw [hn3]
        norm_num
        field_simp [hη.ne', Real.pi_ne_zero]
      have heta : Real.exp (-1) ≤ η := by
        rw [hηe]
        exact Real.exp_le_exp.mpr (by linarith)
      have heta3 : 1 / 3 ≤ η := by
        have he := Real.exp_neg_one_gt_d9
        nlinarith
      have hden : 3 ≤ Real.pi ^ 5 * η ^ 4 := by
        have hpi : (3 : ℝ) ^ 5 ≤ Real.pi ^ 5 :=
          pow_le_pow_left₀ (by norm_num) Real.pi_gt_three.le _
        have he : (1 / 3 : ℝ) ^ 4 ≤ η ^ 4 := by gcongr
        calc
          3 = 3 ^ 5 * (1 / 3 : ℝ) ^ 4 := by norm_num
          _ ≤ Real.pi ^ 5 * η ^ 4 := mul_le_mul hpi he (by positivity) (by positivity)
      have hKbig : K ≤ 10000 := by
        rw [hKeq]
        apply (div_le_iff₀ (by positivity : 0 < Real.pi ^ 5 * η ^ 4)).2
        nlinarith [hden]
      have hU3 : U ≤ 3 := by dsimp [U]; rw [hn3]; norm_num
      have hK0 : 0 ≤ K := by dsimp [K]; positivity
      have hU0 : 0 ≤ U := by dsimp [U]; positivity
      have hprod : K * U ≤ 30000 := by
        calc
          K * U ≤ 10000 * 3 := mul_le_mul hKbig hU3 hU0 (by norm_num)
          _ = 30000 := by norm_num
      have hAR : A₀ ≤ A₀ / R := by
        apply (le_div_iff₀ hRpos).2
        nlinarith [hA0pos, hR1]
      exact htsimple.trans (hprod.trans (show (30000 : ℝ) ≤ A₀ / R by linarith [hA100, hAR]))
    · have hRge : 1 ≤ R := le_of_not_gt hR1
      apply (le_div_iff₀ hRpos).2
      have ht := dya_cutoff_tail_simplified (n := n) (η := η) (L := L) (R := R) (c := c)
        hη hLpos hRge rfl (fun r => @hc r)
      have hLdiv : η⁻¹ * L = L / η := by field_simp [hη.ne']
      calc
        (∑' r : ℤ, (if η⁻¹ * L < |(r : ℝ)| then ‖c r‖ else 0)) * (η⁻¹ * L) ≤
            ((2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1)) *
              (η⁻¹ * L) := by
            simpa [R, hηinv] using mul_le_mul_of_nonneg_right ht hRpos.le
        _ ≤ A₀ := by
          by_cases hsT : T ≤ s
          · have henv := dya_large_tail_envelope C s L η hC (hT32.trans hsT) rfl hηe
            calc
              ((2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1)) *
                  (η⁻¹ * L) ≤
                32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s := by
                  rw [hLdiv]
                  simpa only [mul_div_assoc, hn, hnNat, Nat.cast_add, Nat.cast_ofNat] using henv
              _ ≤ 32 / Real.pi ^ 2 := by
                have hg := hgT s hsT
                have hconst : 0 ≤ 32 / Real.pi ^ 2 := by positivity
                calc
                  32 / Real.pi ^ 2 * s * (1 / 4 : ℝ) ^ s * Real.exp s =
                      32 / Real.pi ^ 2 * (s * (1 / 4 : ℝ) ^ s * Real.exp s) := by ring
                  _ ≤ 32 / Real.pi ^ 2 * 1 := mul_le_mul_of_nonneg_left hg hconst
                  _ = 32 / Real.pi ^ 2 := by ring
              _ ≤ A₀ := hAconst
          · have hsT' : s ≤ T := le_of_not_ge hsT
            by_cases hs1 : 1 ≤ s
            · have henv := dya_finite_tail_envelope C s L η T hC hs1 hsT' hT32 rfl hηe
              calc
                ((2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1)) *
                    (η⁻¹ * L) ≤ AF := by
                      rw [hLdiv]
                      simpa only [AF, mul_div_assoc, hn, hnNat, Nat.cast_add, Nat.cast_ofNat] using henv
                _ ≤ A₀ := hAAF
            · have hs0lt : s < 1 := lt_of_not_ge hs1
              have hn3 : n = 3 := by
                have hcs : Nat.ceil s = 1 := by
                  rw [Nat.ceil_eq_iff one_ne_zero]
                  norm_num
                  exact ⟨hs0, hs0lt.le⟩
                dsimp [n]; rw [hcs]
              have heq : 4 * (n + 1 : ℝ) = 16 := by rw [hn3]; norm_num
              have hn4 : n + 1 = 4 := by rw [hn3]
              have hnr4 : (n : ℝ) + 1 = 4 := by rw [hn3]; norm_num
              have heta : Real.exp (-1) ≤ η := by
                rw [hηe]
                exact Real.exp_le_exp.mpr (by linarith)
              have heta3 : 1 / 3 ≤ η := by
                have he := Real.exp_neg_one_gt_d9
                nlinarith
              have hLge : η ≤ L := by
                have hdiv : 1 ≤ L / η := by rw [← hLdiv]; exact hRge
                simpa only [one_mul] using (le_div_iff₀ hη).mp hdiv
              have hLle : L ≤ 1 := by
                dsimp [L]
                calc
                  s ^ C ≤ s ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs0lt.le (by linarith)
                  _ = 1 := Real.rpow_zero s
              have hmul : η⁻¹ * L ≤ 3 := by
                calc
                  η⁻¹ * L ≤ η⁻¹ * 1 := mul_le_mul_of_nonneg_left hLle (inv_pos.mpr hη).le
                  _ = Real.exp s := by rw [hηinv, mul_one]
                  _ ≤ 3 := by
                    have he : Real.exp s < Real.exp 1 := Real.exp_lt_exp.mpr hs0lt
                    linarith [Real.exp_one_lt_d9]
              have hden : 1 ≤ Real.pi * L := by
                have hL13 : 1 / 3 ≤ L := heta3.trans hLge
                calc
                  1 = 3 * (1 / 3 : ℝ) := by norm_num
                  _ ≤ Real.pi * L := mul_le_mul Real.pi_gt_three.le hL13 (by norm_num) Real.pi_pos.le
              have hq : 4 * (n + 1 : ℝ) / (Real.pi * L) ≤ 16 := by
                rw [hn3]
                apply (div_le_iff₀ (by positivity : 0 < Real.pi * L)).2
                norm_num
                exact hden
              rw [heq] at hq
              calc
                (2 + 2 / (n + 1 : ℝ)) / Real.pi * (4 * (n + 1 : ℝ) / (Real.pi * L)) ^ (n + 1) *
                    (η⁻¹ * L) = (2 + 2 / (4 : ℝ)) / Real.pi *
                      (16 / (Real.pi * L)) ^ (n + 1) * (η⁻¹ * L) := by
                      rw [heq, hn4, hnr4]
                _ ≤ 3 / Real.pi * 16 ^ (n + 1) * 3 := by
                  have h1 : (2 + 2 / (4 : ℝ)) / Real.pi ≤ 3 / Real.pi := by
                    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
                    norm_num
                  have h2 : (16 / (Real.pi * L)) ^ (n + 1) ≤ 16 ^ (n + 1) := by
                    simpa only [hn4] using pow_le_pow_left₀ (by positivity) hq _
                  gcongr
                _ ≤ A₀ := by
                  have hkey : 3 / Real.pi * 16 ^ (4 : ℕ) * 3 ≤ 1000000 := by
                    have hpi : 3 / Real.pi < 1 := (div_lt_one Real.pi_pos).2 Real.pi_gt_three
                    have ha : 3 / Real.pi * 16 ^ 4 ≤ 1 * 16 ^ 4 :=
                      mul_le_mul_of_nonneg_right hpi.le (by norm_num)
                    have hb : (1 * 65536 : ℝ) * 3 ≤ (1 * 65536 : ℝ) * 3 := le_rfl
                    calc
                      3 / Real.pi * 16 ^ 4 * 3 ≤ (1 * 16 ^ 4 : ℝ) * 3 := by
                        exact mul_le_mul_of_nonneg_right ha (by norm_num)
                      _ = 196608 := by norm_num
                      _ ≤ 1000000 := by norm_num
                  simpa only [hn4] using hkey.trans hAmillion

/-- Reduction of `paper_dyadic_approximation_input` to the missing Section 11
estimate display (11.1), stated inline with no new definitions. -/
private theorem dya_paper_dyadic_approximation_of_leaf
    (h11 : ∀ (ξ : ℝ), Irrational ξ → 0 < ξ → ∀ (κ θ : ℝ), 0 < θ → θ < 1 / 80 →
      ∃ C : ℝ, 2 ≤ C ∧ ∀ A₀ : ℝ, 0 < A₀ → ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ X : ℕ, ∃ N : ℕ, max 2 X ≤ N ∧
          ∀ (χ₀ : ℝ → ℝ) (c : ℤ → ℂ),
            (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) →
            (∀ t, (N : ℝ) ^ (-θ) / 2 < distInt t → χ₀ t = 0) →
            c 0 = 0 → Summable (fun r => ‖c r‖) →
            (∀ t, (χ₀ t : ℂ) = (((N : ℝ) ^ (-θ) / 2 : ℝ) : ℂ) +
              ∑' r : ℤ, c r * exp (2 * Real.pi * I * r * t)) →
            (∀ r, ‖c r‖ ≤ A₀ * (N : ℝ) ^ (-θ)) →
            (∑' r : ℤ, (if ((N : ℝ) ^ (-θ))⁻¹ * Real.log ((N : ℝ) ^ (-θ))⁻¹ ^ C < |(r : ℝ)|
                then ‖c r‖ else 0)) ≤
              A₀ / (((N : ℝ) ^ (-θ))⁻¹ * Real.log ((N : ℝ) ^ (-θ))⁻¹ ^ C) →
            δ₀ * (N : ℝ) ^ (-θ) * N / Real.log N ^ ((3 : ℝ) / 2) ≤
              ∑ p ∈ (Ioc N (2 * N)).filter InP, χ₀ (ξ * p + κ)) :
    ∀ (ξ : ℝ) (hξ : Irrational ξ) (hξ0 : 0 < ξ)
      (κ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 80),
      ∀ X : ℕ, ∃ N p : ℕ, max 1 X ≤ N ∧ N ≤ p ∧ p ≤ 2 * N ∧
        InP p ∧ distInt (ξ * p + κ) ≤ (N : ℝ) ^ (-θ) / 2 := by
  intro ξ hξ hξ0 κ θ hθ0 hθ1 X
  obtain ⟨C, hC, hB⟩ := h11 ξ hξ hξ0 κ θ hθ0 hθ1
  obtain ⟨A₀, hA₀, hA⟩ := dya_leaf_vinogradov_cutoff_S11 C hC
  obtain ⟨δ₀, hδ₀, hN⟩ := hB A₀ hA₀
  obtain ⟨N, hXN, hsum⟩ := hN X
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hXN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hη0 : 0 < (N : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  have hη1 : (N : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  obtain ⟨χ₀, c, h01, hsupp, hc0, hsum_c, hexp, hcη, htail⟩ := hA _ hη0 hη1
  have hlow := hsum χ₀ c h01 hsupp hc0 hsum_c hexp hcη htail
  have hpos : 0 < δ₀ * (N : ℝ) ^ (-θ) * N / Real.log N ^ ((3 : ℝ) / 2) := by
    have hlog : 0 < Real.log N := Real.log_pos hN1
    have : 0 < Real.log N ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog _
    positivity
  have hne : ∃ p ∈ (Ioc N (2 * N)).filter InP, χ₀ (ξ * p + κ) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    rw [Finset.sum_eq_zero hcon] at hlow
    linarith
  obtain ⟨p, hp, hχ⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨N, p, le_trans (max_le_max (by norm_num) le_rfl) hXN, hp.1.1.le, hp.1.2, hp.2, ?_⟩
  by_contra hd
  exact hχ (hsupp _ (lt_of_not_ge hd))


end Teravainen2016_dyadic_helpers

/-- LEAF. Pages 44 to 47, the Section 11 prime approximation estimate.
CONDITIONAL ON that prime approximation estimate.
The positive frequency and small positive exponent reading precedes display 11.1. -/
theorem paper_dyadic_approximation_input (ξ : ℝ) (hξ : Irrational ξ) (hξ0 : 0 < ξ)
    (κ θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 80) :
    ∀ X : ℕ, ∃ N p : ℕ, max 1 X ≤ N ∧ N ≤ p ∧ p ≤ 2 * N ∧
      InP p ∧ distInt (ξ * p + κ) ≤ (N : ℝ) ^ (-θ) / 2 := by sorry

#print axioms paper_smooth_cutoff_input
#print axioms paper_cross_scale_restriction_input

end LeanLab.Teravainen2016
