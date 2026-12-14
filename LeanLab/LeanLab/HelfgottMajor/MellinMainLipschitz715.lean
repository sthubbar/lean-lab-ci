import Mathlib

/-! The real main term in the proof of P0014 page 43, display 4.43. AI wrote the Lean code. -/
namespace LeanLab.HelfgottMajor.MellinMain715
open Real

private noncomputable def mainTerm (a t : ℝ) := sqrt (π / cosh (π*t)) * exp (a*t)

private lemma mainTerm_sq (a t : ℝ) :
    mainTerm a t ^ 2 = π / cosh (π*t) * exp (2*a*t) := by
  rw [mainTerm,mul_pow,Real.sq_sqrt (by positivity),show 2*a*t=a*t+a*t by ring,exp_add]
  ring

private lemma mainTerm_le {a t : ℝ} (ha : |a| ≤ π/2) (ht : t ≤ -1) :
    mainTerm a t ≤ 5/4 * mainTerm a (-1) := by
  have hcoef : 0 ≤ 2*a+π := by linarith [(abs_le.mp ha).1]
  have hcos : exp (-(π*t))/2 ≤ cosh (π*t) := by rw [cosh_eq]; linarith [exp_pos (π*t)]
  have he : exp ((2*a+π)*t) ≤ exp ((2*a+π)*(-1)) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hcoef)
  have hupper : mainTerm a t^2 ≤ 2*π*exp ((2*a+π)*t) := by
    rw [mainTerm_sq,show (2*a+π)*t=π*t+2*a*t by ring,exp_add]
    have h := div_le_div_of_nonneg_left pi_pos.le (by positivity) hcos
    rw [exp_neg] at h
    calc π / cosh (π*t) * exp (2*a*t) ≤ π / ((exp (π*t))⁻¹ / 2) * exp (2*a*t) := by gcongr
      _ = _ := by field_simp
  have he2 : exp (-2*π) ≤ 1/2 := by
    rw [show -2*π=-(2*π) by ring,exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp (2*π),pi_gt_three]
  have hbase : 2*π*exp ((2*a+π)*(-1)) = (1+exp (-2*π))*mainTerm a (-1)^2 := by
    rw [mainTerm_sq,cosh_eq]
    simp only [mul_neg_one,neg_neg]
    rw [show -(2*a+π) = -π + -(2*a) by ring, exp_add,
      show -2*π = -π + -π by ring, exp_add,exp_neg π]
    field_simp
    ring
  have hh := hupper.trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*π))
  rw [hbase] at hh
  have hb : 0 ≤ mainTerm a (-1) := by unfold mainTerm; positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr he2) (sq_nonneg (mainTerm a (-1))),
    sq_nonneg (mainTerm a t - 5/4*mainTerm a (-1))]

private lemma mainTerm_deriv (a t : ℝ) :
    HasDerivAt (mainTerm a) ((a-π/2*tanh (π*t))*mainTerm a t) t := by
  have hc := (hasDerivAt_cosh (π*t)).comp t ((hasDerivAt_id t).const_mul π)
  have h := (((hasDerivAt_const t π).div hc (cosh_pos _).ne').sqrt (by change π / cosh (π*t) ≠ 0; positivity)).mul
    (((hasDerivAt_id t).const_mul a).exp)
  convert h using 1
  · rfl
  dsimp [mainTerm,Function.comp_def]
  rw [tanh_eq_sinh_div_cosh]
  have hr := Real.sq_sqrt (show 0 ≤ π / cosh (π*t) by positivity)
  field_simp [ne_of_gt (cosh_pos _),ne_of_gt (Real.sqrt_pos.mpr (show 0 < π/cosh (π*t) by positivity))] at hr ⊢
  simp only [div_eq_mul_inv] at hr ⊢
  linear_combination (norm := ring_nf) -π * sinh (π*t) * hr

/-- On the ray below minus one the real main term is Lipschitz with constant four times its
value at minus one. The frequency parameter has absolute value at most half pi. -/
theorem lipschitz {a x y : ℝ} (ha : |a| ≤ π/2) (hx : x ≤ -1) (hy : y ≤ -1) :
    |sqrt (π / cosh (π*x))*exp (a*x) - sqrt (π / cosh (π*y))*exp (a*y)| ≤
      4*|x-y| *(sqrt (π / cosh (π*(-1:ℝ)))*exp (a*(-1:ℝ))) := by
  have hb (t : ℝ) (ht : t ∈ Set.Iic (-1:ℝ)) :
      ‖(a-π/2*tanh (π*t))*mainTerm a t‖ ≤ 4*mainTerm a (-1) := by
    have hg := mainTerm_le ha ht
    have hpos : 0 ≤ mainTerm a t := by unfold mainTerm; positivity
    have hp : 0 ≤ mainTerm a (-1) := by unfold mainTerm; positivity
    have hcoeff : |a-π/2*tanh (π*t)| ≤ π := by
      have h := abs_sub (a := a) (b := π/2*tanh (π*t))
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ π/2)] at h
      nlinarith [Real.abs_tanh_lt_one (π*t),mul_nonneg (by positivity : 0 ≤ π/2)
        (sub_nonneg.mpr (Real.abs_tanh_lt_one (π*t)).le)]
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hpos]
    nlinarith [mul_le_mul hcoeff hg hpos pi_pos.le,
      mul_nonneg (show 0 ≤ 16/5-π by linarith [pi_lt_d2]) hp]
  have h := (convex_Iic (-1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (mainTerm_deriv a t).hasDerivWithinAt) hb hy hx
  convert h using 1 <;> simp [mainTerm, Real.norm_eq_abs] <;> ring

end LeanLab.HelfgottMajor.MellinMain715
