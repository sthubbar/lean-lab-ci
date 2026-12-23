import Mathlib

/-!
Elementary bounds for the Bernoulli kernel in the Binet remainder.
Source DLMF 5.9.13, used on P0014 page 34 display 4.10.
Derivative comparisons prove the rational bounds without a power series assumption.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BinetKernel684
open Real Set

/-- The upper rational bound for the Bernoulli kernel after clearing positive denominators.
This supports the first omitted Bernoulli term in DLMF 5.9.13. -/
theorem exp_quadratic_lower (x : ℝ) (hx : 0 ≤ x) :
    x ^ 2 + 6 * x + 12 ≤ exp x * (x ^ 2 - 6 * x + 12) := by
  have step (f g : ℝ → ℝ) (hzero : f 0 = 0)
      (hd : ∀ y : ℝ, HasDerivAt f (g y) y)
      (hg : ∀ y : ℝ, 0 ≤ y → 0 ≤ g y) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ f y := by
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).hasDerivWithinAt)
        (fun z hz => hg z (interior_subset hz))
    have hh := hm (show (0 : ℝ) ∈ Ici 0 from by simp) hy hy
    rwa [hzero] at hh
  have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ exp y * (y ^ 2 - 2 * y + 2) - 2 := by
    intro u hu
    refine step (fun y => exp y * (y ^ 2 - 2 * y + 2) - 2)
      (fun y => exp y * y ^ 2) (by norm_num) ?_ ?_ u hu
    · intro y
      convert ((Real.hasDerivAt_exp y).mul
        ((((hasDerivAt_id y).pow 2).sub ((hasDerivAt_id y).const_mul 2)).add_const 2)).sub_const 2 using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · intro y hy
      positivity
  have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ exp y * (y ^ 2 - 4 * y + 6) - (2 * y + 6) := by
    intro u hu
    refine step (fun y => exp y * (y ^ 2 - 4 * y + 6) - (2 * y + 6))
      (fun y => exp y * (y ^ 2 - 2 * y + 2) - 2) (by norm_num) ?_ ?_ u hu
    · intro y
      convert ((Real.hasDerivAt_exp y).mul
        ((((hasDerivAt_id y).pow 2).sub ((hasDerivAt_id y).const_mul 4)).add_const 6)).sub
        (((hasDerivAt_id y).const_mul 2).add_const 6) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · exact h2
  have h0 : ∀ y : ℝ, 0 ≤ y →
      0 ≤ exp y * (y ^ 2 - 6 * y + 12) - (y ^ 2 + 6 * y + 12) := by
    intro u hu
    refine step (fun y => exp y * (y ^ 2 - 6 * y + 12) - (y ^ 2 + 6 * y + 12))
      (fun y => exp y * (y ^ 2 - 4 * y + 6) - (2 * y + 6)) (by norm_num) ?_ ?_ u hu
    · intro y
      convert ((Real.hasDerivAt_exp y).mul
        ((((hasDerivAt_id y).pow 2).sub ((hasDerivAt_id y).const_mul 6)).add_const 12)).sub
        ((((hasDerivAt_id y).pow 2).add ((hasDerivAt_id y).const_mul 6)).add_const 12) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · exact h1
  linarith [h0 x hx]

/-- The lower rational bound for the Bernoulli kernel after clearing positive denominators.
This supports the remainder bound from DLMF 5.9.13 used in P0014 display 4.10. -/
theorem exp_quartic_upper (x : ℝ) (hx : 0 ≤ x) :
    exp x * (-x ^ 4 + 60 * x ^ 2 - 360 * x + 720) ≤
      -x ^ 4 + 60 * x ^ 2 + 360 * x + 720 := by
  have step (f g : ℝ → ℝ) (hzero : f 0 = 0)
      (hd : ∀ y : ℝ, HasDerivAt f (g y) y)
      (hg : ∀ y : ℝ, 0 ≤ y → 0 ≤ g y) (y : ℝ) (hy : 0 ≤ y) : 0 ≤ f y := by
    have hm : MonotoneOn f (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun z _ => (hd z).continuousAt.continuousWithinAt)
        (fun z _ => (hd z).hasDerivWithinAt)
        (fun z hz => hg z (interior_subset hz))
    have hh := hm (show (0 : ℝ) ∈ Ici 0 from by simp) hy hy
    rwa [hzero] at hh
  have h4 : ∀ y : ℝ, 0 ≤ y → 0 ≤ ((-24 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-16 : ℝ) * y ^ 3 + (-12 : ℝ) * y ^ 2 + (24 : ℝ) * y + (-24 : ℝ)) := by
    intro u hu
    refine step (fun y => ((-24 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-16 : ℝ) * y ^ 3 + (-12 : ℝ) * y ^ 2 + (24 : ℝ) * y + (-24 : ℝ)))
      (fun y => exp y * (y ^ 4 + 20 * y ^ 3 + 60 * y ^ 2)) (by norm_num) ?_ ?_ u hu
    · intro y
      convert (hasDerivAt_const y (-24 : ℝ)).sub ((Real.hasDerivAt_exp y).mul (((((((hasDerivAt_id y).pow 4).const_mul (-1 : ℝ)).add (((hasDerivAt_id y).pow 3).const_mul (-16 : ℝ))).add (((hasDerivAt_id y).pow 2).const_mul (-12 : ℝ))).add (((hasDerivAt_id y).pow 1).const_mul (24 : ℝ))).add (hasDerivAt_const y (-24 : ℝ)))) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · intro y hy
      positivity
  have h3 : ∀ y : ℝ, 0 ≤ y → 0 ≤ ((-24 : ℝ) * y) - exp y * ((-1 : ℝ) * y ^ 4 + (-12 : ℝ) * y ^ 3 + (24 : ℝ) * y ^ 2 + (-24 : ℝ) * y) := by
    intro u hu
    refine step (fun y => ((-24 : ℝ) * y) - exp y * ((-1 : ℝ) * y ^ 4 + (-12 : ℝ) * y ^ 3 + (24 : ℝ) * y ^ 2 + (-24 : ℝ) * y))
      (fun y => ((-24 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-16 : ℝ) * y ^ 3 + (-12 : ℝ) * y ^ 2 + (24 : ℝ) * y + (-24 : ℝ))) (by norm_num) ?_ ?_ u hu
    · intro y
      convert (((hasDerivAt_id y).pow 1).const_mul (-24 : ℝ)).sub ((Real.hasDerivAt_exp y).mul ((((((hasDerivAt_id y).pow 4).const_mul (-1 : ℝ)).add (((hasDerivAt_id y).pow 3).const_mul (-12 : ℝ))).add (((hasDerivAt_id y).pow 2).const_mul (24 : ℝ))).add (((hasDerivAt_id y).pow 1).const_mul (-24 : ℝ)))) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · exact h4
  have h2 : ∀ y : ℝ, 0 ≤ y → 0 ≤ ((-12 : ℝ) * y ^ 2 + (120 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-8 : ℝ) * y ^ 3 + (48 : ℝ) * y ^ 2 + (-120 : ℝ) * y + (120 : ℝ)) := by
    intro u hu
    refine step (fun y => ((-12 : ℝ) * y ^ 2 + (120 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-8 : ℝ) * y ^ 3 + (48 : ℝ) * y ^ 2 + (-120 : ℝ) * y + (120 : ℝ)))
      (fun y => ((-24 : ℝ) * y) - exp y * ((-1 : ℝ) * y ^ 4 + (-12 : ℝ) * y ^ 3 + (24 : ℝ) * y ^ 2 + (-24 : ℝ) * y)) (by norm_num) ?_ ?_ u hu
    · intro y
      convert ((((hasDerivAt_id y).pow 2).const_mul (-12 : ℝ)).add (hasDerivAt_const y (120 : ℝ))).sub ((Real.hasDerivAt_exp y).mul (((((((hasDerivAt_id y).pow 4).const_mul (-1 : ℝ)).add (((hasDerivAt_id y).pow 3).const_mul (-8 : ℝ))).add (((hasDerivAt_id y).pow 2).const_mul (48 : ℝ))).add (((hasDerivAt_id y).pow 1).const_mul (-120 : ℝ))).add (hasDerivAt_const y (120 : ℝ)))) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · exact h3
  have h1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ ((-4 : ℝ) * y ^ 3 + (120 : ℝ) * y + (360 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-4 : ℝ) * y ^ 3 + (60 : ℝ) * y ^ 2 + (-240 : ℝ) * y + (360 : ℝ)) := by
    intro u hu
    refine step (fun y => ((-4 : ℝ) * y ^ 3 + (120 : ℝ) * y + (360 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-4 : ℝ) * y ^ 3 + (60 : ℝ) * y ^ 2 + (-240 : ℝ) * y + (360 : ℝ)))
      (fun y => ((-12 : ℝ) * y ^ 2 + (120 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-8 : ℝ) * y ^ 3 + (48 : ℝ) * y ^ 2 + (-120 : ℝ) * y + (120 : ℝ))) (by norm_num) ?_ ?_ u hu
    · intro y
      convert (((((hasDerivAt_id y).pow 3).const_mul (-4 : ℝ)).add (((hasDerivAt_id y).pow 1).const_mul (120 : ℝ))).add (hasDerivAt_const y (360 : ℝ))).sub ((Real.hasDerivAt_exp y).mul (((((((hasDerivAt_id y).pow 4).const_mul (-1 : ℝ)).add (((hasDerivAt_id y).pow 3).const_mul (-4 : ℝ))).add (((hasDerivAt_id y).pow 2).const_mul (60 : ℝ))).add (((hasDerivAt_id y).pow 1).const_mul (-240 : ℝ))).add (hasDerivAt_const y (360 : ℝ)))) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · exact h2
  have h0 : ∀ y : ℝ, 0 ≤ y → 0 ≤ ((-1 : ℝ) * y ^ 4 + (60 : ℝ) * y ^ 2 + (360 : ℝ) * y + (720 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (60 : ℝ) * y ^ 2 + (-360 : ℝ) * y + (720 : ℝ)) := by
    intro u hu
    refine step (fun y => ((-1 : ℝ) * y ^ 4 + (60 : ℝ) * y ^ 2 + (360 : ℝ) * y + (720 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (60 : ℝ) * y ^ 2 + (-360 : ℝ) * y + (720 : ℝ)))
      (fun y => ((-4 : ℝ) * y ^ 3 + (120 : ℝ) * y + (360 : ℝ)) - exp y * ((-1 : ℝ) * y ^ 4 + (-4 : ℝ) * y ^ 3 + (60 : ℝ) * y ^ 2 + (-240 : ℝ) * y + (360 : ℝ))) (by norm_num) ?_ ?_ u hu
    · intro y
      convert ((((((hasDerivAt_id y).pow 4).const_mul (-1 : ℝ)).add (((hasDerivAt_id y).pow 2).const_mul (60 : ℝ))).add (((hasDerivAt_id y).pow 1).const_mul (360 : ℝ))).add (hasDerivAt_const y (720 : ℝ))).sub ((Real.hasDerivAt_exp y).mul ((((((hasDerivAt_id y).pow 4).const_mul (-1 : ℝ)).add (((hasDerivAt_id y).pow 2).const_mul (60 : ℝ))).add (((hasDerivAt_id y).pow 1).const_mul (-360 : ℝ))).add (hasDerivAt_const y (720 : ℝ)))) using 1 <;>
        (try funext z) <;> simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply, id_eq] <;> ring
    · exact h1
  have hh := h0 x hx
  nlinarith only [hh]

/-- The first omitted Bernoulli term bounds the Binet kernel on the positive half line.
Source DLMF 5.9.13 and the remainder step for P0014 page 34 display 4.10. -/
theorem binet_kernel_bound (x : ℝ) (hx : 0 < x) :
    |1 / (exp x - 1) - 1 / x + 1 / 2 - x / 12| ≤ x ^ 3 / 720 := by
  have he : 0 < exp x - 1 := by
    have hh : exp 0 < exp x := Real.exp_lt_exp.mpr hx
    simpa using sub_pos.mpr hh
  have hi :
      (1 / (exp x - 1) - 1 / x + 1 / 2 - x / 12) * (12 * x * (exp x - 1)) =
        x ^ 2 + 6 * x + 12 - exp x * (x ^ 2 - 6 * x + 12) := by
    field_simp [hx.ne', he.ne']
    <;> ring
  have hj :
      (1 / (exp x - 1) - 1 / x + 1 / 2 - x / 12 + x ^ 3 / 720) *
        (720 * x * (exp x - 1)) =
        -x ^ 4 + 60 * x ^ 2 + 360 * x + 720 -
          exp x * (-x ^ 4 + 60 * x ^ 2 - 360 * x + 720) := by
    field_simp [hx.ne', he.ne']
    <;> ring
  have hu : 1 / (exp x - 1) - 1 / x + 1 / 2 - x / 12 ≤ 0 := by
    apply nonpos_of_mul_nonpos_left (b := 12 * x * (exp x - 1)) ?_ (by positivity)
    rw [hi]
    exact sub_nonpos.mpr (exp_quadratic_lower x hx.le)
  have hl : 0 ≤ 1 / (exp x - 1) - 1 / x + 1 / 2 - x / 12 + x ^ 3 / 720 := by
    apply nonneg_of_mul_nonneg_left (b := 720 * x * (exp x - 1)) ?_ (by positivity)
    rw [hj]
    exact sub_nonneg.mpr (exp_quartic_upper x hx.le)
  apply abs_le.mpr
  constructor
  · linarith only [hl]
  · exact hu.trans (by positivity)

end LeanLab.HelfgottMajor.BinetKernel684
