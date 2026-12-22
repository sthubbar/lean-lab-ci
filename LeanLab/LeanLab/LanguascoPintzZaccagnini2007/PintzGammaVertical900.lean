import LeanLab.HardyLittlewood1923.GammaVertical

/-!
Pintz 2018 page 36, display 10.25.
Ported from LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3 with a standalone Gamma import.
The two folders share several other declaration names.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- Pintz 2018 page 36, display 10.25.
The sharp vertical gamma estimate extends through real part two, with
the polynomial weight written in terms of height alone. -/
theorem pintz_gamma_vertical_upper900 :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1/2 ≤ z.re → z.re ≤ 2 →
      ‖Complex.Gamma z‖ ≤ C * (1 + |z.im|) ^ (z.re - 1/2) * Real.exp (- (Real.pi * |z.im| / 2)) := by
  let C := Real.sqrt (2 * Real.pi) * Real.exp (5 / 2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hstrip (z : ℂ) (hlo : 1/2 ≤ z.re) (hhi : z.re ≤ 3/2) :
      ‖Complex.Gamma z‖ ≤ (3*C) * (1 + |z.im|) ^ (z.re-1/2) * Real.exp (-(Real.pi * |z.im| / 2)) := by
    have hh := LeanLab.HardyLittlewood1923.Task52.gamma_vertical hlo hhi
    have hz : ‖z+1‖ ≤ 3*(1+|z.im|) := by
      have h := Complex.norm_le_abs_re_add_abs_im (z+1)
      simp only [Complex.add_re, Complex.one_re, abs_of_nonneg (by linarith : 0 ≤ z.re+1),
        Complex.add_im, Complex.one_im, add_zero] at h
      linarith [abs_nonneg z.im]
    have he : 0 ≤ z.re - 1/2 := by linarith
    have hp := Real.rpow_le_rpow (norm_nonneg _) hz he
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
    have h3 : (3:ℝ) ^ (z.re-1/2) ≤ 3 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3) (by linarith : z.re-1/2 ≤ 1)
    have hb := hp.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by positivity) _))
    calc _ ≤ C * ‖z+1‖ ^ (z.re-1/2) * Real.exp (-(Real.pi*|z.im|/2)) := hh
         _ ≤ C * (3 * (1+|z.im|) ^ (z.re-1/2)) * Real.exp (-(Real.pi*|z.im|/2)) := by gcongr
         _ = _ := by ring
  refine ⟨3*C, by positivity, ?_⟩
  intro z hlo hhi
  by_cases h : z.re ≤ 3/2
  · exact hstrip z hlo h
  have hr : 1/2 ≤ (z-1).re := by simp; linarith
  have ht : (z-1).re ≤ 3/2 := by simp; linarith
  have hn : z-1 ≠ 0 := fun he => by rw [he] at hr; norm_num at hr
  have hg := Complex.Gamma_add_one (z-1) hn
  rw [sub_add_cancel] at hg
  have hprev := hstrip (z-1) hr ht
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hprev
  have hnorm : ‖z-1‖ ≤ 1+|z.im| := by
    have hh := Complex.norm_le_abs_re_add_abs_im (z-1)
    simp only [Complex.sub_re, Complex.one_re, abs_of_nonneg (by linarith : 0 ≤ z.re-1),
      Complex.sub_im, Complex.one_im, sub_zero] at hh
    linarith
  rw [hg, norm_mul]
  apply (mul_le_mul hnorm hprev (norm_nonneg _) (by positivity)).trans_eq
  have hpow : (1+|z.im|) * (1+|z.im|)^(z.re-1-1/2) = (1+|z.im|)^(z.re-1/2) := by
    calc _ = (1+|z.im|)^(1:ℝ) * (1+|z.im|)^(z.re-1-1/2) := by rw [Real.rpow_one]
         _ = _ := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  rw [← hpow]
  ring

/-- Pintz 2018 page 36, display 10.25.
The sine in the reflection formula grows by at most the exponential of
pi times the absolute height. -/
theorem pintz_reflection_sine_bound900 (z : ℂ) :
    ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
  let w : ℂ := Real.pi * z
  have h := congrArg norm (Complex.two_sin (x := w))
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h
  have hb := norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))
  simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, mul_zero, Complex.I_im, mul_one,
    Complex.neg_im, zero_sub, neg_neg] at hb
  have hw : w.im = Real.pi * z.im := by simp [w]
  have hpi := Real.pi_pos
  have hl : w.im ≤ Real.pi * |z.im| := hw ▸ mul_le_mul_of_nonneg_left (le_abs_self _) hpi.le
  have hr : -w.im ≤ Real.pi * |z.im| := by rw [hw, ← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hpi.le
  norm_num at h
  rw [neg_mul] at hb
  change ‖Complex.sin w‖ ≤ _
  linarith only [h,hb,Real.exp_le_exp.mpr hl,Real.exp_le_exp.mpr hr]

/-- Pintz 2018 page 36, display 10.25.
Reflection and two gamma recurrences give a reciprocal vertical estimate
for the denominator of the gamma quotient. -/
theorem pintz_reciprocal_gamma_vertical900 :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, 1 ≤ z.re → z.re ≤ 2 →
      ‖(Complex.Gamma z)⁻¹‖ * (1 + |z.im|)^(z.re-1/2) ≤
        B * Real.exp (Real.pi * |z.im| / 2) := by
  obtain ⟨C, hC, hupper⟩ := pintz_gamma_vertical_upper900
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0:ℂ) 3).exists_bound_of_continuousOn
    Complex.differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨4*(|L|+1) + 4*C, by positivity, ?_⟩
  intro z h1 h2
  let U := 1 + |z.im|
  let p := z.re - 1/2
  let θ := Real.pi * |z.im| / 2
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hu : 1 ≤ U := by dsimp [U]; linarith [abs_nonneg z.im]
  have hu0 : 0 < U := by linarith
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hp2 : p ≤ 2 := by dsimp [p]; linarith
  change ‖(Complex.Gamma z)⁻¹‖ * U^p ≤ (4*(|L|+1) + 4*C) * Real.exp θ
  by_cases hlow : |z.im| < 1
  · have hmem : z ∈ Metric.closedBall (0:ℂ) 3 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hh := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg (by linarith : 0 ≤ z.re)] at hh
      linarith
    have hn := (hL z hmem).trans (le_abs_self L)
    have hu2 : U ≤ 2 := by dsimp [U]; linarith
    have hpow : U ^ p ≤ 4 := by
      have ha := Real.rpow_le_rpow_of_exponent_le hu hp2
      rw [Real.rpow_two] at ha
      nlinarith only [ha, sq_nonneg (2-U), mul_nonneg (sub_nonneg.mpr hu2) (by linarith : 0 ≤ 2+U)]
    have hh := mul_le_mul hn hpow (Real.rpow_nonneg hu0.le _) (abs_nonneg _)
    exact hh.trans ((by linarith : |L| * 4 ≤ 4*(|L|+1)+4*C).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp hθ)))
  have hhi : 1 ≤ |z.im| := le_of_not_gt hlow
  have h1n : U ≤ 2 * ‖1 - z‖ := by
    have hh := Complex.abs_im_le_norm (1-z)
    simp only [Complex.sub_im, Complex.one_im, zero_sub, abs_neg] at hh
    dsimp [U]; linarith
  have h2n : U ≤ 2 * ‖2 - z‖ := by
    have hh := Complex.abs_im_le_norm (2-z)
    simp at hh
    dsimp [U]; linarith
  have hn1 : (1:ℂ)-z ≠ 0 := by intro h; rw [h, norm_zero] at h1n; linarith
  have hn2 : (2:ℂ)-z ≠ 0 := by intro h; rw [h, norm_zero] at h2n; linarith
  have hg1 := Complex.Gamma_add_one _ hn1
  have hg2 := Complex.Gamma_add_one _ hn2
  rw [show (1:ℂ)-z+1 = 2-z by ring] at hg1
  rw [show (2:ℂ)-z+1 = 3-z by ring, hg1] at hg2
  have h3 := hupper (3-z) (by simp; linarith) (by simp; linarith)
  simp at h3
  rw [← one_div (2 : ℝ)] at h3
  change ‖Complex.Gamma (3-z)‖ ≤ C*U^(3-z.re-1/2)*Real.exp (-θ) at h3
  have hw : U^(3-z.re-1/2) * U^p = U^2 := by
    rw [← Real.rpow_add hu0, show 3-z.re-1/2+p = 2 by dsimp [p]; ring, Real.rpow_two]
  have h3b := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hu0.le p)
  rw [show C*U^(3-z.re-1/2)*Real.exp (-θ)*U^p = C*(U^(3-z.re-1/2)*U^p)*Real.exp (-θ) by ring,
    hw, hg2, norm_mul, norm_mul] at h3b
  have hprod := mul_le_mul h2n h1n hu0.le (by positivity)
  have hweight := mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (norm_nonneg (Complex.Gamma (1-z))) (Real.rpow_nonneg hu0.le p))
  have hlowΓ : ‖Complex.Gamma (1-z)‖*U^p ≤ 4*C*Real.exp (-θ) := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hu0) : _ ≤ _)
    nlinarith only [hweight, h3b]
  have hsin : Complex.sin (Real.pi*z) ≠ 0 := by
    intro he
    obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp he
    have hh := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_im,
      mul_zero, zero_mul, add_zero] at hh
    have hz : z.im = 0 := (mul_eq_zero.mp hh).resolve_left Real.pi_ne_zero
    norm_num [hz] at hhi
  have hΓ := Complex.Gamma_ne_zero_of_re_pos (show 0 < z.re by linarith)
  have hreflection := Complex.Gamma_mul_Gamma_one_sub z
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hid : (Complex.Gamma z)⁻¹ = Complex.Gamma (1-z) * Complex.sin (Real.pi*z) / Real.pi := by
    field_simp [hΓ, hπ]
    rw [mul_comm z (Real.pi : ℂ)]
    linear_combination ((div_eq_iff hsin).mp hreflection.symm)
  rw [hid, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hs := pintz_reflection_sine_bound900 z
  have hπ1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : Real.exp (-θ) * Real.exp (Real.pi*|z.im|) = Real.exp θ := by
    rw [← Real.exp_add]; congr 1; dsimp [θ]; ring
  calc _ ≤ (‖Complex.Gamma (1-z)‖ * U^p) * ‖Complex.sin (Real.pi*z)‖ := by
         rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
         nlinarith only [mul_nonneg (sub_nonneg.mpr hπ1)
           (mul_nonneg (mul_nonneg (norm_nonneg (Complex.Gamma (1-z))) (Real.rpow_nonneg hu0.le p))
             (norm_nonneg (Complex.sin (Real.pi*z))))]
       _ ≤ (4*C*Real.exp (-θ)) * Real.exp (Real.pi*|z.im|) :=
         mul_le_mul hlowΓ hs (norm_nonneg _) (by positivity)
       _ = 4*C*Real.exp θ := by rw [mul_assoc, he]
       _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg L]) (Real.exp_pos _).le

/-- Pintz 2018 page 36, display 10.25.
The exponential gain when the two heights have opposite signs absorbs
the loss in the polynomial weights of the three gamma factors. -/
theorem pintz_gamma_height_balance900 (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) :
    let U := 1 + |x|
    let V := 1 + |y|
    let Z := 1 + |x+y|
    let W := max U V
    U^a * V^b * W^(1/2:ℝ) * Real.exp (-(Real.pi * |x| / 2)) *
        Real.exp (-(Real.pi * |y| / 2)) * Real.exp (Real.pi * |x+y| / 2) ≤
      4 * Z^(a+b+1/2) := by
  intro U V Z W
  let d := |x|+|y|-|x+y|
  have hd : 0 ≤ d := sub_nonneg.mpr (abs_add_le x y)
  have hZ : 1 ≤ Z := by dsimp [Z]; linarith [abs_nonneg (x+y)]
  have hpZ : 0 < Z := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hV : 0 < V := by dsimp [V]; positivity
  have hW : 0 < W := hU.trans_le (le_max_left _ _)
  have hWle : W ≤ Z*(1+d) := by
    have hle : W ≤ Z+d := by
      apply max_le <;> dsimp [U, V, Z, d] <;> linarith [abs_nonneg x, abs_nonneg y]
    nlinarith only [hle, mul_nonneg (sub_nonneg.mpr hZ) hd]
  have hpow : U^a * V^b * W^(1/2:ℝ) ≤ Z^(a+b+1/2)*(1+d)^2 := by
    have h1 := mul_le_mul (Real.rpow_le_rpow hU.le (le_max_left U V) ha)
      (Real.rpow_le_rpow hV.le (le_max_right U V) hb) (Real.rpow_nonneg hV.le b) (Real.rpow_nonneg hW.le a)
    change U^a * V^b ≤ W^a * W^b at h1
    calc _ ≤ (W^a * W^b) * W^(1/2:ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
         _ = W^(a+b+1/2) := by rw [← Real.rpow_add hW, ← Real.rpow_add hW]
         _ ≤ (Z*(1+d))^(a+b+1/2) := Real.rpow_le_rpow hW.le hWle (by linarith)
         _ = Z^(a+b+1/2)*(1+d)^(a+b+1/2) := Real.mul_rpow hpZ.le (by linarith)
         _ ≤ _ := mul_le_mul_of_nonneg_left (by
           simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+d)
             (by linarith : a+b+1/2 ≤ 2)) (Real.rpow_nonneg hpZ.le _)
  have hsmall : 1+d ≤ 2*Real.exp (d/2) := by linarith [Real.add_one_le_exp (d/2)]
  have h2 : (1+d)^2 ≤ 4*Real.exp (Real.pi*d/2) := by
    have hh := pow_le_pow_left₀ (by linarith : 0 ≤ 1+d) hsmall 2
    rw [mul_pow, ← Real.exp_nat_mul] at hh
    have hπ := Real.pi_gt_three
    have he := Real.exp_le_exp.mpr (show (2:ℝ)*(d/2) ≤ Real.pi*d/2 by nlinarith only [mul_nonneg hd (by linarith : 0 ≤ Real.pi-2)])
    nlinarith only [hh,he]
  have heq : Real.exp (-(Real.pi*|x|/2))*Real.exp (-(Real.pi*|y|/2))*Real.exp (Real.pi*|x+y|/2) =
      Real.exp (-(Real.pi*d/2)) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [d]; ring
  have hfin : (1+d)^2 * Real.exp (-(Real.pi*d/2)) ≤ 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h2
  calc _ = (U^a*V^b*W^(1/2:ℝ))*Real.exp (-(Real.pi*d/2)) := by rw [← heq]; ring
       _ ≤ (Z^(a+b+1/2)*(1+d)^2)*Real.exp (-(Real.pi*d/2)) := mul_le_mul_of_nonneg_right hpow (by positivity)
       _ ≤ _ := by
         rw [mul_assoc, mul_comm 4]
         exact mul_le_mul_of_nonneg_left hfin (Real.rpow_nonneg hpZ.le _)

/-- Pintz 2018 page 36, display 10.25.
On the exceptional strip the gamma quotient times the square root of
one plus the larger height is bounded by an absolute constant. -/
theorem pintz_gamma_pair_height_decay900 :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 1/2 ≤ t.re → t.re ≤ 1 →
      ‖Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t)‖ *
        Real.sqrt (1 + max |s.im| |t.im|) ≤ C := by
  obtain ⟨A, hA, hup⟩ := pintz_gamma_vertical_upper900
  obtain ⟨B, hB, hinv⟩ := pintz_reciprocal_gamma_vertical900
  refine ⟨4*A^2*B, by positivity, ?_⟩
  intro s t hs hs1 ht ht1
  let U := 1+|s.im|
  let V := 1+|t.im|
  let W := max U V
  let Z := 1+|s.im+t.im|
  let a := s.re-1/2
  let b := t.re-1/2
  let es := Real.exp (-(Real.pi*|s.im|/2))
  let et := Real.exp (-(Real.pi*|t.im|/2))
  let ez := Real.exp (Real.pi*|s.im+t.im|/2)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hab : a+b ≤ 1 := by dsimp [a,b]; linarith
  have hgs : ‖Complex.Gamma s‖ ≤ A*U^a*es := hup s hs (by linarith)
  have hgt : ‖Complex.Gamma t‖ ≤ A*V^b*et := hup t ht (by linarith)
  have hgz := hinv (s+t) (by simp; linarith) (by simp; linarith)
  rw [Complex.add_re, Complex.add_im, show s.re+t.re-1/2 = a+b+1/2 by dsimp [a,b]; ring] at hgz
  change ‖(Complex.Gamma (s+t))⁻¹‖ * Z^(a+b+1/2) ≤ B*ez at hgz
  have hbal : U^a*V^b*W^(1/2:ℝ)*es*et*ez ≤ 4*Z^(a+b+1/2) :=
    pintz_gamma_height_balance900 s.im t.im a b ha hb hab
  have hw : 1+max |s.im| |t.im| = W := by dsimp [W,U,V]; exact add_max ..
  rw [hw, Real.sqrt_eq_rpow, div_eq_mul_inv, norm_mul, norm_mul]
  have hz : 0 < Z := by dsimp [Z]; positivity
  apply le_of_mul_le_mul_right (a := Z^(a+b+1/2)) ?_ (Real.rpow_pos_of_pos hz _)
  calc _ = (‖Complex.Gamma s‖ * ‖Complex.Gamma t‖ * W^(1/2:ℝ)) *
            (‖(Complex.Gamma (s+t))⁻¹‖ * Z^(a+b+1/2)) := by ring
       _ ≤ ((A*U^a*es)*(A*V^b*et)*W^(1/2:ℝ)) * (B*ez) := by
         have hu : 0 ≤ U := by dsimp [U]; positivity
         have hv : 0 ≤ V := by dsimp [V]; positivity
         have hw0 : 0 ≤ W := hu.trans (le_max_left _ _)
         have hes : 0 ≤ es := (Real.exp_pos _).le
         have het : 0 ≤ et := (Real.exp_pos _).le
         gcongr
       _ = (A^2*B)*(U^a*V^b*W^(1/2:ℝ)*es*et*ez) := by ring
       _ ≤ (A^2*B)*(4*Z^(a+b+1/2)) := mul_le_mul_of_nonneg_left hbal (by positivity)
       _ = _ := by ring

#print axioms pintz_gamma_vertical_upper900
#print axioms pintz_reflection_sine_bound900
#print axioms pintz_reciprocal_gamma_vertical900
#print axioms pintz_gamma_height_balance900
#print axioms pintz_gamma_pair_height_decay900

end LeanLab.LPZ2007
