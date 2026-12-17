import LeanLab.Pintz2018.MiddleFrequencyTransform853

/-!
# Curvature bounds for the Pintz middle frequency rectangle

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Pintz2018.MiddleFrequency853

open MeasureTheory Set
open scoped Interval

/-- The polynomial kernel integrates to explicit rational moments on its support. -/
theorem kernel_moment_integral (n : ℕ) :
    ∫ u in (0 : ℝ)..2, u^n * gP u =
      16 / 15 * (2^(n+1) / (n+1 : ℕ)) - 4 / 3 * (2^(n+3) / (n+3 : ℕ)) +
      2 / 3 * (2^(n+4) / (n+4 : ℕ)) - 1 / 30 * (2^(n+6) / (n+6 : ℕ)) := by
  let p (k : ℕ) (c u : ℝ) := c * u^k
  have hi (k : ℕ) (c : ℝ) : IntervalIntegrable (p k c) volume 0 2 :=
    (show Continuous (p k c) by unfold p; fun_prop).intervalIntegrable _ _
  have hid : (fun u : ℝ => u^n * gP u) =
      fun u => p n (16/15) u - p (n+2) (4/3) u + p (n+3) (2/3) u - p (n+5) (1/30) u := by
    funext u
    simp only [p, gP, pow_add]
    ring
  rw [hid, intervalIntegral.integral_sub (((hi _ _).sub (hi _ _)).add (hi _ _)) (hi _ _),
    intervalIntegral.integral_add ((hi _ _).sub (hi _ _)) (hi _ _),
    intervalIntegral.integral_sub (hi _ _) (hi _ _)]
  simp [p, intervalIntegral.integral_const_mul, integral_pow, Nat.add_assoc]
  ring_nf

/-- The first three positive moments give the constants in the interpolation errors. -/
theorem kernel_small_moments :
    (∫ u in (0 : ℝ)..2, u * gP u) = 16 / 35 ∧
    (∫ u in (0 : ℝ)..2, u^2 * gP u) = 16 / 45 ∧
    (∫ u in (0 : ℝ)..2, u^3 * gP u) = 64 / 189 := by
  have h₁ := kernel_moment_integral 1
  have h₂ := kernel_moment_integral 2
  have h₃ := kernel_moment_integral 3
  norm_num at h₁ h₂ h₃
  exact ⟨h₁, h₂, h₃⟩

/-- The primitive is nonnegative and no larger than the integration length times the bound. -/
theorem expPrimitive_bounds {x u E : ℝ} (hu : 0 ≤ u)
    (hE : ∀ v ∈ Icc (0 : ℝ) u, Real.exp (-x * v) ≤ E) :
    0 ≤ expPrimitive x u ∧ expPrimitive x u ≤ E * u := by
  have hci : IntervalIntegrable (fun v : ℝ => Real.exp (-x * v)) volume 0 u :=
    (show Continuous (fun v : ℝ => Real.exp (-x * v)) by fun_prop).intervalIntegrable _ _
  refine ⟨intervalIntegral.integral_nonneg hu (fun v _ => (Real.exp_pos _).le), ?_⟩
  have h := intervalIntegral.integral_mono_on hu hci intervalIntegrable_const hE
  simpa [expPrimitive, mul_comm] using h

/-- The imaginary-axis real part is bounded in absolute value by the kernel mass. -/
theorem abs_V_zero_le (t : ℝ) : |V 0 t| ≤ 8 / 9 := by
  have hfi : IntervalIntegrable (fun u => gP u * Real.cos (t * u)) volume 0 2 :=
    (show Continuous (fun u => gP u * Real.cos (t * u)) by unfold gP; fun_prop).intervalIntegrable _ _
  have h0 := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    ((show Continuous (fun u => -gP u) from gP_cont.neg).intervalIntegrable 0 2) hfi (fun u hu => by
      simpa only [mul_neg, mul_one] using
        mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (t*u)) (gP_nonneg u hu.1 hu.2))
  have h1 := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 2)
    hfi (gP_cont.intervalIntegrable 0 2) (fun u hu => by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (Real.cos_le_one (t*u)) (gP_nonneg u hu.1 hu.2))
  rw [intervalIntegral.integral_neg, gP_integral, ← V_zero] at h0
  rw [gP_integral, ← V_zero] at h1
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- The exponential on the left rectangle is bounded by thirteen. -/
theorem left_exp_bound {x v : ℝ} (hx : -(5/4 : ℝ) ≤ x) (hv : v ∈ Icc (0 : ℝ) 2) :
    Real.exp (-x * v) ≤ 13 := by
  have h : -x * v ≤ 5 / 2 := calc
    _ ≤ (5/4) * v := mul_le_mul_of_nonneg_right (by linarith) hv.1
    _ ≤ _ := by linarith [hv.2]
  refine (Real.exp_le_exp.mpr h).trans ?_
  have hpow : (Real.exp (5/2 : ℝ))^2 = (Real.exp 1)^5 := by
    rw [← Real.exp_nat_mul _ 2, ← Real.exp_nat_mul _ 5]
    norm_num
  have h₁ : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  have h₂ := pow_le_pow_left₀ (Real.exp_pos 1).le h₁ 5
  have h₃ : (Real.exp (5/2 : ℝ))^2 ≤ (13 : ℝ)^2 := by rw [hpow]; exact h₂.trans (by norm_num)
  exact (sq_le_sq₀ (Real.exp_pos _).le (by norm_num)).mp h₃

private theorem weighted_exp_chord (v A C l r s E : ℝ) (hlr : l ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) (hC : 0 ≤ C) (hA : A ≤ C) (hE0 : 0 ≤ E)
    (hE : ∀ z ∈ Icc l r, Real.exp (-z * v) ≤ E) :
    (1 - s) * (A * Real.exp (-l*v)) + s * (A * Real.exp (-r*v)) ≤
      A * Real.exp (-((1-s)*l+s*r)*v) + (C*E*(r-l)^2/8) * v^2 := by
  have hz (z : ℝ) : HasDerivAt (fun q : ℝ => -q*v) (-v) z := by
    simpa using ((hasDerivAt_id z).neg).mul_const v
  have h := chord_le_of_second_deriv
    (f := fun z => A * Real.exp (-z*v))
    (f' := fun z => (-A*v) * Real.exp (-z*v))
    (f'' := fun z => A * v^2 * Real.exp (-z*v))
    (c := C * E * v^2) hlr hs (by positivity)
    (fun z _ => by
      convert (hz z).exp.const_mul A using 1
      ring)
    (fun z _ => by
      convert (hz z).exp.const_mul (-A*v) using 1
      ring)
    (fun z hz => calc
      _ ≤ C * v^2 * Real.exp (-z*v) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
          (Real.exp_pos _).le
      _ ≤ C * v^2 * E := mul_le_mul_of_nonneg_left (hE z hz) (by positivity)
      _ = _ := by ring)
  convert h using 1
  ring

/-- The loss of interpolation in the real coordinate follows by integrating the exponential chord. -/
theorem deflated_real_chord {l r s E t : ℝ} (hlr : l ≤ r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hE0 : 0 ≤ E) (hE : ∀ z ∈ Icc l r, ∀ v ∈ Icc (0 : ℝ) 2, Real.exp (-z*v) ≤ E) :
    (1-s) * deflatedTransform l t + s * deflatedTransform r t ≤
      deflatedTransform ((1-s)*l+s*r) t + (E * (1024 / 5103)) * (r-l)^2 / 8 := by
  let A (u : ℝ) := gP u * (V 0 t - (8/9) * Real.cos (t*u))
  let D : ℝ := (2 * (8/9) * E * (r-l)^2 / 8) / 3
  have hA : Continuous A := by unfold A gP; fun_prop
  have hi (z : ℝ) : IntervalIntegrable (fun u => A u * expPrimitive z u) volume 0 2 :=
    (hA.mul (continuous_expPrimitive z)).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun u => D * (u^3 * gP u)) volume 0 2 :=
    (show Continuous (fun u => D * (u^3 * gP u)) by unfold gP; fun_prop).intervalIntegrable _ _
  have pointwise (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) :
      (1-s) * (A u * expPrimitive l u) + s * (A u * expPrimitive r u) ≤
        A u * expPrimitive ((1-s)*l+s*r) u + D * (u^3 * gP u) := by
    have hgp := gP_nonneg u hu.1 hu.2
    have hAu : A u ≤ 2 * (8/9) * gP u := by
      have hbr : V 0 t - (8/9) * Real.cos (t*u) ≤ 2 * (8/9) :=
        by linarith [(abs_le.mp (abs_V_zero_le t)).2, Real.neg_one_le_cos (t*u)]
      calc
        _ ≤ gP u * (2 * (8/9)) := mul_le_mul_of_nonneg_left hbr hgp
        _ = _ := by ring
    have hj (z : ℝ) : IntervalIntegrable (fun v => A u * Real.exp (-z*v)) volume 0 u :=
      (show Continuous (fun v => A u * Real.exp (-z*v)) by fun_prop).intervalIntegrable _ _
    have hjd (c : ℝ) : IntervalIntegrable (fun v : ℝ => c * v^2) volume 0 u :=
      (show Continuous (fun v : ℝ => c * v^2) by fun_prop).intervalIntegrable _ _
    have h := interval_chord_le hu.1 (hj l) (hj r) (hj _) (hjd _)
      (fun v hv => weighted_exp_chord v (A u) (2*(8/9)*gP u) l r s E hlr hs
        (by positivity) hAu hE0 (fun z hz => hE z hz v ⟨hv.1, hv.2.trans hu.2⟩))
    have hpow : (∫ v in (0 : ℝ)..u, v^2) = u^3/3 := by
      rw [integral_pow]
      norm_num
    simp only [intervalIntegral.integral_const_mul, hpow] at h
    convert h using 1
    · simp only [expPrimitive]
    · simp only [expPrimitive, D]
      ring
  have h := interval_chord_le (by norm_num : (0:ℝ) ≤ 2) (hi l) (hi r) (hi _) hd pointwise
  simp only [intervalIntegral.integral_const_mul, kernel_small_moments.2.2] at h
  have hH (x : ℝ) : (∫ u in (0 : ℝ)..2, A u * expPrimitive x u) = deflatedTransform x t := by
    unfold deflatedTransform
    apply intervalIntegral.integral_congr
    intro u _
    unfold A
    ring
  simpa only [hH, show D * (64/189) = E * (1024/5103) * (r-l)^2 / 8 by unfold D; ring] using h

private theorem signed_cos_chord {l r s : ℝ} (u e : ℝ) (he : |e| ≤ 1) (hlr : l ≤ r)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1-s) * (e * Real.cos (l*u)) + s * (e * Real.cos (r*u)) ≤
      e * Real.cos (((1-s)*l+s*r)*u) + u^2 * (r-l)^2 / 8 := by
  refine chord_le_of_second_deriv
    (f := fun z => e * Real.cos (z*u))
    (f' := fun z => (-e*u) * Real.sin (z*u))
    (f'' := fun z => (-e * Real.cos (z*u)) * u^2)
    hlr hs (sq_nonneg u) ?_ ?_ ?_
  · intro z _
    convert (((hasDerivAt_id z).mul_const u).cos).const_mul e using 1
    · rfl
    · simp
      ring
  · intro z _
    convert (((hasDerivAt_id z).mul_const u).sin).const_mul (-e*u) using 1
    · rfl
    · simp
      ring
  · intro z _
    have h : -e * Real.cos (z*u) ≤ 1 := calc
      _ ≤ |-e * Real.cos (z*u)| := le_abs_self _
      _ ≤ 1 := by
        rw [abs_mul, abs_neg]
        simpa only [one_mul] using
          (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans
            (by simpa only [one_mul] using Real.abs_cos_le_one (z*u))
    simpa using mul_le_mul_of_nonneg_right h (sq_nonneg u)

private theorem V_zero_chord {l r s : ℝ} (hlr : l ≤ r) (hs : s ∈ Icc (0 : ℝ) 1) :
    (1-s) * V 0 l + s * V 0 r ≤ V 0 ((1-s)*l+s*r) + (16/45) * (r-l)^2 / 8 := by
  have hi (z : ℝ) : IntervalIntegrable (fun u => gP u * Real.cos (z*u)) volume 0 2 :=
    (show Continuous (fun u => gP u * Real.cos (z*u)) by unfold gP; fun_prop).intervalIntegrable _ _
  have hd : IntervalIntegrable (fun u => ((r-l)^2/8) * (u^2 * gP u)) volume 0 2 :=
    (show Continuous (fun u => ((r-l)^2/8) * (u^2 * gP u)) by unfold gP; fun_prop).intervalIntegrable _ _
  have h := interval_chord_le (by norm_num : (0:ℝ) ≤ 2) (hi l) (hi r) (hi ((1-s)*l+s*r)) hd
    (fun u hu => by
      have h := mul_le_mul_of_nonneg_left (signed_cos_chord u 1 (by norm_num) hlr hs)
        (gP_nonneg u hu.1 hu.2)
      simp only [one_mul] at h
      convert h using 1 <;> ring)
  rw [← V_zero, ← V_zero, ← V_zero, intervalIntegral.integral_const_mul, kernel_small_moments.2.1] at h
  convert h using 1
  ring

/-- The loss of frequency interpolation is bounded by the first three kernel moments. -/
theorem deflated_frequency_chord {l r s E x : ℝ} (hlr : l ≤ r) (hs : s ∈ Icc (0 : ℝ) 1)
    (hE : ∀ v ∈ Icc (0 : ℝ) 2, Real.exp (-x*v) ≤ E) :
    (1-s) * deflatedTransform x l + s * deflatedTransform x r ≤
      deflatedTransform x ((1-s)*l+s*r) + (E * (2816 / 6075)) * (r-l)^2 / 8 := by
  let W (u : ℝ) := gP u * expPrimitive x u
  let D : ℝ := E * (r-l)^2 / 8
  have hW : Continuous W := gP_cont.mul (continuous_expPrimitive x)
  have hi (z : ℝ) : IntervalIntegrable (fun u => W u * (V 0 z - 8/9 * Real.cos (z*u))) volume 0 2 :=
    (hW.mul (show Continuous (fun u => V 0 z - 8/9 * Real.cos (z*u)) by fun_prop))
      |>.intervalIntegrable _ _
  have hd₁ : Continuous (fun u => (16/45) * (u * gP u)) := by unfold gP; fun_prop
  have hd₃ : Continuous (fun u => (8/9) * (u^3 * gP u)) := by unfold gP; fun_prop
  have hd : IntervalIntegrable (fun u => D * ((16/45) * (u*gP u) + (8/9) * (u^3*gP u))) volume 0 2 :=
    ((hd₁.add hd₃).const_mul D).intervalIntegrable _ _
  have pointwise (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) :
      (1-s) * (W u * (V 0 l - 8/9 * Real.cos (l*u))) +
      s * (W u * (V 0 r - 8/9 * Real.cos (r*u))) ≤
      W u * (V 0 ((1-s)*l+s*r) - 8/9 * Real.cos (((1-s)*l+s*r)*u)) +
      D * ((16/45) * (u*gP u) + (8/9) * (u^3*gP u)) := by
    have hgp := gP_nonneg u hu.1 hu.2
    obtain ⟨hq₀, hq⟩ := expPrimitive_bounds hu.1 (fun v hv => hE v ⟨hv.1, hv.2.trans hu.2⟩)
    have hw₀ : 0 ≤ W u := mul_nonneg hgp hq₀
    have hw : W u ≤ E * (u * gP u) := by
      calc
        _ ≤ gP u * (E * u) := mul_le_mul_of_nonneg_left hq hgp
        _ = _ := by ring
    have ht := V_zero_chord hlr hs
    have hc := signed_cos_chord u (-1) (by norm_num) hlr hs
    have hmix :
        (1-s) * (V 0 l - 8/9 * Real.cos (l*u)) + s * (V 0 r - 8/9 * Real.cos (r*u)) ≤
        V 0 ((1-s)*l+s*r) - 8/9 * Real.cos (((1-s)*l+s*r)*u) +
          (16/45 + (8/9) * u^2) * (r-l)^2 / 8 := by
      linarith only [ht, hc]
    have h := mul_le_mul_of_nonneg_left hmix hw₀
    have hLoss := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ (16/45 + (8/9) * u^2) * (r-l)^2 / 8 by positivity)
    unfold D
    linarith only [h, hLoss]
  have h := interval_chord_le (by norm_num : (0:ℝ) ≤ 2) (hi l) (hi r) (hi _) hd pointwise
  change (1-s) * deflatedTransform x l + s * deflatedTransform x r ≤
    deflatedTransform x ((1-s)*l+s*r) + _ at h
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hd₁.intervalIntegrable _ _) (hd₃.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    kernel_small_moments.1, kernel_small_moments.2.2] at h
  convert h using 1
  unfold D
  ring

end LeanLab.Pintz2018.MiddleFrequency853
