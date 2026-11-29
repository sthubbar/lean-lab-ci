import Mathlib

/-!
The convex exponential tail bound from Helfgott Part IV page 436.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookConvexTail436

open MeasureTheory Set

/-- Lemma 16.12 of Helfgott Part IV, page 436.
The amplitude is nonnegative as required by the first comparison in the proof. -/
theorem convex_tail_integral_bound {x d₂ d_g : ℝ} (f₁ f₂ g : ℝ → ℝ)
    (hmono : AntitoneOn f₁ (Ici x)) (h₁ : ∀ t ∈ Ici x, 0 ≤ f₁ t)
    (h₂ : ∀ t ∈ Ici x, 0 < f₂ t)
    (hconc : ConcaveOn ℝ (Ici x) (fun t => Real.log (f₂ t)))
    (hconv : ConvexOn ℝ (Ici x) g)
    (h₂c : ContinuousOn f₂ (Ici x)) (hgc : ContinuousOn g (Ici x))
    (h₂d : HasDerivWithinAt f₂ d₂ (Ici x) x) (hgd : HasDerivWithinAt g d_g (Ici x) x)
    (hR : 0 < d_g - d₂ / f₂ x) :
    IntegrableOn (fun t => f₁ t * f₂ t * Real.exp (-g t)) (Ioi x) ∧
      (∫ t in Ioi x, f₁ t * f₂ t * Real.exp (-g t)) ≤
        f₁ x * f₂ x * Real.exp (-g x) / (d_g - d₂ / f₂ x) := by
  let R := d_g - d₂ / f₂ x
  let C := f₁ x * f₂ x * Real.exp (-g x)
  have hx : x ∈ Ici x := by simp
  have hRpos : 0 < R := hR
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (h₁ x hx) (h₂ x hx).le) (Real.exp_pos _).le
  have hsupp : ConvexOn ℝ (Ici x) (fun t => g t - Real.log (f₂ t)) := hconv.sub hconc
  have hd : HasDerivWithinAt (fun t => g t - Real.log (f₂ t)) R (Ici x) x :=
    hgd.sub (h₂d.log (h₂ x hx).ne')
  have hform (v : ℝ) (hv : v ∈ Ici x) :
      Real.exp (-(g v - Real.log (f₂ v))) = f₂ v * Real.exp (-g v) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log (h₂ v hv), Real.exp_neg, div_eq_mul_inv]
  have hpoint (t : ℝ) (ht : t ∈ Ioi x) :
      f₁ t * f₂ t * Real.exp (-g t) ≤ C * Real.exp (R * x) * Real.exp (-R * t) := by
    have ht' : t ∈ Ici x := Ioi_subset_Ici_self ht
    have hslope := hsupp.le_slope_of_hasDerivWithinAt hx ht' ht hd
    rw [slope_def_field] at hslope
    have hlin := (le_div_iff₀ (sub_pos.mpr ht)).mp hslope
    have hcmp : -(g t - Real.log (f₂ t)) ≤ -(g x - Real.log (f₂ x)) + R * x + -R * t := by
      linarith only [hlin]
    calc
      f₁ t * f₂ t * Real.exp (-g t) =
          f₁ t * Real.exp (-(g t - Real.log (f₂ t))) := by rw [hform t ht']; ring
      _ ≤ f₁ x * Real.exp (-(g t - Real.log (f₂ t))) :=
        mul_le_mul_of_nonneg_right (hmono hx ht' ht.le) (Real.exp_pos _).le
      _ ≤ f₁ x * Real.exp (-(g x - Real.log (f₂ x)) + R * x + -R * t) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp) (h₁ x hx)
      _ = C * Real.exp (R * x) * Real.exp (-R * t) := by
        rw [Real.exp_add, Real.exp_add, hform x hx]
        dsimp [C]
        ring
  have hbig : IntegrableOn (fun t => C * Real.exp (R * x) * Real.exp (-R * t)) (Ioi x) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hRpos) x).const_mul _
  have h₁m : AEMeasurable f₁ (volume.restrict (Ioi x)) :=
    aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (hmono.mono Ioi_subset_Ici_self)
  have h₂m : AEMeasurable f₂ (volume.restrict (Ioi x)) :=
    (h₂c.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  have hgm : AEMeasurable g (volume.restrict (Ioi x)) :=
    (hgc.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  have hm : AEStronglyMeasurable (fun t => f₁ t * f₂ t * Real.exp (-g t)) (volume.restrict (Ioi x)) :=
    ((h₁m.mul h₂m).mul (Real.continuous_exp.measurable.comp_aemeasurable hgm.neg)).aestronglyMeasurable
  have hsmall : IntegrableOn (fun t => f₁ t * f₂ t * Real.exp (-g t)) (Ioi x) := by
    refine hbig.mono' hm ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (h₁ t (Ioi_subset_Ici_self ht))
      (h₂ t (Ioi_subset_Ici_self ht)).le) (Real.exp_pos _).le)]
    exact hpoint t ht
  refine ⟨hsmall, ?_⟩
  calc
    (∫ t in Ioi x, f₁ t * f₂ t * Real.exp (-g t)) ≤
        ∫ t in Ioi x, C * Real.exp (R * x) * Real.exp (-R * t) :=
      setIntegral_mono_on hsmall hbig measurableSet_Ioi hpoint
    _ = C / R := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hRpos)]
      rw [neg_div_neg_eq, ← mul_div_assoc, mul_assoc, ← Real.exp_add]
      rw [show R * x + -R * x = 0 by ring, Real.exp_zero, mul_one]

/-- The printed Lemma 16.12 omits the sign condition on the amplitude.
At cutoff zero take the constant amplitude minus one and the second amplitude one.
The convex exponent is `g(t) = 2t + exp(-t) - 1` and the slope gap is one. -/
theorem convex_tail_printed_counterexample :
    IntegrableOn (fun t : ℝ => -(Real.exp (-(2 * t + Real.exp (-t) - 1)))) (Ioi 0) ∧
      -1 < ∫ t in Ioi (0 : ℝ), -(Real.exp (-(2 * t + Real.exp (-t) - 1))) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(2 * t + Real.exp (-t) - 1))
  let e : ℝ → ℝ := fun t => Real.exp (-t)
  have hlt (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : f t < e t := by
    have ht0 : 0 < t := ht
    apply Real.exp_lt_exp.mpr
    linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht0.ne')]
  have hE : IntegrableOn e (Ioi 0) := by
    simpa only [e, neg_one_mul] using (integrableOn_exp_mul_Ioi (a := -1) (by norm_num) 0)
  have hEm : (∫ t in Ioi 0, e t) = 1 := by
    simpa [e] using (integral_exp_mul_Ioi (a := -1) (by norm_num) 0)
  have hF : IntegrableOn f (Ioi 0) := by
    have hc : Continuous f := by dsimp [f]; fun_prop
    refine hE.mono' hc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t ht => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (hlt t ht).le
  have hpos : 0 < ∫ t in Ioi 0, e t - f t := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ (hE.sub hF)).2 ?_
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => sub_nonneg.mpr (hlt t ht).le)
    · have hs : Ioi (0 : ℝ) ⊆ Function.support (fun t => e t - f t) :=
        fun t ht => sub_ne_zero.mpr (hlt t ht).ne'
      exact (by simp : 0 < volume.restrict (Ioi (0 : ℝ)) (Ioi 0)).trans_le
        (measure_mono hs)
  refine ⟨hF.neg, ?_⟩
  rw [integral_sub hE hF, hEm] at hpos
  change -1 < ∫ t in Ioi 0, -f t
  rw [integral_neg]
  linarith

end LeanLab.HelfgottMajor.BookConvexTail436
