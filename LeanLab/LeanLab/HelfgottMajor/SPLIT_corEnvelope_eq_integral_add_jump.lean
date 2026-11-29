import LeanLab.HelfgottMajor.Prep1121TailRepair

namespace LeanLab.HelfgottMajor.Decomp269c

open Real MeasureTheory Set Prep1121TailRepair SplitGaussian123

/-- LEAF. Class MEDIUM. The envelope of P0014 display 4.34 on page 41 equals
the integral of its two branch derivatives plus the atom at the crossover.
This is the scalar input to the layer conversion in display 4.27 on page 38. -/
theorem corEnvelope_eq_integral_add_jump (δ t : ℝ) (hδ : δ ≠ 0) (ht : 0 ≤ t) :
    let c := (3 / 2 : ℝ) * (π * δ) ^ 2
    let E : ℝ → ℝ := fun x => exp (-0.1598 * x)
    let G : ℝ → ℝ := fun x => exp (-0.1065 * (x / (π * |δ|)) ^ 2)
    corEnvelope δ t =
      (∫ x in Ioi t, if x < c then
        0.213 * x / (π * |δ|) ^ 2 * G x
        else 0.1598 * E x) + (if t < c then G c - E c else 0) := by
  dsimp only
  let c := (3 / 2 : ℝ) * (π * δ) ^ 2
  let E : ℝ → ℝ := fun x => exp (-0.1598 * x)
  let G : ℝ → ℝ := fun x => exp (-0.1065 * (x / (π * |δ|)) ^ 2)
  let gE : ℝ → ℝ := fun x => 0.1598 * E x
  let gG : ℝ → ℝ := fun x => 0.213 * x / (π * |δ|) ^ 2 * G x
  let g : ℝ → ℝ := fun x => if x < c then gG x else gE x
  change corEnvelope δ t = (∫ x in Ioi t, g x) + (if t < c then G c - E c else 0)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hED : tailEnvDeriv 0 = gE := by
    funext x
    simp [tailEnvDeriv, gE, E]
  have hE {x : ℝ} (hx : 0 ≤ x) :
      IntegrableOn gE (Ioi x) ∧ E x = ∫ y in Ioi x, gE y := by
    have H := tailEnv_eq_integral 0 hx
    rw [hED] at H
    simpa [tailEnv, E] using H
  have hGD : tailEnvDeriv δ = gE + gG := by
    funext x
    simp only [tailEnvDeriv, hδ, ite_false, Pi.add_apply, gE, gG, E, G]
    norm_num1
    rfl
  have hG {x : ℝ} (hx : 0 ≤ x) :
      IntegrableOn gG (Ioi x) ∧ G x = ∫ y in Ioi x, gG y := by
    obtain ⟨hg, hval⟩ := tailEnv_eq_integral δ hx
    obtain ⟨he, hEeq⟩ := hE hx
    rw [hGD] at hg hval
    have hgi : IntegrableOn gG (Ioi x) := by simpa using hg.sub he
    refine ⟨hgi, ?_⟩
    change tailEnv δ x = ∫ y in Ioi x, gE y + gG y at hval
    rw [integral_add he hgi, ← hEeq] at hval
    simp only [tailEnv, hδ, ite_false] at hval
    change E x + G x = E x + _ at hval
    exact add_left_cancel hval
  rw [corEnvelope, abs_of_nonneg ht]
  by_cases htc : t < c
  · have hbranch : exp (-0.1065 * (t / (π * δ)) ^ 2) = G t := by
      dsimp [G]
      simp only [div_pow, mul_pow, sq_abs]
    rw [ite_eq_left htc, ite_eq_left htc, hbranch]
    have hdecomp : Ioo t c ∪ Ici c = Ioi t := by
      ext x
      constructor
      · rintro (hx | hx)
        · exact hx.1
        · exact htc.trans_le hx
      · intro hx
        exact if hxc : x < c then Or.inl ⟨hx, hxc⟩ else Or.inr (le_of_not_gt hxc)
    have hd : Disjoint (Ioo t c) (Ici c) :=
      disjoint_left.mpr fun _ hx hy => hx.2.not_ge hy
    have hEG : EqOn g gE (Ici c) := fun x hx => ite_eq_right (not_lt_of_ge hx)
    have hGG : EqOn g gG (Ioo t c) := fun x hx => ite_eq_left hx.2
    have hec : IntegrableOn gE (Ici c) := by
      simpa [integrableOn_Ici_iff_integrableOn_Ioi] using (hE hc).1
    have hgc : IntegrableOn gG (Ici c) := by
      simpa [integrableOn_Ici_iff_integrableOn_Ioi] using (hG hc).1
    have hgt : IntegrableOn gG (Ioo t c) := (hG ht).1.mono_set Ioo_subset_Ioi_self
    have hsum : (∫ x in Ioi t, g x) + (G c - E c) =
        (∫ x in Ioo t c, gG x) + G c := by
      rw [← hdecomp, setIntegral_union hd measurableSet_Ici
        (hgt.congr_fun (fun x hx => (hGG hx).symm) measurableSet_Ioo)
        (hec.congr_fun (fun x hx => (hEG hx).symm) measurableSet_Ici),
        setIntegral_congr_fun measurableSet_Ioo hGG,
        setIntegral_congr_fun measurableSet_Ici hEG,
        integral_Ici_eq_integral_Ioi, ← (hE hc).2]
      ring
    rw [hsum, (hG ht).2, ← hdecomp, setIntegral_union hd measurableSet_Ici hgt hgc,
      integral_Ici_eq_integral_Ioi, ← (hG hc).2]
  · rw [ite_eq_right htc, ite_eq_right htc, add_zero]
    change E t = ∫ x in Ioi t, g x
    rw [(hE ht).2]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx =>
      (ite_eq_right (not_lt_of_ge ((le_of_not_gt htc).trans hx.le))).symm

end LeanLab.HelfgottMajor.Decomp269c
