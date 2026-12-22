import LeanLab.BhowmikGrimmelt2026.Prop81MergedS10

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

/-- The change in the major part of display 4.4, page 14, is the integral
over the arcs added by increasing the cutoff. -/
theorem rMajor_cutoff_sub897 (X N : ℕ) {R P : ℝ} (hRP : R ≤ P) :
    rMajorS10 X P N - rMajorS10 X R N =
      ∫ α in Set.Ico (0 : ℝ) 1,
        Set.indicator ({α : ℝ | MajorArc X P α} \ {α : ℝ | MajorArc X R α})
          (fun α => Ssum X α ^ 2 * ee (-(N * α))) α := by
  let f : ℝ → ℂ := fun α => Ssum X α ^ 2 * ee (-(N * α))
  have hsub : {α : ℝ | MajorArc X R α} ⊆ {α : ℝ | MajorArc X P α} := by
    intro α hα
    obtain ⟨q, hq, hqR, a, ha, habs⟩ := hα
    refine ⟨q, hq, hqR.trans hRP, a, ha, habs.trans ?_⟩
    exact div_le_div_of_nonneg_right hRP (by positivity)
  have hfc : Continuous f :=
    ((continuous_Ssum150 X).pow 2).mul (continuous_ee150.comp (by fun_prop))
  have hi : IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
    (hfc.integrableOn_Icc (a := 0) (b := 1)).mono_set Set.Ico_subset_Icc_self
  unfold rMajorS10
  rw [Set.indicator_sdiff hsub]
  exact (integral_sub (hi.indicator (measurableSet_majorArc84 X P))
    (hi.indicator (measurableSet_majorArc84 X R))).symm

/-- Between two cutoffs, the change in the major part of display 4.4
is bounded by the prime sum energy in the added arcs. -/
theorem rMajor_cutoff_sub_le_energy897 (X N : ℕ) {R P : ℝ} (hRP : R ≤ P) :
    ‖rMajorS10 X P N - rMajorS10 X R N‖ ≤
      ∫ α in Set.Ico (0 : ℝ) 1,
        Set.indicator ({α : ℝ | MajorArc X P α} \ {α : ℝ | MajorArc X R α})
          (fun α => ‖Ssum X α‖ ^ 2) α := by
  rw [rMajor_cutoff_sub897 X N hRP]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ico
  intro α _
  by_cases hα : α ∈ {α : ℝ | MajorArc X P α} \ {α : ℝ | MajorArc X R α}
  · simp [Set.indicator_of_mem hα, norm_pow, norm_ee150]
  · simp [Set.indicator_of_notMem hα]

end LeanLab.BhowmikGrimmelt2026
