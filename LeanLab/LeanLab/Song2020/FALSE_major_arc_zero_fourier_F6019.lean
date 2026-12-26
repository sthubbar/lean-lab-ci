/-
FALSE witness for `major_arc_zero_fourier_F6019`.

The zero-frequency Fourier integral of the constant function one over the cosine
arc intersected with the unit interval is `1 / 2`, not `1`: on `(0, 1]` the set
where `cos (2 * pi * alpha)` is nonnegative has measure one half.
-/
import LeanLab.Song2020.SPLIT_major_arc_asymptotic_F6019

namespace LeanLab.Song2020.DecompF6019

open LeanLab.Song2020 LeanLab.Song2020.State1562

noncomputable section

private lemma majorArc_integral_half_k7q2 (n : ℕ) (hn : 0 < n) (y : ℝ) :
    (∫ α in majorArcSetF6019 n y ∩ Set.Ioc (0 : ℝ) 1, (1 : ℂ)) = (1 / 2 : ℂ) := by
  classical
  let M := majorArcSetF6019 n y
  let F : ℝ → ℂ := M.indicator (fun _ => (1 : ℂ))
  have hM : MeasurableSet M := majorArcSetF6019_measurable n y
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hper : Function.Periodic F 1 := by
    intro x
    have hx : x + 1 ∈ M ↔ x ∈ M := by
      change (0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * (x + 1))) ↔
        0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * x)
      rw [show 2 * Real.pi * (n : ℝ) * (x + 1) =
        2 * Real.pi * (n : ℝ) * x + ((n : ℤ) : ℝ) * (2 * Real.pi) by
          push_cast; ring]
      rw [Real.cos_add_int_mul_two_pi]
    by_cases hxmem : x ∈ M
    · simp [F, hxmem, hx.mpr hxmem]
    · have hxnot : x + 1 ∉ M := mt hx.mp hxmem
      simp [F, hxmem, hxnot]
  have hshift (d : ℝ) :
      (∫ α in (0 : ℝ)..1, F (α + d)) = ∫ α in (0 : ℝ)..1, F α := by
    rw [intervalIntegral.integral_comp_add_right]
    simpa only [zero_add, add_comm (1 : ℝ) d] using hper.intervalIntegral_add_eq d 0
  have hconvert :
      (∫ α in (0 : ℝ)..1, F α) =
        ∫ α in M ∩ Set.Ioc (0 : ℝ) 1, (1 : ℂ) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    unfold F
    rw [MeasureTheory.integral_indicator hM, MeasureTheory.Measure.restrict_restrict hM]
  rw [← hconvert]
  let d : ℝ := 1 / (2 * (n : ℝ))
  have hflip (x : ℝ) :
      Real.cos (2 * Real.pi * (n : ℝ) * (x + d)) =
        -Real.cos (2 * Real.pi * (n : ℝ) * x) := by
    rw [show 2 * Real.pi * (n : ℝ) * (x + d) =
        2 * Real.pi * (n : ℝ) * x + Real.pi by
      dsimp [d]; field_simp]
    exact Real.cos_add_pi _
  have hcountable : {x : ℝ | Real.cos (2 * Real.pi * (n : ℝ) * x) = 0}.Countable := by
    refine (Set.countable_range (fun j : ℤ =>
      ((2 * (j : ℝ) + 1) * Real.pi / 2) / (2 * Real.pi * (n : ℝ)))).mono ?_
    intro x hx
    obtain ⟨j, hj⟩ := Real.cos_eq_zero_iff.mp hx
    exact ⟨j, (div_eq_iff (by positivity : 2 * Real.pi * (n : ℝ) ≠ 0)).mpr
      (by linarith only [hj])⟩
  have hz : ∀ᵐ x : ℝ ∂(MeasureTheory.volume),
      Real.cos (2 * Real.pi * (n : ℝ) * x) ≠ 0 :=
    hcountable.ae_notMem MeasureTheory.volume
  have hsum : ∀ᵐ x : ℝ ∂(MeasureTheory.volume), F x + F (x + d) = (1 : ℂ) := by
    filter_upwards [hz] with x hx
    have hm : x ∈ M ↔ 0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * x) := Iff.rfl
    have hmd : x + d ∈ M ↔ 0 ≤ -Real.cos (2 * Real.pi * (n : ℝ) * x) := by
      change (0 ≤ Real.cos (2 * Real.pi * (n : ℝ) * (x + d))) ↔ _
      rw [hflip]
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · simp [F, mt hm.mp (not_le.mpr hneg), hmd.mpr (by linarith)]
    · simp [F, hm.mpr hpos.le, mt hmd.mp (by linarith)]
  have hI (a b : ℝ) : IntervalIntegrable F MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff]
    exact continuous_const.integrableOn_uIoc.indicator hM
  have hId : IntervalIntegrable (fun x => F (x + d)) MeasureTheory.volume 0 1 := by
    simpa using (hI (0 + d) (1 + d)).comp_add_right d
  have h := intervalIntegral.integral_congr_ae (a := (0 : ℝ)) (b := 1)
    (hsum.mono fun _ hx _ => hx)
  rw [intervalIntegral.integral_add (hI 0 1) hId, hshift] at h
  norm_num at h
  linear_combination h / 2

/-- The zero-frequency Fourier step of the split is false: the integral equals
`1 / 2`, not `1`. -/
theorem not_major_arc_zero_fourier_F6019 :
    ¬ (type_of% @major_arc_zero_fourier_F6019) := by
  intro h
  have h1 := h 1 (by norm_num) 0
  have he : (fun α : ℝ => eC (((0 : ℤ) : ℝ) * α)) = fun _ => (1 : ℂ) := by
    funext α
    simp [eC]
  rw [he] at h1
  have hhalf := majorArc_integral_half_k7q2 1 (by norm_num) 0
  rw [hhalf] at h1
  norm_num at h1

end

end LeanLab.Song2020.DecompF6019

#print axioms LeanLab.Song2020.DecompF6019.not_major_arc_zero_fourier_F6019
