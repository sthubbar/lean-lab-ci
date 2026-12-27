import LeanLab.HelfgottMajor.DecompF9945

/-!
Split of the sealed target statement of `HelfgottMajor/DecompF9945.lean`.

The lower contour integral is truncated at
`min (|im s| / (2 * π * |δ|)) (5 / 4 * sqrt |im s|)`, while the rotated ray
integral runs from `0` to `r`.  Four strictly easier steps are separated here.
The first is the exact truncated contour shift: the difference of the two target
integrals equals the initial ray remainder plus the saddle integral minus the real
segment between the cutoff and the real endpoint.  The second bounds the initial
ray remainder, the third bounds the saddle integral, and the fourth bounds the cut
real segment.  The assembly adds the three bounds and the exact identity.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp511a
open Real SplitGaussian123 Filter
open scoped Topology
/-- LEAF. Step one of four: the truncated contour shift identity. The real
integral from `0` to the cutoff is the initial ray integral plus the saddle integral
minus the real segment from the cutoff to the real endpoint, by the contour shift and
the split of the positive real line at the cutoff and at the real endpoint. Subtracting
the rotated ray integral of length `r` turns the initial ray into a ray remainder.
This is an identity, not an estimate. -/
theorem leaf_truncated_contour_shift (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hspos : 0 < s.im)
    (hr : 0 < r) (hXpos : 0 < min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)) (hXb : min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) ≤ LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im) :
    (∫ x : ℝ in Set.Ioc (0 : ℝ) (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)),
        (x : ℂ) ^ (s - 1) * ((exp (-x ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * x))) -
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t) =
    (LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s -
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)) +
      LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s -
      ∫ x : ℝ in Set.Ioc (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)) (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s x := by
  set X : ℝ := min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) with hXdef
  set b : ℝ := LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im with hbdef
  have hτ : 0 < |s.im| := abs_pos.mpr (ne_of_gt hspos)
  have hA : 0 < |s.im| / (2 * π * |δ|) := lt_of_lt_of_le hXpos (min_le_left _ _)
  have hδ : δ ≠ 0 := by
    intro h
    rw [h] at hA
    simp at hA
  have hXpos' : 0 < X := hXpos
  have hbpos : 0 < b := lt_of_lt_of_le hXpos' hXb
  let f : ℝ → ℂ := fun x => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s x
  have hf : MeasureTheory.IntegrableOn f (Set.Ioi (0 : ℝ)) := by
    simpa only [f, LeanLab.HelfgottMajor.Decomp639Contour.contourKernel_real,
      smul_eq_mul] using
      LeanLab.HelfgottMajor.Decomp511b.twisted_mellin_integrable δ s hσ0
  have hf1 : MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) X) :=
    hf.mono_set (fun y hy => hy.1)
  have hf2 : MeasureTheory.IntegrableOn f (Set.Ioc X b) :=
    hf.mono_set (fun y hy => lt_trans hXpos' hy.1)
  have hf3 : MeasureTheory.IntegrableOn f (Set.Ioi b) :=
    hf.mono_set (fun y hy => lt_trans hbpos hy)
  have hf12 : MeasureTheory.IntegrableOn f (Set.Ioc (0 : ℝ) X ∪ Set.Ioc X b) :=
    hf.mono_set (fun y hy => by
      rcases hy with hy | hy
      · exact hy.1
      · exact lt_trans hXpos' hy.1)
  have hD12 : Disjoint (Set.Ioc (0 : ℝ) X) (Set.Ioc X b) :=
    Set.disjoint_left.mpr (fun y hy1 hy2 => by
      simp only [Set.mem_Ioc] at hy1 hy2
      linarith [hy1.2, hy2.1])
  have hD3 : Disjoint (Set.Ioc (0 : ℝ) X ∪ Set.Ioc X b) (Set.Ioi b) :=
    Set.disjoint_left.mpr (fun y hy h3 => by
      simp only [Set.mem_Ioi] at h3
      rcases hy with hy | hy
      · simp only [Set.mem_Ioc] at hy
        linarith [h3, hy.2]
      · simp only [Set.mem_Ioc] at hy
        linarith [h3, hy.2])
  have hU : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) X ∪ Set.Ioc X b ∪ Set.Ioi b := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_Ioi] at hy
      by_cases hyX : y ≤ X
      · left; left; exact ⟨hy, hyX⟩
      · push_neg at hyX
        by_cases hyb : y ≤ b
        · left; right; exact ⟨hyX, hyb⟩
        · right; push_neg at hyb; exact hyb
    · intro hy
      rcases hy with (hy | hy) | hy
      · exact hy.1
      · exact lt_trans hXpos' hy.1
      · exact lt_trans hbpos hy
  have hsplit_int : (∫ y in Set.Ioi (0 : ℝ), f y) =
      (∫ y in Set.Ioc (0 : ℝ) X, f y) + (∫ y in Set.Ioc X b, f y) +
        (∫ y in Set.Ioi b, f y) := by
    rw [hU,
      MeasureTheory.setIntegral_union hD3 measurableSet_Ioi hf12 hf3,
      MeasureTheory.setIntegral_union hD12 measurableSet_Ioc hf1 hf2]
  have hmellin : gaussianMellin δ s = ∫ x : ℝ in Set.Ioi (0 : ℝ), f x := by
    simp only [f, SplitGaussian123.gaussianMellin, mellin, smul_eq_mul,
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel_real]
  have hshift := LeanLab.HelfgottMajor.Decomp639Contour.contour_shift_positive_re
    δ s hσ0 hδ hτ
  have hshift' : gaussianMellin δ s =
      LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s +
        LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s +
        (∫ x : ℝ in Set.Ioi b, f x) := by
    rw [hshift]
    congr 1
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact (LeanLab.HelfgottMajor.Decomp639Contour.contourKernel_real δ s x).symm
  have h1 : gaussianMellin δ s =
      (∫ y in Set.Ioc (0 : ℝ) X, f y) + (∫ y in Set.Ioc X b, f y) +
        (∫ y in Set.Ioi b, f y) := hmellin.trans hsplit_int
  have h2 : (∫ y in Set.Ioc (0 : ℝ) X, f y) + (∫ y in Set.Ioc X b, f y) +
        (∫ y in Set.Ioi b, f y) =
      LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s +
        LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s +
        (∫ y in Set.Ioi b, f y) := h1.symm.trans hshift'
  have h3 := congrArg (fun z : ℂ => z - ∫ y in Set.Ioi b, f y) h2
  simp only [add_sub_cancel_right] at h3
  have hreal : (∫ y in Set.Ioc (0 : ℝ) X, f y) =
      LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s +
        LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s -
        (∫ y in Set.Ioc X b, f y) := by
    rw [← h3]
    ring
  have hrealK : (∫ y in Set.Ioc (0 : ℝ) X, f y) =
      ∫ x : ℝ in Set.Ioc (0 : ℝ) X,
        (x : ℂ) ^ (s - 1) * ((exp (-x ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * x)) := by
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    exact LeanLab.HelfgottMajor.Decomp639Contour.contourKernel_real δ s x
  rw [← hrealK, hreal]
  ring

/-- LEAF. Step two of four: the initial ray remainder. The initial ray integral
minus the rotated ray integral of length `r` is the signed difference of two truncated
ray integrals. This leaf bounds only that ray remainder by one eighth of the central
saddle term; it says nothing about the real segment or the saddle integral. -/
theorem leaf_initial_ray_residual_bound (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im)
    (hr : 0 < r) (hrs : r ≤ sqrt |s.im|)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s -
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t))‖ ≤
      (1 / 8 : ℝ) *
        (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)) := by
  sorry

/-- LEAF. Step three of four: the saddle integral bound. The limacon saddle
integral is bounded by the same central saddle coefficient and exponential as the
target, with a factor of three quarters. This leaf involves only the saddle integral
and none of the real or ray integrals. -/
theorem leaf_saddle_piece_bound (δ : ℝ) (s : ℂ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) :
    ‖LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s‖ ≤
      (3 / 4 : ℝ) *
        (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)) := by
  sorry

/-- LEAF. Step four of four: the cut real segment bound. The real contour
integral between the cutoff and the real endpoint is bounded by one eighth of the
central saddle term. This leaf bounds only the cut segment and says nothing about the
saddle path or the rotated ray. -/
theorem leaf_cut_segment_bound (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im)
    (hr : 0 < r) (hrs : r ≤ sqrt |s.im|)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖∫ x : ℝ in Set.Ioc (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)) (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s x‖ ≤
      (1 / 8 : ℝ) *
        (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)) := by
  sorry

/-- Assembly of the four leaves. The truncated contour shift rewrites the target
difference as the initial ray remainder plus the saddle integral minus the cut real
segment, the triangle inequality bounds its norm by the sum of the three norms, the
three leaf estimates bound those norms by one eighth, three quarters and one eighth of
the central saddle term, and those fractions add to one. The proof uses only the four
leaves above and does not use the target statement. -/
theorem leaf_saddle_bound_split (δ : ℝ) (s : ℂ) (r : ℝ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im)
    (hr : 0 < r) (hrs : r ≤ sqrt |s.im|)
    (hexp : 0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|) :
    ‖(∫ x : ℝ in Set.Ioc (0 : ℝ) (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)),
        (x : ℂ) ^ (s - 1) * ((exp (-x ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * x)))
      - (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
      mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  have hδ : δ ≠ 0 := by
    intro h
    simp [h] at hsign
  have hτpos : 0 < |s.im| := abs_pos.mpr (ne_of_gt hspos)
  have hX1 : 0 < |s.im| / (2 * π * |δ|) := by
    apply div_pos hτpos
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (abs_pos.mpr hδ)
  have hX2 : 0 < 5 / 4 * sqrt |s.im| := by
    exact mul_pos (by norm_num) (sqrt_pos.mpr hτpos)
  have hXpos : 0 < min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) := lt_min hX1 hX2
  have hXb : min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|) ≤ LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im :=
    LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint_lower δ s.im hδ hτpos
  have hid := leaf_truncated_contour_shift δ s r hσ0 hspos hr hXpos hXb
  have hP := leaf_initial_ray_residual_bound δ s r hσ0 hσ1 ht hsign hspos hr hrs hexp
  have hS := leaf_saddle_piece_bound δ s hσ0 hσ1 ht hsign hspos
  have hQ := leaf_cut_segment_bound δ s r hσ0 hσ1 ht hsign hspos hr hrs hexp
  rw [hid]
  calc
    ‖(LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s -
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)) +
        LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s -
      ∫ x : ℝ in Set.Ioc (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)) (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s x‖ ≤
        ‖(LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s -
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)) +
        LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s‖ + ‖∫ x : ℝ in Set.Ioc (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)) (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s x‖ := norm_sub_le _ _
    _ ≤ (‖(LeanLab.HelfgottMajor.Decomp639Contour.initialIntegral δ s -
      (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
        (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
          LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t))‖ + ‖LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s‖) + ‖∫ x : ℝ in Set.Ioc (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)) (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im),
        LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s x‖ :=
      add_le_add (norm_add_le _ _) (le_refl _)
    _ ≤ ((1 / 8 : ℝ) * (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)) + (3 / 4 : ℝ) * (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|))) +
        (1 / 8 : ℝ) * (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)) :=
      add_le_add (add_le_add hP hS) hQ
    _ = mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by ring

end LeanLab.HelfgottMajor.Decomp511a
