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

/-- Algebraic core of the sharpened right speed bound: for `1 ≤ C0`, `C0 ^ 2 ≤ 2`
and `k = C0 - w`, the speed squared `1 + k ^ 2 / (1 - w ^ 2)` is at most `1 + C0 ^ 2`. -/
private theorem speed_algebra_right_q2v7x9 (C0 k w : ℝ)
    (hC0 : 1 ≤ C0) (hC0sq : C0 ^ 2 ≤ 2)
    (hw0 : 0 ≤ w) (hw2 : w ^ 2 ≤ 1 / 2) (hk : k = C0 - w) :
    k ^ 2 ≤ C0 ^ 2 * (1 - w ^ 2) := by
  subst hk
  have hC0pos : 0 ≤ C0 := by linarith
  have hA0 : 0 ≤ 1 + C0 ^ 2 := by positivity
  have h4 : (C0 ^ 2) ^ 2 ≤ 2 * C0 ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hC0sq (sq_nonneg C0)
    nlinarith [h]
  have h2 : (1 + C0 ^ 2) ^ 2 ≤ 8 * C0 ^ 2 := by
    have hu1 : 1 ≤ C0 ^ 2 := by nlinarith
    nlinarith [h4, hu1]
  have hsq : ((1 + C0 ^ 2) * w) ^ 2 ≤ (2 * C0) ^ 2 := by
    have h1 : ((1 + C0 ^ 2) * w) ^ 2 ≤ (1 + C0 ^ 2) ^ 2 * (1 / 2) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hw2 (sq_nonneg _)
    nlinarith [h1, h2]
  have hdiff : 0 ≤ 2 * C0 - (1 + C0 ^ 2) * w := by
    have hpos2 : 0 < 2 * C0 + (1 + C0 ^ 2) * w := by positivity
    have hprod : 0 ≤ (2 * C0 - (1 + C0 ^ 2) * w) * (2 * C0 + (1 + C0 ^ 2) * w) := by
      nlinarith [hsq]
    by_contra h
    push_neg at h
    have hneg : (2 * C0 - (1 + C0 ^ 2) * w) * (2 * C0 + (1 + C0 ^ 2) * w) < 0 :=
      mul_neg_of_neg_of_pos h hpos2
    linarith
  have hprod2 : 0 ≤ w * (2 * C0 - (1 + C0 ^ 2) * w) :=
    mul_nonneg hw0 hdiff
  nlinarith [hprod2]

/-- Algebraic core of the sharpened left speed bound: on the left half the point
`(k, w)` with `k + w = C0 = C * U + S` and `k` between `C0 - 1 / sqrt 2` and `C * U`
has `k ^ 2 + w ^ 2 ≤ 1`. -/
private theorem speed_algebra_left_q2v7x9 (C S U C0 k : ℝ)
    (hC0 : C0 = C * U + S)
    (hCS : C ^ 2 + S ^ 2 = 1)
    (hU0 : 0 ≤ U) (hU2 : U ^ 2 ≤ 1)
    (hC : 0 ≤ C)
    (hC0le : C0 ≤ Real.sqrt 2) (hC0ge : 1 ≤ C0)
    (hka : C0 - 1 / Real.sqrt 2 ≤ k)
    (hk0 : k ≤ C * U) :
    k ^ 2 + (C0 - k) ^ 2 ≤ 1 := by
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have htemp : C0 * Real.sqrt 2 ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left hC0le (le_of_lt hs2pos)
    simpa [hs2sq, mul_comm] using h
  have hhalf : C0 / 2 ≤ 1 / Real.sqrt 2 := by
    have hprod := div_le_div_of_nonneg_right hC0le (by norm_num : (0:ℝ) ≤ 2)
    have hsqrt2 : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      field_simp [hs2pos.ne']
      nlinarith [hs2sq]
    rw [hsqrt2] at hprod
    exact hprod
  have hka_le_half : C0 - 1 / Real.sqrt 2 ≤ C0 / 2 := by linarith
  by_cases hkcase : k ≤ C0 / 2
  · have hf_le : k ^ 2 + (C0 - k) ^ 2 ≤
        (C0 - 1 / Real.sqrt 2) ^ 2 + (C0 - (C0 - 1 / Real.sqrt 2)) ^ 2 := by
      have hmul : (k - (C0 - 1 / Real.sqrt 2)) *
          (k + (C0 - 1 / Real.sqrt 2) - C0) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos
        · linarith
        · linarith [hka_le_half, hkcase]
      nlinarith [hmul]
    have hf_ka_le : (C0 - 1 / Real.sqrt 2) ^ 2 +
        (C0 - (C0 - 1 / Real.sqrt 2)) ^ 2 ≤ 1 := by
      have hsimp : C0 - (C0 - 1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by ring
      rw [hsimp]
      have hinv_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        field_simp [hs2pos.ne']
        nlinarith [hs2sq]
      rw [hinv_sq]
      have htmp : C0 ^ 2 ≤ Real.sqrt 2 * C0 := by
        have h := mul_le_mul_of_nonneg_right hC0le (by linarith : 0 ≤ C0)
        nlinarith [h]
      have hcross : 2 * C0 * (1 / Real.sqrt 2) = Real.sqrt 2 * C0 := by
        field_simp [hs2pos.ne']
        nlinarith [hs2sq]
      nlinarith [htmp, hcross]
    linarith
  · push_neg at hkcase
    have hk_ge_half : C0 / 2 ≤ k := le_of_lt hkcase
    have hk0_ge_half : C0 / 2 ≤ C * U := le_trans hk_ge_half hk0
    have hf_k_le_k0 : k ^ 2 + (C0 - k) ^ 2 ≤ (C * U) ^ 2 + (C0 - C * U) ^ 2 := by
      have hmul : (k - C * U) * (k + C * U - C0) ≤ 0 := by
        apply mul_nonpos_of_nonpos_of_nonneg
        · linarith
        · linarith [hk_ge_half, hk0_ge_half]
      nlinarith [hmul]
    have hf_k0_le : (C * U) ^ 2 + (C0 - C * U) ^ 2 ≤ 1 := by
      have hw0 : C0 - C * U = S := by linarith
      rw [hw0]
      have hCU : (C * U) ^ 2 ≤ C ^ 2 := by
        rw [mul_pow]
        have h := mul_le_mul_of_nonneg_left hU2 (sq_nonneg C)
        simpa using h
      nlinarith [hCU, hCS]
    linarith

/-- `c0` lies in `[1, sqrt 2]`, `eta` is at least one, and the exact ratio
`(1 + 2 c0 ^ 2) / eta` is at most `0.86 * rho`. -/
private theorem eta_c0_data_q2v7x9 (ρ : ℝ) (hρ : 0 < ρ) :
    1 ≤ LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ∧
    LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2 ≤ 2 ∧
    1 ≤ LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ ∧
    0 < LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ ∧
    (1 + 2 * LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2) /
        LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ ≤ 0.86 * ρ := by
  have hv1 : 1 < LeanLab.HelfgottMajor.BookE.ups ρ :=
    LeanLab.HelfgottMajor.Decomp639Contour.ups_gt_one ρ hρ
  have hj0 : 0 ≤ Real.sqrt (1 + ρ ^ 2) := Real.sqrt_nonneg _
  have hj2 : Real.sqrt (1 + ρ ^ 2) ^ 2 = 1 + ρ ^ 2 := Real.sq_sqrt (by positivity)
  have hv2 : LeanLab.HelfgottMajor.BookE.ups ρ ^ 2 =
      (1 + Real.sqrt (1 + ρ ^ 2)) / 2 := by
    unfold LeanLab.HelfgottMajor.BookE.ups
    rw [Real.sq_sqrt (by positivity)]
  have hvv : 0 < LeanLab.HelfgottMajor.BookE.ups ρ ^ 2 - LeanLab.HelfgottMajor.BookE.ups ρ := by
    nlinarith
  have hQ0 := Real.sqrt_nonneg (2 * Real.sqrt (1 + ρ ^ 2) /
    (LeanLab.HelfgottMajor.BookE.ups ρ ^ 2 - LeanLab.HelfgottMajor.BookE.ups ρ))
  have hQ2 : Real.sqrt (2 * Real.sqrt (1 + ρ ^ 2) /
      (LeanLab.HelfgottMajor.BookE.ups ρ ^ 2 - LeanLab.HelfgottMajor.BookE.ups ρ)) ^ 2 =
      2 * Real.sqrt (1 + ρ ^ 2) /
        (LeanLab.HelfgottMajor.BookE.ups ρ ^ 2 - LeanLab.HelfgottMajor.BookE.ups ρ) :=
    Real.sq_sqrt (div_nonneg (by positivity) hvv.le)
  have hU0 := LeanLab.HelfgottMajor.Decomp639Contour.upsilon_pos ρ hρ
  have hU1 := LeanLab.HelfgottMajor.Decomp639Contour.upsilon_lt_one ρ hρ
  have ha2 : Real.sqrt (1 / 2 + 1 / (2 * LeanLab.HelfgottMajor.BookE.ups ρ)) ^ 2 =
      1 / 2 + 1 / (2 * LeanLab.HelfgottMajor.BookE.ups ρ) :=
    Real.sq_sqrt (by positivity)
  have hb2 : Real.sqrt (1 / 2 - 1 / (2 * LeanLab.HelfgottMajor.BookE.ups ρ)) ^ 2 =
      1 / 2 - 1 / (2 * LeanLab.HelfgottMajor.BookE.ups ρ) := by
    have hi : 1 / (2 * LeanLab.HelfgottMajor.BookE.ups ρ) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact Real.sq_sqrt (by linarith)
  have hη1 : 1 ≤ LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ :=
    LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta_ge_one_vars ρ
      (LeanLab.HelfgottMajor.BookE.ups ρ) (Real.sqrt (1 + ρ ^ 2))
      (LeanLab.HelfgottMajor.Decomp639Contour.upsilon ρ) _ hv1 hj0 hj2 hv2 hQ0 hQ2
  have hη : 0 < LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ := by linarith
  have hc0 : LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2 ≤ 2 :=
    LeanLab.HelfgottMajor.DQSaddleSegmentBound.c0_sq_le_two_vars _ _ _
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (by rw [ha2, hb2]; ring) hU0 hU1
  have hc0ge : 1 ≤ LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ :=
    LeanLab.HelfgottMajor.Decomp639Contour.c0_ge_one ρ hρ
  have h5 : (1 + 2 * LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2) /
      LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ ≤ 5 := by
    rw [div_le_iff₀ hη]
    have : LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2 ≤ 2 := hc0
    linarith
  have hsmall : (1 + 2 * LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2) /
      LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ ≤ 0.86 * ρ := by
    have hQ := LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta_bound ρ hρ
    have hmin := hQ.2
    by_cases hs : 0.86 * ρ ≤ 5
    · exact le_trans hmin (min_le_right _ _)
    · push_neg at hs
      linarith [h5]
  exact ⟨hc0ge, hc0, hη1, hη, hsmall⟩

/-- The elementary inequality `sqrt pi / 2 * sqrt (2 / 3) * sqrt (0.86) ≤ 3 / 4`. -/
private theorem const_C_le_q2v7x9 :
    Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt (0.86) ≤ (3 / 4 : ℝ) := by
  have hnonneg1 : 0 ≤ Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt (0.86) := by
    positivity
  have hnonneg2 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  apply (sq_le_sq₀ hnonneg1 hnonneg2).mp
  have hsq : (Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt (0.86)) ^ 2 =
      Real.pi / 2 ^ 2 * (2 / 3) * 0.86 := by
    rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  rw [hsq, show (3 / 4 : ℝ) ^ 2 = 9 / 16 by norm_num]
  nlinarith [LeanLab.HelfgottMajor.BookE.pi_hi]

/-- For `u ∈ [1, 2]`, `(sqrt 2 + sqrt (1 + u)) / (2 * sqrt (1 + 2 u)) ≤ sqrt (2 / 3)`. -/
private theorem f_bound_q2v7x9 (u : ℝ) (hu1 : 1 ≤ u) (hu2 : u ≤ 2) :
    (Real.sqrt 2 + Real.sqrt (1 + u)) / (2 * Real.sqrt (1 + 2 * u)) ≤
      Real.sqrt (2 / 3) := by
  have hL0 : 0 ≤ (Real.sqrt 2 + Real.sqrt (1 + u)) / (2 * Real.sqrt (1 + 2 * u)) := by
    positivity
  have hR0 : 0 ≤ Real.sqrt (2 / 3 : ℝ) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hL0 hR0).mp
  set p := Real.sqrt 2 * Real.sqrt (1 + u) with hpdef
  have hp2 : p ^ 2 = 2 * (1 + u) := by
    rw [hpdef, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  have hp_ge_two : 2 ≤ p := by
    rw [hpdef]
    have hs_ge : Real.sqrt 2 ≤ Real.sqrt (1 + u) := Real.sqrt_le_sqrt (by linarith)
    have hmul := mul_le_mul (le_refl (Real.sqrt 2)) hs_ge
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := by
      rw [← sq, Real.sq_sqrt (by norm_num)]
    rw [hsqrt2sq] at hmul
    exact hmul
  have hsqL : ((Real.sqrt 2 + Real.sqrt (1 + u)) / (2 * Real.sqrt (1 + 2 * u))) ^ 2 =
      ((Real.sqrt 2 + Real.sqrt (1 + u)) ^ 2) / (4 * (1 + 2 * u)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hsqR : (Real.sqrt (2 / 3 : ℝ)) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  rw [hsqL, hsqR]
  have hnum : (Real.sqrt 2 + Real.sqrt (1 + u)) ^ 2 = 3 + u + 2 * p := by
    rw [hpdef]
    push_cast
    rw [add_sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    ring
  rw [hnum]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 4 * (1 + 2 * u))]
  have hfac : 0 ≤ (p - 2) * (13 * p + 14) := by
    apply mul_nonneg
    · linarith
    · nlinarith
  nlinarith [hfac, hp2]

/-- Sharper arc-length bounds for the saddle path: `|du/dr| ≤ sqrt (1 + c0 ^ 2)` on
the whole limacon and `|du/dr| ≤ sqrt 2` on the left half `[initialRadius, saddleRadius]`. -/
private theorem speed_bounds_q2v7x9 (δ τ r : ℝ) (hδ : δ ≠ 0) (hτ : 0 < |τ|)
    (hr : r ∈ Set.Icc
      (LeanLab.HelfgottMajor.Decomp639Contour.initialRadius δ τ)
      (LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ τ)) :
    ‖deriv (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ) r‖ ≤
      Real.sqrt (1 + (LeanLab.HelfgottMajor.Decomp639Contour.c0
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)) ^ 2) ∧
    (r ≤ LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius δ τ →
      ‖deriv (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ) r‖ ≤ Real.sqrt 2) := by
  set c := LeanLab.HelfgottMajor.Decomp639Contour.c1
    (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) /
      LeanLab.HelfgottMajor.Decomp639Contour.ell δ with hcdef
  set C0 := LeanLab.HelfgottMajor.Decomp639Contour.c0
    (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) with hC0
  have hb := LeanLab.HelfgottMajor.Decomp639Contour.saddlePath_height_bounds δ τ r hδ hτ hr
  set Y : ℝ → ℝ := fun t => (-c * t + C0) * t with hYdef
  have hYe : ∀ t, (-LeanLab.HelfgottMajor.Decomp639Contour.c1
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) * t /
          LeanLab.HelfgottMajor.Decomp639Contour.ell δ +
        LeanLab.HelfgottMajor.Decomp639Contour.c0
          (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)) * t = Y t := by
    intro t; simp only [hYdef, hcdef, hC0]; ring
  simp only [hYe] at hb
  obtain ⟨hrp, hy0, hyr⟩ := hb
  have hysq := pow_le_pow_left₀ hy0 hyr 2
  rw [div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hysq
  have hsub : 0 < r ^ 2 - Y r ^ 2 := by nlinarith
  have hpath : LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ = fun t =>
      (Real.sqrt (t ^ 2 - Y t ^ 2) : ℂ) +
      (if 0 ≤ τ then (Y t : ℂ) else -(Y t : ℂ)) * Complex.I := by
    funext t; unfold LeanLab.HelfgottMajor.Decomp639Contour.saddlePath; simp only [hYe]
  have hYd : HasDerivAt Y (-2 * c * r + C0) r := by
    have h1 : HasDerivAt (fun t : ℝ => -c * t + C0) (-c) r := by
      simpa using ((hasDerivAt_id' r).const_mul (-c)).add_const C0
    have := h1.mul (hasDerivAt_id' r)
    convert this using 1
    ring
  have hQd : HasDerivAt (fun t => t ^ 2 - Y t ^ 2)
      (2 * r - 2 * Y r * (-2 * c * r + C0)) r := by
    have := (hasDerivAt_pow 2 r).sub (hYd.pow 2)
    convert this using 1; push_cast; ring
  have hXd := (hQd.sqrt hsub.ne').ofReal_comp
  have hYc := hYd.ofReal_comp
  set X' := (2 * r - 2 * Y r * (-2 * c * r + C0)) / (2 * Real.sqrt (r ^ 2 - Y r ^ 2))
  set Y' := -2 * c * r + C0
  have hD : HasDerivAt (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ)
      ((X' : ℂ) + (if 0 ≤ τ then (Y' : ℂ) else -(Y' : ℂ)) * Complex.I) r := by
    rw [hpath]
    split_ifs
    · exact hXd.add (hYc.mul_const _)
    · exact hXd.add (hYc.neg.mul_const _)
  have hderiv_eq : deriv (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ) r =
      (X' : ℂ) + (if 0 ≤ τ then (Y' : ℂ) else -(Y' : ℂ)) * Complex.I := hD.deriv
  have hnorm_sq : (‖deriv (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ) r‖) ^ 2 =
      X' ^ 2 + Y' ^ 2 := by
    rw [hderiv_eq, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
    have hns : Complex.normSq ((X' : ℂ) +
        (if 0 ≤ τ then (Y' : ℂ) else -(Y' : ℂ)) * Complex.I) = X' ^ 2 + Y' ^ 2 := by
      split_ifs <;> simp [Complex.normSq_apply] <;> ring
    rw [hns]
  have hX2 : X' ^ 2 = (2 * r - 2 * Y r * Y') ^ 2 / (4 * (r ^ 2 - Y r ^ 2)) := by
    rw [show X' = (2 * r - 2 * Y r * Y') / (2 * Real.sqrt (r ^ 2 - Y r ^ 2)) from rfl]
    rw [div_pow, mul_pow, Real.sq_sqrt hsub.le]
    norm_num
  have hYv0 : Y r = (-c * r + C0) * r := by simp only [hYdef]
  have hid : (2 * r - 2 * Y r * (-2 * c * r + C0)) ^ 2 +
      (-2 * c * r + C0) ^ 2 * (4 * (r ^ 2 - Y r ^ 2)) =
      4 * ((r ^ 2 - Y r ^ 2) + (c * r) ^ 2 * r ^ 2) := by
    rw [hYv0]; ring
  have hspeed_eq : X' ^ 2 + Y' ^ 2 = 1 + (c * r) ^ 2 * r ^ 2 / (r ^ 2 - Y r ^ 2) := by
    rw [hX2]
    rw [show Y' = -2 * c * r + C0 from rfl]
    have hq := hsub.ne'
    field_simp [hq]
    nlinarith [hid]
  have hYv : Y r = (-c * r + C0) * r := hYv0
  have hw_eq : Y r / r = C0 - c * r := by
    rw [hYv]; field_simp [hrp.ne']; ring
  have hk_eq : c * r = C0 - Y r / r := by linarith
  have hρ := LeanLab.HelfgottMajor.Decomp639Contour.rho_pos δ τ hδ hτ
  have hdat := eta_c0_data_q2v7x9 (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) hρ
  have hC0ge : 1 ≤ C0 := by simpa [hC0] using hdat.1
  have hC0sq : C0 ^ 2 ≤ 2 := by simpa [hC0] using hdat.2.1
  have hcpos : 0 ≤ c := by
    rw [hcdef]
    exact div_nonneg (LeanLab.HelfgottMajor.Decomp639Contour.c1_pos _ hρ).le
      (LeanLab.HelfgottMajor.Decomp639Contour.ell_pos δ hδ).le
  have hw0 : 0 ≤ Y r / r := div_nonneg hy0 hrp.le
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hwr : Y r / r ≤ 1 / Real.sqrt 2 := by
    rw [div_le_iff₀ hrp]
    have h1 : r / Real.sqrt 2 = (1 / Real.sqrt 2) * r := by ring
    linarith
  have hw2 : (Y r / r) ^ 2 ≤ 1 / 2 := by
    have hpow := pow_le_pow_left₀ hw0 hwr 2
    have hinv : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      field_simp [hs2pos.ne']
      nlinarith [hs2sq]
    rw [hinv] at hpow
    simpa [div_pow] using hpow
  have halgR := speed_algebra_right_q2v7x9 C0 (c * r) (Y r / r) hC0ge hC0sq hw0 hw2 hk_eq
  have hq_eq : r ^ 2 - Y r ^ 2 = r ^ 2 * (1 - (Y r / r) ^ 2) := by
    field_simp [hrp.ne']
  have hquotR : (c * r) ^ 2 * r ^ 2 / (r ^ 2 - Y r ^ 2) ≤ C0 ^ 2 := by
    rw [div_le_iff₀ hsub]
    rw [hq_eq]
    calc (c * r) ^ 2 * r ^ 2 ≤ (C0 ^ 2 * (1 - (Y r / r) ^ 2)) * r ^ 2 :=
          mul_le_mul_of_nonneg_right halgR (sq_nonneg _)
      _ = C0 ^ 2 * (r ^ 2 * (1 - (Y r / r) ^ 2)) := by ring
  have hnorm_le_R : ‖deriv (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ) r‖ ≤
      Real.sqrt (1 + C0 ^ 2) := by
    apply Real.le_sqrt_of_sq_le
    rw [hnorm_sq, hspeed_eq]
    linarith
  refine ⟨?_, ?_⟩
  · simpa [hC0] using hnorm_le_R
  · intro hr0
    -- left half speed
    have hC0_ge_one := hC0ge
    have hC0_le_sqrt2 : C0 ≤ Real.sqrt 2 := by
      have h := Real.sqrt_le_sqrt hC0sq
      rwa [Real.sqrt_sq (by linarith : 0 ≤ C0)] at h
    let U := LeanLab.HelfgottMajor.Decomp639Contour.upsilon
      (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)
    let C := Real.sqrt (1 / 2 + 1 / (2 * LeanLab.HelfgottMajor.BookE.ups
      (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)))
    let S := Real.sqrt (1 / 2 - 1 / (2 * LeanLab.HelfgottMajor.BookE.ups
      (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)))
    have hC0def : C0 = C * U + S := by
      rw [hC0]
      unfold LeanLab.HelfgottMajor.Decomp639Contour.c0
      rfl
    have hv_gt : 1 < LeanLab.HelfgottMajor.BookE.ups
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) :=
      LeanLab.HelfgottMajor.Decomp639Contour.ups_gt_one _ hρ
    have hC2 : C ^ 2 = 1 / 2 + 1 / (2 * LeanLab.HelfgottMajor.BookE.ups
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)) :=
      Real.sq_sqrt (by positivity)
    have hS2 : S ^ 2 = 1 / 2 - 1 / (2 * LeanLab.HelfgottMajor.BookE.ups
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)) := by
      apply Real.sq_sqrt
      have : 1 / (2 * LeanLab.HelfgottMajor.BookE.ups
          (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have hCS : C ^ 2 + S ^ 2 = 1 := by rw [hC2, hS2]; ring
    have hU0 : 0 ≤ U := (LeanLab.HelfgottMajor.Decomp639Contour.upsilon_pos _ hρ).le
    have hU1 : U ≤ 1 := (LeanLab.HelfgottMajor.Decomp639Contour.upsilon_lt_one _ hρ).le
    have hU2 : U ^ 2 ≤ 1 := by
      have h := pow_le_pow_left₀ hU0 hU1 2
      simpa using h
    have hCnonneg : 0 ≤ C := Real.sqrt_nonneg _
    have hka_eq : c * LeanLab.HelfgottMajor.Decomp639Contour.initialRadius δ τ =
        C0 - 1 / Real.sqrt 2 := by
      have ha : LeanLab.HelfgottMajor.Decomp639Contour.c1
          (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) *
            LeanLab.HelfgottMajor.Decomp639Contour.initialRadius δ τ /
            LeanLab.HelfgottMajor.Decomp639Contour.ell δ =
          LeanLab.HelfgottMajor.Decomp639Contour.c0
            (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) - 1 / Real.sqrt 2 := by
        have hc1pos := LeanLab.HelfgottMajor.Decomp639Contour.c1_pos
          (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) hρ
        have hellpos := LeanLab.HelfgottMajor.Decomp639Contour.ell_pos δ hδ
        unfold LeanLab.HelfgottMajor.Decomp639Contour.initialRadius
        field_simp [hc1pos.ne', hellpos.ne']
      calc c * LeanLab.HelfgottMajor.Decomp639Contour.initialRadius δ τ
          = LeanLab.HelfgottMajor.Decomp639Contour.c1
              (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) *
              LeanLab.HelfgottMajor.Decomp639Contour.initialRadius δ τ /
              LeanLab.HelfgottMajor.Decomp639Contour.ell δ := by
            rw [hcdef]; ring
        _ = _ := by rw [ha, hC0]
    have hka : C0 - 1 / Real.sqrt 2 ≤ c * r := by
      rw [← hka_eq]
      exact mul_le_mul_of_nonneg_left hr.1 hcpos
    have hk0_eq : c * LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius δ τ = C * U := by
      have hm := LeanLab.HelfgottMajor.DQSaddleSegmentBound.c1_mul_radius δ τ hδ hτ
      rw [hcdef]
      -- hm : c1 * saddleRadius / ell = sqrt... * upsilon
      change LeanLab.HelfgottMajor.Decomp639Contour.c1
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) /
          LeanLab.HelfgottMajor.Decomp639Contour.ell δ *
          LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius δ τ = C * U
      have hCdef : C = Real.sqrt (1 / 2 + 1 / (2 * LeanLab.HelfgottMajor.BookE.ups
          (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ))) := rfl
      have hUdef : U = LeanLab.HelfgottMajor.Decomp639Contour.upsilon
          (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) := rfl
      rw [hCdef, hUdef]
      calc LeanLab.HelfgottMajor.Decomp639Contour.c1
            (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) /
              LeanLab.HelfgottMajor.Decomp639Contour.ell δ *
              LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius δ τ
          = LeanLab.HelfgottMajor.Decomp639Contour.c1
              (LeanLab.HelfgottMajor.Decomp639Contour.rho δ τ) *
              LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius δ τ /
              LeanLab.HelfgottMajor.Decomp639Contour.ell δ := by ring
        _ = _ := hm
    have hk0 : c * r ≤ C * U := by
      rw [← hk0_eq]
      exact mul_le_mul_of_nonneg_left hr0 hcpos
    have halgL := speed_algebra_left_q2v7x9 C S U C0 (c * r) hC0def hCS hU0 hU2
      hCnonneg hC0_le_sqrt2 hC0_ge_one hka hk0
    have hk2w2 : (c * r) ^ 2 + (Y r / r) ^ 2 ≤ 1 := by
      have hC0k : C0 - c * r = Y r / r := by linarith
      rw [← hC0k]
      exact halgL
    have hq_eq2 : r ^ 2 - Y r ^ 2 = r ^ 2 * (1 - (Y r / r) ^ 2) := hq_eq
    have hquotL : (c * r) ^ 2 * r ^ 2 / (r ^ 2 - Y r ^ 2) ≤ 1 := by
      rw [div_le_iff₀ hsub]
      rw [hq_eq2]
      have hkm : (c * r) ^ 2 ≤ 1 - (Y r / r) ^ 2 := by linarith only [hk2w2]
      calc (c * r) ^ 2 * r ^ 2 ≤ (1 - (Y r / r) ^ 2) * r ^ 2 :=
            mul_le_mul_of_nonneg_right hkm (sq_nonneg _)
        _ = 1 * (r ^ 2 * (1 - (Y r / r) ^ 2)) := by ring
    have hnorm_le_2 : ‖deriv (LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ τ) r‖ ≤
        Real.sqrt 2 := by
      apply Real.le_sqrt_of_sq_le
      rw [hnorm_sq, hspeed_eq]
      linarith only [hquotL]
    exact hnorm_le_2

/-- Elementary numerical bound `sqrt pi / 4 * (sqrt 2 + sqrt 3) ≤ 3 / 2`. -/
private theorem numeric_half_q2v7x9 :
    Real.sqrt Real.pi / 4 * (Real.sqrt 2 + Real.sqrt 3) ≤ (3 / 2 : ℝ) := by
  have hpi : Real.sqrt Real.pi ≤ 1.8 := by
    have hsq : Real.pi ≤ (1.8 : ℝ) ^ 2 := by
      nlinarith [LeanLab.HelfgottMajor.BookE.pi_hi]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.8)] at h
  have h2 : Real.sqrt 2 ≤ 1.42 := by
    have hsq : (2 : ℝ) ≤ (1.42 : ℝ) ^ 2 := by norm_num
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.42)] at h
  have h3 : Real.sqrt 3 ≤ 1.74 := by
    have hsq : (3 : ℝ) ≤ (1.74 : ℝ) ^ 2 := by norm_num
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.74)] at h
  have hsum : Real.sqrt 2 + Real.sqrt 3 ≤ 3.16 := by linarith
  have hprod := mul_le_mul hpi hsum (by positivity : (0:ℝ) ≤ Real.sqrt 2 + Real.sqrt 3)
    (by norm_num : (0:ℝ) ≤ 1.8)
  nlinarith [hprod]

/-- Scalar bound behind the `3 / 4` constant: for every positive `rho`,
`sqrt pi / (2 * sqrt eta) * (sqrt 2 + sqrt (1 + c0 ^ 2)) / 2 ≤ 3 / 4 * min 2 (1.65 sqrt rho)`. -/
private theorem saddle_scalar_bound_q2v7x9 (ρ : ℝ) (hρ : 0 < ρ) :
    Real.sqrt Real.pi / (2 * Real.sqrt (LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ)) *
        ((Real.sqrt 2 + Real.sqrt (1 + LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2)) / 2)
      ≤ (3 / 4 : ℝ) * min 2 (1.65 * Real.sqrt ρ) := by
  have hdat := eta_c0_data_q2v7x9 ρ hρ
  obtain ⟨hc0ge, hc0sq, hη1, hηpos, hsmall⟩ := hdat
  set u := LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ ^ 2 with hu
  set η := LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ with hηdef
  set X := Real.sqrt 2 + Real.sqrt (1 + u) with hXdef
  set A := (1 + 2 * u) / η with hAdef
  have hη : 0 < η := by simpa [hηdef] using hηpos
  have hX_nonneg : 0 ≤ X := by rw [hXdef]; positivity
  have hfactor : Real.sqrt Real.pi / (2 * Real.sqrt η) * (X / 2) =
      Real.sqrt Real.pi / 2 * (X / (2 * Real.sqrt (1 + 2 * u))) * Real.sqrt A := by
    have hsqrtA : Real.sqrt A = Real.sqrt (1 + 2 * u) / Real.sqrt η := by
      rw [hAdef, Real.sqrt_div (by positivity : (0:ℝ) ≤ 1 + 2 * u)]
    rw [hsqrtA]
    have h1 : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
    have h2 : Real.sqrt (1 + 2 * u) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h1, h2]
  have hu1 : 1 ≤ u := by
    rw [hu]
    nlinarith [hc0ge]
  have hf := f_bound_q2v7x9 u hu1 hc0sq
  by_cases hρ4 : ρ ≤ 4
  · have hAsqrt : Real.sqrt A ≤ Real.sqrt (0.86 * ρ) := by
      apply Real.sqrt_le_sqrt
      simpa [hAdef, hu, hηdef] using hsmall
    have hmain : Real.sqrt Real.pi / 2 *
        (X / (2 * Real.sqrt (1 + 2 * u))) * Real.sqrt A ≤
        Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt (0.86 * ρ) := by
      have h1 : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
      have h2 : 0 ≤ Real.sqrt (0.86 * ρ) := Real.sqrt_nonneg _
      have hf' : X / (2 * Real.sqrt (1 + 2 * u)) ≤ Real.sqrt (2 / 3) := by
        simpa [X] using hf
      have hfnonneg : 0 ≤ X / (2 * Real.sqrt (1 + 2 * u)) := by positivity
      have hstep1 : Real.sqrt Real.pi / 2 *
          (X / (2 * Real.sqrt (1 + 2 * u))) ≤
          Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) :=
        mul_le_mul_of_nonneg_left hf' h1
      have hstep2 : Real.sqrt Real.pi / 2 *
          (X / (2 * Real.sqrt (1 + 2 * u))) * Real.sqrt A ≤
          Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt A :=
        mul_le_mul_of_nonneg_right hstep1 (Real.sqrt_nonneg _)
      exact le_trans hstep2 (mul_le_mul_of_nonneg_left hAsqrt
        (mul_nonneg h1 (Real.sqrt_nonneg _)))
    have hsqrt86 : Real.sqrt (0.86 * ρ) = Real.sqrt 0.86 * Real.sqrt ρ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 0.86)]
    have hC : Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt (0.86 * ρ) =
        (Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt 0.86) * Real.sqrt ρ := by
      rw [hsqrt86]; ring
    have hstepC : (Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt 0.86) *
        Real.sqrt ρ ≤ (3 / 4 : ℝ) * Real.sqrt ρ := by
      exact mul_le_mul_of_nonneg_right const_C_le_q2v7x9 (Real.sqrt_nonneg _)
    have hsqrt_le2 : Real.sqrt ρ ≤ 2 := by
      have h := Real.sqrt_le_sqrt hρ4
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
    have hmin_ge : Real.sqrt ρ ≤ min 2 (1.65 * Real.sqrt ρ) := by
      apply le_min
      · exact hsqrt_le2
      · nlinarith [Real.sqrt_nonneg ρ]
    calc Real.sqrt Real.pi / (2 * Real.sqrt η) * (X / 2)
        = Real.sqrt Real.pi / 2 * (X / (2 * Real.sqrt (1 + 2 * u))) * Real.sqrt A :=
          hfactor
      _ ≤ Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt (0.86 * ρ) := hmain
      _ = (Real.sqrt Real.pi / 2 * Real.sqrt (2 / 3) * Real.sqrt 0.86) * Real.sqrt ρ := hC
      _ ≤ (3 / 4 : ℝ) * Real.sqrt ρ := hstepC
      _ ≤ (3 / 4 : ℝ) * min 2 (1.65 * Real.sqrt ρ) :=
          mul_le_mul_of_nonneg_left hmin_ge (by norm_num)
  · push_neg at hρ4
    have hsqrt_eta_ge1 : 1 ≤ Real.sqrt η := by
      have h := Real.sqrt_le_sqrt hη1
      simpa using h
    have hinv_eta : 1 / Real.sqrt η ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hη)]
      exact hsqrt_eta_ge1
    have hX_le : X ≤ Real.sqrt 2 + Real.sqrt 3 := by
      rw [hXdef]
      have h3 : Real.sqrt (1 + u) ≤ Real.sqrt 3 :=
        Real.sqrt_le_sqrt (by linarith [hc0sq])
      linarith
    have hsqrt_rho_gt2 : 2 < Real.sqrt ρ := by
      have h := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 4) hρ4
      have h4 : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      rwa [h4] at h
    have hmin_eq : min 2 (1.65 * Real.sqrt ρ) = 2 := by
      apply min_eq_left
      nlinarith [hsqrt_rho_gt2]
    have hrewrite : Real.sqrt Real.pi / (2 * Real.sqrt η) * (X / 2) =
        (Real.sqrt Real.pi / 4) * (X / Real.sqrt η) := by
      have h1 : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
      field_simp [h1]
      ring
    have hstep1 : X / Real.sqrt η ≤ Real.sqrt 2 + Real.sqrt 3 := by
      have hdiv : X / Real.sqrt η ≤ X := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hη)]
        nlinarith [hX_nonneg, hsqrt_eta_ge1]
      exact le_trans hdiv hX_le
    have hstep2 : (Real.sqrt Real.pi / 4) * (X / Real.sqrt η) ≤
        Real.sqrt Real.pi / 4 * (Real.sqrt 2 + Real.sqrt 3) :=
      mul_le_mul_of_nonneg_left hstep1 (by positivity)
    calc Real.sqrt Real.pi / (2 * Real.sqrt η) * (X / 2)
        = (Real.sqrt Real.pi / 4) * (X / Real.sqrt η) := hrewrite
      _ ≤ Real.sqrt Real.pi / 4 * (Real.sqrt 2 + Real.sqrt 3) := hstep2
      _ ≤ (3 / 2 : ℝ) := numeric_half_q2v7x9
      _ = (3 / 4 : ℝ) * 2 := by norm_num
      _ = (3 / 4 : ℝ) * min 2 (1.65 * Real.sqrt ρ) := by rw [hmin_eq]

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
  have hδ : δ ≠ 0 := by intro h; simp [h] at hsign
  have hτ : 0 < |s.im| := abs_pos.mpr (ne_of_gt hspos)
  set ρ := LeanLab.HelfgottMajor.Decomp639Contour.rho δ s.im with hρdef
  have hρ : 0 < ρ := by
    rw [hρdef]
    exact LeanLab.HelfgottMajor.Decomp639Contour.rho_pos δ s.im hδ hτ
  set σ := s.re with hσdef
  set a := LeanLab.HelfgottMajor.Decomp639Contour.initialRadius δ s.im with hadef
  set b := LeanLab.HelfgottMajor.Decomp639Contour.realEndpoint δ s.im with hbdef
  set r0 := LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius δ s.im with hr0def
  set η := LeanLab.HelfgottMajor.DQSaddleSegmentBound.eta ρ with hηdef
  set c0v := LeanLab.HelfgottMajor.Decomp639Contour.c0 ρ with hc0def
  set B := Real.exp (-LeanLab.HelfgottMajor.BookE.E ρ * |s.im|) with hBdef
  set Λ := Real.sqrt (1 + (LeanLab.HelfgottMajor.Decomp639Contour.c0
    (LeanLab.HelfgottMajor.Decomp639Contour.rho δ s.im)) ^ 2) with hΛdef
  set G := Real.sqrt Real.pi / (2 * Real.sqrt η) with hGdef
  set P := (7.83 : ℝ) ^ (1 - σ) with hPdef
  have hdat := eta_c0_data_q2v7x9 ρ hρ
  have hη : 0 < η := by simpa [hηdef] using hdat.2.2.2.1
  have hc0ge : 1 ≤ c0v := by simpa [hc0def] using hdat.1
  have hc0sq : c0v ^ 2 ≤ 2 := by simpa [hc0def] using hdat.2.1
  have ha0 : 0 < a := by
    rw [hadef]
    exact LeanLab.HelfgottMajor.Decomp639Contour.initialRadius_pos δ s.im hδ hτ
  obtain ⟨har0, hr0b⟩ :=
    LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius_mem δ s.im hδ hτ
  have hr0 : 0 < r0 := ha0.trans_le har0
  have hab : a ≤ b := har0.trans hr0b
  have hB0 : 0 ≤ B := by rw [hBdef]; exact (Real.exp_pos _).le
  have hGpos : 0 < G := by rw [hGdef]; positivity
  have hGnonneg : 0 ≤ G := hGpos.le
  have hΛnonneg : 0 ≤ Λ := by rw [hΛdef]; positivity
  set γ := LeanLab.HelfgottMajor.Decomp639Contour.saddlePath δ s.im with hγdef
  have hcd : ∀ r ∈ Set.Icc a b, ContDiffAt ℝ 2 γ r := by
    intro r hr
    rw [hγdef]
    exact LeanLab.HelfgottMajor.Decomp639Contour.saddlePath_contDiffAt δ s.im r hδ hτ hr
  have hγc : ContinuousOn γ (Set.Icc a b) := fun r hr =>
    (hcd r hr).continuousAt.continuousWithinAt
  have hdc : ContinuousOn (deriv γ) (Set.Icc a b) := fun r hr =>
    ((hcd r hr).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hkc : ContinuousOn
      (fun r => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r))
      (Set.Icc a b) := by
    have hdiff := (LeanLab.HelfgottMajor.Decomp639Contour.contourKernel_differentiable δ s).continuousOn
    apply hdiff.comp hγc
    intro r hr
    rw [hγdef]
    exact LeanLab.HelfgottMajor.Decomp639Contour.saddlePath_re_pos δ s.im r hδ hτ hr
  have hint : IntervalIntegrable
      (fun r => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hkc.mul hdc
  have hint1 : IntervalIntegrable
      (fun r => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r)
      MeasureTheory.volume a r0 :=
    hint.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le har0]; exact Set.Icc_subset_Icc le_rfl hr0b)
  have hint2 : IntervalIntegrable
      (fun r => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r)
      MeasureTheory.volume r0 b :=
    hint.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le hr0b]; exact Set.Icc_subset_Icc har0 le_rfl)
  have hsplit : LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s =
      (∫ r in a..r0, LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r) +
        ∫ r in r0..b, LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hphase : ∀ r ∈ Set.Icc a b,
      ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r)‖ ≤
        r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2) := by
    intro r hr
    have h := LeanLab.HelfgottMajor.DQSaddleSegmentBound.phase_lower_bound δ s hsign r hr
    simpa [hγdef, hσdef, hρdef, hηdef, hBdef, hr0def] using h
  have hspeed : ∀ r ∈ Set.Icc a b,
      ‖deriv γ r‖ ≤ Λ ∧ (r ≤ r0 → ‖deriv γ r‖ ≤ Real.sqrt 2) := by
    intro r hr
    have h := speed_bounds_q2v7x9 δ s.im r hδ hτ hr
    constructor
    · simpa [hγdef, hΛdef] using h.1
    · intro hrr
      exact (by simpa [hγdef] using h.2 (by simpa [hr0def] using hrr))
  have h783 : r0 ≤ 7.83 * a := by
    rw [hr0def, hadef]
    exact LeanLab.HelfgottMajor.DQSaddleSegmentBound.saddleRadius_le_initial δ s.im hδ hτ
  have hPpos : 0 < P := by
    rw [hPdef]
    exact Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 7.83) _
  have hPge1 : 1 ≤ P := by
    rw [hPdef]
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 7.83)
      (by linarith : (0:ℝ) ≤ 1 - σ)
    simpa using h
  have hpow1 : ∀ r ∈ Set.Icc a r0, r ^ (σ - 1) ≤ P * r0 ^ (σ - 1) := by
    intro r hrL
    have hlow : r0 / 7.83 ≤ r := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 7.83)]
      linarith [hrL.1]
    have h1 : r ^ (σ - 1) ≤ (r0 / 7.83) ^ (σ - 1) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
    have h2 : (r0 / 7.83) ^ (σ - 1) = P * r0 ^ (σ - 1) := by
      rw [div_rpow hr0.le (by norm_num : (0:ℝ) ≤ 7.83),
        show σ - 1 = -(1 - σ) by ring,
        Real.rpow_neg (by norm_num : (0:ℝ) ≤ 7.83), hPdef]
      field_simp
    exact h1.trans h2.le
  have hpow2 : ∀ r ∈ Set.Icc r0 b, r ^ (σ - 1) ≤ r0 ^ (σ - 1) := by
    intro r hrR
    exact Real.rpow_le_rpow_of_nonpos hr0 hrR.1 (by linarith)
  have hleftK : 0 ≤ P * r0 ^ (σ - 1) * B * Real.sqrt 2 := by
    have hpr : 0 ≤ P * r0 ^ (σ - 1) :=
      mul_nonneg hPpos.le (Real.rpow_nonneg hr0.le _)
    exact mul_nonneg (mul_nonneg hpr hB0) (Real.sqrt_nonneg 2)
  have hrightK : 0 ≤ r0 ^ (σ - 1) * B * Λ := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _) hB0) hΛnonneg
  have hleft_pt : ∀ r ∈ Set.Icc a r0,
      ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ ≤
        (P * r0 ^ (σ - 1) * B * Real.sqrt 2) * Real.exp (-η * (r - r0) ^ 2) := by
    intro r hrL
    have hrab : r ∈ Set.Icc a b := ⟨hrL.1, hrL.2.trans hr0b⟩
    have hkn := hphase r hrab
    have hsp := (hspeed r hrab).2 (by simpa [hr0def] using hrL.2)
    have hpw := hpow1 r hrL
    have hrpos : 0 < r := ha0.trans_le hrL.1
    have hkn_nonneg : 0 ≤ r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hrpos.le _) hB0) (Real.exp_pos _).le
    have hprod_le : ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ ≤
        (r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2)) * Real.sqrt 2 := by
      rw [norm_mul]
      exact mul_le_mul hkn hsp (norm_nonneg _) hkn_nonneg
    have hfac : 0 ≤ B * Real.exp (-η * (r - r0) ^ 2) * Real.sqrt 2 := by
      have := hB0
      positivity
    have hm := mul_le_mul_of_nonneg_right hpw hfac
    refine hprod_le.trans ?_
    calc (r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2)) * Real.sqrt 2
        = r ^ (σ - 1) * (B * Real.exp (-η * (r - r0) ^ 2) * Real.sqrt 2) := by ring
      _ ≤ (P * r0 ^ (σ - 1)) * (B * Real.exp (-η * (r - r0) ^ 2) * Real.sqrt 2) := hm
      _ = (P * r0 ^ (σ - 1) * B * Real.sqrt 2) * Real.exp (-η * (r - r0) ^ 2) := by ring
  have hright_pt : ∀ r ∈ Set.Icc r0 b,
      ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ ≤
        (r0 ^ (σ - 1) * B * Λ) * Real.exp (-η * (r - r0) ^ 2) := by
    intro r hrR
    have hrab : r ∈ Set.Icc a b := ⟨har0.trans hrR.1, hrR.2⟩
    have hkn := hphase r hrab
    have hsp := (hspeed r hrab).1
    have hpw := hpow2 r hrR
    have hrpos : 0 < r := hr0.trans_le hrR.1
    have hkn_nonneg : 0 ≤ r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hrpos.le _) hB0) (Real.exp_pos _).le
    have hprod_le : ‖LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ ≤
        (r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2)) * Λ := by
      rw [norm_mul]
      exact mul_le_mul hkn hsp (norm_nonneg _) hkn_nonneg
    have hfac : 0 ≤ B * Real.exp (-η * (r - r0) ^ 2) * Λ := by
      have := hB0
      have := hΛnonneg
      positivity
    have hm := mul_le_mul_of_nonneg_right hpw hfac
    refine hprod_le.trans ?_
    calc (r ^ (σ - 1) * B * Real.exp (-η * (r - r0) ^ 2)) * Λ
        = r ^ (σ - 1) * (B * Real.exp (-η * (r - r0) ^ 2) * Λ) := by ring
      _ ≤ r0 ^ (σ - 1) * (B * Real.exp (-η * (r - r0) ^ 2) * Λ) := hm
      _ = (r0 ^ (σ - 1) * B * Λ) * Real.exp (-η * (r - r0) ^ 2) := by ring
  have hI1 : ‖∫ r in a..r0,
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ ≤
      (P * r0 ^ (σ - 1) * B * Real.sqrt 2) * G := by
    have h := LeanLab.HelfgottMajor.DQSaddleSegmentBound.piece_bound
      (fun r => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r)
      (P * r0 ^ (σ - 1) * B * Real.sqrt 2) η r0 a r0 hη hleftK har0 (Or.inl rfl)
      (fun r hr => by simpa [hGdef] using hleft_pt r hr)
    simpa [hGdef] using h
  have hI2 : ‖∫ r in r0..b,
      LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ ≤
      (r0 ^ (σ - 1) * B * Λ) * G := by
    have h := LeanLab.HelfgottMajor.DQSaddleSegmentBound.piece_bound
      (fun r => LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r)
      (r0 ^ (σ - 1) * B * Λ) η r0 r0 b hη hrightK hr0b (Or.inr rfl)
      (fun r hr => by simpa [hGdef] using hright_pt r hr)
    simpa [hGdef] using h
  have hbounds : ‖LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s‖ ≤
      B * r0 ^ (σ - 1) * (Real.sqrt 2 * P + Λ) * G := by
    rw [hsplit]
    calc ‖(∫ r in a..r0,
          LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r) +
        ∫ r in r0..b,
          LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖
        ≤ ‖∫ r in a..r0,
          LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ +
          ‖∫ r in r0..b,
          LeanLab.HelfgottMajor.Decomp639Contour.contourKernel δ s (γ r) * deriv γ r‖ :=
          norm_add_le _ _
      _ ≤ (P * r0 ^ (σ - 1) * B * Real.sqrt 2) * G +
          (r0 ^ (σ - 1) * B * Λ) * G := add_le_add hI1 hI2
      _ = B * r0 ^ (σ - 1) * (Real.sqrt 2 * P + Λ) * G := by ring
  have hsc := saddle_scalar_bound_q2v7x9 ρ hρ
  have hsc' : G * ((Real.sqrt 2 + Λ) / 2) ≤
      (3 / 4 : ℝ) * min 2 (1.65 * Real.sqrt ρ) := by
    simpa [hGdef, hηdef, hΛdef, hρdef.symm] using hsc
  have hΛge : Real.sqrt 2 ≤ Λ := by
    rw [hΛdef]
    apply Real.sqrt_le_sqrt
    have hc0ge' : 1 ≤ LeanLab.HelfgottMajor.Decomp639Contour.c0
        (LeanLab.HelfgottMajor.Decomp639Contour.rho δ s.im) := by
      rw [← hρdef]
      exact hc0ge
    nlinarith [hc0ge']
  have hcoeff : Real.sqrt 2 * P + Λ ≤ (P + 1) * ((Real.sqrt 2 + Λ) / 2) := by
    have hprod : (P - 1) * (Real.sqrt 2 - Λ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [hprod]
  have hsqrtρ : Real.sqrt ρ = Real.sqrt |s.im| / (Real.pi * |δ|) := by
    rw [hρdef]
    unfold LeanLab.HelfgottMajor.Decomp639Contour.rho
    rw [Real.sqrt_div (abs_nonneg s.im)]
    congr 1
    rw [show (Real.pi * δ) ^ 2 = (Real.pi * |δ|) ^ 2 by rw [mul_pow, mul_pow, sq_abs]]
    exact Real.sqrt_sq (by positivity : (0:ℝ) ≤ Real.pi * |δ|)
  set Mconst := min 2 (3.3 * Real.sqrt |s.im| / (2 * Real.pi * |δ|)) with hMdef
  have hM_eq : Mconst = min 2 (1.65 * Real.sqrt ρ) := by
    rw [hMdef]
    have hfrac : 3.3 * Real.sqrt |s.im| / (2 * Real.pi * |δ|) = 1.65 * Real.sqrt ρ := by
      rw [hsqrtρ]
      have hπδne : Real.pi * |δ| ≠ 0 :=
        mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hδ)
      field_simp [hπδne]
      ring
    rw [hfrac]
  have hscalar : G * (Real.sqrt 2 * P + Λ) ≤ (3 / 4 : ℝ) * Mconst * (P + 1) := by
    have h1 : G * (Real.sqrt 2 * P + Λ) ≤ G * ((P + 1) * ((Real.sqrt 2 + Λ) / 2)) :=
      mul_le_mul_of_nonneg_left hcoeff hGnonneg
    have h2 : G * ((P + 1) * ((Real.sqrt 2 + Λ) / 2)) =
        (P + 1) * (G * ((Real.sqrt 2 + Λ) / 2)) := by ring
    have h4 : (P + 1) * (G * ((Real.sqrt 2 + Λ) / 2)) ≤
        (P + 1) * ((3 / 4 : ℝ) * min 2 (1.65 * Real.sqrt ρ)) :=
      mul_le_mul_of_nonneg_left hsc' (by linarith)
    calc G * (Real.sqrt 2 * P + Λ) ≤ G * ((P + 1) * ((Real.sqrt 2 + Λ) / 2)) := h1
      _ = (P + 1) * (G * ((Real.sqrt 2 + Λ) / 2)) := h2
      _ ≤ (P + 1) * ((3 / 4 : ℝ) * min 2 (1.65 * Real.sqrt ρ)) := h4
      _ = (3 / 4 : ℝ) * Mconst * (P + 1) := by rw [hM_eq]; ring
  have hRad_nonneg : 0 ≤ ((3 / 2 : ℝ) /
      min (|s.im| / (2 * Real.pi * |δ|)) (Real.sqrt |s.im|)) ^ (1 - σ) := by
    apply Real.rpow_nonneg
    positivity
  have hpow_r0 : r0 ^ (σ - 1) ≤
      ((3 / 2 : ℝ) / min (|s.im| / (2 * Real.pi * |δ|)) (Real.sqrt |s.im|)) ^ (1 - σ) := by
    have h := LeanLab.HelfgottMajor.DQSaddleSegmentBound.radius_power_le δ s hδ hτ hσ1
    simpa [hr0def, hσdef] using h
  have hmain_unfold : mainCoefficient σ |s.im| δ =
      Mconst * (P + 1) *
        ((3 / 2 : ℝ) / min (|s.im| / (2 * Real.pi * |δ|)) (Real.sqrt |s.im|)) ^ (1 - σ) := by
    rw [hMdef]
    unfold mainCoefficient
    have hQ_le : (1.63 : ℝ) ^ (σ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hmax : max ((7.83 : ℝ) ^ (1 - σ)) ((1.63 : ℝ) ^ (σ - 1)) =
        (7.83 : ℝ) ^ (1 - σ) := by
      apply max_eq_left
      exact le_trans hQ_le (by simpa [hPdef] using hPge1)
    rw [hmax, ← hPdef]
    ring
  have hcoeff_nonneg : 0 ≤ Real.sqrt 2 * P + Λ := by
    have := hPpos; positivity
  calc ‖LeanLab.HelfgottMajor.Decomp639Contour.saddleIntegral δ s‖
      ≤ B * r0 ^ (σ - 1) * (Real.sqrt 2 * P + Λ) * G := hbounds
    _ = (B * (r0 ^ (σ - 1))) * (G * (Real.sqrt 2 * P + Λ)) := by ring
    _ ≤ (B * ((3 / 2 : ℝ) / min (|s.im| / (2 * Real.pi * |δ|)) (Real.sqrt |s.im|)) ^ (1 - σ)) *
        ((3 / 4 : ℝ) * Mconst * (P + 1)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hpow_r0 hB0
      · exact hscalar
      · exact mul_nonneg hGnonneg hcoeff_nonneg
      · have hrad : 0 ≤ ((3 / 2 : ℝ) /
            min (|s.im| / (2 * Real.pi * |δ|)) (Real.sqrt |s.im|)) ^ (1 - σ) := hRad_nonneg
        exact mul_nonneg hB0 hrad
    _ = (3 / 4 : ℝ) * (mainCoefficient σ |s.im| δ * B) := by
      rw [hmain_unfold]; ring
    _ = (3 / 4 : ℝ) * (mainCoefficient s.re |s.im| δ * B) := by rw [hσdef]
    _ = (3 / 4 : ℝ) * (mainCoefficient s.re |s.im| δ *
        exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|)) := by
      simp [hBdef, hρdef, LeanLab.HelfgottMajor.Decomp639Contour.rho]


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
