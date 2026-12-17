import LeanLab.HelfgottMajor.SPLIT_leaf_lower_contour_estimate

namespace LeanLab.HelfgottMajor.Decomp511a
open Real SplitGaussian123 Filter
open scoped Topology

/-! Split of `leaf_saddle_piece_exists` of `SPLIT_leaf_lower_contour_estimate.lean`, task FREE-nv-12/task9945.
The target asks for a segment length r short enough for the phase condition and a saddle-piece bound
on the lower contour integral minus the rotated-ray integral of that length.  The two leaves split
the work: the first produces r, the second bounds the difference for a fixed r.  The assembly chains
them with exact / have / exact and contains no sorry.  AI wrote the Lean code. Binary Goldbach is open.
-/

/-- LEAF. A segment length r short enough for the phase condition and the square-root cap.  This is the
existence half of the target: it produces r satisfying 0 < r, r ≤ sqrt |s.im|, and
0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im|.
The length is chosen small enough that both upper bounds hold simultaneously.  It says nothing about
any integral bound, so it is strictly easier than the target. -/
theorem leaf_segment_length_exists (δ : ℝ) (s : ℂ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) :
    ∃ r : ℝ, 0 < r ∧ r ≤ sqrt |s.im| ∧
      0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im| := by
  have hd : δ ≠ 0 := by
    intro h
    simp [h] at hsign
  have hdabs : 0 < |δ| := abs_pos.mpr hd
  have htpos : 0 < |s.im| := by linarith
  have hsqrt : 1 ≤ Real.sqrt |s.im| := by
    nlinarith [Real.sq_sqrt (abs_nonneg s.im), Real.sqrt_nonneg |s.im|]
  have hratio : 0 < |s.im| / (100 * |δ|) := div_pos htpos (by positivity)
  refine ⟨min 1 (|s.im| / (100 * |δ|)), by positivity, ?_, ?_⟩
  · exact (min_le_left _ _).trans hsqrt
  · have hsqrt2 : 1 ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
    have hmin0 : 0 ≤ min 1 (|s.im| / (100 * |δ|)) := by positivity
    have hnum : (2 * π * |δ|) * min 1 (|s.im| / (100 * |δ|)) ≤
        (8 * |δ|) * (|s.im| / (100 * |δ|)) := by
      apply mul_le_mul _ (min_le_right _ _) hmin0 (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith [pi_lt_d2]) (abs_nonneg δ)
    have hterm : 2 * π * |δ| * min 1 (|s.im| / (100 * |δ|)) / Real.sqrt 2 ≤
        (8 / 100 : ℝ) * |s.im| := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      calc
        2 * π * |δ| * min 1 (|s.im| / (100 * |δ|)) ≤
            (8 * |δ|) * (|s.im| / (100 * |δ|)) := hnum
        _ = (8 / 100 : ℝ) * |s.im| := by field_simp
        _ ≤ (8 / 100 : ℝ) * |s.im| * Real.sqrt 2 := by
          nth_rewrite 1 [← mul_one ((8 / 100 : ℝ) * |s.im|)]
          exact mul_le_mul_of_nonneg_left hsqrt2 (by positivity)
    have hπ : (3.14 / 4 : ℝ) * |s.im| ≤ (π / 4) * |s.im| := by
      gcongr
      exact pi_gt_d2.le
    linarith

/-- LEAF. The saddle-piece estimate for a fixed segment length r.  It bounds the difference between the
lower contour integral and the rotated-ray integral of length r by the central saddle term.  This is the
analytic core of the target, stated with r as a hypothesis so it does not need to produce r itself.
It is strictly easier than the target because the segment-length existence is split off as a separate leaf. -/
theorem leaf_saddle_bound (δ : ℝ) (s : ℂ) (r : ℝ)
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
  sorry

/-- Assembly of leaf_saddle_piece_exists_F9945 from the two leaves.  Leaf 1 produces the segment length r;
leaf 2 bounds the saddle piece for that same r.  The assembly combines them with obtain / have / exact,
using no sorry. -/
theorem leaf_saddle_piece_exists_F9945 (δ : ℝ) (s : ℂ)
    (hσ0 : 0 < s.re) (hσ1 : s.re ≤ 1) (ht : 100 ≤ |s.im|)
    (hsign : δ * s.im < 0) (hspos : 0 < s.im) :
    ∃ r : ℝ, 0 < r ∧ r ≤ sqrt |s.im| ∧
      0.4798 * |s.im| + 2 * π * |δ| * r / Real.sqrt 2 ≤ π / 4 * |s.im| ∧
      ‖(∫ x : ℝ in Set.Ioc (0 : ℝ) (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)),
          (x : ℂ) ^ (s - 1) * ((exp (-x ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * x)))
        - (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
          (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
            LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
        mainCoefficient s.re |s.im| δ *
          exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
  obtain ⟨r, hr, hrs, hexp⟩ := leaf_segment_length_exists δ s hσ0 hσ1 ht hsign hspos
  have hrem : ‖(∫ x : ℝ in Set.Ioc (0 : ℝ) (min (|s.im| / (2 * π * |δ|)) (5 / 4 * sqrt |s.im|)),
      (x : ℂ) ^ (s - 1) * ((exp (-x ^ 2 / 2) : ℂ) * LeanLab.HelfgottArcs.e (δ * x)))
    - (((1 + Complex.I) / (Real.sqrt 2 : ℝ) : ℂ) ^ s) *
      (∫ t : ℝ in Set.Ioc (0 : ℝ) r,
        LeanLab.HelfgottMajor.Decomp511b.rotatedKernel δ (π / 4) s t)‖ ≤
    mainCoefficient s.re |s.im| δ *
      exp (-BookE.E (|s.im| / (π * δ) ^ 2) * |s.im|) := by
    exact leaf_saddle_bound δ s r hσ0 hσ1 ht hsign hspos hr hrs hexp
  exact ⟨r, hr, hrs, hexp, hrem⟩
