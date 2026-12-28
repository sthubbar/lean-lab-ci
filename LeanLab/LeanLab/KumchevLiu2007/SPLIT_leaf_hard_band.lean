import LeanLab.KumchevLiu2007.SPLIT_A23_initial_range

namespace LeanLab.KumchevLiu2007.Eq33RouteB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the small ratio part of the middle-band estimate. When H is at most
half of the window parameter Y = windowY X eps, the initial-range squared
short-sum integral is bounded by a constant times H squared divided by
(log X) to the power A + 2, uniformly on the minor arcs. This is one of the
three subcases of the middle band, restricted to H <= Y / 2. -/
theorem leaf_hard_band_small_ratio (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hinput : ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in windowY X ε / 4..windowY X ε,
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2)) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      windowY X ε ≤ H * Real.log X ^ (A + 2) →
      H ≤ windowY X ε * Real.log X ^ (A + 2) →
      H ≤ windowY X ε / 2 →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2) := by
  sorry

/-- LEAF: the balanced ratio part of the middle-band estimate. When H lies
between half of the window parameter Y = windowY X eps and twice Y, the
initial-range squared short-sum integral is bounded by a constant times
H squared divided by (log X) to the power A + 2, uniformly on the minor arcs.
This is one of the three subcases of the middle band. -/
theorem leaf_hard_band_balanced (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hinput : ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in windowY X ε / 4..windowY X ε,
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2)) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      windowY X ε ≤ H * Real.log X ^ (A + 2) →
      H ≤ windowY X ε * Real.log X ^ (A + 2) →
      windowY X ε / 2 ≤ H → H ≤ 2 * windowY X ε →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2) := by
  sorry

/-- LEAF: the large ratio part of the middle-band estimate. When H is at
least twice the window parameter Y = windowY X eps, the initial-range squared
short-sum integral is bounded by a constant times H squared divided by
(log X) to the power A + 2, uniformly on the minor arcs. This is one of the
three subcases of the middle band, restricted to 2 * Y <= H. -/
theorem leaf_hard_band_large_ratio (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hinput : ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in windowY X ε / 4..windowY X ε,
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2)) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      windowY X ε ≤ H * Real.log X ^ (A + 2) →
      H ≤ windowY X ε * Real.log X ^ (A + 2) →
      2 * windowY X ε ≤ H →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2) := by
  sorry

/-- The hard middle band of the initial range is assembled from its three
ratio subcases H <= Y / 2, Y / 2 <= H <= 2 * Y and 2 * Y <= H, where
Y = windowY X eps. The constants are the maxima of the three subcase
constants and the thresholds are the maxima of the three thresholds. -/
theorem leaf_hard_band_split (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hinput : ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in windowY X ε / 4..windowY X ε,
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2)) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      windowY X ε ≤ H * Real.log X ^ (A + 2) →
      H ≤ windowY X ε * Real.log X ^ (A + 2) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2) := by
  obtain ⟨C1, X1, hC1, hX1, h1⟩ := leaf_hard_band_small_ratio A B ε hA hB hε hinput
  obtain ⟨C2, X2, hC2, hX2, h2⟩ := leaf_hard_band_balanced A B ε hA hB hε hinput
  obtain ⟨C3, X3, hC3, hX3, h3⟩ := leaf_hard_band_large_ratio A B ε hA hB hε hinput
  have hC1m : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hC2m : C2 ≤ max C1 (max C2 C3) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3m : C3 ≤ max C1 (max C2 C3) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max C1 (max C2 C3), max 2 (max X1 (max X2 X3)), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hC1 hC1m
  · exact le_max_left _ _
  intro X H hX hHlo hHhi hmid1 hmid2 α hα
  have hX2base : 2 ≤ X := (le_max_left _ _).trans hX
  have hXsub : max X1 (max X2 X3) ≤ X := (le_max_right _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hXsub
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXsub
  have hX3' : X3 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXsub
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hQ : (0 : ℝ) ≤ H ^ 2 / Real.log X ^ (A + 2) := by positivity
  have hkey : ∀ c d : ℝ, c ≤ d →
      c * H ^ 2 / Real.log X ^ (A + 2) ≤ d * H ^ 2 / Real.log X ^ (A + 2) := by
    intro c d hcd
    calc c * H ^ 2 / Real.log X ^ (A + 2)
        = c * (H ^ 2 / Real.log X ^ (A + 2)) := by ring
      _ ≤ d * (H ^ 2 / Real.log X ^ (A + 2)) := mul_le_mul_of_nonneg_right hcd hQ
      _ = d * H ^ 2 / Real.log X ^ (A + 2) := by ring
  by_cases hbig : 2 * windowY X ε ≤ H
  · exact le_trans (h3 X H hX3' hHlo hHhi hmid1 hmid2 hbig α hα)
      (hkey C3 _ hC3m)
  · have hltbig : H < 2 * windowY X ε := lt_of_not_ge hbig
    by_cases hsmall : H ≤ windowY X ε / 2
    · exact le_trans (h1 X H hX1' hHlo hHhi hmid1 hmid2 hsmall α hα)
        (hkey C1 _ hC1m)
    · have hlow : windowY X ε / 2 ≤ H := le_of_lt (lt_of_not_ge hsmall)
      exact le_trans (h2 X H hX2' hHlo hHhi hmid1 hmid2 hlow hltbig.le α hα)
        (hkey C2 _ hC2m)

end LeanLab.KumchevLiu2007.Eq33RouteB
