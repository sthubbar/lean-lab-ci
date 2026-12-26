/-
Split of `A23_initial_range` from `Eq33RouteB` into its proof steps.

The statement concerns the initial range of t from Y / 4 - H to Y / 4, where
Y = windowY X eps. A square window element m satisfies sqrt Y / 2 <= m < sqrt Y,
hence Y / 4 <= m ^ 2 < Y, so on that range the short sums run over an initial
segment of the square window, of length at most H / sqrt Y in index count. The
file therefore treats three bands of H.

* Small H, with H (log X) ^ (A + 2) <= Y: the counting weight H / sqrt Y + 1
  already loses enough (leaf `leaf_initial_pointwise_count` and the arithmetic
  leaf `leaf_absorption_count`).
* Large H, with Y (log X) ^ (A + 2) <= H: the crude weight sqrt Y + 1 suffices,
  because Y is then absorbed by H / (log X) ^ (A + 2) (leaf
  `leaf_initial_pointwise_large` and leaf `leaf_absorption_large`).
* The middle band, where H is comparable with Y up to powers of log X: here the
  counting weight is far too large and the initial range mass is as large as the
  mass of the written range of the hypothesis. That is the analytic core and is
  one leaf, `leaf_hard_band`.

The passage from a pointwise weight to an integral bound over a range of length
H is the leaf `leaf_integral_of_pointwise`, shared by the two counting bands.

The assembly `A23_initial_range_split` has no sorry of its own: it takes the
maximum of the three constants, splits on the two thresholds and chains the
resulting inequalities. Its conclusion is the statement of the target with the
same text after the name.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteB

namespace LeanLab.KumchevLiu2007.Eq33RouteB

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the counting estimate on the initial range. A square window element
satisfies sqrt Y / 2 <= m < sqrt Y, so the short sum at a point t with t <= Y / 4
runs over indices m with sqrt Y / 2 <= m and m ^ 2 <= t + H. The number of such m
is at most H / sqrt Y + 1, because t + H - Y / 4 <= H and
sqrt (t + H) - sqrt Y / 2 <= (t + H - Y / 4) / sqrt Y. Every weight has norm at
most one, so the short sum has norm at most that number. -/
theorem leaf_initial_pointwise_count (Y P H α t : ℝ) (hY : 0 < Y) (hH : 0 ≤ H)
    (ht : t ≤ Y / 4) :
    ‖roughShortSum Y P H α t‖ ≤ H / Real.sqrt Y + 1 := by
  sorry

/-- LEAF: the crude counting estimate on the initial range. The indices in the
square window all satisfy sqrt Y / 2 <= m < sqrt Y, so there are at most
sqrt Y + 1 of them, and every weight has norm at most one. Hence the short sum
has norm at most sqrt Y + 1 with no hypothesis on t. -/
theorem leaf_initial_pointwise_large (Y P H α t : ℝ) :
    ‖roughShortSum Y P H α t‖ ≤ Real.sqrt Y + 1 := by
  sorry

/-- LEAF: the integral of the squared short sums over a range of length H is at
most H times the square of any pointwise weight M. The squared short sums are
measurable in t, being a finite sum of indicators of intervals times constants,
and the range from Y / 4 - H to Y / 4 has length H for H >= 0. -/
theorem leaf_integral_of_pointwise (Y P H α M : ℝ) (hH : 0 ≤ H)
    (hM : ∀ t : ℝ, Y / 4 - H ≤ t → t ≤ Y / 4 →
      ‖roughShortSum Y P H α t‖ ≤ M) :
    (∫ t in (Y / 4 - H)..(Y / 4), ‖roughShortSum Y P H α t‖ ^ 2) ≤ H * M ^ 2 := by
  sorry

/-- LEAF: the arithmetic of the small H band. If H (log X) ^ (A + 2) <= Y, then
the integral bound H (H / sqrt Y + 1) ^ 2 that the counting weight gives is at
most a constant times H ^ 2 / (log X) ^ (A + 2), uniformly in the range
X ^ (7 / 18 + eps) <= H. The two terms of the square are absorbed by
H (log X) ^ (A + 2) <= Y and by the growth of H against (log X) ^ (A + 2). -/
theorem leaf_absorption_count (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
      H * Real.log X ^ (A + 2) ≤ windowY X ε →
      H * (H / Real.sqrt (windowY X ε) + 1) ^ 2 ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
  sorry

/-- LEAF: the arithmetic of the large H band. If Y (log X) ^ (A + 2) <= H, then
the integral bound H (sqrt Y + 1) ^ 2 that the crude weight gives is at most a
constant times H ^ 2 / (log X) ^ (A + 2), uniformly in the range
X ^ (7 / 18 + eps) <= H. Here Y is absorbed by H / (log X) ^ (A + 2), and the
remaining additive term by the growth of H against (log X) ^ (A + 2). -/
theorem leaf_absorption_large (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
      windowY X ε * Real.log X ^ (A + 2) ≤ H →
      H * (Real.sqrt (windowY X ε) + 1) ^ 2 ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
  sorry

/-- LEAF: the analytic core on the middle band, where the counting weight is
useless because H is comparable with Y up to powers of log X. On that band the
mass of the initial range of t, from Y / 4 - H to Y / 4, is at most a constant
times H ^ 2 / (log X) ^ (A + 2) on the minor arcs, uniformly in X and H. This is
the target's conclusion restricted to the band, hence strictly weaker than the
target, and it is where the short sums have to be estimated rather than counted.
-/
theorem leaf_hard_band (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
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
  sorry

/-- The initial range of hypothesis A2.3, assembled from the counting estimates
on the two extreme bands, the analytic core on the middle band, the passage from
a pointwise weight to the integral over a range of length H, and the two
arithmetic conversions of the counting weights. The constant is the maximum of
the three band constants and the threshold the maximum of the three thresholds
and 8. -/
theorem A23_initial_range_split (A B ε : ℝ) (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε)
    (hinput : ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in windowY X ε / 4..windowY X ε,
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2)) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
      X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
      ∀ α : ℝ, α ∉ majorArcs H (Real.log X ^ B) →
      (∫ t in (windowY X ε / 4 - H)..(windowY X ε / 4),
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ^ 2) ≤
          C * H ^ 2 / Real.log X ^ (A + 2) := by
  obtain ⟨C1, X1, hC1, hX1, hAbs1⟩ := leaf_absorption_count A ε hA hε
  obtain ⟨C2, X2, hC2, hX2, hAbs2⟩ := leaf_absorption_large A ε hA hε
  obtain ⟨C3, X3, hC3, hX3, hHB⟩ := leaf_hard_band A B ε hA hB hε hinput
  have hC1m : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hC2m : C2 ≤ max C1 (max C2 C3) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3m : C3 ≤ max C1 (max C2 C3) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨max C1 (max C2 C3), max 8 (max X1 (max X2 X3)), ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hC1 hC1m
  · exact le_trans (by norm_num) (le_max_left _ _)
  intro X H hX hHlo hHhi α hα
  have hX8 : 8 ≤ X := (le_max_left _ _).trans hX
  have hXsub : max X1 (max X2 X3) ≤ X := (le_max_right _ _).trans hX
  have hX1' : X1 ≤ X := (le_max_left _ _).trans hXsub
  have hX2' : X2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hXsub
  have hX3' : X3 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hXsub
  have hXpos : 0 < X := by linarith
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hHlo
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
  rcases le_total (H * Real.log X ^ (A + 2)) (windowY X ε) with hb | hb
  · have hM : ∀ t : ℝ, windowY X ε / 4 - H ≤ t → t ≤ windowY X ε / 4 →
        ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ≤
          H / Real.sqrt (windowY X ε) + 1 :=
      fun t _ ht => leaf_initial_pointwise_count (windowY X ε) (Real.log X ^ B) H α t
        hYpos hHpos.le ht
    have hi := leaf_integral_of_pointwise (windowY X ε) (Real.log X ^ B) H α
      (H / Real.sqrt (windowY X ε) + 1) hHpos.le hM
    exact le_trans hi (le_trans (hAbs1 X H hX1' hHlo hb)
      (hkey C1 (max C1 (max C2 C3)) hC1m))
  · rcases le_total (windowY X ε * Real.log X ^ (A + 2)) H with hb3 | hb3
    · have hM : ∀ t : ℝ, windowY X ε / 4 - H ≤ t → t ≤ windowY X ε / 4 →
          ‖roughShortSum (windowY X ε) (Real.log X ^ B) H α t‖ ≤
            Real.sqrt (windowY X ε) + 1 :=
        fun t _ _ => leaf_initial_pointwise_large (windowY X ε) (Real.log X ^ B) H α t
      have hi := leaf_integral_of_pointwise (windowY X ε) (Real.log X ^ B) H α
        (Real.sqrt (windowY X ε) + 1) hHpos.le hM
      exact le_trans hi (le_trans (hAbs2 X H hX2' hHlo hb3)
        (hkey C2 (max C1 (max C2 C3)) hC2m))
    · exact le_trans (hHB X H hX3' hHlo hHhi hb hb3 α hα)
        (hkey C3 (max C1 (max C2 C3)) hC3m)

end LeanLab.KumchevLiu2007.Eq33RouteB
