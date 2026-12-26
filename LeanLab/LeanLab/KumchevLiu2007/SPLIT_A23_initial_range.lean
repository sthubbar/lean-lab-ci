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

private theorem squareWindow_card_le_k7q2 (Y : ℝ) :
    ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
  have h : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    unfold squareWindow
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h' : ((squareWindow Y).card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by
    exact_mod_cast h
  linarith [Nat.floor_le (Real.sqrt_nonneg Y)]

private lemma roughShortSum_sq_intervalIntegrable_k7q2 (Y P H α a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => ‖roughShortSum Y P H α t‖ ^ 2) volume a b := by
  let S := squareWindow Y
  let c : ℕ → ℂ := fun m =>
    roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m *
      fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  change IntervalIntegrable (fun t : ℝ =>
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2)
    volume a b
  have hrw : ∀ t : ℝ,
      (∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m) =
        ∑ m ∈ S, if (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H) then c m else 0 :=
    fun t => Finset.sum_filter _ _
  have hmeas : Measurable (fun t : ℝ =>
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2) := by
    simp_rw [hrw]
    refine (Measurable.norm ?_).pow_const 2
    refine Finset.measurable_sum _ fun m _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const H))
  have hbound : ∀ t : ℝ,
      ‖‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ^ 2‖ ≤
        (∑ m ∈ S, ‖c m‖) ^ 2 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖ ≤
        ∑ m ∈ S, ‖c m‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact (intervalIntegrable_const (c := (∑ m ∈ S, ‖c m‖) ^ 2)).mono_fun'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)


/-- LEAF: the counting estimate on the initial range. A square window element
satisfies sqrt Y / 2 <= m < sqrt Y, so the short sum at a point t with t <= Y / 4
runs over indices m with sqrt Y / 2 <= m and m ^ 2 <= t + H. The number of such m
is at most H / sqrt Y + 1, because t + H - Y / 4 <= H and
sqrt (t + H) - sqrt Y / 2 <= (t + H - Y / 4) / sqrt Y. Every weight has norm at
most one, so the short sum has norm at most that number. -/
theorem leaf_initial_pointwise_count (Y P H α t : ℝ) (hY : 0 < Y) (hH : 0 ≤ H)
    (ht : t ≤ Y / 4) :
    ‖roughShortSum Y P H α t‖ ≤ H / Real.sqrt Y + 1 := by
  let s := (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)
  let a : ℕ := ⌈Real.sqrt Y / 2⌉₊
  let b : ℕ := ⌊Real.sqrt Y / 2 + H / Real.sqrt Y⌋₊
  have hr : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hY
  have hsq := Real.sq_sqrt hY.le
  have hsub : s ⊆ Finset.Icc a b := by
    intro m hm
    obtain ⟨hmw, _, hmt⟩ := Finset.mem_filter.mp hm
    have hlow : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hmw).2.1
    have hprod : ((m : ℝ) - Real.sqrt Y / 2) * Real.sqrt Y ≤ H := by
      nlinarith [sq_nonneg ((m : ℝ) - Real.sqrt Y / 2)]
    have hu : (m : ℝ) ≤ Real.sqrt Y / 2 + H / Real.sqrt Y := by
      have h := (le_div_iff₀ hr).mpr hprod
      linarith
    exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlow,
      (Nat.le_floor_iff (by positivity)).mpr hu⟩
  have hcard : (s.card : ℝ) ≤ H / Real.sqrt Y + 1 := by
    have hcard := Finset.card_le_card hsub
    by_cases hab : a ≤ b + 1
    · have hcast : ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
        rw [Nat.card_Icc, Nat.cast_sub hab, Nat.cast_add, Nat.cast_one]
      have ha : Real.sqrt Y / 2 ≤ (a : ℝ) := Nat.le_ceil _
      have hb : (b : ℝ) ≤ Real.sqrt Y / 2 + H / Real.sqrt Y :=
        Nat.floor_le (by positivity)
      have hc : (s.card : ℝ) ≤ ((Finset.Icc a b).card : ℝ) := by exact_mod_cast hcard
      rw [hcast] at hc
      linarith
    · have he : Finset.Icc a b = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [he, Finset.card_empty] at hcard
      have : s.card = 0 := Nat.eq_zero_of_le_zero hcard
      rw [this, Nat.cast_zero]
      positivity
  have hn : ‖roughShortSum Y P H α t‖ ≤ (s.card : ℝ) := by
    unfold roughShortSum
    change ‖∑ m ∈ s, _‖ ≤ _
    calc
      _ ≤ ∑ _m ∈ s, (1 : ℝ) := norm_sum_le_of_le _ fun m hm => by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
        exact roughWeight_norm_le_one _ _
      _ = _ := by simp
  exact hn.trans hcard

/-- LEAF: the crude counting estimate on the initial range. The indices in the
square window all satisfy sqrt Y / 2 <= m < sqrt Y, so there are at most
sqrt Y + 1 of them, and every weight has norm at most one. Hence the short sum
has norm at most sqrt Y + 1 with no hypothesis on t. -/
theorem leaf_initial_pointwise_large (Y P H α t : ℝ) :
    ‖roughShortSum Y P H α t‖ ≤ Real.sqrt Y + 1 := by
  let s := (squareWindow Y).filter
    (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H)
  have hn : ‖roughShortSum Y P H α t‖ ≤ (s.card : ℝ) := by
    unfold roughShortSum
    change ‖∑ m ∈ s, _‖ ≤ _
    calc
      _ ≤ ∑ _m ∈ s, (1 : ℝ) := norm_sum_le_of_le _ fun m hm => by
        rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
        exact roughWeight_norm_le_one _ _
      _ = _ := by simp
  have hcard : (s.card : ℝ) ≤ ((squareWindow Y).card : ℝ) := by
    exact_mod_cast Finset.card_filter_le (squareWindow Y) _
  exact hn.trans (hcard.trans (squareWindow_card_le_k7q2 Y))

/-- LEAF: the integral of the squared short sums over a range of length H is at
most H times the square of any pointwise weight M. The squared short sums are
measurable in t, being a finite sum of indicators of intervals times constants,
and the range from Y / 4 - H to Y / 4 has length H for H >= 0. -/
theorem leaf_integral_of_pointwise (Y P H α M : ℝ) (hH : 0 ≤ H)
    (hM : ∀ t : ℝ, Y / 4 - H ≤ t → t ≤ Y / 4 →
      ‖roughShortSum Y P H α t‖ ≤ M) :
    (∫ t in (Y / 4 - H)..(Y / 4), ‖roughShortSum Y P H α t‖ ^ 2) ≤ H * M ^ 2 := by
  have hi := roughShortSum_sq_intervalIntegrable_k7q2 Y P H α (Y / 4 - H) (Y / 4)
  have hmono := intervalIntegral.integral_mono_on
    (by linarith : Y / 4 - H ≤ Y / 4) hi intervalIntegrable_const
    (fun t ht => by
      exact pow_le_pow_left₀ (norm_nonneg _) (hM t ht.1 ht.2) 2)
  have hconst : (∫ _t in (Y / 4 - H)..(Y / 4), M ^ 2) =
      (Y / 4 - (Y / 4 - H)) * M ^ 2 := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
  calc
    (∫ t in (Y / 4 - H)..(Y / 4), ‖roughShortSum Y P H α t‖ ^ 2)
        ≤ ∫ _t in (Y / 4 - H)..(Y / 4), M ^ 2 := hmono
    _ = (Y / 4 - (Y / 4 - H)) * M ^ 2 := hconst
    _ = H * M ^ 2 := by ring

/-- LEAF: the arithmetic of the small H band. If H (log X) ^ (A + 2) <= Y, then
the integral bound H (H / sqrt Y + 1) ^ 2 that the counting weight gives is at
most a constant times H ^ 2 / (log X) ^ (A + 2), uniformly in the range
X ^ (7 / 18 + eps) <= H. The two terms of the square are absorbed by
H (log X) ^ (A + 2) <= Y and by the growth of H against (log X) ^ (A + 2). -/
theorem leaf_absorption_count (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
      H * Real.log X ^ (A + 2) ≤ windowY X ε →
      H * (H / Real.sqrt (windowY X ε) + 1) ^ 2 ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
  refine ⟨4, 2, by norm_num, by norm_num, ?_⟩
  intro X H hX hHlo hsmall
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hYpos : 0 < windowY X ε := Real.rpow_pos_of_pos hXpos _
  have hLp : 0 < Real.log X ^ (A + 2) := Real.rpow_pos_of_pos hLpos _
  have hsqrt : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    rw [Real.sqrt_eq_rpow, windowY, ← Real.rpow_mul hXpos.le]
    congr 1
    ring
  have hexp : 7 / 24 + ε / 4 ≤ 7 / 18 + ε := by linarith
  have hroot_le : Real.sqrt (windowY X ε) ≤ H := by
    rw [hsqrt]
    calc X ^ (7 / 24 + ε / 4) ≤ X ^ (7 / 18 + ε) :=
          Real.rpow_le_rpow_of_exponent_le hX1 hexp
      _ ≤ H := hHlo
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hHlo
  have hratio : 1 ≤ H / Real.sqrt (windowY X ε) :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hYpos)).mpr (by simpa using hroot_le)
  have hsq : (H / Real.sqrt (windowY X ε) + 1) ^ 2 ≤
      (2 * H / Real.sqrt (windowY X ε)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    rw [mul_div_assoc]
    linarith
  have hHY : H / windowY X ε ≤ 1 / Real.log X ^ (A + 2) := by
    rw [div_le_iff₀ hYpos]
    have h' := mul_le_mul_of_nonneg_left hsmall
      (show (0 : ℝ) ≤ 1 / Real.log X ^ (A + 2) by positivity)
    calc H = (1 / Real.log X ^ (A + 2)) * (H * Real.log X ^ (A + 2)) := by
          field_simp
      _ ≤ (1 / Real.log X ^ (A + 2)) * windowY X ε := h' 
  calc H * (H / Real.sqrt (windowY X ε) + 1) ^ 2
      ≤ H * (2 * H / Real.sqrt (windowY X ε)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hHpos.le
    _ = 4 * H ^ 2 * (H / windowY X ε) := by
        rw [div_pow, mul_pow, Real.sq_sqrt hYpos.le]
        ring
    _ ≤ 4 * H ^ 2 * (1 / Real.log X ^ (A + 2)) :=
        mul_le_mul_of_nonneg_left hHY (by positivity)
    _ = 4 * H ^ 2 / Real.log X ^ (A + 2) := by ring

/-- LEAF: the arithmetic of the large H band. If Y (log X) ^ (A + 2) <= H, then
the integral bound H (sqrt Y + 1) ^ 2 that the crude weight gives is at most a
constant times H ^ 2 / (log X) ^ (A + 2), uniformly in the range
X ^ (7 / 18 + eps) <= H. Here Y is absorbed by H / (log X) ^ (A + 2), and the
remaining additive term by the growth of H against (log X) ^ (A + 2). -/
theorem leaf_absorption_large (A ε : ℝ) (hA : 0 < A) (hε : 0 < ε) :
    ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H →
      windowY X ε * Real.log X ^ (A + 2) ≤ H →
      H * (Real.sqrt (windowY X ε) + 1) ^ 2 ≤ C * H ^ 2 / Real.log X ^ (A + 2) := by
  refine ⟨4, 2, by norm_num, by norm_num, ?_⟩
  intro X H hX hHlo hlarge
  have hX1 : 1 ≤ X := by linarith
  have hXpos : 0 < X := by linarith
  have hLpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hLp : 0 < Real.log X ^ (A + 2) := Real.rpow_pos_of_pos hLpos _
  have hY1 : 1 ≤ windowY X ε := by
    rw [windowY]
    exact Real.one_le_rpow hX1 (by linarith)
  have hYpos : 0 < windowY X ε := by linarith
  have hroot1 : 1 ≤ Real.sqrt (windowY X ε) := Real.one_le_sqrt.mpr hY1
  have hHpos : 0 < H := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hHlo
  have hs : (Real.sqrt (windowY X ε) + 1) ^ 2 ≤
      (2 * Real.sqrt (windowY X ε)) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  have hYH : windowY X ε ≤ H / Real.log X ^ (A + 2) := by
    rw [le_div_iff₀ hLp]
    linarith [hlarge]
  calc H * (Real.sqrt (windowY X ε) + 1) ^ 2
      ≤ H * (2 * Real.sqrt (windowY X ε)) ^ 2 :=
        mul_le_mul_of_nonneg_left hs hHpos.le
    _ = 4 * H * windowY X ε := by
        rw [mul_pow, Real.sq_sqrt hYpos.le]
        ring
    _ ≤ 4 * H * (H / Real.log X ^ (A + 2)) :=
        mul_le_mul_of_nonneg_left hYH (by positivity)
    _ = 4 * H ^ 2 / Real.log X ^ (A + 2) := by ring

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
