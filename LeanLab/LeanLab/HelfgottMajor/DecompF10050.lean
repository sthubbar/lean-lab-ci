import LeanLab.HelfgottMajor.SPLIT_negative_bulk_mass_upper_window_le

/-!
# Split of `negative_bulk_mass_upper_window_quarter_high_le`

The target window `-(13 / 8) < ρ.val.im ≤ -(3 / 2)` is cut at its midpoint `-(25 / 16)` into two
disjoint half-windows. Each half is charged against one half of the mean weight budget and one half
of the shifted log weight budget, so the two leaf estimates add up exactly to the target budget of
one quarter of the mean weight integral plus three sixteenths of the shifted log weight integral.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF10050
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b
open MeasureTheory Set Filter Asymptotics
open scoped Topology FourierTransform

/-- The mass of the union of two disjoint sets is the sum of the two masses, for a summand on a
finite index type. -/
private lemma tsum_indicator_split_f10050 {α : Type*} [Finite α] (s₁ s₂ s : Set α) (f : α → ℝ)
    (hdisj : Disjoint s₁ s₂) (hunion : s₁ ∪ s₂ = s) :
    (∑' x, s.indicator f x) = (∑' x, s₁.indicator f x) + (∑' x, s₂.indicator f x) := by
  classical
  have h₁ : Summable (fun x => s₁.indicator f x) := Summable.of_finite
  have h₂ : Summable (fun x => s₂.indicator f x) := Summable.of_finite
  refine (tsum_congr ?_).trans (h₁.tsum_add h₂)
  intro x
  have h := Set.indicator_union_of_disjoint hdisj (f := f)
  rw [hunion] at h
  exact congrFun h x

/-- The original upper quarter window `-(13 / 8) < ρ.val.im ≤ -(3 / 2)` is the disjoint union of
its two halves at minus twenty-five sixteenths. Finiteness of the zero set in the critical strip
below a fixed height makes the indicator sum additive over this partition. -/
theorem negative_bulk_mass_upper_window_quarter_high_partition_F10050
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) ρ) =
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(25 / 16) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) ρ) +
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 16) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) ρ) := by
  classical
  have hfin : ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ T}).Finite := ZeroCount1623.stripZeros_finite χ T
  haveI : Finite {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ T} := hfin.to_subtype
  refine tsum_indicator_split_f10050
    (s₁ := {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T} | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(25 / 16) ∧ |ρ.val.im| ≤ 2})
    (s₂ := {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T} | -(25 / 16) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2})
    (s := {ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
        |ρ.im| ≤ T} | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2})
    (f := fun ρ => mellinMassTerm χ δ ρ.val) ?_ ?_
  · rw [Set.disjoint_left]
    intro x hx hy
    simp only [Set.mem_setOf_eq] at hx hy
    linarith [hx.2.1, hy.1]
  · ext x
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by linarith, h3⟩
      · exact ⟨by linarith, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : x.val.im ≤ -(25 / 16)
      · exact Or.inl ⟨h1, h4, h3⟩
      · exact Or.inr ⟨by linarith, h2, h3⟩

/-- The shifted log weight part of either leaf budget is nonnegative.  The norm of the derivative
is nonnegative, and the shifted log weight is nonnegative because `1 ≤ q` and `1 ≤ t` on the
integration interval. -/
private lemma shifted_log_budget_nonneg_F10050 {q : ℕ} [NeZero q] (δ T : ℝ) (hT : 1 ≤ T) :
    0 ≤ (3 / 32) * (∫ t in (1 : ℝ)..T,
      ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
        (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  have hI : 0 ≤ ∫ t in (1 : ℝ)..T,
      ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
        (0.15 * log ((q : ℝ) * t) + 3.389) := by
    refine intervalIntegral.integral_nonneg hT (fun t ht => ?_)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have hqt : (1 : ℝ) ≤ (q : ℝ) * t := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (q : ℝ) * t := mul_le_mul hq1 ht.1 (by norm_num) (by linarith)
    have hlog : 0 ≤ log ((q : ℝ) * t) := log_nonneg hqt
    have hw : 0 ≤ 0.15 * log ((q : ℝ) * t) + 3.389 := by linarith
    exact mul_nonneg (norm_nonneg _) hw
  exact mul_nonneg (by norm_num) hI

/-- LEAF 1 of 2, the lower half-window `-(13 / 8) < ρ.val.im ≤ -(25 / 16)`. Bound the multiplicity
weighted Mellin mass on this strictly narrower height window by one eighth of the mean weight
integral plus three thirty-seconds of the shifted log weight integral, strictly smaller budgets
than the target on a strictly smaller window. -/
theorem negative_bulk_mass_upper_window_quarter_high_low_le_F10050
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(25 / 16) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      (1 / 8) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      (3 / 32) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  have hderiv := shifted_log_budget_nonneg_F10050 (q := q) δ T hT
  sorry

/-- LEAF 2 of 2, the upper half-window `-(25 / 16) < ρ.val.im ≤ -(3 / 2)`. Bound the multiplicity
weighted Mellin mass on this strictly narrower height window by one eighth of the mean weight
integral plus three thirty-seconds of the shifted log weight integral, strictly smaller budgets
than the target on a strictly smaller window. -/
theorem negative_bulk_mass_upper_window_quarter_high_top_le_F10050
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(25 / 16) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤
      (1 / 8) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
        ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          log ((q : ℝ) * t / (2 * π)))) +
      (3 / 32) * (∫ t in (1 : ℝ)..T,
        ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
          (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  sorry

/-- The target upper quarter window estimate, assembled from its two half-window estimates: the
partition identity, addition of the two half inequalities, and rational arithmetic
`1 / 8 + 1 / 8 = 1 / 4` and `3 / 32 + 3 / 32 = 3 / 16`. -/
theorem negative_bulk_mass_upper_window_quarter_high_le_F10050 (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 1 ≤ T) : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}, Set.indicator {ρ | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2} (fun ρ => mellinMassTerm χ δ ρ.val) ρ) ≤ (1 / 4) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T, ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ * log ((q : ℝ) * t / (2 * π)))) + (3 / 16) * (∫ t in (1 : ℝ)..T, ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ * (0.15 * log ((q : ℝ) * t) + 3.389)) := by
  have hpart := negative_bulk_mass_upper_window_quarter_high_partition_F10050 q χ δ T hT
  have hlow := negative_bulk_mass_upper_window_quarter_high_low_le_F10050 q χ δ T hT
  have htop := negative_bulk_mass_upper_window_quarter_high_top_le_F10050 q χ δ T hT
  calc
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2}
          (fun ρ => mellinMassTerm χ δ ρ.val) ρ) =
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator {ρ | -(13 / 8) < ρ.val.im ∧ ρ.val.im ≤ -(25 / 16) ∧ |ρ.val.im| ≤ 2}
            (fun ρ => mellinMassTerm χ δ ρ.val) ρ) +
        (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
          0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
          Set.indicator {ρ | -(25 / 16) < ρ.val.im ∧ ρ.val.im ≤ -(3 / 2) ∧ |ρ.val.im| ≤ 2}
            (fun ρ => mellinMassTerm χ δ ρ.val) ρ) := hpart
    _ ≤ ((1 / 8) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
            ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
              log ((q : ℝ) * t / (2 * π)))) +
          (3 / 32) * (∫ t in (1 : ℝ)..T,
            ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
              (0.15 * log ((q : ℝ) * t) + 3.389))) +
        ((1 / 8) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
            ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
              log ((q : ℝ) * t / (2 * π)))) +
          (3 / 32) * (∫ t in (1 : ℝ)..T,
            ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
              (0.15 * log ((q : ℝ) * t) + 3.389))) := add_le_add hlow htop
    _ = (1 / 4) * ((1 / (2 * π)) * (∫ t in (1 : ℝ)..T,
          ‖gaussianMellin δ ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
            log ((q : ℝ) * t / (2 * π)))) +
        (3 / 16) * (∫ t in (1 : ℝ)..T,
          ‖deriv (gaussianMellin δ) ((1 / 2 : ℂ) - (t : ℝ) * Complex.I)‖ *
            (0.15 * log ((q : ℝ) * t) + 3.389)) := by ring

end LeanLab.HelfgottMajor.DecompF10050
