/-
PP1993 page 48 display 24, the Saffari and Vaughan dyadic reduction.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
This step is separated from density and the explicit formula.
New paper proposition definitions require source review.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Decomp489a

namespace LeanLab.Languasco2004.Decomp489f
open Finset Real MeasureTheory Decomp279b Decomp489a
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 48 display 24: the untruncated short character sum on the right.
Unlike the left side, the right side has no cutoff at Y. -/
def untruncatedShortSum {q : ℕ} (χ : DirichletCharacter ℂ q) (x h : ℝ) : ℂ :=
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)

/-- Page 48 display 24, in an upper bound form avoiding a supremum.
The M and theta intervals retain the printed strict upper endpoints.
V bounds all integrals under the two suprema, before any zero estimate.
The final clipped strip retains an additional C qQ log squared N term. -/
def DyadicCharacterReduction : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N Y Q : ℝ, Real.exp 1 ≤ N → Y ≤ N → 1 ≤ Q →
    ∀ q : ℕ, 1 ≤ q → 100 * (q : ℝ) * Q ≤ Y → ∀ χ : DirichletCharacter ℂ q,
    ∀ V : ℝ, 0 ≤ V →
      (∀ M θ : ℝ, 100 * (q : ℝ) * Q ≤ M → M < Y →
        (q : ℝ) * Q / (20 * M) ≤ θ → θ < 20 * (q : ℝ) * Q / M →
        (∫ x in Set.Icc M (3 * M), ‖untruncatedShortSum χ x (θ * x)‖ ^ 2) ≤ V) →
      (1 / ((q : ℝ) * Q) ^ 2) *
        (∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
          ‖shortCharacterSum χ Y x ((q : ℝ) * Q / 2)‖ ^ 2) ≤
        C * Real.log N / ((q : ℝ) * Q) ^ 2 * V +
          C * ((q : ℝ) * Q) * Real.log N ^ (2 : ℕ)

section Decomp489fHelpers

/-- A prefix sum over `Ioc 0 b` splits at `a`. -/
private lemma sum_Ioc_prefix_sub (g : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ n ∈ Finset.Ioc a b, g n) =
      (∑ n ∈ Finset.Ioc 0 b, g n) - (∑ n ∈ Finset.Ioc 0 a, g n) := by
  have h := Finset.sum_Ioc_consecutive g (Nat.zero_le a) hab
  rw [eq_sub_iff_add_eq, add_comm]
  exact h

/-- The untruncated sum is the difference of two prefix sums. -/
private lemma untruncated_eq_prefix_sub {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x η : ℝ} (hη : 0 ≤ η) :
    untruncatedShortSum χ x η =
      (∑ n ∈ Finset.Ioc 0 ⌊x + η⌋₊, ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)) -
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)) := by
  unfold untruncatedShortSum
  exact sum_Ioc_prefix_sub (fun n : ℕ => ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0))
    (Nat.floor_mono (le_add_of_nonneg_right hη))

/-- Telescoping identity for the untruncated sums. -/
private lemma untruncated_telescope {q : ℕ} (χ : DirichletCharacter ℂ q)
    {x h v : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) :
    untruncatedShortSum χ x h =
      untruncatedShortSum χ x (h + v) - untruncatedShortSum χ (x + h) v := by
  rw [untruncated_eq_prefix_sub χ hh, untruncated_eq_prefix_sub χ (by linarith : 0 ≤ h + v),
    untruncated_eq_prefix_sub χ hv]
  have harg : (x + h) + v = x + (h + v) := by ring
  rw [harg]
  ring

/-- The prefix sum is measurable in the real cutoff. -/
private lemma measurable_prefix (g : ℕ → ℂ) :
    Measurable (fun x : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n) := by
  have hP : Measurable (fun m : ℕ => ∑ n ∈ Finset.Ioc 0 m, g n) := Measurable.of_discrete
  exact hP.comp Nat.measurable_floor

/-- Monotonicity of the prefix bound. -/
private lemma norm_prefix_le (g : ℕ → ℂ) {m B : ℕ} (hmB : m ≤ B) :
    ‖∑ n ∈ Finset.Ioc 0 m, g n‖ ≤ ∑ n ∈ Finset.Ioc 0 B, ‖g n‖ := by
  calc ‖∑ n ∈ Finset.Ioc 0 m, g n‖ ≤ ∑ n ∈ Finset.Ioc 0 m, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Ioc 0 B, ‖g n‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => norm_nonneg _)
      intro n hn
      simp only [Finset.mem_Ioc] at hn ⊢
      exact ⟨hn.1, hn.2.trans hmB⟩

/-- An element of an unordered Ioc interval is bounded in absolute value by the endpoint sum. -/
private lemma abs_le_abs_add_of_mem_uIoc {a b y : ℝ} (hy : y ∈ Set.uIoc a b) :
    |y| ≤ |a| + |b| := by
  rw [Set.uIoc] at hy
  have hmin : y ≥ -( |a| + |b| ) := by
    have ha : -( |a| + |b| ) ≤ a := by
      have := neg_abs_le a
      have := abs_nonneg b
      linarith
    have hb : -( |a| + |b| ) ≤ b := by
      have := neg_abs_le b
      have := abs_nonneg a
      linarith
    exact (le_min ha hb).trans hy.1.le
  have hmax : y ≤ |a| + |b| := by
    have ha : a ≤ |a| + |b| := by
      have := le_abs_self a
      have := abs_nonneg b
      linarith
    have hb : b ≤ |a| + |b| := by
      have := le_abs_self b
      have := abs_nonneg a
      linarith
    exact hy.2.trans (max_le ha hb)
  exact abs_le.mpr ⟨hmin, hmax⟩

/-- A bounded rectangle of unordered intervals has finite product measure. -/
private lemma prod_uIoc_lt_top (a b c d : ℝ) :
    (volume.prod volume) (Set.uIoc a b ×ˢ Set.uIoc c d) < ⊤ := by
  rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
  · rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  · rw [Set.uIoc_of_le hab, Set.uIoc_of_ge hcd, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  · rw [Set.uIoc_of_ge hab, Set.uIoc_of_le hcd, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  · rw [Set.uIoc_of_ge hab, Set.uIoc_of_ge hcd, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top

/-- The measurable two-dimensional prefix difference. -/
private lemma measurable_prefix_diff_2d (g : ℕ → ℂ) :
    Measurable (fun p : ℝ × ℝ =>
      (∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
      (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)) := by
  have h1 : Measurable (fun p : ℝ × ℝ => ∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) :=
    (measurable_prefix g).comp (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1 + p.2 * p.1))
  have h2 : Measurable (fun p : ℝ × ℝ => ∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n) :=
    (measurable_prefix g).comp (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1))
  exact h1.sub h2

/-- The squared prefix difference is integrable on every positive rectangle. -/
private lemma integrableOn_prefix_diff_2d (g : ℕ → ℂ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    IntegrableOn (fun p : ℝ × ℝ =>
        ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ^ 2)
      (Set.uIoc a b ×ˢ Set.uIoc c d) (volume.prod volume) := by
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊b + d * b⌋₊, ‖g n‖ with hS
  refine IntegrableOn.of_bound (C := (2 * S) ^ 2)
    (prod_uIoc_lt_top a b c d) ?_ ?_
  · exact ((measurable_prefix_diff_2d g).norm.pow_const 2).aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff'
      (measurableSet_uIoc.prod measurableSet_uIoc)]
    filter_upwards with p hp
    rw [Set.mem_prod] at hp
    have hp1 : p.1 ∈ Set.uIoc a b := hp.1
    have hp2 : p.2 ∈ Set.uIoc c d := hp.2
    rw [Set.uIoc_of_le hab] at hp1
    rw [Set.uIoc_of_le hcd] at hp2
    have hp1nn : 0 ≤ p.1 := ha.trans hp1.1.le
    have hp2nn : 0 ≤ p.2 := hc.trans hp2.1.le
    have hp1le : p.1 ≤ b := hp1.2
    have hp2le : p.2 ≤ d := hp2.2
    have hbd : b ≤ b + d * b := by
      have hb : 0 ≤ b := ha.trans hab
      have hdb : 0 ≤ d * b := mul_nonneg (hc.trans hcd) hb
      linarith
    have hprod : p.2 * p.1 ≤ d * b := by
      have h1 : p.2 * p.1 ≤ d * p.1 := mul_le_mul_of_nonneg_right hp2le hp1nn
      have h2 : d * p.1 ≤ d * b := mul_le_mul_of_nonneg_left hp1le (hc.trans hcd)
      linarith
    have hfloor1 : ⌊p.1 + p.2 * p.1⌋₊ ≤ ⌊b + d * b⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hfloor2 : ⌊p.1⌋₊ ≤ ⌊b + d * b⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hbound : ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ≤ 2 * S := by
      calc ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
            (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖
          ≤ ‖∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n‖ +
            ‖∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n‖ := norm_sub_le _ _
        _ ≤ S + S := add_le_add (norm_prefix_le g hfloor1) (norm_prefix_le g hfloor2)
        _ = 2 * S := by ring
    have hnn : 0 ≤ ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- The same with an extra first-variable factor. -/
private lemma integrableOn_prefix_mul_2d (g : ℕ → ℂ) {a b c d : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hc : 0 ≤ c) (hcd : c ≤ d) :
    IntegrableOn (fun p : ℝ × ℝ =>
        p.1 * ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ^ 2)
      (Set.uIoc a b ×ˢ Set.uIoc c d) (volume.prod volume) := by
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊b + d * b⌋₊, ‖g n‖ with hS
  refine IntegrableOn.of_bound (C := b * (2 * S) ^ 2)
    (prod_uIoc_lt_top a b c d) ?_ ?_
  · have hm := (measurable_prefix_diff_2d g).norm.pow_const 2
    exact (measurable_fst.mul hm).aestronglyMeasurable
  · rw [MeasureTheory.ae_restrict_iff'
      (measurableSet_uIoc.prod measurableSet_uIoc)]
    filter_upwards with p hp
    rw [Set.mem_prod] at hp
    have hp1 : p.1 ∈ Set.uIoc a b := hp.1
    have hp2 : p.2 ∈ Set.uIoc c d := hp.2
    rw [Set.uIoc_of_le hab] at hp1
    rw [Set.uIoc_of_le hcd] at hp2
    have hp1nn : 0 ≤ p.1 := ha.trans hp1.1.le
    have hp2nn : 0 ≤ p.2 := hc.trans hp2.1.le
    have hp1le : p.1 ≤ b := hp1.2
    have hp2le : p.2 ≤ d := hp2.2
    have hdb : 0 ≤ d * b := mul_nonneg (hc.trans hcd) (ha.trans hab)
    have hprod : p.2 * p.1 ≤ d * b := by
      have h1 : p.2 * p.1 ≤ d * p.1 := mul_le_mul_of_nonneg_right hp2le hp1nn
      have h2 : d * p.1 ≤ d * b := mul_le_mul_of_nonneg_left hp1le (hc.trans hcd)
      linarith
    have hfloor1 : ⌊p.1 + p.2 * p.1⌋₊ ≤ ⌊b + d * b⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hfloor2 : ⌊p.1⌋₊ ≤ ⌊b + d * b⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hbound : ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ≤ 2 * S := by
      calc ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
            (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖
          ≤ ‖∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n‖ +
            ‖∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n‖ := norm_sub_le _ _
        _ ≤ S + S := add_le_add (norm_prefix_le g hfloor1) (norm_prefix_le g hfloor2)
        _ = 2 * S := by ring
    have hnn : 0 ≤ ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ^ 2 := sq_nonneg _
    have hsq : ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ^ 2 ≤ (2 * S) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbound 2
    have hnonneg : 0 ≤ p.1 * ‖(∑ n ∈ Finset.Ioc 0 ⌊p.1 + p.2 * p.1⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊p.1⌋₊, g n)‖ ^ 2 := mul_nonneg hp1nn hnn
    rw [Real.norm_of_nonneg hnonneg]
    have h2S : 0 ≤ (2 * S) ^ 2 := sq_nonneg _
    exact mul_le_mul hp1le hsq hnn (ha.trans hab)

/-- Generic param integrability for an inner interval integral. -/
private lemma intervalIntegrable_param2d (F : ℝ × ℝ → ℝ) (hF : StronglyMeasurable F)
    {a b c d C : ℝ} (hcd : c ≤ d)
    (hbd : ∀ y ∈ Set.uIoc a b, ∀ w ∈ Set.uIoc c d, ‖F (y, w)‖ ≤ C) :
    IntervalIntegrable (fun y : ℝ => ∫ w in c..d, F (y, w)) volume a b := by
  have hsm : StronglyMeasurable (fun y : ℝ => ∫ w in c..d, F (y, w)) := by
    have hEq : (fun y : ℝ => ∫ w in c..d, F (y, w))
        = fun y => ∫ w, (Set.Ioc c d).indicator (fun w => F (y, w)) w := by
      funext y
      rw [intervalIntegral.integral_of_le (f := fun w => F (y, w)) hcd,
        ← MeasureTheory.integral_indicator measurableSet_Ioc]
    rw [hEq]
    have hpt : StronglyMeasurable (fun p : ℝ × ℝ =>
        (Set.Ioc c d).indicator (fun w => F (p.1, w)) p.2) := by
      have hEq2 : (fun p : ℝ × ℝ => (Set.Ioc c d).indicator (fun w => F (p.1, w)) p.2)
          = ((Set.univ : Set ℝ) ×ˢ Set.Ioc c d).indicator F := by
        funext p
        by_cases hp : p.2 ∈ Set.Ioc c d
        · have hp' : p ∈ (Set.univ : Set ℝ) ×ˢ Set.Ioc c d := ⟨trivial, hp⟩
          rw [Set.indicator_of_mem hp', Set.indicator_of_mem hp]
        · have hp' : p ∉ (Set.univ : Set ℝ) ×ˢ Set.Ioc c d := fun h => hp h.2
          rw [Set.indicator_of_notMem hp', Set.indicator_of_notMem hp]
      rw [hEq2]
      exact hF.indicator (MeasurableSet.univ.prod measurableSet_Ioc)
    exact hpt.integral_prod_right'
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := C * (d - c)) ?_ hsm.aestronglyMeasurable ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with y hy
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := C)
      (f := fun w => F (y, w)) (fun w hw => hbd y hy w hw)
    rwa [abs_of_nonneg (by linarith : (0:ℝ) ≤ d - c)] at h3

/-- The swapped orientation. -/
private lemma intervalIntegrable_param2d_swap (F : ℝ × ℝ → ℝ) (hF : StronglyMeasurable F)
    {a b c d C : ℝ} (hab : a ≤ b)
    (hbd : ∀ z ∈ Set.uIoc c d, ∀ y ∈ Set.uIoc a b, ‖F (y, z)‖ ≤ C) :
    IntervalIntegrable (fun z : ℝ => ∫ y in a..b, F (y, z)) volume c d := by
  have hF' : StronglyMeasurable (fun p : ℝ × ℝ => F (p.2, p.1)) :=
    hF.comp_measurable measurable_swap
  have h := intervalIntegrable_param2d (fun p : ℝ × ℝ => F (p.2, p.1)) hF'
    (a := c) (b := d) (c := a) (d := b) (C := C) hab
    (fun z hz y hy => hbd z hz y hy)
  simpa only [Function.comp_apply] using h

/-- A nonnegative interval integral is monotone in the interval. -/
private lemma integral_le_of_subinterval {f : ℝ → ℝ}
    (hf : ∀ a c, IntervalIntegrable f volume a c) (hnn : ∀ x, 0 ≤ f x) {a b c d : ℝ}
    (h1 : a ≤ c) (h2 : c ≤ b) (h3 : b ≤ d) :
    (∫ x in c..b, f x) ≤ ∫ x in a..d, f x := by
  have e1 : (∫ x in a..d, f x) = (∫ x in a..c, f x) + (∫ x in c..d, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf a c) (hf c d)).symm
  have e2 : (∫ x in c..d, f x) = (∫ x in c..b, f x) + (∫ x in b..d, f x) :=
    (intervalIntegral.integral_add_adjacent_intervals (hf c b) (hf b d)).symm
  have h0a : 0 ≤ ∫ x in a..c, f x := intervalIntegral.integral_nonneg h1 (fun u _ => hnn u)
  have h0b : 0 ≤ ∫ x in b..d, f x := intervalIntegral.integral_nonneg h3 (fun u _ => hnn u)
  linarith

/-- Interval integrability of a difference of two affine-floor prefix sums. -/
private lemma intervalIntegrable_prefix_affine (g : ℕ → ℂ) (α₁ β₁ α₂ β₂ : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ =>
      ‖(∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) -
       (∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n)‖ ^ 2) volume a b := by
  have hmeas : Measurable (fun y : ℝ =>
      ‖(∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) -
       (∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n)‖ ^ 2) := by
    have h1 : Measurable (fun y : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) :=
      (measurable_prefix g).comp (by fun_prop)
    have h2 : Measurable (fun y : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n) :=
      (measurable_prefix g).comp (by fun_prop)
    exact (h1.sub h2).norm.pow_const 2
  set T : ℝ := (|α₁| + |α₂|) * (|a| + |b| + 1) + |β₁| + |β₂| with hT
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊T⌋₊, ‖g n‖ with hS
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := (2 * S) ^ 2) ?_ hmeas.aestronglyMeasurable ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with y hy
    have hyabs : |y| ≤ |a| + |b| := abs_le_abs_add_of_mem_uIoc hy
    have hyR : |y| ≤ |a| + |b| + 1 := by linarith
    have harg1 : |α₁ * y + β₁| ≤ T := by
      calc |α₁ * y + β₁| ≤ |α₁ * y| + |β₁| := abs_add_le _ _
        _ = |α₁| * |y| + |β₁| := by rw [abs_mul]
        _ ≤ |α₁| * (|a| + |b| + 1) + |β₁| := by
            have := mul_le_mul_of_nonneg_left hyR (abs_nonneg α₁)
            linarith
        _ ≤ T := by
            dsimp [T]
            have : 0 ≤ |α₂| * (|a| + |b| + 1) + |β₂| := by positivity
            linarith
    have harg2 : |α₂ * y + β₂| ≤ T := by
      calc |α₂ * y + β₂| ≤ |α₂ * y| + |β₂| := abs_add_le _ _
        _ = |α₂| * |y| + |β₂| := by rw [abs_mul]
        _ ≤ |α₂| * (|a| + |b| + 1) + |β₂| := by
            have := mul_le_mul_of_nonneg_left hyR (abs_nonneg α₂)
            linarith
        _ ≤ T := by
            dsimp [T]
            have : 0 ≤ |α₁| * (|a| + |b| + 1) + |β₁| := by positivity
            linarith
    have hTnn : 0 ≤ T := by dsimp [T]; positivity
    have hf1 : ⌊α₁ * y + β₁⌋₊ ≤ ⌊T⌋₊ := by
      apply Nat.floor_mono
      exact (le_abs_self _).trans harg1
    have hf2 : ⌊α₂ * y + β₂⌋₊ ≤ ⌊T⌋₊ := by
      apply Nat.floor_mono
      exact (le_abs_self _).trans harg2
    have hbound : ‖(∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n)‖ ≤ 2 * S := by
      calc ‖(∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) -
            (∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n)‖
          ≤ ‖∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n‖ +
            ‖∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n‖ := norm_sub_le _ _
        _ ≤ S + S := add_le_add (norm_prefix_le g hf1) (norm_prefix_le g hf2)
        _ = 2 * S := by ring
    have hnn := sq_nonneg ‖(∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n)‖
    rw [Real.norm_of_nonneg hnn]
    exact pow_le_pow_left₀ (norm_nonneg _) hbound 2

/-- Interval integrability of the clipped short character sum squared. -/
private lemma intervalIntegrable_shortCharacterSum_sq {q : ℕ} (χ : DirichletCharacter ℂ q)
    (Y h a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => ‖shortCharacterSum χ Y x h‖ ^ 2) volume a b := by
  set g : ℕ → ℂ := fun n => ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0) with hg
  set S : ℝ := ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖g n‖ with hS
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (C := S ^ 2) ?_ ?_ ?_
  · rw [Set.uIoc]
    exact measure_Ioc_lt_top
  · apply Measurable.aestronglyMeasurable
    have hrewrite : (fun x : ℝ => ‖shortCharacterSum χ Y x h‖ ^ 2) =
        fun x : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
          (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then g n else 0)‖ ^ 2 := by
      funext x
      unfold shortCharacterSum
      rw [Finset.sum_filter]
    rw [hrewrite]
    have hinner : Measurable (fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then g n else 0)) := by
      refine Finset.measurable_sum _ (fun n _ => ?_)
      have hset : MeasurableSet {x : ℝ | x < (n : ℝ) ∧ (n : ℝ) ≤ x + h} := by
        have h1 : MeasurableSet {x : ℝ | x < (n : ℝ)} :=
          measurableSet_lt measurable_id measurable_const
        have h2 : MeasurableSet {x : ℝ | (n : ℝ) ≤ x + h} :=
          measurableSet_le measurable_const (by fun_prop)
        exact h1.inter h2
      exact Measurable.ite hset measurable_const measurable_const
    exact (hinner.norm).pow_const 2
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with x hx
    have hnn : 0 ≤ ‖shortCharacterSum χ Y x h‖ ^ 2 := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hsum : ‖shortCharacterSum χ Y x h‖ ≤ S := by
      unfold shortCharacterSum
      calc ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), g n‖
          ≤ ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), ‖g n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, ‖g n‖ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun n _ _ => norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) hsum 2

/-- A norm-square difference bound. -/
private lemma norm_sub_sq_le_two (a b : ℂ) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- A difference of two prefix sums is bounded by twice the full prefix bound. -/
private lemma norm_prefix_sub_le (g : ℕ → ℂ) {m₁ m₂ B : ℕ}
    (h₁ : m₁ ≤ B) (h₂ : m₂ ≤ B) :
    ‖(∑ n ∈ Finset.Ioc 0 m₁, g n) - (∑ n ∈ Finset.Ioc 0 m₂, g n)‖ ≤
      2 * ∑ n ∈ Finset.Ioc 0 B, ‖g n‖ := by
  calc ‖(∑ n ∈ Finset.Ioc 0 m₁, g n) - (∑ n ∈ Finset.Ioc 0 m₂, g n)‖
      ≤ ‖∑ n ∈ Finset.Ioc 0 m₁, g n‖ + ‖∑ n ∈ Finset.Ioc 0 m₂, g n‖ := norm_sub_le _ _
    _ ≤ (∑ n ∈ Finset.Ioc 0 B, ‖g n‖) + (∑ n ∈ Finset.Ioc 0 B, ‖g n‖) :=
        add_le_add (norm_prefix_le g h₁) (norm_prefix_le g h₂)
    _ = 2 * ∑ n ∈ Finset.Ioc 0 B, ‖g n‖ := by ring

/-- Strong measurability of a two-dimensional affine prefix difference squared. -/
private lemma stronglyMeasurable_prefix_diff_2d_affine (g : ℕ → ℂ)
    (φ₁ φ₂ : ℝ × ℝ → ℝ) (hφ₁ : Measurable φ₁) (hφ₂ : Measurable φ₂) :
    StronglyMeasurable (fun p : ℝ × ℝ =>
      ‖(∑ n ∈ Finset.Ioc 0 ⌊φ₁ p⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊φ₂ p⌋₊, g n)‖ ^ 2) := by
  have h1 : Measurable (fun p : ℝ × ℝ => ∑ n ∈ Finset.Ioc 0 ⌊φ₁ p⌋₊, g n) :=
    (measurable_prefix g).comp hφ₁
  have h2 : Measurable (fun p : ℝ × ℝ => ∑ n ∈ Finset.Ioc 0 ⌊φ₂ p⌋₊, g n) :=
    (measurable_prefix g).comp hφ₂
  exact ((h1.sub h2).norm.pow_const 2).stronglyMeasurable

/-- Strong measurability of a one-dimensional affine prefix difference squared. -/
private lemma stronglyMeasurable_prefix_diff_1d_affine (g : ℕ → ℂ)
    (α₁ β₁ α₂ β₂ : ℝ) :
    StronglyMeasurable (fun y : ℝ =>
      ‖(∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) -
       (∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n)‖ ^ 2) := by
  have h1 : Measurable (fun y : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊α₁ * y + β₁⌋₊, g n) :=
    (measurable_prefix g).comp (by fun_prop)
  have h2 : Measurable (fun y : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊α₂ * y + β₂⌋₊, g n) :=
    (measurable_prefix g).comp (by fun_prop)
  exact ((h1.sub h2).norm.pow_const 2).stronglyMeasurable

/-- The pointwise averaging inequality for a fixed window. -/
private lemma prefix_averaging_step (g : ℕ → ℂ) {A Y h : ℝ}
    (hA : 0 < A) (hAY : A ≤ Y) (hh : 0 < h) :
    h * ∫ x in A..Y,
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 ≤
      2 * ((∫ x in A..Y, ∫ v in h..(2 * h),
              ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) +
           (∫ x in A..Y, ∫ v in h..(2 * h),
              ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
               (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2)) := by
  set P : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, g n with hPdef
  have hh2 : h ≤ 2 * h := by linarith
  set F1 : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + h + p.2⌋₊ - P ⌊p.1⌋₊‖ ^ 2 with hF1def
  set F2 : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + h + p.2⌋₊ - P ⌊p.1 + h⌋₊‖ ^ 2 with hF2def
  have hF1sm : StronglyMeasurable F1 := by
    dsimp [F1]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + h + p.2) (fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)
  have hF2sm : StronglyMeasurable F2 := by
    dsimp [F2]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + h + p.2) (fun p : ℝ × ℝ => p.1 + h)
      (by fun_prop) (by fun_prop)
  have hinner1_int : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ => ∫ w in h..(2 * h), F1 (y, w)) volume a b := by
    intro a b
    -- bound on an arbitrary y-interval
    set R : ℝ := |a| + |b| + 1 with hR
    set S' : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊R + 3 * h⌋₊, ‖g n‖ with hS'
    have hbd : ∀ y ∈ Set.uIoc a b, ∀ w ∈ Set.uIoc h (2 * h), ‖F1 (y, w)‖ ≤ (2 * S') ^ 2 := by
      intro y hy w hw
      have hyabs : |y| ≤ |a| + |b| := abs_le_abs_add_of_mem_uIoc hy
      have hyR : y ≤ R := by
        have : y ≤ |y| := le_abs_self y
        dsimp [R]; linarith
      have hyR0 : 0 ≤ R := by dsimp [R]; positivity
      have hwle : w ≤ 2 * h := (Set.uIoc_of_le hh2 ▸ hw).2
      have hw0 : 0 ≤ w := hh.le.trans (Set.uIoc_of_le hh2 ▸ hw).1.le
      have hhR : 0 ≤ h := hh.le
      have hf1 : ⌊y + h + w⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
        apply Nat.floor_mono
        linarith
      have hf2 : ⌊y⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
        apply Nat.floor_mono
        dsimp [R] at *; linarith
      have hnn : 0 ≤ ‖P ⌊y + h + w⌋₊ - P ⌊y⌋₊‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hbd' : ‖P ⌊y + h + w⌋₊ - P ⌊y⌋₊‖ ≤ 2 * S' := by
        dsimp [P, S'] at *
        exact norm_prefix_sub_le g hf1 hf2
      exact pow_le_pow_left₀ (norm_nonneg _) hbd' 2
    exact intervalIntegrable_param2d F1 hF1sm hh2 hbd
  have hinner2_int : ∀ a b : ℝ,
      IntervalIntegrable (fun y : ℝ => ∫ w in h..(2 * h), F2 (y, w)) volume a b := by
    intro a b
    set R : ℝ := |a| + |b| + 1 with hR
    set S' : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊R + 3 * h⌋₊, ‖g n‖ with hS'
    have hbd : ∀ y ∈ Set.uIoc a b, ∀ w ∈ Set.uIoc h (2 * h), ‖F2 (y, w)‖ ≤ (2 * S') ^ 2 := by
      intro y hy w hw
      have hyabs : |y| ≤ |a| + |b| := abs_le_abs_add_of_mem_uIoc hy
      have hyR : y ≤ R := by
        have : y ≤ |y| := le_abs_self y
        dsimp [R]; linarith
      have hyR0 : 0 ≤ R := by dsimp [R]; positivity
      have hwle : w ≤ 2 * h := (Set.uIoc_of_le hh2 ▸ hw).2
      have hw0 : 0 ≤ w := hh.le.trans (Set.uIoc_of_le hh2 ▸ hw).1.le
      have hhR : 0 ≤ h := hh.le
      have hf1 : ⌊y + h + w⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
        apply Nat.floor_mono
        linarith
      have hf2 : ⌊y + h⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
        apply Nat.floor_mono
        dsimp [R] at *; linarith
      have hnn : 0 ≤ ‖P ⌊y + h + w⌋₊ - P ⌊y + h⌋₊‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hbd' : ‖P ⌊y + h + w⌋₊ - P ⌊y + h⌋₊‖ ≤ 2 * S' := by
        dsimp [P, S'] at *
        exact norm_prefix_sub_le g hf1 hf2
      exact pow_le_pow_left₀ (norm_nonneg _) hbd' 2
    exact intervalIntegrable_param2d F2 hF2sm hh2 hbd
  -- pointwise in x after v integration
  have hpt : ∀ x ∈ Set.Icc A Y,
      h * ‖P ⌊x + h⌋₊ - P ⌊x⌋₊‖ ^ 2 ≤
        2 * ((∫ w in h..(2 * h), F1 (x, w)) + ∫ w in h..(2 * h), F2 (x, w)) := by
    intro x hx
    have hx0 : 0 < x := hA.trans_le hx.1
    have hconst : (∫ _w in h..(2 * h), (1 : ℝ)) = h := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have hle' : ∀ w : ℝ, ‖P ⌊x + h⌋₊ - P ⌊x⌋₊‖ ^ 2 ≤
        2 * F1 (x, w) + 2 * F2 (x, w) := by
      intro w
      dsimp [F1, F2]
      have htel : P ⌊x + h⌋₊ - P ⌊x⌋₊ =
          (P ⌊x + h + w⌋₊ - P ⌊x⌋₊) - (P ⌊x + h + w⌋₊ - P ⌊x + h⌋₊) := by ring
      rw [htel]
      exact norm_sub_sq_le_two _ _
    have hint1 : IntervalIntegrable (fun w : ℝ => F1 (x, w)) volume h (2 * h) := by
      dsimp [F1]
      have h := intervalIntegrable_prefix_affine g 1 (x + h) 0 x h (2 * h)
      simpa [P, one_mul, add_zero, add_comm, add_left_comm, add_assoc] using h
    have hint2 : IntervalIntegrable (fun w : ℝ => F2 (x, w)) volume h (2 * h) := by
      dsimp [F2]
      have h := intervalIntegrable_prefix_affine g 1 (x + h) 0 (x + h) h (2 * h)
      simpa [P, one_mul, add_zero, add_comm, add_left_comm, add_assoc] using h
    have hcint : IntervalIntegrable (fun _w : ℝ => ‖P ⌊x + h⌋₊ - P ⌊x⌋₊‖ ^ 2) volume h (2 * h) :=
      intervalIntegrable_const
    have hrhsint : IntervalIntegrable (fun w : ℝ => 2 * F1 (x, w) + 2 * F2 (x, w))
        volume h (2 * h) := by
      simpa only [smul_eq_mul] using (hint1.const_mul 2).add (hint2.const_mul 2)
    have hmono := intervalIntegral.integral_mono_on hh2 hcint hrhsint (fun w _ => hle' w)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hsub : (2 * h - h) = h := by ring
    rw [hsub] at hmono
    calc h * ‖P ⌊x + h⌋₊ - P ⌊x⌋₊‖ ^ 2
        ≤ ∫ w in h..(2 * h), (2 * F1 (x, w) + 2 * F2 (x, w)) := hmono
      _ = 2 * ((∫ w in h..(2 * h), F1 (x, w)) + ∫ w in h..(2 * h), F2 (x, w)) := by
          rw [intervalIntegral.integral_add (hint1.const_mul 2) (hint2.const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
          ring
  -- integrate over x
  have hleft_int : IntervalIntegrable (fun x : ℝ =>
      h * ‖P ⌊x + h⌋₊ - P ⌊x⌋₊‖ ^ 2) volume A Y := by
    have hint := intervalIntegrable_prefix_affine g 1 h 1 0 A Y
    simpa [P, mul_one, one_mul, add_zero, smul_eq_mul] using hint.const_mul h
  have hright_int : IntervalIntegrable (fun x : ℝ =>
      2 * ((∫ w in h..(2 * h), F1 (x, w)) + ∫ w in h..(2 * h), F2 (x, w)))
      volume A Y := by
    exact ((hinner1_int A Y).add (hinner2_int A Y)).const_mul 2
  have hmono := intervalIntegral.integral_mono_on hAY hleft_int hright_int hpt
  rw [intervalIntegral.integral_const_mul] at hmono
  -- rewrite inner integrals to match statement
  have hF1rewrite : ∀ x : ℝ, ∫ w in h..(2 * h), F1 (x, w) =
      ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 := by
    intro x
    apply intervalIntegral.integral_congr
    intro v _
    dsimp [F1, P]
  have hF2rewrite : ∀ x : ℝ, ∫ w in h..(2 * h), F2 (x, w) =
      ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2 := by
    intro x
    apply intervalIntegral.integral_congr
    intro v _
    dsimp [F2, P]
  -- convert hmono
  have h12 : (∫ x in A..Y, 2 * ((∫ w in h..(2 * h), F1 (x, w)) +
        ∫ w in h..(2 * h), F2 (x, w))) =
      2 * ((∫ x in A..Y, ∫ w in h..(2 * h), F1 (x, w)) +
        (∫ x in A..Y, ∫ w in h..(2 * h), F2 (x, w))) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_add (hinner1_int A Y) (hinner2_int A Y)]
  rw [h12] at hmono
  simp_rw [hF1rewrite, hF2rewrite] at hmono
  exact hmono

/-- Integrability in the first variable of the first shifted inner integral. -/
private lemma intervalIntegrable_inner_F1 (g : ℕ → ℂ) {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => ∫ w in h..(2 * h),
      ‖(∑ n ∈ Finset.Ioc 0 ⌊y + h + w⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, g n)‖ ^ 2)
      volume a b := by
  set P : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, g n with hPdef
  set F : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + h + p.2⌋₊ - P ⌊p.1⌋₊‖ ^ 2 with hFdef
  have hFsm : StronglyMeasurable F := by
    dsimp [F]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + h + p.2) (fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)
  set R : ℝ := |a| + |b| + 1 with hR
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊R + 3 * h⌋₊, ‖g n‖ with hS
  have hbound : ∀ y ∈ Set.uIoc a b, ∀ w ∈ Set.uIoc h (2 * h), ‖F (y, w)‖ ≤ (2 * S) ^ 2 := by
    intro y hy w hw
    have hyabs : |y| ≤ |a| + |b| := abs_le_abs_add_of_mem_uIoc hy
    have hyR : y ≤ R := by
      have : y ≤ |y| := le_abs_self y
      dsimp [R]; linarith
    have hw2 : h ≤ 2 * h := by linarith
    have hwmem := hw
    rw [Set.uIoc_of_le hw2] at hwmem
    have hwle : w ≤ 2 * h := hwmem.2
    have hf1 : ⌊y + h + w⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hf2 : ⌊y⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
      apply Nat.floor_mono
      dsimp [R] at *; linarith
    have hnn : 0 ≤ ‖P ⌊y + h + w⌋₊ - P ⌊y⌋₊‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hbd : ‖P ⌊y + h + w⌋₊ - P ⌊y⌋₊‖ ≤ 2 * S := by
      dsimp [P, S] at *
      exact norm_prefix_sub_le g hf1 hf2
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hcd : h ≤ 2 * h := by linarith
  have hint := intervalIntegrable_param2d F hFsm hcd hbound
  simpa [F, P, one_mul, add_zero, add_comm, add_left_comm, add_assoc] using hint

/-- Integrability in the first variable of the second shifted inner integral. -/
private lemma intervalIntegrable_inner_F2 (g : ℕ → ℂ) {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => ∫ w in h..(2 * h),
      ‖(∑ n ∈ Finset.Ioc 0 ⌊y + h + w⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊y + h⌋₊, g n)‖ ^ 2)
      volume a b := by
  set P : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, g n with hPdef
  set F : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + h + p.2⌋₊ - P ⌊p.1 + h⌋₊‖ ^ 2 with hFdef
  have hFsm : StronglyMeasurable F := by
    dsimp [F]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + h + p.2) (fun p : ℝ × ℝ => p.1 + h)
      (by fun_prop) (by fun_prop)
  set R : ℝ := |a| + |b| + 1 with hR
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊R + 3 * h⌋₊, ‖g n‖ with hS
  have hbound : ∀ y ∈ Set.uIoc a b, ∀ w ∈ Set.uIoc h (2 * h), ‖F (y, w)‖ ≤ (2 * S) ^ 2 := by
    intro y hy w hw
    have hyabs : |y| ≤ |a| + |b| := abs_le_abs_add_of_mem_uIoc hy
    have hyR : y ≤ R := by
      have : y ≤ |y| := le_abs_self y
      dsimp [R]; linarith
    have hw2 : h ≤ 2 * h := by linarith
    have hwmem := hw
    rw [Set.uIoc_of_le hw2] at hwmem
    have hwle : w ≤ 2 * h := hwmem.2
    have hf1 : ⌊y + h + w⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hf2 : ⌊y + h⌋₊ ≤ ⌊R + 3 * h⌋₊ := by
      apply Nat.floor_mono
      dsimp [R] at *; linarith
    have hnn : 0 ≤ ‖P ⌊y + h + w⌋₊ - P ⌊y + h⌋₊‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hbd : ‖P ⌊y + h + w⌋₊ - P ⌊y + h⌋₊‖ ≤ 2 * S := by
      dsimp [P, S] at *
      exact norm_prefix_sub_le g hf1 hf2
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hcd : h ≤ 2 * h := by linarith
  have hint := intervalIntegrable_param2d F hFsm hcd hbound
  simpa [F, P, one_mul, add_zero, add_comm, add_left_comm, add_assoc] using hint

/-- One dyadic block for the first shifted window integral. -/
private lemma block_I1_prefix (g : ℕ → ℂ) {M d h V : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hh : h = d / 2) (hMd : 100 * d ≤ M)
    (hV : ∀ θ : ℝ, d / (20 * M) ≤ θ → θ < 20 * d / M →
      (∫ x in Set.Icc M (3 * M),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + θ * x⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤ V) :
    (∫ x in M..(2 * M), ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤ 4 * h * V := by
  set P : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, g n with hPdef
  have hhpos : 0 < h := by rw [hh]; positivity
  have h2h : h ≤ 2 * h := by linarith
  have hM2M : M ≤ 2 * M := by linarith
  set H : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + p.2 * p.1⌋₊ - P ⌊p.1⌋₊‖ ^ 2 with hHdef
  have hHsm : StronglyMeasurable H := by
    dsimp [H]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + p.2 * p.1) (fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)
  -- pointwise comparison after the linear substitution
  have hpt : ∀ x ∈ Set.Icc M (2 * M),
      (∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤
      2 * M * ∫ θ in (h / M)..(3 * h / M), H (x, θ) := by
    intro x hx
    have hx0 : 0 < x := hM.trans_le hx.1
    have hxle : x ≤ 2 * M := hx.2
    -- substitution v = θ * x - h
    have hsubst :
        (∫ v in h..(2 * h),
          ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
           (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) =
          x * ∫ θ in (2 * h / x)..(3 * h / x), H (x, θ) := by
      set G : ℝ → ℝ := fun θ => ‖P ⌊x + θ * x⌋₊ - P ⌊x⌋₊‖ ^ 2 with hGdef
      have hcx : (1 / x : ℝ) ≠ 0 := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_add (f := G)
        (a := h) (b := 2 * h) (c := 1 / x) (d := h / x) hcx
      have hcongr : (∫ v in h..(2 * h),
            ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
             (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) =
          ∫ v in h..(2 * h), G ((1 / x) * v + h / x) := by
        apply intervalIntegral.integral_congr
        intro v _
        dsimp [G, P]
        have harg : x + ((1 / x) * v + h / x) * x = x + h + v := by
          field_simp [hx0.ne']
          ring
        rw [harg]
      rw [hcongr, hcomp]
      simp only [smul_eq_mul]
      have hinv : (1 / x)⁻¹ = x := by field_simp
      rw [hinv]
      congr 1
      have hlo : (1 / x) * h + h / x = 2 * h / x := by field_simp [hx0.ne']; ring
      have hhi : (1 / x) * (2 * h) + h / x = 3 * h / x := by field_simp [hx0.ne']; ring
      rw [hlo, hhi]
    rw [hsubst]
    -- enlarge the θ-range
    have hlo_le : h / M ≤ 2 * h / x := by
      rw [div_le_div_iff₀ (by positivity) hx0]
      nlinarith [hhpos, hx.1]
    have hhi_le : 3 * h / x ≤ 3 * h / M := by
      rw [div_le_div_iff₀ hx0 hM]
      nlinarith [hhpos, hx.1]
    have hmid : 2 * h / x ≤ 3 * h / x := by
      apply div_le_div_of_nonneg_right _ hx0.le
      linarith
    have hHθ_int : ∀ a b : ℝ,
        IntervalIntegrable (fun θ : ℝ => H (x, θ)) volume a b := by
      intro a b
      dsimp [H]
      have h := intervalIntegrable_prefix_affine g x x 0 x a b
      simpa [P, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
        using h
    have hΘ : (∫ θ in (2 * h / x)..(3 * h / x), H (x, θ)) ≤
        ∫ θ in (h / M)..(3 * h / M), H (x, θ) :=
      intervalIntegral.integral_mono_interval hlo_le hmid hhi_le
        (Filter.Eventually.of_forall (fun θ => by dsimp [H]; positivity))
        (hHθ_int (h / M) (3 * h / M))
    have hHnn : 0 ≤ ∫ θ in (h / M)..(3 * h / M), H (x, θ) :=
      intervalIntegral.integral_nonneg (by
        apply div_le_div_of_nonneg_right (by linarith) hM.le
        ) (fun θ _ => by dsimp [H]; positivity)
    exact (mul_le_mul_of_nonneg_left hΘ hx0.le).trans
      (mul_le_mul_of_nonneg_right hxle hHnn)
  -- integrate over x
  have hleft_int : IntervalIntegrable (fun x : ℝ => ∫ v in h..(2 * h),
      ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
       (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) volume M (2 * M) :=
    intervalIntegrable_inner_F1 g hhpos.le M (2 * M)
  have hright_int : IntervalIntegrable (fun x : ℝ =>
      2 * M * ∫ θ in (h / M)..(3 * h / M), H (x, θ)) volume M (2 * M) := by
    have hθlo : h / M ≤ 3 * h / M := by
      apply div_le_div_of_nonneg_right _ hM.le
      linarith
    have hbound : ∀ y ∈ Set.uIoc M (2 * M), ∀ w ∈ Set.uIoc (h / M) (3 * h / M),
        ‖H (y, w)‖ ≤ (2 * (∑ n ∈ Finset.Ioc 0 ⌊2 * M + 3 * d⌋₊, ‖g n‖)) ^ 2 := by
      intro y hy w hw
      rw [Set.uIoc_of_le hM2M] at hy
      rw [Set.uIoc_of_le hθlo] at hw
      have hy0 : 0 ≤ y := hM.le.trans hy.1.le
      have hy2M : y ≤ 2 * M := hy.2
      have hwle : w ≤ 3 * h / M := hw.2
      have hdiv : (0 : ℝ) ≤ h / M := div_nonneg hhpos.le hM.le
      have hw0 : 0 ≤ w := hdiv.trans hw.1.le
      have hwx : w * y ≤ 3 * d := by
        calc w * y ≤ (3 * h / M) * (2 * M) :=
              mul_le_mul hwle hy2M hy0 (div_nonneg (by linarith [hhpos]) hM.le)
          _ = 6 * h := by field_simp [hM.ne']; ring
          _ = 3 * d := by rw [hh]; ring
      have hf1 : ⌊y + w * y⌋₊ ≤ ⌊2 * M + 3 * d⌋₊ := by
        apply Nat.floor_mono
        linarith
      have hf2 : ⌊y⌋₊ ≤ ⌊2 * M + 3 * d⌋₊ := by
        apply Nat.floor_mono
        have hMd0 : 0 ≤ 3 * d := by positivity
        linarith
      have hnn : 0 ≤ ‖P ⌊y + w * y⌋₊ - P ⌊y⌋₊‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hbd : ‖P ⌊y + w * y⌋₊ - P ⌊y⌋₊‖ ≤
          2 * ∑ n ∈ Finset.Ioc 0 ⌊2 * M + 3 * d⌋₊, ‖g n‖ := by
        dsimp [P]
        exact norm_prefix_sub_le g hf1 hf2
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    have hint := intervalIntegrable_param2d H hHsm hθlo hbound
    simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hint.const_mul (2 * M)
  have hmono := intervalIntegral.integral_mono_on hM2M hleft_int hright_int hpt
  -- pull the factor 2M and apply Fubini
  have hconst : (∫ x in M..(2 * M),
      2 * M * ∫ θ in (h / M)..(3 * h / M), H (x, θ)) =
      2 * M * ∫ x in M..(2 * M), ∫ θ in (h / M)..(3 * h / M), H (x, θ) := by
    rw [intervalIntegral.integral_const_mul]
  rw [hconst] at hmono
  have hθlo : h / M ≤ 3 * h / M := by
    apply div_le_div_of_nonneg_right _ hM.le
    linarith
  have hFubini : (∫ x in M..(2 * M), ∫ θ in (h / M)..(3 * h / M), H (x, θ)) =
      ∫ θ in (h / M)..(3 * h / M), ∫ x in M..(2 * M), H (x, θ) := by
    refine intervalIntegral_intervalIntegral_swap (F := fun x θ => H (x, θ)) ?_
    have hint := integrableOn_prefix_diff_2d g (a := M) (b := 2 * M)
      (c := h / M) (d := 3 * h / M) hM.le hM2M (by positivity) hθlo
    convert hint using 1
    ext p
    dsimp [H, P, Function.uncurry]
  -- bound each θ-slice by V
  have hslice : ∀ θ ∈ Set.Icc (h / M) (3 * h / M),
      (∫ x in M..(2 * M), H (x, θ)) ≤ V := by
    intro θ hθ
    have hdiv : (0 : ℝ) ≤ h / M := div_nonneg hhpos.le hM.le
    have hθ0 : 0 ≤ θ := hdiv.trans hθ.1
    have hθle : θ ≤ 3 * h / M := hθ.2
    have hM3M : M ≤ 3 * M := by linarith
    have hHx_int : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => H (x, θ)) volume a b := by
      intro a b
      dsimp [H]
      have h := intervalIntegrable_prefix_affine g (1 + θ) 0 1 0 a b
      simpa [P, one_mul, add_zero, add_mul, one_mul, add_comm, add_left_comm, add_assoc]
        using h
    have hle : (∫ x in M..(2 * M), H (x, θ)) ≤ ∫ x in M..(3 * M), H (x, θ) :=
      intervalIntegral.integral_mono_interval le_rfl hM2M (by linarith : 2 * M ≤ 3 * M)
        (Filter.Eventually.of_forall (fun x => by dsimp [H]; positivity))
        (hHx_int M (3 * M))
    have hIcc : (∫ x in M..(3 * M), H (x, θ)) =
        ∫ x in Set.Icc M (3 * M),
          ‖(∑ n ∈ Finset.Ioc 0 ⌊x + θ * x⌋₊, g n) -
           (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hM3M]
      rw [integral_Icc_eq_integral_Ioc]
    have hVapp := hV θ (by
        have h1 : d / (20 * M) ≤ h / M := by
          rw [hh]
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 20 * M) hM]
          nlinarith [hd, hM]
        exact h1.trans hθ.1) (by
        have h1 : 3 * h / M < 20 * d / M := by
          rw [hh]
          rw [div_lt_div_iff₀ hM (by positivity : (0 : ℝ) < M)]
          nlinarith [hd, hM]
        exact lt_of_le_of_lt hθle h1)
    calc (∫ x in M..(2 * M), H (x, θ)) ≤ ∫ x in M..(3 * M), H (x, θ) := hle
      _ = ∫ x in Set.Icc M (3 * M),
            ‖(∑ n ∈ Finset.Ioc 0 ⌊x + θ * x⌋₊, g n) -
             (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 := hIcc
      _ ≤ V := hVapp
  have hinnerθ_int : IntervalIntegrable (fun θ : ℝ => ∫ x in M..(2 * M), H (x, θ))
      volume (h / M) (3 * h / M) := by
    have hbound : ∀ z ∈ Set.uIoc (h / M) (3 * h / M), ∀ y ∈ Set.uIoc M (2 * M),
        ‖H (y, z)‖ ≤ (2 * (∑ n ∈ Finset.Ioc 0 ⌊2 * M + 3 * d⌋₊, ‖g n‖)) ^ 2 := by
      intro z hz y hy
      rw [Set.uIoc_of_le hθlo] at hz
      rw [Set.uIoc_of_le hM2M] at hy
      have hy0 : 0 ≤ y := hM.le.trans hy.1.le
      have hy2M : y ≤ 2 * M := hy.2
      have hzle : z ≤ 3 * h / M := hz.2
      have hzy_le : z * y ≤ 3 * d := by
        calc z * y ≤ (3 * h / M) * (2 * M) :=
              mul_le_mul hzle hy2M hy0 (div_nonneg (by linarith [hhpos]) hM.le)
          _ = 6 * h := by field_simp [hM.ne']; ring
          _ = 3 * d := by rw [hh]; ring
      have hf1 : ⌊y + z * y⌋₊ ≤ ⌊2 * M + 3 * d⌋₊ := by
        apply Nat.floor_mono
        linarith
      have hf2 : ⌊y⌋₊ ≤ ⌊2 * M + 3 * d⌋₊ := by
        apply Nat.floor_mono
        have : 0 ≤ 3 * d := by positivity
        linarith
      have hnn : 0 ≤ ‖P ⌊y + z * y⌋₊ - P ⌊y⌋₊‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hbd : ‖P ⌊y + z * y⌋₊ - P ⌊y⌋₊‖ ≤
          2 * ∑ n ∈ Finset.Ioc 0 ⌊2 * M + 3 * d⌋₊, ‖g n‖ := by
        dsimp [P]
        exact norm_prefix_sub_le g hf1 hf2
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    exact intervalIntegrable_param2d_swap H hHsm hM2M hbound
  have hθbound := intervalIntegral.integral_mono_on hθlo hinnerθ_int
    (intervalIntegrable_const (c := V)) hslice
  have hθwidth : (∫ _θ in (h / M)..(3 * h / M), V) = (2 * h / M) * V := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    field_simp [hM.ne']
    ring
  rw [hθwidth] at hθbound
  calc (∫ x in M..(2 * M), ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2)
      ≤ 2 * M * ∫ x in M..(2 * M), ∫ θ in (h / M)..(3 * h / M), H (x, θ) := hmono
    _ = 2 * M * ∫ θ in (h / M)..(3 * h / M), ∫ x in M..(2 * M), H (x, θ) := by
        rw [hFubini]
    _ ≤ 2 * M * ((2 * h / M) * V) :=
        mul_le_mul_of_nonneg_left hθbound (by positivity)
    _ = 4 * h * V := by
        field_simp [hM.ne']
        ring

/-- Integrability in the first variable of the unshifted inner integral. -/
private lemma intervalIntegrable_inner_F0 (g : ℕ → ℂ) {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    IntervalIntegrable (fun y : ℝ => ∫ w in h..(2 * h),
      ‖(∑ n ∈ Finset.Ioc 0 ⌊y + w⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊y⌋₊, g n)‖ ^ 2)
      volume a b := by
  set P : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, g n with hPdef
  set F : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + p.2⌋₊ - P ⌊p.1⌋₊‖ ^ 2 with hFdef
  have hFsm : StronglyMeasurable F := by
    dsimp [F]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + p.2) (fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)
  set R : ℝ := |a| + |b| + 1 with hR
  set S : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊R + 2 * h⌋₊, ‖g n‖ with hS
  have hbound : ∀ y ∈ Set.uIoc a b, ∀ w ∈ Set.uIoc h (2 * h), ‖F (y, w)‖ ≤ (2 * S) ^ 2 := by
    intro y hy w hw
    have hyabs : |y| ≤ |a| + |b| := abs_le_abs_add_of_mem_uIoc hy
    have hyR : y ≤ R := by
      have : y ≤ |y| := le_abs_self y
      dsimp [R]; linarith
    have hw2 : h ≤ 2 * h := by linarith
    have hwmem := hw
    rw [Set.uIoc_of_le hw2] at hwmem
    have hwle : w ≤ 2 * h := hwmem.2
    have hf1 : ⌊y + w⌋₊ ≤ ⌊R + 2 * h⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hf2 : ⌊y⌋₊ ≤ ⌊R + 2 * h⌋₊ := by
      apply Nat.floor_mono
      dsimp [R] at *; linarith
    have hnn : 0 ≤ ‖P ⌊y + w⌋₊ - P ⌊y⌋₊‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    have hbd : ‖P ⌊y + w⌋₊ - P ⌊y⌋₊‖ ≤ 2 * S := by
      dsimp [P, S] at *
      exact norm_prefix_sub_le g hf1 hf2
    exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
  have hcd : h ≤ 2 * h := by linarith
  have hint := intervalIntegrable_param2d F hFsm hcd hbound
  simpa [F, P, one_mul, add_zero, add_comm, add_left_comm, add_assoc] using hint

/-- One dyadic block for the second shifted window integral. -/
private lemma block_I2_prefix (g : ℕ → ℂ) {M d h V : ℝ}
    (hM : 0 < M) (hd : 0 < d) (hh : h = d / 2) (hMd : 100 * d ≤ M)
    (hV : ∀ θ : ℝ, d / (20 * M) ≤ θ → θ < 20 * d / M →
      (∫ x in Set.Icc M (3 * M),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + θ * x⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤ V) :
    (∫ x in M..(2 * M), ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2) ≤ 5 * h * V := by
  set P : ℕ → ℂ := fun m => ∑ n ∈ Finset.Ioc 0 m, g n with hPdef
  have hhpos : 0 < h := by rw [hh]; positivity
  have hM2M : M ≤ 2 * M := by linarith
  have hhM : h ≤ M := by
    rw [hh]; nlinarith [hd, hMd]
  have hM3M : M ≤ 3 * M := by linarith
  have hh2 : h ≤ 2 * h := by linarith
  set H : ℝ × ℝ → ℝ := fun p => ‖P ⌊p.1 + p.2 * p.1⌋₊ - P ⌊p.1⌋₊‖ ^ 2 with hHdef
  have hHsm : StronglyMeasurable H := by
    dsimp [H]
    exact stronglyMeasurable_prefix_diff_2d_affine g
      (fun p : ℝ × ℝ => p.1 + p.2 * p.1) (fun p : ℝ × ℝ => p.1)
      (by fun_prop) (by fun_prop)
  -- inner pointwise bound in z = x + h
  have hzpt : ∀ z ∈ Set.Icc M (3 * M),
      (∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊z + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊z⌋₊, g n)‖ ^ 2) ≤
      3 * M * ∫ θ in (h / (3 * M))..(2 * h / M), H (z, θ) := by
    intro z hz
    have hzM : M ≤ z := hz.1
    have hz0 : 0 < z := hM.trans_le hzM
    have hz3M : z ≤ 3 * M := hz.2
    have hsubst :
        (∫ v in h..(2 * h),
          ‖(∑ n ∈ Finset.Ioc 0 ⌊z + v⌋₊, g n) -
           (∑ n ∈ Finset.Ioc 0 ⌊z⌋₊, g n)‖ ^ 2) =
          z * ∫ θ in (h / z)..(2 * h / z), H (z, θ) := by
      set G : ℝ → ℝ := fun θ => ‖P ⌊z + θ * z⌋₊ - P ⌊z⌋₊‖ ^ 2 with hGdef
      have hcz : (1 / z : ℝ) ≠ 0 := by positivity
      have hcomp := intervalIntegral.integral_comp_mul_add (f := G)
        (a := h) (b := 2 * h) (c := 1 / z) (d := 0) hcz
      have hcongr : (∫ v in h..(2 * h),
            ‖(∑ n ∈ Finset.Ioc 0 ⌊z + v⌋₊, g n) -
             (∑ n ∈ Finset.Ioc 0 ⌊z⌋₊, g n)‖ ^ 2) =
          ∫ v in h..(2 * h), G ((1 / z) * v + 0) := by
        apply intervalIntegral.integral_congr
        intro v _
        dsimp [G, P]
        have harg : z + ((1 / z) * v + 0) * z = z + v := by
          field_simp [hz0.ne']
          ring
        rw [harg]
      rw [hcongr, hcomp]
      simp only [smul_eq_mul]
      have hinv : (1 / z)⁻¹ = z := by field_simp
      rw [hinv]
      congr 1
      have hlo : (1 / z) * h + 0 = h / z := by field_simp [hz0.ne']; ring
      have hhi : (1 / z) * (2 * h) + 0 = 2 * h / z := by field_simp [hz0.ne']; ring
      rw [hlo, hhi]
    rw [hsubst]
    have hM3Mpos : 0 < 3 * M := by positivity
    have hlo_le : h / (3 * M) ≤ h / z := by
      rw [div_le_div_iff₀ hM3Mpos hz0]
      nlinarith [hhpos, hz3M]
    have hhi_le : 2 * h / z ≤ 2 * h / M := by
      rw [div_le_div_iff₀ hz0 hM]
      nlinarith [hhpos, hzM]
    have hmid : h / z ≤ 2 * h / z := by
      apply div_le_div_of_nonneg_right _ hz0.le
      linarith
    have hHθ_int : ∀ a b : ℝ,
        IntervalIntegrable (fun θ : ℝ => H (z, θ)) volume a b := by
      intro a b
      dsimp [H]
      have h := intervalIntegrable_prefix_affine g z z 0 z a b
      simpa [P, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc]
        using h
    have hΘ : (∫ θ in (h / z)..(2 * h / z), H (z, θ)) ≤
        ∫ θ in (h / (3 * M))..(2 * h / M), H (z, θ) :=
      intervalIntegral.integral_mono_interval hlo_le hmid hhi_le
        (Filter.Eventually.of_forall (fun θ => by dsimp [H]; positivity))
        (hHθ_int (h / (3 * M)) (2 * h / M))
    have hHnn : 0 ≤ ∫ θ in (h / (3 * M))..(2 * h / M), H (z, θ) :=
      intervalIntegral.integral_nonneg (by
        rw [div_le_div_iff₀ hM3Mpos hM]
        nlinarith [hhpos, hM]) (fun θ _ => by dsimp [H]; positivity)
    exact (mul_le_mul_of_nonneg_left hΘ hz0.le).trans
      (mul_le_mul_of_nonneg_right hz3M hHnn)
  -- shift the outer variable
  set G0 : ℝ → ℝ := fun z => ∫ v in h..(2 * h),
      ‖(∑ n ∈ Finset.Ioc 0 ⌊z + v⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊z⌋₊, g n)‖ ^ 2
      with hG0def
  have hshift : (∫ x in M..(2 * M), ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2) =
      ∫ z in (M + h)..(2 * M + h), G0 z := by
    have hfun : (fun x : ℝ => ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2) = fun x => G0 (x + h) := by
      funext x
      dsimp [G0]
    rw [hfun, intervalIntegral.integral_comp_add_right G0 h]
  -- extend the z-interval to [M, 3M]
  have hG0_int : ∀ a b : ℝ, IntervalIntegrable G0 volume a b := by
    intro a b
    simpa [G0] using intervalIntegrable_inner_F0 g hhpos.le a b
  have hG0nn : ∀ z, 0 ≤ G0 z := by
    intro z
    dsimp [G0]
    exact intervalIntegral.integral_nonneg hh2 (fun v _ => by positivity)
  have hMh_le : M ≤ M + h := by linarith
  have h2Mh_le : 2 * M + h ≤ 3 * M := by linarith
  have hle_ext : (∫ z in (M + h)..(2 * M + h), G0 z) ≤ ∫ z in M..(3 * M), G0 z := by
    exact integral_le_of_subinterval hG0_int hG0nn
      (a := M) (b := 2 * M + h) (c := M + h) (d := 3 * M)
      hMh_le (by linarith) h2Mh_le
  have hpt_z : ∀ z ∈ Set.Icc M (3 * M), G0 z ≤
      3 * M * ∫ θ in (h / (3 * M))..(2 * h / M), H (z, θ) := by
    intro z hz
    exact hzpt z hz
  have hG0_le : (∫ z in M..(3 * M), G0 z) ≤
      ∫ z in M..(3 * M), 3 * M * ∫ θ in (h / (3 * M))..(2 * h / M), H (z, θ) := by
    have hleft : IntervalIntegrable G0 volume M (3 * M) := hG0_int M (3 * M)
    have hright : IntervalIntegrable (fun z : ℝ =>
        3 * M * ∫ θ in (h / (3 * M))..(2 * h / M), H (z, θ)) volume M (3 * M) := by
      have hcd : h / (3 * M) ≤ 2 * h / M := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 3 * M) hM]
        nlinarith [hhpos, hM]
      have hbound : ∀ z ∈ Set.uIoc M (3 * M),
          ∀ w ∈ Set.uIoc (h / (3 * M)) (2 * h / M),
          ‖H (z, w)‖ ≤ (2 * (∑ n ∈ Finset.Ioc 0 ⌊3 * M + 3 * d⌋₊, ‖g n‖)) ^ 2 := by
        intro z hz w hw
        rw [Set.uIoc_of_le hM3M] at hz
        rw [Set.uIoc_of_le hcd] at hw
        have hz0 : 0 ≤ z := hM.le.trans hz.1.le
        have hz3M : z ≤ 3 * M := hz.2
        have hwle : w ≤ 2 * h / M := hw.2
        have hwy : w * z ≤ 3 * d := by
          calc w * z ≤ (2 * h / M) * (3 * M) :=
                mul_le_mul hwle hz3M hz0 (div_nonneg (by linarith [hhpos]) hM.le)
            _ = 6 * h := by field_simp [hM.ne']; ring
            _ = 3 * d := by rw [hh]; ring
        have hf1 : ⌊z + w * z⌋₊ ≤ ⌊3 * M + 3 * d⌋₊ := by
          apply Nat.floor_mono
          linarith
        have hf2 : ⌊z⌋₊ ≤ ⌊3 * M + 3 * d⌋₊ := by
          apply Nat.floor_mono
          have : 0 ≤ 3 * d := by positivity
          linarith
        have hnn : 0 ≤ ‖P ⌊z + w * z⌋₊ - P ⌊z⌋₊‖ ^ 2 := sq_nonneg _
        rw [Real.norm_of_nonneg hnn]
        have hbd : ‖P ⌊z + w * z⌋₊ - P ⌊z⌋₊‖ ≤
            2 * ∑ n ∈ Finset.Ioc 0 ⌊3 * M + 3 * d⌋₊, ‖g n‖ := by
          dsimp [P]
          exact norm_prefix_sub_le g hf1 hf2
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
      have hint := intervalIntegrable_param2d H hHsm hcd hbound
      simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hint.const_mul (3 * M)
    exact intervalIntegral.integral_mono_on hM3M hleft hright hpt_z
  -- Fubini on the rectangle [M,3M] x [d/(6M), d/M]
  have hθlo : d / (6 * M) ≤ d / M := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 6 * M) hM]
    nlinarith [hd, hM]
  have hθlo_eq : h / (3 * M) = d / (6 * M) := by
    rw [hh]; field_simp [hM.ne']; ring
  have hθhi_eq : 2 * h / M = d / M := by
    rw [hh]; field_simp [hM.ne']
  rw [hθlo_eq, hθhi_eq] at hG0_le
  have hpull : (∫ z in M..(3 * M),
        3 * M * ∫ θ in (d / (6 * M))..(d / M), H (z, θ)) =
      3 * M * ∫ z in M..(3 * M), ∫ θ in (d / (6 * M))..(d / M), H (z, θ) := by
    rw [intervalIntegral.integral_const_mul]
  have hFubini : (∫ z in M..(3 * M), ∫ θ in (d / (6 * M))..(d / M), H (z, θ)) =
      ∫ θ in (d / (6 * M))..(d / M), ∫ z in M..(3 * M), H (z, θ) := by
    refine intervalIntegral_intervalIntegral_swap (F := fun z θ => H (z, θ)) ?_
    have hint := integrableOn_prefix_diff_2d g (a := M) (b := 3 * M)
      (c := d / (6 * M)) (d := d / M) hM.le hM3M (by positivity) hθlo
    convert hint using 1
    ext p
    dsimp [H, P, Function.uncurry]
  have hslice : ∀ θ ∈ Set.Icc (d / (6 * M)) (d / M),
      (∫ z in M..(3 * M), H (z, θ)) ≤ V := by
    intro θ hθ
    have hdiv : (0 : ℝ) ≤ d / (6 * M) := div_nonneg hd.le (by positivity)
    have hθ0 : 0 ≤ θ := hdiv.trans hθ.1
    have hθle : θ ≤ d / M := hθ.2
    have hHx_int : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => H (x, θ)) volume a b := by
      intro a b
      dsimp [H]
      have h := intervalIntegrable_prefix_affine g (1 + θ) 0 1 0 a b
      simpa [P, one_mul, add_zero, add_mul, one_mul, add_comm, add_left_comm, add_assoc]
        using h
    have hIcc : (∫ x in M..(3 * M), H (x, θ)) =
        ∫ x in Set.Icc M (3 * M),
          ‖(∑ n ∈ Finset.Ioc 0 ⌊x + θ * x⌋₊, g n) -
           (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hM3M]
      rw [integral_Icc_eq_integral_Ioc]
    have hVapp := hV θ (by
        have h1 : d / (20 * M) ≤ d / (6 * M) := by
          rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 20 * M) (by positivity : (0 : ℝ) < 6 * M)]
          nlinarith [hd, hM]
        exact h1.trans hθ.1) (by
        have h1 : d / M < 20 * d / M := by
          rw [div_lt_div_iff₀ hM (by positivity)]
          nlinarith [hd, hM]
        exact lt_of_le_of_lt hθle h1)
    rw [hIcc]
    exact hVapp
  have hinnerθ_int : IntervalIntegrable (fun θ : ℝ => ∫ z in M..(3 * M), H (z, θ))
      volume (d / (6 * M)) (d / M) := by
    have hbound : ∀ w ∈ Set.uIoc (d / (6 * M)) (d / M), ∀ z ∈ Set.uIoc M (3 * M),
        ‖H (z, w)‖ ≤ (2 * (∑ n ∈ Finset.Ioc 0 ⌊3 * M + 3 * d⌋₊, ‖g n‖)) ^ 2 := by
      intro w hw z hz
      rw [Set.uIoc_of_le hθlo] at hw
      rw [Set.uIoc_of_le hM3M] at hz
      have hz0 : 0 ≤ z := hM.le.trans hz.1.le
      have hz3M : z ≤ 3 * M := hz.2
      have hwle : w ≤ d / M := hw.2
      have hwz : w * z ≤ 3 * d := by
        calc w * z ≤ (d / M) * (3 * M) :=
              mul_le_mul hwle hz3M hz0 (div_nonneg (by linarith [hhpos]) hM.le)
          _ = 3 * d := by field_simp [hM.ne']
      have hf1 : ⌊z + w * z⌋₊ ≤ ⌊3 * M + 3 * d⌋₊ := by
        apply Nat.floor_mono
        linarith
      have hf2 : ⌊z⌋₊ ≤ ⌊3 * M + 3 * d⌋₊ := by
        apply Nat.floor_mono
        have : 0 ≤ 3 * d := by positivity
        linarith
      have hnn : 0 ≤ ‖P ⌊z + w * z⌋₊ - P ⌊z⌋₊‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg hnn]
      have hbd : ‖P ⌊z + w * z⌋₊ - P ⌊z⌋₊‖ ≤
          2 * ∑ n ∈ Finset.Ioc 0 ⌊3 * M + 3 * d⌋₊, ‖g n‖ := by
        dsimp [P]
        exact norm_prefix_sub_le g hf1 hf2
      exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
    exact intervalIntegrable_param2d_swap H hHsm hM3M hbound
  have hθbound := intervalIntegral.integral_mono_on hθlo hinnerθ_int
    (intervalIntegrable_const (c := V)) hslice
  have hθwidth : (∫ _θ in (d / (6 * M))..(d / M), V) =
      (5 * d / (6 * M)) * V := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    congr 1
    field_simp [hM.ne']
    ring
  rw [hθwidth] at hθbound
  calc (∫ x in M..(2 * M), ∫ v in h..(2 * h),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2)
      = ∫ z in (M + h)..(2 * M + h), G0 z := hshift
    _ ≤ ∫ z in M..(3 * M), G0 z := hle_ext
    _ ≤ ∫ z in M..(3 * M), 3 * M * ∫ θ in (d / (6 * M))..(d / M), H (z, θ) := hG0_le
    _ = 3 * M * ∫ z in M..(3 * M), ∫ θ in (d / (6 * M))..(d / M), H (z, θ) := hpull
    _ = 3 * M * ∫ θ in (d / (6 * M))..(d / M), ∫ z in M..(3 * M), H (z, θ) := by
        rw [hFubini]
    _ ≤ 3 * M * ((5 * d / (6 * M)) * V) :=
        mul_le_mul_of_nonneg_left hθbound (by positivity)
    _ = 5 * h * V := by
        rw [hh]
        field_simp [hM.ne']
        ring

/-- Existence of a dyadic block endpoint below and above `Y`. -/
private lemma exists_dyadic_K {A Y : ℝ} (hA : 0 < A) (hAY : A ≤ Y) (hAYlt : A < Y) :
    ∃ K : ℕ, A * 2 ^ K < Y ∧ Y ≤ A * 2 ^ (K + 1) := by
  have hx : 1 ≤ Y / A := (one_le_div hA).mpr hAY
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near (x := Y / A) (y := 2) hx (by norm_num)
  have hn1A : A * 2 ^ n ≤ Y := by
    have := (le_div_iff₀ hA).mp hn1
    linarith
  have hn2A : Y < A * 2 ^ (n + 1) := by
    have := (div_lt_iff₀ hA).mp hn2
    linarith
  by_cases hlt : A * 2 ^ n < Y
  · exact ⟨n, hlt, le_of_lt hn2A⟩
  · have hge : Y ≤ A * 2 ^ n := le_of_not_gt hlt
    have hEq : A * 2 ^ n = Y := le_antisymm hn1A hge
    have hnpos : 0 < n := by
      by_contra hnot
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
      subst n
      norm_num at hEq
      linarith
    refine ⟨n - 1, ?_, ?_⟩
    · have hpow : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hnpos]
        rw [pow_succ]
        ring
      have hEq' : A * (2 * (2 : ℝ) ^ (n - 1)) = Y := by rw [← hpow]; exact hEq
      have hpospow : (0 : ℝ) < 2 ^ (n - 1) := pow_pos (by norm_num) _
      have hlt : A * 2 ^ (n - 1) < A * (2 * 2 ^ (n - 1)) := by
        apply mul_lt_mul_of_pos_left _ hA
        linarith
      linarith
    · have hsucc : n - 1 + 1 = n := by omega
      rw [hsucc, hEq]

/-- The number of dyadic blocks is at most three times `log N`. -/
private lemma dyadic_block_count {A Y N : ℝ} {K : ℕ}
    (hA1 : 1 ≤ A) (hApos : 0 < A) (hYleN : Y ≤ N) (hN : Real.exp 1 ≤ N)
    (hK1 : A * 2 ^ K < Y) :
    (K : ℝ) + 1 ≤ 3 * Real.log N := by
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 1) hN
    simpa only [Real.log_exp] using this
  have hYpos : 0 < Y := lt_trans (by positivity : 0 < A * 2 ^ K) hK1
  have hpowlt : (2 : ℝ) ^ K < Y / A := by
    rw [lt_div_iff₀ hApos]
    linarith
  have hYA : Y / A ≤ Y := by
    rw [div_le_iff₀ hApos]
    nlinarith [hA1, hYpos]
  have hpowN : (2 : ℝ) ^ K < N := lt_of_lt_of_le hpowlt (le_trans hYA hYleN)
  have hloglt : Real.log ((2 : ℝ) ^ K) < Real.log N :=
    Real.log_lt_log (by positivity) hpowN
  rw [Real.log_pow] at hloglt
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hmul : (K : ℝ) * (1 / 2) ≤ (K : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg K)
  have hhalf : (K : ℝ) / 2 < Real.log N := by
    have : (K : ℝ) * (1 / 2) < Real.log N := lt_of_le_of_lt hmul hloglt
    linarith
  linarith

/-- The dyadic averaging bound for the untruncated short sums. -/
private lemma dyadic_untruncated_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {N Y d h V : ℝ}
    (hN : Real.exp 1 ≤ N) (hYleN : Y ≤ N) (hd : 1 ≤ d) (hh : h = d / 2)
    (hAY : 100 * d ≤ Y) (hAYlt : 100 * d < Y) (hV : 0 ≤ V)
    (hbound : ∀ M θ : ℝ, 100 * d ≤ M → M < Y →
      d / (20 * M) ≤ θ → θ < 20 * d / M →
      (∫ x in Set.Icc M (3 * M), ‖untruncatedShortSum χ x (θ * x)‖ ^ 2) ≤ V) :
    (∫ x in Set.Icc (100 * d) Y, ‖untruncatedShortSum χ x h‖ ^ 2) ≤
      72 * Real.log N * V := by
  set g : ℕ → ℂ := fun n => ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0) with hg
  have hdpos : 0 < d := by linarith
  have hApos : 0 < 100 * d := mul_pos (by norm_num : (0 : ℝ) < 100) hdpos
  have hA1 : (1 : ℝ) ≤ 100 * d := by nlinarith [hd]
  have hhpos : 0 < h := by rw [hh]; linarith
  have hAYle : 100 * d ≤ Y := le_of_lt hAYlt
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 1) hN
    simpa only [Real.log_exp] using this
  have hLpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨K, hK1, hK2⟩ := exists_dyadic_K hApos hAYle hAYlt
  have hKcount : (K : ℝ) + 1 ≤ 3 * Real.log N :=
    dyadic_block_count hA1 hApos hYleN hN hK1
  -- rewrite the hypothesis in prefix-sum form
  have hboundP : ∀ M θ : ℝ, 100 * d ≤ M → M < Y →
      d / (20 * M) ≤ θ → θ < 20 * d / M →
      (∫ x in Set.Icc M (3 * M),
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + θ * x⌋₊, g n) -
         (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤ V := by
    intro M θ hM hMY hθlo hθhi
    have h := hbound M θ hM hMY hθlo hθhi
    refine le_trans (le_of_eq ?_) h
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hMpos : 0 < M := hApos.trans_le hM
    have hθ0 : 0 ≤ θ := le_trans (div_nonneg hdpos.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hMpos.le)) hθlo
    have hx0 : 0 ≤ x := hMpos.le.trans hx.1
    have hη : 0 ≤ θ * x := mul_nonneg hθ0 hx0
    dsimp only [g]
    rw [untruncated_eq_prefix_sub χ hη]
  -- average over the window
  have hAvg := prefix_averaging_step g (A := 100 * d) (Y := Y) (h := h)
    hApos hAYle hhpos
  set inner1 : ℝ → ℝ := fun x => ∫ v in h..(2 * h),
    ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2
    with hinner1def
  set inner2 : ℝ → ℝ := fun x => ∫ v in h..(2 * h),
    ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h + v⌋₊, g n) -
     (∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n)‖ ^ 2
    with hinner2def
  -- bound I1 over the dyadic partition
  have hinner1_int : ∀ a b : ℝ, IntervalIntegrable inner1 volume a b := by
    intro a b
    exact intervalIntegrable_inner_F1 g hhpos.le a b
  have hinner1_nn : ∀ x, 0 ≤ inner1 x := by
    intro x
    dsimp [inner1]
    exact intervalIntegral.integral_nonneg (by linarith) (fun v _ => by positivity)
  have hI1_ext : (∫ x in (100 * d)..Y, inner1 x) ≤
      ∫ x in (100 * d)..(100 * d * 2 ^ (K + 1)), inner1 x := by
    have h := integral_le_of_subinterval hinner1_int hinner1_nn
      (a := 100 * d) (b := Y)
      (c := 100 * d) (d := 100 * d * 2 ^ (K + 1)) le_rfl hAY hK2
    simpa using h
  have hI1_part :
      (∫ x in (100 * d)..(100 * d * 2 ^ (K + 1)), inner1 x) =
        ∑ k ∈ Finset.range (K + 1),
          ∫ x in (100 * d * 2 ^ k)..(100 * d * 2 ^ (k + 1)), inner1 x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := inner1) (a := fun k : ℕ => 100 * d * 2 ^ k) (n := K + 1)
      (fun k _ => hinner1_int _ _)
    simpa using h.symm
  have hI1_blocks : ∀ k ∈ Finset.range (K + 1),
      (∫ x in (100 * d * 2 ^ k)..(100 * d * 2 ^ (k + 1)), inner1 x) ≤ 4 * h * V := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hMk_pos : 0 < 100 * d * 2 ^ k := by positivity
    have hMk_ge : 100 * d ≤ 100 * d * 2 ^ k := by
      have := mul_le_mul_of_nonneg_left hpow1 (le_of_lt hApos)
      simpa using this
    have hMk_lt : 100 * d * 2 ^ k < Y := by
      have hpowle : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
      have := mul_le_mul_of_nonneg_left hpowle (le_of_lt hApos)
      nlinarith [hK1, this]
    have hblk := block_I1_prefix g (M := 100 * d * 2 ^ k) (d := d) (h := h) (V := V)
      hMk_pos hdpos hh hMk_ge
      (fun θ h1 h2 => hboundP (100 * d * 2 ^ k) θ hMk_ge hMk_lt h1 h2)
    have hupper : 2 * (100 * d * 2 ^ k) = 100 * d * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hupper] at hblk
    exact hblk
  have hI1_bound : (∫ x in (100 * d)..Y, inner1 x) ≤ 4 * h * V * ((K : ℝ) + 1) := by
    calc (∫ x in (100 * d)..Y, inner1 x)
        ≤ ∫ x in (100 * d)..(100 * d * 2 ^ (K + 1)), inner1 x := hI1_ext
      _ = ∑ k ∈ Finset.range (K + 1),
            ∫ x in (100 * d * 2 ^ k)..(100 * d * 2 ^ (k + 1)), inner1 x := hI1_part
      _ ≤ ∑ _k ∈ Finset.range (K + 1), (4 * h * V) :=
            Finset.sum_le_sum hI1_blocks
      _ = 4 * h * V * ((K : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
  -- bound I2 over the dyadic partition
  have hinner2_int : ∀ a b : ℝ, IntervalIntegrable inner2 volume a b := by
    intro a b
    exact intervalIntegrable_inner_F2 g hhpos.le a b
  have hinner2_nn : ∀ x, 0 ≤ inner2 x := by
    intro x
    dsimp [inner2]
    exact intervalIntegral.integral_nonneg (by linarith) (fun v _ => by positivity)
  have hI2_ext : (∫ x in (100 * d)..Y, inner2 x) ≤
      ∫ x in (100 * d)..(100 * d * 2 ^ (K + 1)), inner2 x := by
    have h := integral_le_of_subinterval hinner2_int hinner2_nn
      (a := 100 * d) (b := Y)
      (c := 100 * d) (d := 100 * d * 2 ^ (K + 1)) le_rfl hAY hK2
    simpa using h
  have hI2_part :
      (∫ x in (100 * d)..(100 * d * 2 ^ (K + 1)), inner2 x) =
        ∑ k ∈ Finset.range (K + 1),
          ∫ x in (100 * d * 2 ^ k)..(100 * d * 2 ^ (k + 1)), inner2 x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := inner2) (a := fun k : ℕ => 100 * d * 2 ^ k) (n := K + 1)
      (fun k _ => hinner2_int _ _)
    simpa using h.symm
  have hI2_blocks : ∀ k ∈ Finset.range (K + 1),
      (∫ x in (100 * d * 2 ^ k)..(100 * d * 2 ^ (k + 1)), inner2 x) ≤ 5 * h * V := by
    intro k hk
    have hkK : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hMk_pos : 0 < 100 * d * 2 ^ k := by positivity
    have hMk_ge : 100 * d ≤ 100 * d * 2 ^ k := by
      have := mul_le_mul_of_nonneg_left hpow1 (le_of_lt hApos)
      simpa using this
    have hMk_lt : 100 * d * 2 ^ k < Y := by
      have hpowle : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
      have := mul_le_mul_of_nonneg_left hpowle (le_of_lt hApos)
      nlinarith [hK1, this]
    have hblk := block_I2_prefix g (M := 100 * d * 2 ^ k) (d := d) (h := h) (V := V)
      hMk_pos hdpos hh hMk_ge
      (fun θ h1 h2 => hboundP (100 * d * 2 ^ k) θ hMk_ge hMk_lt h1 h2)
    have hupper : 2 * (100 * d * 2 ^ k) = 100 * d * 2 ^ (k + 1) := by
      rw [pow_succ]; ring
    rw [hupper] at hblk
    exact hblk
  have hI2_bound : (∫ x in (100 * d)..Y, inner2 x) ≤ 5 * h * V * ((K : ℝ) + 1) := by
    calc (∫ x in (100 * d)..Y, inner2 x)
        ≤ ∫ x in (100 * d)..(100 * d * 2 ^ (K + 1)), inner2 x := hI2_ext
      _ = ∑ k ∈ Finset.range (K + 1),
            ∫ x in (100 * d * 2 ^ k)..(100 * d * 2 ^ (k + 1)), inner2 x := hI2_part
      _ ≤ ∑ _k ∈ Finset.range (K + 1), (5 * h * V) :=
            Finset.sum_le_sum hI2_blocks
      _ = 5 * h * V * ((K : ℝ) + 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            ring
  -- combine
  have hAvg' : h * ∫ x in (100 * d)..Y,
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 ≤
      2 * ((∫ x in (100 * d)..Y, inner1 x) + (∫ x in (100 * d)..Y, inner2 x)) := by
    simpa [inner1, inner2] using hAvg
  have hCombine : h * ∫ x in (100 * d)..Y,
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 ≤
      18 * h * ((K : ℝ) + 1) * V := by
    have h1 := hI1_bound
    have h2 := hI2_bound
    have hrhs := hAvg'
    nlinarith [hrhs, h1, h2, hhpos, hV]
  have hInt_le : (∫ x in (100 * d)..Y,
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤
      18 * ((K : ℝ) + 1) * V := by
    have := (mul_le_mul_iff_right₀ hhpos).mp (by
      calc h * (∫ x in (100 * d)..Y,
              ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2)
          ≤ 18 * h * ((K : ℝ) + 1) * V := hCombine
        _ = h * (18 * ((K : ℝ) + 1) * V) := by ring)
    exact this
  have hFinal : (∫ x in (100 * d)..Y,
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2) ≤
      72 * Real.log N * V := by
    have h18 : 18 * ((K : ℝ) + 1) * V ≤ 54 * Real.log N * V := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hKcount (by norm_num : (0 : ℝ) ≤ 18)) hV
      nlinarith [hmul]
    calc _ ≤ 18 * ((K : ℝ) + 1) * V := hInt_le
      _ ≤ 54 * Real.log N * V := h18
      _ ≤ 72 * Real.log N * V := by
          have hlogV : 0 ≤ Real.log N * V := mul_nonneg hLpos.le hV
          nlinarith [hlogV]
  -- convert interval integral to Icc and prefix to untruncatedShortSum
  have hIcc_eq : (∫ x in Set.Icc (100 * d) Y, ‖untruncatedShortSum χ x h‖ ^ 2) =
      ∫ x in (100 * d)..Y,
        ‖(∑ n ∈ Finset.Ioc 0 ⌊x + h⌋₊, g n) - (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, g n)‖ ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAYle]
    apply intervalIntegral.integral_congr
    intro x _
    dsimp only [g]
    rw [untruncated_eq_prefix_sub χ hhpos.le]
  rw [hIcc_eq]
  exact hFinal

/-- The individual arithmetic term in the short character sum is bounded. -/
private lemma norm_f_le {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℝ} {n : ℕ}
    (hn1 : 1 ≤ n) (hnN : (n : ℝ) ≤ N) :
    ‖((Λ n : ℂ) * χ n - if χ = 1 then (1 : ℂ) else 0)‖ ≤ Real.log N + 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hchi : ‖χ n‖ ≤ 1 := by
    simpa using χ.norm_le_one (n : ZMod q)
  have hΛlog : Λ n ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
  have hlogle : Real.log n ≤ Real.log N := Real.log_le_log hnpos hnN
  have hΛnn : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  have hfirst : ‖(Λ n : ℂ) * χ n‖ ≤ Real.log N := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hΛnn]
    have : Λ n * ‖χ n‖ ≤ Real.log N * 1 :=
      mul_le_mul (hΛlog.trans hlogle) hchi (norm_nonneg _) (by linarith)
    simpa using this
  have hsecond : ‖(if χ = 1 then (1 : ℂ) else 0)‖ ≤ 1 := by
    by_cases h : χ = 1 <;> simp [h]
  calc ‖(Λ n : ℂ) * χ n - (if χ = 1 then (1 : ℂ) else 0)‖
      ≤ ‖(Λ n : ℂ) * χ n‖ + ‖(if χ = 1 then (1 : ℂ) else 0)‖ := norm_sub_le _ _
    _ ≤ Real.log N + 1 := add_le_add hfirst hsecond

/-- The clipped short character sum is bounded trivially on the main range. -/
private lemma shortCharacterSum_norm_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    {N Y x d : ℝ} (hN : Real.exp 1 ≤ N) (hYleN : Y ≤ N) (hd1 : 1 ≤ d)
    (hAY : 100 * d ≤ Y) (hx : 100 * d ≤ x) (hxY : x ≤ Y) :
    ‖shortCharacterSum χ Y x (d / 2)‖ ≤ 3 * d * Real.log N := by
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 1) hN
    simpa only [Real.log_exp] using this
  have hdpos : 0 < d := by linarith
  have hx0 : 0 ≤ x := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hdpos.le).trans hx
  have hY0 : 0 ≤ Y := by linarith
  set g : ℕ → ℂ := fun n => ((Λ n : ℂ) * χ n - if χ = 1 then (1 : ℂ) else 0) with hg
  set T : Finset ℕ := (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + d / 2) with hT
  have hsum : ‖shortCharacterSum χ Y x (d / 2)‖ ≤ ∑ n ∈ T, ((Real.log N) + 1) := by
    unfold shortCharacterSum
    rw [← hT]
    calc ‖∑ n ∈ T, g n‖ ≤ ∑ n ∈ T, ‖g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ T, (Real.log N + 1) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [hT] at hn
          rw [Finset.mem_filter, Finset.mem_Icc] at hn
          have hn1 : 1 ≤ n := hn.1.1
          have hnY : (n : ℝ) ≤ Y := by
            have : (n : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast hn.1.2
            exact this.trans (Nat.floor_le hY0)
          exact norm_f_le χ hn1 (hnY.trans hYleN)
  have hcard : (T.card : ℝ) ≤ d / 2 + 1 := by
    have hsub : T ⊆ Finset.Ioc ⌊x⌋₊ ⌊x + d / 2⌋₊ := by
      intro n hn
      rw [hT, Finset.mem_filter, Finset.mem_Icc] at hn
      rw [Finset.mem_Ioc]
      constructor
      · exact (Nat.floor_lt hx0).mpr hn.2.1
      · exact Nat.le_floor hn.2.2
    have hcardle : T.card ≤ (Finset.Ioc ⌊x⌋₊ ⌊x + d / 2⌋₊).card :=
      Finset.card_le_card hsub
    have hcardIoc : (Finset.Ioc ⌊x⌋₊ ⌊x + d / 2⌋₊).card =
        ⌊x + d / 2⌋₊ - ⌊x⌋₊ := by
      rw [Nat.card_Ioc]
    have hfloor_ge : ⌊x⌋₊ ≤ ⌊x + d / 2⌋₊ := by
      apply Nat.floor_mono
      linarith
    have hcast : ((⌊x + d / 2⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) =
        (⌊x + d / 2⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
      rw [Nat.cast_sub hfloor_ge]
    have h1 : (⌊x + d / 2⌋₊ : ℝ) ≤ x + d / 2 := Nat.floor_le (by linarith)
    have h2 : x - 1 < (⌊x⌋₊ : ℝ) := by
      have := Nat.lt_floor_add_one x
      linarith
    have hnat : T.card ≤ ⌊x + d / 2⌋₊ - ⌊x⌋₊ := hcardle.trans_eq hcardIoc
    have : (T.card : ℝ) ≤ (⌊x + d / 2⌋₊ : ℝ) - (⌊x⌋₊ : ℝ) := by
      have h' : (T.card : ℝ) ≤ ((⌊x + d / 2⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnat
      rwa [hcast] at h'
    linarith
  have hsum2 : ∑ _n ∈ T, (Real.log N + 1) = (T.card : ℝ) * (Real.log N + 1) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  calc ‖shortCharacterSum χ Y x (d / 2)‖
      ≤ (T.card : ℝ) * (Real.log N + 1) := by
        rw [hsum2] at hsum; exact hsum
    _ ≤ (d / 2 + 1) * (Real.log N + 1) := by
        apply mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ (3 / 2 * d) * (2 * Real.log N) := by
        apply mul_le_mul
        · nlinarith [hd1]
        · linarith
        · linarith
        · nlinarith [hdpos]
    _ = 3 * d * Real.log N := by ring

/-- On the interior of the interval the clipped and untruncated sums agree. -/
private lemma shortCharacterSum_eq_untruncated {q : ℕ} (χ : DirichletCharacter ℂ q)
    {Y x h : ℝ} (hx0 : 0 ≤ x) (hh : 0 ≤ h) (hxh : x + h ≤ Y) :
    shortCharacterSum χ Y x h = untruncatedShortSum χ x h := by
  unfold shortCharacterSum untruncatedShortSum
  have hsets : (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h) =
      Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn1, hnY⟩, hxn, hnxh⟩
      constructor
      · exact (Nat.floor_lt hx0).mpr hxn
      · exact Nat.le_floor hnxh
    · rintro ⟨hfloor, hnfloor⟩
      have hxn : x < (n : ℝ) := by
        have hsucc : ⌊x⌋₊ + 1 ≤ n := Nat.succ_le_of_lt hfloor
        have hsuccR : ((⌊x⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hsucc
        have := Nat.lt_floor_add_one x
        linarith
      have hnxh : (n : ℝ) ≤ x + h := by
        have : (n : ℝ) ≤ (⌊x + h⌋₊ : ℝ) := by exact_mod_cast hnfloor
        exact this.trans (Nat.floor_le (by linarith))
      have hn1 : 1 ≤ n := by
        have hxnonneg : 0 ≤ x := hx0
        have hfloor0 : 0 ≤ ⌊x⌋₊ := Nat.zero_le _
        omega
      have hnY : n ≤ ⌊Y⌋₊ := by
        apply Nat.le_floor
        have hfloor_mono : ⌊x + h⌋₊ ≤ ⌊Y⌋₊ := Nat.floor_mono hxh
        have hnfloorY : (n : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by
          exact_mod_cast (hnfloor.trans hfloor_mono)
        have hY0 : 0 ≤ Y := by linarith
        exact hnfloorY.trans (Nat.floor_le hY0)
      exact ⟨⟨hn1, hnY⟩, hxn, hnxh⟩
  rw [hsets]

/-- Interval integrability of the fixed untruncated sum square. -/
private lemma intervalIntegrable_untruncated_fixed {q : ℕ} (χ : DirichletCharacter ℂ q)
    {h : ℝ} (hh : 0 ≤ h) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => ‖untruncatedShortSum χ x h‖ ^ 2) volume a b := by
  set g : ℕ → ℂ := fun n => ((Λ n : ℂ) * χ n - if χ = 1 then (1 : ℂ) else 0) with hg
  have hbase := intervalIntegrable_prefix_affine g 1 h 1 0 a b
  refine hbase.congr ?_
  intro x _
  dsimp only [g]
  rw [untruncated_eq_prefix_sub χ hh]
  simp only [one_mul, add_zero]

end Decomp489fHelpers


/-- LEAF. Page 48 display 24, citing Saffari and Vaughan Lemmas 5 and 6
and PP1992 Section 5. The variable window reduction retains an explicit
edge allowance for the strip from Y minus qQ divided by two to Y.
It has no L function or zero count hypothesis. -/
theorem dyadic_input : DyadicCharacterReduction := by
  refine ⟨72, by norm_num, ?_⟩
  intro N Y Q hN hYN hQ q hq hqQ χ V hV hbound
  set d : ℝ := (q : ℝ) * Q with hddef
  set A : ℝ := 100 * (q : ℝ) * Q with hAdef
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hQ1 : (1 : ℝ) ≤ Q := hQ
  have hd1 : (1 : ℝ) ≤ d := by
    rw [hddef]
    nlinarith [hqR, hQ1, mul_nonneg (sub_nonneg.mpr hqR) (sub_nonneg.mpr hQ1)]
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd1
  have hA_d : A = 100 * d := by rw [hAdef, hddef]; ring
  have hAYle : A ≤ Y := by rw [hAdef]; exact hqQ
  have hAY_d : 100 * d ≤ Y := by simpa [hA_d] using hAYle
  have hqpos : 0 < (q : ℝ) := by linarith
  have hQpos : 0 < Q := by linarith
  have hApos : 0 < A := by
    rw [hAdef]
    exact mul_pos (mul_pos (by norm_num : (0 : ℝ) < 100) hqpos) hQpos
  have hA1 : 1 ≤ A := by rw [hA_d]; nlinarith
  have hhpos : 0 < d / 2 := by linarith
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hN
  have hL1 : 1 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 1) hN
    simpa only [Real.log_exp] using this
  have hLpos : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hL1
  have hbound_d : ∀ M θ : ℝ, 100 * d ≤ M → M < Y →
      d / (20 * M) ≤ θ → θ < 20 * d / M →
      (∫ x in Set.Icc M (3 * M), ‖untruncatedShortSum χ x (θ * x)‖ ^ 2) ≤ V := by
    intro M θ hM hMY h1 h2
    have hM' : A ≤ M := by rwa [hA_d]
    have h2' : θ < 20 * (q : ℝ) * Q / M := by
      have heq : 20 * d = 20 * (q : ℝ) * Q := by rw [hddef]; ring
      rwa [heq] at h2
    exact hbound M θ hM' hMY h1 h2'
  have key : (∫ x in Set.Icc A Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) ≤
      72 * Real.log N * V + 72 * d ^ 3 * (Real.log N) ^ 2 := by
    by_cases hstrip : Y - d / 2 ≤ A
    · have hlen : Y - A ≤ d / 2 := by linarith
      have hpoint : ∀ x ∈ Set.Icc A Y,
          ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2 ≤ (3 * d * Real.log N) ^ 2 := by
        intro x hx
        have hx1 : 100 * d ≤ x := by
          rw [← hA_d]
          exact hx.1
        have := shortCharacterSum_norm_bound χ hN hYN hd1 hAY_d hx1 hx.2
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      have hIcc : (∫ x in Set.Icc A Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) =
          ∫ x in A..Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAYle]
      rw [hIcc]
      have hint := intervalIntegrable_shortCharacterSum_sq χ Y (d / 2) A Y
      have hmono := intervalIntegral.integral_mono_on hAYle hint
        (intervalIntegrable_const (c := (3 * d * Real.log N) ^ 2)) hpoint
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have h1 : (∫ x in A..Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) ≤
          (d / 2) * (3 * d * Real.log N) ^ 2 :=
        hmono.trans (mul_le_mul_of_nonneg_right hlen (by positivity))
      have h2 : (d / 2) * (3 * d * Real.log N) ^ 2 =
          (9 / 2) * d ^ 3 * (Real.log N) ^ 2 := by ring
      have h3 : (9 / 2) * d ^ 3 * (Real.log N) ^ 2 ≤
          72 * d ^ 3 * (Real.log N) ^ 2 := by
        have hnn : 0 ≤ d ^ 3 * (Real.log N) ^ 2 := by positivity
        nlinarith
      have h4 : 0 ≤ 72 * Real.log N * V := by
        exact mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 72) hLpos.le) hV
      calc (∫ x in A..Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2)
          ≤ (9 / 2) * d ^ 3 * (Real.log N) ^ 2 := h1.trans_eq h2
        _ ≤ 72 * d ^ 3 * (Real.log N) ^ 2 := h3
        _ ≤ 72 * Real.log N * V + 72 * d ^ 3 * (Real.log N) ^ 2 := by linarith
    · have hAYlt : A < Y := by
        have := lt_of_not_ge hstrip
        linarith
      have hAY_dlt : 100 * d < Y := by simpa [hA_d] using hAYlt
      have hhle : d / 2 ≤ Y - A := by linarith
      have hdyad := dyadic_untruncated_bound (h := d / 2) χ hN hYN hd1 rfl hAY_d hAY_dlt hV hbound_d
      have hdyadA : (∫ x in Set.Icc A Y, ‖untruncatedShortSum χ x (d / 2)‖ ^ 2) ≤
          72 * Real.log N * V := by
        rwa [← hA_d] at hdyad
      have hIcc : (∫ x in Set.Icc A Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) =
          ∫ x in A..Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAYle]
      rw [hIcc]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (f := fun x : ℝ => ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2)
        (a := A) (b := Y - d / 2) (c := Y)
        (intervalIntegrable_shortCharacterSum_sq χ Y (d / 2) A (Y - d / 2))
        (intervalIntegrable_shortCharacterSum_sq χ Y (d / 2) (Y - d / 2) Y)
      rw [← hsplit]
      have hEqOn : Set.EqOn
          (fun x : ℝ => ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2)
          (fun x : ℝ => ‖untruncatedShortSum χ x (d / 2)‖ ^ 2)
          (Set.uIcc A (Y - d / 2)) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hx0 : 0 ≤ x := hApos.le.trans hx.1
        have hxh : x + d / 2 ≤ Y := by linarith [hx.2]
        dsimp only
        rw [shortCharacterSum_eq_untruncated χ hx0 hhpos.le hxh]
      have hmain_eq : (∫ x in A..(Y - d / 2), ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) =
          ∫ x in A..(Y - d / 2), ‖untruncatedShortSum χ x (d / 2)‖ ^ 2 :=
        intervalIntegral.integral_congr hEqOn
      have hmain_le : (∫ x in A..(Y - d / 2),
            ‖untruncatedShortSum χ x (d / 2)‖ ^ 2) ≤
          ∫ x in Set.Icc A Y, ‖untruncatedShortSum χ x (d / 2)‖ ^ 2 := by
        have hsub : (∫ x in A..(Y - d / 2),
              ‖untruncatedShortSum χ x (d / 2)‖ ^ 2) ≤
            ∫ x in A..Y, ‖untruncatedShortSum χ x (d / 2)‖ ^ 2 :=
          integral_le_of_subinterval
            (f := fun x : ℝ => ‖untruncatedShortSum χ x (d / 2)‖ ^ 2)
            (fun a b => intervalIntegrable_untruncated_fixed χ hhpos.le a b)
            (fun x => by positivity)
            (a := A) (b := Y - d / 2) (c := A) (d := Y)
            le_rfl (by linarith) (by linarith)
        have hIccU : (∫ x in A..Y, ‖untruncatedShortSum χ x (d / 2)‖ ^ 2) =
            ∫ x in Set.Icc A Y, ‖untruncatedShortSum χ x (d / 2)‖ ^ 2 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAYle]
        rwa [hIccU] at hsub
      have hmainS : (∫ x in A..(Y - d / 2),
            ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) ≤ 72 * Real.log N * V := by
        rw [hmain_eq]
        exact hmain_le.trans hdyadA
      have hstrip_point : ∀ x ∈ Set.Icc (Y - d / 2) Y,
          ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2 ≤ (3 * d * Real.log N) ^ 2 := by
        intro x hx
        have hx1 : 100 * d ≤ x := by
          rw [← hA_d]
          linarith [hx.1, hhle]
        have := shortCharacterSum_norm_bound χ hN hYN hd1 hAY_d hx1 hx.2
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
      have hstrip_le : (∫ x in (Y - d / 2)..Y,
            ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) ≤
          72 * d ^ 3 * (Real.log N) ^ 2 := by
        have hint := intervalIntegrable_shortCharacterSum_sq χ Y (d / 2) (Y - d / 2) Y
        have hmono := intervalIntegral.integral_mono_on (by linarith : Y - d / 2 ≤ Y) hint
          (intervalIntegrable_const (c := (3 * d * Real.log N) ^ 2)) hstrip_point
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hdiff : Y - (Y - d / 2) = d / 2 := by ring
        rw [hdiff] at hmono
        refine hmono.trans ?_
        have h2 : (d / 2) * (3 * d * Real.log N) ^ 2 =
            (9 / 2) * d ^ 3 * (Real.log N) ^ 2 := by ring
        rw [h2]
        have hnn : 0 ≤ d ^ 3 * (Real.log N) ^ 2 := by positivity
        nlinarith
      linarith [hmainS, hstrip_le]
  have hmul := mul_le_mul_of_nonneg_left key (div_nonneg zero_le_one (sq_nonneg d))
  calc (1 / ((q : ℝ) * Q) ^ 2) *
        (∫ x in Set.Icc (100 * (q : ℝ) * Q) Y,
          ‖shortCharacterSum χ Y x ((q : ℝ) * Q / 2)‖ ^ 2)
      = (1 / d ^ 2) * (∫ x in Set.Icc A Y, ‖shortCharacterSum χ Y x (d / 2)‖ ^ 2) := rfl
    _ ≤ (1 / d ^ 2) * (72 * Real.log N * V + 72 * d ^ 3 * (Real.log N) ^ 2) := hmul
    _ = 72 * Real.log N / ((q : ℝ) * Q) ^ 2 * V +
          72 * ((q : ℝ) * Q) * Real.log N ^ (2 : ℕ) := by
        rw [← hddef]
        field_simp [hdpos.ne'] <;> ring


/-- Page 47 display 21: a zero length short window has no summands. -/
theorem shortCharacterSum_zero_window {q : ℕ} (χ : DirichletCharacter ℂ q) (Y x : ℝ) :
    shortCharacterSum χ Y x 0 = 0 := by
  have hempty : (Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 0) = ∅ := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, add_zero, Finset.notMem_empty, iff_false]
    intro h
    exact (not_lt_of_ge h.2.2) h.2.1
  unfold shortCharacterSum
  rw [hempty]
  simp

/-- Page 48 display 24: its untruncated zero length window is empty too. -/
theorem untruncated_zero_window {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) :
    untruncatedShortSum χ x 0 = 0 := by simp [untruncatedShortSum]

/-- Page 48 display 24: the two supremum ranges have a concrete interior point. -/
theorem dyadic_domain_instance :
    (100 : ℝ) ≤ 200 ∧ (200 : ℝ) < 1000 ∧
      (1 : ℝ) / (20 * 200) ≤ 1 / 200 ∧ (1 / 200 : ℝ) < 20 / 200 := by norm_num

#print axioms untruncatedShortSum
#print axioms DyadicCharacterReduction
#print axioms dyadic_input
#print axioms shortCharacterSum_zero_window
#print axioms untruncated_zero_window
#print axioms dyadic_domain_instance
end
end LeanLab.Languasco2004.Decomp489f
