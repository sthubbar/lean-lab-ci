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

set_option maxHeartbeats 4000000
set_option Elab.async false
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

/-- `(x, x+h]` splits at `x+δ`. -/
private lemma ioc_split (a : ℕ → ℂ) {x δ h : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ h) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n)
      = (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + δ⌋₊, a n)
        + (∑ n ∈ Finset.Ioc ⌊x + δ⌋₊ ⌊x + h⌋₊, a n) := by
  have h2 : ⌊x⌋₊ ≤ ⌊x + δ⌋₊ := Nat.floor_le_floor (by linarith)
  have h3 : ⌊x + δ⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  have hd : Disjoint (Finset.Ioc ⌊x⌋₊ ⌊x + δ⌋₊) (Finset.Ioc ⌊x + δ⌋₊ ⌊x + h⌋₊) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ioc] at hn1 hn2
    omega
  rw [← Finset.sum_union hd, Finset.Ioc_union_Ioc_eq_Ioc h2 h3]

/-- `‖z + w‖² ≤ 2‖z‖² + 2‖w‖²`. -/
private lemma norm_add_sq_le_two (z w : ℂ) : ‖z + w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have h1 : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
  have h2 : ‖z‖ * ‖w‖ ≤ (‖z‖ ^ 2 + ‖w‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  nlinarith [h1, h2, norm_nonneg (z + w), norm_nonneg z, norm_nonneg w]

/-- A window sum is bounded by its number of terms. -/
private lemma window_norm_bound (a : ℕ → ℂ) (A : ℝ) (hA0 : 0 ≤ A)
    (hAb : ∀ n : ℕ, ‖a n‖ ≤ A) (x h : ℝ) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ≤ (⌊x + h⌋₊ + 1) * A := by
  have h1 : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖
      ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, A := by
    calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖
        ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, A := Finset.sum_le_sum (fun i _ => hAb i)
  have h2 : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, A
      ≤ ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), A := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp only [Finset.mem_range]
      omega
    · intro n _ _; exact hA0
  have h3 : ∑ n ∈ Finset.range (⌊x + h⌋₊ + 1), A = (⌊x + h⌋₊ + 1) * A := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  linarith [h1, h2, h3]

/-- The pointwise split of the target window against the proportional window. -/
private lemma pointwise_bound (a : ℕ → ℂ) {x h θ : ℝ} (hx : 0 ≤ x) (hθ0 : 0 ≤ θ)
    (hθx : θ * x ≤ h) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2
      ≤ 2 * ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + θ * x⌋₊, a n‖ ^ 2
        + 2 * ‖∑ n ∈ Finset.Ioc ⌊x + θ * x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2 := by
  have h0 : (0:ℝ) ≤ θ * x := mul_nonneg hθ0 hx
  rw [ioc_split a h0 hθx]
  exact norm_add_sq_le_two _ _

/-- Window sum over an arbitrary integer interval. -/
private lemma window_norm_bound2 (a : ℕ → ℂ) (A : ℝ) (l u : ℕ) (hA0 : 0 ≤ A)
    (hAb : ∀ n : ℕ, 1 ≤ n → n ≤ u → ‖a n‖ ≤ A) :
    ‖∑ n ∈ Finset.Ioc l u, a n‖ ≤ (u + 1) * A := by
  have h1 : ‖∑ n ∈ Finset.Ioc l u, a n‖ ≤ ∑ n ∈ Finset.Ioc l u, A := by
    calc ‖∑ n ∈ Finset.Ioc l u, a n‖ ≤ ∑ n ∈ Finset.Ioc l u, ‖a n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ioc l u, A :=
          Finset.sum_le_sum (fun i hi => hAb i (by have := (Finset.mem_Ioc.mp hi).1; omega)
            (Finset.mem_Ioc.mp hi).2)
  have h2 : ∑ n ∈ Finset.Ioc l u, A ≤ ∑ n ∈ Finset.range (u + 1), A := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
    · intro n _ _; exact hA0
  have h3 : ∑ n ∈ Finset.range (u + 1), A = (u + 1) * A := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  linarith [h1, h2, h3]

/-- 1-D integrability of a bounded nonnegative measurable function on an interval. -/
private lemma integrable_of_bounded {f : ℝ → ℝ} (hm : Measurable f) (Cb : ℝ) {lo hi : ℝ}
    (h0 : ∀ x ∈ Set.uIoc lo hi, 0 ≤ f x) (hb : ∀ x ∈ Set.uIoc lo hi, f x ≤ Cb) :
    Integrable f (volume.restrict (Set.uIoc lo hi)) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc lo hi)) := by
    rw [isFiniteMeasure_restrict]; simp
  refine Integrable.of_bound hm.aestronglyMeasurable Cb ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx)]
  exact hb x hx

/-- Integrability on a rectangle of a bounded nonnegative measurable function. -/
private lemma integrableOn_prod_of_bounded {f : ℝ → ℝ → ℝ}
    (hm : Measurable (Function.uncurry f)) (Cb : ℝ)
    (h0 : ∀ x ∈ Set.uIoc a b, ∀ y ∈ Set.uIoc c d, 0 ≤ f x y)
    (hb : ∀ x ∈ Set.uIoc a b, ∀ y ∈ Set.uIoc c d, f x y ≤ Cb) :
    IntegrableOn (Function.uncurry f) (Set.uIoc a b ×ˢ Set.uIoc c d) := by
  haveI : IsFiniteMeasure (volume.restrict (Set.uIoc a b ×ˢ Set.uIoc c d)) := by
    rw [isFiniteMeasure_restrict, Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
    simp
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  refine Integrable.of_bound hm.aestronglyMeasurable Cb ?_
  filter_upwards [ae_restrict_mem (measurableSet_uIoc.prod measurableSet_uIoc)] with p hp
  simp only [Function.uncurry, Set.mem_prod] at hp ⊢
  rw [Real.norm_eq_abs, abs_of_nonneg (h0 p.1 hp.1 p.2 hp.2)]
  exact hb p.1 hp.1 p.2 hp.2


private theorem sv_device (a : ℕ → ℂ) (A M h V : ℝ)
    (hA0 : 0 ≤ A) (hAb : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊3 * M + h⌋₊ → ‖a n‖ ≤ A)
    (hM : 0 < M) (hh : 0 < h) (hsmall : 220 * h ≤ M) (hV : 0 ≤ V)
    (hHyp : ∀ M' θ : ℝ, 99 * M / 100 ≤ M' → M' ≤ M → h / (10 * M') ≤ θ →
      θ ≤ 4 * h / M' →
      ∫ x in M'..(3 * M'), ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + θ * x⌋₊, a n‖ ^ 2 ≤ V) :
    ∫ x in M..(2 * M), ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤ 500 * V := by
  set F0 : ℝ → ℝ := fun x => ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2 with hF0
  set F1 : ℝ → ℝ → ℝ := fun x θ => ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + θ * x⌋₊, a n‖ ^ 2 with hF1
  set F2 : ℝ → ℝ → ℝ := fun x θ => ‖∑ n ∈ Finset.Ioc ⌊x + θ * x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2 with hF2
  set F3 : ℝ → ℝ → ℝ := fun x z => ‖∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊x + h⌋₊, a n‖ ^ 2 with hF3
  set F4 : ℝ → ℝ → ℝ := fun z φ => ‖∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊z * (1 + φ)⌋₊, a n‖ ^ 2 with hF4
  set θ1 : ℝ := h / (4 * M) with hθ1
  set θ2 : ℝ := 3 * h / (10 * M) with hθ2
  set φL : ℝ := 11 * h / (100 * M) with hφL
  set φU : ℝ := 2 * h / M with hφU
  set Cb : ℝ := ((⌊3 * M + h⌋₊ : ℝ) + 1) ^ 2 * A ^ 2 + 1 with hCb
  have hε : h ≤ M / 200 := by linarith
  -- basic positivity
  have hθ1pos : 0 < θ1 := by rw [hθ1]; positivity
  have hθ2pos : 0 < θ2 := by rw [hθ2]; positivity
  have hθ1M : θ1 * M = h / 4 := by rw [hθ1]; field_simp
  have hθ2M : θ2 * M = 3 * h / 10 := by rw [hθ2]; field_simp
  have hθ22M : θ2 * (2 * M) = 3 * h / 5 := by rw [hθ2]; field_simp; ring
  have hθ12 : θ1 < θ2 := by
    rw [hθ1, hθ2, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hIpos : 0 < θ2 - θ1 := sub_pos.mpr hθ12
  have hφLpos : 0 < φL := by rw [hφL]; positivity
  have hφLU : φL < φU := by
    rw [hφL, hφU]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  -- bound on window sums
  have hbnd : ∀ (l u : ℕ), u ≤ ⌊3 * M + h⌋₊ →
      ‖∑ n ∈ Finset.Ioc l u, a n‖ ^ 2 ≤ Cb := by
    intro l u hu
    have h1 : ‖∑ n ∈ Finset.Ioc l u, a n‖ ≤ ((⌊3 * M + h⌋₊ : ℝ) + 1) * A := by
      have h2 := window_norm_bound2 a A l u hA0 (fun n hn1 hn => hAb n hn1 (le_trans hn hu))
      have h3 : ((u : ℝ) + 1) * A ≤ ((⌊3 * M + h⌋₊ : ℝ) + 1) * A := by
        apply mul_le_mul_of_nonneg_right _ hA0
        have hu' : (u : ℝ) ≤ (⌊3 * M + h⌋₊ : ℝ) := by exact_mod_cast hu
        linarith
      linarith
    have h4 : (0:ℝ) ≤ ((⌊3 * M + h⌋₊ : ℝ) + 1) * A := by
      have : (0:ℝ) ≤ (⌊3 * M + h⌋₊ : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [hCb]
    nlinarith [h1, h4, norm_nonneg (∑ n ∈ Finset.Ioc l u, a n)]
  -- monotone floors
  have hfloor2M : ⌊2 * M + h⌋₊ ≤ ⌊3 * M + h⌋₊ := Nat.floor_le_floor (by linarith)
  -- pointwise split
  have hpt : ∀ x ∈ Set.Icc M (2 * M), ∀ θ ∈ Set.Icc θ1 θ2,
      F0 x ≤ 2 * F1 x θ + 2 * F2 x θ := by
    intro x hx θ hθ
    have hx0 : (0:ℝ) ≤ x := by linarith [hx.1]
    have hθ0 : (0:ℝ) ≤ θ := le_trans hθ1pos.le hθ.1
    have hθxh : θ * x ≤ h := by
      have h1 : θ * x ≤ θ2 * (2 * M) := by
        apply mul_le_mul hθ.2 hx.2 hx0 hθ2pos.le
      rw [hθ22M] at h1
      linarith
    have h := pointwise_bound a hx0 hθ0 hθxh
    rw [hF0, hF1, hF2]
    exact h
  -- (0) uniform bounds on the box
  have hF0b : ∀ x ∈ Set.uIoc M (2 * M), F0 x ≤ Cb := by
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [hF0]
    exact hbnd ⌊x⌋₊ ⌊x + h⌋₊ (Nat.floor_le_floor (by linarith [hx.2]))
  have hF1b : ∀ θ ∈ Set.Icc θ1 θ2, ∀ x ∈ Set.uIoc M (2 * M), F1 x θ ≤ Cb := by
    intro θ hθ x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [hF1]
    have h1 : θ * x ≤ h := by
      have h2 : θ * x ≤ θ2 * (2 * M) :=
        mul_le_mul hθ.2 hx.2 (by linarith [hx.1]) hθ2pos.le
      rw [hθ22M] at h2
      linarith
    exact hbnd ⌊x⌋₊ ⌊x + θ * x⌋₊ (Nat.floor_le_floor (by linarith [hx.2]))
  have hF1b3 : ∀ θ ∈ Set.Icc θ1 θ2, ∀ x ∈ Set.uIoc M (3 * M), F1 x θ ≤ Cb := by
    intro θ hθ x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [hF1]
    have h1 : θ * x ≤ h := by
      have h2 : θ * x ≤ θ2 * (3 * M) :=
        mul_le_mul hθ.2 hx.2 (by linarith [hx.1]) hθ2pos.le
      have h3 : θ2 * (3 * M) = 9 * h / 10 := by rw [hθ2]; field_simp; ring
      rw [h3] at h2; linarith
    exact hbnd ⌊x⌋₊ ⌊x + θ * x⌋₊ (Nat.floor_le_floor (by linarith [hx.2]))
  have hF2b : ∀ (θ : ℝ) (x : ℝ), x ∈ Set.uIoc M (2 * M) → F2 x θ ≤ Cb := by
    intro θ x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [hF2]
    exact hbnd ⌊x + θ * x⌋₊ ⌊x + h⌋₊ (Nat.floor_le_floor (by linarith [hx.2]))
  -- (1) integrability in x
  have hintF0 : IntervalIntegrable F0 volume M (2 * M) := by
    rw [intervalIntegrable_iff]
    exact integrable_of_bounded (by rw [hF0]; measurability) Cb
      (fun x hx => by rw [hF0]; positivity) hF0b
  have hintF1 : ∀ θ ∈ Set.Icc θ1 θ2, IntervalIntegrable (fun x => F1 x θ) volume M (2 * M) := by
    intro θ hθ
    rw [intervalIntegrable_iff]
    exact integrable_of_bounded (by rw [hF1]; measurability) Cb
      (fun x hx => by rw [hF1]; positivity) (fun x hx => hF1b θ hθ x hx)
  have hintF2 : ∀ θ : ℝ, IntervalIntegrable (fun x => F2 x θ) volume M (2 * M) := by
    intro θ
    rw [intervalIntegrable_iff]
    exact integrable_of_bounded (by rw [hF2]; measurability) Cb
      (fun x hx => by rw [hF2]; positivity) (fun x hx => hF2b θ x hx)
  -- (2) the pointwise inequality integrates to a pointwise-in-θ inequality
  have hS1 : ∀ θ ∈ Set.Icc θ1 θ2, (∫ x in M..(2 * M), F0 x)
      ≤ 2 * (∫ x in M..(2 * M), F1 x θ) + 2 * (∫ x in M..(2 * M), F2 x θ) := by
    intro θ hθ
    have hmono : (∫ x in M..(2 * M), F0 x) ≤ ∫ x in M..(2 * M), (2 * F1 x θ + 2 * F2 x θ) := by
      apply intervalIntegral.integral_mono_on (by linarith) hintF0
      · exact (((hintF1 θ hθ).const_mul 2)).add ((hintF2 θ).const_mul 2)
      · intro x hx
        exact hpt x hx θ hθ
    calc (∫ x in M..(2 * M), F0 x)
        ≤ ∫ x in M..(2 * M), (2 * F1 x θ + 2 * F2 x θ) := hmono
      _ = 2 * (∫ x in M..(2 * M), F1 x θ) + 2 * (∫ x in M..(2 * M), F2 x θ) := by
          rw [intervalIntegral.integral_add ((hintF1 θ hθ).const_mul 2) ((hintF2 θ).const_mul 2),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  -- (3) joint integrability in (θ, x)
  have hJF1 : IntegrableOn (Function.uncurry fun θ x => F1 x θ)
      (Set.uIoc θ1 θ2 ×ˢ Set.uIoc M (2 * M)) :=
    integrableOn_prod_of_bounded (by measurability) Cb
      (fun θ _ x _ => by rw [hF1]; positivity)
      (fun θ hθ x hx => hF1b θ (by
        refine ⟨?_, ?_⟩
        · have h := hθ.1; rw [min_eq_left hθ12.le] at h; exact h.le
        · have h := hθ.2; rw [max_eq_right hθ12.le] at h; exact h) x hx)
  have hJF2 : IntegrableOn (Function.uncurry fun θ x => F2 x θ)
      (Set.uIoc θ1 θ2 ×ˢ Set.uIoc M (2 * M)) :=
    integrableOn_prod_of_bounded (by measurability) Cb
      (fun θ _ x _ => by rw [hF2]; positivity)
      (fun θ _ x hx => hF2b θ x hx)
  have hintA : IntervalIntegrable (fun θ => ∫ x in M..(2 * M), F1 x θ) volume θ1 θ2 := by
    have h' : Integrable (Function.uncurry fun θ x => F1 x θ)
        ((volume.restrict (Set.uIoc θ1 θ2)).prod (volume.restrict (Set.uIoc M (2 * M)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
      exact hJF1
    have h2 := h'.integral_prod_left
    rw [intervalIntegrable_iff]
    refine h2.congr ?_
    filter_upwards with θ
    rw [Set.uIoc_of_le (show M ≤ 2 * M by linarith)]
    exact (intervalIntegral.integral_of_le (μ := volume) (f := fun y : ℝ => F1 y θ)
      (a := M) (b := 2 * M) (by linarith)).symm
  have hintB : IntervalIntegrable (fun θ => ∫ x in M..(2 * M), F2 x θ) volume θ1 θ2 := by
    have h' : Integrable (Function.uncurry fun θ x => F2 x θ)
        ((volume.restrict (Set.uIoc θ1 θ2)).prod (volume.restrict (Set.uIoc M (2 * M)))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
      exact hJF2
    have h2 := h'.integral_prod_left
    rw [intervalIntegrable_iff]
    refine h2.congr ?_
    filter_upwards with θ
    rw [Set.uIoc_of_le (show M ≤ 2 * M by linarith)]
    exact (intervalIntegral.integral_of_le (μ := volume) (f := fun y : ℝ => F2 y θ)
      (a := M) (b := 2 * M) (by linarith)).symm
  -- (4) integrate (2) over θ
  have hQle : (θ2 - θ1) * (∫ x in M..(2 * M), F0 x)
      ≤ 2 * (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F1 x θ)
        + 2 * (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F2 x θ) := by
    have h1 : (∫ θ in θ1..θ2, (∫ x in M..(2 * M), F0 x))
        ≤ ∫ θ in θ1..θ2, (2 * (∫ x in M..(2 * M), F1 x θ) + 2 * (∫ x in M..(2 * M), F2 x θ)) := by
      apply intervalIntegral.integral_mono_on hθ12.le intervalIntegrable_const
      · exact ((hintA.const_mul 2).add (hintB.const_mul 2))
      · intro θ hθ
        exact hS1 θ hθ
    have h2 : (∫ θ in θ1..θ2, (∫ x in M..(2 * M), F0 x))
        = (θ2 - θ1) * (∫ x in M..(2 * M), F0 x) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have h3 : (∫ θ in θ1..θ2, (2 * (∫ x in M..(2 * M), F1 x θ) + 2 * (∫ x in M..(2 * M), F2 x θ)))
        = 2 * (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F1 x θ)
          + 2 * (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F2 x θ) := by
      rw [intervalIntegral.integral_add (hintA.const_mul 2) (hintB.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    calc (θ2 - θ1) * (∫ x in M..(2 * M), F0 x)
        = ∫ θ in θ1..θ2, (∫ x in M..(2 * M), F0 x) := h2.symm
      _ ≤ ∫ θ in θ1..θ2, (2 * (∫ x in M..(2 * M), F1 x θ) + 2 * (∫ x in M..(2 * M), F2 x θ)) := h1
      _ = 2 * (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F1 x θ)
            + 2 * (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F2 x θ) := h3
  -- (5) ∫_θ ∫_x F1 ≤ (θ2-θ1) V
  have hAint : (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F1 x θ) ≤ (θ2 - θ1) * V := by
    have hpt1 : ∀ θ ∈ Set.Icc θ1 θ2, (∫ x in M..(2 * M), F1 x θ) ≤ V := by
      intro θ hθ
      have hle1 : h / (10 * M) ≤ θ := by
        have h2 : h / (10 * M) ≤ θ1 := by
          rw [hθ1, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hh]
        linarith [hθ.1]
      have hle2 : θ ≤ 4 * h / M := by
        have h4 : θ2 ≤ 4 * h / M := by
          rw [hθ2, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hh]
        linarith [hθ.2]
      have hdom : (∫ x in M..(2 * M), F1 x θ) ≤ ∫ x in M..(3 * M), F1 x θ := by
        apply intervalIntegral.integral_mono_interval (le_refl M) (by linarith) (by linarith)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          rw [hF1]; positivity
        · rw [intervalIntegrable_iff]
          exact integrable_of_bounded (by rw [hF1]; measurability) Cb
            (fun x hx => by rw [hF1]; positivity) (fun x hx => hF1b3 θ hθ x hx)
      exact le_trans hdom (hHyp M θ (by linarith) (le_refl M) hle1 hle2)
    calc (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F1 x θ)
        ≤ ∫ θ in θ1..θ2, V := by
          apply intervalIntegral.integral_mono_on hθ12.le hintA intervalIntegrable_const
          intro θ hθ
          exact hpt1 θ hθ
      _ = (θ2 - θ1) * V := by rw [intervalIntegral.integral_const, smul_eq_mul]
  -- (6) the B chain: Fubini, then two substitutions at fixed x
  have hB1 : (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F2 x θ)
      = ∫ x in M..(2 * M), ∫ θ in θ1..θ2, F2 x θ :=
    intervalIntegral_intervalIntegral_swap hJF2
  have hB2 : ∀ x ∈ Set.uIcc M (2 * M), (∫ θ in θ1..θ2, F2 x θ)
      = x⁻¹ * ∫ z in (x * (1 + θ1))..(x * (1 + θ2)), F3 x z := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : x ≠ 0 := ne_of_gt (by linarith [hx.1] : (0:ℝ) < x)
    have key := intervalIntegral.integral_comp_mul_add (f := F3 x) (a := θ1) (b := θ2) hx0 x
    rw [smul_eq_mul] at key
    rw [show x * θ1 + x = x * (1 + θ1) by ring,
        show x * θ2 + x = x * (1 + θ2) by ring] at key
    rw [← key]
    refine intervalIntegral.integral_congr ?_
    intro θ _
    simp only [hF2, hF3]
    rw [show x + θ * x = x * θ + x by ring]
  have hB3 : ∀ x ∈ Set.uIcc M (2 * M),
      (∫ z in (x * (1 + θ1))..(x * (1 + θ2)), F3 x z)
      = ∫ φ in ((h - θ2 * x) / (x * (1 + θ2)))..((h - θ1 * x) / (x * (1 + θ1))),
          ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have hxh : (0:ℝ) < x + h := by linarith
    have h1θ1 : (0:ℝ) < 1 + θ1 := by linarith [hθ1pos]
    have h1θ2 : (0:ℝ) < 1 + θ2 := by linarith [hθ2pos]
    have hz1 : (0:ℝ) < x * (1 + θ1) := by positivity
    have hz2 : (0:ℝ) < x * (1 + θ2) := by positivity
    have hle : x * (1 + θ1) ≤ x * (1 + θ2) := by
      apply mul_le_mul_of_nonneg_left _ hx0.le
      linarith
    have key := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (a := x * (1 + θ1)) (b := x * (1 + θ2))
      (f := fun z : ℝ => (x + h) / z - 1) (f' := fun z : ℝ => -((x + h) / z ^ 2))
      (g := fun φ : ℝ => ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
      (by
        refine ContinuousOn.sub ?_ continuousOn_const
        refine ContinuousOn.div continuousOn_const continuousOn_id ?_
        intro z hz
        rw [Set.uIcc_of_le hle] at hz
        exact ne_of_gt (lt_of_lt_of_le hz1 hz.1))
      (by
        intro z hz
        have hmin : min (x * (1 + θ1)) (x * (1 + θ2)) = x * (1 + θ1) := min_eq_left hle
        rw [hmin] at hz
        have hz0 : z ≠ 0 := ne_of_gt (lt_trans hz1 hz.1)
        have h1 : HasDerivAt (fun z : ℝ => (x + h) / z) (-((x + h) / z ^ 2)) z := by
          have h2 := (hasDerivAt_inv hz0).const_mul (x + h)
          convert h2 using 1
          field_simp
          ring
        simpa using h1.sub_const 1)
      (by
        intro z hz
        have h5 : (0:ℝ) ≤ (x + h) / z ^ 2 := by positivity
        linarith)
    have hLHS : (∫ z in (x * (1 + θ1))..(x * (1 + θ2)),
        (fun z : ℝ => -((x + h) / z ^ 2)) z •
          ((fun φ : ℝ => ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))) ∘
            (fun z : ℝ => (x + h) / z - 1)) z)
        = -∫ z in (x * (1 + θ1))..(x * (1 + θ2)), F3 x z := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr ?_
      intro z hz
      rw [Set.uIcc_of_le hle] at hz
      have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le hz1 hz.1)
      simp only [Function.comp, smul_eq_mul]
      have e1 : 1 + ((x + h) / z - 1) = (x + h) / z := by ring
      rw [e1]
      have e2 : (x + h) / ((x + h) / z) = z := by field_simp
      rw [e2]
      have e3 : ((x + h) / z) ^ 2 = (x + h) ^ 2 / z ^ 2 := by ring
      rw [e3]
      field_simp
      try ring
    rw [hLHS] at key
    have e1 : (x + h) / (x * (1 + θ1)) - 1 = (h - θ1 * x) / (x * (1 + θ1)) := by
      field_simp
      ring
    have e2 : (x + h) / (x * (1 + θ2)) - 1 = (h - θ2 * x) / (x * (1 + θ2)) := by
      field_simp
      ring
    rw [e1, e2] at key
    have hsym := intervalIntegral.integral_symm (μ := volume) (a := (h - θ1 * x) / (x * (1 + θ1)))
      (b := (h - θ2 * x) / (x * (1 + θ2)))
      (f := fun φ : ℝ => ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
    linarith [key, hsym]
  -- (d) endpoints: the φ range of each x sits inside [φL,φU]
  have hθ2x : ∀ x ∈ Set.uIcc M (2 * M), θ2 * x ≤ 3 * h / 5 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have h1 : θ2 * x ≤ θ2 * (2 * M) := mul_le_mul_of_nonneg_left hx.2 hθ2pos.le
    rw [hθ22M] at h1
    exact h1
  have hφend1 : ∀ x ∈ Set.uIcc M (2 * M), φL ≤ (h - θ2 * x) / (x * (1 + θ2)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have hden : (0:ℝ) < x * (1 + θ2) := by positivity
    have h1 := hθ2x x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    rw [hφL, div_le_div_iff₀ (by positivity) hden]
    have e1 : 11 * h * (x * (1 + θ2)) ≤ 11 * h * (2 * M * (1 + θ2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right hx.2 (by positivity)
    have e2 : 11 * h * (2 * M * (1 + θ2)) ≤ 40 * M * h := by
      have h2 : (1 + θ2) ≤ 2 := by
        have : θ2 ≤ 1 := by
          rw [hθ2, div_le_iff₀ (by positivity)]; nlinarith [hsmall]
        linarith
      nlinarith [h2, hM, hh]
    have e3 : 40 * M * h ≤ (h - θ2 * x) * (100 * M) := by nlinarith [h1, hM, hh]
    linarith [e1, e2, e3]
  have hφend2 : ∀ x ∈ Set.uIcc M (2 * M), (h - θ1 * x) / (x * (1 + θ1)) ≤ φU := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    rw [hφU, div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (h - θ1 * x) * M ≤ h * M := by
      apply mul_le_mul_of_nonneg_right _ hM.le
      have : (0:ℝ) ≤ θ1 * x := by positivity
      linarith
    have e2 : h * M ≤ 2 * h * (x * (1 + θ1)) := by
      have h2 : M ≤ 2 * (x * (1 + θ1)) := by nlinarith [hx.1, hθ1pos]
      calc h * M ≤ h * (2 * (x * (1 + θ1))) := by
            apply mul_le_mul_of_nonneg_left h2 hh.le
        _ = 2 * h * (x * (1 + θ1)) := by ring
    linarith [e1, e2]
  -- (e) the enlarged-φ integrand is bounded on the whole range
  have hgbound : ∀ x ∈ Set.uIcc M (2 * M), ∀ φ ∈ Set.uIoc φL φU,
      ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) ≤ 3 * M * Cb := by
    intro x hx φ hφ
    rw [Set.uIcc_of_le (by linarith)] at hx
    rw [Set.uIoc_of_le (le_of_lt hφLU)] at hφ
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have hφ0 : (0:ℝ) < φ := lt_of_lt_of_le hφLpos hφ.1.le
    have hsq : (1:ℝ) ≤ (1 + φ) ^ 2 := by nlinarith
    have hxh : (0:ℝ) < x + h := by linarith
    have h3 : (x + h) / (1 + φ) ^ 2 ≤ 3 * M := by
      have h4 : (x + h) / (1 + φ) ^ 2 ≤ x + h := div_le_self hxh.le hsq
      linarith [hx.2, hsmall]
    have h6 : F3 x ((x + h) / (1 + φ)) ≤ Cb := by
      rw [hF3]
      exact hbnd ⌊(x + h) / (1 + φ)⌋₊ ⌊x + h⌋₊ (Nat.floor_le_floor (by linarith [hx.2]))
    have h7 : (0:ℝ) ≤ (x + h) / (1 + φ) ^ 2 := by positivity
    have h8 : (0:ℝ) ≤ F3 x ((x + h) / (1 + φ)) := by rw [hF3]; positivity
    nlinarith [h3, h6, h7, h8, hM, hCb]
  have hB4 : ∀ x ∈ Set.uIcc M (2 * M),
      (∫ φ in ((h - θ2 * x) / (x * (1 + θ2)))..((h - θ1 * x) / (x * (1 + θ1))),
          ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
      ≤ ∫ φ in φL..φU, ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have h1 := hφend1 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    have h2 := hφend2 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    have hlo_hi : (h - θ2 * x) / (x * (1 + θ2)) ≤ (h - θ1 * x) / (x * (1 + θ1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hIpos, hx0, hh, mul_pos hx0 hh, mul_pos hx0 hIpos]
    have hnn : ∀ φ : ℝ, 0 ≤ ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) := by
      intro φ
      have h3 : (0:ℝ) ≤ ((x + h) / (1 + φ) ^ 2) := by positivity
      have h4 : (0:ℝ) ≤ F3 x ((x + h) / (1 + φ)) := by rw [hF3]; positivity
      exact mul_nonneg h3 h4
    have hsub : ∀ φ ∈ Set.uIoc (((h - θ2 * x) / (x * (1 + θ2)))) φU, φ ∈ Set.uIoc φL φU := by
      intro φ hφ
      rw [Set.uIoc_of_le (by linarith)] at hφ
      rw [Set.uIoc_of_le (le_of_lt hφLU)]
      exact ⟨lt_of_le_of_lt h1 hφ.1, hφ.2⟩
    have hi1 : IntervalIntegrable (fun φ : ℝ => ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
        volume ((h - θ2 * x) / (x * (1 + θ2))) φU := by
      rw [intervalIntegrable_iff]
      exact integrable_of_bounded (by rw [hF3]; measurability) (3 * M * Cb)
        (fun φ _ => hnn φ) (fun φ hφ => hgbound x (by rw [Set.uIcc_of_le (by linarith)]; exact hx) φ (hsub φ hφ))
    have hi2 : IntervalIntegrable (fun φ : ℝ => ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
        volume φL φU := by
      rw [intervalIntegrable_iff]
      exact integrable_of_bounded (by rw [hF3]; measurability) (3 * M * Cb)
        (fun φ _ => hnn φ) (fun φ hφ => hgbound x (by rw [Set.uIcc_of_le (by linarith)]; exact hx) φ hφ)
    calc (∫ φ in ((h - θ2 * x) / (x * (1 + θ2)))..((h - θ1 * x) / (x * (1 + θ1))),
          ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
        ≤ ∫ φ in ((h - θ2 * x) / (x * (1 + θ2)))..φU,
            ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) := by
          apply intervalIntegral.integral_mono_interval (le_refl _) hlo_hi h2
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
            exact hnn φ
          · exact hi1
      _ ≤ ∫ φ in φL..φU, ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) := by
          apply intervalIntegral.integral_mono_interval h1 (le_trans hlo_hi h2) (le_refl φU)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
            exact hnn φ
          · exact hi2
  -- (f) the (x,φ) integrand with the uniform φ-range
  have hnn2 : ∀ x φ : ℝ, 0 < x → 0 ≤ x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))) := by
    intro x φ hx0
    have h1 : (0:ℝ) ≤ ((x + h) / (1 + φ) ^ 2) := by positivity
    have h2 : (0:ℝ) ≤ F3 x ((x + h) / (1 + φ)) := by rw [hF3]; positivity
    have h3 : (0:ℝ) ≤ x⁻¹ := by positivity
    exact mul_nonneg h3 (mul_nonneg h1 h2)
  have hJF3 : IntegrableOn
      (Function.uncurry fun x φ => x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
      (Set.uIoc M (2 * M) ×ˢ Set.uIoc φL φU) := by
    refine integrableOn_prod_of_bounded (by measurability) (M⁻¹ * (3 * M * Cb))
      (fun x hx φ hφ => by
        rw [Set.uIoc_of_le (by linarith)] at hx
        exact hnn2 x φ (by linarith [hx.1])) ?_
    intro x hx φ hφ
    rw [Set.uIoc_of_le (by linarith)] at hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have h1 : x⁻¹ ≤ M⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le hM hx.1.le
    have h2 := hgbound x (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨hx.1.le, hx.2⟩) φ hφ
    have h3 : (0:ℝ) ≤ ((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)) := by
      have h4 : (0:ℝ) ≤ ((x + h) / (1 + φ) ^ 2) := by positivity
      have h5 : (0:ℝ) ≤ F3 x ((x + h) / (1 + φ)) := by rw [hF3]; positivity
      exact mul_nonneg h4 h5
    have h4 : (0:ℝ) ≤ x⁻¹ := by positivity
    have h5 : (0:ℝ) ≤ M⁻¹ := by positivity
    calc x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
        ≤ M⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))) := by
          exact mul_le_mul_of_nonneg_right h1 h3
      _ ≤ M⁻¹ * (3 * M * Cb) := by exact mul_le_mul_of_nonneg_left h2 h5
  have hintG : IntervalIntegrable
      (fun x => ∫ φ in φL..φU, x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
      volume M (2 * M) := by
    have h' : Integrable (Function.uncurry fun x φ =>
        x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
        ((volume.restrict (Set.uIoc M (2 * M))).prod (volume.restrict (Set.uIoc φL φU))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
      exact hJF3
    have h2 := h'.integral_prod_left
    rw [intervalIntegrable_iff]
    refine h2.congr ?_
    filter_upwards with x
    rw [Set.uIoc_of_le hφLU.le]
    exact (intervalIntegral.integral_of_le (μ := volume) (f := fun φ : ℝ =>
      x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))) (by linarith)).symm
  have hintMid : IntervalIntegrable (fun x => ∫ θ in θ1..θ2, F2 x θ) volume M (2 * M) := by
    have hJF2' : IntegrableOn (Function.uncurry fun x θ => F2 x θ)
        (Set.uIoc M (2 * M) ×ˢ Set.uIoc θ1 θ2) :=
      integrableOn_prod_of_bounded (by measurability) Cb
        (fun x _ θ _ => by rw [hF2]; positivity)
        (fun x hx θ _ => hF2b θ x (by rw [Set.uIoc_of_le (by linarith)] at hx ⊢; exact ⟨hx.1, by linarith [hx.2]⟩))
    have h' : Integrable (Function.uncurry fun x θ => F2 x θ)
        ((volume.restrict (Set.uIoc M (2 * M))).prod (volume.restrict (Set.uIoc θ1 θ2))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
      exact hJF2'
    have h2 := h'.integral_prod_left
    rw [intervalIntegrable_iff]
    refine h2.congr ?_
    filter_upwards with x
    rw [Set.uIoc_of_le hθ12.le]
    exact (intervalIntegral.integral_of_le (μ := volume) (f := fun θ : ℝ => F2 x θ)
      (a := θ1) (b := θ2) (by linarith)).symm
  -- (g) pointwise in x: the θ-integral is at most the φ-integral
  have hptx : ∀ x ∈ Set.Icc M (2 * M), (∫ θ in θ1..θ2, F2 x θ)
      ≤ ∫ φ in φL..φU, x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))) := by
    intro x hx
    have hx0 : (0:ℝ) < x := by linarith [hx.1]
    have h4 := hB4 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    have h5 := hB3 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    have h6 := hB2 x (by rw [Set.uIcc_of_le (by linarith)]; exact hx)
    have hinv : (0:ℝ) ≤ x⁻¹ := by positivity
    rw [h6, h5, intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left h4 hinv
  -- (h) integrate over x, then swap
  have hB5 : (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F2 x θ)
      ≤ ∫ x in M..(2 * M), ∫ φ in φL..φU, x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))) := by
    rw [hB1]
    apply intervalIntegral.integral_mono_on (by linarith) hintMid hintG
    intro x hx
    exact hptx x hx
  have hB6 : (∫ x in M..(2 * M), ∫ φ in φL..φU,
        x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
      = ∫ φ in φL..φU, ∫ x in M..(2 * M),
          x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))) :=
    intervalIntegral_intervalIntegral_swap hJF3

  -- ---------------------------------------------------------------------------
  -- (f) the affine rescaling at fixed φ: x ↦ z = (x+h)/(1+φ)
  -- ---------------------------------------------------------------------------
  have h1φpos : ∀ φ ∈ Set.Icc φL φU, (0:ℝ) < 1 + φ := by
    intro φ hφ
    linarith [hφLpos, hφ.1]
  have hF31 : ∀ (x φ : ℝ), 0 < 1 + φ →
      F3 x ((x + h) / (1 + φ)) = F1 ((1 + φ)⁻¹ * x + h / (1 + φ)) φ := by
    intro x φ h1
    have hz : (1 + φ)⁻¹ * x + h / (1 + φ) = (x + h) / (1 + φ) := by
      first | (field_simp; ring) | field_simp
    rw [hz]
    have hzz : (x + h) / (1 + φ) + φ * ((x + h) / (1 + φ)) = x + h := by
      first | (field_simp; ring) | field_simp
    simp only [hF3, hF1, hzz]
  have hrescale : ∀ φ ∈ Set.Icc φL φU,
      (∫ x in M..(2 * M), x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
        = ∫ z in ((M + h) / (1 + φ))..((2 * M + h) / (1 + φ)),
            (z / (z * (1 + φ) - h)) * F1 z φ := by
    intro φ hφ
    have h1φ : (0:ℝ) < 1 + φ := h1φpos φ hφ
    have h1φne : (1 + φ) ≠ 0 := ne_of_gt h1φ
    have hpt : ∀ x : ℝ, 0 < x →
        x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))
          = (1 + φ)⁻¹ * ((((1 + φ)⁻¹ * x + h / (1 + φ)) /
              (((1 + φ)⁻¹ * x + h / (1 + φ)) * (1 + φ) - h)) *
                F1 ((1 + φ)⁻¹ * x + h / (1 + φ)) φ) := by
      intro x hx
      rw [hF31 x φ h1φ]
      have hden : ((1 + φ)⁻¹ * x + h / (1 + φ)) * (1 + φ) - h = x := by
        first | (field_simp; ring) | field_simp
      rw [hden]
      have hz : (1 + φ)⁻¹ * x + h / (1 + φ) = (x + h) / (1 + φ) := by
        first | (field_simp; ring) | field_simp
      rw [hz]
      first | (field_simp; ring) | field_simp
    have hstep1 : (∫ x in M..(2 * M),
          x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
        = (1 + φ)⁻¹ * ∫ x in M..(2 * M),
            ((((1 + φ)⁻¹ * x + h / (1 + φ)) /
              (((1 + φ)⁻¹ * x + h / (1 + φ)) * (1 + φ) - h)) *
                F1 ((1 + φ)⁻¹ * x + h / (1 + φ)) φ) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith : M ≤ 2 * M)] at hx
      exact hpt x (by linarith [hx.1])
    have hkey := intervalIntegral.integral_comp_mul_add
      (fun z : ℝ => (z / (z * (1 + φ) - h)) * F1 z φ)
      (a := M) (b := 2 * M) (c := (1 + φ)⁻¹) (inv_ne_zero h1φne) (h / (1 + φ))
    rw [smul_eq_mul] at hkey
    rw [show ((1 + φ)⁻¹ * M + h / (1 + φ)) = (M + h) / (1 + φ) by first | (field_simp; ring) | field_simp,
        show ((1 + φ)⁻¹ * (2 * M) + h / (1 + φ)) = (2 * M + h) / (1 + φ) by
          first | (field_simp; ring) | field_simp,
        show ((1 + φ)⁻¹)⁻¹ = (1 + φ) by field_simp] at hkey
    have hgoal : (∫ x in M..(2 * M),
          ((((1 + φ)⁻¹ * x + h / (1 + φ)) /
            (((1 + φ)⁻¹ * x + h / (1 + φ)) * (1 + φ) - h)) *
              F1 ((1 + φ)⁻¹ * x + h / (1 + φ)) φ))
        = ∫ x in M..(2 * M), (fun z : ℝ => (z / (z * (1 + φ) - h)) * F1 z φ)
            ((1 + φ)⁻¹ * x + h / (1 + φ)) := rfl
    rw [hstep1, hgoal, hkey, ← mul_assoc, inv_mul_cancel₀ h1φne, one_mul]
  -- ---------------------------------------------------------------------------
  -- (g) the weight `z/(z(1+φ)-h) = z/x` lies in [0,2]
  -- ---------------------------------------------------------------------------
  have hz1z2 : ∀ φ ∈ Set.Icc φL φU, ((M + h) / (1 + φ)) ≤ ((2 * M + h) / (1 + φ)) := by
    intro φ hφ
    have h1φ : (0:ℝ) < 1 + φ := h1φpos φ hφ
    exact div_le_div_of_nonneg_right (by linarith) h1φ.le
  have hwit : ∀ φ ∈ Set.Icc φL φU,
      ∀ z ∈ Set.uIcc ((M + h) / (1 + φ)) ((2 * M + h) / (1 + φ)),
      0 ≤ z / (z * (1 + φ) - h) ∧ z / (z * (1 + φ) - h) ≤ 2 := by
    intro φ hφ z hz
    have h1φ : (0:ℝ) < 1 + φ := h1φpos φ hφ
    rw [Set.uIcc_of_le (hz1z2 φ hφ)] at hz
    have hzlo : 0 < z := by
      have h1 : 0 < (M + h) / (1 + φ) := by positivity
      linarith [hz.1]
    have hMle : M + h ≤ z * (1 + φ) := by
      have h2 : (M + h) / (1 + φ) ≤ z := hz.1
      calc M + h = (M + h) / (1 + φ) * (1 + φ) := by field_simp
        _ ≤ z * (1 + φ) := mul_le_mul_of_nonneg_right h2 h1φ.le
    have hden : 0 < z * (1 + φ) - h := by linarith
    constructor
    · exact div_nonneg hzlo.le hden.le
    · rw [div_le_iff₀ hden]
      have h2 : h ≤ z * (1 + φ) - h := by linarith
      have h3 : z ≤ z * (1 + φ) := by
        calc z = z * 1 := by ring
          _ ≤ z * (1 + φ) :=
              mul_le_mul_of_nonneg_left (by linarith [hφ.1, hφLpos] : (1:ℝ) ≤ 1 + φ) hzlo.le
      linarith
  -- ---------------------------------------------------------------------------
  -- (h) the block `Mp = 99M/100` and the hypothesis there
  -- ---------------------------------------------------------------------------
  set Mp : ℝ := 99 * M / 100 with hMp
  have hMp_pos : 0 < Mp := by rw [hMp]; positivity
  have hMp_le : Mp ≤ M := by rw [hMp]; linarith
  have hMp3 : Mp ≤ 3 * Mp := by linarith
  have hφlow : h / (10 * Mp) ≤ φL := by
    rw [hφL, hMp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hM, hh]
  have hφhigh : φU ≤ 4 * h / Mp := by
    rw [hφU, hMp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hM, hh]
  have hzrange : ∀ φ ∈ Set.Icc φL φU,
      Mp ≤ (M + h) / (1 + φ) ∧ (2 * M + h) / (1 + φ) ≤ 3 * Mp := by
    intro φ hφ
    have h1φ : (0:ℝ) < 1 + φ := h1φpos φ hφ
    have hφle : φ ≤ 2 * h / M := by rw [hφU] at hφ; exact hφ.2
    have hφge : 11 * h / (100 * M) ≤ φ := by rw [hφL] at hφ; exact hφ.1
    have hφM1 : φ * M ≤ 2 * h := by
      have h2 := mul_le_mul_of_nonneg_right hφle hM.le
      rwa [div_mul_cancel₀ _ (ne_of_gt hM)] at h2
    have hφM2 : 11 * h ≤ 100 * φ * M := by
      have h2 := mul_le_mul_of_nonneg_right hφge (by positivity : (0:ℝ) ≤ 100 * M)
      rw [show 11 * h / (100 * M) * (100 * M) = 11 * h by
        first | (field_simp; ring) | field_simp] at h2
      linarith
    constructor
    · rw [le_div_iff₀ h1φ, hMp]
      nlinarith [hφM1, hsmall, hM, hh]
    · rw [div_le_iff₀ h1φ, hMp]
      nlinarith [hφM2, hsmall, hM, hh]
  have hF1b4 : ∀ φ ∈ Set.Icc φL φU, ∀ z ∈ Set.uIoc Mp (3 * Mp), F1 z φ ≤ Cb := by
    intro φ hφ z hz
    rw [Set.uIoc_of_le hMp3] at hz
    have hφle : φ ≤ φU := hφ.2
    have hz3 : z * (1 + φ) ≤ 3 * M + h := by
      have h2 : 1 + φ ≤ 1 + 2 * h / M := by rw [hφU] at hφle; linarith
      have hstep : 2 * h / M ≤ 1 / 100 := by
        rw [div_le_iff₀ hM]
        linarith [hsmall]
      have h3 : 3 * Mp * (1 + 2 * h / M) ≤ 3 * M + h := by
        have h4 : 3 * Mp * (1 + 2 * h / M) ≤ 3 * Mp * (1 + 1 / 100) := by
          apply mul_le_mul_of_nonneg_left _ (by rw [hMp]; positivity)
          linarith
        have h5 : 3 * Mp * (1 + 1 / 100) ≤ 3 * M + h := by
          rw [hMp]; nlinarith [hsmall, hM, hh]
        linarith
      calc z * (1 + φ) ≤ (3 * Mp) * (1 + φ) := by
              apply mul_le_mul_of_nonneg_right hz.2 (h1φpos φ hφ).le
        _ ≤ (3 * Mp) * (1 + 2 * h / M) := by
              apply mul_le_mul_of_nonneg_left h2 (by rw [hMp]; positivity)
        _ ≤ 3 * M + h := h3
    rw [hF1]
    have h4 : ⌊z + φ * z⌋₊ ≤ ⌊3 * M + h⌋₊ := Nat.floor_le_floor (by linarith)
    exact hbnd ⌊z⌋₊ ⌊z + φ * z⌋₊ h4
  -- ---------------------------------------------------------------------------
  -- (i) the fixed-φ double integral inherits the bound `2V`
  -- ---------------------------------------------------------------------------
  have hB8 : ∀ φ ∈ Set.Icc φL φU,
      (∫ z in ((M + h) / (1 + φ))..((2 * M + h) / (1 + φ)),
          (z / (z * (1 + φ) - h)) * F1 z φ) ≤ 2 * V := by
    intro φ hφ
    obtain ⟨hzlo, hzhi⟩ := hzrange φ hφ
    have hle12 : ((M + h) / (1 + φ)) ≤ ((2 * M + h) / (1 + φ)) := hz1z2 φ hφ
    have hwit' : ∀ z ∈ Set.uIoc ((M + h) / (1 + φ)) ((2 * M + h) / (1 + φ)),
        0 ≤ z / (z * (1 + φ) - h) ∧ z / (z * (1 + φ) - h) ≤ 2 := by
      intro z hz
      rw [Set.uIoc_of_le hle12] at hz
      exact hwit φ hφ z (by rw [Set.uIcc_of_le hle12]; exact ⟨hz.1.le, hz.2⟩)
    have hF1bd' : ∀ z ∈ Set.uIoc ((M + h) / (1 + φ)) ((2 * M + h) / (1 + φ)),
        F1 z φ ≤ Cb := by
      intro z hz
      rw [Set.uIoc_of_le hle12] at hz
      exact hF1b4 φ hφ z (by
        rw [Set.uIoc_of_le hMp3]
        exact ⟨lt_of_le_of_lt hzlo hz.1, le_trans hz.2 hzhi⟩)
    have hF1nn : ∀ z : ℝ, 0 ≤ F1 z φ := by
      intro z; rw [hF1]; positivity
    have hintW : IntervalIntegrable (fun z : ℝ => (z / (z * (1 + φ) - h)) * F1 z φ)
        volume ((M + h) / (1 + φ)) ((2 * M + h) / (1 + φ)) := by
      rw [intervalIntegrable_iff]
      refine integrable_of_bounded (by rw [hF1]; measurability) (2 * Cb) ?_ ?_
      · intro z hz
        exact mul_nonneg (hwit' z hz).1 (hF1nn z)
      · intro z hz
        have h0 := (hwit' z hz).1
        have h1 := (hwit' z hz).2
        have h2 := hF1bd' z hz
        nlinarith [h0, h1, h2, hF1nn z]
    have hint2 : IntervalIntegrable (fun z : ℝ => 2 * F1 z φ)
        volume ((M + h) / (1 + φ)) ((2 * M + h) / (1 + φ)) := by
      rw [intervalIntegrable_iff]
      refine integrable_of_bounded (by rw [hF1]; measurability) (2 * Cb) ?_ ?_
      · intro z hz; have := hF1nn z; linarith
      · intro z hz; have := hF1bd' z hz; linarith
    have hmono : (∫ z in ((M + h) / (1 + φ))..((2 * M + h) / (1 + φ)),
          (z / (z * (1 + φ) - h)) * F1 z φ)
        ≤ ∫ z in ((M + h) / (1 + φ))..((2 * M + h) / (1 + φ)), 2 * F1 z φ := by
      apply intervalIntegral.integral_mono_on hle12 hintW hint2
      intro z hz
      have h1 := (hwit φ hφ z (by rw [Set.uIcc_of_le hle12]; exact hz)).2
      have h2 := hF1nn z
      nlinarith [h1, h2]
    have hbig : (∫ z in ((M + h) / (1 + φ))..((2 * M + h) / (1 + φ)), 2 * F1 z φ)
        ≤ ∫ z in Mp..(3 * Mp), 2 * F1 z φ := by
      apply intervalIntegral.integral_mono_interval hzlo hle12 hzhi
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z _
        exact mul_nonneg (by norm_num) (hF1nn z)
      · rw [intervalIntegrable_iff]
        refine integrable_of_bounded (by rw [hF1]; measurability) (2 * Cb) ?_ ?_
        · intro z hz; have := hF1nn z; linarith
        · intro z hz; have := hF1b4 φ hφ z hz; linarith
    have hbase : (∫ z in Mp..(3 * Mp), 2 * F1 z φ) = 2 * ∫ z in Mp..(3 * Mp), F1 z φ := by
      rw [intervalIntegral.integral_const_mul]
    have hVV : (∫ z in Mp..(3 * Mp), F1 z φ) ≤ V := by
      have hhyp := hHyp Mp φ (le_refl Mp) hMp_le (le_trans hφlow hφ.1) (le_trans hφ.2 hφhigh)
      simpa only [hF1] using hhyp
    linarith [hmono, hbig, hbase, hVV]
  have hB9 : (∫ φ in φL..φU, ∫ x in M..(2 * M),
        x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))) ≤ (φU - φL) * (2 * V) := by
    have hinner : ∀ φ ∈ Set.Icc φL φU,
        (∫ x in M..(2 * M), x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
          ≤ 2 * V := by
      intro φ hφ
      rw [hrescale φ hφ]
      exact hB8 φ hφ
    have hintIn : IntervalIntegrable (fun φ : ℝ => ∫ x in M..(2 * M),
        x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ)))) volume φL φU := by
      have h' : Integrable (Function.uncurry fun x φ => x⁻¹ * (((x + h) / (1 + φ) ^ 2) *
          F3 x ((x + h) / (1 + φ))))
          ((volume.restrict (Set.uIoc M (2 * M))).prod (volume.restrict (Set.uIoc φL φU))) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
        exact hJF3
      have h2 := h'.integral_prod_right
      rw [intervalIntegrable_iff]
      refine h2.congr ?_
      filter_upwards with φ
      rw [Set.uIoc_of_le (show M ≤ 2 * M by linarith)]
      exact (intervalIntegral.integral_of_le (μ := volume) (f := fun x : ℝ =>
        x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
        (a := M) (b := 2 * M) (by linarith)).symm
    calc (∫ φ in φL..φU, ∫ x in M..(2 * M),
          x⁻¹ * (((x + h) / (1 + φ) ^ 2) * F3 x ((x + h) / (1 + φ))))
        ≤ ∫ φ in φL..φU, (2 * V) :=
          intervalIntegral.integral_mono_on hφLU.le hintIn intervalIntegrable_const hinner
      _ = (φU - φL) * (2 * V) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  -- ---------------------------------------------------------------------------
  -- (j) the arithmetic
  -- ---------------------------------------------------------------------------
  have hBmid : (∫ θ in θ1..θ2, ∫ x in M..(2 * M), F2 x θ) ≤ (φU - φL) * (2 * V) := by
    rw [← hB6] at hB9
    linarith [hB5, hB9]
  have harith : 4 * (φU - φL) ≤ 498 * (θ2 - θ1) := by
    have key1 : 4 * (φU - φL) = 756 * (h / (100 * M)) := by
      rw [hφU, hφL]; first | (field_simp; ring) | field_simp
    have key2 : 498 * (θ2 - θ1) = 2490 * (h / (100 * M)) := by
      rw [hθ2, hθ1]; first | (field_simp; ring) | field_simp
    rw [key1, key2]
    have hhM : (0:ℝ) < h / (100 * M) := by positivity
    nlinarith [hhM]
  have hstep : (θ2 - θ1) * (∫ x in M..(2 * M), F0 x) ≤ (θ2 - θ1) * (500 * V) := by
    nlinarith [hQle, hAint, hBmid, harith]
  have hQfin : (∫ x in M..(2 * M), F0 x) ≤ 500 * V :=
    le_of_mul_le_mul_left hstep hIpos
  simpa only [hF0] using hQfin


/-- A window of length `h` contains at most `⌊h⌋₊ + 1` integers. -/
private lemma card_Ioc_floor_le (x h : ℝ) (hh : 0 ≤ h) :
    (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card ≤ ⌊h⌋₊ + 1 := by
  rw [Nat.card_Ioc]
  have hmain : ⌊x + h⌋₊ ≤ ⌊x⌋₊ + ⌊h⌋₊ + 1 := by
    have h1 : ⌊x + h⌋₊ < ⌊x⌋₊ + ⌊h⌋₊ + 2 := by
      by_cases hx : 0 ≤ x + h
      · rw [Nat.floor_lt hx]
        have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h3 : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
        push_cast
        linarith
      · push_neg at hx
        have h0 : ⌊x + h⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        omega
    omega
  omega

/-- A window sum is bounded by the number of its terms times the term bound. -/
private lemma window_sum_sq_le (a : ℕ → ℂ) (Ab : ℝ) (hAb0 : 0 ≤ Ab) (x h : ℝ) (hh : 0 ≤ h)
    (hAb : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊x + h⌋₊ → ‖a n‖ ≤ Ab) :
    ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2 ≤ ((h + 1) * Ab) ^ 2 := by
  have hcard := card_Ioc_floor_le x h hh
  have hstep1 : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ≤ ((⌊h⌋₊ : ℝ) + 1) * Ab := by
    have h1 : ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, Ab := by
      refine le_trans (norm_sum_le _ _) ?_
      refine Finset.sum_le_sum (fun i hi => ?_)
      exact hAb i (by have := (Finset.mem_Ioc.mp hi).1; omega) (Finset.mem_Ioc.mp hi).2
    have h2 : ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, Ab
        = ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * Ab := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ ((⌊h⌋₊ : ℝ) + 1) := by
      have h5 : ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ ((⌊h⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
      simpa using h5
    calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, Ab := h1
      _ = ((Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) * Ab := h2
      _ ≤ ((⌊h⌋₊ : ℝ) + 1) * Ab := mul_le_mul_of_nonneg_right h3 hAb0
  have hstep2 : ((⌊h⌋₊ : ℝ) + 1) * Ab ≤ (h + 1) * Ab := by
    apply mul_le_mul_of_nonneg_right _ hAb0
    have h4 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (R := ℝ) hh
    linarith
  calc ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊, a n‖ ^ 2
      ≤ (((⌊h⌋₊ : ℝ) + 1) * Ab) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep1 2
    _ ≤ ((h + 1) * Ab) ^ 2 := pow_le_pow_left₀ (by positivity) hstep2 2

/-- The same bound for the sum clipped at `⌊Y⌋₊`. -/
private lemma filter_sum_sq_le (a : ℕ → ℂ) (Ab : ℝ) (hAb0 : 0 ≤ Ab) (x : ℝ) (Y h : ℝ)
    (hh : 0 ≤ h) (hAb : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊Y⌋₊ → ‖a n‖ ≤ Ab) :
    ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), a n‖ ^ 2
      ≤ ((h + 1) * Ab) ^ 2 := by
  have hcard := card_Ioc_floor_le x h hh
  have hsub : (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)
      ⊆ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hn ⊢
    refine ⟨?_, ?_⟩
    · rcases le_or_gt 0 x with hx0 | hxneg
      · rw [Nat.floor_lt hx0]
        exact hn.2.1
      · have hz : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
        rw [hz]
        omega
    · exact Nat.le_floor hn.2.2
  have hstep1 : ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), a n‖ ≤ ((⌊h⌋₊ : ℝ) + 1) * Ab := by
    have h1 : ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), a n‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), Ab := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun i hi => ?_))
      exact hAb i (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1 (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    have h2 : ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), Ab
        = (((Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)).card : ℝ) * Ab := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : ((((Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h))).card : ℝ) ≤ ((⌊h⌋₊ : ℝ) + 1) := by
      have h4 : ((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)).card
          ≤ (Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊).card := Finset.card_le_card hsub
      have h5 : ((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)).card
          ≤ ⌊h⌋₊ + 1 := le_trans h4 hcard
      have h6 : (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)).card : ℝ) ≤ ((⌊h⌋₊ + 1 : ℕ) : ℝ) := by
        exact_mod_cast h5
      simpa using h6
    calc ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), a n‖
        ≤ ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
          (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), Ab := h1
      _ = (((Finset.Icc 1 ⌊Y⌋₊).filter
            (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)).card : ℝ) * Ab := h2
      _ ≤ ((⌊h⌋₊ : ℝ) + 1) * Ab := mul_le_mul_of_nonneg_right h3 hAb0
  have hstep2 : ((⌊h⌋₊ : ℝ) + 1) * Ab ≤ (h + 1) * Ab := by
    apply mul_le_mul_of_nonneg_right _ hAb0
    have h4 : (⌊h⌋₊ : ℝ) ≤ h := Nat.floor_le (R := ℝ) hh
    linarith
  calc ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
        (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h), a n‖ ^ 2
      ≤ (((⌊h⌋₊ : ℝ) + 1) * Ab) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep1 2
    _ ≤ ((h + 1) * Ab) ^ 2 := pow_le_pow_left₀ (by positivity) hstep2 2

/-- Inside the unclipped range the two sums coincide. -/
private lemma short_eq_untruncated {q : ℕ} (χ : DirichletCharacter ℂ q) {Y x h : ℝ}
    (hx : 1 ≤ x) (hh : 0 ≤ h) (hxY : x + h ≤ Y) :
    shortCharacterSum χ Y x h = untruncatedShortSum χ x h := by
  unfold shortCharacterSum untruncatedShortSum
  rw [show (Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h)
      = Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ from by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨(Nat.floor_lt (by linarith)).mpr h3, Nat.le_floor h4⟩
    · rintro ⟨h1, h2⟩
      have hx0 : (0:ℝ) ≤ x := by linarith
      have h3 : x < (n : ℝ) := (Nat.floor_lt hx0).mp h1
      have h4 : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith : (0:ℝ) ≤ x + h)).mp h2
      have h5 : 1 ≤ n := by
        have h6 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (show ((1:ℕ):ℝ) ≤ x by exact_mod_cast hx)
        omega
      exact ⟨⟨h5, Nat.le_floor (le_trans h4 hxY)⟩, h3, h4⟩]

/-- Set integral over `Icc` as an interval integral (for `a ≤ b`). -/
private lemma setIntegral_Icc_eq_interval {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in Set.Icc a b, f x) = ∫ x in a..b, f x := by
  rw [integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le hab).symm

/-- On `[a,b]` the integral is at most the integral over `[a,c]` plus `C*(b-c)`. -/
private lemma interval_le_prefix {f : ℝ → ℝ} {a c b C : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hint_ac : IntervalIntegrable f volume a c) (hint_cb : IntervalIntegrable f volume c b)
    (hb : ∀ x ∈ Set.Icc a b, f x ≤ C) (hfn : ∀ x, 0 ≤ f x) :
    (∫ x in Set.Icc a b, f x) ≤ (∫ x in Set.Icc a c, f x) + C * (b - c) := by
  rw [setIntegral_Icc_eq_interval (le_trans hac hcb), setIntegral_Icc_eq_interval hac]
  have hsplit : (∫ x in a..b, f x) = (∫ x in a..c, f x) + ∫ x in c..b, f x :=
    (intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb).symm
  have hstrip : (∫ x in c..b, f x) ≤ C * (b - c) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := c) (b := b) (C := C)
      (fun x hx => by
        rw [Set.uIoc_of_le hcb] at hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
        exact hb x ⟨le_trans hac hx.1.le, hx.2⟩)
    have hpos : (0:ℝ) ≤ ∫ x in c..b, f x := intervalIntegral.integral_nonneg hcb (fun x _ => hfn x)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (by linarith)] at hnorm
    exact hnorm
  linarith [hsplit, hstrip]

/-- On `[a,b]` the integral is at most `C*(c-a)` plus the integral over `[c,b]`. -/
private lemma interval_le_suffix {f : ℝ → ℝ} {a c b C : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hint_ac : IntervalIntegrable f volume a c) (hint_cb : IntervalIntegrable f volume c b)
    (hb : ∀ x ∈ Set.Icc a b, f x ≤ C) (hfn : ∀ x, 0 ≤ f x) :
    (∫ x in Set.Icc a b, f x) ≤ C * (c - a) + ∫ x in Set.Icc c b, f x := by
  rw [setIntegral_Icc_eq_interval (le_trans hac hcb), setIntegral_Icc_eq_interval hcb]
  have hsplit : (∫ x in a..b, f x) = (∫ x in a..c, f x) + ∫ x in c..b, f x :=
    (intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb).symm
  have hstrip : (∫ x in a..c, f x) ≤ C * (c - a) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := f) (a := a) (b := c) (C := C)
      (fun x hx => by
        rw [Set.uIoc_of_le hac] at hx
        rw [Real.norm_eq_abs, abs_of_nonneg (hfn x)]
        exact hb x ⟨hx.1.le, le_trans hx.2 hcb⟩)
    have hpos : (0:ℝ) ≤ ∫ x in a..c, f x := intervalIntegral.integral_nonneg hac (fun x _ => hfn x)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (by linarith)] at hnorm
    exact hnorm
  linarith [hsplit, hstrip]

/-- LEAF. Page 48 display 24, citing Saffari and Vaughan Lemmas 5 and 6
and PP1992 Section 5. The variable window reduction retains an explicit
edge allowance for the strip from Y minus qQ divided by two to Y.
It has no L function or zero count hypothesis. -/
theorem dyadic_input : DyadicCharacterReduction := by
  refine ⟨10000, by norm_num, ?_⟩
  intro N Y Q hN hYN hQ q hq hqQ χ V hV hbound
  rw [show (100 : ℝ) * (q : ℝ) * Q = 100 * ((q : ℝ) * Q) by ring]
  set R : ℝ := (q : ℝ) * Q with hRdef
  set hw : ℝ := R / 2 with hhdef
  set a : ℕ → ℂ := fun n => ((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0) with hadef
  set Ab : ℝ := Real.log N + 8 with hAdef
  set Ff : ℝ → ℝ := fun x => ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter
    (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + hw), a n‖ ^ 2 with hFf
  set Gg : ℝ → ℝ := fun x => ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + hw⌋₊, a n‖ ^ 2 with hGg
  have hlog1 : 1 ≤ Real.log N := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log N := Real.log_le_log (Real.exp_pos 1) hN
    rwa [Real.log_exp] at h1
  have hRge1 : 1 ≤ R := by
    rw [hRdef]
    have h1 : (1:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    nlinarith
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hRge1
  have hwpos : 0 < hw := by rw [hhdef]; linarith
  have hwle : hw ≤ R := by rw [hhdef]; linarith
  have hRleY : R ≤ Y := by linarith
  have hAb0 : 0 ≤ Ab := by rw [hAdef]; linarith
  have hAb5 : Ab ≤ 9 * Real.log N := by rw [hAdef]; linarith
  have h2Npos : (0:ℝ) < 2 * N := by linarith
  -- (1) the summand bound
  have hterm : ∀ n : ℕ, 1 ≤ n → n ≤ ⌊5 * N⌋₊ → ‖a n‖ ≤ Ab := by
    intro n hpos hn
    simp only [hadef]
    have hnR : (n : ℝ) ≤ 5 * N := (Nat.le_floor_iff (by linarith)).mp hn
    have hn1 : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
    have hb1 : ‖χ n‖ ≤ 1 := DirichletCharacter.norm_le_one χ (n : ZMod q)
    have hb2 : ‖(if χ = 1 then (1:ℂ) else 0)‖ ≤ 1 := by split <;> simp
    have h1 : ‖((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)‖ ≤ (Λ n) + 1 := by
      have h3 : ‖(Λ n : ℂ) * χ n‖ ≤ Λ n := by
        rw [norm_mul]
        have h4 : ‖((Λ n : ℝ) : ℂ)‖ = Λ n := by
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        rw [h4]
        have h5 : (0:ℝ) ≤ Λ n := h4 ▸ norm_nonneg ((Λ n : ℝ) : ℂ)
        nlinarith [hb1, h5]
      calc ‖((Λ n : ℂ) * χ n - if χ = 1 then 1 else 0)‖
          ≤ ‖(Λ n : ℂ) * χ n‖ + ‖(if χ = 1 then (1:ℂ) else 0)‖ := norm_sub_le _ _
        _ ≤ (Λ n) + 1 := by linarith
    have h2 : (Λ n) ≤ Real.log (n : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    have h3 : Real.log (n : ℝ) ≤ Real.log (5 * N) := Real.log_le_log (by linarith) hnR
    have h4 : Real.log (5 * N) = Real.log 5 + Real.log N := by
      rw [Real.log_mul (by norm_num) (by linarith)]
    have h5 : Real.log 5 ≤ 7 := by
      have h6 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 by norm_num)
      linarith
    rw [hAdef]
    linarith
  -- (2) pointwise bounds
  have hGbound : ∀ x : ℝ, x ≤ 2 * N → Gg x ≤ ((hw + 1) * Ab) ^ 2 := by
    intro x hx
    rw [hGg]
    refine window_sum_sq_le a Ab hAb0 x hw hwpos.le (fun n hn1 hnn => hterm n hn1 ?_)
    refine le_trans hnn (Nat.floor_le_floor (by linarith))
  have hFbound : ∀ x : ℝ, Ff x ≤ ((hw + 1) * Ab) ^ 2 := by
    intro x
    rw [hFf]
    refine filter_sum_sq_le a Ab hAb0 x Y hw hwpos.le (fun n hn1 hnn => hterm n hn1 ?_)
    · refine le_trans hnn ?_
      exact Nat.floor_le_floor (by linarith)
  have hFnn : ∀ x : ℝ, 0 ≤ Ff x := by intro x; rw [hFf]; positivity
  have hGnn : ∀ x : ℝ, 0 ≤ Gg x := by intro x; rw [hGg]; positivity
  -- (3) measurability and integrability
  have hFmeas : Measurable Ff := by
    have hrew : Ff = fun x : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊,
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + hw then a n else 0)‖ ^ 2 := by
      funext x
      simp only [hFf, Finset.sum_filter]
    rw [hrew]
    have hstep : ∀ n : ℕ, Measurable (fun x : ℝ =>
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + hw then a n else 0)) := by
      intro n
      apply Measurable.ite
      · exact (measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add_const hw))
      · exact measurable_const
      · exact measurable_const
    exact (Finset.measurable_sum _ (fun n _ => hstep n)).norm.pow_const 2
  have hGmeas : Measurable Gg := by
    rw [hGg]
    measurability
  have hFint : ∀ p q : ℝ, IntervalIntegrable Ff volume p q := by
    intro p q
    rw [intervalIntegrable_iff]
    exact integrable_of_bounded hFmeas (((hw + 1) * Ab) ^ 2) (fun x _ => hFnn x)
      (fun x _ => hFbound x)
  have hGint : ∀ p q : ℝ, p ≤ q → q ≤ 2 * N → IntervalIntegrable Gg volume p q := by
    intro p q hpq hq
    rw [intervalIntegrable_iff]
    refine integrable_of_bounded hGmeas (((hw + 1) * Ab) ^ 2) (fun x _ => hGnn x) ?_
    intro x hx
    rw [Set.uIoc_of_le hpq] at hx
    exact hGbound x (le_trans hx.2 hq)
  -- (4) the clipped and unclipped sums agree before `Y - hw`
  have hpt_eq : ∀ x : ℝ, 1 ≤ x → x + hw ≤ Y → Ff x = Gg x := by
    intro x hx1 hx2
    rw [hFf, hGg]
    have h := short_eq_untruncated (χ := χ) (Y := Y) (x := x) (h := hw) hx1 hwpos.le hx2
    unfold shortCharacterSum untruncatedShortSum at h
    simp only [hadef]
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) h
  -- (5) main split
  have hsplit1 : (∫ x in Set.Icc (100 * R) Y, Ff x)
      ≤ 2 * (∫ x in Set.Icc (100 * R) Y, Gg x) + 8 * hw * ((hw + 1) * Ab) ^ 2 := by
    have hC0 : (0:ℝ) ≤ ((hw + 1) * Ab) ^ 2 := by positivity
    have hGnnInt : (0:ℝ) ≤ ∫ x in Set.Icc (100 * R) Y, Gg x := by
      rw [setIntegral_Icc_eq_interval (by linarith)]
      exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => hGnn x)
    have hbase : (∫ x in Set.Icc (100 * R) Y, Ff x)
        ≤ (∫ x in Set.Icc (100 * R) Y, Gg x) + ((hw + 1) * Ab) ^ 2 * hw := by
      by_cases hcase : Y ≤ 100 * R + hw
      · have h2 : (∫ x in Set.Icc (100 * R) Y, Ff x) ≤ ((hw + 1) * Ab) ^ 2 * (Y - 100 * R) := by
          rw [setIntegral_Icc_eq_interval (by linarith)]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := Ff)
            (a := 100 * R) (b := Y) (C := ((hw + 1) * Ab) ^ 2)
            (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hFnn x)]; exact hFbound x)
          have hpos : (0:ℝ) ≤ ∫ x in 100 * R..Y, Ff x :=
            intervalIntegral.integral_nonneg (by linarith) (fun x _ => hFnn x)
          rw [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (by linarith)] at hnorm
          exact hnorm
        have h3 : ((hw + 1) * Ab) ^ 2 * (Y - 100 * R) ≤ ((hw + 1) * Ab) ^ 2 * hw := by
          apply mul_le_mul_of_nonneg_left _ hC0
          linarith
        linarith
      · push_neg at hcase
        have hpre := interval_le_prefix (f := Ff) (a := 100 * R) (c := Y - hw) (b := Y)
          (C := ((hw + 1) * Ab) ^ 2) (by linarith) (by linarith)
          (hFint _ _) (hFint _ _) (fun x _ => hFbound x) hFnn
        have heqc : (∫ x in Set.Icc (100 * R) (Y - hw), Ff x)
            = ∫ x in Set.Icc (100 * R) (Y - hw), Gg x := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro x hx
          exact hpt_eq x (by linarith [hx.1]) (by linarith [hx.2])
        have hmono : (∫ x in Set.Icc (100 * R) (Y - hw), Gg x)
            ≤ ∫ x in Set.Icc (100 * R) Y, Gg x := by
          rw [setIntegral_Icc_eq_interval (by linarith), setIntegral_Icc_eq_interval (by linarith)]
          apply intervalIntegral.integral_mono_interval (le_refl _) (by linarith) (by linarith)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
            exact hGnn x
          · exact hGint _ _ (by linarith) (by linarith)
        rw [heqc] at hpre
        linarith
    have h1 : (∫ x in Set.Icc (100 * R) Y, Gg x) ≤ 2 * (∫ x in Set.Icc (100 * R) Y, Gg x) := by
      linarith [hGnnInt]
    have h2 : ((hw + 1) * Ab) ^ 2 * hw ≤ 8 * hw * ((hw + 1) * Ab) ^ 2 := by
      nlinarith [hC0, hwpos]
    linarith [hbase, h1, h2]
  -- (6) the dyadic block bound
  have hbnd' : ∀ M' θ : ℝ, 100 * (q : ℝ) * Q ≤ M' → M' < Y →
      (q : ℝ) * Q / (20 * M') ≤ θ → θ < 20 * (q : ℝ) * Q / M' →
      (∫ x in M'..(3 * M'), ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + θ * x⌋₊, a n‖ ^ 2) ≤ V := by
    intro M' θ h1 h2 h3 h4
    have hkey := hbound M' θ h1 h2 h3 h4
    have hconv : (∫ x in M'..(3 * M'), ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + θ * x⌋₊, a n‖ ^ 2)
        = ∫ x in Set.Icc M' (3 * M'), ‖untruncatedShortSum χ x (θ * x)‖ ^ 2 := by
      rw [setIntegral_Icc_eq_interval (f := fun x : ℝ => ‖untruncatedShortSum χ x (θ * x)‖ ^ 2)
        (by linarith : M' ≤ 3 * M')]
      simp only [untruncatedShortSum, hadef]
    rw [hconv]
    exact hkey
  have hsv : ∀ M : ℝ, 110 * R ≤ M → M < Y → (∫ x in M..(2 * M), Gg x) ≤ 500 * V := by
    intro M hMge hMY
    have hMpos : 0 < M := by linarith [hRpos]
    have hM2N : 2 * M ≤ 2 * N := by linarith [hRleY]
    have hMleN : M ≤ 2 * N := by linarith [hRleY]
    have h2MleN : 2 * M ≤ 2 * N := hM2N
    have hsmall : 220 * hw ≤ M := by rw [hhdef]; linarith
    have hGg_eq : (∫ x in M..(2 * M), Gg x)
        = ∫ x in M..(2 * M), ‖∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + hw⌋₊, a n‖ ^ 2 := rfl
    rw [hGg_eq]
    refine sv_device a Ab M hw V hAb0 ?_ hMpos hwpos hsmall hV ?_
    · intro n hn1 hn
      refine hterm n hn1 ?_
      refine le_trans hn (Nat.floor_le_floor ?_)
      linarith
    · intro M' θ hM1 hM2 hθ1 hθ2
      have hM'pos : 0 < M' := by linarith [hRpos]
      have e1 : hw / (10 * M') = (q : ℝ) * Q / (20 * M') := by rw [hhdef, hRdef]; ring
      have e2 : 4 * hw / M' = 2 * ((q : ℝ) * Q) / M' := by rw [hhdef, hRdef]; ring
      have hθ1' : (q : ℝ) * Q / (20 * M') ≤ θ := by rw [← e1]; exact hθ1
      have hθ2' : θ < 20 * (q : ℝ) * Q / M' := by
        have h2' : θ ≤ 2 * ((q : ℝ) * Q) / M' := by rw [← e2]; exact hθ2
        have h3' : 2 * ((q : ℝ) * Q) / M' ≤ 20 * (q : ℝ) * Q / M' := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hM'pos)
          nlinarith [hRpos]
        exact lt_of_le_of_lt h2' (by
          apply div_lt_div_of_pos_right _ hM'pos
          nlinarith [hRpos])
      have h100 : 100 * (q : ℝ) * Q ≤ M' := by
        rw [hRdef] at hMge
        linarith
      have hltY : M' < Y := by linarith
      exact hbnd' M' θ h100 hltY hθ1' hθ2'
  -- the geometric blocks
  set Mf : ℕ → ℝ := fun j => 110 * R * 2 ^ j with hMf
  have hMf_pos : ∀ j, 0 < Mf j := by
    intro j
    rw [hMf]
    have h1 : (0:ℝ) < 2 ^ j := by positivity
    nlinarith [hRpos]
  have hMf_ge : ∀ j, 110 * R ≤ Mf j := by
    intro j
    rw [hMf]
    have h1 : (1:ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [hRpos]
  have hMf_succ : ∀ j, Mf (j + 1) = 2 * Mf j := by
    intro j
    have h1 : (2:ℝ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    simp only [hMf]
    rw [h1]; ring
  have hMf_le : ∀ j, Mf j ≤ Y → Mf j ≤ 2 * N := by
    intro j hj; linarith
  have hind : 110 * R ≤ Y → ∀ n : ℕ,
      (∫ x in (110 * R)..(min Y (Mf n)), Gg x) ≤ n * (500 * V) := by
    intro hYge n
    have hmin_ge : ∀ k, 110 * R ≤ min Y (Mf k) := by
      intro k
      exact le_min hYge (hMf_ge k)
    induction n with
    | zero =>
        have h0 : min Y (Mf 0) = 110 * R := by
          rw [hMf]
          simp only [pow_zero, mul_one]
          exact min_eq_right (by linarith)
        rw [h0]
        simp only [intervalIntegral.integral_same, Nat.cast_zero, zero_mul]
        exact le_rfl
    | succ k ih =>
        have hmn : min Y (Mf k) ≤ min Y (Mf (k + 1)) := by
          apply min_le_min_left
          rw [hMf_succ]
          linarith [hMf_pos k]
        have hsec : (∫ x in (min Y (Mf k))..(min Y (Mf (k + 1))), Gg x) ≤ 500 * V := by
          by_cases hYk : Y ≤ Mf k
          · have h1 : min Y (Mf k) = Y := min_eq_left hYk
            have h2 : min Y (Mf (k + 1)) = Y := by
              rw [hMf_succ]
              exact min_eq_left (by linarith [hMf_pos k])
            rw [h1, h2]
            simp only [intervalIntegral.integral_same]
            nlinarith [hV]
          · push_neg at hYk
            have h1 : min Y (Mf k) = Mf k := min_eq_right hYk.le
            have h2 : min Y (Mf (k + 1)) ≤ 2 * Mf k := by
              rw [hMf_succ]
              exact min_le_right _ _
            have hmono : (∫ x in (min Y (Mf k))..(min Y (Mf (k + 1))), Gg x)
                ≤ ∫ x in (Mf k)..(2 * Mf k), Gg x := by
              apply intervalIntegral.integral_mono_interval (by rw [h1]) hmn h2
              · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
                exact hGnn x
              · exact hGint _ _ (by linarith [hMf_pos k]) (by linarith)
            exact le_trans hmono (hsv (Mf k) (hMf_ge k) hYk)
        have hadd : (∫ x in (110 * R)..(min Y (Mf k)), Gg x)
            + (∫ x in (min Y (Mf k))..(min Y (Mf (k + 1))), Gg x)
            = ∫ x in (110 * R)..(min Y (Mf (k + 1))), Gg x :=
          intervalIntegral.integral_add_adjacent_intervals
            (hGint _ _ (hmin_ge k) (le_trans (min_le_left _ _) (by linarith : Y ≤ 2 * N)))
            (hGint _ _ hmn (le_trans (min_le_left _ _) (by linarith : Y ≤ 2 * N)))
        calc (∫ x in (110 * R)..(min Y (Mf (k + 1))), Gg x)
            = (∫ x in (110 * R)..(min Y (Mf k)), Gg x)
              + (∫ x in (min Y (Mf k))..(min Y (Mf (k + 1))), Gg x) := hadd.symm
          _ ≤ k * (500 * V) + 500 * V := by linarith
          _ = ((k : ℝ) + 1) * (500 * V) := by ring
          _ = ((k + 1 : ℕ) : ℝ) * (500 * V) := by push_cast; ring
  -- the number of blocks
  set J : ℕ := Nat.clog 2 ⌈N⌉₊ with hJ
  have hJpos : 0 < J := by
    rw [hJ]
    apply Nat.clog_pos (by norm_num)
    have h1 : (1:ℝ) < Real.exp 1 := by
      have h9 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      linarith
    have h2 : (1:ℝ) < N := lt_of_lt_of_le h1 hN
    have h3 : (1:ℝ) < (⌈N⌉₊ : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil N)
    exact_mod_cast h3
  have hYcover : Y ≤ Mf J := by
    have h1 : ⌈N⌉₊ ≤ 2 ^ J := by
      rw [hJ]
      exact Nat.le_pow_clog (by norm_num) ⌈N⌉₊
    have h2 : (⌈N⌉₊ : ℝ) ≤ (2:ℝ) ^ J := by exact_mod_cast h1
    have h3 : Y ≤ (⌈N⌉₊ : ℝ) := le_trans hYN (Nat.le_ceil N)
    rw [hMf]
    have h4 : (1:ℝ) ≤ 110 * R := by linarith
    have h5 : (0:ℝ) < (2:ℝ) ^ J := by positivity
    calc Y ≤ (⌈N⌉₊ : ℝ) := h3
      _ ≤ (2:ℝ) ^ J := h2
      _ ≤ 110 * R * 2 ^ J := by nlinarith
  have hJbound : (J : ℝ) ≤ 2 * Real.log N + 2 := by
    have h2 : 2 ^ (J - 1) < ⌈N⌉₊ := by
      have hlt : J - 1 < Nat.clog 2 ⌈N⌉₊ := by
        rw [← hJ]; omega
      exact Nat.pow_lt_of_lt_clog hlt
    have h3 : ((2 ^ (J - 1) : ℕ) : ℝ) < ((⌈N⌉₊ : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_pow, Nat.cast_ofNat] at h3
    have h4 : ((⌈N⌉₊ : ℕ) : ℝ) ≤ 2 * N := by
      have h5 : ((⌈N⌉₊ : ℕ) : ℝ) < N + 1 := Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ N)
      linarith
    have h6 : Real.log ((2:ℝ) ^ (J - 1)) < Real.log (2 * N) := by
      apply Real.log_lt_log (by positivity)
      linarith
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at h6
    have h7 : (0.5 : ℝ) ≤ Real.log 2 := by
      have h8 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      linarith
    have h8 : (0:ℝ) < Real.log 2 := by linarith
    have hcast : ((J - 1 : ℕ) : ℝ) = (J : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ J)]
      norm_num
    rw [hcast] at h6
    have h9 : ((J : ℝ) - 2) * Real.log 2 ≤ Real.log N := by nlinarith [h6, h8]
    have h10 : (J : ℝ) - 2 ≤ Real.log N / Real.log 2 := by
      rw [le_div_iff₀ h8]
      linarith
    have h11 : Real.log N / Real.log 2 ≤ 2 * Real.log N := by
      rw [div_le_iff₀ h8]
      nlinarith [hlog1]
    linarith
  have hblockbound : (∫ x in (110 * R)..Y, Gg x) ≤ 2000 * Real.log N * V := by
    by_cases hYsmall : Y ≤ 110 * R
    · have h2 : (∫ x in (110 * R)..Y, Gg x) ≤ 0 := by
        rw [intervalIntegral.integral_symm]
        have h3 : (0:ℝ) ≤ ∫ x in Y..(110 * R), Gg x :=
          intervalIntegral.integral_nonneg hYsmall (fun x _ => hGnn x)
        linarith
      nlinarith [hlog1, hV]
    · push_neg at hYsmall
      have hmin : min Y (Mf J) = Y := min_eq_left hYcover
      rw [← hmin]
      calc (∫ x in (110 * R)..(min Y (Mf J)), Gg x) ≤ (J : ℝ) * (500 * V) := hind hYsmall.le J
        _ ≤ (2 * Real.log N + 2) * (500 * V) := by
            apply mul_le_mul_of_nonneg_right hJbound (by positivity)
        _ ≤ 2000 * Real.log N * V := by nlinarith [hlog1, hV]
  -- (7) the block sum for `Gg`
  have hGblock : (∫ x in Set.Icc (100 * R) Y, Gg x)
      ≤ 10 * R * ((hw + 1) * Ab) ^ 2 + 2000 * Real.log N * V := by
    have hC0 : (0:ℝ) ≤ ((hw + 1) * Ab) ^ 2 := by positivity
    by_cases hcase : Y ≤ 110 * R
    · have h2 : (∫ x in Set.Icc (100 * R) Y, Gg x)
          ≤ ((hw + 1) * Ab) ^ 2 * (Y - 100 * R) := by
        rw [setIntegral_Icc_eq_interval (by linarith)]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (f := Gg)
          (a := 100 * R) (b := Y) (C := ((hw + 1) * Ab) ^ 2)
          (fun x hx => by
            rw [Set.uIoc_of_le (by linarith)] at hx
            rw [Real.norm_eq_abs, abs_of_nonneg (hGnn x)]
            exact hGbound x (by linarith [hx.2]))
        have hpos : (0:ℝ) ≤ ∫ x in 100 * R..Y, Gg x :=
          intervalIntegral.integral_nonneg (by linarith) (fun x _ => hGnn x)
        rw [Real.norm_eq_abs, abs_of_nonneg hpos, abs_of_nonneg (by linarith)] at hnorm
        exact hnorm
      have h3 : ((hw + 1) * Ab) ^ 2 * (Y - 100 * R) ≤ 10 * R * ((hw + 1) * Ab) ^ 2 := by
        have h4 : Y - 100 * R ≤ 10 * R := by linarith
        nlinarith [h4, hC0]
      have h5 : (0:ℝ) ≤ 2000 * Real.log N * V := by positivity
      linarith [h2, h3, h5]
    · push_neg at hcase
      have h2 : (∫ x in Set.Icc (100 * R) Y, Gg x)
          ≤ ((hw + 1) * Ab) ^ 2 * (110 * R - 100 * R) + ∫ x in Set.Icc (110 * R) Y, Gg x :=
        interval_le_suffix (f := Gg) (a := 100 * R) (c := 110 * R) (b := Y)
          (C := ((hw + 1) * Ab) ^ 2) (by linarith) hcase.le
          (hGint _ _ (by linarith) (by linarith)) (hGint _ _ (by linarith) (by linarith))
          (fun x hx => hGbound x (by linarith [hx.2])) hGnn
      have h3 : (∫ x in Set.Icc (110 * R) Y, Gg x) = ∫ x in (110 * R)..Y, Gg x :=
        setIntegral_Icc_eq_interval (by linarith)
      have h4 : ((hw + 1) * Ab) ^ 2 * (110 * R - 100 * R) = 10 * R * ((hw + 1) * Ab) ^ 2 := by
        rw [show (110:ℝ) * R - 100 * R = 10 * R by ring]; ring
      rw [h3, h4] at h2
      linarith [h2, hblockbound]
  -- (8) put the two bounds together
  have hmain : (∫ x in Set.Icc (100 * R) Y, Ff x) ≤ 10000 * Real.log N * V + 10000 * R ^ 3 * Real.log N ^ 2 := by
    have hC0 : (0:ℝ) ≤ ((hw + 1) * Ab) ^ 2 := by positivity
    have hAb2 : Ab ^ 2 ≤ 81 * Real.log N ^ 2 := by nlinarith [hAb5, hAb0, hlog1]
    have h1 : ((hw + 1) * Ab) ^ 2 ≤ 2.25 * R ^ 2 * Ab ^ 2 := by
      have h4 : hw + 1 ≤ 1.5 * R := by rw [hhdef]; linarith
      have h5 : (hw + 1) ^ 2 ≤ (1.5 * R) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) h4
      have h6 : ((hw + 1) * Ab) ^ 2 = (hw + 1) ^ 2 * Ab ^ 2 := by ring
      rw [h6]
      nlinarith [h5, hAb0]
    have h2 : 10 * R * ((hw + 1) * Ab) ^ 2 ≤ 10 * R * (2.25 * R ^ 2 * Ab ^ 2) := by
      apply mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 2 * (10 * R * (2.25 * R ^ 2 * Ab ^ 2)) + 8 * hw * (2.25 * R ^ 2 * Ab ^ 2)
        ≤ 54 * R ^ 3 * Ab ^ 2 := by
      rw [hhdef]
      nlinarith [hRpos, hAb0]
    have h2b : 8 * hw * ((hw + 1) * Ab) ^ 2 ≤ 8 * hw * (2.25 * R ^ 2 * Ab ^ 2) := by
      apply mul_le_mul_of_nonneg_left h1 (by positivity)
    have h2c : 2 * (10 * R * ((hw + 1) * Ab) ^ 2) ≤ 2 * (10 * R * (2.25 * R ^ 2 * Ab ^ 2)) := by
      apply mul_le_mul_of_nonneg_left h2 (by norm_num)
    have h4b : 54 * R ^ 3 * Ab ^ 2 ≤ 54 * R ^ 3 * (81 * Real.log N ^ 2) := by
      apply mul_le_mul_of_nonneg_left hAb2 (by positivity)
    have h5 : 54 * R ^ 3 * (81 * Real.log N ^ 2) ≤ 10000 * R ^ 3 * Real.log N ^ 2 := by
      have hR3 : (0:ℝ) ≤ R ^ 3 := by positivity
      have hL2 : (0:ℝ) ≤ Real.log N ^ 2 := sq_nonneg _
      nlinarith [hR3, hL2]
    have h6 : 2 * (2000 * Real.log N * V) ≤ 10000 * Real.log N * V := by
      nlinarith [hlog1, hV]
    linarith [hsplit1, hGblock, h2c, h2b, h3, h4b, h5, h6]
  -- (9) final assembly
  have hLR : (∫ x in Set.Icc (100 * R) Y, ‖shortCharacterSum χ Y x hw‖ ^ 2)
      = ∫ x in Set.Icc (100 * R) Y, Ff x := by
    simp only [shortCharacterSum, hFf, hadef]
  rw [hLR]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity : (0:ℝ) < R ^ 2)]
  have hexp : (10000 * Real.log N / R ^ 2 * V + 10000 * R * Real.log N ^ 2) * R ^ 2
      = 10000 * Real.log N * V + 10000 * R ^ 3 * Real.log N ^ 2 := by
    have hRne : R ≠ 0 := ne_of_gt hRpos
    first | (field_simp; ring) | field_simp
  rw [hexp]
  exact hmain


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
