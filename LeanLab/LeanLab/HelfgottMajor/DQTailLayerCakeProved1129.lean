import LeanLab.HelfgottMajor.DQTailCountSplit
import LeanLab.HelfgottMajor.DQTailIBPProved1129

/-!
Burst fable-20261129, session S3, step layercake. P0014, Helfgott, Major arcs for Goldbach's
problem, arXiv 1305.2897v4, the Stieltjes summation after display 4.28 on page 38, as used on
page 41 for display 4.35.

Proved twin of the open LEAF `DQTailLayerCake.envelope_sum_le_layer_cake`, and from it a twin
of `DQTailCountSplit.envelope_sum_le_stieltjes_count` with no open leaf under it. The route is
the one named in the leaf: the majorant at the height of a zero is the integral of minus its
derivative above that height, by `Prep1121TailRepair.tailEnv_eq_integral`, and the sum over
zeros is swapped with the integral. When the zero sum is not summable its Lean value is zero
and the right side is the integral of a nonnegative function. No new definitions.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DQTailLayerCakeProved1129
open Real MeasureTheory LeanLab.HelfgottMajor
open LeanLab.HelfgottMajor.Prep1121TailRepair

/-- PROVED. The zeros above height T in the open strip are countable, being covered by the
finite sets of zeros up to height n plus 1. Needed to swap sum and integral in the Stieltjes
summation of P0014 page 38 after display 4.28. -/
theorem tailIdx_countable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Countable (TailIdx χ T) := by
  have hcov : {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|} ⊆
      ⋃ n : ℕ, (ZeroCount1623.stripZeros χ ((n : ℝ) + 1) : Set ℂ) := by
    intro ρ hρ
    refine Set.mem_iUnion.mpr ⟨⌈|ρ.im|⌉₊, hρ.1, hρ.2.1, hρ.2.2.1, ?_⟩
    have := Nat.le_ceil |ρ.im|
    linarith
  refine Set.Countable.mono hcov ?_
  exact Set.countable_iUnion (fun n => (ZeroCount1623.stripZeros_finite χ ((n : ℝ) + 1)).countable)

/-- PROVED. The two sided count N of display 4.26, page 38, is monotone in the height. -/
theorem twoSidedCount_mono {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s t : ℝ}
    (hst : s ≤ t) : twoSidedCount χ s ≤ twoSidedCount χ t := by
  unfold twoSidedCount
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · rw [Set.Finite.toFinset_subset_toFinset]
    intro ρ hρ
    exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.trans hst⟩
  · intro _ _ _; positivity

/-- PROVED. P0014 page 38, the pointwise form of the Stieltjes summation after display 4.28:
at a height s, the sum over the zeros above T of the multiplicity times g of s cut to the
zeros of height at most s is g of s times N of s minus N of T above T, and zero below. -/
theorem tail_sum_indicator {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ)
    (g : ℝ → ℝ) (s : ℝ) :
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Set.Ici |ρ.val.im|).indicator g s) =
      (Set.Ioi T).indicator
        (fun s => g s * (twoSidedCount χ s - twoSidedCount χ T)) s := by
  classical
  set A := (ZeroCount1623.stripZeros_finite χ s).toFinset with hA
  set B := (ZeroCount1623.stripZeros_finite χ T).toFinset with hB
  have hmemA : ∀ z : ℂ, z ∈ A ↔ DirichletCharacter.LFunction χ z = 0 ∧
      0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ s := fun z =>
    (ZeroCount1623.stripZeros_finite χ s).mem_toFinset
  have hmemB : ∀ z : ℂ, z ∈ B ↔ DirichletCharacter.LFunction χ z = 0 ∧
      0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ T := fun z =>
    (ZeroCount1623.stripZeros_finite χ T).mem_toFinset
  let P : Set ℂ := {z : ℂ | DirichletCharacter.LFunction χ z = 0 ∧
      0 < z.re ∧ z.re < 1 ∧ T < |z.im|}
  let φ : ℂ → ℝ := fun z => (ZeroCount1623.mult χ z : ℝ) * (Set.Ici |z.im|).indicator g s
  have h1 : (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) *
        (Set.Ici |ρ.val.im|).indicator g s) = ∑' z, P.indicator φ z :=
    tsum_subtype P φ
  have hsupp : ∀ z ∉ A \ B, P.indicator φ z = 0 := by
    intro z hz
    by_cases hP : z ∈ P
    · rw [Set.indicator_of_mem hP]
      have hzs : ¬ |z.im| ≤ s := by
        intro hle
        apply hz
        rw [Finset.mem_sdiff]
        refine ⟨(hmemA z).2 ⟨hP.1, hP.2.1, hP.2.2.1, hle⟩, ?_⟩
        intro hb
        exact absurd ((hmemB z).1 hb).2.2.2 (not_le.mpr hP.2.2.2)
      have : s ∉ Set.Ici |z.im| := hzs
      simp only [φ, Set.indicator_of_notMem this, mul_zero]
    · exact Set.indicator_of_notMem hP _
  have hval : ∀ z ∈ A \ B, P.indicator φ z = (ZeroCount1623.mult χ z : ℝ) * g s := by
    intro z hz
    obtain ⟨hzA, hzB⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨a1, a2, a3, a4⟩ := (hmemA z).1 hzA
    have hP : z ∈ P := by
      refine ⟨a1, a2, a3, ?_⟩
      by_contra hcon
      exact hzB ((hmemB z).2 ⟨a1, a2, a3, not_lt.mp hcon⟩)
    rw [Set.indicator_of_mem hP]
    have : s ∈ Set.Ici |z.im| := a4
    simp only [φ, Set.indicator_of_mem this]
  rw [h1, tsum_eq_sum hsupp, Finset.sum_congr rfl hval, ← Finset.sum_mul]
  by_cases hs : T < s
  · have hBA : B ⊆ A := by
      intro z hz
      obtain ⟨b1, b2, b3, b4⟩ := (hmemB z).1 hz
      exact (hmemA z).2 ⟨b1, b2, b3, b4.trans hs.le⟩
    have hsd := Finset.sum_sdiff hBA (f := fun z => (ZeroCount1623.mult χ z : ℝ))
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hs)]
    simp only [twoSidedCount]
    rw [← hA, ← hB, ← hsd]
    ring
  · have hAB : A \ B = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      intro z hz
      obtain ⟨a1, a2, a3, a4⟩ := (hmemA z).1 hz
      exact (hmemB z).2 ⟨a1, a2, a3, a4.trans (not_lt.mp hs)⟩
    rw [hAB, Finset.sum_empty, zero_mul, Set.indicator_of_notMem (by simpa using hs)]

/-- PROVED. P0014 page 38, the Stieltjes summation after display 4.28, for the majorant f of
display 4.34 written as `tailEnv` and minus its derivative as `tailEnvDeriv`: the weighted sum
over the zeros above T is at most the integral above T of minus f prime times N of t minus
N of T. With a summable left side this is an equality. -/
theorem layer_cake_env {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ : ℝ) {T : ℝ}
    (hT : 0 ≤ T) :
    (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im|) ≤
      ∫ t in Set.Ioi T, tailEnvDeriv δ t * (twoSidedCount χ t - twoSidedCount χ T) := by
  classical
  by_cases hsum : Summable (fun ρ : TailIdx χ T =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im|)
  · have : Countable (TailIdx χ T) := tailIdx_countable χ T
    let F : TailIdx χ T → ℝ → ℝ := fun ρ s =>
      (ZeroCount1623.mult χ ρ.val : ℝ) * (Set.Ici |ρ.val.im|).indicator (tailEnvDeriv δ) s
    have hnn : ∀ ρ s, 0 ≤ F ρ s := by
      intro ρ s
      apply mul_nonneg (Nat.cast_nonneg _)
      apply Set.indicator_nonneg
      intro x hx
      exact tailEnvDeriv_nonneg δ ((abs_nonneg _).trans hx)
    have hint : ∀ ρ, Integrable (F ρ) volume := by
      intro ρ
      have h1 : IntegrableOn (tailEnvDeriv δ) (Set.Ici |ρ.val.im|) volume :=
        (integrableOn_Ici_iff_integrableOn_Ioi).mpr (tailEnv_eq_integral δ (abs_nonneg _)).1
      exact (h1.integrable_indicator measurableSet_Ici).const_mul _
    have hval : ∀ ρ : TailIdx χ T, ∫ s, F ρ s =
        (ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im| := by
      intro ρ
      simp only [F]
      rw [integral_const_mul, integral_indicator measurableSet_Ici,
        integral_Ici_eq_integral_Ioi, ← (tailEnv_eq_integral δ (abs_nonneg _)).2]
    have hsumm : Summable (fun ρ : TailIdx χ T => ∫ s, ‖F ρ s‖) := by
      have e : (fun ρ : TailIdx χ T => ∫ s, ‖F ρ s‖) = fun ρ =>
          (ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im| := by
        funext ρ
        rw [← hval ρ]
        exact integral_congr_ae (Filter.Eventually.of_forall
          (fun s => Real.norm_of_nonneg (hnn ρ s)))
      rw [e]; exact hsum
    have key := integral_tsum_of_summable_integral_norm (F := F) hint hsumm
    apply le_of_eq
    calc (∑' ρ : TailIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * tailEnv δ |ρ.val.im|)
        = ∑' ρ : TailIdx χ T, ∫ s, F ρ s := tsum_congr (fun ρ => (hval ρ).symm)
      _ = ∫ s, ∑' ρ, F ρ s := key
      _ = ∫ s, (Set.Ioi T).indicator
            (fun s => tailEnvDeriv δ s * (twoSidedCount χ s - twoSidedCount χ T)) s := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall (fun s => tail_sum_indicator χ T (tailEnvDeriv δ) s)
      _ = ∫ t in Set.Ioi T, tailEnvDeriv δ t * (twoSidedCount χ t - twoSidedCount χ T) :=
          integral_indicator measurableSet_Ioi
  · rw [tsum_eq_zero_of_not_summable hsum]
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (tailEnvDeriv_nonneg δ (hT.trans (Set.mem_Ioi.mp ht).le))
      (sub_nonneg.2 (twoSidedCount_mono χ (Set.mem_Ioi.mp ht).le))

/-- PROVED twin of the LEAF `DQTailLayerCake.envelope_sum_le_layer_cake`. P0014 page 38, the
Stieltjes summation after display 4.28, as used on page 41 for display 4.35, without pairing.
For the decreasing envelope f with minus f prime written out, the weighted sum over zeros
above T is at most the integral over t above T of minus f prime of t times N of t minus
N of T. Unconditional. -/
theorem envelope_sum_le_layer_cake_proved
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ≤
      ∫ t in Set.Ioi T,
        (0.1598 * exp (-0.1598 * t) +
          if δ = 0 then 0 else
            0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2)) *
        ((∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ t).toFinset,
            (ZeroCount1623.mult χ ρ : ℝ)) -
          ∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ T).toFinset,
            (ZeroCount1623.mult χ ρ : ℝ)) := by
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have h := layer_cake_env χ δ (by linarith : (0 : ℝ) ≤ T)
  refine le_of_le_of_eq h ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [tailEnvDeriv, twoSidedCount]
  split_ifs
  · rfl
  · norm_num

example : type_of% @envelope_sum_le_layer_cake_proved =
    type_of% @DQTailLayerCake.envelope_sum_le_layer_cake := rfl

/-- PROVED twin of `DQTailCountSplit.envelope_sum_le_stieltjes_count`, CONDITIONAL ON hB, the
book zero count of display 4.26 on page 38, and on nothing else: the layer cake leaf and the
two branch leaves under the original are replaced by their proved twins. P0014 page 41,
display 4.35, Stieltjes summation after display 4.28 on page 38 with no pairing, then the two
sided count of `MainTail123.zero_count_two_sided_of_book`. -/
theorem envelope_sum_le_stieltjes_count_proved (hB : MainHyps123.BookZeroCount)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|},
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (exp (-0.1598 * |ρ.val.im|) +
            if δ = 0 then 0 else exp (-0.1065 * (|ρ.val.im| / (π * |δ|)) ^ 2))) ≤
      ∫ t in Set.Ioi T,
        (0.1598 * exp (-0.1598 * t) +
          if δ = 0 then 0 else
            0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2)) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T) := by
  classical
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT1 : (1 : ℝ) ≤ T := by linarith
  refine (envelope_sum_le_layer_cake_proved q χ δ T hT).trans ?_
  have hA : ∀ t ∈ Set.Ioi T, 0 ≤ (0.1598 * exp (-0.1598 * t) +
      if δ = 0 then 0 else
        0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2)) := by
    intro t ht
    have ht0 : 0 < t := by have := Set.mem_Ioi.mp ht; linarith
    split_ifs
    · positivity
    · positivity
  have hint : MeasureTheory.IntegrableOn (fun t => (0.1598 * exp (-0.1598 * t) +
          if δ = 0 then 0 else
            0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2)) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) (Set.Ioi T) := by
    obtain ⟨hiE, -⟩ := DQTailIBPProved1129.exp_branch_ibp_proved q T hT100
    by_cases hδ : δ = 0
    · simpa only [hδ, ite_true, add_zero] using hiE
    · obtain ⟨hiG, -⟩ := DQTailIBPProved1129.gaussian_branch_ibp_proved q δ T hδ hT
      simp only [hδ, ite_false, add_mul]
      exact hiE.add hiG
  refine MeasureTheory.integral_mono_of_nonneg ?_ hint ?_
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg (hA t ht) (sub_nonneg.2 (twoSidedCount_mono χ (Set.mem_Ioi.mp ht).le))
  · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_)
    apply mul_le_mul_of_nonneg_left _ (hA t ht)
    have h1 := abs_le.mp (MainTail123.zero_count_two_sided_of_book hB χ hχ
      (hT1.trans (Set.mem_Ioi.mp ht).le))
    have h2 := abs_le.mp (MainTail123.zero_count_two_sided_of_book hB χ hχ hT1)
    linarith [h1.2, h2.1]

example : type_of% @envelope_sum_le_stieltjes_count_proved =
    type_of% @DQTailCountSplit.envelope_sum_le_stieltjes_count := rfl

end LeanLab.HelfgottMajor.DQTailLayerCakeProved1129

#print axioms LeanLab.HelfgottMajor.DQTailLayerCakeProved1129.tailIdx_countable
#print axioms LeanLab.HelfgottMajor.DQTailLayerCakeProved1129.twoSidedCount_mono
#print axioms LeanLab.HelfgottMajor.DQTailLayerCakeProved1129.tail_sum_indicator
#print axioms LeanLab.HelfgottMajor.DQTailLayerCakeProved1129.layer_cake_env
#print axioms LeanLab.HelfgottMajor.DQTailLayerCakeProved1129.envelope_sum_le_layer_cake_proved
#print axioms LeanLab.HelfgottMajor.DQTailLayerCakeProved1129.envelope_sum_le_stieltjes_count_proved
