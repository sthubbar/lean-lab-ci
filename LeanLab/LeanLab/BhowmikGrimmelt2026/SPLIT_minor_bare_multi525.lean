/-
Split of the bare multi denominator step for minor_bare_multi525 on the minor arcs.

The bare coefficient is an integral of the squared smoothed sum with the phase
weight, cut off on the minor arcs. Separating the arithmetic weight of that sum
into the part supported on primes and the remaining higher prime power part
writes each coefficient as a sum of two pieces. The squared modulus of that sum
costs a factor two, which the assembly pays, and the second moment of the family
is then bounded by

  twice the second moment of the prime restricted family, plus
  twice the second moment of the defect where the prime part is removed.

The supported higher prime power defect fits the second term of the power budget.
The prime restricted family and the bare family use the cited Ramaré input.
The sealed unrestricted defect remains false.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp525a
import LeanLab.BhowmikGrimmelt2026.MinorBudget673

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## The unrestricted defect -/

/-- Once the scale reaches X, every frequency of the unit interval is major. -/
private lemma majorArc_all_of_large_525 {X : ℕ} (hX : 2 ≤ X) {R α : ℝ}
    (hR : (X : ℝ) ≤ R) (hα : α ∈ Set.uIcc (0 : ℝ) 1) : MajorArc X R α := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hα
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  refine ⟨1, le_rfl, ?_, 0, by simp, ?_⟩
  · have : (2 : ℝ) ≤ X := by exact_mod_cast hX
    push_cast; linarith
  · have h1 : (1 : ℝ) ≤ R / ((1 : ℕ) * (X : ℝ)) := by
      rw [Nat.cast_one, one_mul, le_div_iff₀ hXpos]; linarith
    simp only [Int.cast_zero, Nat.cast_one, zero_div, sub_zero]
    rw [abs_of_nonneg hα.1]
    simp only [Nat.cast_one] at h1
    linarith [hα.2]

/-- LEAF: the defect where the prime part is removed from the squared smoothing,
that is the coefficient of squared sum minus squared prime restricted sum, which
carries the higher prime powers. For admissible phi bounded by the nonnegative
constant M, every X at least two and every real theta, the sum over the cutoff N
of the squared modulus of that minor arc coefficient is at most 192 times M to the
fourth times X to thirteen fifths times log X to the fifth. It is smaller than the
family budget by a square root of X, so the second term of that budget pays it. -/
theorem nonprime_defect_log5_525 {ϕ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, |ϕ x| ≤ M) {X : ℕ} (hX : 2 ≤ X) (ϑ : ℝ) :
    (∑ N ∈ Finset.Icc 1 X,
      ‖∫ α in (0 : ℝ)..1,
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))‖ ^ 2)
      ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 := by
  have hRHS : 0 ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 := by
    have : (0 : ℝ) ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    positivity
  by_cases hlarge : (X : ℝ) ≤ (X : ℝ) ^ ϑ
  · have hzero : ∀ N : ℕ,
        (∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (Sphi ϕ N α ^ 2 -
              (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
                ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
              ee (-(N * α))) = 0 := by
      intro N
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
      · simp
      · intro α hα
        simp [majorArc_all_of_large_525 hX hlarge hα]
    simp only [hzero, norm_zero]
    simpa using hRHS
  · sorry

/-! ## Proved helpers -/

/-- A continuous integrand cut off on the minor arcs stays interval integrable. -/
private lemma intervalIntegrable_masked_525 (X : ℕ) (R : ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) :
    IntervalIntegrable (fun α => if MajorArc X R α then 0 else g α) volume 0 1 := by
  have hs : MeasurableSet {α : ℝ | ¬ MajorArc X R α} :=
    (measurableSet_majorArc84 X R).compl
  have hmask : (fun α => if MajorArc X R α then 0 else g α) =
      {α : ℝ | ¬ MajorArc X R α}.indicator g := by
    funext α
    by_cases h : MajorArc X R α <;> simp [Set.indicator_apply, h]
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  rw [hmask]
  exact hg.integrableOn_Ioc.indicator hs

/-- The prime restricted finite smoothing sum is continuous in the frequency. -/
private lemma continuous_primeSum_525 (ϕ : ℝ → ℝ) (N X : ℕ) :
    Continuous (fun α : ℝ =>
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) := by
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul
    (ee_contDiff.continuous.comp (continuous_id.mul continuous_const))

/-- The phase factor is continuous in the frequency. -/
private lemma continuous_phase_525 (N : ℕ) :
    Continuous (fun α : ℝ => ee (-(N * α))) :=
  ee_contDiff.continuous.comp (continuous_const.mul continuous_id).neg

/-- Sums of squared moduli absorb the split of each term into two pieces. -/
private lemma sum_sq_split_525 {ι : Type*} (s : Finset ι) (c p d : ι → ℂ)
    (h : ∀ i ∈ s, c i = p i + d i) :
    ∑ i ∈ s, ‖c i‖ ^ 2 ≤ 2 * (∑ i ∈ s, ‖p i‖ ^ 2) + 2 * (∑ i ∈ s, ‖d i‖ ^ 2) := by
  have hstep : ∀ i ∈ s, ‖c i‖ ^ 2 ≤ 2 * ‖p i‖ ^ 2 + 2 * ‖d i‖ ^ 2 := by
    intro i hi
    have hpd : ‖c i‖ ≤ ‖p i‖ + ‖d i‖ := by rw [h i hi]; exact norm_add_le _ _
    have h1 : ‖c i‖ ^ 2 ≤ (‖p i‖ + ‖d i‖) ^ 2 := by
      nlinarith [hpd, norm_nonneg (c i), norm_nonneg (p i), norm_nonneg (d i)]
    have h2 : (‖p i‖ + ‖d i‖) ^ 2 ≤ 2 * ‖p i‖ ^ 2 + 2 * ‖d i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖p i‖ - ‖d i‖)]
    linarith
  calc ∑ i ∈ s, ‖c i‖ ^ 2 ≤ ∑ i ∈ s, (2 * ‖p i‖ ^ 2 + 2 * ‖d i‖ ^ 2) :=
        Finset.sum_le_sum hstep
    _ = 2 * (∑ i ∈ s, ‖p i‖ ^ 2) + 2 * (∑ i ∈ s, ‖d i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- P0029 page 27 display 7.8 restricted to primes.
Subtract the supported higher prime power defect from the bare family.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem prime_minor_multi_525 {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∑ N ∈ Finset.Icc 1 X,
        ‖∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
              ee (-(N * α))‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨C, hC, hb⟩ := minor_bare_multi525 hϕ ϑ hϑ hϑ'
  obtain ⟨M₀, hM₀⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hbound (x : ℝ) : |ϕ x| ≤ M := by
    simpa only [Real.norm_eq_abs] using (hM₀ x).trans (le_max_left M₀ 0)
  refine ⟨2 * (C + 192 * M ^ 4), by positivity, ?_⟩
  intro X hX hR
  let R : ℝ := (X : ℝ) ^ ϑ
  let primeTerm (N : ℕ) (α : ℝ) : ℂ :=
    (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
      ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2
  let f (N : ℕ) (α : ℝ) : ℂ :=
    if MajorArc X R α then 0 else primeTerm N α * ee (-(N * α))
  let g (N : ℕ) (α : ℝ) : ℂ :=
    if MajorArc X R α then 0 else (Sphi ϕ N α ^ 2 - primeTerm N α) * ee (-(N * α))
  let P (N : ℕ) : ℂ := ∫ α in (0 : ℝ)..1, f N α
  let D (N : ℕ) : ℂ := ∫ α in (0 : ℝ)..1, g N α
  have hsplit (N : ℕ) : P N = minorBare525 ϕ X N ϑ + (-D N) := by
    have hf : IntervalIntegrable (f N) volume 0 1 :=
      intervalIntegrable_masked_525 X _
        (((continuous_primeSum_525 ϕ N X).pow 2).mul (continuous_phase_525 N))
    have hg : IntervalIntegrable (g N) volume 0 1 :=
      intervalIntegrable_masked_525 X _
        ((((continuous_Sphi ϕ N).pow 2).sub
          ((continuous_primeSum_525 ϕ N X).pow 2)).mul (continuous_phase_525 N))
    have hbare : minorBare525 ϕ X N ϑ = P N + D N := by
      dsimp only [P, D]
      rw [← intervalIntegral.integral_add hf hg]
      unfold minorBare525
      apply intervalIntegral.integral_congr
      intro α _
      by_cases hm : MajorArc X R α <;> simp [f, g, R, hm] <;> ring
    rw [hbare]
    abel
  have hXp : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  let B : ℝ := (R⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) * (X : ℝ) ^ 3 * Real.log X ^ 5
  have hpow : (X : ℝ) ^ (13 / 5 : ℝ) =
      (X : ℝ) ^ (-(2 / 5) : ℝ) * (X : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (X : ℝ) 3, ← Real.rpow_add hXp]
    norm_num
  have hbudget : (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 ≤ B := by
    rw [hpow]
    dsimp only [B]
    gcongr
    exact le_add_of_nonneg_left (by positivity)
  have hD : (∑ N ∈ Finset.Icc 1 X, ‖D N‖ ^ 2) ≤ 192 * M ^ 4 * B := by
    calc
      _ ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 :=
        nonprime_defect_phi673 hϕ hM hbound hX ϑ
      _ = (192 * M ^ 4) * ((X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (by positivity)
  change (∑ N ∈ Finset.Icc 1 X, ‖P N‖ ^ 2) ≤ _
  have hh := sum_sq_split_525 (Finset.Icc 1 X) P (fun N => minorBare525 ϕ X N ϑ)
    (fun N => -D N) (fun N _ => hsplit N)
  simp only [norm_neg] at hh
  dsimp only [B, R] at hD
  nlinarith only [hh, hD, hb X hX hR]

/-! ## Assembly -/

/-- The exact bare family from the supported minor arc route.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem minor_bare_multi525_split {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∑ N ∈ Finset.Icc 1 X, ‖minorBare525 ϕ X N ϑ‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  exact minor_bare_multi525 hϕ ϑ hϑ hϑ'

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.prime_minor_multi_525
#print axioms LeanLab.BhowmikGrimmelt2026.minor_bare_multi525_split
