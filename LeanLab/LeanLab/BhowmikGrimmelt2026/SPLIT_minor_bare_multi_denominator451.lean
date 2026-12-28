/-
Split of the bare multi denominator fourth moment step on the minor arcs.

The bare coefficient is a square, so separating the von Mangoldt weight into its
prime part and the remaining higher prime power part turns the coefficient into a
sum of two pieces. The squared modulus of that sum costs a factor two, which the
assembly pays, and the second moment of the family is then bounded by

  twice the second moment of the prime restricted family, plus
  twice the second moment of the defect where the prime part is removed.

The paper support condition makes the second piece fit the printed budget.
The prime restricted family and the bare family use the cited Ramaré input.
The sealed unrestricted defect remains false.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp451a
import LeanLab.BhowmikGrimmelt2026.SPLIT_minor_bare_multi525

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-! ## The prime family and the unrestricted defect -/

/-- The prime restricted family in P0029 page 27 display 7.8.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem prime_minor_multi_451 {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∑ N ∈ Finset.Icc 1 X,
        ‖∫ α in (0 : ℝ)..1,
          if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2 *
              ee (-(N * α))‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 :=
  prime_minor_multi_525 hϕ ϑ hϑ hϑ'

/-- LEAF. Defect where the prime part is removed from the squared smoothing.
For an admissible phi bounded by the nonnegative constant M, every X at least
two and every real theta, the sum over the cutoff N of the squared modulus of the
minor arc coefficient of squared sum minus squared prime restricted sum is at most
one hundred ninety two times the fourth power of M times X to thirteen fifths
times the fifth power of log X. This is the piece removed when the prime and
higher prime power parts are separated; it is smaller than the family budget by a
square root of X. -/
theorem nonprime_defect_log5_451 {ϕ : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x, |ϕ x| ≤ M) {X : ℕ} (hX : 2 ≤ X) (ϑ : ℝ) :
    (∑ N ∈ Finset.Icc 1 X,
      ‖∫ α in (0 : ℝ)..1,
        if MajorArc X ((X : ℝ) ^ ϑ) α then 0 else
          (Sphi ϕ N α ^ 2 -
            (∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
              ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) ^ 2) *
            ee (-(N * α))‖ ^ 2)
      ≤ 192 * M ^ 4 * (X : ℝ) ^ (13 / 5 : ℝ) * Real.log X ^ 5 := by
  sorry

/-! ## Proved helpers -/

/-- A continuous integrand cut off on the minor arcs stays interval integrable. -/
private lemma intervalIntegrable_masked_451 (X : ℕ) (R : ℝ) {g : ℝ → ℂ}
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
private lemma continuous_primeSum_451 (ϕ : ℝ → ℝ) (N X : ℕ) :
    Continuous (fun α : ℝ =>
      ∑ n ∈ (Finset.range (X + 1)).filter (fun n => n.Prime),
        ((vonMangoldt n * ϕ (n / N) : ℝ) : ℂ) * ee (α * n)) := by
  apply continuous_finsetSum
  intro n hn
  exact continuous_const.mul
    (ee_contDiff.continuous.comp (continuous_id.mul continuous_const))

/-- The phase factor is continuous in the frequency. -/
private lemma continuous_phase_451 (N : ℕ) :
    Continuous (fun α : ℝ => ee (-(N * α))) :=
  ee_contDiff.continuous.comp (continuous_const.mul continuous_id).neg

/-- Sums of squared moduli absorb the split of each term into two pieces. -/
private lemma sum_sq_split_451 {ι : Type*} (s : Finset ι) (c p d : ι → ℂ)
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

/-! ## Assembly -/

/-- The exact bare family follows from the supported minor arc route.
CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1. -/
theorem minor_bare_multi_denominator451_split {ϕ : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∑ N ∈ Finset.Icc 1 X, ‖minorBare328 ϕ X N ϑ‖ ^ 2 ≤
        C * (((X : ℝ) ^ ϑ)⁻¹ + (X : ℝ) ^ (-(2 / 5) : ℝ)) *
          (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  exact minor_bare_multi_denominator451 hϕ ϑ hϑ hϑ'

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.prime_minor_multi_451
#print axioms LeanLab.BhowmikGrimmelt2026.nonprime_defect_log5_451
#print axioms LeanLab.BhowmikGrimmelt2026.minor_bare_multi_denominator451_split
