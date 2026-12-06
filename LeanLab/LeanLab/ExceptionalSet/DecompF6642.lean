import LeanLab.ExceptionalSet.Feed1122p4_S133_completion_lj0
import LeanLab.ExceptionalSet.TwistedPhase745

/-!
Split of the linearly twisted upper-half-block estimate.

The argument has two elementary steps after the established Karacuba estimate.  First, a
positive frequency is covered by the upper-half-block bound.  Second, a negative frequency is
reduced to a positive frequency by simultaneously changing the signs of the frequency and the
linear twist.  Complex conjugation preserves the norm of the finite sum.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553a

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF. Positive-frequency step of the twisted upper-half-block estimate.  Under the same
range of the two frequency exponents, there are positive saving and nonnegative error
constants for every natural size at least one and every nonnegative frequency in the stated
range.  The arbitrary linear twist is retained. -/
theorem leaf_positive_frequency_estimate6642 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (c C' : ℝ) (hc : 0 < c) (hc1 : c < 1) (hC' : 0 < C') (hC'γ : C' < γ - 1) :
    ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ, 0 ≤ α →
      F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' → ∀ β : ℝ,
        ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
          A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  obtain ⟨κ', A, hκ', hA, hbound⟩ :=
    TwistedPhase745.twisted_half_block γ h1 h2 c C' hc hc1 hC' hC'γ
  refine ⟨κ', A, hκ', hA, ?_⟩
  intro N hN α hα hlo hhi β
  exact hbound N hN α hlo hhi β

/-- LEAF. Sign-reflection step of the twisted upper-half-block estimate.  Simultaneously
negating the main frequency and the linear twist conjugates the finite exponential sum, so
its complex norm is unchanged. -/
theorem leaf_sign_reflection6642 (γ : ℝ) (N : ℕ) (α β : ℝ) :
    ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ =
      ‖∑ n ∈ Finset.Ioc (N / 2) N, eC ((-α) * F γ n + (-β) * n)‖ := by
  have heq : (∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)) =
      (starRingEnd ℂ) (∑ n ∈ Finset.Ioc (N / 2) N, eC ((-α) * F γ n + (-β) * n)) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro n _
    rw [← eC_neg]
    congr 1
    ring
  rw [heq, Complex.norm_conj]

/-- Assembly of the positive-frequency estimate and the sign-reflection identity.  The
negative-frequency case uses the positive-frequency leaf at the negated frequency and negated
linear twist. -/
theorem leaf_theorem2_twisted_S133lj0_F6642 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' → ∀ β : ℝ,
          ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  intro c C' hc hc1 hC' hC'γ
  obtain ⟨κ', A, hκ', hA, hpositive⟩ :=
    leaf_positive_frequency_estimate6642 γ h1 h2 c C' hc hc1 hC' hC'γ
  refine ⟨κ', A, hκ', hA, ?_⟩
  intro N hN α hlo hhi β
  by_cases hα : 0 ≤ α
  · exact hpositive N hN α hα hlo hhi β
  · have hneg : α < 0 := lt_of_not_ge hα
    have habs : |α| = -α := abs_of_neg hneg
    have hlo' : F γ N ^ (-c) ≤ |-α| := by simpa [habs] using hlo
    have hhi' : |-α| ≤ F γ N ^ C' := by simpa [habs] using hhi
    rw [leaf_sign_reflection6642 γ N α β]
    exact hpositive N hN (-α) (by linarith) hlo' hhi' (-β)

#print axioms leaf_positive_frequency_estimate6642
#print axioms leaf_sign_reflection6642
#print axioms leaf_theorem2_twisted_S133lj0_F6642

end LeanLab.ExceptionalSet.Decomp553a
