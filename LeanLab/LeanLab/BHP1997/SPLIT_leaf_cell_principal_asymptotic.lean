/-
Split of the open leaf `leaf_cell_principal_asymptotic` of the target file into two
one-sided leaf estimates: the upper envelope and the lower envelope of the principal
window average of one affine prime cell. The two leaves are strictly weaker than the
two-sided absolute value estimate, and their conjunction gives the sealed statement.
The assembly `leaf_cell_principal_asymptotic_split` has the exact statement of the
target and uses no sorry.
-/
import LeanLab.BHP1997.P02PrimeCellTask915

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators

/-- LEAF: upper envelope of the principal prime cell window asymptotic. For every positive A
and all sufficiently large x, the window average of the affine prime cell count exceeds the
section mass divided by log x by at most C times log x to the minus A. This is the upper
half of the two-sided estimate, coming from the prime sum to integral comparison on the left
section and the Buchstab integral calculation for the selected cell. -/
theorem leaf_cell_principal_upper (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: lower envelope of the principal prime cell window asymptotic. For every positive A
and all sufficiently large x, the window average of the affine prime cell count falls below
the section mass divided by log x by at most C times log x to the minus A. This is the lower
half of the two-sided estimate, matching the left section integral from below. -/
theorem leaf_cell_principal_lower (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      cellMass r δ rows / Real.log x -
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x ≤ C * Real.log x ^ (-A) := by
  sorry

/-- A two-sided absolute value bound from one upper and one lower one-sided bound. -/
private theorem split_abs_le_of_two_sides {a b p Cu Cl : ℝ} (hp : 0 ≤ p)
    (hup : a - b ≤ Cu * p) (hlo : b - a ≤ Cl * p) :
    |a - b| ≤ max Cu Cl * p := by
  have h1 : a - b ≤ max Cu Cl * p :=
    hup.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  have h2 : -(max Cu Cl * p) ≤ a - b := by
    have h := mul_le_mul_of_nonneg_right (le_max_right Cu Cl) hp
    linarith
  exact abs_le.mpr ⟨h2, h1⟩

/-- The two one-sided envelope leaves give the principal cell reference asymptotic with
the sealed statement unchanged. -/
theorem leaf_cell_principal_asymptotic_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x -
        cellMass r δ rows / Real.log x| ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cu, Xu, hu⟩ := leaf_cell_principal_upper r hδ rows A hA
  obtain ⟨Cl, Xl, hl⟩ := leaf_cell_principal_lower r hδ rows A hA
  refine ⟨max Cu Cl, max (max Xu Xl) 1, ?_⟩
  intro x hx
  have hxXu : Xu ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxXl : Xl ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hp : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  exact split_abs_le_of_two_sides hp (hu x hxXu) (hl x hxXl)

end LeanLab.BHP1997.P02Buchstab.Task915
