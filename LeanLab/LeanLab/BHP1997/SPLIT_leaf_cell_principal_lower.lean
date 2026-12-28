/-
Split of the open lower-envelope leaf `leaf_cell_principal_lower` of
`LeanLab.BHP1997.SPLIT_leaf_cell_principal_asymptotic` into two one-prime and
multi-prime lower estimates, banded by the minimum exponent sum, together with
two elementary zero-dimensional and zero-mass facts. The assembly
`leaf_cell_principal_lower_split` has the sealed statement unchanged and uses
no sorry beyond the five leaves.
-/
import LeanLab.BHP1997.SPLIT_leaf_cell_principal_asymptotic

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter MeasureTheory
open Decomp312c
open scoped BigOperators

/-- LEAF: zero-dimensional cell count identity. For dimension zero the only
divisor tuple is the empty tuple with product one, so the cell count vanishes
at every index other than one. -/
theorem leaf_cell_principal_lower_zero_dim_count
    {δ : ℝ} (rows : List ((Fin 0 → ℝ) × ℝ × Bool)) (x : ℝ)
    {k : ℕ} (hk : k ≠ 1) :
    primeCellCount 0 δ rows x k = 0 := by
  sorry

/-- LEAF: zero-mass identity in the exponent-sum overflow regime. When the sum
of the minimum exponents is at least one, the left-section simplex has no
point, so the cell mass is zero. -/
theorem leaf_cell_principal_lower_mass_zero
    (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprod : 1 ≤ (r : ℝ) * δ) :
    cellMass r δ rows = 0 := by
  sorry

/-- LEAF: one-prime lower envelope estimate. For one prime coordinate the
window average of the affine cell count is at least the left-section mass
divided by log x, up to a constant times any negative power of log x. -/
theorem leaf_cell_principal_lower_dim_one
    {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin 1 → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      cellMass 1 δ rows / Real.log x -
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount 1 δ rows x k) / referenceWidth x ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: multi-prime lower envelope estimate with small exponent sum. For at
least two prime coordinates whose minimum exponent sum is at most one half,
the window average of the affine cell count is at least the left-section mass
divided by log x, up to a constant times any negative power of log x. -/
theorem leaf_cell_principal_lower_dim_ge_two_small_exponent
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hprod : (r : ℝ) * δ ≤ 1 / 2) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      cellMass r δ rows / Real.log x -
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x ≤ C * Real.log x ^ (-A) := by
  sorry

/-- LEAF: multi-prime lower envelope estimate with large exponent sum. For at
least two prime coordinates whose minimum exponent sum lies strictly between
one half and one, the window average of the affine cell count is at least the
left-section mass divided by log x, up to a constant times any negative power
of log x. -/
theorem leaf_cell_principal_lower_dim_ge_two_large_exponent
    (r : ℕ) (hr : 2 ≤ r) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool))
    (hlo : 1 / 2 < (r : ℝ) * δ) (hhi : (r : ℝ) * δ < 1) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      cellMass r δ rows / Real.log x -
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x ≤ C * Real.log x ^ (-A) := by
  sorry

private theorem window_sum_nonneg_lower (r : ℕ) (δ x : ℝ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    0 ≤ ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      primeCellCount r δ rows x k := by
  apply Finset.sum_nonneg
  intro k hk
  unfold primeCellCount
  positivity

/-- The dimension leaves and the elementary zero cases assemble the sealed
lower envelope statement unchanged. -/
theorem leaf_cell_principal_lower_split (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (rows : List ((Fin r → ℝ) × ℝ × Bool)) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
      cellMass r δ rows / Real.log x -
        (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x ≤ C * Real.log x ^ (-A) := by
  intro A hA
  by_cases hr0 : r = 0
  · subst r
    refine ⟨0, 4, ?_⟩
    intro x hx
    have hx3 : 3 ≤ x := by linarith
    have hx0 : 0 < x := by linarith
    have hwidth := referenceWidth_lt_half_x hx3
    have hxhalf : (2 : ℝ) ≤ x / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hdiff : 0 < x / 2 - referenceWidth x := by linarith
    have hlin : x - referenceWidth x = x / 2 + (x / 2 - referenceWidth x) := by ring
    have hfloor : 2 ≤ ⌊x - referenceWidth x⌋₊ := by
      apply Nat.le_floor
      rw [hlin]
      linarith
    have hsum0 : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        primeCellCount 0 δ rows x k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkI := Finset.mem_Ioc.mp hk
      have hk1 : k ≠ 1 := by omega
      exact leaf_cell_principal_lower_zero_dim_count rows x hk1
    have hmass0 : cellMass 0 δ rows = 0 := by simp [cellMass]
    rw [hmass0, hsum0]
    simp
  · by_cases hge : 1 ≤ (r : ℝ) * δ
    · have hmass0 := leaf_cell_principal_lower_mass_zero r hδ rows hge
      refine ⟨1, 3, ?_⟩
      intro x hx
      have hx1 : 1 ≤ x := by linarith
      have hx0 : 0 < x := by linarith
      have hWpos : 0 < referenceWidth x := referenceWidth_pos hx0
      have hsum := window_sum_nonneg_lower r δ x rows
      have hdiv : 0 ≤ (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          primeCellCount r δ rows x k) / referenceWidth x :=
        div_nonneg hsum hWpos.le
      have hL : 0 ≤ Real.log x := Real.log_nonneg hx1
      have hpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL _
      rw [hmass0, zero_div, zero_sub]
      nlinarith
    · have hlt : (r : ℝ) * δ < 1 := lt_of_not_ge hge
      by_cases hr2 : 2 ≤ r
      · by_cases hsmall : (r : ℝ) * δ ≤ 1 / 2
        · exact leaf_cell_principal_lower_dim_ge_two_small_exponent r hr2 hδ rows hsmall A hA
        · have hlarge : 1 / 2 < (r : ℝ) * δ := lt_of_not_ge hsmall
          exact leaf_cell_principal_lower_dim_ge_two_large_exponent r hr2 hδ rows hlarge hlt A hA
      · have hr1 : r = 1 := by omega
        subst r
        exact leaf_cell_principal_lower_dim_one hδ rows A hA

end LeanLab.BHP1997.P02Buchstab.Task915
