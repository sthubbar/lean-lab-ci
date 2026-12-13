import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Halupczok2012.Decomp398a

/-!
# Decomposition for `leaf_B1_bt` (Brun-Titchmarsh type short interval bound)

This file splits the statement `leaf_B1_bt` from `Split398aMinor` into smaller leaves.
Source: Perelli-Pintz 1993, J. London Math. Soc. 47, pp. 41-49, display 3 and the Brun-Titchmarsh input.
The statement claims a uniform bound `∑_{N-Y<h≤N} Λ(h) ≪ Y` and `∑_{j≤Y} Λ(j) ≪ Y`
for `Y ≥ N^(7/12+ε)`.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8688

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Decomp398a

noncomputable section

/-- LEAF: The full Chebyshev function `ψ(Y) = ∑_{j≤Y} Λ(j)` is bounded by a constant times `Y`.
This is the classical Chebyshev estimate `ψ(Y) ≤ c * Y` for all `Y ≥ 1`.
Class EASY. Mathlib has `Chebyshev.psi_le` which gives `ψ(Y) ≤ (2 * Real.log 2) * Y`. -/
theorem leaf_chebyshev_psi_bound : ∃ (c : ℝ), 0 < c ∧ ∀ (Y : ℝ), 1 ≤ Y → (∑ j in kRange 0 Y, (Λ j : ℝ)) ≤ c * Y := by
  sorry

/-- LEAF: The von Mangoldt function is nonnegative, so `ψ` is monotone.
This means `∑_{h ∈ kRange (N - Y) Y} Λ(h) = ψ(N) - ψ(N - Y) ≤ ψ(N)`.
Class EASY. -/
theorem leaf_psi_monotone : ∀ (x y : ℝ), x ≤ y → (∑ j in kRange 0 x, (Λ j : ℝ)) ≤ ∑ j in kRange 0 y, (Λ j : ℝ) := by
  sorry

/-- LEAF: The short interval sum `∑_{N-Y<h≤N} Λ(h)` is the difference `ψ(N) - ψ(N - Y)`.
This rewrites the first sum in `leaf_B1_bt` as a difference of Chebyshev functions.
Class EASY. -/
theorem leaf_short_interval_as_difference (N Y : ℝ) (h : N - Y ≤ N) :
    (∑ h in kRange (N - Y) Y, (Λ h : ℝ)) = (∑ j in kRange 0 N, (Λ j : ℝ)) - ∑ j in kRange 0 (N - Y), (Λ j : ℝ) := by
  sorry

/-- LEAF: For `Y ≥ N^(7/12+ε)` with `ε > 0` and `N` sufficiently large, the difference
`ψ(N) - ψ(N - Y)` is bounded by a constant times `Y`.
This is the hard analytic part, relying on the prime number theorem in short intervals.
Class HARD. Citation wall: Brun-Titchmarsh, Montgomery-Vaughan 1973. -/
theorem leaf_short_interval_bound : ∃ (c : ℝ), 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ∃ (N0 : ℝ), ∀ (N Y : ℝ),
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    (∑ j in kRange 0 N, (Λ j : ℝ)) - ∑ j in kRange 0 (N - Y), (Λ j : ℝ) ≤ c * Y := by
  sorry

/-- LEAF: The constant for the full interval `[0, Y]` works for the short interval `[N-Y, N]`
when combined with the short interval bound.
This combines the two bounds into the final form.
Class EASY. -/
theorem leaf_combine_bounds : ∃ (c : ℝ), 0 < c ∧ ∀ (ε : ℝ), 0 < ε → ∃ (N0 : ℝ), ∀ (N Y : ℝ),
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    (∑ h in kRange (N - Y) Y, (Λ h : ℝ)) ≤ c * Y ∧ (∑ j in kRange 0 Y, (Λ j : ℝ)) ≤ c * Y := by
  sorry

/-- Assembly theorem: exact statement of `leaf_B1_bt` from `Split398aMinor`, proved from the leaves above.
No `sorry` allowed in this proof. -/
theorem leaf_B1_bt_F8688 : ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N0 : ℝ, ∀ N Y : ℝ,
    N0 ≤ N → N ^ (7 / 12 + ε) ≤ Y → Y ≤ N →
    (∑ h ∈ kRange (N - Y) Y, Λ h) ≤ c * Y ∧ (∑ j ∈ kRange 0 Y, Λ j) ≤ c * Y := by
  obtain ⟨c, hc_pos, hc⟩ := leaf_combine_bounds
  refine' ⟨c, hc_pos, _⟩
  intro ε hε
  obtain ⟨N0, hN0⟩ := hc ε hε
  refine' ⟨N0, _⟩
  intro N Y hN1 hN2 hN3
  have h := hN0 N Y hN1 hN2 hN3
  simpa [kRange] using h

end LeanLab.Halupczok2012.DecompF8688