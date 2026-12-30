import LeanLab.ExceptionalSet.Feed1122_moment_nu_succ_odd

/-!
Split of `leaf_moment_nu_succ_odd_first` into the two classes of the floor parity
`nu γ n` on the odd part of the window.

The target bounds the first moment shortfall from the main term `X / 2`, multiplied
by `X = F γ N`, over the odd indices `n <= 2N` with `X / 2 < F γ n <= X`. The
source argument splits the moment by the parity of `nu γ n`, so the split here
partitions the proof along that same dichotomy: one leaf bounds the shortfall on
the odd window indices whose floor `nu γ n` is even, and the other bounds it on the
odd window indices whose floor is odd. The assembly restores the full odd block
with the finite partition identity for `Even (nu γ n)` and adds the two constants.
No leaf bounds a cardinality or restates the target.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

namespace MomentNuSuccSplit

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF: first moment shortfall on the odd window indices whose floor value
`nu γ n` is even. On the odd `n <= 2N` with `F γ N / 2 < F γ n <= F γ N` and
`Even (nu γ n)`, the product of `F γ N` with the excess of the main term
`|block| * (F γ N / 2)` over the sum of `(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re`
is at most `B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60))`. This is one of the
two parity classes of the floor value in the odd block, with no cardinality bound. -/
theorem leaf_moment_nu_succ_odd_first_nu_even (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          F γ N * (((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => ¬ Even n)).filter
              (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2)) -
            ∑ n ∈ (((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => ¬ Even n)).filter
              (fun n : ℕ => Even (nu γ n)),
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  sorry

/-- LEAF: first moment shortfall on the odd window indices whose floor value
`nu γ n` is odd. On the odd `n <= 2N` with `F γ N / 2 < F γ n <= F γ N` and
`¬ Even (nu γ n)`, the product of `F γ N` with the excess of the main term
`|block| * (F γ N / 2)` over the sum of `(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re`
is at most `B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60))`. This is the other
parity class of the floor value in the odd block, with no cardinality bound. -/
theorem leaf_moment_nu_succ_odd_first_nu_odd (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          F γ N * (((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => ¬ Even n)).filter
              (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2)) -
            ∑ n ∈ (((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => ¬ Even n)).filter
              (fun n : ℕ => ¬ Even (nu γ n)),
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  sorry

/-- Assembly of `leaf_moment_nu_succ_odd_first` from the two floor-parity classes
of the odd block. -/
theorem leaf_moment_nu_succ_odd_first_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          F γ N * ((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => ¬ Even n)).card : ℝ) * (F γ N / 2)) -
            ∑ n ∈ ((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => ¬ Even n),
              (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  classical
  obtain ⟨δ₁, hδ₁, hA⟩ := leaf_moment_nu_succ_odd_first_nu_even γ h1 h2
  obtain ⟨δ₂, hδ₂, hB⟩ := leaf_moment_nu_succ_odd_first_nu_odd γ h1 h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₁, hκ₁, hA⟩ := hA δ hδ (hδsmall.trans_le (min_le_left _ _))
  obtain ⟨κ₂, hκ₂, hB⟩ := hB δ hδ (hδsmall.trans_le (min_le_right _ _))
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ hκsmall => ?_⟩
  obtain ⟨B₁, hB₁, N₁, hA⟩ := hA κ hκ (hκsmall.trans (min_le_left _ _))
  obtain ⟨B₂, hB₂, N₂, hB⟩ := hB κ hκ (hκsmall.trans (min_le_right _ _))
  refine ⟨B₁ + B₂, add_pos hB₁ hB₂, max N₁ N₂, fun N hN => ?_⟩
  have a := hA N ((le_max_left _ _).trans hN)
  have b := hB N ((le_max_right _ _).trans hN)
  set s : Finset ℕ := ((Finset.range (2 * N + 1)).filter
      (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
      (fun n : ℕ => ¬ Even n) with hs
  let g : ℕ → ℝ := fun n => (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re
  have hA' : F γ N * (((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) *
        (F γ N / 2) - ∑ n ∈ s.filter (fun n : ℕ => Even (nu γ n)), g n)
        ≤ B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    simpa only [hs, g] using a
  have hB' : F γ N * (((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) *
        (F γ N / 2) - ∑ n ∈ s.filter (fun n : ℕ => ¬ Even (nu γ n)), g n)
        ≤ B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    simpa only [hs, g] using b
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun n : ℕ => Even (nu γ n))
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => Even (nu γ n)) g
  have hsplit : F γ N * ((((s.card : ℝ) * (F γ N / 2)) - ∑ n ∈ s, g n)) =
      F γ N * ((((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2)) -
        ∑ n ∈ s.filter (fun n : ℕ => Even (nu γ n)), g n) +
      F γ N * ((((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2)) -
        ∑ n ∈ s.filter (fun n : ℕ => ¬ Even (nu γ n)), g n) := by
    have hc : ((s.card : ℝ)) =
        ((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) +
        ((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) := by
      exact_mod_cast hcard.symm
    rw [← hsum]
    rw [hc]
    ring
  change F γ N * ((((s.card : ℝ) * (F γ N / 2)) - ∑ n ∈ s, g n))
      ≤ (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ))
  rw [hsplit]
  have e : (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) =
      B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) +
      B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by ring
  rw [e]
  exact add_le_add hA' hB'

end MomentNuSuccSplit

end LeanLab.ExceptionalSet.U1539
