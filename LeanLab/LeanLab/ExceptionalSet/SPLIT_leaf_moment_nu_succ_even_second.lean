import LeanLab.ExceptionalSet.Feed1122_moment_nu_succ_even

/-!
Split of the second-moment leaf on the even index block of the window
`F γ N / 2 < F γ n ≤ F γ N`, `n ≤ 2N + 1`.

The target bounds the excess of the sum of squares of
`(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re` over the main term square
`|block| * (F γ N / 2)^2` on the even indices of the window. The argument splits
the index block by the parity of the floor value `nu γ n`: one leaf bounds the
same excess over the even block indices with `Even (nu γ n)`, and the other bounds
it over those with `¬ Even (nu γ n)`. The assembly restores the full even block
with the finite partition identities for the cardinality and the sum of squares
and adds the two constants.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.U1539

namespace MomentNuSuccSplit

open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)

/-- LEAF: second moment excess on the even window indices whose floor value
`nu γ n` is even. On the even `n <= 2N` with `F γ N / 2 < F γ n <= F γ N` and
`Even (nu γ n)`, the sum of the squares of
`(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re` exceeds the block cardinality
times `(F γ N / 2)^2` by at most `B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60))`.
This is one of the two parity classes of the floor value in the even block. -/
theorem leaf_moment_nu_succ_even_second_nu_even_n8w3 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => Even (nu γ n)),
            ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) ^ 2) -
            ((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  sorry

/-- LEAF: second moment excess on the even window indices whose floor value
`nu γ n` is odd. On the even `n <= 2N` with `F γ N / 2 < F γ n <= F γ N` and
`¬ Even (nu γ n)`, the sum of the squares of
`(R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re` exceeds the block cardinality
times `(F γ N / 2)^2` by at most `B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60))`.
This is the other parity class of the floor value in the even block. -/
theorem leaf_moment_nu_succ_even_second_nu_odd_n8w3 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ (((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => ¬ Even (nu γ n)),
            ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) ^ 2) -
            ((((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).filter
              (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  sorry

/-- Assembly of the original second-moment leaf from the two floor-parity classes
of the even block. -/
theorem leaf_moment_nu_succ_even_second_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          (∑ n ∈ ((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n),
            ((R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re) ^ 2) -
            (((((Finset.range (2 * N + 1)).filter
              (fun n : ℕ => F γ N / 2 < F γ n ∧ F γ n ≤ F γ N)).filter
              (fun n : ℕ => Even n)).card : ℝ) * (F γ N / 2) ^ 2)
            ≤ B * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
  classical
  obtain ⟨δ₁, hδ₁, hA⟩ := leaf_moment_nu_succ_even_second_nu_even_n8w3 γ h1 h2
  obtain ⟨δ₂, hδ₂, hB⟩ := leaf_moment_nu_succ_even_second_nu_odd_n8w3 γ h1 h2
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
      (fun n : ℕ => Even n) with hs
  let g : ℕ → ℝ := fun n => (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re
  have hA' : (∑ n ∈ s.filter (fun n : ℕ => Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
        ≤ B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    simpa only [hs, g] using a
  have hB' : (∑ n ∈ s.filter (fun n : ℕ => ¬ Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)
        ≤ B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by
    simpa only [hs, g] using b
  have hcard := Finset.card_filter_add_card_filter_not (s := s) (fun n : ℕ => Even (nu γ n))
  have hsum := Finset.sum_filter_add_sum_filter_not s (fun n : ℕ => Even (nu γ n))
    (fun n : ℕ => (g n) ^ 2)
  have hc : ((s.card : ℝ)) =
      ((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) +
      ((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) := by
    exact_mod_cast hcard.symm
  have hsplit : (∑ n ∈ s, (g n) ^ 2) - (s.card : ℝ) * (F γ N / 2) ^ 2 =
      ((∑ n ∈ s.filter (fun n : ℕ => Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)) +
      ((∑ n ∈ s.filter (fun n : ℕ => ¬ Even (nu γ n)), (g n) ^ 2) -
        (((s.filter (fun n : ℕ => ¬ Even (nu γ n))).card : ℝ) * (F γ N / 2) ^ 2)) := by
    rw [← hsum]
    rw [hc]
    ring
  change (∑ n ∈ s, (g n) ^ 2) - (s.card : ℝ) * (F γ N / 2) ^ 2
      ≤ (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ))
  rw [hsplit]
  have e : (B₁ + B₂) * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) =
      B₁ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) +
      B₂ * N * F γ N ^ 2 * calE γ κ N ^ (-(17 / 60 : ℝ)) := by ring
  rw [e]
  exact add_le_add hA' hB'

end MomentNuSuccSplit

end LeanLab.ExceptionalSet.U1539
