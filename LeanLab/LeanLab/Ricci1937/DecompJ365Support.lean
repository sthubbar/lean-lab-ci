import LeanLab.SchnirelmannGoldbach.PureSieve

/-!
Ricci 1937, Theorem D, pages 88 to 90 and second memoir pages 109 to 115.
Mixed saved support leaf for the fifth pair (2, 366) at ratio one half.
The greedy cutoff and encoded gap are written inline in the statement because
DecompJ365 holds the private definitions used by the assembly and imports this file.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Ricci1937

open Finset Filter Real
open LeanLab.SchnirelmannGoldbach LeanLab.SchnirelmannGoldbach.S1

noncomputable section
attribute [local instance] Classical.propDecidable

/-- LEAF: First memoir page 90 case 5°, the tau bar display, and second memoir page 115 after 31.3 and 31.4.
Auxiliary mixed saved support for 2 and 366 at ratio one half, delta above one third.
This bounds only retained prime products and contains no integer count. -/
theorem decompJ365_mixed_support_2_366 :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
      ∃ δ κ : ℝ, 1 / ((2 : ℝ) + 1) < δ ∧ δ ≤ 1 / 2 ∧
        1 / ((366 : ℝ) + 1) < δ * (1 / 2 : ℝ) ∧ 0 < κ ∧
        ∃ X : ℕ, ∀ ξ h : ℕ, X ≤ ξ →
          let t := ⌊(ξ : ℝ) ^ δ⌋₊
          let v := ⌊(t : ℝ) ^ (1 / 2 : ℝ)⌋₊
          let H := h * ∏ p ∈ (Ioc v t).filter Nat.Prime, p
          let mass : ℕ → ℕ := fun i =>
            if i = 0 then 90 else if i = 1 then 56 else if i = 2 then 52 else 50
          let step : ℕ → ℕ → ℕ := fun w i =>
            if H' : ∃ y : ℕ, Y ≤ y ∧ y ≤ w ∧
                (∑ p ∈ (Ioc y w).filter Nat.Prime, nuN H p) ≤ (mass i : ℝ) / 100
              then Nat.find H' else w
          ∀ (c : ℕ → ℕ), c 0 = step t 0 → (∀ i, c (i + 1) = step (c i) (i + 1)) →
            ∀ S ⊆ Nat.primesLE t, (∀ j ∈ range (t + 1),
              (S.filter (fun p : ℕ => c j < p)).card ≤ 2 * j + 1) →
                ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (ξ : ℝ) ^ (1 - κ) := by
  sorry

end
end LeanLab.Ricci1937
