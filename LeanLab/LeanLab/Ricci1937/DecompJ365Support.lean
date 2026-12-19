import LeanLab.SchnirelmannGoldbach.PureSieve

/-!
Ricci 1937, Theorem D, pages 88 to 90 and second memoir pages 109 to 115.
Mixed saved support leaf for the fifth pair (2, 366) at ratio one half.
The auxiliary greedy cutoff and encoded gap below repeat the private definitions
of DecompJ365 (and the public definitions of Decomp338h and Decomp338l) because
DecompJ365 imports this file and the Decomp338 chain imports DecompJ365.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Ricci1937

open Finset Filter Real
open LeanLab.SchnirelmannGoldbach LeanLab.SchnirelmannGoldbach.S1

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Printed lower masses scaled by one hundred, first memoir page 89.
Auxiliary data for second memoir pages 109 to 111. -/
def decompJ365SupportHeadMass : ℕ → ℕ
  | 0 => 90
  | 1 => 56
  | 2 => 52
  | _ => 50

/-- Auxiliary greedy prime endpoint for second memoir pages 109 to 111.
Choose the least endpoint above Y whose remaining block mass is at most its printed target.
The fallback is w when the bounded search is empty. -/
def decompJ365SupportGreedyStep (h Y w i : ℕ) : ℕ :=
  if H : ∃ y : ℕ, Y ≤ y ∧ y ≤ w ∧
      (∑ p ∈ (Ioc y w).filter Nat.Prime, nuN h p) ≤ (decompJ365SupportHeadMass i : ℝ) / 100
    then Nat.find H else w

/-- Auxiliary decreasing prime cutoffs for second memoir pages 109 to 111.
Apply the greedy endpoint successively at the printed lower block masses. -/
def decompJ365SupportGreedyCutoff (h Y t : ℕ) : ℕ → ℕ
  | 0 => decompJ365SupportGreedyStep h Y t 0
  | i + 1 => decompJ365SupportGreedyStep h Y (decompJ365SupportGreedyCutoff h Y t i) (i + 1)

/-- Auxiliary density encoding for the mixed sieve on first memoir page 88.
Multiplying the gap by the high prime product makes every high local density one over p.
This is an encoding of densities, not a replacement of the actual shifted pair. -/
def decompJ365SupportEncodedGap (h v t : ℕ) : ℕ := h * ∏ p ∈ (Ioc v t).filter Nat.Prime, p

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
          let H := decompJ365SupportEncodedGap h v t
          ∀ S ⊆ Nat.primesLE t, (∀ j ∈ range (t + 1),
            (S.filter (fun p : ℕ => decompJ365SupportGreedyCutoff H Y t j < p)).card ≤ 2 * j + 1) →
              ((∏ p ∈ S, p : ℕ) : ℝ) ≤ (ξ : ℝ) ^ (1 - κ) := by
  sorry

end
end LeanLab.Ricci1937
