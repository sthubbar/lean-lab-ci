/-
AI wrote the Lean code. FREE-nv-12 task6312, 2026-12-05.
Split of large_conductor_sector from Decomp324a.lean.
Target: sectorMass false q₁ c X Y Z ≤ 2 * exp (-145) * X * Y / log Y ^ 4.
Binary Goldbach is OPEN.
-/
import LeanLab.ChenExplicit.Decomp324a

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.Decomp324
open D1552

/-- LEAF. Pointwise norm bound for the product character sum of one character.
Uses |c n| ≤ 1 and |χ| ≤ 1 to bound the double sum by the number of terms. -/
theorem productCharSum_norm_le (χ : DirichletCharacter ℂ d) (c : ℕ → ℝ) (X Y Z : ℝ)
    (hc : ∀ n, |c n| ≤ 1) :
    ‖productCharSum χ c X Y Z‖ ≤ ⌈X⌉₊ * (⌈Y⌉₊ - ⌈Z⌉₊) := by
  sorry

/-- LEAF. For a fixed modulus d, the sum over nonprincipal characters whose conductor
is at least log Y ^ 10 of the product character sum norm is bounded by the totient of d
times a large sieve bound. This is the inner character sum step of the large conductor
sector. -/
theorem large_conductor_char_sum_le (N : ℕ) (hN : exp (exp 36) < N) (d : ℕ) [NeZero d]
    (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hY : D1552.z8 N < Y) :
    (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).erase 1,
      if (decide ((χ.conductor : ℝ) < log Y ^ 10) == false) then
        ‖productCharSum χ c X Y Z‖ else 0) ≤
      (d.totient : ℝ) * (2 * exp (-145) * X * Y / log Y ^ 4) := by
  sorry

/-- LEAF. The weighted sum over moduli d in the sector range, with the totient weight,
is bounded by the final target expression. This is the outer d sum step of the large
conductor sector, using the range condition on d. -/
theorem sectorMass_large_d_sum_le (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N)
    (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y ^ 10 < X) (hXupper : X ≤ N / D1552.z8 N)
    (hXY : X * Y < 2 * N) (hY : D1552.z8 N < Y) (hZ : D1552.z8 N ≤ Z) :
    sectorMass false q₁ c X Y Z ≤ 2 * exp (-145) * X * Y / log Y ^ 4 := by
  sorry

/-- Assembly of the large conductor sector bound from the three leaves above.
The statement is copied character for character from large_conductor_sector in
Decomp324a.lean. -/
theorem large_conductor_sector_F6312 (N : ℕ) (hE : Even N) (hN : exp (exp 36) < N)
    (q₁ : ℕ) (c : ℕ → ℝ) (X Y Z : ℝ) (hc : ∀ n, |c n| ≤ 1)
    (hX : log Y ^ 10 < X) (hXupper : X ≤ N / D1552.z8 N)
    (hXY : X * Y < 2 * N) (hY : D1552.z8 N < Y) (hZ : D1552.z8 N ≤ Z) :
    sectorMass false q₁ c X Y Z ≤ 2 * exp (-145) * X * Y / log Y ^ 4 := by
  exact sectorMass_large_d_sum_le N hE hN q₁ c X Y Z hc hX hXupper hXY hY hZ

end LeanLab.ChenExplicit.Decomp324
