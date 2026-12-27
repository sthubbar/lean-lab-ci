import LeanLab.LPZ2007.IwaniecFaithful

/-!
Split of `iwaniec_faithful` in `LeanLab.LPZ2007.IwaniecFaithful`. Each leaf below
isolates one step of the argument for `IwaniecFaithful`, and the final theorem
assembles the four steps.

AI wrote this Lean code. Goldbach is open.
-/

noncomputable section

namespace LeanLab.LPZ2007

namespace IwaniecFaithful

/-- LEAF: the exceptional character is real valued, so every value of χ has zero imaginary part. -/
theorem leaf_isRealChar {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ∀ a, (χ a).im = 0 := by
  sorry

/-- LEAF: a zero in the region is real, so its imaginary part is zero. -/
theorem leaf_im_eq_zero {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ρ.im = 0 := by
  sorry

/-- LEAF: a zero in the region is simple, so the analytic order of `Lfun χ` at `ρ` is one. -/
theorem leaf_order_eq_one {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    analyticOrderNatAt (Lfun χ) ρ = 1 := by
  sorry

/-- LEAF: uniqueness of the character carrying a zero in the region, so any other
such character equals `χ`. -/
theorem leaf_character_unique {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0)
    (χ' : DirichletCharacter ℂ q) (ρ' : ℂ)
    (hχ' : χ' ≠ 1) (hre' : 1 - 1 / thetaInv q ρ'.im < ρ'.re) (hzero' : Lfun χ' ρ' = 0) :
    χ' = χ := by
  sorry

end IwaniecFaithful

open IwaniecFaithful

/-- Assembly of the four leaves into the faithful statement. -/
theorem iwaniec_faithful_split : IwaniecFaithful := by
  intro q hq χ ρ hχ hre hzero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    exact leaf_isRealChar hq χ ρ hχ hre hzero a
  · exact leaf_im_eq_zero hq χ ρ hχ hre hzero
  · exact leaf_order_eq_one hq χ ρ hχ hre hzero
  · intro χ' ρ' hχ' hre' hzero'
    exact leaf_character_unique hq χ ρ hχ hre hzero χ' ρ' hχ' hre' hzero'

end LeanLab.LPZ2007
