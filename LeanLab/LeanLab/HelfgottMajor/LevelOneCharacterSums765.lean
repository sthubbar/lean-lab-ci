import Mathlib.Analysis.Complex.Norm
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-!
The level one endpoint of the partial sum maximum in P0014.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

/-- P0014 pages 36 and 37, the partial sum maximum used in display 4.22.
At level one the principal character has partial sums of arbitrarily large norm. -/
theorem level_one_character_sums_unbounded (B : ℝ) :
    ∃ n : ℕ, B < ‖∑ m ∈ Finset.Icc 1 n, (1 : DirichletCharacter ℂ 1) (m : ZMod 1)‖ := by
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hterm (m : ℕ) : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  refine ⟨n, ?_⟩
  simpa [hterm, Nat.card_Icc, nsmul_eq_mul, Complex.norm_natCast] using hn

end LeanLab.HelfgottMajor
