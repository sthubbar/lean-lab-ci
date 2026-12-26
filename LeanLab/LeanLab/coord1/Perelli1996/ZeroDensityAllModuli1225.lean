/-
P0083 Perelli 1996, page 485, display 21, the pre U-1761 form, kept as one named OPEN leaf so
four proofs written against that form compile. In its own file because the DECOMPOSE rule lets
only a new file gain a sorry. Namespace Decomp582a so existing references resolve.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib

namespace LeanLab.Perelli1996.Decomp582a
noncomputable section

/-- LEAF: REPAIR, COORD1 2026-12-25. The form display 21 had before the U-1761 restatement:
every modulus `q`, no range `q ≤ T^(4-δ)`, some log power `d`. Ramachandra 1973 supports it
only for `q ≤ T^(4-δ)`, so for larger `q` it is OPEN, not a cited input. It exists only so the
four proofs written against the old form compile again: `Decomp582a.remainder_mean`,
`Dens1123.leaf_zero_density_right`, `Char1122.leaf_character_of_split` and
`Bad1122.leaf_character_of_split2`. Each is CONDITIONAL ON this leaf. The real repair
re-derives them from the restated `leaf_zero_density`, then this leaf is retired.
No statement of any existing declaration was changed. -/
theorem leaf_zero_density_all_moduli :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 1 / 2 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
          σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q,
          ∑ ρ ∈ Z χ, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (12 * (1 - σ) / 5) *
            Real.log ((q : ℝ) * T) ^ d := by
  sorry

end

end LeanLab.Perelli1996.Decomp582a
