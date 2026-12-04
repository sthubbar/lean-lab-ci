import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.BookFiniteArgument756
import Mathlib

/-!
# Decomposition of the low-height bound on the zeta argument term

The target is the bound
`|zetaS T| <= 2.5167` for `14 <= T <= 30610046000`, away from zero ordinates.

The route has three steps. The initial interval is handled by the checked first-zero count. On
every later height, opposite endpoint count inequalities certify the phase on a bracket. The
remaining input is a finite cover of the later height range with those endpoint count
inequalities. This finite zero-data step is the open LEAF.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF5972

open LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.BookZeroS1127b
open LeanLab.HelfgottMajor.BookFiniteArgument756
open Complex Set Filter Topology

/-- LEAF: The initial interval from height fourteen through fourteen and two tenths has the
absolute argument term at most six fifths, hence at most two and 5167 ten thousandths. This is the
first interval in the finite low-height count and phase check. -/
theorem leaf_low_initial_range {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 14.2)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  have h := BookFiniteArgument756.abs_zetaS_le_near_first_zero hT hT1 hord
  calc
    |zetaS T| ≤ 6 / 5 := h
    _ ≤ 2.5167 := by norm_num

/-- LEAF: Opposite endpoint count inequalities on one bracket imply that the absolute argument
term on that bracket is at most two and 5167 ten thousandths. The endpoint counts control the two
monotone phases. -/
theorem leaf_low_bracket_certifies_phase {T a b : ℝ} (hmin : 14 ≤ a) (haT : a ≤ T)
    (hTb : T ≤ b)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hlower : rsTheta b / Real.pi + 1 - 2.5167 ≤
      bookCount (1 : DirichletCharacter ℂ 1) a)
    (hupper : bookCount (1 : DirichletCharacter ℂ 1) b ≤
      rsTheta a / Real.pi + 1 + 2.5167) :
    |zetaS T| ≤ 2.5167 := by
  exact BookFiniteArgument756.abs_zetaS_le_of_count_bracket hmin haT hTb hord hlower hupper

/-- LEAF: A finite cover of heights from fourteen and two tenths through thirty billion six hundred
ten million and forty six thousand certifies each height by a bracket whose endpoint counts give
the phase inequalities. This is the finite zero-data step that remains to be supplied. -/
theorem leaf_low_finite_count_bracket :
    ∃ cover : Finset (ℝ × ℝ), ∀ T : ℝ, 14.2 ≤ T → T ≤ 30610046000 →
      ∃ p ∈ cover, p.1 ≤ T ∧ T ≤ p.2 ∧ 14.2 ≤ p.1 ∧
        rsTheta p.2 / Real.pi + 1 - 2.5167 ≤
          bookCount (1 : DirichletCharacter ℂ 1) p.1 ∧
        bookCount (1 : DirichletCharacter ℂ 1) p.2 ≤
          rsTheta p.1 / Real.pi + 1 + 2.5167 := by
  sorry

/-- The low-height bound on the absolute zeta argument term. -/
theorem bw_S_low_F5972 {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) : |zetaS T| ≤ 2.5167 := by
  by_cases hsmall : T ≤ 14.2
  · exact leaf_low_initial_range hT hsmall hord
  · have hTlo : 14.2 ≤ T := le_of_not_ge hsmall
    obtain ⟨cover, hcert⟩ := leaf_low_finite_count_bracket
    obtain ⟨p, hp, hleft, hright, hmin, hlower, hupper⟩ :=
      hcert T hTlo hT1
    exact leaf_low_bracket_certifies_phase hmin hleft hright hord hlower hupper

#eval decide ((6 / 5 : ℝ) ≤ 2.5167)
#eval decide ((14.2 : ℝ) ≤ 30610046000)

end LeanLab.HelfgottMajor.DecompF5972
