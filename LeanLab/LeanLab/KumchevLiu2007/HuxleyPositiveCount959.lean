import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Positive ordinate counting for the cited Huxley density estimate.
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open scoped BigOperators

/-- The finite set counted by the positive ordinate density bound. -/
noncomputable def pscPositiveDensityZeros (σ T : ℝ) : Finset ℂ := by
  let S : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
    0 < ρ.im ∧ ρ.im ≤ T ∧ σ ≤ ρ.re}
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) T) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hS : S.Finite := hbox.inter_riemannZetaZeros_finite.subset (by
    rintro ρ ⟨hzero, hleft, hright, him, height, _⟩
    exact ⟨⟨⟨hleft.le, hright.le⟩, ⟨him.le, height⟩⟩, hzero⟩)
  exact hS.toFinset

/-- LEAF: lim-tan90, lim-tan90/legendre-conjecture-lean,
commit 2fac4bb5cb28d5abd730bcd2fc899938516d5165, Apache-2.0,
Legendre/Layer4/HuxleyDensity.lean line 71, Legendre.Zeta.huxley_global_density_log_bound.
https://github.com/lim-tan90/legendre-conjecture-lean/blob/2fac4bb5cb28d5abd730bcd2fc899938516d5165/Legendre/Layer4/HuxleyDensity.lean#L71
The source counts positive ordinates through height T with analytic multiplicity. -/
def PscHuxleyPositiveDensity : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ T : ℝ, 2 ≤ T →
    (∑ ρ ∈ pscPositiveDensityZeros σ T, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      C * T ^ ((12 / 5 : ℝ) * (1 - σ)) * (1 + Real.log T) ^ (38 : ℕ)

end LeanLab.KumchevLiu2007.Task556a
