import LeanLab.KumchevLiu2007.HuxleyDensity959
import LeanLab.KumchevLiu2007.HuxleyZetaWindow874

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open scoped BigOperators

/-- CONDITIONAL on the cited positive ordinate density bound, the fixed height
explicit formula and the Vinogradov Korobov zero-free region.
The density hypothesis of the zeta window reduction follows from the bridge. -/
theorem psc_leaf_huxley_short_of_positive_density (Z : ℝ → Finset ℂ)
    (hz : ∀ {T : ℝ} {ρ : ℂ}, ρ ∈ Z T →
      riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T)
    (hformula : ∃ K : ℝ, 0 < K ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(Chebyshev.psi x : ℂ) - (x : ℂ) +
          ∑ ρ ∈ Z T, (analyticOrderNatAt riemannZeta ρ : ℂ) * (x : ℂ) ^ ρ / ρ‖ ≤
        K * x * Real.log x ^ 2 / T)
    (hDensity : PscHuxleyPositiveDensity)
    (hZF : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3))) :
    type_of% @psc_leaf_huxley_short :=
  psc_leaf_huxley_short_of_zeta_bounds Z hz hformula
    (psc_huxley_density_of_positive_ordinates hDensity Z hz) hZF

end LeanLab.KumchevLiu2007.Task556a
