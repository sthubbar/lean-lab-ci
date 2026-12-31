/-
Teräväinen, arXiv:1611.08585v2, Theorem 1.4 and the opening of Section 11.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.DyadicApproximation

open Filter

namespace LeanLab.Teravainen2016

/-- CONDITIONAL on Theorem 1.4. A stronger exponent absorbs the one-half dyadic factor. -/
theorem dyadic_approximation_of_theorem14 (h : Theorem14) (ξ : ℝ) (hξ : Irrational ξ)
    (_hξ0 : 0 < ξ) (κ θ : ℝ) (_hθ0 : 0 < θ) (hθ1 : θ < 1 / 80) :
    ∀ X : ℕ, ∃ N p : ℕ, max 1 X ≤ N ∧ N ≤ p ∧ p ≤ 2 * N ∧
      InP p ∧ distInt (ξ * p + κ) ≤ (N : ℝ) ^ (-θ) / 2 := by
  let δ : ℝ := (1 / 80 - θ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlim := (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp (hlim.eventually_ge_atTop 2)
  intro X
  obtain ⟨p, hp, hgt⟩ := (h ξ hξ κ δ hδ).exists_gt (max (max 1 X) Y)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.1.pos
  have hpow : (2 : ℝ) ≤ (p : ℝ) ^ δ := hY p ((le_max_right _ _).trans hgt.le)
  refine ⟨p, p, (le_max_left _ _).trans hgt.le, le_rfl, by omega, hp.1, hp.2.trans ?_⟩
  rw [show -(1 / 80 - δ) = -θ - δ by dsimp [δ]; ring, Real.rpow_sub hp0]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hp0.le _) (by norm_num) hpow

end LeanLab.Teravainen2016
