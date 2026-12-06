import LeanLab.HelfgottMajor.SPLIT_S1_backlund_K1_rect

/-!
# Split of `xi_rect_factor` (FREE-nv-12 task6524)

The target theorem `xi_rect_factor` in `SPLIT_S1_backlund_K1_rect.lean` states that for
T ≥ 14 with no zeta zero at height T, xi factors on a neighborhood of the rectangle
[-1,2] × [0,T] as the product over the zeta zeros in the strip of (s - ρ) to the analytic
order times a zero-free holomorphic factor h.

This split breaks the existence into three independent leaves: the finite set of zeros,
the open neighborhood of the rectangle, and the holomorphic zero-free factor.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS1BacklundK1Rect
open LeanLab.HelfgottMajor.ZeroCount1623
open Complex

/-- LEAF: the zeta zeros in the critical strip with height strictly between 0 and T form a
finite set, so they can be collected into a Finset. This is the compactness argument: zeros
of a holomorphic function on a compact set are isolated and hence finite. -/
theorem zeros_finset_F6524 {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
      (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) := by
  sorry

/-- LEAF: there is an open set U containing the closed rectangle [-1,2] × [0,T]. Take a
slightly larger open rectangle, for instance (-1-ε, 2+ε) × (-ε, T+ε) for small ε > 0. -/
theorem open_rect_F6524 {T : ℝ} (hT : 14 ≤ T) :
    ∃ U : Set ℂ, IsOpen U ∧
      (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) := by
  sorry

/-- LEAF: given the finite set Z of zeros and an open U containing the rectangle, there is a
function h holomorphic and zero-free on U such that xi equals the product over Z of
(s - ρ) to the analytic order times h, off s = 0 and s = 1. This is the Weierstrass
factorization step: divide xi by the finite product to get h, then show h is holomorphic
and zero-free on U. -/
theorem xi_factor_h_F6524 {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (Z : Finset ℂ) (hZ : ∀ ρ : ℂ, ρ ∈ Z ↔
      (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T))
    (U : Set ℂ) (hU : IsOpen U)
    (hRU : ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
      ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
        ξ s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  sorry

/-- Assembly theorem: the full `xi_rect_factor` statement, proved from the three leaves. -/
theorem xi_rect_factor_F6524 {T : ℝ} (hT : 14 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    ∃ Z : Finset ℂ, (∀ ρ : ℂ, ρ ∈ Z ↔
        (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < T)) ∧
      ∃ U : Set ℂ, IsOpen U ∧
        (∀ s : ℂ, -1 ≤ s.re → s.re ≤ 2 → 0 ≤ s.im → s.im ≤ T → s ∈ U) ∧
        ∃ h : ℂ → ℂ, DifferentiableOn ℂ h U ∧ (∀ s ∈ U, h s ≠ 0) ∧
          ∀ s ∈ U, s ≠ 0 → s ≠ 1 →
            ξ s = (∏ ρ ∈ Z, (s - ρ) ^ analyticOrderNatAt riemannZeta ρ) * h s := by
  obtain ⟨Z, hZ⟩ := zeros_finset_F6524 hT hord
  obtain ⟨U, hU, hRU⟩ := open_rect_F6524 hT
  obtain ⟨h, hh, hh0, hfac⟩ := xi_factor_h_F6524 hT hord Z hZ U hU hRU
  exact ⟨Z, hZ, U, hU, hRU, h, hh, hh0, hfac⟩

end LeanLab.HelfgottMajor.SplitS1BacklundK1Rect
