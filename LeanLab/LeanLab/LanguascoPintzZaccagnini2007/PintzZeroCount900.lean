import LeanLab.BhowmikGrimmelt2026.RouteWindow508
import LeanLab.LanguascoPintzZaccagnini2007.PintzOrdinateRows900

/-!
Pintz 2018 page 27, display 8.22.
The unit-window mass is the Dirichlet zero count with analytic multiplicity.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory intervalIntegral

/-- The harmonic ordinate row for Dirichlet zeros has the conductor-height
logarithm supplied by the unit-window count and one harmonic logarithm. -/
theorem pintz_dirichlet_ordinate_row900 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (S : Finset ℂ) (R p : ℝ), |p| ≤ R →
      (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ R) →
      (∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) / (1 + |ρ.im - p|)) ≤
        C * Real.log ((q : ℝ) * (3 * R + 3)) *
          (1 + Real.log ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hcount⟩ := LeanLab.BhowmikGrimmelt2026.zero_window_count_full508
  refine ⟨2 * C, by positivity, ?_⟩
  intro q _ χ S R p hp hS
  have hR : 0 ≤ R := (abs_nonneg _).trans hp
  have hq : (0 : ℝ) < q := by exact_mod_cast (NeZero.pos q)
  have hlog : 0 ≤ Real.log ((q : ℝ) * (3 * R + 3)) := by
    apply Real.log_nonneg
    have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
    exact one_le_mul_of_one_le_of_one_le hq₁ (by linarith)
  have hwindow (c : ℝ) (hc : |c| ≤ 3 * R + 1) :
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - c| ≤ 1), (analyticOrderNatAt χ.LFunction ρ : ℝ)) ≤
        C * Real.log ((q : ℝ) * (3 * R + 3)) := by
    have localCount := hcount q χ c (S.filter (fun ρ => |ρ.im - c| ≤ 1)) (by
      intro ρ hρ
      obtain ⟨hρ, hcρ⟩ := mem_filter.mp hρ
      have ⟨hz, hre, hre', _⟩ := hS ρ hρ
      exact ⟨hz, hre, hre', hcρ⟩)
    refine localCount.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hC)
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le
  have hrow := pintz_ordinate_row900 S Complex.im
    (fun ρ => (analyticOrderNatAt χ.LFunction ρ : ℝ)) hp (mul_nonneg hC hlog)
    (fun ρ hρ => (hS ρ hρ).2.2.2) (fun _ _ => Nat.cast_nonneg _) hwindow
  simpa only [mul_assoc] using hrow

/-- The ordinate row controls the integrated square of the actual Dirichlet
zero sum. Each zero contributes according to its analytic order. -/
theorem pintz_dirichlet_zero_energy900 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (S : Finset ℂ) (a : ℂ → ℂ) (R x : ℝ), 0 < x →
      (∀ ρ ∈ S, χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ R) →
      (∫ u : ℝ in x..3 * x,
        ‖∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℂ) * (a ρ * (u : ℂ) ^ ρ)‖ ^ 2) ≤
        108 * x * (C * Real.log ((q : ℝ) * (3 * R + 3)) *
          (1 + Real.log ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ))) *
          ∑ ρ ∈ S, (analyticOrderNatAt χ.LFunction ρ : ℝ) * (‖a ρ‖ * x ^ ρ.re) ^ 2 := by
  obtain ⟨C, hC, hrow⟩ := pintz_dirichlet_ordinate_row900
  refine ⟨C, hC, ?_⟩
  intro q _ χ S a R x hx hS
  let m (ρ : ℂ) := analyticOrderNatAt χ.LFunction ρ
  let Z : Finset (Σ _ : ℂ, ℕ) := S.sigma (fun ρ => range (m ρ))
  let L := C * Real.log ((q : ℝ) * (3 * R + 3)) *
    (1 + Real.log ((⌊2 * R⌋₊ + 1 : ℕ) : ℝ))
  have hr (i : Σ _ : ℂ, ℕ) (hi : i ∈ Z) : 0 ≤ i.1.re ∧ i.1.re ≤ 1 := by
    have hh := hS i.1 (mem_sigma.mp hi).1
    exact ⟨hh.2.1.le, hh.2.2.1.le⟩
  have hL (i : Σ _ : ℂ, ℕ) (hi : i ∈ Z) :
      (∑ j ∈ Z, (1 + |i.1.im - j.1.im|)⁻¹) ≤ L := by
    have hlim := hrow q χ S R i.1.im (hS _ (mem_sigma.mp hi).1).2.2.2 hS
    simpa only [Z, sum_sigma, Sigma.fst, sum_const, card_range, nsmul_eq_mul,
      div_eq_mul_inv, abs_sub_comm i.1.im, m, L] using hlim
  have h := pintz_zero_sum_energy_of_row_bound869 Z Sigma.fst (fun i => a i.1) hx hr hL
  simpa only [Z, sum_sigma, Sigma.fst, sum_const, card_range, nsmul_eq_mul, m, L] using h

#print axioms pintz_dirichlet_ordinate_row900
#print axioms pintz_dirichlet_zero_energy900

end LeanLab.LPZ2007
