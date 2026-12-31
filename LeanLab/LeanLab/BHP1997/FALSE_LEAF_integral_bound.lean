import LeanLab.BHP1997.DecompF7577

namespace LeanLab.BHP1997.DecompF7577
open Complex
open scoped BigOperators
open Real
open Finset
open MeasureTheory
open Set

theorem not_LEAF_integral_bound : ¬ (type_of% @LEAF_integral_bound) := by
  intro h
  let S : Finset ℕ := {0}
  let lam : ℕ → ℝ := fun _ => (1 / 100 : ℝ)
  let δ : ℕ → ℝ := fun _ => (1 : ℝ)
  let x : ℕ → ℂ := fun _ => (1 : ℂ)
  have hδ : ∀ r ∈ S, 0 < δ r := by
    intro r _
    norm_num [δ]
  have hgap : ∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ r ≤ |lam r - lam s| := by
    intro r hr s hs hne
    simp [S] at hr hs
    exact absurd (hr.trans hs.symm) hne
  have hmono : ∀ r s, r ∈ S → s ∈ S → r < s → lam r < lam s := by
    intro r s hr hs hlt
    simp [S] at hr hs
    omega
  have h0 := h S lam δ x hδ hgap hmono
  have hintegrand : ∀ t : ℝ,
      ‖(∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t))‖ ^ 2 = Real.exp (-(1 / 50 : ℝ) * t) := by
    intro t
    simp only [S, x, lam, Finset.sum_singleton, one_mul, Complex.norm_exp]
    have hre : (-(↑(1 / 100 : ℝ) : ℂ) * (t : ℂ)).re = -(1 / 100 : ℝ) * t := by
      simp
    rw [hre, sq, ← Real.exp_add]
    congr 1
    ring
  have hLHS :
      ∫ (t : ℝ) in Set.Ici (0 : ℝ), ‖(∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t))‖ ^ 2 ∂volume = 50 := by
    simp_rw [hintegrand]
    have hc : -(1 / 50 : ℝ) < 0 := by norm_num
    rw [integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi hc]
    norm_num
  have hRHS : (3 * Real.pi / 4 : ℝ) * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r = 3 * Real.pi / 4 := by
    simp [S, x, δ]
  rw [hLHS, hRHS] at h0
  linarith [Real.pi_lt_four]
end LeanLab.BHP1997.DecompF7577
