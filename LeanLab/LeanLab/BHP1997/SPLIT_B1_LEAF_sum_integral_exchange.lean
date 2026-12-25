/- Job B1 unit 32: proof of LEAF_sum_integral_exchange. AI wrote the Lean code. -/
/-
The target statement is false as stated, so this file proves its negation instead.
Counterexample: S = {0, 1}, lam n = n, x 0 = 1, x 1 = I. The left side equals 2 * I, while the
right side integrand is 2 * I * exp t, which is not integrable on Ici 0, so its Bochner integral
is 0. Adapted from the refutation already recorded in DecompF7577.lean. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_521_mvt
import LeanLab.BHP1997.Task795HilbertMatrix
import Mathlib

namespace LeanLab.BHP1997.DecompF7577
open Complex
open scoped BigOperators
open Real
open Finset
open MeasureTheory
open Set

theorem LEAF_sum_integral_exchange_b1_false :
    ¬ (∀ (S : Finset ℕ) (lam : ℕ → ℝ) (x : ℕ → ℂ),
        (∀ r s, r ∈ S → s ∈ S → r < s → lam r < lam s) →
        (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
            (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) / ((lam r - lam s : ℝ) : ℂ))
        = ∫ (t : ℝ) in Set.Ici (0 : ℝ), (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
                ((x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) : ℂ)
                  * Complex.exp (-(↑(lam s - lam r) : ℂ) * t)) ∂volume) := by
  intro h
  let S : Finset ℕ := {0, 1}
  let lam : ℕ → ℝ := fun n => (n : ℝ)
  let x : ℕ → ℂ := fun n => if n = 0 then (1 : ℂ) else Complex.I
  have hmono : ∀ r s, r ∈ S → s ∈ S → r < s → lam r < lam s := by
    intro r s _ _ hlt
    dsimp [lam]
    exact_mod_cast hlt
  have h0 := h S lam x hmono
  have hLHS :
      (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
          (x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) / ((lam r - lam s : ℝ) : ℂ))
      = 2 * Complex.I := by
    simp only [Finset.sum_filter]
    simp [S, x, lam]
    ring
  have hintegrand : ∀ t : ℝ,
      (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
          ((x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) : ℂ)
            * Complex.exp (-(↑(lam s - lam r) : ℂ) * t))
      = 2 * Complex.I * Complex.exp (t : ℂ) := by
    intro t
    simp only [Finset.sum_filter]
    simp [S, x, lam]
    ring
  have hnotint : ¬ Integrable (fun t : ℝ => 2 * Complex.I * Complex.exp (t : ℂ))
      (volume.restrict (Set.Ici (0 : ℝ))) := by
    intro hint
    have hle : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ici (0 : ℝ))),
        ‖(2 : ℝ)‖ ≤ ‖2 * Complex.I * Complex.exp (t : ℂ)‖ := by
      filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : ℝ)))] with t ht
      have hnonneg : (0 : ℝ) ≤ t := ht
      have hexp : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp hnonneg
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.norm_I, mul_one]
      have hnorm2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hnorm2r : ‖(2 : ℝ)‖ = 2 := by norm_num
      rw [hnorm2, hnorm2r]
      linarith
    have hc : Integrable (fun _ : ℝ => (2 : ℝ)) (volume.restrict (Set.Ici (0 : ℝ))) :=
      hint.mono aestronglyMeasurable_const hle
    rw [integrable_const_iff] at hc
    rcases hc with h2 | hvol
    · norm_num at h2
    · have hlt := hvol.measure_univ_lt_top
      rw [Measure.restrict_apply_univ, Real.volume_Ici] at hlt
      exact lt_irrefl _ hlt
  have hRHS :
      ∫ (t : ℝ) in Set.Ici (0 : ℝ), (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
          ((x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) : ℂ)
            * Complex.exp (-(↑(lam s - lam r) : ℂ) * t)) ∂volume = 0 := by
    simp_rw [hintegrand]
    exact integral_undef hnotint
  rw [hLHS, hRHS] at h0
  have hne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact hne h0

end LeanLab.BHP1997.DecompF7577
