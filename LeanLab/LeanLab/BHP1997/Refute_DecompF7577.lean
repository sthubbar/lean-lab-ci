/-
Refutations of the three open LEAF statements in `LeanLab.BHP1997.DecompF7577`:
- `LEAF_sum_integral_exchange`
- `LEAF_integrand_as_imaginary_part`
- `LEAF_integral_bound`

AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.RingTheory.SimpleRing.Principal

namespace LeanLab.BHP1997.DecompF7577Refute
open Complex
open scoped BigOperators
open Real
open Finset
open MeasureTheory
open Set

/-- Concrete counterexample refuting `LEAF_sum_integral_exchange`:
`S = {0, 1}`, `lam n = n`, `x 0 = 1`, `x 1 = I`.
For `s < r` we have `lam s < lam r`, so `-(lam s - lam r) = lam r - lam s = 1 > 0`, making the
RHS integrand `2 * I * exp(t)` non-integrable on `Ici 0`. In Mathlib the Bochner integral of a
non-integrable function is `0`, while the LHS equals `2 * I ≠ 0`. -/
theorem LEAF_sum_integral_exchange_false :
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

/-- Concrete counterexample refuting `LEAF_integrand_as_imaginary_part`:
`S = {0}`, `lam = 0`, `x = 1`, `t = 1`.
The LHS filter `s < 0` is empty so LHS `= 0`, while RHS `= 2 * I * 1 * 1 = 2 * I ≠ 0`. -/
theorem LEAF_integrand_as_imaginary_part_false :
    ¬ (∀ (S : Finset ℕ) (lam : ℕ → ℝ) (x : ℕ → ℂ) (t : ℝ),
        (∑ r ∈ S, ∑ s ∈ (S.filter (fun s => (s : ℕ) < r)),
            ((x r * (starRingEnd ℂ) (x s) - x s * (starRingEnd ℂ) (x r)) : ℂ)
              * Complex.exp (-(↑(lam s - lam r) : ℂ) * t))
        = 2 * Complex.I * (∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t))
            * (∑ s ∈ S, (starRingEnd ℂ) (x s) * Complex.exp (↑(lam s) : ℂ) * t)) := by
  intro h
  have h0 := h {0} (fun _ => 0) (fun _ => 1) 1
  simp at h0

/-- Concrete counterexample refuting `LEAF_integral_bound`:
`S = {0}`, `lam = 1 / 100`, `δ = 1`, `x = 1`.
The spacing and monotonicity hypotheses are vacuous on a singleton and `δ 0 = 1 > 0`.
The LHS integral equals `∫₀^∞ exp(-t/50) dt = 50`, while the RHS is `3 * π / 4 < 3`. -/
theorem LEAF_integral_bound_false :
    ¬ (∀ (S : Finset ℕ) (lam δ : ℕ → ℝ) (x : ℕ → ℂ),
        (∀ r ∈ S, 0 < δ r) →
        (∀ r ∈ S, ∀ s ∈ S, r ≠ s → δ r ≤ |lam r - lam s|) →
        (∀ r s, r ∈ S → s ∈ S → r < s → lam r < lam s) →
        ∫ (t : ℝ) in Set.Ici (0 : ℝ), ‖(∑ r ∈ S, x r * Complex.exp (-(↑(lam r) : ℂ) * t))‖ ^ 2 ∂volume ≤
          (3 * Real.pi / 4 : ℝ) * ∑ r ∈ S, ‖x r‖ ^ 2 / δ r) := by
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

end LeanLab.BHP1997.DecompF7577Refute
