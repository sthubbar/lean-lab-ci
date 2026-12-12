/-
Montgomery and Vaughan 1974 page 75 Corollary 3 and P0069 page 52 display 5.21.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Task795HilbertMatrix
import LeanLab.BHP1997.SPLIT_leaf_521_mvt

namespace LeanLab.BHP1997.Task795

open Complex
open scoped BigOperators

/-- Montgomery and Vaughan 1974 page 75 Corollary 3 for a symmetric interval.
The main term has coefficient twice the half length. The absolute error has coefficient
six pi with the elementary choice of lower gaps one over twice the index. -/
theorem dirichlet_mean_value_error (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ)
    (hS : ∀ n ∈ S, 1 ≤ n) :
    |(∫ t in (-T)..T, ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2) -
      2 * T * ∑ n ∈ S, ‖a n‖ ^ 2| ≤ 6 * Real.pi * ∑ n ∈ S, n * ‖a n‖ ^ 2 := by
  let phase (U : ℝ) (n : ℕ) : ℂ := a n * cexp (I * U * Real.log n)
  let H (U : ℝ) : ℂ := ∑ r ∈ S, ∑ s ∈ S.erase r,
    phase U r * (starRingEnd ℂ) (phase U s) / ((Real.log r - Real.log s : ℝ) : ℂ)
  let energy : ℝ := ∑ n ∈ S, n * ‖a n‖ ^ 2
  have hH (U : ℝ) : ‖H U‖ ≤ 3 * Real.pi * energy := by
    have hδ (r : ℕ) (hr : r ∈ S) : (0 : ℝ) < 1 / (2 * (r : ℝ)) := by
      have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r from hS r hr)
      positivity
    have hgap (r : ℕ) (hr : r ∈ S) (s : ℕ) (hs : s ∈ S) (hne : r ≠ s) :
        1 / (2 * (r : ℝ)) ≤ |Real.log r - Real.log s| :=
      SPLITLeaf521MVT.log_nat_spacing (hS s hs) (hS r hr) hne
    have hphase (r : ℕ) : ‖phase U r‖ = ‖a r‖ := by
      dsimp only [phase]
      rw [norm_mul, Complex.norm_exp]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      simp
    have hterms (r : ℕ) (hr : r ∈ S) :
        ‖phase U r‖ ^ 2 / (1 / (2 * (r : ℝ))) = 2 * (r * ‖a r‖ ^ 2) := by
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from Nat.ne_of_gt (hS r hr))
      rw [hphase]
      field_simp [hr0]
    have h := mv_hilbert_inequality S (fun r => Real.log r) (fun r => 1 / (2 * (r : ℝ))) (phase U) hδ hgap
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum] at h
    calc
      ‖H U‖ ≤ 3 * Real.pi / 2 * (2 * energy) := h
      _ = 3 * Real.pi * energy := by ring
  let M : ℝ := ∫ t in (-T)..T, ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2
  let M₀ : ℝ := 2 * T * ∑ n ∈ S, ‖a n‖ ^ 2
  have hneg (r : ℕ) : I * ((-T : ℝ) : ℂ) * Real.log r = -(I * T * Real.log r) := by
    push_cast
    ring
  have hM : (M : ℂ) = (M₀ : ℂ) + (H T - H (-T)) / I := by
    simpa only [M, M₀, H, phase, hneg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sum] using SPLITLeaf521MVT.mvt_integral_expansion S a T hS
  have hdiff : ((M - M₀ : ℝ) : ℂ) = (H T - H (-T)) / I := by
    rw [Complex.ofReal_sub, hM, add_sub_cancel_left]
  calc
    _ = ‖((M - M₀ : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖H T - H (-T)‖ := by rw [hdiff, norm_div, Complex.norm_I, div_one]
    _ ≤ ‖H T‖ + ‖H (-T)‖ := norm_sub_le _ _
    _ ≤ 6 * Real.pi * energy := by linarith [hH T, hH (-T)]

/-- P0069 page 52 display 5.21, the exact cited Dirichlet polynomial mean value input.
Montgomery and Vaughan 1974 page 75 Corollary 3 gives the absolute error form. -/
theorem leaf521_dirichlet_mvt :
    ∃ C : ℝ, ∀ (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ), 0 ≤ T → (∀ n ∈ S, 1 ≤ n) →
      ∫ t in (-T)..T, ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 ≤
        ∑ n ∈ S, (2 * T + C * n) * ‖a n‖ ^ 2 := by
  refine ⟨6 * Real.pi, fun S a T _ hS => ?_⟩
  have h := (le_abs_self _).trans (dirichlet_mean_value_error S a T hS)
  have hsplit : (∑ n ∈ S, (2 * T + 6 * Real.pi * n) * ‖a n‖ ^ 2) =
      2 * T * (∑ n ∈ S, ‖a n‖ ^ 2) + 6 * Real.pi * ∑ n ∈ S, n * ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [hsplit]
  linarith

end LeanLab.BHP1997.Task795
