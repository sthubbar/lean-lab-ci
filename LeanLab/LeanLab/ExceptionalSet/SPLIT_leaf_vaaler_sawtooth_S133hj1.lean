import LeanLab.ExceptionalSet.SPLIT_leaf_vaaler_sawtooth_S133base
import LeanLab.ExceptionalSet.Feed1122p3_S133_vaaler_hj1

/-!
Split of `leaf_vaaler_sawtooth_S133hj1` into a coefficient norm bound, a Fourier
identity for the explicit trigonometric polynomial, and its pointwise error
estimate.  The assembly theorem below recovers the sealed statement exactly.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553d

open Real Finset
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)

/-- LEAF: coefficient norm bound for the explicit trigonometric polynomial
coefficients on the range `|m| ≤ H`. -/
theorem leaf_vaaler_coeff_bound_S133hj1 (H : ℕ) (hH : 1 ≤ H) :
    ∀ m ∈ Finset.Icc (-(H : ℤ)) H,
      ‖(if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1))))‖ ≤ 1 := by
  exact LeanLab.ExceptionalSet.Decomp553b.vaaler_coeff_bound_natAbs940 H hH

/-- LEAF: Fourier identity expressing the degree `H` exponential sum with
the explicit coefficients as the trigonometric polynomial written with Fejer
kernels at the shifted points `k/(H+1)`. -/
theorem leaf_vaaler_identity_S133hj1 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    (∑ m ∈ Finset.Icc (-(H : ℤ)) H,
        (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t)) =
      (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ) := by
  sorry

/-- LEAF: pointwise error estimate for the trigonometric polynomial expression,
bounded by the Fejer kernel divided by `2(H+1)`. -/
theorem leaf_vaaler_error_bound_S133hj1 (H : ℕ) (hH : 1 ≤ H) (t : ℝ) :
    ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ)‖ ≤
      1 / (2 * ((H : ℝ) + 1)) *
        (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
          Real.cos (2 * π * j * t)) := by
  sorry

theorem leaf_vaaler_sawtooth_S133hj1_split : ∀ H : ℕ, 1 ≤ H →
    ∃ v : ℤ → ℂ, (∀ m, ‖v m‖ ≤ 1) ∧ ∀ t : ℝ,
      ‖(((Int.fract t - 1 / 2 : ℝ)) : ℂ) - ∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)‖ ≤
        1 / (2 * ((H : ℝ) + 1)) *
          (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) *
            Real.cos (2 * π * j * t)) := by
  intro H hH
  let v : ℤ → ℂ := fun m =>
    if m ∈ Finset.Icc (-(H : ℤ)) H then (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) else 0
  refine ⟨v, ?_, ?_⟩
  · intro m
    by_cases hm : m ∈ Finset.Icc (-(H : ℤ)) H
    · have hb := leaf_vaaler_coeff_bound_S133hj1 H hH m hm
      have hv : v m =
          (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) := by
        dsimp [v]; rw [if_pos hm]
      rw [hv]; exact hb
    · have hv : v m = 0 := by dsimp [v]; rw [if_neg hm]
      rw [hv]; norm_num
  · intro t
    have hid := leaf_vaaler_identity_S133hj1 H hH t
    have hV : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)) =
        (((1 / ((H : ℝ) + 1)) * (∑ k ∈ Finset.Icc (1 : ℕ) H, ((k : ℝ) / ((H : ℝ) + 1) - 1 / 2) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * (t - (k : ℝ) / ((H : ℝ) + 1)))))
      + 1 / (2 * π * ((H : ℝ) + 1)) * Real.sin (2 * π * ((H : ℝ) + 1) * t)
      - 1 / (2 * π) * (1 + 2 * ∑ j ∈ Finset.Icc (1 : ℕ) H, (1 - (j : ℝ) / ((H : ℝ) + 1)) * Real.cos (2 * π * j * t)) * Real.sin (2 * π * t) : ℝ) : ℂ) := by
      have hsum : (∑ m ∈ Finset.Icc (-(H : ℤ)) H, v m * eC ((m : ℝ) * t)) =
          ∑ m ∈ Finset.Icc (-(H : ℤ)) H,
            (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) * eC ((m : ℝ) * t) := by
        refine Finset.sum_congr rfl ?_
        intro m hm
        have hv : v m =
            (if m = 0 then (0 : ℂ) else Complex.I * ((1 - ((Int.natAbs m : ℕ) : ℝ) / ((H : ℝ) + 1)) * (Real.cos (π * (m : ℝ) / ((H : ℝ) + 1)) / Real.sin (π * (m : ℝ) / ((H : ℝ) + 1))) / (2 * ((H : ℝ) + 1)) + (((Int.natAbs (m + 1) : ℕ) : ℝ) - ((Int.natAbs (m - 1) : ℕ) : ℝ)) / (4 * π * ((H : ℝ) + 1)))) := by
          dsimp [v]; rw [if_pos hm]
        rw [hv]
      rw [hsum]
      exact hid
    rw [hV]
    exact leaf_vaaler_error_bound_S133hj1 H hH t
