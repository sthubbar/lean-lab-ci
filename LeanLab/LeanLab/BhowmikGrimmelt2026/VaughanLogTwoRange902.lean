/-
The end ranges for the log squared variant of P0029 display 4.8 on page 16.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp84

namespace LeanLab.BhowmikGrimmelt2026

/-- The trivial prime sum estimate pays the log squared bound when the
modulus is at most log squared N or at least N divided by log squared N. -/
theorem ssum_log_two_end_ranges902 (N q : ℕ) (hN : 2 ≤ N) (hq : 1 ≤ q) (α : ℝ)
    (hedge : (q : ℝ) ≤ Real.log N ^ 2 ∨ (N : ℝ) ≤ q * Real.log N ^ 2) :
    ‖Ssum N α‖ ≤ ((N : ℝ) / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (N * q)) * Real.log N ^ 2 := by
  let L := Real.log (N : ℝ)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNpow := Real.rpow_nonneg hN0 (4 / 5 : ℝ)
  have hfirst : 0 ≤ (N : ℝ) / Real.sqrt q := div_nonneg hN0 (Real.sqrt_nonneg _)
  have hmain : (N : ℝ) / L ≤ (N : ℝ) / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (N * q) := by
    rcases hedge with hsmall | hlarge
    · have hs : Real.sqrt q ≤ L := Real.sqrt_le_iff.mpr ⟨hL.le, hsmall⟩
      have := div_le_div_of_nonneg_left hN0 (Real.sqrt_pos.mpr hqpos) hs
      linarith [Real.sqrt_nonneg ((N : ℝ) * q)]
    · have hs : ((N : ℝ) / L) ^ 2 ≤ (N : ℝ) * q := by
        rw [div_pow, div_le_iff₀ (by positivity : 0 < L ^ 2)]
        have hm := mul_le_mul_of_nonneg_left hlarge hN0
        convert hm using 1 <;> ring
      linarith [Real.le_sqrt_of_sq_le hs]
  calc
    ‖Ssum N α‖ ≤ (N : ℝ) * Real.log N := ssum_log_bound84 N α
    _ = ((N : ℝ) / L) * L ^ 2 := by change (N : ℝ) * L = _; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hmain (sq_nonneg L)

/-- The exact log squared estimate follows from its restriction to the
central modulus range. The end ranges require only the trivial prime sum
bound. The central range remains an explicit premise. -/
theorem vaughan_log_two_of_central_range902
    (hcentral : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N →
      Real.log N ^ 2 < (q : ℝ) → (q : ℝ) * Real.log N ^ 2 < N →
      ∀ (a : ℤ), Int.gcd a q = 1 → ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
        ‖Ssum N α‖ ≤ C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
          Real.log N ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N → ∀ (a : ℤ), Int.gcd a q = 1 →
      ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
        ‖Ssum N α‖ ≤ C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
          Real.log N ^ 2 := by
  obtain ⟨C, hC, hmid⟩ := hcentral
  refine ⟨max C 1, hC.trans (le_max_left _ _), ?_⟩
  intro N q hN hq hqN a ha α hα
  let A := N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  by_cases hedge : (q : ℝ) ≤ Real.log N ^ 2 ∨ (N : ℝ) ≤ q * Real.log N ^ 2
  · have h := ssum_log_two_end_ranges902 N q hN hq α hedge
    have hC₁ : A ≤ max C 1 * A := le_mul_of_one_le_left hA (le_max_right _ _)
    exact h.trans (mul_le_mul_of_nonneg_right hC₁ (sq_nonneg _))
  · rw [not_or] at hedge
    exact (hmid N q hN hq hqN (lt_of_not_ge hedge.1) (lt_of_not_ge hedge.2) a ha α hα).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) (sq_nonneg _))

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.ssum_log_two_end_ranges902
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log_two_of_central_range902
