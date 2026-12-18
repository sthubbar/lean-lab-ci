/-
Perelli 1996, page 479. Logarithmic windows in Theorems 1 and 2.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Perelli1996.Section3

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical

/-- LEAF. Perelli page 479, final remark applied to Theorem 1.
A suitable logarithmic power replaces the positive power increment
at the lower end of the window. -/
theorem theorem1_logarithmic_window (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, Delta F n ^ 2 ≤ K * H * N ^ 2 * Real.log N ^ (-A) := by
  sorry

/-- LEAF. Perelli page 479, final remark applied to Theorem 2.
A suitable logarithmic power replaces the power increments in the
lower and upper limits of the window. -/
theorem theorem2_logarithmic_window (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      |(∑ n ∈ win F N H, R (Fv F n).toNat) - averageConstant F * H * N| ≤
        K * H * N * Real.log N ^ (-A) := by
  sorry

/-- Perelli pages 478 and 479, Corollary 1 and the final remark.
The logarithmic version of Theorem 1 gives the exceptional count by
applying the mean square bound with three times the target exponent.
CONDITIONAL ON the logarithmic version of Theorem 1. -/
theorem corollary1a_logarithmic_window (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (((win F N H).filter (fun n => N * Real.log N ^ (-A) < |Delta F n|)).card : ℝ) ≤
        K * H * Real.log N ^ (-A) := by
  classical
  obtain ⟨D, K, N₀, hD, hK, hN₀, hmean⟩ :=
    theorem1_logarithmic_window F hF (3 * A) (by positivity)
  refine ⟨D, K, N₀, hD, hK, hN₀, ?_⟩
  intro N H hN hlo hhi
  have hN3 := hN₀.trans hN
  have hNpos : 0 < N := by linarith
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by linarith)
  let t := N * L ^ (-A)
  let bad := (win F N H).filter (fun n => t < |Delta F n|)
  have ht : 0 < t := by dsimp [t]; positivity
  have hpoint (n : ℕ) (hn : n ∈ bad) : t ^ 2 ≤ Delta F n ^ 2 := by
    have hh : t < |Delta F n| := (Finset.mem_filter.mp hn).2
    simpa only [sq_abs] using pow_le_pow_left₀ ht.le hh.le 2
  have hcount := Finset.card_nsmul_le_sum bad (fun n => Delta F n ^ 2) (t ^ 2) hpoint
  rw [nsmul_eq_mul] at hcount
  have hsub : ∑ n ∈ bad, Delta F n ^ 2 ≤
      ∑ n ∈ win F N H, Delta F n ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hsplit : t ^ 2 * L ^ (-A) = N ^ 2 * L ^ (-(3 * A)) := by
    calc
      _ = N ^ 2 * (L ^ (-A) * L ^ (-A) * L ^ (-A)) := by dsimp [t]; ring
      _ = _ := by rw [← Real.rpow_add hL, ← Real.rpow_add hL]; congr 2; ring
  have hbound : (bad.card : ℝ) * t ^ 2 ≤ K * H * L ^ (-A) * t ^ 2 := by
    calc
      _ ≤ K * H * N ^ 2 * L ^ (-(3 * A)) := hcount.trans (hsub.trans (hmean N H hN hlo hhi))
      _ = _ := by
        rw [show K * H * N ^ 2 * L ^ (-(3 * A)) =
          K * H * (N ^ 2 * L ^ (-(3 * A))) by ring, ← hsplit]
        ring
  have hresult := le_of_mul_le_mul_right hbound (sq_pos_of_pos ht)
  simpa only [bad, t] using hresult

end LeanLab.Perelli1996.LogarithmicWindows
