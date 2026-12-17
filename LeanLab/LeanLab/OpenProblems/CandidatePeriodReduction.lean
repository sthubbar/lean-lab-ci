import LeanLab.OpenProblems.Erdos273
import LeanLab.OpenProblems.ReciprocalCandidates

/-!
# Passing the Erdős 273 reciprocal test to a larger period

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.
The public search update of 28 September 2026 uses divisibility to reduce the search
below a cutoff to its upper half.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Erdos273

theorem eligible_reciprocal_mono {L M : ℕ} (hM : M ≠ 0) (hLM : L ∣ M) :
    (∑ d ∈ L.divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) ≤
      ∑ d ∈ M.divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d := by
  have hsub := Finset.filter_subset_filter (fun d : ℕ => (d + 1).Prime ∧ 4 ≤ d)
    (Nat.divisors_subset_of_dvd hM hLM)
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)

theorem candidate_multiple_upper_half {L X : ℕ} (hL : 0 < L) (hLX : L < X)
    (hrecip : (1 : ℚ) ≤
      ∑ d ∈ L.divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d) :
    ∃ M : ℕ, L ∣ M ∧ X ≤ 2 * M ∧ M < X ∧
      (1 : ℚ) ≤ ∑ d ∈ M.divisors.filter (fun d => (d + 1).Prime ∧ 4 ≤ d), (1 : ℚ) / d := by
  let M := L * ((X - 1) / L)
  have hdiv : L ∣ M := dvd_mul_right _ _
  have hsplit : M + (X - 1) % L = X - 1 := Nat.div_add_mod _ _
  have hrem := Nat.mod_lt (X - 1) hL
  have hquot : 1 ≤ (X - 1) / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have hle : L ≤ M := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left L hquot
  have hM : M ≠ 0 := by omega
  exact ⟨M, hdiv, by omega, by omega, hrecip.trans (eligible_reciprocal_mono hM hdiv)⟩

open LeanLab.OpenProblems.Feed1122DecompJ1235Split

set_option maxRecDepth 20000 in
theorem recorded_candidate_band_counts :
    candidates.countP (fun L => decide (1000000 ≤ L ∧ L < 2000000)) = 105 ∧
    candidates.countP (fun L => decide (2000000 ≤ L ∧ L < 4000000)) = 213 ∧
    candidates.countP (fun L => decide (4000000 ≤ L ∧ L < 8000000)) = 420 := by
  decide +kernel

end LeanLab.OpenProblems.Erdos273
