/-
P0069 page 53. CODEX task712.
An auxiliary counting estimate for the repeated prime contribution.
The estimate allows every square divisor above the threshold, so it also bounds prime squares.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.Task712
open Classical Finset

/-- Page 53, auxiliary bound for the repeated prime error.
At most 2N/W positive integers up to N have a square divisor p squared with p greater than W.
The divisor p need not be prime. This is a derived counting estimate. -/
theorem large_square_factor_count (N : ℕ) (W : ℝ) (hW : 0 < W) :
    (((Finset.range (N + 1)).filter (fun m : ℕ =>
      m ≠ 0 ∧ ∃ p : ℕ, W < (p : ℝ) ∧ p ^ 2 ∣ m)).card : ℝ) ≤ 2 * N / W := by
  classical
  let P := Finset.Ioo ⌊W⌋₊ (N + 1)
  let M := fun p : ℕ => (Finset.range (N + 1)).filter (fun m => m ≠ 0 ∧ p ^ 2 ∣ m)
  have hsub : (Finset.range (N + 1)).filter (fun m : ℕ =>
      m ≠ 0 ∧ ∃ p : ℕ, W < (p : ℝ) ∧ p ^ 2 ∣ m) ⊆ P.biUnion M := by
    intro m hm
    obtain ⟨hmN, hm0, p, hpW, hpm⟩ := Finset.mem_filter.mp hm
    have hpd : p ∣ m := by
      exact (dvd_mul_right p p).trans (by simpa only [pow_two] using hpm)
    have hpN : p ≤ N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpd).trans
      (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hmN)
    exact Finset.mem_biUnion.mpr ⟨p,
      Finset.mem_Ioo.mpr ⟨(Nat.floor_lt hW.le).mpr hpW, by omega⟩,
      Finset.mem_filter.mpr ⟨hmN, hm0, hpm⟩⟩
  calc
    _ ≤ ((P.biUnion M).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((∑ p ∈ P, (M p).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ = ∑ p ∈ P, ((N / p ^ 2 : ℕ) : ℝ) := by
      simp only [Nat.cast_sum, M, Nat.card_multiples']
    _ ≤ ∑ p ∈ P, (N : ℝ) / (p : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro p _
      exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := N) (n := p ^ 2))
    _ = (N : ℝ) * ∑ p ∈ P, ((p : ℝ) ^ 2)⁻¹ := by
      simp only [div_eq_mul_inv, Finset.mul_sum]
    _ ≤ (N : ℝ) * (2 / ((⌊W⌋₊ : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le ⌊W⌋₊ (N + 1)) (Nat.cast_nonneg N)
    _ ≤ (N : ℝ) * (2 / W) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) hW (Nat.lt_floor_add_one W).le)
      (Nat.cast_nonneg N)
    _ = 2 * N / W := by ring

end LeanLab.BHP1997.Task712
