/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Tolev2009.DivisorMoment

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.Tolev2009.DivisorMoment
open scoped BigOperators

/-- Liu and Zhan 1997 page 381 display 10, used for P0088 page 10
Lemma 3.2 in the divisor-count coefficient case. For exponent two,
the bound follows from the fourth divisor moment on the doubled range. -/
theorem shifted_divisor_square_correlation (N r : ℕ) (hN : 2 ≤ N) (hr : r ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * ((n + r).divisors.card : ℝ) ^ 2) ≤
      (2 : ℝ) ^ (16 : ℕ) * N * Real.log (2 * (N : ℝ)) ^ (15 : ℕ) := by
  let f (n : ℕ) := (n.divisors.card : ℝ) ^ 4
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have h₁ : ∑ n ∈ Finset.Icc 1 N, f n ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      (fun n _ _ => hf n)
  have h₂ : ∑ n ∈ Finset.Icc 1 N, f (n + r) ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n := by
    rw [← Finset.sum_image (f := f) (g := fun n : ℕ => n + r)
      (by intro m _ n _ h; exact Nat.add_right_cancel h)]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hf n)
    intro n hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlog : 1 ≤ Real.log ((2 * N : ℕ) : ℝ) := by
    have hN' : (4 : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 * N by omega)
    exact (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (f n + f (n + r)) / 2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      dsimp [f]
      nlinarith [sq_nonneg ((n.divisors.card : ℝ) ^ 2 - ((n + r).divisors.card : ℝ) ^ 2)]
    _ = ((∑ n ∈ Finset.Icc 1 N, f n) + ∑ n ∈ Finset.Icc 1 N, f (n + r)) / 2 := by
      simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n := by linarith
    _ ≤ _ := by
      have h := fourth_moment_log (2 * N) hlog
      push_cast at h
      exact h.trans_eq (by ring)

end LeanLab.KumchevLiu2007.BlockSplit628
