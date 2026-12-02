/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.Vinogradov.Count
import LeanLab.Tolev2009.DivisorMoment

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.Vinogradov LeanLab.Tolev2009.DivisorMoment
open scoped BigOperators

/-- Liu and Zhan 1997 page 381 display 12, used for P0088 page 10
Lemma 3.2. The squared reciprocal phase count with a squared divisor
weight is bounded by the fourth divisor moment and the unweighted
reciprocal phase count. -/
theorem weighted_rational_count_sq (N : ℕ) (hlog : 1 ≤ Real.log N) (K : ℝ) (hK : 0 ≤ K)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : IsCoprime a (q : ℤ)) {α : ℝ}
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G K (α * n)) ^ 2 ≤
      ((2 : ℝ) ^ (15 : ℕ) * N * Real.log N ^ (15 : ℕ)) *
        (K * ((N : ℝ) / q + 1) * (4 * K + q * (1 + Real.log q))) := by
  have hG (n : ℕ) : 0 ≤ G K (α * n) := G_nonneg hK _
  have hGsq : (∑ n ∈ Finset.Icc 1 N, G K (α * n) ^ 2) ≤
      K * ((N : ℝ) / q + 1) * (4 * K + q * (1 + Real.log q)) := calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, K * G K (α * n) := by
      apply Finset.sum_le_sum
      intro n _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (G_le _ _) (hG n)
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc]
      exact mul_le_mul_of_nonneg_left (sum_G_le hq hcop hα N hK) hK
  have hRight := (Finset.sum_nonneg (fun n (_ : n ∈ Finset.Icc 1 N) =>
    sq_nonneg (G K (α * n)))).trans hGsq
  calc
    _ ≤ (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 4) *
        ∑ n ∈ Finset.Icc 1 N, G K (α * n) ^ 2 := by
      have hPow : (∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ (2 : ℕ)) ^ (2 : ℕ)) =
          ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (4 : ℕ) :=
        Finset.sum_congr rfl (fun n _ => by ring)
      rw [← hPow]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
        (fun n => (n.divisors.card : ℝ) ^ 2) (fun n => G K (α * n))
    _ ≤ _ := mul_le_mul (fourth_moment_log N hlog) hGsq
      (Finset.sum_nonneg (fun n _ => sq_nonneg (G K (α * n))))
      (by positivity)

end LeanLab.KumchevLiu2007.BlockSplit628
