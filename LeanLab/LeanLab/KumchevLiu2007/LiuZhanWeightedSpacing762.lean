/-
Liu and Zhan 1997 page 381 displays 11 and 12.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.LiuZhanDivisorMoments762
import LeanLab.PNTPort.Vinogradov.Count

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset Real LeanLab.PNTPort.Vinogradov LeanLab.PNTPort.LargeSieve

/-- Liu and Zhan 1997 page 381 display 12. Cauchy Schwarz combines the
divisor moment with rational spacing for the reciprocal distance cap. -/
theorem liu_zhan_weighted_spacing762 (c N : ℕ) (U : ℝ) (hU : 0 ≤ U)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (ha : IsCoprime a (q : ℤ)) {α : ℝ}
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    let g (t : ℝ) := if dist0 t = 0 then U else min U (1 / dist0 t)
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ c * g (α * n)) ^ 2 ≤
      ((N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * c) - 1 : ℕ)) *
        (U * (2 * ((N : ℝ) / q + 1) * (2 * U + q * (1 + Real.log q)))) := by
  intro g
  have hG (t : ℝ) : g t = 2 * G (U / 2) t := by
    dsimp only [g, G]
    split_ifs with ht
    · ring
    · rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      have h : 2 * (1 / (2 * dist0 t)) = 1 / dist0 t := by
        field_simp
      rw [h]
      congr 1
      ring
  have hgnn (n : ℕ) : 0 ≤ g (α * n) := by
    rw [hG]
    exact mul_nonneg (by norm_num) (G_nonneg (by positivity) _)
  have hgU (n : ℕ) : g (α * n) ≤ U := by
    rw [hG]
    linarith only [G_le (U / 2) (α * n)]
  have hDS : ∑ n ∈ Finset.Icc 1 N, g (α * n) ≤
      2 * ((N : ℝ) / q + 1) * (2 * U + q * (1 + Real.log q)) := by
    simp_rw [hG]
    rw [← Finset.mul_sum, mul_assoc, show 2 * U = 4 * (U / 2) by ring]
    exact mul_le_mul_of_nonneg_left (sum_G_le hq ha hα N (by positivity)) (by norm_num)
  have hquad :
      ∑ n ∈ Finset.Icc 1 N, g (α * n) ^ 2 ≤
        U * (2 * ((N : ℝ) / q + 1) * (2 * U + q * (1 + Real.log q))) := by
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, U * g (α * n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hgU n) (hgnn n)
      _ = U * ∑ n ∈ Finset.Icc 1 N, g (α * n) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hDS hU
  have hmom :
      ∑ n ∈ Finset.Icc 1 N, ((n.divisors.card : ℝ) ^ c) ^ 2 ≤
      (N : ℝ) * (1 + Real.log N) ^ (2 ^ (2 * c) - 1 : ℕ) := by
    simpa only [mul_comm (2 : ℕ) c, pow_mul] using liu_zhan_divisor_moment762 (2 * c) N
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg _
  exact (Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N)
    (fun n => (n.divisors.card : ℝ) ^ c) (fun n => g (α * n))).trans
      (mul_le_mul hmom hquad (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

end LeanLab.KumchevLiu2007.BlockSplit628
