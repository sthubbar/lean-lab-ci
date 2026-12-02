/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_shifted_divisor_moment

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

/-- Liu and Zhan 1997 page 382 after display 13, applied to P0088 page 10
Lemma 3.2. The second Cauchy step separates the shifted divisor weights
from the first-variable phase sum. The shift range contributes its
length times the uniform divisor correlation bound. -/
theorem type_two_shift_cauchy (K R : ℕ) (hK : 2 ≤ K) (hRK : R ≤ K)
    (b : ℕ → ℂ) (hb : ∀ n : ℕ, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ))
    (F : ℕ → ℕ → ℂ) :
    ‖∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K,
      b (n + r) * (starRingEnd ℂ) (b n) * F r n‖ ^ 2 ≤
      ((2 : ℝ) ^ (16 : ℕ) * K * R * Real.log (2 * (K : ℝ)) ^ (15 : ℕ)) *
        ∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K, ‖F r n‖ ^ 2 := by
  let S := (Finset.Icc 1 R) ×ˢ (Finset.Icc 1 K)
  let w (p : ℕ × ℕ) := ‖b (p.2 + p.1)‖ * ‖b p.2‖
  let f (p : ℕ × ℕ) := ‖F p.1 p.2‖
  let c (p : ℕ × ℕ) := b (p.2 + p.1) * (starRingEnd ℂ) (b p.2) * F p.1 p.2
  have hnorm (p : ℕ × ℕ) : ‖c p‖ = w p * f p := by simp [c, w, f]
  have hw (p : ℕ × ℕ) (hp : p ∈ S) :
      w p ^ 2 ≤ (p.2.divisors.card : ℝ) ^ 2 * ((p.2 + p.1).divisors.card : ℝ) ^ 2 := by
    have hn := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have h1 := hb p.2 (by omega)
    have h2 := hb (p.2 + p.1) (by omega)
    dsimp only [w]
    rw [mul_pow, mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2)
      (pow_le_pow_left₀ (norm_nonneg _) h2 2) (sq_nonneg _) (sq_nonneg _)
  have hWeights : (∑ p ∈ S, w p ^ 2) ≤
      (2 : ℝ) ^ (16 : ℕ) * K * R * Real.log (2 * (K : ℝ)) ^ (15 : ℕ) := calc
    _ ≤ ∑ p ∈ S, (p.2.divisors.card : ℝ) ^ 2 * ((p.2 + p.1).divisors.card : ℝ) ^ 2 :=
      Finset.sum_le_sum hw
    _ = ∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K,
        (n.divisors.card : ℝ) ^ 2 * ((n + r).divisors.card : ℝ) ^ 2 := by
      simp only [S, Finset.sum_product]
    _ ≤ ∑ r ∈ Finset.Icc 1 R, (2 : ℝ) ^ (16 : ℕ) * K *
        Real.log (2 * (K : ℝ)) ^ (15 : ℕ) := by
      exact Finset.sum_le_sum fun r hr =>
        shifted_divisor_square_correlation K r hK ((Finset.mem_Icc.mp hr).2.trans hRK)
    _ = _ := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
      ring
  have hReindex : (∑ p ∈ S, c p) =
      ∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K,
        b (n + r) * (starRingEnd ℂ) (b n) * F r n := by
    simp only [S, Finset.sum_product, c]
  rw [← hReindex]
  calc
    _ ≤ (∑ p ∈ S, w p * f p) ^ 2 := by
      simp_rw [← hnorm]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ p ∈ S, w p ^ 2) * ∑ p ∈ S, f p ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq S w f
    _ ≤ _ := by
      simp only [S, f, Finset.sum_product] at hWeights ⊢
      exact mul_le_mul_of_nonneg_right hWeights
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

end LeanLab.KumchevLiu2007.BlockSplit628
