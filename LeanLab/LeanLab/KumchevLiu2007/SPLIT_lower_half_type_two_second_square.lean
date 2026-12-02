/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_symmetric_shift

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex
open scoped BigOperators

/-- Liu and Zhan 1997 page 382 after the second Cauchy step, used in
P0088 page 10 Lemma 3.2. Opening the squares in the first variable
gives a diagonal contribution and twice the sum of cross bounds. -/
theorem type_two_second_square_le (D R K : ℕ) (A : ℕ → ℕ → ℕ → ℂ)
    (hA0 : ∀ r n, A 0 r n = 0) (B : ℝ) (hB : ∀ m r n, ‖A m r n‖ ^ 2 ≤ B)
    (G : ℕ → ℕ → ℕ → ℝ) (hG0 : ∀ m k r, 0 ≤ G m k r)
    (hG : ∀ m ∈ Finset.Icc 1 D, ∀ k ∈ Finset.Icc 1 D, ∀ r ∈ Finset.Icc 1 R, m + k ≤ D →
      ‖∑ n ∈ Finset.Icc 1 K, A (m + k) r n * (starRingEnd ℂ) (A m r n)‖ ≤ G m k r) :
    (∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K, ‖∑ m ∈ Finset.Icc 1 D, A m r n‖ ^ 2) ≤
      (D : ℝ) * R * K * B + 2 * ∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R, G m k r := by
  let S := Finset.Icc 1 D
  let T := Finset.Icc 1 K
  let U := Finset.Icc 1 R
  let P (r n a b : ℕ) := (A a r n * (starRingEnd ℂ) (A b r n)).re
  have hNorm (z : ℂ) : (z * (starRingEnd ℂ) z).re = ‖z‖ ^ 2 := by
    rw [Complex.sq_norm]
    simpa using congrArg Complex.re (Complex.mul_conj z)
  have hSym (r n a b : ℕ) : P r n a b = P r n b a := by
    simp [P, Complex.mul_re, mul_comm]
  have hPair (r n : ℕ) :
      ‖∑ m ∈ S, A m r n‖ ^ 2 =
        (∑ m ∈ S, ‖A m r n‖ ^ 2) +
          2 * ∑ k ∈ S, ∑ m ∈ S, if m + k ≤ D then P r n (m + k) m else 0 := by
    rw [← hNorm, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, Complex.re_sum]
    have hSplit := type_two_symmetric_shift_split D (P r n) (hSym r n)
      (by intro m; simp [P, hA0])
    change (∑ a ∈ S, ∑ b ∈ S, P r n a b) = _
    rw [hSplit]
    simp only [P, hNorm, Finset.mul_sum]
    rfl
  let V (r n k m : ℕ) := if m + k ≤ D then P r n (m + k) m else 0
  have hSwap (r : ℕ) :
      (∑ n ∈ T, ∑ k ∈ S, ∑ m ∈ S, V r n k m) =
        ∑ k ∈ S, ∑ m ∈ S, ∑ n ∈ T, V r n k m := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  have hCross (r : ℕ) (hr : r ∈ U) :
      (∑ k ∈ S, ∑ m ∈ S, ∑ n ∈ T, V r n k m) ≤ ∑ k ∈ S, ∑ m ∈ S, G m k r := by
    apply Finset.sum_le_sum
    intro k hk
    apply Finset.sum_le_sum
    intro m hm
    by_cases hmk : m + k ≤ D
    · simp only [V, hmk, ite_true, P, ← Complex.re_sum]
      exact (Complex.re_le_norm _).trans (hG m hm k hk r hr hmk)
    · simpa only [V, hmk, ite_false, Finset.sum_const_zero] using hG0 m k r
  have hCardS : S.card = D := by simp [S, Nat.card_Icc]
  have hCardT : T.card = K := by simp [T, Nat.card_Icc]
  have hCardU : U.card = R := by simp [U, Nat.card_Icc]
  have hSlice (r : ℕ) (hr : r ∈ U) :
      (∑ n ∈ T, ‖∑ m ∈ S, A m r n‖ ^ 2) ≤
        (D : ℝ) * K * B + 2 * ∑ k ∈ S, ∑ m ∈ S, G m k r := by
    simp_rw [hPair, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ n ∈ T, ∑ m ∈ S, ‖A m r n‖ ^ 2) +
      2 * (∑ n ∈ T, ∑ k ∈ S, ∑ m ∈ S, V r n k m) ≤ _
    rw [hSwap]
    apply add_le_add
    · calc
        _ ≤ ∑ n ∈ T, ∑ m ∈ S, B :=
          Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun m _ => hB m r n))
        _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, hCardS, hCardT]; ring
    · exact mul_le_mul_of_nonneg_left (hCross r hr) (by norm_num)
  calc
    _ ≤ ∑ r ∈ U, ((D : ℝ) * K * B + 2 * ∑ k ∈ S, ∑ m ∈ S, G m k r) :=
      Finset.sum_le_sum hSlice
    _ = (D : ℝ) * R * K * B + 2 * ∑ r ∈ U, ∑ k ∈ S, ∑ m ∈ S, G m k r := by
      have hPack :
          (∑ r ∈ U, 2 * (∑ k ∈ S, ∑ m ∈ S, G m k r)) =
            2 * ∑ r ∈ U, ∑ k ∈ S, ∑ m ∈ S, G m k r := by rw [Finset.mul_sum]
      rw [Finset.sum_add_distrib, hPack, Finset.sum_const, hCardU, nsmul_eq_mul]
      ring
    _ = _ := by
      have heq : (∑ r ∈ U, ∑ k ∈ S, ∑ m ∈ S, G m k r) =
          ∑ m ∈ S, ∑ k ∈ S, ∑ r ∈ U, G m k r := by
        rw [Finset.sum_comm (s := U)]
        trans ∑ k ∈ S, ∑ m ∈ S, ∑ r ∈ U, G m k r
        · exact Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
        · exact Finset.sum_comm
      rw [heq]

end LeanLab.KumchevLiu2007.BlockSplit628
