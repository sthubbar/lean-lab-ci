/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_support_product

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex
open scoped BigOperators Classical

/-- Liu and Zhan 1997 page 382 after display 13, applied to P0088 page 10
Lemma 3.2. Reindex the finite triangular overlap of one progression
by its two quotient indices. The quotient support retains both ends
of the original square-root window. -/
theorem type_two_overlap_quotient (x M y α : ℝ) (hx : 0 < x) (hM : 0 < M)
    (m : ℕ) (hm : M ≤ (m : ℝ)) (b : ℕ → ℂ) :
    let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
    let U := Finset.Icc 1 ⌊2 * Real.sqrt x / M⌋₊
    let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
    let f (n : ℕ) := if m ∣ n ∧ x < (n : ℝ) ^ 2 then b (n / m) * phase n else 0
    let g (n : ℕ) := if Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
      then b n * phase (m * n) else 0
    let h (n k : ℕ) := max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|)
    (∑ n ∈ S, ∑ k ∈ S, h n k * (f n * (starRingEnd ℂ) (f k)).re) =
      ∑ n ∈ U, ∑ k ∈ U, h (m * n) (m * k) * (g n * (starRingEnd ℂ) (g k)).re := by
  dsimp only
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let U := Finset.Icc 1 ⌊2 * Real.sqrt x / M⌋₊
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let P (n : ℕ) := m ∣ n ∧ x < (n : ℝ) ^ 2
  let Q (n : ℕ) := Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * n ≤ Real.sqrt (3 * x)
  let f (n : ℕ) := if P n then b (n / m) * phase n else 0
  let g (n : ℕ) := if Q n then b n * phase (m * n) else 0
  let h (n k : ℕ) := max 0 (y - |(n : ℝ) ^ 2 - (k : ℝ) ^ 2|)
  let F (n k : ℕ) := h n k * (f n * (starRingEnd ℂ) (f k)).re
  let H (n k : ℕ) := h (m * n) (m * k) * (g n * (starRingEnd ℂ) (g k)).re
  change (∑ n ∈ S, ∑ k ∈ S, F n k) = ∑ n ∈ U, ∑ k ∈ U, H n k
  have hm0 : 0 < m := by exact_mod_cast (hM.trans_le hm)
  have hImage : S.filter P = (U.filter Q).image (fun n => m * n) :=
    type_two_support_product x M hx hM m hm
  have hInject : ∀ a ∈ U.filter Q, ∀ b ∈ U.filter Q, m * a = m * b → a = b :=
    fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left hm0
  have hMap (n : ℕ) (hn : n ∈ U.filter Q) : f (m * n) = g n := by
    have hq := (Finset.mem_filter.mp hn).2
    have hlo : x < ((m * n : ℕ) : ℝ) ^ 2 := by
      rw [Nat.cast_mul, ← Real.sq_sqrt hx.le]
      exact pow_lt_pow_left₀ hq.1 (Real.sqrt_nonneg _) (by decide)
    simp only [f, g, hq, P, dvd_mul_right, hlo, and_self, ite_true, Nat.mul_div_cancel_left n hm0]
  have hF0 (n k : ℕ) (hn : ¬P n) : F n k = 0 := by simp [F, f, hn]
  have hF1 (n k : ℕ) (hk : ¬P k) : F n k = 0 := by simp [F, f, hk]
  have hH0 (n k : ℕ) (hn : ¬Q n) : H n k = 0 := by simp [H, g, hn]
  have hH1 (n k : ℕ) (hk : ¬Q k) : H n k = 0 := by simp [H, g, hk]
  calc
    _ = ∑ n ∈ S.filter P, ∑ k ∈ S, F n k := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn hn'
      have hp : ¬P n := fun hp => hn' (Finset.mem_filter.mpr ⟨hn, hp⟩)
      simp [hF0 _ _ hp]
    _ = ∑ n ∈ S.filter P, ∑ k ∈ S.filter P, F n k := by
      apply Finset.sum_congr rfl
      intro n _
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hk'
      exact hF1 n k (fun hp => hk' (Finset.mem_filter.mpr ⟨hk, hp⟩))
    _ = ∑ n ∈ U.filter Q, ∑ k ∈ U.filter Q, F (m * n) (m * k) := by
      rw [hImage, Finset.sum_image hInject]
      exact Finset.sum_congr rfl (fun n _ => Finset.sum_image hInject)
    _ = ∑ n ∈ U.filter Q, ∑ k ∈ U.filter Q, H n k := by
      refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
      simp only [F, H, hMap n hn, hMap k hk]
    _ = ∑ n ∈ U.filter Q, ∑ k ∈ U, H n k := by
      refine Finset.sum_congr rfl fun n _ => Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro k hk hk'
      exact hH1 n k (fun hq => hk' (Finset.mem_filter.mpr ⟨hk, hq⟩))
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn hn'
      have hq : ¬Q n := fun hq => hn' (Finset.mem_filter.mpr ⟨hn, hq⟩)
      simp [hH0 _ _ hq]

end LeanLab.KumchevLiu2007.BlockSplit628
