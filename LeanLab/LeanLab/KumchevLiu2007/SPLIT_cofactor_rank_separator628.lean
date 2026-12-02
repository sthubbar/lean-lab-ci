/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

namespace LeanLab.KumchevLiu2007.BlockSplit628

/-- LEAF. Class EASY. P0088 page 10 Lemma 3.3 and page 12 Case 3.
This finite form removes one comparison of ranks. On ranks below two to
the power j, the strict comparison is a sum of products of bounded
functions. The sum of the absolute scalar weights is at most j.
Splitting both ranks at the midpoint isolates the off-diagonal rectangle.
A common sign on each half keeps the two diagonal rectangles. -/
theorem cofactor_rank_separator628 (j : ℕ) :
    ∃ cs : List (ℝ × (ℕ → ℝ) × (ℕ → ℝ)),
      (cs.map (fun c => |c.1|)).sum ≤ (j : ℝ) ∧
      (∀ c ∈ cs, ∀ n : ℕ, |c.2.1 n| ≤ 1 ∧ |c.2.2 n| ≤ 1) ∧
      ∀ a b : ℕ, a < 2 ^ j → b < 2 ^ j →
        (if a < b then 1 else 0 : ℝ) =
          (cs.map (fun c => c.1 * (c.2.1 a * c.2.2 b))).sum := by
  induction j with
  | zero =>
    refine ⟨[], by simp, by simp, ?_⟩
    intro a b ha hb
    have : a = b := by simp at ha hb; omega
    simp [this]
  | succ j ih =>
    obtain ⟨cs, hmass, hunit, hrepr⟩ := ih
    let N : ℕ := 2 ^ j
    let l (n : ℕ) : ℝ := if n < N then 1 else 0
    let u (n : ℕ) : ℝ := if n < N then 0 else 1
    let s (n : ℕ) : ℝ := if n < N then 1 else -1
    let r (n : ℕ) : ℕ := if n < N then n else n - N
    let cs0 := cs.map (fun c => ((1 / 2 : ℝ) * c.1, c.2.1 ∘ r, c.2.2 ∘ r))
    let cs1 := cs.map (fun c => ((1 / 2 : ℝ) * c.1,
      fun n => s n * c.2.1 (r n), fun n => s n * c.2.2 (r n)))
    have hs (n : ℕ) : |s n| = 1 := by
      dsimp [s]
      split_ifs <;> norm_num
    refine ⟨(1, l, u) :: (cs0 ++ cs1), ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        cs0, cs1, List.map_map, abs_one]
      simp only [Function.comp_def, abs_mul, abs_div, abs_one, Nat.abs_ofNat]
      norm_num [List.sum_map_mul_left]
      linarith
    · intro c hc n
      simp only [List.mem_cons, List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · dsimp [l, u]
        split_ifs <;> norm_num
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        exact hunit d hd (r n)
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
        simpa only [abs_mul, hs, one_mul] using hunit d hd (r n)
    · intro a b ha hb
      rw [pow_succ] at ha hb
      have harr (n : ℕ) (hn : n < N * 2) : r n < N := by
        dsimp [r]
        split_ifs <;> omega
      have hprev := hrepr (r a) (r b) (harr a ha) (harr b hb)
      have hsum0 :
          (cs0.map (fun c => c.1 * (c.2.1 a * c.2.2 b))).sum =
            (1 / 2 : ℝ) * (if r a < r b then 1 else 0) := by
        rw [hprev, ← List.sum_map_mul_left]
        dsimp [cs0]
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro c _
        simp only [Function.comp_apply]
        ring
      have hsum1 :
          (cs1.map (fun c => c.1 * (c.2.1 a * c.2.2 b))).sum =
            ((1 / 2 : ℝ) * s a * s b) * (if r a < r b then 1 else 0) := by
        rw [hprev, ← List.sum_map_mul_left]
        dsimp [cs1]
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro c _
        simp only [Function.comp_apply]
        ring
      simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append,
        one_mul, hsum0, hsum1]
      by_cases haN : a < N <;> by_cases hbN : b < N
      · simp only [l, u, s, r, haN, hbN, ite_true]
        split_ifs <;> norm_num
      · have hab : a < b := by omega
        simp only [l, u, s, r, haN, hbN, hab, ite_true, ite_false, mul_neg, mul_one]
        ring
      · have hab : ¬ a < b := by omega
        simp only [l, u, s, r, haN, hbN, hab, ite_true, ite_false, zero_mul, mul_one, zero_add]
        ring
      · have hiff : (a - N < b - N) = (a < b) := by
          apply propext
          omega
        simp only [l, u, s, r, haN, hbN, ite_false, zero_mul, zero_add, hiff]
        split_ifs <;> norm_num

end LeanLab.KumchevLiu2007.BlockSplit628
