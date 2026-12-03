/-
P0088 page 10 and page 11, display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. Class MEDIUM. P0088 page 10 Lemma 3.2 and page 11 display 42.
This is the Type II mean square for a first coefficient bounded by one
and a second coefficient bounded by the divisor count. Write it by product
and divisor. The source is Liu and Zhan 1997 pages 381 and 382, Lemma 3.1. -/
theorem upper_half_type_two (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w v : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) → (∀ k, ‖v k‖ ≤ (k.divisors.card : ℝ)) →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
              w d * v (n / d)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  -- The lower-half case of display 42 on page 11 is the same Type II mean
  -- square, with the weaker coefficient bound only away from zero and with
  -- the threshold 3 in place of 2. It is proved in
  -- `SPLIT_lower_half_type_two`, so this leaf follows by instantiation.
  obtain ⟨B0, hB0, hstep⟩ := lower_half_type_two A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, hmain⟩ := hstep B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα w v hw hv M hM hMV
  set b : ℕ → ℂ := fun k => if k = 0 then 0 else v k with hbdef
  have hbnd : ∀ k : ℕ, k ≠ 0 → ‖b k‖ ≤ (k.divisors.card : ℝ) := by
    intro k hk
    simp only [hbdef, if_neg hk]
    exact hv k
  refine (le_of_eq ?_).trans (hmain x y hx hxy hyx α q a hcop hqL hqU hα w b hw hbnd M hM hMV)
  refine intervalIntegral.integral_congr fun t ht => ?_
  have hsum :
      (∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
          w d * v (n / d)) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
      ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
          w d * b (n / d)) *
          fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hquot : ∀ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
        n / d ≠ 0 := by
      intro d hd
      have hdiv : d ∈ n.divisors := (Finset.mem_filter.mp hd).1
      exact Nat.ne_of_gt (Nat.div_pos (Nat.divisor_le hdiv) (Nat.pos_of_mem_divisors hdiv))
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [hbdef, if_neg (hquot d hd)]
  rw [hsum]

end LeanLab.KumchevLiu2007.BlockSplit628
