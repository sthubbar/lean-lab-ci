import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_lemma23_1129
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Jutila pages 53 and 54. Product expansion and diagonal residue sum for
the weights in the bilinear form.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
noncomputable section

/-- Jutila page 54. The Möbius square reduces the coefficient sum to squarefree indices. -/
private theorem jutila_c_squarefree_task855 (R : ℝ) (q n : ℕ) :
    jutC1129 R q n =
      ∑ r ∈ (range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
        jutPsi1129 r n / (r : ℝ) := by
  classical
  rw [jutC1129]
  simp only [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hq : Nat.Coprime r q
  · by_cases hr : Squarefree r
    · have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hr
      rw [ite_eq_left hq, ite_eq_left ⟨hq, hr⟩, hμ, one_mul]
    · rw [ite_eq_left hq, ite_eq_right (fun h => hr h.2), ArithmeticFunction.moebius_eq_zero_of_not_squarefree hr]
      simp
  · simp [hq]

/-- Jutila pages 53 and 54. Lemma 2 expands the product of the two character weights. -/
theorem jutila_c_product_divisors_task855 (R : ℝ) (q q' n : ℕ) (hn : n ≠ 0) :
    jutC1129 R q n * jutC1129 R q' n =
      ∑ r ∈ (range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
        ∑ r' ∈ (range (⌊R⌋₊ + 1)).filter (fun r' => Nat.Coprime r' q' ∧ Squarefree r'),
          (∑ d ∈ n.divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d) / ((r : ℝ) * r') := by
  classical
  rw [jutila_c_squarefree_task855, jutila_c_squarefree_task855, sum_mul_sum]
  refine sum_congr rfl fun r hr => sum_congr rfl fun r' hr' => ?_
  rw [div_mul_div_comm, jutila_lemma2_psi1129 r r' n (mem_filter.mp hr).2.2 (mem_filter.mp hr').2.2 hn]

/-- Jutila pages 53 and 54. Lemma 3 makes the double residue sum diagonal. -/
theorem jutila_c_diagonal_task855 (R : ℝ) (q q' : ℕ) :
    (∑ r ∈ (range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
      ∑ r' ∈ (range (⌊R⌋₊ + 1)).filter (fun r' => Nat.Coprime r' q' ∧ Squarefree r'),
        (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) / ((r : ℝ) * r')) =
      ∑ r ∈ (range (⌊R⌋₊ + 1)).filter (fun r => (Nat.Coprime r q ∧ Squarefree r) ∧ Nat.Coprime r q'),
        (Nat.totient r : ℝ) / (r : ℝ) ^ 2 := by
  classical
  rw [sum_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro r hr
  by_cases hg : Nat.Coprime r q ∧ Squarefree r
  · simp only [hg, true_and]
    have hf (r' : ℕ) (hr' : r' ∈ (range (⌊R⌋₊ + 1)).filter (fun r' => Nat.Coprime r' q' ∧ Squarefree r')) :
        (∑ d ∈ (r * r').divisors, jutH1129 (fun p => 1 - (p : ℝ)) r r' d / d) / ((r : ℝ) * r') =
          if r' = r then (Nat.totient r : ℝ) / (r : ℝ) ^ 2 else 0 := by
      rw [jutila_lemma3_sum1129 r r' hg.2 (mem_filter.mp hr').2.2]
      by_cases he : r' = r
      · subst r'; simp [pow_two]
      · simp [he, Ne.symm he]
    rw [sum_congr rfl hf, sum_ite_eq']
    simp only [mem_filter, hr, hg.2, true_and, and_true]
    split_ifs <;> first | rfl | exfalso; tauto
  · simp [hg]

/-- The remaining diagonal weight on Jutila page 53 is bounded by the harmonic sum. -/
theorem jutila_c_diagonal_upper_task855 (R : ℝ) (hR : 1 ≤ R) (q q' : ℕ) :
    (∑ r ∈ (range (⌊R⌋₊ + 1)).filter (fun r => (Nat.Coprime r q ∧ Squarefree r) ∧ Nat.Coprime r q'),
      (Nat.totient r : ℝ) / (r : ℝ) ^ 2) ≤ 1 + Real.log R := by
  classical
  let S := (range (⌊R⌋₊ + 1)).filter (fun r => (Nat.Coprime r q ∧ Squarefree r) ∧ Nat.Coprime r q')
  have hterm (r : ℕ) (hr : r ∈ S) : (Nat.totient r : ℝ) / (r : ℝ) ^ 2 ≤ (r : ℝ)⁻¹ := by
    have hr₀ : (0 : ℝ) < r := by exact_mod_cast (mem_filter.mp hr).2.1.2.ne_zero.bot_lt
    have ht : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    rw [← one_div, div_le_div_iff₀ (by positivity) hr₀, one_mul, pow_two]
    exact mul_le_mul_of_nonneg_right ht hr₀.le
  change ∑ r ∈ S, (Nat.totient r : ℝ) / (r : ℝ) ^ 2 ≤ _
  refine (sum_le_sum hterm).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
  have hsum : ∑ r ∈ range (⌊R⌋₊ + 1), (r : ℝ)⁻¹ = (harmonic ⌊R⌋₊ : ℝ) := by
    rw [sum_range_succ', harmonic]
    simp only [Nat.cast_zero, inv_zero, add_zero, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hsum]
  exact harmonic_floor_le_one_add_log R hR

#print axioms jutila_c_squarefree_task855
#print axioms jutila_c_product_divisors_task855
#print axioms jutila_c_diagonal_task855
#print axioms jutila_c_diagonal_upper_task855

end
end LeanLab.LPZ2007
