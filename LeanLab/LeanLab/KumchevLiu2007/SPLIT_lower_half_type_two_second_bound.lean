/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_second_square
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_cross_sum
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_product_count

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Complex LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped BigOperators Classical

/-- Liu and Zhan 1997 page 382 after display 13, used in P0088 page 10
Lemma 3.2. A shifted pair contributes the triangular overlap times
its quadratic phase. Restrict the first variable to its dyadic block
and both products to the root window. -/
noncomputable def typeTwoShiftWeight (x y M α : ℝ) (m r n : ℕ) : ℂ :=
  if (M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) ∧
      Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) then
    ((max 0 (y - (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r)) : ℝ) : ℂ) *
      e (α * (m : ℝ) ^ 2 * r * (2 * (n : ℝ) + r))
  else 0

set_option maxHeartbeats 1500000 in
/-- Liu and Zhan 1997 pages 382 and 383, applied to P0088 page 10
Lemma 3.2. After the second Cauchy step, the squared first-variable
sums are bounded by their diagonal plus the weighted reciprocal count. -/
theorem type_two_second_bound (x y M α : ℝ) (hx : 0 < x) (hy : 0 ≤ y) (hM : 0 < M) :
    let D := ⌊2 * M⌋₊
    let K := ⌊2 * Real.sqrt x / M⌋₊
    let R := ⌊y / (M * Real.sqrt x)⌋₊
    let N := ⌊100 * y * M / Real.sqrt x⌋₊
    let V := 10 * Real.sqrt x / M
    (∑ r ∈ Finset.Icc 1 R, ∑ n ∈ Finset.Icc 1 K,
      ‖∑ m ∈ Finset.Icc 1 D, typeTwoShiftWeight x y M α m r n‖ ^ 2) ≤
      (D : ℝ) * R * K * y ^ 2 +
        2 * y ^ 2 * ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G V (α * n) := by
  dsimp only
  let D := ⌊2 * M⌋₊
  let K := ⌊2 * Real.sqrt x / M⌋₊
  let R := ⌊y / (M * Real.sqrt x)⌋₊
  let N := ⌊100 * y * M / Real.sqrt x⌋₊
  let V := 10 * Real.sqrt x / M
  let A := typeTwoShiftWeight x y M α
  let B (n : ℕ) := G V (α * n)
  let H (m k r : ℕ) := y ^ 2 * B (2 * k * r * (2 * m + k))
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hB0 (n : ℕ) : 0 ≤ B n := G_nonneg hV _
  have hH0 (m k r : ℕ) : 0 ≤ H m k r := mul_nonneg (sq_nonneg _) (hB0 _)
  have hA0 (r n : ℕ) : A 0 r n = 0 := by simp [A, typeTwoShiftWeight, hM.not_ge]
  have hA (m r n : ℕ) : ‖A m r n‖ ^ 2 ≤ y ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    dsimp only [A, typeTwoShiftWeight]
    split_ifs
    · rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le hy (sub_le_self _ (by positivity))
    · simpa using hy
  have hCross (m k r : ℕ) :
      ‖∑ n ∈ Finset.Icc 1 K, A (m + k) r n * (starRingEnd ℂ) (A m r n)‖ ≤ H m k r := by
    by_cases hm : M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M
    · by_cases hmk : M ≤ ((m + k : ℕ) : ℝ) ∧ ((m + k : ℕ) : ℝ) < 2 * M
      · let P (a n : ℕ) := Real.sqrt x < (a : ℝ) * n ∧
          (a : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x)
        let W (a n : ℕ) := max 0 (y - (a : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r))
        let Z (a n : ℕ) := α * (a : ℝ) ^ 2 * (r : ℝ) * (2 * (n : ℝ) + r)
        have hEq (n : ℕ) :
            A (m + k) r n * (starRingEnd ℂ) (A m r n) =
              if P m n ∧ P (m + k) n then
                (W (m + k) n * W m n) • e (Z (m + k) n - Z m n) else 0 := by
          have hDiff : e (Z (m + k) n) * (starRingEnd ℂ) (e (Z m n)) =
              e (Z (m + k) n - Z m n) := by rw [← e_neg, ← e_add, sub_eq_add_neg]
          change (if _ ∧ P (m + k) n then ((W (m + k) n : ℝ) : ℂ) * e (Z (m + k) n) else 0) *
              (starRingEnd ℂ) (if _ ∧ P m n then ((W m n : ℝ) : ℂ) * e (Z m n) else 0) = _
          simp only [hm, hmk, true_and]
          by_cases h₁ : P m n <;> by_cases h₂ : P (m + k) n
          all_goals simp only [h₁, h₂, true_and, false_and, and_false, ite_true, ite_false,
            mul_zero, zero_mul, map_zero, map_mul, Complex.conj_ofReal, Complex.real_smul, Complex.ofReal_mul]
          rw [← hDiff]
          ring
        simp_rw [hEq]
        have hz (n : ℕ) : Z (m + k) n - Z m n =
            α * (((m + k : ℕ) : ℝ) ^ 2 - (m : ℝ) ^ 2) * (r : ℝ) * (2 * (n : ℝ) + r) := by
          dsimp [Z]
          ring
        have hCond (n : ℕ) : P m n ∧ P (m + k) n ↔
            Real.sqrt x < (m : ℝ) * n ∧ (m : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) ∧
              Real.sqrt x < ((m + k : ℕ) : ℝ) * n ∧
                ((m + k : ℕ) : ℝ) * (n + r : ℕ) ≤ Real.sqrt (3 * x) := by
          dsimp [P]
          tauto
        simp_rw [hz, hCond]
        exact type_two_cross_sum x y M α hx hy hM m k r hm.1
      · have hzero (n : ℕ) : A (m + k) r n = 0 := by simp only [A, typeTwoShiftWeight, hmk, false_and, ite_false]
        simpa only [hzero, zero_mul, Finset.sum_const_zero, norm_zero] using hH0 m k r
    · have hzero (n : ℕ) : A m r n = 0 := by simp [A, typeTwoShiftWeight, hm]
      simpa only [hzero, map_zero, mul_zero, Finset.sum_const_zero, norm_zero] using hH0 m k r
  have hCount := type_two_second_square_le D R K A hA0 (y ^ 2) hA H hH0
    (fun m _ k _ r _ _ => hCross m k r)
  have hprod : 2 * D * R * (2 * D + D) ≤ N := by
    apply Nat.le_floor
    push_cast
    have hD : (D : ℝ) ≤ 2 * M := Nat.floor_le (by positivity)
    have hR : (R : ℝ) ≤ y / (M * Real.sqrt x) := Nat.floor_le (by positivity)
    have hRoot : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    calc
      _ ≤ 2 * (2 * M) * (y / (M * Real.sqrt x)) * (2 * (2 * M) + 2 * M) := by gcongr
      _ = 24 * y * M / Real.sqrt x := by field_simp; ring
      _ ≤ _ := by gcongr; norm_num
  have hF : (∑ m ∈ Finset.Icc 1 D, ∑ k ∈ Finset.Icc 1 D, ∑ r ∈ Finset.Icc 1 R,
      B (2 * k * r * (2 * m + k))) ≤
      ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G V (α * n) :=
    (type_two_product_count D D R B hB0).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hprod)
        (fun n _ _ => mul_nonneg (sq_nonneg _) (hB0 n)))
  refine hCount.trans ?_
  dsimp only [H]
  simp_rw [← Finset.mul_sum]
  apply add_le_add le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF (sq_nonneg _)) (by norm_num)

end LeanLab.KumchevLiu2007.BlockSplit628
