/-
Lu 2010 page 2369, the zero family in display 39.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.LuZeroCount741
import LeanLab.ExceptionalSet.SPLIT_s5_S5_01d_count

namespace LeanLab.ExceptionalSet.LuWindowZeros741

open Lu2010ZeroIntegral
open Finset Lu2010Formula63 Lu2010Assembly SplitS5LuZeros
open SplitS5LuZerosFinite SplitS5LuZerosCount

/-- The total number of labelled zeros in display 39 is at most a constant times
the square root of N. This supplies the count used below the critical line. -/
theorem zero_count_sqrt :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ((luFamilyH height39 N).card : ℝ) ≤ C * (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hcount⟩ := LuZeroCount741.zero_count_modulus
  refine ⟨C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)), by positivity, 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set F := luFamilyH height39 N with hF
  have hFmem : ∀ x ∈ F, x ∈ luZeroSet (height39 N) N := by
    intro x hx
    have hfin := luZeroSet_finite (height39 N) N
    rw [hF] at hx
    unfold luFamilyH at hx
    rw [dite_cond_eq_true (eq_true hfin)] at hx
    exact hfin.mem_toFinset.mp hx
  set B := ⌊PP N⌋₊ with hB
  have hmaps : ∀ x ∈ F, x.modulus ∈ Finset.Icc 1 B := by
    intro x hx
    have h := hFmem x hx
    refine Finset.mem_Icc.mpr ⟨x.modulus_pos, ?_⟩
    exact Nat.le_floor h.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  push_cast
  set A := 16 * (N : ℝ) ^ (1 / 4 : ℝ) with hA
  have hterm : ∀ q ∈ Finset.Icc 1 B,
      ((F.filter (fun x => x.modulus = q)).card : ℝ) ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by
    intro q hq
    obtain ⟨hq1, hqB⟩ := Finset.mem_Icc.mp hq
    have hqP : (q : ℝ) ≤ PP N := by
      have h0 : 0 ≤ PP N := by unfold PP; positivity
      exact le_trans (by exact_mod_cast hqB) (Nat.floor_le h0)
    have hT0 : 0 ≤ height39 N q := by unfold height39; positivity
    have h := hcount q hq1 (height39 N q) hT0 (F.filter (fun x => x.modulus = q)) (by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hm := hFmem x hx.1
      rw [← hx.2]
      exact ⟨rfl, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩)
    refine le_trans h ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [← mul_assoc]
    exact term_le (by exact_mod_cast hN) hq1 hqP
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hBle : (B : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h0 : 0 ≤ PP N := by unfold PP; positivity
    refine le_trans (Nat.floor_le h0) ?_
    unfold PP c
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hA12 : A ^ (1 / 2 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [hA, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hNpos.le]
    norm_num
  have hprod : (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
  have hC' : 0 ≤ C * (A * (2 * A ^ (1 / 2 : ℝ))) := by positivity
  calc (B : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ))))
      ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (C * (A * (2 * A ^ (1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hBle hC'
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) *
          ((N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [hA12, hA]; ring
    _ = C * (2 * 16 * (16 : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ) := by rw [hprod]

example : type_of% @SplitS5LuZerosHalves.leaf_zero_count_sqrt := zero_count_sqrt
example : type_of% @SplitS5LuZerosCount.leaf_zero_count_modulus := LuZeroCount741.zero_count_modulus

#print axioms zero_count_sqrt

end LeanLab.ExceptionalSet.LuWindowZeros741
