import LeanLab.ExceptionalSet.PintzAlthofer2026Major
import LeanLab.ExceptionalSet.BhowmikGrimmelt2026

/-!
Exponential damping preserves the power of the initial Hardy Littlewood mean square.
This supplies the elementary summation of P0029 page 13 display 3.8.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighMiddle

open Finset Real
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)

private lemma sum_Ioc_mul_blocks (f : ℕ → ℝ) (X M : ℕ) :
    (∑ n ∈ Ioc 0 (M * X), f n) =
      ∑ j ∈ range M, ∑ n ∈ Ioc (j * X) ((j + 1) * X), f n := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ← ih]
    exact (sum_Ioc_consecutive f (Nat.zero_le _) (Nat.mul_le_mul_right X (Nat.le_succ M))).symm

set_option maxHeartbeats 1000000 in
/-- On the middle range of the cut model, the mean square from Bhowmik and Grimmelt
page 13 display 3.8 keeps the same power after multiplication by the exponential weight. -/
theorem offwindow_middle_error_of_initial_energy (Θ ε : ℝ) (hsublinear : ε < 3 / 2 - 2 * Θ)
    (henergy : ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (∑ n ∈ range (N + 1),
        (RΛ n - (if Even n then Sing n else 0) * (n : ℝ)) ^ 2)
        ≤ C * (N : ℝ) ^ (3 / 2 + 2 * Θ + ε)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ((RΛ n.toNat - (if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ)) *
          Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨C, hC, N₀, hN⟩ := henergy
  let p := 3 / 2 + 2 * Θ + ε
  let W := fun j : ℕ => ((j : ℝ) + 1) ^ 3 * Real.exp (-2 * (j : ℝ))
  let E := fun n : ℕ => RΛ n - (if Even n then Sing n else 0) * (n : ℝ)
  have hWpos (j : ℕ) : 0 ≤ W j := by dsimp [W]; positivity
  have hW : Summable W := by
    have hs := (summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul 3 (show (0 : ℝ) < 2 by norm_num))
    convert hs.mul_left (Real.exp 2) using 1
    funext j
    dsimp [W]
    push_cast
    rw [mul_left_comm, ← Real.exp_add]
    rw [show 2 + -2 * ((j : ℝ) + 1) = -2 * (j : ℝ) by ring]
  refine ⟨C * ∑' j, W j, mul_nonneg hC (tsum_nonneg hWpos), max N₀ 1, fun X hX => ?_⟩
  let f := fun n : ℕ => (E n * Real.exp (-(n : ℝ) / X)) ^ 2
  let F := fun n : ℤ => if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then f n.toNat else 0
  let S := (Ioc X (X ^ 2)).image (fun n : ℕ => (n : ℤ))
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hXS (n : ℤ) (hn : (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) : n ∈ S := by
    have hXn : (X : ℤ) ≤ n := hn.1.le
    have hnonneg : 0 ≤ n := (Int.natCast_nonneg X).trans hXn
    have ht : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hnonneg
    apply mem_image.mpr
    refine ⟨n.toNat, mem_Ioc.mpr ⟨?_, ?_⟩, ht⟩
    · exact_mod_cast (show (X : ℤ) < (n.toNat : ℤ) by simpa only [ht] using hn.1)
    · exact_mod_cast (show (n.toNat : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) by rw [ht]; exact hn.2)
  have hsF : (∑' n, F n) = ∑ n ∈ S, F n := by
    apply tsum_eq_sum
    intro n hn
    exact ite_eq_right (fun h => hn (hXS n h))
  have hsum : (∑ n ∈ S, F n) = ∑ n ∈ Ioc X (X ^ 2), f n := by
    dsimp [S]
    rw [sum_image (fun _ _ _ _ heq => Int.ofNat_inj.mp heq)]
    apply sum_congr rfl
    intro n hn
    have h : (X : ℤ) < (n : ℤ) ∧ (n : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by exact_mod_cast mem_Ioc.mp hn
    dsimp only [F]
    rw [ite_eq_left h, Int.toNat_natCast]
  have hblock (j : ℕ) : (∑ n ∈ Ioc (j * X) ((j + 1) * X), f n) ≤
      (C * (X : ℝ) ^ p) * W j := by
    have hjX : X ≤ (j + 1) * X := by
      simpa only [one_mul] using Nat.mul_le_mul_right X (show 1 ≤ j + 1 by omega)
    have hN₀ : N₀ ≤ (j + 1) * X := (le_max_left _ _).trans (hX.trans hjX)
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ n ∈ Ioc (j * X) ((j + 1) * X), (E n) ^ 2 * Real.exp (-2 * (j : ℝ)) := by
        refine sum_le_sum fun n hn => ?_
        have hnj : (j : ℝ) * X ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
        have hdiv : (j : ℝ) ≤ (n : ℝ) / X := (le_div_iff₀ hX0).2 hnj
        dsimp [f]
        rw [mul_pow, ← Real.exp_nat_mul]
        apply mul_le_mul_of_nonneg_left (Real.exp_monotone ?_) (sq_nonneg _)
        push_cast
        rw [neg_div]
        linarith
      _ = (∑ n ∈ Ioc (j * X) ((j + 1) * X), (E n) ^ 2) * Real.exp (-2 * (j : ℝ)) := by
        rw [sum_mul]
      _ ≤ (∑ n ∈ range ((j + 1) * X + 1), (E n) ^ 2) * Real.exp (-2 * (j : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_range.mpr (by have := (mem_Ioc.mp hn).2; omega))
          (fun _ _ _ => sq_nonneg _)
      _ ≤ (C * (((j + 1) * X : ℕ) : ℝ) ^ p) * Real.exp (-2 * (j : ℝ)) :=
        mul_le_mul_of_nonneg_right (hN _ hN₀) (Real.exp_nonneg _)
      _ ≤ _ := by
        push_cast
        rw [Real.mul_rpow (by positivity) (by positivity)]
        have hp : ((j : ℝ) + 1) ^ p ≤ ((j : ℝ) + 1) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast]
          apply Real.rpow_le_rpow_of_exponent_le hj
          dsimp [p]
          linarith
        dsimp [W]
        calc
          _ ≤ (C * (((j : ℝ) + 1) ^ (3 : ℕ) * (X : ℝ) ^ p)) * Real.exp (-2 * (j : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hp (by positivity)) hC) (Real.exp_nonneg _)
          _ = _ := by ring
  change (∑' n, F n) ≤ _
  rw [hsF, hsum]
  calc
    _ ≤ ∑ n ∈ Ioc 0 (X * X), f n := by
      refine sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Ioc.mpr ⟨?_, ?_⟩) (fun _ _ _ => by dsimp [f]; positivity)
      · exact (Nat.zero_le X).trans_lt (mem_Ioc.mp hn).1
      · simpa only [pow_two] using (mem_Ioc.mp hn).2
    _ = ∑ j ∈ range X, ∑ n ∈ Ioc (j * X) ((j + 1) * X), f n := sum_Ioc_mul_blocks f X X
    _ ≤ ∑ j ∈ range X, (C * (X : ℝ) ^ p) * W j := sum_le_sum fun j _ => hblock j
    _ = (C * (X : ℝ) ^ p) * ∑ j ∈ range X, W j := by rw [mul_sum]
    _ ≤ (C * (X : ℝ) ^ p) * ∑' j, W j :=
      mul_le_mul_of_nonneg_left (hW.sum_le_tsum _ (fun j _ => hWpos j)) (by positivity)
    _ = _ := mul_right_comm _ _ _

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighMiddle

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighMiddle.offwindow_middle_error_of_initial_energy
