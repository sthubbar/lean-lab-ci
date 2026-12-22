import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
The scale of a pointwise linear upper bound in the damped middle range.
This checks a comparison for the mean square in P0029 page 13 display 3.8.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighMiddle

open Finset Real

/-- A pointwise bound of size n alone permits a damped energy of order X cubed.
The model sequence n fails the middle range power at theta one half and epsilon one quarter. -/
theorem damped_middle_trivial_obstruction :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ n ∈ Ioc X (X ^ 2), ((n : ℝ) * Real.exp (-(n : ℝ) / X)) ^ 2) ≤
        C * (X : ℝ) ^ (11 / 4 : ℝ) := by
  rintro ⟨C, hC, X₀, h⟩
  obtain ⟨X, hX⟩ := exists_nat_gt (max ((max X₀ 2 : ℕ) : ℝ) ((C * Real.exp 4) ^ 4))
  have hXlarge : max X₀ 2 ≤ X := by exact_mod_cast (le_max_left _ _).trans hX.le
  have hX₂ : 2 ≤ X := (le_max_right _ _).trans hXlarge
  have hx : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hpow : C * Real.exp 4 < (X : ℝ) ^ (1 / 4 : ℝ) := by
    have hxR := (le_max_right _ _).trans_lt hX
    have hp := Real.rpow_lt_rpow (by positivity) hxR (by norm_num : 0 < (1 / 4 : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
    norm_num at hp
    exact hp
  have h2X : 2 * X ≤ X ^ 2 := by nlinarith [Nat.mul_le_mul_right X hX₂]
  have hlower : (X : ℝ) ^ 3 * Real.exp (-4) ≤
      ∑ n ∈ Ioc X (X ^ 2), ((n : ℝ) * Real.exp (-(n : ℝ) / X)) ^ 2 := by
    calc
      _ = ∑ _ ∈ Ioc X (2 * X), (X : ℝ) ^ 2 * Real.exp (-4) := by
        rw [sum_const, Nat.card_Ioc, show 2 * X - X = X by omega, nsmul_eq_mul]
        ring
      _ ≤ ∑ n ∈ Ioc X (2 * X), ((n : ℝ) * Real.exp (-(n : ℝ) / X)) ^ 2 := by
        refine sum_le_sum fun n hn => ?_
        have hn₁ : (X : ℝ) ≤ n := by exact_mod_cast (mem_Ioc.mp hn).1.le
        have hn₂ : (n : ℝ) ≤ 2 * X := by exact_mod_cast (mem_Ioc.mp hn).2
        have he₀ : (-2 : ℝ) ≤ -(n : ℝ) / X := by rw [le_div_iff₀ hx]; linarith
        have he := Real.exp_le_exp.mpr he₀
        have hp := mul_le_mul hn₁ he (Real.exp_pos _).le (Nat.cast_nonneg n)
        calc
          _ = ((X : ℝ) * Real.exp (-2)) ^ 2 := by
            rw [mul_pow, ← Real.exp_nat_mul]; norm_num
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hp 2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun n hn =>
        mem_Ioc.mpr ⟨(mem_Ioc.mp hn).1, (mem_Ioc.mp hn).2.trans h2X⟩) (fun _ _ _ => by positivity)
  have hdecay : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; norm_num
  have hh : C < (X : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-4) := by
    have hm := mul_lt_mul_of_pos_right hpow (Real.exp_pos (-4))
    rwa [mul_assoc, hdecay, mul_one] at hm
  have hkill := mul_lt_mul_of_pos_right hh (Real.rpow_pos_of_pos hx (11 / 4))
  have heq : (X : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-4) * (X : ℝ) ^ (11 / 4 : ℝ) =
      (X : ℝ) ^ 3 * Real.exp (-4) := by
    rw [mul_right_comm, ← Real.rpow_add hx]
    norm_num [Real.rpow_natCast]
  rw [heq] at hkill
  exact ((hkill.trans_le hlower).not_ge (h X ((le_max_left _ _).trans hXlarge)))

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighMiddle

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighMiddle.damped_middle_trivial_obstruction
