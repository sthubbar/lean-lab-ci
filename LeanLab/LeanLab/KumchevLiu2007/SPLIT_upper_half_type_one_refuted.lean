/-
P0088 page 10 Lemma 3.1 as stated in SPLIT_upper_half_type_one.lean is false at y equal to the square root of x.
Burst-20261208 S2-01. AI wrote the Lean code. Goldbach is open.
This file adds no sorry. The theorem below derives False from the existing declaration
upper_half_type_one, so its axiom list includes sorryAx from that declaration, and nothing else.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one
import LeanLab.KumchevLiu2007.SPLIT_type_one_window_lower

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Filter
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The existing declaration upper_half_type_one implies False. Take M equal to one,
the coefficient equal to one, y equal to the square root of x, a equal to one and alpha equal
to one over q. Each window then holds at most one square, the mean square is at least x over six,
which is a fixed multiple of y squared, and no bound C y squared over log x to the A can hold. -/
theorem upper_half_type_one_refuted : False := by
  obtain ⟨B0, hB0, hB⟩ := upper_half_type_one 1 one_pos
  obtain ⟨C, x0, hC, hx0, hbound⟩ := hB B0 le_rfl
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B0) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 2))
  set x := max (max x0 100) (max T (Real.exp (6 * C + 1))) with hxdef
  have hxx0 : x0 ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  have hx100 : 100 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
  have hxT : T ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hxe : Real.exp (6 * C + 1) ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have hxpos : 0 < x := by linarith
  have hL : 6 * C + 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxe
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  set P := Real.log x ^ B0 with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB0.le
  have hP0 : 0 < P := by linarith
  have hPP : Real.log x ^ (2 * B0) = P * P := by
    rw [show (2 : ℝ) * B0 = B0 + B0 by ring, Real.rpow_add hLpos]
  have hsmall : P * P ≤ x ^ (1 / 4 : ℝ) / 2 := by
    have h := hT x hxT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hLpos _),
      abs_of_pos (Real.rpow_pos_of_pos hxpos _), hPP] at h
    linarith
  have hx4 : x ^ (1 / 4 : ℝ) ≤ Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hsqrtpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsqrt_le : Real.sqrt x ≤ x := by
    calc Real.sqrt x ≤ Real.sqrt x * Real.sqrt x := by nlinarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ x)]
      _ = x := Real.mul_self_sqrt hxpos.le
  -- the denominator q
  set q : ℕ := ⌈P⌉₊ with hqdef
  have hqP : P ≤ (q : ℝ) := Nat.le_ceil P
  have hqP1 : (q : ℝ) < P + 1 := Nat.ceil_lt_add_one hP0.le
  have hqpos : (0 : ℝ) < q := by linarith
  have hqle : (q : ℝ) ≤ Real.sqrt x / P := by
    rw [le_div_iff₀ hP0]
    have h1 : (q : ℝ) * P ≤ (P + 1) * P := mul_le_mul_of_nonneg_right hqP1.le hP0.le
    nlinarith [hsmall, hx4, Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)]
  have hM : (1 : ℝ) ≤ x ^ (1 / 4 : ℝ) / P := by
    rw [le_div_iff₀ hP0, one_mul]
    nlinarith [hsmall, Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)]
  have hcop : IsCoprime (1 : ℤ) (q : ℤ) := isCoprime_one_left
  have hα : |(1 : ℝ) / (q : ℝ) - ((1 : ℤ) : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    simp only [Int.cast_one, sub_self, abs_zero]
    positivity
  have hmain := hbound x (Real.sqrt x) hxx0 le_rfl hsqrt_le ((1 : ℝ) / q) q 1 hcop hqP hqle hα
    (fun _ => 1) (fun _ => by simp) 1 le_rfl hM
  have hlow := type_one_window_lower x hx100 ((1 : ℝ) / q)
  have hs2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos.le
  have hcomb := hlow.trans hmain
  rw [hs2, Real.rpow_one] at hcomb
  have h6 : x / 6 ≤ C * x / Real.log x := hcomb
  rw [le_div_iff₀ hLpos] at h6
  nlinarith

#print axioms upper_half_type_one_refuted

end LeanLab.KumchevLiu2007.BlockSplit628
