import LeanLab.BHP1997.SPLIT_horizontal_convexity_input
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq

/-!
Lean-checked refutation of `leaf_strip_convexity_interpolation`.

The leaf fails for the principal character mod 2 at `x = exp 1`, `σ = 1 / 2`,
`τ = 1 / 4`, `M0 = 9 / 50`, `M1 = 5 / 4`: the left edge bound holds, the right edge
bound holds, but the asserted factor `2` in the interpolation estimate is too small.
-/

namespace LeanLab.BHP1997.DecompC165a.Contour230

open Classical Complex MeasureTheory Set Filter
open scoped Topology

private lemma inv_two_cpow_k7q2 (w : ℂ) :
    ((1 / 2 : ℝ) : ℂ) ^ w = ((2 : ℂ) ^ w)⁻¹ := by
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by norm_num
  rw [hhalf]
  exact Complex.inv_cpow_ofReal_nonneg (by norm_num) w

private lemma two_cpow_ne_zero_k7q2 (w : ℂ) : (2 : ℂ) ^ w ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
  exact Complex.exp_ne_zero _

private lemma L_modTwo_N0_main_k7q2 (s : ℂ) (hs1 : s ≠ 1) :
    (2 : ℂ) ^ (-s) * (((1 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 / 2 : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12) =
      1 / (2 * (s - 1)) + 1 / 2 + s / 6 := by
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have e1 : (2 : ℂ) ^ (-s) * ((2 : ℂ) ^ (1 - s))⁻¹ = (1 / 2 : ℂ) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ h2]
    have harg : -s + -(1 - s) = -(1 : ℂ) := by ring
    rw [harg, Complex.cpow_neg_one]
    norm_num
  have e2 : (2 : ℂ) ^ (-s) * ((2 : ℂ) ^ (-s))⁻¹ = 1 :=
    mul_inv_cancel₀ (two_cpow_ne_zero_k7q2 (-s))
  have e3 : (2 : ℂ) ^ (-s) * ((2 : ℂ) ^ (-s - 1))⁻¹ = (2 : ℂ) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ h2]
    have harg : -s + -(-s - 1) = (1 : ℂ) := by ring
    rw [harg, Complex.cpow_one]
  calc
    (2 : ℂ) ^ (-s) * (((1 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((1 / 2 : ℝ) : ℂ) ^ (-s) / 2 + s * ((1 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)
        = ((2 : ℂ) ^ (-s) * (((2 : ℂ) ^ (1 - s))⁻¹)) / (s - 1) +
          ((2 : ℂ) ^ (-s) * (((2 : ℂ) ^ (-s))⁻¹)) / 2 +
          s * ((2 : ℂ) ^ (-s) * (((2 : ℂ) ^ (-s - 1))⁻¹)) / 12 := by
            rw [inv_two_cpow_k7q2 (1 - s), inv_two_cpow_k7q2 (-s), inv_two_cpow_k7q2 (-s - 1)]
            field_simp [hs1']
    _ = (1 / 2 : ℂ) / (s - 1) + 1 / 2 + s * (2 : ℂ) / 12 := by rw [e1, e2, e3]
    _ = 1 / (2 * (s - 1)) + 1 / 2 + s / 6 := by
          field_simp [hs1']
          ring

private lemma norm_two_cpow_neg_k7q2 (s : ℂ) :
    ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
  simp

private lemma norm_half_cpow_k7q2 (w : ℂ) :
    ‖((1 / 2 : ℝ) : ℂ) ^ w‖ = (1 / 2 : ℝ) ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)) w

private lemma norm_three_half_cpow_k7q2 (w : ℂ) :
    ‖((3 / 2 : ℝ) : ℂ) ^ w‖ = (3 / 2 : ℝ) ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < (3 / 2 : ℝ)) w

private lemma two_neg_half_eq_k7q2 :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) = ((1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [Real.rpow_neg_eq_inv_rpow]
  norm_num

private lemma const_1_le_k7q2 :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) = 1 := by
  rw [two_neg_half_eq_k7q2,
    Real.rpow_neg_eq_inv_rpow (1 / 2 : ℝ) (1 / 2 : ℝ),
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ)⁻¹)]
  norm_num

private lemma const_2_le_k7q2 :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1 := by
  rw [two_neg_half_eq_k7q2,
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  calc ((1 / 2 : ℝ) * (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := by
        apply Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    _ = 1 := Real.one_rpow _

private lemma const_3_le_k7q2 :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2 ≤ 1 / 2 := by
  have hbase : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [two_neg_half_eq_k7q2,
      Real.rpow_neg_eq_inv_rpow (3 / 2 : ℝ) (1 / 2 : ℝ),
      ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ)⁻¹)]
    calc ((1 / 2 : ℝ) * (3 / 2 : ℝ)⁻¹) ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := by
          apply Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
      _ = 1 := Real.one_rpow _
  linarith

private lemma const_4_le_k7q2 :
    (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) / 12 ≤ 1 / 18 := by
  have hK : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / 3 := by
    have hsplit : (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) =
        (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 2)]
      norm_num
    have hhalfneg : (3 / 2 : ℝ) ^ (-(1 : ℝ)) = 2 / 3 := by
      rw [Real.rpow_neg_one]; norm_num
    have hfirst : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      rw [two_neg_half_eq_k7q2,
        Real.rpow_neg_eq_inv_rpow (3 / 2 : ℝ) (1 / 2 : ℝ),
        ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ)⁻¹)]
      calc ((1 / 2 : ℝ) * (3 / 2 : ℝ)⁻¹) ^ (1 / 2 : ℝ) ≤ (1 : ℝ) ^ (1 / 2 : ℝ) := by
            apply Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
        _ = 1 := Real.one_rpow _
    rw [hsplit, hhalfneg]
    calc (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) * (2 / 3 : ℝ))
        = ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) * (2 / 3 : ℝ) := by ring
      _ ≤ 1 * (2 / 3 : ℝ) := by gcongr
      _ = 2 / 3 := by norm_num
  linarith

private lemma EM0_bound_raw_modTwo_k7q2 (s : ℂ) (hs0 : 0 < s.re) (h1 : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction s -
        (1 / (2 * (s - 1)) + 1 / 2 + s / 6)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-s.re) *
        ((1 / 2 : ℝ)) ^ (-s.re - 1) / (s.re + 1) := by
  have hem := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LFunction_EM2_bound_proved
      (q := 2) (1 : DirichletCharacter ℂ 2) hs0 h1 0
  have hchi1 : (1 : DirichletCharacter ℂ 2) (1 : ℕ) = 1 := by simp
  have hchi2 : (1 : DirichletCharacter ℂ 2) (2 : ℕ) = 0 := by
    have hz : ((2 : ℕ) : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr ⟨1, by norm_num⟩
    have h := MulChar.map_zero (1 : DirichletCharacter ℂ 2)
    have h' : (1 : DirichletCharacter ℂ 2) (2 : ℕ) =
        (1 : DirichletCharacter ℂ 2) (0 : ZMod 2) := by rw [hz]
    rw [h', h]
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hsum : ∑ a ∈ (Finset.Icc 1 2 : Finset ℕ), (1 : DirichletCharacter ℂ 2) a *
      ((∑ n ∈ Finset.range 0, ((n : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (-s)) +
        (((0 : ℕ) : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (1 - s) / (s - 1) +
        (((0 : ℕ) : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (-s) / 2 +
        s * (((0 : ℕ) : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (-s - 1) / 12) =
      ((1 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) + ((1 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((1 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12 := by
    rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    have h1' : (1 : DirichletCharacter ℂ 2) (1 : ℕ) = 1 := hchi1
    have h2' : (1 : DirichletCharacter ℂ 2) (2 : ℕ) = 0 := hchi2
    rw [h1', h2', one_mul, zero_mul, add_zero]
    have hbase1 : (((0 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        ((1 / 2 : ℝ) : ℂ) := by norm_num
    simp only [Finset.range_zero, Finset.sum_empty, zero_add, hbase1]
  rw [hsum] at hem
  have hcast2 : (((2 : ℕ) : ℂ)) = (2 : ℂ) := by norm_num
  rw [hcast2] at hem
  rw [L_modTwo_N0_main_k7q2 s h1] at hem
  have hnorm1 : ‖(1 : DirichletCharacter ℂ 2) (1 : ℕ)‖ = 1 := by
    rw [hchi1, norm_one]
  have hnorm2 : ‖(1 : DirichletCharacter ℂ 2) (2 : ℕ)‖ = 0 := by
    rw [hchi2, norm_zero]
  have hsum_err : ∑ a ∈ (Finset.Icc 1 2 : Finset ℕ), ‖(1 : DirichletCharacter ℂ 2) a‖ *
      ((((0 : ℕ) : ℝ) + (a : ℝ) / (2 : ℕ)) ^ (-s.re - 1)) =
      ((1 / 2 : ℝ)) ^ (-s.re - 1) := by
    rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    rw [hnorm1, hnorm2, one_mul, zero_mul, add_zero]
    norm_num
  rw [hsum_err] at hem
  exact hem

private lemma EM0_bound_modTwo_half_k7q2 (s : ℂ) (hsre : s.re = 1 / 2) (h1 : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction s -
        (1 / (2 * (s - 1)) + 1 / 2 + s / 6)‖ ≤ ‖s‖ * ‖s + 1‖ / 9 := by
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have h := EM0_bound_raw_modTwo_k7q2 s hs0 h1
  have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) = 2 := by
    have h2 : ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) =
        ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ)) * 2 := by
      rw [show (-(1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) + (-1 : ℝ) by norm_num,
        Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
        Real.rpow_neg_one]
      norm_num
    rw [h2, ← mul_assoc, const_1_le_k7q2]
    norm_num
  have herr : ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-s.re) *
        ((1 / 2 : ℝ)) ^ (-s.re - 1) / (s.re + 1) = ‖s‖ * ‖s + 1‖ / 9 := by
    rw [hsre]
    calc ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) / ((1 / 2 : ℝ) + 1)
        = (‖s‖ * ‖s + 1‖) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
            ((1 / 2 : ℝ)) ^ (-(1 / 2 : ℝ) - 1) / 12 / ((1 / 2 : ℝ) + 1)) := by ring
      _ = (‖s‖ * ‖s + 1‖) * (2 / 12 / ((1 / 2 : ℝ) + 1)) := by rw [hpow]
      _ = ‖s‖ * ‖s + 1‖ / 9 := by ring
  rwa [herr] at h

private lemma EM0_bound_modTwo_one_k7q2 (s : ℂ) (hsre : s.re = 1) (h1 : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction s -
        (1 / (2 * (s - 1)) + 1 / 2 + s / 6)‖ ≤ ‖s‖ * ‖s + 1‖ / 12 := by
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have h := EM0_bound_raw_modTwo_k7q2 s hs0 h1
  have hpow : (2 : ℝ) ^ (-(1 : ℝ)) * ((1 / 2 : ℝ)) ^ (-(1 : ℝ) - 1) = 2 := by
    have h1' : (2 : ℝ) ^ (-(1 : ℝ)) = (2 : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
    have h2' : ((1 / 2 : ℝ)) ^ (-(1 : ℝ) - 1) = 4 := by
      rw [show (-(1 : ℝ) - 1) = (-2 : ℝ) by norm_num, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_natCast]
      norm_num
    rw [h1', h2']; norm_num
  have herr : ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-s.re) *
        ((1 / 2 : ℝ)) ^ (-s.re - 1) / (s.re + 1) = ‖s‖ * ‖s + 1‖ / 12 := by
    rw [hsre]
    calc ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-(1 : ℝ)) *
          ((1 / 2 : ℝ)) ^ (-(1 : ℝ) - 1) / ((1 : ℝ) + 1)
        = (‖s‖ * ‖s + 1‖) * ((2 : ℝ) ^ (-(1 : ℝ)) *
            ((1 / 2 : ℝ)) ^ (-(1 : ℝ) - 1) / 12 / ((1 : ℝ) + 1)) := by ring
      _ = (‖s‖ * ‖s + 1‖) * (2 / 12 / ((1 : ℝ) + 1)) := by rw [hpow]
      _ = ‖s‖ * ‖s + 1‖ / 12 := by ring
  rwa [herr] at h

private lemma poly_one_nonneg_k7q2 (v : ℝ) (hv0 : 0 ≤ v) (hv20 : v ≤ 20) :
    0 ≤ (162 / 625 : ℝ) * (1 + v) ^ 3 - (4 * v ^ 2 + 25) / 144 -
      ((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296 := by
  have hv : 0 ≤ 20 - v := by linarith
  have h0 : 0 ≤ v := hv0
  have hid : (162 / 625 : ℝ) * (1 + v) ^ 3 - (4 * v ^ 2 + 25) / 144 -
      ((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296 =
      (1 / 405000 : ℝ) * (-5000 * v ^ 4 + 104976 * v ^ 3 + 291178 * v ^ 2 +
        314928 * v + 31851) := by ring
  have hid2 : (-5000 * v ^ 4 + 104976 * v ^ 3 + 291178 * v ^ 2 +
        314928 * v + 31851 : ℝ) =
      (1 / 160000 : ℝ) * (31851 * (20 - v) ^ 4 + 6425964 * v * (20 - v) ^ 3 +
        135557986 * v ^ 2 * (20 - v) ^ 2 + 1091773484 * v ^ 3 * (20 - v) +
        162609611 * v ^ 4) := by ring
  rw [hid, hid2]
  positivity

private lemma poly_two_nonneg_k7q2 (v : ℝ) (hv0 : 0 ≤ v) (hv20 : v ≤ 20) :
    0 ≤ ((162 / 625 : ℝ) * (1 + v) ^ 3 - (4 * v ^ 2 + 25) / 144 -
      ((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296) ^ 2 -
      4 * ((4 * v ^ 2 + 25) / 144) * (((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296) := by
  have hv : 0 ≤ 20 - v := by linarith
  have h0 : 0 ≤ v := hv0
  have hid : ((162 / 625 : ℝ) * (1 + v) ^ 3 - (4 * v ^ 2 + 25) / 144 -
      ((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296) ^ 2 -
      4 * ((4 * v ^ 2 + 25) / 144) * (((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296) =
      (1 / 41006250000 : ℝ) * (6250000 * v ^ 8 - 262440000 * v ^ 7 +
        1970795144 * v ^ 6 + 14496030864 * v ^ 5 + 37154282785 * v ^ 4 +
        47521847880 * v ^ 3 + 28521519660 * v ^ 2 + 5015385864 * v + 55867644) := by
    ring
  have hid2 : (6250000 * v ^ 8 - 262440000 * v ^ 7 +
        1970795144 * v ^ 6 + 14496030864 * v ^ 5 + 37154282785 * v ^ 4 +
        47521847880 * v ^ 3 + 28521519660 * v ^ 2 + 5015385864 * v + 55867644 : ℝ) =
      (1 / 6400000000 : ℝ) * (13966911 * (20 - v) ^ 8 +
        25188664608 * v * (20 - v) ^ 7 + 3028081544748 * v ^ 2 * (20 - v) ^ 6 +
        112684005218736 * v ^ 3 * (20 - v) ^ 5 +
        2005050739899970 * v ^ 4 * (20 - v) ^ 4 +
        18549868408393216 * v ^ 5 * (20 - v) ^ 3 +
        76233970489679228 * v ^ 6 * (20 - v) ^ 2 +
        20312310968036528 * v ^ 7 * (20 - v) +
        732839245222231 * v ^ 8) := by ring
  rw [hid, hid2]
  positivity

private lemma sqrt_add_sqrt_le_k7q2 {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (h1 : A + B ≤ C ^ 2) (h2 : 4 * A * B ≤ (C ^ 2 - A - B) ^ 2) :
    Real.sqrt A + Real.sqrt B ≤ C := by
  have hs : 0 ≤ Real.sqrt A + Real.sqrt B := by positivity
  apply (sq_le_sq₀ hs hC).mp
  have hsqrtAB : 0 ≤ Real.sqrt A * Real.sqrt B := by positivity
  have hsqAB : (Real.sqrt A * Real.sqrt B) ^ 2 = A * B := by
    rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
  have hval : 0 ≤ C ^ 2 - A - B := by linarith
  have hcross : 2 * (Real.sqrt A * Real.sqrt B) ≤ C ^ 2 - A - B := by
    apply (sq_le_sq₀ (by positivity) hval).mp
    have : (2 * (Real.sqrt A * Real.sqrt B)) ^ 2 = 4 * A * B := by
      rw [mul_pow, hsqAB]; ring
    rw [this]
    exact h2
  have hexpand : (Real.sqrt A + Real.sqrt B) ^ 2 =
      A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
    rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
    ring
  calc (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := hexpand
    _ ≤ A + B + (C ^ 2 - A - B) := by linarith
    _ = C ^ 2 := by ring

private lemma R_eq_k7q2 (u : ℝ) :
    (1 / (2 * ((((1 / 2 : ℝ) : ℂ) + u * I) - 1)) + 1 / 2 +
        (((1 / 2 : ℝ) : ℂ) + u * I) / 6) =
      (((28 * u ^ 2 - 5) / (12 * (4 * u ^ 2 + 1)) : ℝ) : ℂ) +
      (((u * (4 * u ^ 2 - 11)) / (6 * (4 * u ^ 2 + 1)) : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat]
    have hd : (4 + u ^ 2 * 16 : ℝ) ≠ 0 := by positivity
    field_simp [hd]
    have hinv : (4 + u ^ 2 * 16)⁻¹ * (4 + u ^ 2 * 16) = 1 := inv_mul_cancel₀ hd
    linear_combination (-20736 : ℝ) * hinv
  · simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.div_re, Complex.div_im,
      Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im,
      Complex.re_ofNat, Complex.im_ofNat]
    have hd : (4 + u ^ 2 * 16 : ℝ) ≠ 0 := by positivity
    field_simp [hd]
    have hinv : (4 + u ^ 2 * 16)⁻¹ * (4 + u ^ 2 * 16) = 1 := inv_mul_cancel₀ hd
    linear_combination (-3456 * u : ℝ) * hinv

private lemma norm_R_sq_k7q2 (u : ℝ) :
    ‖((((28 * u ^ 2 - 5) / (12 * (4 * u ^ 2 + 1)) : ℝ) : ℂ) +
      (((u * (4 * u ^ 2 - 11)) / (6 * (4 * u ^ 2 + 1)) : ℝ) : ℂ) * I)‖ ^ 2 =
      (4 * u ^ 2 + 25) / 144 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  field_simp
  ring

private lemma norm_s_half_sq_k7q2 (u : ℝ) :
    ‖(((1 / 2 : ℝ) : ℂ) + u * I)‖ ^ 2 = u ^ 2 + 1 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_s_half_one_sq_k7q2 (u : ℝ) :
    ‖(((1 / 2 : ℝ) : ℂ) + u * I) + 1‖ ^ 2 = u ^ 2 + 9 / 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma norm_err_sq_k7q2 (u : ℝ) :
    (‖(((1 / 2 : ℝ) : ℂ) + u * I)‖ *
      ‖(((1 / 2 : ℝ) : ℂ) + u * I) + 1‖ / 9) ^ 2 =
      ((4 * u ^ 2 + 1) * (4 * u ^ 2 + 9)) / 1296 := by
  rw [div_pow, mul_pow, norm_s_half_sq_k7q2, norm_s_half_one_sq_k7q2]
  field_simp
  ring

private lemma hleft_small_k7q2 (u : ℝ) (hu : |u| ≤ 20) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖ ≤
      (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + u * I with hsdef
  have hsre : s.re = 1 / 2 := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hEM := EM0_bound_modTwo_half_k7q2 s hsre hs1
  have hnorm : ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤
      ‖1 / (2 * (s - 1)) + 1 / 2 + s / 6‖ + ‖s‖ * ‖s + 1‖ / 9 := by
    have htri := norm_add_le ((1 : DirichletCharacter ℂ 2).LFunction s -
      (1 / (2 * (s - 1)) + 1 / 2 + s / 6)) (1 / (2 * (s - 1)) + 1 / 2 + s / 6)
    have hcons : (1 : DirichletCharacter ℂ 2).LFunction s -
      (1 / (2 * (s - 1)) + 1 / 2 + s / 6) +
      (1 / (2 * (s - 1)) + 1 / 2 + s / 6) = (1 : DirichletCharacter ℂ 2).LFunction s := by
      ring
    rw [hcons] at htri
    calc ‖(1 : DirichletCharacter ℂ 2).LFunction s‖
        ≤ ‖(1 : DirichletCharacter ℂ 2).LFunction s -
          (1 / (2 * (s - 1)) + 1 / 2 + s / 6)‖ +
          ‖1 / (2 * (s - 1)) + 1 / 2 + s / 6‖ := htri
      _ ≤ ‖s‖ * ‖s + 1‖ / 9 + ‖1 / (2 * (s - 1)) + 1 / 2 + s / 6‖ := by linarith [hEM]
      _ = _ := add_comm _ _
  have hRs : ‖1 / (2 * (s - 1)) + 1 / 2 + s / 6‖ =
      Real.sqrt ((4 * u ^ 2 + 25) / 144) := by
    have h1 : ‖1 / (2 * (s - 1)) + 1 / 2 + s / 6‖ ^ 2 = (4 * u ^ 2 + 25) / 144 := by
      rw [show s = ((1 / 2 : ℝ) : ℂ) + u * I from hsdef]
      rw [R_eq_k7q2 u]
      exact norm_R_sq_k7q2 u
    rw [← Real.sqrt_sq (norm_nonneg _), h1]
  have hErrs : ‖s‖ * ‖s + 1‖ / 9 =
      Real.sqrt (((4 * u ^ 2 + 1) * (4 * u ^ 2 + 9)) / 1296) := by
    have h1 : (‖s‖ * ‖s + 1‖ / 9) ^ 2 =
        ((4 * u ^ 2 + 1) * (4 * u ^ 2 + 9)) / 1296 := by
      rw [show s = ((1 / 2 : ℝ) : ℂ) + u * I from hsdef]
      exact norm_err_sq_k7q2 u
    rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖ / 9), h1]
  let v : ℝ := |u|
  have hv0 : 0 ≤ v := abs_nonneg u
  have hv20 : v ≤ 20 := hu
  let A : ℝ := (4 * u ^ 2 + 25) / 144
  let B : ℝ := ((4 * u ^ 2 + 1) * (4 * u ^ 2 + 9)) / 1296
  let C : ℝ := (9 / 50 : ℝ) * ((2 : ℝ) * (v + 1)) ^ (3 / 2 : ℝ)
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have hCsq : C ^ 2 = (162 / 625 : ℝ) * (1 + v) ^ 3 := by
    dsimp [C]
    rw [mul_pow, show (9 / 50 : ℝ) ^ 2 = 81 / 2500 by norm_num]
    have hx : 0 < (2 : ℝ) * (v + 1) := by positivity
    have hpow : (((2 : ℝ) * (v + 1)) ^ (3 / 2 : ℝ)) ^ 2 =
        ((2 : ℝ) * (v + 1)) ^ (3 : ℕ) := by
      rw [pow_two, ← Real.rpow_add hx]
      norm_num
    rw [hpow]
    ring
  have hB_eq : B = ((4 * v ^ 2 + 1) * (4 * v ^ 2 + 9)) / 1296 := by
    dsimp [B, v]; rw [sq_abs]
  have hA_eq : A = (4 * v ^ 2 + 25) / 144 := by
    dsimp [A, v]; rw [sq_abs]
  have h1 : A + B ≤ C ^ 2 := by
    rw [hCsq, hA_eq, hB_eq]
    have hp := poly_one_nonneg_k7q2 v hv0 hv20
    linarith
  have h2 : 4 * A * B ≤ (C ^ 2 - A - B) ^ 2 := by
    rw [hCsq, hA_eq, hB_eq]
    have hp := poly_two_nonneg_k7q2 v hv0 hv20
    linarith
  have hbound : Real.sqrt A + Real.sqrt B ≤ C :=
    sqrt_add_sqrt_le_k7q2 hA hB hC h1 h2
  calc ‖(1 : DirichletCharacter ℂ 2).LFunction s‖
      ≤ ‖1 / (2 * (s - 1)) + 1 / 2 + s / 6‖ + ‖s‖ * ‖s + 1‖ / 9 := hnorm
    _ = Real.sqrt A + Real.sqrt B := by rw [hRs, hErrs]
    _ ≤ C := hbound
    _ = (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := rfl

private lemma N1_main_bound_k7q2 (s : ℂ) (hsre : s.re = 1 / 2) :
    ‖(2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)‖ ≤
      1 + 1 / ‖s - 1‖ + 1 / 2 + ‖s‖ / 18 := by
  let x1 : ℂ := ((1 / 2 : ℝ) : ℂ) ^ (-s)
  let x2 : ℂ := ((3 / 2 : ℝ) : ℂ) ^ (1 - s)
  let x3 : ℂ := ((3 / 2 : ℝ) : ℂ) ^ (-s)
  let x4 : ℂ := ((3 / 2 : ℝ) : ℂ) ^ (-s - 1)
  have hE : ‖x1 + x2 / (s - 1) + x3 / 2 + s * x4 / 12‖ ≤
      ‖x1‖ + ‖x2‖ / ‖s - 1‖ + ‖x3‖ / 2 + ‖s‖ * ‖x4‖ / 12 := by
    calc ‖x1 + x2 / (s - 1) + x3 / 2 + s * x4 / 12‖
        ≤ ‖x1‖ + ‖x2 / (s - 1)‖ + ‖x3 / 2‖ + ‖s * x4 / 12‖ := norm_add₄_le
      _ = ‖x1‖ + ‖x2‖ / ‖s - 1‖ + ‖x3‖ / 2 + ‖s‖ * ‖x4‖ / 12 := by
            simp [norm_div, norm_mul]
  have hx1 : ‖x1‖ = (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [x1]; rw [norm_half_cpow_k7q2, neg_re, hsre]
  have hx2 : ‖x2‖ = (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [x2]; rw [norm_three_half_cpow_k7q2]
    have hr : (1 - s).re = (1 / 2 : ℝ) := by
      rw [Complex.sub_re, Complex.one_re, hsre]; norm_num
    rw [hr]
  have hx3 : ‖x3‖ = (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    dsimp [x3]; rw [norm_three_half_cpow_k7q2, neg_re, hsre]
  have hx4 : ‖x4‖ = (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    dsimp [x4]; rw [norm_three_half_cpow_k7q2]
    have hr : (-s - 1).re = (-(3 / 2 : ℝ)) := by
      rw [Complex.sub_re, Complex.neg_re, Complex.one_re, hsre]; norm_num
    rw [hr]
  have hA : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [norm_two_cpow_neg_k7q2, hsre]
  have hprod : ‖(2 : ℂ) ^ (-s) * (x1 + x2 / (s - 1) + x3 / 2 + s * x4 / 12)‖ ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) + (3 / 2 : ℝ) ^ (1 / 2 : ℝ) / ‖s - 1‖ +
          (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2 +
          ‖s‖ * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) / 12) := by
    rw [norm_mul, hA]
    gcongr
    simpa [hx1, hx2, hx3, hx4] using hE
  have hgrow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) + (3 / 2 : ℝ) ^ (1 / 2 : ℝ) / ‖s - 1‖ +
          (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2 +
          ‖s‖ * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) / 12) ≤
      1 + 1 / ‖s - 1‖ + 1 / 2 + ‖s‖ / 18 := by
    have hIcc1 := mul_le_mul_of_nonneg_right (const_2_le_k7q2)
      (by positivity : 0 ≤ 1 / ‖s - 1‖)
    have hIcc2 := const_3_le_k7q2
    have hIcc4 := mul_le_mul_of_nonneg_right (const_4_le_k7q2) (by positivity : 0 ≤ ‖s‖)
    have hdist : (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) + (3 / 2 : ℝ) ^ (1 / 2 : ℝ) / ‖s - 1‖ +
          (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) / 2 +
          ‖s‖ * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) / 12) =
        (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 2 : ℝ)) * (‖s - 1‖)⁻¹ +
        ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) / 2 +
        ‖s‖ * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) / 12) := by
          simp only [div_eq_mul_inv]
          ring
    have hIcc1' : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) * (‖s - 1‖)⁻¹ ≤
        (‖s - 1‖)⁻¹ := by
      simpa [div_eq_mul_inv] using hIcc1
    rw [hdist, const_1_le_k7q2]
    simp only [div_eq_mul_inv]
    nlinarith [hIcc1', hIcc2, hIcc4]
  calc ‖(2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)‖
      = ‖(2 : ℂ) ^ (-s) * (x1 + x2 / (s - 1) + x3 / 2 + s * x4 / 12)‖ := rfl
    _ ≤ _ := hprod
    _ ≤ _ := hgrow

private lemma N1_bound_modTwo_k7q2 (s : ℂ) (hsre : s.re = 1 / 2) (h1 : s ≠ 1) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤
      1 + 1 / ‖s - 1‖ + 1 / 2 + ‖s‖ / 18 + ‖s‖ * ‖s + 1‖ / 27 := by
  have hs0 : 0 < s.re := by rw [hsre]; norm_num
  have hem := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LFunction_EM2_bound_proved
      (q := 2) (1 : DirichletCharacter ℂ 2) hs0 h1 1
  have hchi1 : (1 : DirichletCharacter ℂ 2) (1 : ℕ) = 1 := by simp
  have hchi2 : (1 : DirichletCharacter ℂ 2) (2 : ℕ) = 0 := by
    have hz : ((2 : ℕ) : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.mpr ⟨1, by norm_num⟩
    have h := MulChar.map_zero (1 : DirichletCharacter ℂ 2)
    have h' : (1 : DirichletCharacter ℂ 2) (2 : ℕ) =
        (1 : DirichletCharacter ℂ 2) (0 : ZMod 2) := by rw [hz]
    rw [h', h]
  have hIcc : (Finset.Icc 1 2 : Finset ℕ) = {1, 2} := by decide
  have hsum : ∑ a ∈ (Finset.Icc 1 2 : Finset ℕ), (1 : DirichletCharacter ℂ 2) a *
      ((∑ n ∈ Finset.range 1, ((n : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (-s)) +
        (((1 : ℕ) : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (1 - s) / (s - 1) +
        (((1 : ℕ) : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (-s) / 2 +
        s * (((1 : ℕ) : ℂ) + (a : ℂ) / (2 : ℕ)) ^ (-s - 1) / 12) =
      ((1 / 2 : ℝ) : ℂ) ^ (-s) + ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12 := by
    rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    have h1' : (1 : DirichletCharacter ℂ 2) (1 : ℕ) = 1 := hchi1
    have h2' : (1 : DirichletCharacter ℂ 2) (2 : ℕ) = 0 := hchi2
    rw [h1', h2', one_mul, zero_mul, add_zero]
    have hbase1 : (((1 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ)) =
        ((3 / 2 : ℝ) : ℂ) := by norm_num
    have hbasis : ((0 : ℕ) : ℂ) + ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) := by norm_num
    simp only [Finset.range_one, Finset.sum_singleton, hbase1, hbasis, zero_add]
  rw [hsum] at hem
  have hnorm1 : ‖(1 : DirichletCharacter ℂ 2) (1 : ℕ)‖ = 1 := by
    rw [hchi1, norm_one]
  have hnorm2 : ‖(1 : DirichletCharacter ℂ 2) (2 : ℕ)‖ = 0 := by
    rw [hchi2, norm_zero]
  have hsum_err : ∑ a ∈ (Finset.Icc 1 2 : Finset ℕ), ‖(1 : DirichletCharacter ℂ 2) a‖ *
      ((((1 : ℕ) : ℝ) + (a : ℝ) / (2 : ℕ)) ^ (-s.re - 1)) =
      ((3 / 2 : ℝ)) ^ (-s.re - 1) := by
    rw [hIcc, Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    rw [hnorm1, hnorm2, one_mul, zero_mul, add_zero]
    norm_num
  have herr_le : ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-s.re) *
      (∑ a ∈ (Finset.Icc 1 2 : Finset ℕ), ‖(1 : DirichletCharacter ℂ 2) a‖ *
        ((((1 : ℕ) : ℝ) + (a : ℝ) / (2 : ℕ)) ^ (-s.re - 1))) / (s.re + 1) ≤
      ‖s‖ * ‖s + 1‖ / 27 := by
    rw [hsum_err, hsre]
    have hconst : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - 1) / (1 / 2 + 1) ≤ 4 / 9 := by
      rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) by norm_num]
      have hden : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
      rw [hden]
      have hK : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 2 / 3 := by
        linarith [const_4_le_k7q2]
      have hscale : ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) / (3 / 2) =
          ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (3 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) * (2 / 3) := by
        field_simp
      rw [hscale]
      nlinarith
    have htri : ‖s‖ * ‖s + 1‖ / 12 * (2 : ℝ) ^ (-(1 / 2 : ℝ)) *
        (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - 1) / (1 / 2 + 1) =
        (‖s‖ * ‖s + 1‖ / 12) * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (3 / 2 : ℝ) ^ (-(1 / 2 : ℝ) - 1) / (1 / 2 + 1)) := by ring
    rw [htri]
    have hnn : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
    have := mul_le_mul_of_nonneg_left hconst hnn
    nlinarith
  have htri : ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤
      ‖(2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)‖ + ‖s‖ * ‖s + 1‖ / 27 := by
    have h1' := norm_add_le ((1 : DirichletCharacter ℂ 2).LFunction s -
      (2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12))
      ((2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12))
    have hcons : (1 : DirichletCharacter ℂ 2).LFunction s -
      (2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12) +
      ((2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
        ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
        s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)) =
      (1 : DirichletCharacter ℂ 2).LFunction s := by ring
    rw [hcons] at h1'
    calc ‖(1 : DirichletCharacter ℂ 2).LFunction s‖
        ≤ ‖(1 : DirichletCharacter ℂ 2).LFunction s -
          (2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
            ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
            ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
            s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)‖ +
          ‖(2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
            ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
            ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
            s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)‖ := h1'
      _ ≤ ‖s‖ * ‖s + 1‖ / 27 +
          ‖(2 : ℂ) ^ (-s) * ((((1 / 2 : ℝ) : ℂ) ^ (-s)) +
            ((3 / 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
            ((3 / 2 : ℝ) : ℂ) ^ (-s) / 2 +
            s * ((3 / 2 : ℝ) : ℂ) ^ (-s - 1) / 12)‖ :=
          by linarith [hem.trans herr_le]
      _ = _ := add_comm _ _
  have hmain := N1_main_bound_k7q2 s hsre
  linarith

private lemma poly67_nonneg_k7q2 (v : ℝ) (hv20 : 20 ≤ v) (hv67 : v ≤ 67) :
    0 ≤ -10000 * v ^ 6 + 1809568 * v ^ 5 + 4663704 * v ^ 4 + 1748704 * v ^ 3 -
      18121057 * v ^ 2 - 22815000 * v - 7290000 := by
  have h1 : 0 ≤ v - 20 := by linarith
  have h2 : 0 ≤ 67 - v := by linarith
  have hid : (-10000 * v ^ 6 + 1809568 * v ^ 5 + 4663704 * v ^ 4 + 1748704 * v ^ 3 -
      18121057 * v ^ 2 - 22815000 * v - 7290000 : ℝ) =
      (1 / 10779215329 : ℝ) * (5903087859200 * (67 - v) ^ 6 +
        101511981784640 * (v - 20) * (67 - v) ^ 5 +
        710701284934847 * (v - 20) ^ 2 * (67 - v) ^ 4 +
        2570046927859740 * (v - 20) ^ 3 * (67 - v) ^ 3 +
        4985494560507762 * (v - 20) ^ 4 * (67 - v) ^ 2 +
        4771313472634668 * (v - 20) ^ 5 * (67 - v) +
        1632981295687239 * (v - 20) ^ 6) := by ring
  rw [hid]
  positivity

private lemma norm_s_minus_one_eq_k7q2 (u : ℝ) :
    ‖(((1 / 2 : ℝ) : ℂ) + u * I) - 1‖ = ‖(((1 / 2 : ℝ) : ℂ) + u * I)‖ := by
  have h : Complex.normSq ((((1 / 2 : ℝ) : ℂ) + u * I) - 1) =
      Complex.normSq ((((1 / 2 : ℝ) : ℂ) + u * I)) := by
    simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [Complex.norm_def, Complex.norm_def, h]

private lemma N1_bound_rational_k7q2 (u : ℝ) (hv20 : 20 ≤ |u|) (hv67 : |u| ≤ 67) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖ ≤
      (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + u * I with hsdef
  have hsre : s.re = 1 / 2 := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp [s] at this
  have hN1 := N1_bound_modTwo_k7q2 s hsre hs1
  let v : ℝ := |u|
  have hv0 : 0 ≤ v := abs_nonneg u
  have hv20' : 20 ≤ v := hv20
  have hv67' : v ≤ 67 := hv67
  have hu2 : u ^ 2 = v ^ 2 := by dsimp [v]; rw [sq_abs]
  have hsm1norm : ‖s - 1‖ = Real.sqrt (v ^ 2 + 1 / 4) := by
    have h1 : ‖s - 1‖ ^ 2 = u ^ 2 + 1 / 4 := by
      rw [norm_s_minus_one_eq_k7q2]
      exact norm_s_half_sq_k7q2 u
    rw [hu2] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), h1]
  have hsnorm : ‖s‖ = Real.sqrt (v ^ 2 + 1 / 4) := by
    have h1 : ‖s‖ ^ 2 = u ^ 2 + 1 / 4 := by
      rw [show s = ((1 / 2 : ℝ) : ℂ) + u * I from hsdef]
      exact norm_s_half_sq_k7q2 u
    rw [hu2] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), h1]
  have hs1norm : ‖s + 1‖ = Real.sqrt (v ^ 2 + 9 / 4) := by
    have h1 : ‖s + 1‖ ^ 2 = u ^ 2 + 9 / 4 := by
      rw [show s = ((1 / 2 : ℝ) : ℂ) + u * I from hsdef]
      exact norm_s_half_one_sq_k7q2 u
    rw [hu2] at h1
    rw [← Real.sqrt_sq (norm_nonneg _), h1]
  have hinv : 1 / ‖s - 1‖ ≤ 1 / v := by
    rw [hsm1norm]
    apply one_div_le_one_div_of_le (by linarith)
    have hsq : v ^ 2 ≤ v ^ 2 + 1 / 4 := by linarith
    calc v = Real.sqrt (v ^ 2) := (Real.sqrt_sq hv0).symm
      _ ≤ Real.sqrt (v ^ 2 + 1 / 4) := Real.sqrt_le_sqrt hsq
  have hsn_le : ‖s‖ ≤ v + 1 / 2 := by
    rw [hsnorm]
    have hsq : v ^ 2 + 1 / 4 ≤ (v + 1 / 2) ^ 2 := by nlinarith
    calc Real.sqrt (v ^ 2 + 1 / 4) ≤ Real.sqrt ((v + 1 / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = v + 1 / 2 := Real.sqrt_sq (by linarith)
  have hs1_le : ‖s + 1‖ ≤ v + 2 := by
    rw [hs1norm]
    have hsq : v ^ 2 + 9 / 4 ≤ (v + 2) ^ 2 := by nlinarith
    calc Real.sqrt (v ^ 2 + 9 / 4) ≤ Real.sqrt ((v + 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = v + 2 := Real.sqrt_sq (by linarith)
  let Lrat : ℝ := 1 + 1 / v + 1 / 2 + (v + 1 / 2) / 18 + (v + 1 / 2) * (v + 2) / 27
  have hbound : ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤ Lrat := by
    calc ‖(1 : DirichletCharacter ℂ 2).LFunction s‖
        ≤ 1 + 1 / ‖s - 1‖ + 1 / 2 + ‖s‖ / 18 + ‖s‖ * ‖s + 1‖ / 27 := hN1
      _ ≤ 1 + 1 / v + 1 / 2 + (v + 1 / 2) / 18 + (v + 1 / 2) * (v + 2) / 27 := by
          have h1' : 1 / ‖s - 1‖ ≤ 1 / v := hinv
          have h2' : ‖s‖ / 18 ≤ (v + 1 / 2) / 18 := by gcongr
          have h3' : ‖s‖ * ‖s + 1‖ / 27 ≤ (v + 1 / 2) * (v + 2) / 27 := by
            gcongr
          linarith
      _ = Lrat := rfl
  let C : ℝ := (9 / 50 : ℝ) * ((2 : ℝ) * (v + 1)) ^ (3 / 2 : ℝ)
  have hC : 0 ≤ C := by positivity
  have hCsq : C ^ 2 = (162 / 625 : ℝ) * (1 + v) ^ 3 := by
    dsimp [C]
    rw [mul_pow, show (9 / 50 : ℝ) ^ 2 = 81 / 2500 by norm_num]
    have hx : 0 < (2 : ℝ) * (v + 1) := by positivity
    have hpow : (((2 : ℝ) * (v + 1)) ^ (3 / 2 : ℝ)) ^ 2 =
        ((2 : ℝ) * (v + 1)) ^ (3 : ℕ) := by
      rw [pow_two, ← Real.rpow_add hx]
      norm_num
    rw [hpow]; ring
  have hLnonneg : 0 ≤ Lrat := by
    dsimp [Lrat]; positivity
  have hdiff : C ^ 2 - Lrat ^ 2 =
      (-10000 * v ^ 6 + 1809568 * v ^ 5 + 4663704 * v ^ 4 + 1748704 * v ^ 3 -
        18121057 * v ^ 2 - 22815000 * v - 7290000) / (7290000 * v ^ 2) := by
    rw [hCsq]
    dsimp [Lrat]
    have hvne : v ≠ 0 := by linarith
    field_simp [hvne]
    ring
  have hnonneg : 0 ≤ C ^ 2 - Lrat ^ 2 := by
    rw [hdiff]
    apply div_nonneg (poly67_nonneg_k7q2 v hv20' hv67')
    positivity
  have hL2 : Lrat ^ 2 ≤ C ^ 2 := by linarith
  have hLC : Lrat ≤ C := (sq_le_sq₀ hLnonneg hC).mp hL2
  calc ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤ Lrat := hbound
    _ ≤ C := hLC
    _ = (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := by rfl

private lemma hleft_large_k7q2 (u : ℝ) (hu : 67 ≤ |u|) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖ ≤
      (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := by
  have hp : ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖ ≤
      24 * Real.sqrt ((2 : ℝ) * (|u| + 1)) := by
    simpa [Thm4.half] using
      LeanLab.BHP1997.Repair499Principal.principal_norm499 (q := 2) (by norm_num) u
  let T : ℝ := (2 : ℝ) * (|u| + 1)
  have hT0 : 0 < T := by dsimp [T]; positivity
  have hT67 : (136 : ℝ) ≤ T := by dsimp [T]; linarith [abs_nonneg u]
  have hsqrtpos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hcoef : (24 : ℝ) ≤ (9 / 50 : ℝ) * T := by dsimp [T]; linarith [abs_nonneg u]
  have hpow : T ^ (3 / 2 : ℝ) = T * Real.sqrt T := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num,
      Real.rpow_add hT0, Real.rpow_one, Real.sqrt_eq_rpow]
  calc ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖
      ≤ 24 * Real.sqrt T := by simpa [T] using hp
    _ ≤ ((9 / 50 : ℝ) * T) * Real.sqrt T := by
        have := mul_le_mul_of_nonneg_right hcoef hsqrtpos.le
        simpa [mul_assoc] using this
    _ = (9 / 50 : ℝ) * T ^ (3 / 2 : ℝ) := by rw [hpow]; ring
    _ = (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := by rfl

private lemma hleft_modTwo_k7q2 (u : ℝ) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖ ≤
      (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (3 / 2 : ℝ) := by
  by_cases h20 : |u| ≤ 20
  · exact hleft_small_k7q2 u h20
  · have h20' : 20 ≤ |u| := le_of_lt (not_le.mp h20)
    by_cases h67 : |u| ≤ 67
    · exact N1_bound_rational_k7q2 u h20' h67
    · exact hleft_large_k7q2 u (le_of_lt (not_le.mp h67))

private lemma telescoping_hasSum_k7q2 :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) 1 := by
  have hnn : ∀ k : ℕ, 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    intro k
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [sub_nonneg, div_le_div_iff₀ h2 h1]
    nlinarith
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn 1]
  have hpar : ∀ n : ℕ, ∑ k ∈ Finset.range n,
      ((1 : ℝ) / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        field_simp
        ring
  simp_rw [hpar]
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim2 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hlim
  simpa using hlim2

private lemma odd_inv_sq_le_k7q2 :
    (∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))) ≤ 5 / 4 := by
  let f : ℕ → ℝ := fun k => (((2 * k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)))
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hf : Summable f := by
    have hcomp : Summable ((fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) ∘
        (fun k : ℕ => 2 * k + 1)) :=
      hbase.comp_injective (i := fun k : ℕ => 2 * k + 1) (by intro a b h; dsimp at h; omega)
    simpa [f, Function.comp_def] using hcomp
  have hfshift : Summable (fun k : ℕ => f (k + 1)) := (summable_nat_add_iff 1).mpr hf
  have hf0 : f 0 = 1 := by
    dsimp [f]
    norm_num
  rw [hf.tsum_eq_zero_add]
  rw [hf0]
  have htele := telescoping_hasSum_k7q2
  let g : ℕ → ℝ := fun k => (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2))
  have hg_has : HasSum g (1 / 4 : ℝ) := by
    have := HasSum.mul_left (1 / 4 : ℝ) htele
    simpa [g, mul_one] using this
  have hgsum : Summable g := hg_has.summable
  have hgt : (∑' k : ℕ, g k) = (1 / 4 : ℝ) := hg_has.tsum_eq
  have hterm : ∀ k : ℕ, f (k + 1) ≤ g k := by
    intro k
    have h1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < 2 * (k : ℝ) + 3 := by positivity
    dsimp [f, g]
    have harg : ((2 * (k + 1) + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 3 := by
      push_cast
      ring
    have hleft : (((2 * (k + 1) + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) =
        1 / ((2 * (k : ℝ) + 3) ^ 2) := by
      rw [harg, show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
    rw [hleft]
    have hgeom : (1 / 4 : ℝ) * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      field_simp
      ring
    rw [hgeom]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have htail : (∑' k : ℕ, f (k + 1)) ≤ (∑' k : ℕ, g k) :=
    hfshift.tsum_le_tsum hterm hgsum
  rw [hgt] at htail
  linarith

private lemma modTwo_principal_char_norm_k7q2 (n : ℕ) :
    ‖(1 : DirichletCharacter ℂ 2) (n : ℕ)‖ = if Odd n then 1 else 0 := by
  by_cases h : Odd n
  · rw [if_pos h]
    have hn : ((n : ℕ) : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr h
    have h' : (1 : DirichletCharacter ℂ 2) (n : ℕ) = (1 : DirichletCharacter ℂ 2) (1 : ZMod 2) := by
      rw [hn]
    rw [h', MulChar.one_apply isUnit_one, norm_one]
  · rw [if_neg h]
    have he : Even n := Nat.not_odd_iff_even.mp h
    have hn : ((n : ℕ) : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr he
    have h' : (1 : DirichletCharacter ℂ 2) (n : ℕ) = (1 : DirichletCharacter ℂ 2) (0 : ZMod 2) := by
      rw [hn]
    rw [h', MulChar.map_zero (1 : DirichletCharacter ℂ 2), norm_zero]

private lemma hright_modTwo_k7q2 (u : ℝ) :
    ‖(1 : DirichletCharacter ℂ 2).LFunction ((2 : ℂ) + u * I)‖ ≤ 5 / 4 := by
  set s : ℂ := (2 : ℂ) + u * I with hsdef
  have hsre : s.re = 2 := by simp [s]
  have hs : 1 < s.re := by rw [hsre]; norm_num
  let f : ℕ → ℂ := fun n => (1 : DirichletCharacter ℂ 2) (n : ℕ)
  have hLseries : (1 : DirichletCharacter ℂ 2).LFunction s = LSeries f s := by
    simpa [f] using DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 2) hs
  change ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤ 5 / 4
  rw [hLseries]
  change ‖∑' n : ℕ, LSeries.term f s n‖ ≤ 5 / 4
  let a : ℕ → ℝ := fun n => if Odd n then (n : ℝ) ^ (-(2 : ℝ)) else 0
  have hterm_eq : ∀ n : ℕ, ‖LSeries.term f s n‖ = a n := by
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · subst n
      have h0 : ¬ Odd 0 := Nat.not_odd_iff_even.mpr ⟨0, rfl⟩
      simp [a, h0]
    · rw [if_neg hn, hsre]
      dsimp [f]
      rw [modTwo_principal_char_norm_k7q2 n]
      by_cases hodd : Odd n
      · rw [if_pos hodd]
        dsimp [a]; rw [if_pos hodd]
        have hpow : (n : ℝ) ^ (2 : ℝ) = (n : ℝ) ^ 2 := Real.rpow_natCast _ 2
        rw [hpow]
        have hpow2 : (n : ℝ) ^ (-(2 : ℝ)) = 1 / (n : ℝ) ^ 2 := by
          rw [show (-(2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by positivity), Real.rpow_natCast, one_div]
        rw [hpow2]
      · rw [if_neg hodd]
        dsimp [a]; rw [if_neg hodd]
        simp
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hnorm_summable : Summable (fun n : ℕ => ‖LSeries.term f s n‖) := by
    refine Summable.of_nonneg_of_le (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ)))
      (g := fun n : ℕ => ‖LSeries.term f s n‖) (fun n => norm_nonneg _) ?_ hbase
    intro n
    rw [hterm_eq n]
    dsimp [a]
    split_ifs
    · exact le_rfl
    · have hnn : 0 ≤ (n : ℝ) ^ (-(2 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      linarith
  have hbound1 : ‖∑' n : ℕ, LSeries.term f s n‖ ≤ ∑' n : ℕ, a n := by
    calc ‖∑' n : ℕ, LSeries.term f s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term f s n‖ := norm_tsum_le_tsum_norm hnorm_summable
      _ = ∑' n : ℕ, a n := tsum_congr hterm_eq
  have ha_eq : ∑' n : ℕ, a n = ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
    have ha_odd : Summable (fun k : ℕ => a (2 * k + 1)) := by
      have hcomp : Summable ((fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) ∘
          (fun k : ℕ => 2 * k + 1)) :=
        hbase.comp_injective (i := fun k : ℕ => 2 * k + 1) (by intro x y h; dsimp at h; omega)
      apply hcomp.congr
      intro k
      dsimp [a]
      rw [if_pos (show Odd (2 * k + 1) from ⟨k, rfl⟩)]
    have ha_even : Summable (fun k : ℕ => a (2 * k)) := by
      have hzero : (fun k : ℕ => a (2 * k)) = fun _ => 0 := by
        funext k
        dsimp [a]
        rw [if_neg (show ¬ Odd (2 * k) from Nat.not_odd_iff_even.mpr ⟨k, by ring⟩)]
      rw [hzero]; exact summable_zero
    have hsplit := tsum_even_add_odd ha_even ha_odd
    have heven0 : (∑' k : ℕ, a (2 * k)) = 0 := by
      have hzero : (fun k : ℕ => a (2 * k)) = fun _ => 0 := by
        funext k
        dsimp [a]
        rw [if_neg (show ¬ Odd (2 * k) from Nat.not_odd_iff_even.mpr ⟨k, by ring⟩)]
      rw [hzero, tsum_zero]
    have hodd_eq : (∑' k : ℕ, a (2 * k + 1)) =
        ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := by
      apply tsum_congr
      intro k
      dsimp [a]
      rw [if_pos (show Odd (2 * k + 1) from ⟨k, rfl⟩)]
    rw [heven0, zero_add, hodd_eq] at hsplit
    exact hsplit.symm
  calc ‖∑' n : ℕ, LSeries.term f s n‖ ≤ ∑' n : ℕ, a n := hbound1
    _ = ∑' k : ℕ, (((2 * k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) := ha_eq
    _ ≤ 5 / 4 := odd_inv_sq_le_k7q2

private lemma lower_at_one_quarter_k7q2 :
    (9 / 5 : ℝ) ≤
      ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 : ℝ) : ℂ) + (1 / 4 : ℝ) * I)‖ := by
  set s : ℂ := ((1 : ℝ) : ℂ) + (1 / 4 : ℝ) * I with hsdef
  have hsre : s.re = 1 := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    simp [s] at this
  have hEM := EM0_bound_modTwo_one_k7q2 s hsre hs1
  let R : ℂ := 1 / (2 * (s - 1)) + 1 / 2 + s / 6
  have hRval : R = (2 / 3 : ℂ) - (47 / 24 : ℂ) * I := by
    dsimp [R, s]
    apply Complex.ext
    · simp [Complex.div_re]
      norm_num
    · simp [Complex.div_im]
      norm_num
  have hRnorm_sq : ‖(2 / 3 : ℂ) - (47 / 24 : ℂ) * I‖ ^ 2 = 2465 / 576 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    norm_num
  have hR_ge : (2 : ℝ) ≤ ‖R‖ := by
    rw [show R = (2 / 3 : ℂ) - (47 / 24 : ℂ) * I from hRval]
    apply (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)).mp
    rw [hRnorm_sq]
    norm_num
  have hsnorm_sq : ‖s‖ ^ 2 = 17 / 16 := by
    rw [show s = ((1 : ℝ) : ℂ) + (1 / 4 : ℝ) * I from hsdef]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
  have hs1norm_sq : ‖s + 1‖ ^ 2 = 65 / 16 := by
    rw [show s = ((1 : ℝ) : ℂ) + (1 / 4 : ℝ) * I from hsdef]
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    norm_num
  have herr_le : ‖s‖ * ‖s + 1‖ / 12 ≤ 1 / 5 := by
    have hne : 0 ≤ ‖s‖ * ‖s + 1‖ / 12 := by positivity
    apply (sq_le_sq₀ hne (by norm_num : (0 : ℝ) ≤ 1 / 5)).mp
    have hsq : (‖s‖ * ‖s + 1‖ / 12) ^ 2 = 1105 / 36864 := by
      rw [div_pow, mul_pow, hsnorm_sq, hs1norm_sq]
      norm_num
    rw [hsq]
    norm_num
  have hrev : ‖R‖ - ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ ≤
      ‖(1 : DirichletCharacter ℂ 2).LFunction s - R‖ := by
    have htri := abs_norm_sub_norm_le R ((1 : DirichletCharacter ℂ 2).LFunction s)
    rw [norm_sub_rev R ((1 : DirichletCharacter ℂ 2).LFunction s)] at htri
    have := (abs_le.mp htri).2
    linarith
  have hEM' : ‖(1 : DirichletCharacter ℂ 2).LFunction s - R‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 := by
    simpa [R] using hEM
  have hfinal : (9 / 5 : ℝ) ≤ ‖(1 : DirichletCharacter ℂ 2).LFunction s‖ := by
    linarith
  simpa [s] using hfinal

private lemma rhs_witness_lt_k7q2 :
    5 * ((9 : ℝ) / 50) ^ (2 / 3 : ℝ) * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) < 9 / 5 := by
  let a : ℝ := ((9 : ℝ) / 50) ^ (2 / 3 : ℝ)
  let b : ℝ := (5 / 4 : ℝ) ^ (1 / 3 : ℝ)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hpos : 0 ≤ 5 * a * b := by positivity
  apply (pow_lt_pow_iff_left₀ hpos (by norm_num : (0 : ℝ) ≤ 9 / 5) (by norm_num : (3 : ℕ) ≠ 0)).mp
  change (5 * a * b) ^ (3 : ℕ) < (9 / 5 : ℝ) ^ (3 : ℕ)
  have ha3 : a ^ (3 : ℕ) = ((9 : ℝ) / 50) ^ (2 : ℕ) := by
    dsimp [a]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 9 / 50) (2 / 3 : ℝ) 3]
    norm_num [Real.rpow_natCast]
  have hb3 : b ^ (3 : ℕ) = (5 / 4 : ℝ) := by
    dsimp [b]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 5 / 4) (1 / 3 : ℝ) 3]
    norm_num [Real.rpow_natCast]
  have hcube : (5 * a * b) ^ (3 : ℕ) = (5 : ℝ) ^ 3 * a ^ 3 * b ^ 3 := by ring
  rw [hcube, ha3, hb3]
  norm_num

private lemma rhs_witness_eq_k7q2 :
    2 * (((2 : ℕ) : ℝ) * (|(1 / 4 : ℝ)| + 1)) ^ ((1 : ℝ) / 2 + 1 - 1 / 2) *
      ((9 : ℝ) / 50) ^ (1 - (1 / 2) / ((1 : ℝ) / 2 + 1)) *
      (5 / 4 : ℝ) ^ ((1 / 2) / ((1 : ℝ) / 2 + 1)) =
    5 * ((9 : ℝ) / 50) ^ (2 / 3 : ℝ) * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
  have h1 : (|(1 / 4 : ℝ)| + 1) = (5 / 4 : ℝ) := by norm_num
  have h2 : ((1 : ℝ) / 2 + 1 - 1 / 2) = (1 : ℝ) := by norm_num
  have h4 : (1 : ℝ) - (1 / 2) / ((1 : ℝ) / 2 + 1) = (2 / 3 : ℝ) := by norm_num
  have h5 : ((1 : ℝ) / 2) / ((1 : ℝ) / 2 + 1) = (1 / 3 : ℝ) := by norm_num
  rw [h1, h2, h4, h5, Real.rpow_one]
  let a : ℝ := ((9 : ℝ) / 50) ^ (2 / 3 : ℝ)
  let b : ℝ := (5 / 4 : ℝ) ^ (1 / 3 : ℝ)
  change 2 * (2 * (5 / 4)) * a * b = 5 * a * b
  have hmul : (2 : ℝ) * (2 * (5 / 4)) = 5 := by norm_num
  rw [hmul]

theorem not_leaf_strip_convexity_interpolation :
    ¬ (type_of% @leaf_strip_convexity_interpolation) := by
  intro h
  set x0 : ℝ := Real.exp 1 with hx0def
  have hx0 : (2 : ℝ) ≤ x0 := Real.exp_one_gt_two.le
  have hlogx0 : Real.log x0 = 1 := by dsimp [x0]; exact Real.log_exp 1
  have hqx : (2 : ℝ) ≤ x0 := hx0
  have hleft : ∀ u : ℝ,
      ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 / 2 : ℝ) : ℂ) + u * I)‖ ≤
        (9 / 50 : ℝ) * ((2 : ℝ) * (|u| + 1)) ^ (1 / 2 + 1 / Real.log x0) := by
    intro u
    have h1 := hleft_modTwo_k7q2 u
    have hexp : (1 / 2 : ℝ) + 1 / Real.log x0 = (3 / 2 : ℝ) := by
      rw [hlogx0]; norm_num
    rwa [hexp]
  have hright : ∀ u : ℝ,
      ‖(1 : DirichletCharacter ℂ 2).LFunction (((1 + 1 / Real.log x0 : ℝ) : ℂ) + u * I)‖ ≤
        (5 / 4 : ℝ) := by
    intro u
    have hlog' : (1 + 1 / Real.log x0 : ℝ) = 2 := by rw [hlogx0]; norm_num
    have harg : (((1 + 1 / Real.log x0 : ℝ) : ℂ) + u * I) = ((2 : ℂ) + u * I) := by
      rw [hlog']; norm_num
    rw [harg]
    exact hright_modTwo_k7q2 u
  have hσ : (1 / 2 : ℝ) ≤ 1 / 2 + 1 / Real.log x0 := by
    rw [hlogx0]; norm_num
  have hτ : (1 / 4 : ℝ) ≤ |(1 / 4 : ℝ)| := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hconcl := h x0 hx0 2 (by norm_num) hqx (1 : DirichletCharacter ℂ 2)
    (9 / 50 : ℝ) (5 / 4 : ℝ) (by norm_num) (by norm_num) hleft hright
    (1 / 2 : ℝ) (1 / 4 : ℝ) (by norm_num) hσ hτ
  have hRHS_eq : (2 * (((2 : ℕ) : ℝ) * (|(1 / 4 : ℝ)| + 1)) ^
        ((1 : ℝ) / 2 + 1 / Real.log x0 - 1 / 2) *
      ((9 : ℝ) / 50) ^ (1 - (1 / 2) / ((1 : ℝ) / 2 + 1 / Real.log x0)) *
      (5 / 4 : ℝ) ^ ((1 / 2) / ((1 : ℝ) / 2 + 1 / Real.log x0))) =
      5 * ((9 : ℝ) / 50) ^ (2 / 3 : ℝ) * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) := by
    rw [hlogx0]
    simpa [div_one] using rhs_witness_eq_k7q2
  rw [hRHS_eq] at hconcl
  have hlow := lower_at_one_quarter_k7q2
  have hlow' : (9 / 5 : ℝ) ≤
      ‖(1 : DirichletCharacter ℂ 2).LFunction
        (((1 / 2 + 1 / 2 : ℝ) : ℂ) + (1 / 4 : ℝ) * I)‖ := by
    convert hlow using 2
    norm_num
  have hrhs := rhs_witness_lt_k7q2
  linarith


end LeanLab.BHP1997.DecompC165a.Contour230
