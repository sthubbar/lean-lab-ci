import LeanLab.RieselVaughan1983.WeightedLower93
import LeanLab.RieselVaughan1983.S143SplitLemma3

/-! Split of the weighted lower leaf `Decomp93.weighted_lower`.
Riesel and Vaughan 1983, Ark. Mat. 21, page 53 Lemma 4 and page 54,
with the constant brackets of page 47 equations 2.20 to 2.22.
The assembly below has no sorry; it uses `WeightedLower93.weighted_lower_of`.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.RieselVaughan1983.S106SplitDecomp93
open Real
open Lemma4From393
noncomputable section

/-- Was LEAF, split by S143 in S143SplitLemma3: Lemma 3 on page 53, equation 3.14, the weighted sieve sum
approximation for every z at least 1. HARD for Codex. -/
theorem lemma3_eq314 : Lemma3.Lemma3ApproxP :=
  -- S143: split in S143SplitLemma3, three page 53 and display 2.14 leaves.
  LeanLab.RieselVaughan1983.S143SplitLemma3.lemma3_eq314_of_leaves

/-- Was LEAF, split by S143 in S143SplitBracketA6: page 47 equation 2.20, the lower bracket 8.463433 < A6 at lambda = 3/2.
Only the lower side is used. MEDIUM for Open Math OS. -/
theorem bracket_A6_lower : (8463433 / 1000000 : ℝ) ≤ A6 (3 / 2) :=
  -- S143: split in S143SplitBracketA6, from the display 2.14 lower bound of A3.
  LeanLab.RieselVaughan1983.S143SplitBracketA6.bracket_A6_lower_of_214

lemma rpow_inv_le_of_le_pow {x c : ℝ} {n : ℕ} (hn : n ≠ 0) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (h : x ≤ c ^ n) : x ^ ((n : ℝ)⁻¹) ≤ c := by
  calc x ^ ((n : ℝ)⁻¹) ≤ (c ^ n) ^ ((n : ℝ)⁻¹) :=
        Real.rpow_le_rpow hx h (by positivity)
    _ = c := Real.pow_rpow_inv_natCast hc hn

lemma three_halves_rpow_half_le : (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 122474488 / 10 ^ 8 := by
  have h := rpow_inv_le_of_le_pow (x := (3 / 2 : ℝ)) (c := 122474488 / 10 ^ 8) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : ((2 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) := by norm_num
  rwa [e] at h

lemma three_halves_rpow_sixth_le : (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤ 1069913194 / 10 ^ 9 := by
  have h := rpow_inv_le_of_le_pow (x := (3 / 2 : ℝ)) (c := 1069913194 / 10 ^ 9) (n := 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e : ((6 : ℕ) : ℝ)⁻¹ = (1 / 6 : ℝ) := by norm_num
  rwa [e] at h

/-- Page 47 equation 2.22, the A9 bracket, from an upper bound of A3 sharper than display 2.14.
CONDITIONAL ON `h`. The true value is A3 = 6.0234762835. -/
theorem bracket_A9_upper_of (h : A3 ≤ 602347635 / 10 ^ 8) :
    A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  unfold A9
  have hs := three_halves_rpow_half_le
  have hs0 : 0 ≤ (3 / 2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
  by_cases hA : 0 ≤ A3
  · have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ (602347635 / 10 ^ 8) * (122474488 / 10 ^ 8) :=
      mul_le_mul h hs hs0 (by norm_num)
    nlinarith
  · have h1 : A3 * (3 / 2 : ℝ) ^ (1 / 2 : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp hA)) hs0
    nlinarith

/-- Page 47 equation 2.22, the A8 bracket, from upper bounds of C and of H at minus one third
sharper than the printed displays 2.4 and 2.8. CONDITIONAL ON `hC` and `hH`.
The true values are C = 1.3203236317 and H = 251.01273. -/
theorem bracket_A8_upper_of (hC : Ctw ≤ 132032364 / 10 ^ 8)
    (hH : H (-(1 / 3 : ℝ)) ≤ 25101274 / 10 ^ 5) :
    A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) := by
  unfold A8 A5
  have hs := three_halves_rpow_sixth_le
  have hs0 : 0 ≤ (3 / 2 : ℝ) ^ (1 / 6 : ℝ) := by positivity
  have hC0 := Ctw_pos
  have hH1 := one_le_H
  have h1 : Ctw * H (-(1 / 3 : ℝ)) ≤ (132032364 / 10 ^ 8) * (25101274 / 10 ^ 5) :=
    mul_le_mul hC hH (by linarith) (by norm_num)
  have h2 : Ctw * H (-(1 / 3 : ℝ)) * (3 / 2 : ℝ) ^ (1 / 6 : ℝ) ≤
      (132032364 / 10 ^ 8) * (25101274 / 10 ^ 5) * (1069913194 / 10 ^ 9) :=
    mul_le_mul h1 hs hs0 (by norm_num)
  nlinarith

/-- Page 47 equation 2.21, the A7 bracket, from an upper bound of A3 and a lower bound of A4
sharper than display 2.14. CONDITIONAL ON `hA3` and `hA4`.
The true values are A3 = 6.0234762835 and A4 = 1.1140732371. -/
theorem bracket_A7_lower_of (hA3 : A3 ≤ 602347635 / 10 ^ 8) (hA4 : 11140732 / 10 ^ 7 ≤ A4) :
    -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  unfold A7 A7one
  have hsplit : log (3 / 2 : ℝ) = log 3 - log 2 := by
    rw [log_div (by norm_num) (by norm_num)]
  rw [hsplit]
  have p1 := Real.pi_gt_d20
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l3a := Real.log_three_gt_d9
  have l3b := Real.log_three_lt_d9
  norm_num at p1 l2a l2b l3a l3b ⊢
  have hk : 0 ≤ 2 * log 2 + 2 * log 3 := by linarith
  have hm : A3 * (2 * log 2 + 2 * log 3) ≤ (602347635 / 10 ^ 8) * (2 * log 2 + 2 * log 3) :=
    mul_le_mul_of_nonneg_right hA3 hk
  have hpi : (3.14159265358979323846 : ℝ) ^ 2 ≤ π ^ 2 := by
    have : (0 : ℝ) ≤ 3.14159265358979323846 := by norm_num
    nlinarith
  nlinarith [mul_pos (by linarith : (0 : ℝ) < log 3 - log 2) (by linarith : (0 : ℝ) < log 3 - log 2)]

/-- LEAF: page 47 equation 2.21, the lower bracket -9.260623 < A7 at lambda = 3/2.
Only the lower side is used. MEDIUM for Open Math OS. -/
theorem bracket_A7_lower : -(9260623 / 1000000 : ℝ) ≤ A7 (3 / 2) := by
  -- OUT OF REACH here: certified A0, A2 and stieltjes1 to about 1e-8.
  have hA3 : A3 ≤ 602347635 / 10 ^ 8 := by sorry
  have hA4 : 11140732 / 10 ^ 7 ≤ A4 := by sorry
  exact bracket_A7_lower_of hA3 hA4

/-- LEAF: page 47 equation 2.22, the upper bracket A8 < 9310.077 at lambda = 3/2.
Only the upper side is used. MEDIUM for Open Math OS. -/
theorem bracket_A8_upper : A8 (3 / 2) ≤ (9310077 / 1000 : ℝ) := by
  -- OUT OF REACH here: a certified Euler product for H and C to about 1e-8.
  have hC : Ctw ≤ 132032364 / 10 ^ 8 := by sorry
  have hH : H (-(1 / 3 : ℝ)) ≤ 25101274 / 10 ^ 5 := by sorry
  exact bracket_A8_upper_of hC hH

/-- LEAF: page 47 equation 2.22, the upper bracket A9 < 29.50889 at lambda = 3/2.
Only the upper side is used. MEDIUM for Open Math OS. -/
theorem bracket_A9_upper : A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  -- OUT OF REACH here: a certified A0 to about 1e-8.
  have hA3 : A3 ≤ 602347635 / 10 ^ 8 := by sorry
  exact bracket_A9_upper_of hA3

/-- Assembly of `Decomp93.weighted_lower`, page 54, from the leaves above.
CONDITIONAL ON the five leaves. -/
theorem weighted_lower (x : ℝ) (hx : exp 24 ≤ x) :
    Decomp93.lowerPolynomial x < 8 * Ctw * Lemma3.S2 (sqrt (2 / 3 * x)) :=
  WeightedLower93.weighted_lower_of lemma3_eq314 bracket_A6_lower bracket_A7_lower
    bracket_A8_upper bracket_A9_upper x hx

end
end LeanLab.RieselVaughan1983.S106SplitDecomp93

#print axioms LeanLab.RieselVaughan1983.S106SplitDecomp93.weighted_lower
