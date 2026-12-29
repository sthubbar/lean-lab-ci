/-
Split of Decomp119LeavesII.caseA_large into five leaves:
the raw display 5.34 estimate, the bound on its W-independent factor,
the algebraic normalization at V x and x / U x, and the two numerical
cells of the resulting bracket. No new definitions are introduced.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Decomp119LeavesII

namespace LeanLab.HelfgottArcs.Decomp119LeavesII
open LeanLab.HelfgottArcs.Decomp119

/-- LEAF: page 72 display 5.34, the raw Type II bound from the integral
representation and the pointwise Cauchy-Schwarz majorant, before the
normalization by x^{5/6} and the numerical comparison. -/
theorem caseA_large_bound534 (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1) (hq1 : 1 ≤ q')
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hhi : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) :
    ‖II α x‖ ≤
      4 * Real.sqrt 0.2347 *
          (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x)) +
            Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x) +
            (Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) + Real.sqrt ((q' : ℝ) * x)) * (2 / 3) *
              (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
                Real.log (V x) * Real.sqrt (Real.log (V x)))) +
        8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x)) := by
  sorry

/-- LEAF: page 72, the W-independent factor sqrt 2 x / (4 sqrt q') + sqrt (q' x)
is bounded by x^{2/3} sqrt (e^2 * 500 sqrt 6) / 2 + x^{5/6} / sqrt (500 sqrt 6)
from the two bounds on q'. -/
theorem caseA_large_B_le (x : ℝ) (q' : ℕ) (hx : 2.16e20 ≤ x)
    (hlo : x / (2 * Real.exp 2 * U x) < q')
    (hhi : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) :
    Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) + Real.sqrt ((q' : ℝ) * x) ≤
      x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
        x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6) := by
  sorry

/-- LEAF: page 72, the algebraic normalization of display 5.34 at the
endpoints V x and x / U x, with x^{1/6} and the bracket written in
sigma = log x / 3. -/
theorem caseA_large_Ebound_le_bracket (x B : ℝ) (hx : 2.16e20 ≤ x)
    (hB : B ≤ x ^ ((2 : ℝ) / 3) * Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 +
        x ^ ((5 : ℝ) / 6) / Real.sqrt (500 * Real.sqrt 6)) :
    (4 * Real.sqrt 0.2347 *
          (Real.sqrt 2 * x * (Real.log (V x) + 1) / (Real.sqrt (Real.log (V x)) * Real.sqrt (V x)) +
            Real.sqrt x * Real.sqrt (Real.log (x / U x)) * Real.sqrt (x / U x) +
            B * (2 / 3) *
              (Real.log (x / U x) * Real.sqrt (Real.log (x / U x)) -
                Real.log (V x) * Real.sqrt (Real.log (V x)))) +
        8 * Real.sqrt (1.0172 * 0.2347) * (x / Real.sqrt (V x)))
      ≤
      x ^ ((5 : ℝ) / 6) *
        ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
              (Real.sqrt (Real.log x / 3 - Real.log 3) +
                1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
            8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
          4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (1 / Real.sqrt (500 * Real.sqrt 6)) +
          2 * (4 * Real.sqrt 0.2347) / 3 *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) := by
  sorry

/-- LEAF: page 72, the bracket cell 15.6 <= sigma <= 16.6, bounded by
0.10198 (3 sigma)^{3/2}; the cellwise value is at most 0.09962 times that scale. -/
theorem caseA_large_bracket_cell1 (σ lc l3 tK isc : ℝ)
    (hσ1 : 15.6 ≤ σ) (hσ2 : σ ≤ 16.6)
    (hlc1 : 7.1 ≤ lc) (hlc2 : lc ≤ 8)
    (hl31 : 1 ≤ l3) (hl32 : l3 ≤ 1.1)
    (htK0 : 0 ≤ tK) (htK : tK ≤ 0.019419)
    (hi0 : 0 ≤ isc) (hi : isc ≤ 0.028575) :
    (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
          (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
      4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc +
      2 * (4 * Real.sqrt 0.2347) / 3 *
        ((2 * σ - lc) * Real.sqrt (2 * σ - lc) -
          (σ - l3) * Real.sqrt (σ - l3)) * (tK + isc) ≤
      0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
  sorry

/-- LEAF: page 72, the bracket cell sigma >= 16.6, bounded by
0.10198 (3 sigma)^{3/2}; the cellwise value is at most 0.10047 times that scale. -/
theorem caseA_large_bracket_cell2 (σ lc l3 tK isc : ℝ)
    (hσ : 16.6 ≤ σ)
    (hlc1 : 7.1 ≤ lc) (hlc2 : lc ≤ 8)
    (hl31 : 1 ≤ l3) (hl32 : l3 ≤ 1.1)
    (htK0 : 0 ≤ tK) (htK : tK ≤ 0.019419)
    (hi0 : 0 ≤ isc) (hi : isc ≤ 0.028575) :
    (4 * Real.sqrt 0.2347 * Real.sqrt 2 *
          (Real.sqrt (σ - l3) + 1 / Real.sqrt (σ - l3)) +
        8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
      4 * Real.sqrt 0.2347 * Real.sqrt (2 * σ - lc) * isc +
      2 * (4 * Real.sqrt 0.2347) / 3 *
        ((2 * σ - lc) * Real.sqrt (2 * σ - lc) -
          (σ - l3) * Real.sqrt (σ - l3)) * (tK + isc) ≤
      0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
  sorry

private lemma sqrt_le_of_le_sq_s (t b : ℝ) (hb : 0 ≤ b) (h : t ≤ b ^ 2) : Real.sqrt t ≤ b := by
  calc Real.sqrt t ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
    _ = b := Real.sqrt_sq hb

private lemma le_sqrt_of_sq_le_s (a t : ℝ) (ha : 0 ≤ a) (h : a ^ 2 ≤ t) : a ≤ Real.sqrt t := by
  rw [← Real.sqrt_sq ha]
  exact Real.sqrt_le_sqrt h

private lemma log3_bounds_s : 1 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.1 := by
  constructor <;> linarith [Real.log_three_gt_d9, Real.log_three_lt_d9]

private lemma logcc_bounds_s : 7.1 ≤ Real.log (500 * Real.sqrt 6) ∧
    Real.log (500 * Real.sqrt 6) ≤ 8 := by
  have h500 : Real.log (500 : ℝ) = 2 * Real.log 2 + 3 * Real.log 5 := by
    rw [show (500 : ℝ) = 2 ^ 2 * 5 ^ 3 by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hsqrt6 : Real.log (Real.sqrt 6) = (Real.log 2 + Real.log 3) / 2 := by
    rw [Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have hval : Real.log (500 * Real.sqrt 6) =
      (2 * Real.log 2 + 3 * Real.log 5) + (Real.log 2 + Real.log 3) / 2 := by
    rw [Real.log_mul (by positivity) (Real.sqrt_pos.2 (by norm_num)).ne', h500, hsqrt6]
  constructor <;> linarith [hval, Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

private lemma exp2_le_s : Real.exp 2 ≤ 7.38906 := by
  have h : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  calc Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 2
    _ ≤ 7.38906 := by norm_num

private lemma sqrt_e2cc_le_s : Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) ≤ 95.132 := by
  have h6 : Real.sqrt 6 ≤ 2.44949 := sqrt_le_of_le_sq_s 6 2.44949 (by norm_num) (by norm_num)
  have hcc : 500 * Real.sqrt 6 ≤ 1224.745 := by nlinarith [h6, Real.sqrt_nonneg 6]
  have hprod : Real.exp 2 * (500 * Real.sqrt 6) ≤ 7.38906 * 1224.745 :=
    mul_le_mul (exp2_le_s) hcc (by positivity) (by norm_num)
  exact sqrt_le_of_le_sq_s _ _ (by norm_num)
    (le_trans hprod (by norm_num : (7.38906 * 1224.745 : ℝ) ≤ 95.132 ^ 2))

private lemma sqrt_cc_ge_s : (34.996 : ℝ) ≤ Real.sqrt (500 * Real.sqrt 6) := by
  have h6 : (2.449489 : ℝ) ≤ Real.sqrt 6 :=
    le_sqrt_of_sq_le_s 2.449489 6 (by norm_num) (by norm_num)
  have hcc : (1224.7445 : ℝ) ≤ 500 * Real.sqrt 6 := by
    nlinarith [h6, Real.sqrt_nonneg 6]
  exact le_sqrt_of_sq_le_s 34.996 (500 * Real.sqrt 6) (by norm_num)
    (le_trans (by norm_num : (34.996 : ℝ) ^ 2 ≤ 1224.7445) hcc)

private lemma isc_le_s : 1 / Real.sqrt (500 * Real.sqrt 6) ≤ 0.028575 := by
  have h := sqrt_cc_ge_s
  have hpos : 0 < Real.sqrt (500 * Real.sqrt 6) := lt_of_lt_of_le (by norm_num) h
  rw [div_le_iff₀ hpos]
  nlinarith [h]

private lemma log_x_ge_s (x : ℝ) (hx : 2.16e20 ≤ x) : 46.8 ≤ Real.log x := by
  have hlog : Real.log (2.16e20) ≤ Real.log x :=
    Real.log_le_log (by norm_num) hx
  have hval : Real.log (2.16e20) =
      3 * (7 * Real.log 2 + Real.log 3 + 6 * Real.log 5) := by
    rw [show (2.16e20 : ℝ) = (6000000 : ℝ) ^ 3 by norm_num, Real.log_pow]
    have h6 : (6000000 : ℝ) = 2 ^ 7 * 3 * 5 ^ 6 := by norm_num
    rw [h6, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlow : (15.6 : ℝ) < 7 * Real.log 2 + Real.log 3 + 6 * Real.log 5 := by
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]
  linarith [hlog, hval, hlow]

private lemma x16_ge_s (x : ℝ) (hx : 2.16e20 ≤ x) : (2449.48 : ℝ) ≤ x ^ ((1 : ℝ) / 6) := by
  have hx0 : 0 < x := by linarith
  have hx13 : (6000000 : ℝ) ≤ x ^ ((1 : ℝ) / 3) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (6000000 : ℝ) ^ (3 : ℕ))
      (by linarith : (6000000 : ℝ) ^ (3 : ℕ) ≤ x) (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsq : (2449.48 : ℝ) ^ 2 ≤ x ^ ((1 : ℝ) / 3) := by nlinarith [hx13]
  have hsqrt : (2449.48 : ℝ) ≤ Real.sqrt (x ^ ((1 : ℝ) / 3)) :=
    le_sqrt_of_sq_le_s 2449.48 _ (by norm_num) hsq
  have heq : x ^ ((1 : ℝ) / 6) = Real.sqrt (x ^ ((1 : ℝ) / 3)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    norm_num
  rw [heq]
  exact hsqrt

private lemma tK_upper_s (x : ℝ) (hx : 2.16e20 ≤ x) :
    Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) ≤ 0.019419 := by
  have hnum := sqrt_e2cc_le_s
  have hr := x16_ge_s x hx
  have h1 : Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 ≤ 95.132 / 2 :=
    div_le_div_of_nonneg_right hnum (by norm_num)
  have h2 : (95.132 / 2 : ℝ) / 2449.48 ≤ 0.019419 := by
    have hmul : (95.132 / 2 : ℝ) ≤ (0.019419 : ℝ) * 2449.48 := by norm_num
    exact (div_le_iff₀ (a := (0.019419 : ℝ)) (b := (95.132 / 2 : ℝ)) (c := (2449.48 : ℝ))
      (by norm_num : (0 : ℝ) < 2449.48)).mpr hmul
  have hstep : Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) ≤
      (95.132 / 2) / 2449.48 :=
    div_le_div₀ (by positivity) h1 (by norm_num) hr
  linarith

/-- Assembly of Decomp119LeavesII.caseA_large from the five leaves, exact parent statement. -/
theorem caseA_large_split (x α : ℝ) (hx : 2.16e20 ≤ x) (a' : ℤ) (q' : ℕ) (δ' : ℝ)
    (h2α : 2 * α = a' / q' + δ' / x) (hg : Int.gcd a' q' = 1)
    (hδ : |δ' / x| ≤ 1 / (q' * (x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6))))
    (hlo : x / (2 * Real.exp 2 * U x) < q')
    (hhi : (q' : ℝ) ≤ x ^ ((2 : ℝ) / 3) / (500 * Real.sqrt 6)) :
    ‖II α x‖ ≤ 0.10198 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
  have hx0 : 0 < x := by linarith
  have hq0 : (0 : ℝ) < q' := by
    have hpos : 0 < x / (2 * Real.exp 2 * U x) := by
      apply div_pos hx0
      have hU : 0 < U x := by
        unfold U
        positivity
      positivity
    exact lt_trans hpos hlo
  have hq1 : 1 ≤ q' := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.cast_pos.mp hq0))
  have h1 := caseA_large_bound534 x α hx a' q' δ' h2α hg hq1 hδ hhi
  have h2 := caseA_large_B_le x q' hx hlo hhi
  have h3 := caseA_large_Ebound_le_bracket x
    (Real.sqrt 2 * x / (4 * Real.sqrt (q' : ℝ)) + Real.sqrt ((q' : ℝ) * x)) hx h2
  have h12 : ‖II α x‖ ≤ x ^ ((5 : ℝ) / 6) *
      ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
          8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)) +
        2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6))) := le_trans h1 h3
  set σ : ℝ := Real.log x / 3 with hσdef
  set lc : ℝ := Real.log (500 * Real.sqrt 6) with hlcdef
  set l3 : ℝ := Real.log 3 with hl3def
  set tK : ℝ := Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) with htKdef
  set isc : ℝ := 1 / Real.sqrt (500 * Real.sqrt 6) with hiscdef
  have hσge : 15.6 ≤ σ := by
    rw [hσdef]
    have h := log_x_ge_s x hx
    linarith
  obtain ⟨hlc1, hlc2⟩ := logcc_bounds_s
  obtain ⟨hl31, hl32⟩ := log3_bounds_s
  have htK0 : 0 ≤ tK := by
    rw [htKdef]
    have hx16pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx0 _
    have hnum0 : 0 ≤ Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) := Real.sqrt_nonneg _
    positivity
  have htK : tK ≤ 0.019419 := by
    rw [htKdef]
    exact tK_upper_s x hx
  have hisc0 : 0 ≤ isc := by
    rw [hiscdef]
    positivity
  have hisc : isc ≤ 0.028575 := by
    rw [hiscdef]
    exact isc_le_s
  have hcell : ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
          8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)) +
        2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6))) ≤
      0.10198 * (3 * σ * Real.sqrt (3 * σ)) := by
    rcases le_or_gt σ 16.6 with hle | hgt
    · exact caseA_large_bracket_cell1 σ lc l3 tK isc hσge hle hlc1 hlc2 hl31 hl32
        htK0 htK hisc0 hisc
    · exact caseA_large_bracket_cell2 σ lc l3 tK isc hgt.le hlc1 hlc2 hl31 hl32
        htK0 htK hisc0 hisc
  have hx56 : 0 ≤ x ^ ((5 : ℝ) / 6) := Real.rpow_nonneg hx0.le _
  have hstep : x ^ ((5 : ℝ) / 6) *
      ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
            (Real.sqrt (Real.log x / 3 - Real.log 3) +
              1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
          8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
        4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
          (1 / Real.sqrt (500 * Real.sqrt 6)) +
        2 * (4 * Real.sqrt 0.2347) / 3 *
          ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
              Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
            (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
          (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
            1 / Real.sqrt (500 * Real.sqrt 6))) ≤
      x ^ ((5 : ℝ) / 6) * (0.10198 * (3 * σ * Real.sqrt (3 * σ))) :=
    mul_le_mul_of_nonneg_left hcell hx56
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have h32 : Real.log x ^ ((3 : ℝ) / 2) = Real.log x * Real.sqrt (Real.log x) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hlogpos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  calc ‖II α x‖ ≤ x ^ ((5 : ℝ) / 6) *
        ((4 * Real.sqrt 0.2347 * Real.sqrt 2 *
              (Real.sqrt (Real.log x / 3 - Real.log 3) +
                1 / Real.sqrt (Real.log x / 3 - Real.log 3)) +
            8 * Real.sqrt (1.0172 * 0.2347)) * Real.sqrt 3 +
          4 * Real.sqrt 0.2347 * Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
            (1 / Real.sqrt (500 * Real.sqrt 6)) +
          2 * (4 * Real.sqrt 0.2347) / 3 *
            ((2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) *
                Real.sqrt (2 * (Real.log x / 3) - Real.log (500 * Real.sqrt 6)) -
              (Real.log x / 3 - Real.log 3) * Real.sqrt (Real.log x / 3 - Real.log 3)) *
            (Real.sqrt (Real.exp 2 * (500 * Real.sqrt 6)) / 2 / x ^ ((1 : ℝ) / 6) +
              1 / Real.sqrt (500 * Real.sqrt 6))) := h12
    _ ≤ x ^ ((5 : ℝ) / 6) * (0.10198 * (3 * σ * Real.sqrt (3 * σ))) := hstep
    _ = 0.10198 * x ^ ((5 : ℝ) / 6) * Real.log x ^ ((3 : ℝ) / 2) := by
        rw [hσdef, h32]
        have h3 : 3 * (Real.log x / 3) = Real.log x := by ring
        rw [h3]
        ring

end LeanLab.HelfgottArcs.Decomp119LeavesII
