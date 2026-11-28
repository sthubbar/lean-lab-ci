import LeanLab.HelfgottMajor.SPLIT_psi_le_rosser_schoenfeld
import LeanLab.LiuWang2002.Supply368

/-!
# Split of `psi_le_of_two_thousand_le` (`HelfgottMajor/SPLIT_psi_le_rosser_schoenfeld`)

The target is the range `2000 ≤ x` of Rosser and Schoenfeld 1962, Theorem 12:
`ψ(x) ≤ 1.03882 x`.  Page 77 of the paper splits it into three ranges, checked on the page
images of `papers/RosserSchoenfeld1962.pdf`, pages 77 and 78:

* `2000 ≤ x < 50653`, "by Theorem 18 and Table III"; here the part `x < 20000` is a finite
  check, proved below as
  `psi_le_of_two_thousand_le_of_lt` by a kernel check of `lcm(1, ..., N) · 5^N ≤ 14^N` and
  `2.8 ≤ e^{1.03882}`;
* `50653 ≤ x ≤ 10^8`, "by Theorem 18 and (4.12)"; with the rest `20000 ≤ x < 50653` of the
  first range this is leaf `psi_le_mid_range` on `20000 ≤ x ≤ 10^8`;
* `10^8 < x`, "by Table I as soon as we have justified the values in this table", leaf
  `psi_le_large_range`, resting on the explicit zeros of `ζ`.

AI wrote this Lean code.  Binary Goldbach is OPEN.
-/

namespace LeanLab.HelfgottMajor.SplitPsiTwoThousand

open Real LeanLab.HelfgottMajor.SplitPsiRosserSchoenfeld

/-- The kernel checker for `lcm(1, ..., n) · 5^n ≤ 14^n`, with accumulators, run from `n` on for
`k` steps; sound by `chkMid_sound`.  Helper for the range `2000 ≤ x < 20000` of Rosser and
Schoenfeld 1962 Theorem 12, page 77, where `ψ(x)/x ≤ 1.0099` leaves room for the ratio `2.8`. -/
def chkMid : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, l, a, b => decide (l * a ≤ b) &&
      chkMid k (n + 1) (Nat.lcm l (n + 1)) (a * 5) (b * 14)

/-- Soundness of `chkMid`, by induction on the number of steps. -/
theorem chkMid_sound : ∀ k n, chkMid k n (lcmRec n) (5 ^ n) (14 ^ n) = true →
    ∀ j < k, lcmRec (n + j) * 5 ^ (n + j) ≤ 14 ^ (n + j) := by
  intro k
  induction k with
  | zero => intro n _ j hj; omega
  | succ k ih =>
    intro n h j hj
    simp only [chkMid, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases j with _ | j
    · simpa using h.1
    · have h2 : chkMid k (n + 1) (lcmRec (n + 1)) (5 ^ (n + 1)) (14 ^ (n + 1)) = true := by
        simpa [lcmRec, pow_succ] using h.2
      have := ih (n + 1) h2 j (by omega)
      rwa [show n + 1 + j = n + (j + 1) by omega] at this

/-- The kernel check for `2000 ≤ n < 20000` by `decide +kernel`, kept below `50653` to stay under
8 GB of memory. -/
theorem chkMid_run : chkMid 18000 2000 (lcmRec 2000) (5 ^ 2000) (14 ^ 2000) = true := by
  decide +kernel

/-- `2.8 ≤ e^{1.03882}`, from `e > 2.7182818283` and `1 + x ≤ e^x`. -/
theorem exp_ge_two_point_eight : (2.8 : ℝ) ≤ Real.exp 1.03882 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.add_one_le_exp (0.03882 : ℝ)
  have h3 : Real.exp 1.03882 = Real.exp 1 * Real.exp 0.03882 := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith [Real.exp_pos 1, Real.exp_pos 0.03882]

/-- Rosser and Schoenfeld 1962, page 77, the part `2000 ≤ x < 20000` of the range
`2000 ≤ x < 50653` of Theorem 12, proved:
`ψ(x) = log lcm(1, ..., ⌊x⌋) ≤ ⌊x⌋ log 2.8 ≤ 1.03882 x`. -/
theorem psi_le_of_two_thousand_le_of_lt (x : ℝ) (hx : 2000 ≤ x) (hx' : x < 20000) :
    Chebyshev.psi x ≤ 1.03882 * x := by
  set N := ⌊x⌋₊ with hNdef
  have hN1 : 2000 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN2 : N < 20000 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx')
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcheck : lcmRec N * 5 ^ N ≤ 14 ^ N := by
    have := chkMid_sound 18000 2000 chkMid_run (N - 2000) (by omega)
    rwa [show 2000 + (N - 2000) = N by omega] at this
  rw [psi_eq_psi_floor, ← hNdef, Chebyshev.psi_eq_log_lcmUpto]
  have hpos : (0 : ℝ) < (Nat.lcmUpto N : ℝ) := by exact_mod_cast Nat.lcmUpto_pos N
  rw [Real.log_le_iff_le_exp hpos]
  have key : (Nat.lcmUpto N : ℝ) ≤ (2.8 : ℝ) ^ N := by
    rw [lcmRec_eq_lcmUpto] at hcheck
    have h' : (Nat.lcmUpto N : ℝ) * 5 ^ N ≤ 14 ^ N := by exact_mod_cast hcheck
    have hp : (0 : ℝ) < 5 ^ N := by positivity
    rw [show (2.8 : ℝ) = 14 / 5 by norm_num, div_pow, le_div_iff₀ hp]
    exact h'
  refine key.trans ?_
  calc (2.8 : ℝ) ^ N ≤ Real.exp 1.03882 ^ N :=
        pow_le_pow_left₀ (by norm_num) exp_ge_two_point_eight N
    _ = Real.exp (1.03882 * N) := by rw [mul_comm, Real.exp_nat_mul]
    _ ≤ Real.exp (1.03882 * x) := Real.exp_le_exp.mpr (by nlinarith)

/-- `ψ y ≤ 1.03883 y` for `0 ≤ y < 20000`, from the range `y ≤ 2000` of Rosser and Schoenfeld
1962, page 77 (proved in `SPLIT_psi_le_rosser_schoenfeld`) and the range `2000 ≤ y < 20000` of this
file. -/
private theorem psi_le_small (y : ℝ) (h0 : 0 ≤ y) (h : y < 20000) :
    Chebyshev.psi y ≤ 1.03883 * y := by
  set N := ⌊y⌋₊ with hN
  have hNy : (N : ℝ) ≤ y := Nat.floor_le h0
  rw [psi_eq_psi_floor, ← hN]
  rcases le_or_gt N 2000 with h1 | h1
  · refine (psi_le_of_le_two_thousand N h1).trans ?_
    nlinarith
  · have h2 : (2000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_of_lt h1
    have h3 : (N : ℝ) < 20000 := lt_of_le_of_lt hNy h
    have := psi_le_of_two_thousand_le_of_lt (N : ℝ) h2 h3
    linarith

/-- `x ^ (1/n) ≤ C` from `x ≤ C ^ n`, for `n > 0` and `C ≥ 0`. -/
private theorem rpow_inv_le {x C : ℝ} {n : ℕ} (hn : 0 < n) (hx0 : 0 ≤ x) (hC : 0 ≤ C)
    (h : x ≤ C ^ n) : x ^ ((n : ℝ)⁻¹) ≤ C := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hz : (0 : ℝ) < (n : ℝ)⁻¹ := by positivity
  have hCn : (0 : ℝ) ≤ (C ^ n : ℝ) := by positivity
  have key : ((C ^ n : ℝ)) ^ ((n : ℝ)⁻¹) = C := by
    rw [← Real.rpow_natCast C n, ← Real.rpow_mul hC]
    rw [mul_inv_cancel₀ (ne_of_gt hnR), Real.rpow_one]
  calc x ^ ((n : ℝ)⁻¹) ≤ ((C ^ n : ℝ)) ^ ((n : ℝ)⁻¹) :=
        (Real.rpow_le_rpow_iff hx0 hCn hz).mpr h
    _ = C := key

/-- `x ^ (1/2) ≤ x / 141` for `x ≥ 20000`, since `141 ≤ x ^ (1/2)` there. -/
private theorem rpow_half_le_div (x : ℝ) (hx : 20000 ≤ x) : x ^ ((2 : ℝ)⁻¹) ≤ x / 141 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hz : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hkey : ((141 : ℝ) ^ 2) ^ ((2 : ℝ)⁻¹) = 141 := by
    rw [← Real.rpow_natCast (141 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 141)]
    norm_num
  have h141 : (141 : ℝ) ≤ x ^ ((2 : ℝ)⁻¹) := by
    calc (141 : ℝ) = ((141 : ℝ) ^ 2) ^ ((2 : ℝ)⁻¹) := hkey.symm
      _ ≤ x ^ ((2 : ℝ)⁻¹) :=
          (Real.rpow_le_rpow_iff (by norm_num : (0 : ℝ) ≤ (141 : ℝ) ^ 2) hx0.le hz).mpr
            (by nlinarith)
  have hsq : x ^ ((2 : ℝ)⁻¹) * x ^ ((2 : ℝ)⁻¹) = x := by
    rw [← Real.rpow_add hx0 (2 : ℝ)⁻¹ (2 : ℝ)⁻¹]
    norm_num
  have hnn : (0 : ℝ) ≤ x ^ ((2 : ℝ)⁻¹) := Real.rpow_nonneg hx0.le _
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 141)]
  nlinarith

/-- Rosser and Schoenfeld 1962, page 77, the range `20000 ≤ x ≤ 10^8` of Theorem 12.
Below `50653` "by Theorem 18 and Table III", from `50653` on "by Theorem 18 and (4.12)"; here
instead from the explicit `θ` bound `θ(x) < 1.001093 x` for `x ≤ 10^8` (Schoenfeld 1976, display
5.1 star, `LeanLab.LiuWang2002.Task368.theta_small`) and Mathlib's
`psi_sub_theta_le_psi_add_psi_add_psi`: `ψ x ≤ θ x + ψ(x^{1/2}) + ψ(x^{1/3}) + ψ(x^{1/5})`, whose
three arguments are at most `10^4`, `465` and `40`, so that `ψ x ≤ 1.01027 x`. -/
theorem psi_le_mid_range (x : ℝ) (hx : 20000 ≤ x) (hx' : x ≤ 10 ^ 8) :
    Chebyshev.psi x ≤ 1.03882 * x := by
  have hx0 : (0 : ℝ) < x := by linarith
  have h8 : (10 : ℝ) ^ 8 = 100000000 := by norm_num
  have h8' : x ≤ 100000000 := by rw [← h8]; exact hx'
  have hrec := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have htheta : Chebyshev.theta x < 1.001093 * x :=
    LeanLab.LiuWang2002.Task368.theta_small x hx0 (by linarith)
  have hm : (0 : ℝ) < (10 : ℝ) ^ 8 := by norm_num
  have hs : x ^ ((2 : ℝ)⁻¹) ≤ 10 ^ 4 := by
    refine rpow_inv_le (n := 2) (by norm_num) hx0.le (by norm_num) ?_
    norm_num
    linarith
  have hc : x ^ ((3 : ℝ)⁻¹) ≤ 465 := by
    refine rpow_inv_le (n := 3) (by norm_num) hx0.le (by norm_num) ?_
    norm_num
    linarith
  have hd : x ^ ((5 : ℝ)⁻¹) ≤ 40 := by
    refine rpow_inv_le (n := 5) (by norm_num) hx0.le (by norm_num) ?_
    norm_num
    linarith
  have hsd : x ^ ((2 : ℝ)⁻¹) ≤ x / 141 := rpow_half_le_div x hx
  have hp1 := psi_le_small (x ^ ((2 : ℝ)⁻¹)) (Real.rpow_nonneg hx0.le _) (by linarith)
  have hp2 := psi_le_small (x ^ ((3 : ℝ)⁻¹)) (Real.rpow_nonneg hx0.le _) (by linarith)
  have hp3 := psi_le_small (x ^ ((5 : ℝ)⁻¹)) (Real.rpow_nonneg hx0.le _) (by linarith)
  nlinarith [hp1, hp2, hp3, hrec, htheta, hsd, hc, hd, hx]

/-- LEAF: Rosser and Schoenfeld 1962, pages 77 and 78, the range `10^8 < x` of Theorem 12, "by
Table I as soon as we have justified the values in this table", resting on the explicit zeros of
`ζ` and an explicit zero free region.  HARD. -/
theorem psi_le_large_range (x : ℝ) (hx : 10 ^ 8 < x) :
    Chebyshev.psi x ≤ 1.03882 * x := by
  sorry

/-- The parent leaf `psi_le_of_two_thousand_le`, verbatim, from the proved range and the two
range leaves. -/
theorem psi_le_of_two_thousand_le_split (x : ℝ) (hx : 2000 ≤ x) :
    Chebyshev.psi x ≤ 1.03882 * x := by
  rcases lt_or_ge x 20000 with h1 | h1
  · exact psi_le_of_two_thousand_le_of_lt x hx h1
  · rcases le_or_gt x (10 ^ 8) with h2 | h2
    · exact psi_le_mid_range x h1 h2
    · exact psi_le_large_range x h2

end LeanLab.HelfgottMajor.SplitPsiTwoThousand
