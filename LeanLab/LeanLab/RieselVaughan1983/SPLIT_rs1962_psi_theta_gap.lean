import LeanLab.RieselVaughan1983.Decomp600
import LeanLab.HelfgottMajor.ThetaCert6528Sound

/-!
Split of the leaf `rs1962_psi_theta_gap` into five bounded range estimates.
The full interval from 0 up to 10^16 is partitioned into five contiguous ranges.
Each range estimate is the same gap inequality restricted to a strictly smaller
range, so it is strictly weaker than the whole-interval statement.
The assembly `rs1962_psi_theta_gap_split` has no sorry of its own and does not
use the original target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev Set

namespace LeanLab.RieselVaughan1983.Task600

/-! ### Private helpers for the range estimates.
This chat's tag is `_k7q2`. All helpers are `private`. No new definitions. -/

/-- `θ 2 = log 2`. -/
private theorem theta_two_k7q2 : Chebyshev.theta 2 = Real.log 2 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 2
  rw [show Nat.primesLE 2 = ({2} : Finset ℕ) by decide] at h
  exact h.trans (by simp)

/-- `θ 3 = log 6`. -/
private theorem theta_three_k7q2 : Chebyshev.theta 3 = Real.log 6 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 3
  rw [show Nat.primesLE 3 = ({2, 3} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 4 = log 6`. -/
private theorem theta_four_k7q2 : Chebyshev.theta 4 = Real.log 6 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 4
  rw [show Nat.primesLE 4 = ({2, 3} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 5 = log 30`. -/
private theorem theta_five_k7q2 : Chebyshev.theta 5 = Real.log 30 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 5
  rw [show Nat.primesLE 5 = ({2, 3, 5} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 6 = log 30`. -/
private theorem theta_six_k7q2 : Chebyshev.theta 6 = Real.log 30 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 6
  rw [show Nat.primesLE 6 = ({2, 3, 5} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 7 = log 210`. -/
private theorem theta_seven_k7q2 : Chebyshev.theta 7 = Real.log 210 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 7
  rw [show Nat.primesLE 7 = ({2, 3, 5, 7} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 8 = log 210`. -/
private theorem theta_eight_k7q2 : Chebyshev.theta 8 = Real.log 210 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 8
  rw [show Nat.primesLE 8 = ({2, 3, 5, 7} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 9 = log 210`. -/
private theorem theta_nine_k7q2 : Chebyshev.theta 9 = Real.log 210 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 9
  rw [show Nat.primesLE 9 = ({2, 3, 5, 7} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ 10 = log 210`. -/
private theorem theta_ten_k7q2 : Chebyshev.theta 10 = Real.log 210 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 10
  rw [show Nat.primesLE 10 = ({2, 3, 5, 7} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    ← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
    ← Real.log_mul (by norm_num) (by norm_num)] at h
  norm_num at h
  exact h

/-- `θ t = log 2` on `[2, 3)`. -/
private theorem theta_of_mem_two_three_k7q2 {t : ℝ} (h2 : 2 ≤ t) (h3 : t < 3) :
    Chebyshev.theta t = Real.log 2 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hf : ⌊t⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨?_, ?_⟩ <;> push_cast <;> linarith
  rw [hf]
  exact theta_two_k7q2

/-- `θ t = log 6` on `[3, 5)`. -/
private theorem theta_of_mem_three_five_k7q2 {t : ℝ} (h2 : 3 ≤ t) (h3 : t < 5) :
    Chebyshev.theta t = Real.log 6 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hle : ⌊t⌋₊ ≤ 4 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have h2' : (⌊t⌋₊ : ℝ) < 5 := lt_of_le_of_lt h1 h3
    have : ⌊t⌋₊ < 5 := by exact_mod_cast h2'
    omega
  have hge : 3 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have hf : ⌊t⌋₊ = 3 ∨ ⌊t⌋₊ = 4 := by omega
  rcases hf with h | h
  · rw [h]; exact theta_three_k7q2
  · rw [h]; exact theta_four_k7q2

/-- `θ t = log 30` on `[5, 7)`. -/
private theorem theta_of_mem_five_seven_k7q2 {t : ℝ} (h2 : 5 ≤ t) (h3 : t < 7) :
    Chebyshev.theta t = Real.log 30 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hle : ⌊t⌋₊ ≤ 6 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have h2' : (⌊t⌋₊ : ℝ) < 7 := lt_of_le_of_lt h1 h3
    have : ⌊t⌋₊ < 7 := by exact_mod_cast h2'
    omega
  have hge : 5 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have hf : ⌊t⌋₊ = 5 ∨ ⌊t⌋₊ = 6 := by omega
  rcases hf with h | h
  · rw [h]; exact theta_five_k7q2
  · rw [h]; exact theta_six_k7q2

/-- `θ t = log 210` on `[7, 11)`. -/
private theorem theta_of_mem_seven_eleven_k7q2 {t : ℝ} (h2 : 7 ≤ t) (h3 : t < 11) :
    Chebyshev.theta t = Real.log 210 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hle : ⌊t⌋₊ ≤ 10 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    have h2' : (⌊t⌋₊ : ℝ) < 11 := lt_of_le_of_lt h1 h3
    have : ⌊t⌋₊ < 11 := by exact_mod_cast h2'
    omega
  have hge : 7 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast h2)
  have hf : ⌊t⌋₊ = 7 ∨ ⌊t⌋₊ = 8 ∨ ⌊t⌋₊ = 9 ∨ ⌊t⌋₊ = 10 := by omega
  rcases hf with h | h | h | h
  · rw [h]; exact theta_seven_k7q2
  · rw [h]; exact theta_eight_k7q2
  · rw [h]; exact theta_nine_k7q2
  · rw [h]; exact theta_ten_k7q2

/-- Bounds for the real roots of the arguments. Both bounds are exact for perfect powers. -/
private theorem root_bounds_k7q2 {x : ℝ} (hx0 : 0 ≤ x) {k : ℕ} (hk : 0 < k) {lo hi : ℝ}
    (hlo : lo ^ k ≤ x) (hhi : x < hi ^ k) (hl0 : 0 ≤ lo) (hh0 : 0 ≤ hi) :
    lo ≤ x ^ (1 / (k : ℝ)) ∧ x ^ (1 / (k : ℝ)) < hi := by
  have hkp : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have e : (1 / (k : ℝ)) = (k : ℝ)⁻¹ := by ring
  have hrlo : lo ^ (k : ℝ) = lo ^ k := Real.rpow_natCast lo k
  have hrhi : hi ^ (k : ℝ) = hi ^ k := Real.rpow_natCast hi k
  rw [← hrlo] at hlo
  rw [← hrhi] at hhi
  rw [e]
  constructor
  · exact (le_rpow_inv_iff_of_pos hl0 hx0 hkp).mpr hlo
  · exact (rpow_inv_lt_iff_of_pos hx0 hh0 hkp).mpr hhi

/-- Lower bound for `log q` via a Taylor partial sum for `exp`. -/
private theorem log_le_of_taylor_k7q2 {q : ℕ} (hq : 0 < q) {u : ℝ} (hu : 0 ≤ u) {k : ℕ}
    (h : (q : ℝ) ≤ ∑ i ∈ Finset.range k, u ^ i / (i.factorial : ℝ)) : Real.log q ≤ u := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hq)]
  exact le_trans h (Real.sum_le_exp_of_nonneg hu k)

private theorem log_two_le_k7q2 : Real.log 2 ≤ 7 / 10 := by
  refine log_le_of_taylor_k7q2 (q := 2) (by norm_num) (u := 7 / 10) (by norm_num) (k := 6) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_three_le_k7q2 : Real.log 3 ≤ 11 / 10 := by
  refine log_le_of_taylor_k7q2 (q := 3) (by norm_num) (u := 11 / 10) (by norm_num) (k := 9) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_five_le_k7q2 : Real.log 5 ≤ 161 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 5) (by norm_num) (u := 161 / 100) (by norm_num) (k := 11) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_seven_le_k7q2 : Real.log 7 ≤ 195 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 7) (by norm_num) (u := 195 / 100) (by norm_num) (k := 11) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_six_le_k7q2 : Real.log 6 ≤ 9 / 5 := by
  have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 := log_two_le_k7q2
  have h3 := log_three_le_k7q2
  linarith

private theorem log_thirty_le_k7q2 : Real.log 30 ≤ 341 / 100 := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := log_two_le_k7q2
  have h3 := log_three_le_k7q2
  have h5 := log_five_le_k7q2
  linarith

private theorem log_210_le_k7q2 : Real.log 210 ≤ 536 / 100 := by
  have h210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h2 := log_two_le_k7q2
  have h3 := log_three_le_k7q2
  have h5 := log_five_le_k7q2
  have h7 := log_seven_le_k7q2
  linarith

/-- The five-term expansion of the Icc sum for `2 ≤ x`. -/
private theorem sum_Icc_two_six_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 2 6, f n = f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc 2 6 = ({2, 3, 4, 5, 6} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The `Icc 2 6` bound on the floor of `log x / log 2` for `x ≤ 100`. -/
private theorem floor_log_le_six_k7q2 {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 100) :
    ⌊log x / log 2⌋₊ ≤ 6 := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp [Real.log_zero]
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlt : log x / log 2 < 7 := by
    rw [div_lt_iff₀ hlog2]
    have hx128 : x < 128 := by linarith
    have hlog128 : log x < log 128 := Real.log_lt_log hx0 hx128
    have h7128 : log 128 = 7 * log 2 := by
      rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]; norm_num
    linarith
  by_contra h
  have h7 : 7 ≤ ⌊log x / log 2⌋₊ := by omega
  have h1 : (7 : ℝ) ≤ log x / log 2 := (Nat.le_floor_iff' (by norm_num)).mp h7
  linarith









private theorem log_eleven_le_k7q2 : Real.log 11 ≤ 24 / 10 := by
  refine log_le_of_taylor_k7q2 (q := 11) (by norm_num) (u := 24 / 10) (by norm_num) (k := 12) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_thirteen_le_k7q2 : Real.log 13 ≤ 257 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 13) (by norm_num) (u := 257 / 100) (by norm_num) (k := 12) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_seventeen_le_k7q2 : Real.log 17 ≤ 284 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 17) (by norm_num) (u := 284 / 100) (by norm_num) (k := 13) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_nineteen_le_k7q2 : Real.log 19 ≤ 295 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 19) (by norm_num) (u := 295 / 100) (by norm_num) (k := 13) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_twentythree_le_k7q2 : Real.log 23 ≤ 314 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 23) (by norm_num) (u := 314 / 100) (by norm_num) (k := 14) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_twentynine_le_k7q2 : Real.log 29 ≤ 337 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 29) (by norm_num) (u := 337 / 100) (by norm_num) (k := 15) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_thirtyone_le_k7q2 : Real.log 31 ≤ 344 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 31) (by norm_num) (u := 344 / 100) (by norm_num) (k := 15) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_thirtyseven_le_k7q2 : Real.log 37 ≤ 362 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 37) (by norm_num) (u := 362 / 100) (by norm_num) (k := 15) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_fortyone_le_k7q2 : Real.log 41 ≤ 372 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 41) (by norm_num) (u := 372 / 100) (by norm_num) (k := 15) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_fortythree_le_k7q2 : Real.log 43 ≤ 377 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 43) (by norm_num) (u := 377 / 100) (by norm_num) (k := 15) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_fortyseven_le_k7q2 : Real.log 47 ≤ 386 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 47) (by norm_num) (u := 386 / 100) (by norm_num) (k := 15) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_fiftythree_le_k7q2 : Real.log 53 ≤ 398 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 53) (by norm_num) (u := 398 / 100) (by norm_num) (k := 16) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_fiftynine_le_k7q2 : Real.log 59 ≤ 408 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 59) (by norm_num) (u := 408 / 100) (by norm_num) (k := 17) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_sixtyone_le_k7q2 : Real.log 61 ≤ 412 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 61) (by norm_num) (u := 412 / 100) (by norm_num) (k := 16) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_sixtyseven_le_k7q2 : Real.log 67 ≤ 421 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 67) (by norm_num) (u := 421 / 100) (by norm_num) (k := 17) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_seventyone_le_k7q2 : Real.log 71 ≤ 427 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 71) (by norm_num) (u := 427 / 100) (by norm_num) (k := 17) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_seventythree_le_k7q2 : Real.log 73 ≤ 430 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 73) (by norm_num) (u := 430 / 100) (by norm_num) (k := 17) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_seventynine_le_k7q2 : Real.log 79 ≤ 437 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 79) (by norm_num) (u := 437 / 100) (by norm_num) (k := 19) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_eightythree_le_k7q2 : Real.log 83 ≤ 442 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 83) (by norm_num) (u := 442 / 100) (by norm_num) (k := 18) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_eightynine_le_k7q2 : Real.log 89 ≤ 449 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 89) (by norm_num) (u := 449 / 100) (by norm_num) (k := 19) ?_
  norm_num [Finset.sum_range_succ]

private theorem log_ninetyseven_le_k7q2 : Real.log 97 ≤ 458 / 100 := by
  refine log_le_of_taylor_k7q2 (q := 97) (by norm_num) (u := 458 / 100) (by norm_num) (k := 18) ?_
  norm_num [Finset.sum_range_succ]

private theorem theta_le_10_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 11) :
    Chebyshev.theta t ≤ 536 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 10 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 11 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 11 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((10 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 536 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 10 = ({2, 3, 5, 7} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        linarith

private theorem theta_le_12_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 13) :
    Chebyshev.theta t ≤ 776 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 12 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 13 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 13 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((12 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 776 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 12 = ({2, 3, 5, 7, 11} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        linarith

private theorem theta_le_16_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 17) :
    Chebyshev.theta t ≤ 1033 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 16 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 17 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 17 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((16 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 1033 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 16 = ({2, 3, 5, 7, 11, 13} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        linarith

private theorem theta_le_18_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 19) :
    Chebyshev.theta t ≤ 1317 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 18 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 19 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 19 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((18 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 1317 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 18 = ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        linarith

private theorem theta_le_22_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 23) :
    Chebyshev.theta t ≤ 1612 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 22 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 23 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 23 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((22 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 1612 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 22 = ({2, 3, 5, 7, 11, 13, 17, 19} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        linarith

private theorem theta_le_28_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 29) :
    Chebyshev.theta t ≤ 1926 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 28 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 29 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 29 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((28 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 1926 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 28 = ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        linarith

private theorem theta_le_30_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 31) :
    Chebyshev.theta t ≤ 2263 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 30 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 31 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 31 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((30 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 2263 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 30 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        linarith

private theorem theta_le_36_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 37) :
    Chebyshev.theta t ≤ 2607 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 36 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 37 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 37 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((36 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 2607 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 36 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        linarith

private theorem theta_le_40_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 41) :
    Chebyshev.theta t ≤ 2969 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 40 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 41 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 41 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((40 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 2969 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 40 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        linarith

private theorem theta_le_42_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 43) :
    Chebyshev.theta t ≤ 3341 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 42 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 43 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 43 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((42 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 3341 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 42 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        linarith

private theorem theta_le_46_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 47) :
    Chebyshev.theta t ≤ 3718 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 46 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 47 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 47 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((46 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 3718 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 46 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        linarith

private theorem theta_le_52_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 53) :
    Chebyshev.theta t ≤ 4104 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 52 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 53 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 53 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((52 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 4104 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 52 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        linarith

private theorem theta_le_58_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 59) :
    Chebyshev.theta t ≤ 4502 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 58 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 59 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 59 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((58 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 4502 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 58 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        linarith

private theorem theta_le_60_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 61) :
    Chebyshev.theta t ≤ 4910 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 60 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 61 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 61 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((60 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 4910 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 60 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        linarith

private theorem theta_le_66_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 67) :
    Chebyshev.theta t ≤ 5322 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 66 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 67 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 67 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((66 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 5322 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 66 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        linarith

private theorem theta_le_70_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 71) :
    Chebyshev.theta t ≤ 5743 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 70 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 71 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 71 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((70 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 5743 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 70 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        linarith

private theorem theta_le_72_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 73) :
    Chebyshev.theta t ≤ 6170 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 72 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 73 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 73 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((72 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 6170 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 72 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        have h71 := log_seventyone_le_k7q2
        linarith

private theorem theta_le_78_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 79) :
    Chebyshev.theta t ≤ 6600 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 78 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 79 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 79 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((78 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 6600 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 78 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        have h71 := log_seventyone_le_k7q2
        have h73 := log_seventythree_le_k7q2
        linarith

private theorem theta_le_82_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 83) :
    Chebyshev.theta t ≤ 7037 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 82 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 83 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 83 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((82 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 7037 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 82 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        have h71 := log_seventyone_le_k7q2
        have h73 := log_seventythree_le_k7q2
        have h79 := log_seventynine_le_k7q2
        linarith

private theorem theta_le_88_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 89) :
    Chebyshev.theta t ≤ 7479 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 88 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 89 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 89 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((88 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 7479 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 88 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        have h71 := log_seventyone_le_k7q2
        have h73 := log_seventythree_le_k7q2
        have h79 := log_seventynine_le_k7q2
        have h83 := log_eightythree_le_k7q2
        linarith

private theorem theta_le_96_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 97) :
    Chebyshev.theta t ≤ 7928 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 96 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 97 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 97 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((96 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 7928 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 96 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        have h71 := log_seventyone_le_k7q2
        have h73 := log_seventythree_le_k7q2
        have h79 := log_seventynine_le_k7q2
        have h83 := log_eightythree_le_k7q2
        have h89 := log_eightynine_le_k7q2
        linarith

private theorem theta_le_100_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 101) :
    Chebyshev.theta t ≤ 8386 / 100 := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfl : ⌊t⌋₊ ≤ 100 := by
    have h1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have h2 : (⌊t⌋₊ : ℝ) < 101 := lt_of_le_of_lt h1 ht
    have : ⌊t⌋₊ < 101 := by exact_mod_cast h2
    omega
  calc Chebyshev.theta ⌊t⌋₊
      ≤ Chebyshev.theta ((100 : ℕ) : ℝ) := Chebyshev.theta_mono (by exact_mod_cast hfl)
    _ ≤ 8386 / 100 := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        rw [show Nat.primesLE 100 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) by decide]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        have h2 := log_two_le_k7q2
        have h3 := log_three_le_k7q2
        have h5 := log_five_le_k7q2
        have h7 := log_seven_le_k7q2
        have h11 := log_eleven_le_k7q2
        have h13 := log_thirteen_le_k7q2
        have h17 := log_seventeen_le_k7q2
        have h19 := log_nineteen_le_k7q2
        have h23 := log_twentythree_le_k7q2
        have h29 := log_twentynine_le_k7q2
        have h31 := log_thirtyone_le_k7q2
        have h37 := log_thirtyseven_le_k7q2
        have h41 := log_fortyone_le_k7q2
        have h43 := log_fortythree_le_k7q2
        have h47 := log_fortyseven_le_k7q2
        have h53 := log_fiftythree_le_k7q2
        have h59 := log_fiftynine_le_k7q2
        have h61 := log_sixtyone_le_k7q2
        have h67 := log_sixtyseven_le_k7q2
        have h71 := log_seventyone_le_k7q2
        have h73 := log_seventythree_le_k7q2
        have h79 := log_seventynine_le_k7q2
        have h83 := log_eightythree_le_k7q2
        have h89 := log_eightynine_le_k7q2
        have h97 := log_ninetyseven_le_k7q2
        linarith

/-- `θ t ≤ log 2` for `0 ≤ t < 3`. -/
private theorem theta_le_log_two_of_lt_three_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 3) :
    Chebyshev.theta t ≤ Real.log 2 := by
  rcases lt_or_ge t 2 with h | h
  · rw [Chebyshev.theta_eq_zero_of_lt_two h]; exact Real.log_nonneg (by norm_num)
  · rw [theta_of_mem_two_three_k7q2 h ht]

/-- `θ t ≤ log 6` for `0 ≤ t < 5`. -/
private theorem theta_le_log_six_of_lt_five_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 5) :
    Chebyshev.theta t ≤ Real.log 6 := by
  rcases lt_or_ge t 2 with h | h2
  · rw [Chebyshev.theta_eq_zero_of_lt_two h]; exact Real.log_nonneg (by norm_num)
  · rcases lt_or_ge t 3 with h | h3
    · rw [theta_of_mem_two_three_k7q2 h2 h]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · rw [theta_of_mem_three_five_k7q2 h3 ht]

/-- `θ t ≤ log 30` for `0 ≤ t < 7`. -/
private theorem theta_le_log_thirty_of_lt_seven_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 7) :
    Chebyshev.theta t ≤ Real.log 30 := by
  rcases lt_or_ge t 2 with h | h2
  · rw [Chebyshev.theta_eq_zero_of_lt_two h]; exact Real.log_nonneg (by norm_num)
  · rcases lt_or_ge t 3 with h | h3
    · rw [theta_of_mem_two_three_k7q2 h2 h]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · rcases lt_or_ge t 5 with h | h5
      · rw [theta_of_mem_three_five_k7q2 h3 h]
        exact Real.log_le_log (by norm_num) (by norm_num)
      · rw [theta_of_mem_five_seven_k7q2 h5 ht]

/-- `θ t ≤ log 210` for `0 ≤ t < 11`. -/
private theorem theta_le_log_210_of_lt_eleven_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 11) :
    Chebyshev.theta t ≤ Real.log 210 := by
  rcases lt_or_ge t 2 with h | h2
  · rw [Chebyshev.theta_eq_zero_of_lt_two h]; exact Real.log_nonneg (by norm_num)
  · rcases lt_or_ge t 3 with h | h3
    · rw [theta_of_mem_two_three_k7q2 h2 h]
      exact Real.log_le_log (by norm_num) (by norm_num)
    · rcases lt_or_ge t 5 with h | h5
      · rw [theta_of_mem_three_five_k7q2 h3 h]
        exact Real.log_le_log (by norm_num) (by norm_num)
      · rcases lt_or_ge t 7 with h | h7
        · rw [theta_of_mem_five_seven_k7q2 h5 h]
          exact Real.log_le_log (by norm_num) (by norm_num)
        · rw [theta_of_mem_seven_eleven_k7q2 h7 ht]

/-- `θ t ≤ t` for `2 ≤ t ≤ 100`, from the explicit tables. -/
private theorem theta_le_self_of_mem_k7q2 {t : ℝ} (h2 : 2 ≤ t) (ht : t ≤ 100) :
    Chebyshev.theta t ≤ t := by
  rcases lt_or_ge t 3 with h | h3
  · rw [theta_of_mem_two_three_k7q2 h2 h]
    have hlog := log_two_le_k7q2
    exact le_trans (le_trans hlog (by norm_num)) h2
  rcases lt_or_ge t 5 with h | h5
  · rw [theta_of_mem_three_five_k7q2 h3 h]
    have hlog := log_six_le_k7q2
    exact le_trans (le_trans hlog (by norm_num)) h3
  rcases lt_or_ge t 7 with h | h7
  · rw [theta_of_mem_five_seven_k7q2 h5 h]
    have hlog := log_thirty_le_k7q2
    exact le_trans (le_trans hlog (by norm_num)) h5
  rcases lt_or_ge t 11 with h | h11
  · have hθ := theta_le_log_210_of_lt_eleven_k7q2 (by linarith) h
    have hlog := log_210_le_k7q2
    exact le_trans (le_trans hθ (le_trans hlog (by norm_num))) h7
  rcases lt_or_ge t 13 with h | h13
  · have hθ := theta_le_12_k7q2 (by linarith) h
    have : (776 / 100 : ℝ) ≤ 11 := by norm_num
    exact le_trans (le_trans hθ this) h11
  rcases lt_or_ge t 17 with h | h17
  · have hθ := theta_le_16_k7q2 (by linarith) h
    have : (1033 / 100 : ℝ) ≤ 13 := by norm_num
    exact le_trans (le_trans hθ this) h13
  rcases lt_or_ge t 19 with h | h19
  · have hθ := theta_le_18_k7q2 (by linarith) h
    have : (1317 / 100 : ℝ) ≤ 17 := by norm_num
    exact le_trans (le_trans hθ this) h17
  rcases lt_or_ge t 23 with h | h23
  · have hθ := theta_le_22_k7q2 (by linarith) h
    have : (1612 / 100 : ℝ) ≤ 19 := by norm_num
    exact le_trans (le_trans hθ this) h19
  rcases lt_or_ge t 29 with h | h29
  · have hθ := theta_le_28_k7q2 (by linarith) h
    have : (1926 / 100 : ℝ) ≤ 23 := by norm_num
    exact le_trans (le_trans hθ this) h23
  rcases lt_or_ge t 31 with h | h31
  · have hθ := theta_le_30_k7q2 (by linarith) h
    have : (2263 / 100 : ℝ) ≤ 29 := by norm_num
    exact le_trans (le_trans hθ this) h29
  rcases lt_or_ge t 37 with h | h37
  · have hθ := theta_le_36_k7q2 (by linarith) h
    have : (2607 / 100 : ℝ) ≤ 31 := by norm_num
    exact le_trans (le_trans hθ this) h31
  rcases lt_or_ge t 41 with h | h41
  · have hθ := theta_le_40_k7q2 (by linarith) h
    have : (2969 / 100 : ℝ) ≤ 37 := by norm_num
    exact le_trans (le_trans hθ this) h37
  rcases lt_or_ge t 43 with h | h43
  · have hθ := theta_le_42_k7q2 (by linarith) h
    have : (3341 / 100 : ℝ) ≤ 41 := by norm_num
    exact le_trans (le_trans hθ this) h41
  rcases lt_or_ge t 47 with h | h47
  · have hθ := theta_le_46_k7q2 (by linarith) h
    have : (3718 / 100 : ℝ) ≤ 43 := by norm_num
    exact le_trans (le_trans hθ this) h43
  rcases lt_or_ge t 53 with h | h53
  · have hθ := theta_le_52_k7q2 (by linarith) h
    have : (4104 / 100 : ℝ) ≤ 47 := by norm_num
    exact le_trans (le_trans hθ this) h47
  rcases lt_or_ge t 59 with h | h59
  · have hθ := theta_le_58_k7q2 (by linarith) h
    have : (4502 / 100 : ℝ) ≤ 53 := by norm_num
    exact le_trans (le_trans hθ this) h53
  rcases lt_or_ge t 61 with h | h61
  · have hθ := theta_le_60_k7q2 (by linarith) h
    have : (4910 / 100 : ℝ) ≤ 59 := by norm_num
    exact le_trans (le_trans hθ this) h59
  rcases lt_or_ge t 67 with h | h67
  · have hθ := theta_le_66_k7q2 (by linarith) h
    have : (5322 / 100 : ℝ) ≤ 61 := by norm_num
    exact le_trans (le_trans hθ this) h61
  rcases lt_or_ge t 71 with h | h71
  · have hθ := theta_le_70_k7q2 (by linarith) h
    have : (5743 / 100 : ℝ) ≤ 67 := by norm_num
    exact le_trans (le_trans hθ this) h67
  rcases lt_or_ge t 73 with h | h73
  · have hθ := theta_le_72_k7q2 (by linarith) h
    have : (6170 / 100 : ℝ) ≤ 71 := by norm_num
    exact le_trans (le_trans hθ this) h71
  rcases lt_or_ge t 79 with h | h79
  · have hθ := theta_le_78_k7q2 (by linarith) h
    have : (6600 / 100 : ℝ) ≤ 73 := by norm_num
    exact le_trans (le_trans hθ this) h73
  rcases lt_or_ge t 83 with h | h83
  · have hθ := theta_le_82_k7q2 (by linarith) h
    have : (7037 / 100 : ℝ) ≤ 79 := by norm_num
    exact le_trans (le_trans hθ this) h79
  rcases lt_or_ge t 89 with h | h89
  · have hθ := theta_le_88_k7q2 (by linarith) h
    have : (7479 / 100 : ℝ) ≤ 83 := by norm_num
    exact le_trans (le_trans hθ this) h83
  rcases lt_or_ge t 97 with h | h97
  · have hθ := theta_le_96_k7q2 (by linarith) h
    have : (7928 / 100 : ℝ) ≤ 89 := by norm_num
    exact le_trans (le_trans hθ this) h89
  · have hθ := theta_le_100_k7q2 (by linarith) (by linarith)
    have : (8386 / 100 : ℝ) ≤ 97 := by norm_num
    exact le_trans (le_trans hθ this) h97

/-- The thirteen-term expansion of the Icc sum for `2 ≤ x`. -/
private theorem sum_Icc_two_thirteen_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 2 13, f n = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [show Finset.Icc 2 13 = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The `Icc 2 13` bound on the floor of `log x / log 2` for `x ≤ 10^4`. -/
private theorem floor_log_le_thirteen_k7q2 {x : ℝ} (hx : 0 < x) (hu : x ≤ 10 ^ 4) :
    ⌊log x / log 2⌋₊ ≤ 13 := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlt : log x / log 2 < 14 := by
    rw [div_lt_iff₀ hlog2]
    have hx16k : x < 16384 := by linarith
    have hlog : log x < log 16384 := Real.log_lt_log hx hx16k
    have h14 : log 16384 = 14 * log 2 := by
      rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; norm_num
    linarith
  by_contra h
  have h14 : 14 ≤ ⌊log x / log 2⌋₊ := by omega
  have h1 : (14 : ℝ) ≤ log x / log 2 := (Nat.le_floor_iff' (by norm_num)).mp h14
  linarith

/-! ### The certificate for `θ t ≤ t` on `(100, 10^4]`, used for the `mid` range.
One new import, `LeanLab.HelfgottMajor.ThetaCert6528Sound`, whose closure contains no `sorry`
and no cycle back to this folder; the kernel window `win_mid_k7q2` is checked by
`decide +kernel`. This is the one import exception for this unit. -/

/-- The certificate window for the `mid` range: `run` from `ThetaCert6528Defs` starting at
`n = 100` with `F = fac 100` (`gcd`-coprime to every prime `> 100`), `D = 10^12`, the initial
state `L = 4620000000000` (`≥ D·log 100`), `S = 0` and the accumulator constant
`V = 85000000000000` (`≥ D·θ(100)`), runs `9900` steps and ends at `n = 10000` with
`L = 9230128523519`, `S = 9835807848882047`. The constants were generated by simulation of the
checker; the equation is checked here by the kernel. -/
private theorem win_mid_k7q2 :
    LeanLab.HelfgottMajor.ThetaCert6528Defs.run (LeanLab.HelfgottMajor.ThetaCert6528Defs.fac 100)
      (10 ^ 12) 85000000000000 9230128523519 9835807848882047
      9900 100 4620000000000 0 = true := by decide +kernel

/-- `log 100 ≤ 462 / 100`, from `log 100 = 2 * log 2 + 2 * log 5` and the prime-log bounds. -/
private theorem log_hundred_le_k7q2 : Real.log 100 ≤ 462 / 100 := by
  have h2 := log_two_le_k7q2
  have h5 := log_five_le_k7q2
  have e : Real.log 100 = 2 * Real.log 2 + 2 * Real.log 5 := by
    rw [show (100 : ℝ) = 2 ^ 2 * 5 ^ 2 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    ring
  rw [e]
  linarith

/-- The sum of the `25` prime logs below `100`, bounded by the `25` prime-log bounds. -/
private theorem theta_hundred_le_k7q2 : Chebyshev.theta ((100 : ℕ) : ℝ) ≤ 8386 / 100 := by
  have h := Chebyshev.theta_eq_sum_primesLE_log 100
  rw [show Nat.primesLE 100 = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) by decide] at h
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at h
  push_cast at h
  have h2 := log_two_le_k7q2
  have h3 := log_three_le_k7q2
  have h5 := log_five_le_k7q2
  have h7 := log_seven_le_k7q2
  have h11 := log_eleven_le_k7q2
  have h13 := log_thirteen_le_k7q2
  have h17 := log_seventeen_le_k7q2
  have h19 := log_nineteen_le_k7q2
  have h23 := log_twentythree_le_k7q2
  have h29 := log_twentynine_le_k7q2
  have h31 := log_thirtyone_le_k7q2
  have h37 := log_thirtyseven_le_k7q2
  have h41 := log_fortyone_le_k7q2
  have h43 := log_fortythree_le_k7q2
  have h47 := log_fortyseven_le_k7q2
  have h53 := log_fiftythree_le_k7q2
  have h59 := log_fiftynine_le_k7q2
  have h61 := log_sixtyone_le_k7q2
  have h67 := log_sixtyseven_le_k7q2
  have h71 := log_seventyone_le_k7q2
  have h73 := log_seventythree_le_k7q2
  have h79 := log_seventynine_le_k7q2
  have h83 := log_eightythree_le_k7q2
  have h89 := log_eightynine_le_k7q2
  have h97 := log_ninetyseven_le_k7q2
  linarith [h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59,
    h61, h67, h71, h73, h79, h83, h89, h97]

/-- The integer certificate for `θ m < m` on `100 < m ≤ 10000`: `run_sound` applied to the
window, with `V ≥ D·θ(100)` from `theta_hundred_le_k7q2`. -/
private theorem theta_lt_nat_mid_k7q2 {m : ℕ} (h1 : 100 < m) (h2 : m ≤ 10000) :
    Chebyshev.theta (m : ℝ) < (m : ℝ) := by
  have hF : ∀ p : ℕ, p.Prime → 100 < p →
      Nat.gcd (LeanLab.HelfgottMajor.ThetaCert6528Defs.fac 100) p = 1 :=
    fun p hp hlt => LeanLab.HelfgottMajor.ThetaCert6528Sound.gcd_fac_prime hp hlt
  have hD : (0 : ℕ) < 10 ^ 12 := by norm_num
  have hlog100 : Real.log ((100 : ℕ) : ℝ) ≤ (462 / 100 : ℝ) := by
    have h := log_hundred_le_k7q2
    rw [show ((100 : ℕ) : ℝ) = (100 : ℝ) by norm_num] at *
    linarith
  have hθa : Chebyshev.theta ((100 : ℕ) : ℝ) ≤ (8386 / 100 : ℝ) := by
    have h := theta_hundred_le_k7q2
    rwa [show ((100 : ℕ) : ℝ) = (100 : ℝ) by norm_num] at *
  have J0 : LeanLab.HelfgottMajor.ThetaCert6528Sound.Jinv 100 (10 ^ 12) 85000000000000
      100 4620000000000 0 := by
    refine ⟨le_rfl, by norm_num, ?_, by simp, by norm_num⟩
    have h := mul_le_mul_of_nonneg_left hlog100 (by positivity : (0:ℝ) ≤ (10 ^ 12 : ℝ))
    push_cast
    norm_num at h ⊢
    linarith
  obtain ⟨A, _⟩ := LeanLab.HelfgottMajor.ThetaCert6528Sound.run_sound _ _ _ _ _ _ hD hF _ _ _ _ J0
    win_mid_k7q2
  have key := A m h1 h2
  have hθa' := mul_le_mul_of_nonneg_left hθa
    (Nat.cast_nonneg (10 ^ 12 : ℕ) : (0:ℝ) ≤ ((10 ^ 12 : ℕ) : ℝ))
  have hbig : ((10 ^ 12 : ℕ) : ℝ) * Chebyshev.theta (m : ℝ) < ((10 ^ 12 : ℕ) : ℝ) * (m : ℝ) := by
    push_cast at key hθa' ⊢
    nlinarith [key, hθa']
  exact lt_of_mul_lt_mul_left hbig (Nat.cast_nonneg (10 ^ 12 : ℕ))

/-- `θ t < t` for real `100 < t ≤ 10 ^ 4`, from the integer certificate and
`Chebyshev.theta_eq_theta_coe_floor`. -/
private theorem theta_lt_real_mid_k7q2 {t : ℝ} (h1 : 100 < t) (ht : t ≤ 10000) :
    Chebyshev.theta t < t := by
  rw [Chebyshev.theta_eq_theta_coe_floor t]
  have hfloor0 : 100 ≤ ⌊t⌋₊ := by
    have h := Nat.le_floor (show ((100 : ℕ) : ℝ) ≤ t by exact_mod_cast h1.le)
    exact_mod_cast h
  have hfloor1 : ⌊t⌋₊ ≤ 10000 := by
    have h := Nat.floor_le (show (0:ℝ) ≤ t by linarith)
    have h' : (⌊t⌋₊ : ℝ) ≤ 10000 := by linarith
    exact_mod_cast h'
  by_cases h100 : ⌊t⌋₊ = 100
  · rw [h100]
    have hθ := theta_hundred_le_k7q2
    norm_cast at hθ ⊢
    linarith
  · have h101 : 100 < ⌊t⌋₊ := lt_of_le_of_ne hfloor0 (Ne.symm h100)
    have hcert := theta_lt_nat_mid_k7q2 h101 hfloor1
    have hle : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
    linarith

private theorem sum_Icc_two_fifteen_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 2 15, f n = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [show Finset.Icc 2 15 = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) by decide,
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_Icc_two_twentysix_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 2 26, f n = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 := by
  rw [show Finset.Icc 2 26 = ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26} : Finset ℕ) by decide,
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_Icc_four_thirteen_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 4 13, f n = f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  rw [show Finset.Icc 4 13 = ({4, 5, 6, 7, 8, 9, 10, 11, 12, 13} : Finset ℕ) by decide,
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_Icc_four_fifteen_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 4 15, f n = f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  rw [show Finset.Icc 4 15 = ({4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} : Finset ℕ) by decide,
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem sum_Icc_four_twentysix_k7q2 (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 4 26, f n = f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 + f 24 + f 25 + f 26 := by
  rw [show Finset.Icc 4 26 = ({4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26} : Finset ℕ) by decide,
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- The `Icc 2 13` bound on the floor of `log x / log 2` for `x < 2^14` (the `segA` range). -/
private theorem floor_log_le_thirteen_of_lt_k7q2 {x : ℝ} (hx : 0 < x) (hu : x < 16384) :
    ⌊log x / log 2⌋₊ ≤ 13 := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlt : log x / log 2 < 14 := by
    rw [div_lt_iff₀ hlog2]
    have hlog : log x < log 16384 := Real.log_lt_log hx hu
    have h14 : log 16384 = 14 * log 2 := by
      rw [show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow]; norm_num
    linarith
  by_contra h
  have h14 : 14 ≤ ⌊log x / log 2⌋₊ := by omega
  have h1 : (14 : ℝ) ≤ log x / log 2 := (Nat.le_floor_iff' (by norm_num)).mp h14
  linarith

/-- The `Icc 2 15` bound on the floor of `log x / log 2` for `x < 2^16` (the `segB` range). -/
private theorem floor_log_le_fifteen_of_lt_k7q2 {x : ℝ} (hx : 0 < x) (hu : x < 65536) :
    ⌊log x / log 2⌋₊ ≤ 15 := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlt : log x / log 2 < 16 := by
    rw [div_lt_iff₀ hlog2]
    have hlog : log x < log 65536 := Real.log_lt_log hx hu
    have h16 : log 65536 = 16 * log 2 := by
      rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
    linarith
  by_contra h
  have h16 : 16 ≤ ⌊log x / log 2⌋₊ := by omega
  have h1 : (16 : ℝ) ≤ log x / log 2 := (Nat.le_floor_iff' (by norm_num)).mp h16
  linarith

/-- The `Icc 2 26` bound on the floor of `log x / log 2` for `x ≤ 10^8` (the `segC` range). -/
private theorem floor_log_le_twentysix_k7q2 {x : ℝ} (hx : 0 < x) (hu : x ≤ 10 ^ 8) :
    ⌊log x / log 2⌋₊ ≤ 26 := by
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlt : log x / log 2 < 27 := by
    rw [div_lt_iff₀ hlog2]
    have hlog : log x ≤ log (10 ^ 8) := Real.log_le_log hx hu
    have h27 : log ((2 : ℝ) ^ 27) = 27 * log 2 := by
      rw [Real.log_pow]; norm_num
    have h2x : (10 : ℝ) ^ 8 < 2 ^ 27 := by norm_num
    have hlog27 : log (10 ^ 8) < 27 * log 2 := by
      have h := Real.log_lt_log (by positivity : (0:ℝ) < 10 ^ 8) h2x
      rwa [h27] at h
    linarith
  by_contra h
  have h27 : 27 ≤ ⌊log x / log 2⌋₊ := by omega
  have h1 : (27 : ℝ) ≤ log x / log 2 := (Nat.le_floor_iff' (by norm_num)).mp h27
  linarith


/-- Generic: from an integer check, bound a negative rational power. -/
private theorem rpow_frac_le_k7q2 {a : ℕ} (ha : 1 ≤ a) {k p q : ℕ} (hk : 3 < k) (hp : 0 < p)
    (hq : 0 < q) (hc : q ^ (3 * k) ≤ p ^ (3 * k) * a ^ (k - 3)) :
    (a : ℝ) ^ ((3 - (k : ℝ)) / (3 * (k : ℝ))) ≤ (p : ℝ) / q := by
  have ha0 : (0:ℝ) < (a:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ha
  have hk3 : (3:ℝ) - (k:ℝ) = -((k:ℝ) - 3) := by ring
  rw [hk3]
  rw [show -((k:ℝ) - 3) / (3 * (k:ℝ)) = -(((k:ℝ) - 3) / (3 * (k:ℝ))) by ring]
  rw [Real.rpow_neg ha0.le]
  have hpR : (0:ℝ) < (p:ℝ) := by exact_mod_cast hp
  have hqR : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  set u := (a:ℝ) ^ ((1:ℝ) / (3 * (k:ℝ))) with hu_def
  have hu0 : 0 < u := Real.rpow_pos_of_pos ha0 _
  have hu3k : u ^ (3 * k) = (a:ℝ) := by
    rw [hu_def, ← Real.rpow_natCast ((a:ℝ) ^ ((1:ℝ) / (3 * (k:ℝ)))) (3 * k), ← Real.rpow_mul ha0.le]
    have e : (1:ℝ) / (3 * (k:ℝ)) * ((3 * k : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [e, Real.rpow_one]
  have hupow : (u ^ (k - 3)) ^ (3 * k) = (a:ℝ) ^ (k - 3) := by
    rw [← pow_mul, mul_comm (k - 3) (3 * k), pow_mul, hu3k]
  have hcR : (q:ℝ) ^ (3 * k) ≤ (p:ℝ) ^ (3 * k) * (a:ℝ) ^ (k - 3) := by exact_mod_cast hc
  have hpow : ((q:ℝ) / (p:ℝ)) ^ (3 * k) ≤ (a:ℝ) ^ (k - 3) := by
    have hp3 : (0:ℝ) < (p:ℝ) ^ (3 * k) := by positivity
    have h1 : ((q:ℝ) / (p:ℝ)) ^ (3 * k) * (p:ℝ) ^ (3 * k) = (q:ℝ) ^ (3 * k) := by
      rw [← mul_pow, div_mul_cancel₀ _ (ne_of_gt hpR)]
    have h2 : (q:ℝ) ^ (3 * k) ≤ (a:ℝ) ^ (k - 3) * (p:ℝ) ^ (3 * k) := by
      rw [mul_comm ((a:ℝ) ^ (k - 3)) ((p:ℝ) ^ (3 * k))]; exact hcR
    have h3 : ((q:ℝ) / (p:ℝ)) ^ (3 * k) * (p:ℝ) ^ (3 * k) ≤ (a:ℝ) ^ (k - 3) * (p:ℝ) ^ (3 * k) := by
      rw [h1]; exact h2
    exact le_of_mul_le_mul_right h3 hp3
  have hqp : (q:ℝ) / (p:ℝ) ≤ u ^ (k - 3) := by
    have h0 : (0:ℝ) ≤ (q:ℝ) / (p:ℝ) := by positivity
    have h1 : (0:ℝ) ≤ u ^ (k - 3) := pow_nonneg hu0.le _
    exact (pow_le_pow_iff_left₀ h0 h1 (by omega : 3 * k ≠ 0)).mp (by rw [hupow]; exact hpow)
  have hk3r : (((k - 3 : ℕ)) : ℝ) = (k:ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_ofNat]
  have hgoal : ((a:ℝ) ^ (((k:ℝ) - 3) / (3 * (k:ℝ))))⁻¹ = (u ^ (k - 3))⁻¹ := by
    rw [hu_def, ← Real.rpow_natCast ((a:ℝ) ^ ((1:ℝ) / (3 * (k:ℝ)))) (k - 3), ← Real.rpow_mul ha0.le,
      hk3r]
    ring
  rw [hgoal]
  have h1 : (0:ℝ) < u ^ (k - 3) := pow_pos hu0 _
  have h2 : (q:ℝ) ≤ (p:ℝ) * u ^ (k - 3) := by
    have h3 := hqp
    rw [div_le_iff₀ hpR] at h3
    linarith
  rw [inv_le_iff_one_le_mul₀ h1]
  have h4 : (p:ℝ) / q * u ^ (k - 3) = ((p:ℝ) * u ^ (k - 3)) / q := by ring
  rw [h4, le_div_iff₀ hqR]
  nlinarith [h2]

/-- Generic: term bound from the integer check. -/
private theorem rpow_term_le_k7q2 {x : ℝ} (hx : (0:ℝ) < x) {a : ℕ} (ha1 : 1 ≤ a) (ha : (a:ℝ) ≤ x)
    {k p q : ℕ} (hk : 3 < k) (hp : 0 < p) (hq : 0 < q)
    (hc : q ^ (3 * k) ≤ p ^ (3 * k) * a ^ (k - 3)) :
    x ^ ((1 : ℝ) / (k : ℝ)) ≤ x ^ ((1 : ℝ) / 3) * ((p : ℝ) / q) := by
  have ha0 : (0:ℝ) < (a:ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ha1
  have hz : ((3:ℝ) - (k:ℝ)) / (3 * (k:ℝ)) ≤ 0 := by
    have hk' : (3:ℝ) ≤ (k:ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have h3k : (0:ℝ) < 3 * (k:ℝ) := by positivity
    apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hmono := Real.rpow_le_rpow_of_nonpos ha0 ha hz
  have hfrac := rpow_frac_le_k7q2 ha1 hk hp hq hc
  have e : x ^ ((1:ℝ) / 3) * x ^ (((3:ℝ) - (k:ℝ)) / (3 * (k:ℝ))) = x ^ ((1:ℝ) / (k:ℝ)) := by
    rw [← Real.rpow_add hx]
    congr 1
    push_cast
    field_simp
    ring
  rw [← e]
  exact mul_le_mul_of_nonneg_left (hmono.trans hfrac) (Real.rpow_nonneg hx.le _)

/-- The `Icc 4 13` bound `∑ x^{1/k} ≤ 2 * x^{1/3}` on the band `[10000, 16384)`.
Every term is bounded pointwise against a rational; the rational sum is `≤ 2`. -/
private theorem sum_rpow_le_two_cbrt_segA_k7q2 {x : ℝ} (hx : (10000 : ℝ) ≤ x) :
    ∑ k ∈ Finset.Icc 4 13, x ^ ((1 : ℝ) / ((k : ℕ) : ℝ)) ≤ 369 / 200 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : (0:ℝ) < x := by linarith
  have ha : ((10000 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
  rw [sum_Icc_four_thirteen_k7q2]
  have t4 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 4) (p := 93) (q := 200) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t5 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 5) (p := 293) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t6 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 6) (p := 27) (q := 125) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t7 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 7) (p := 87) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t8 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 8) (p := 147) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t9 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 9) (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t10 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 10) (p := 117) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t11 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 11) (p := 27) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t12 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 12) (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t13 := rpow_term_le_k7q2 hx0 (a := 10000) (by norm_num) ha (k := 13) (p := 19) (q := 200) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hxr : (0:ℝ) ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
  nlinarith [t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, hxr]

/-- The `Icc 4 15` bound `∑ x^{1/k} ≤ 2 * x^{1/3}` on the band `[16384, 65536)`.
Every term is bounded pointwise against a rational; the rational sum is `≤ 2`. -/
private theorem sum_rpow_le_two_cbrt_segB_k7q2 {x : ℝ} (hx : (16384 : ℝ) ≤ x) :
    ∑ k ∈ Finset.Icc 4 15, x ^ ((1 : ℝ) / ((k : ℕ) : ℝ)) ≤ 371 / 200 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : (0:ℝ) < x := by linarith
  have ha : ((16384 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
  rw [sum_Icc_four_fifteen_k7q2]
  have t4 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 4) (p := 223) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t5 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 5) (p := 11) (q := 40) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t6 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 6) (p := 199) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t7 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 7) (p := 79) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t8 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 8) (p := 133) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t9 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 9) (p := 29) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t10 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 10) (p := 13) (q := 125) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t11 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 11) (p := 12) (q := 125) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t12 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 12) (p := 89) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t13 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 13) (p := 21) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t14 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 14) (p := 79) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t15 := rpow_term_le_k7q2 hx0 (a := 16384) (by norm_num) ha (k := 15) (p := 19) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hxr : (0:ℝ) ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
  nlinarith [t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, hxr]

/-- The `Icc 4 26` bound `∑ x^{1/k} ≤ 2 * x^{1/3}` on the band `[65536, 10 ^ 8)`.
Every term is bounded pointwise against a rational; the rational sum is `≤ 2`. -/
private theorem sum_rpow_le_two_cbrt_segC_k7q2 {x : ℝ} (hx : (65536 : ℝ) ≤ x) :
    ∑ k ∈ Finset.Icc 4 26, x ^ ((1 : ℝ) / ((k : ℕ) : ℝ)) ≤ 1939 / 1000 * x ^ ((1 : ℝ) / 3) := by
  have hx0 : (0:ℝ) < x := by linarith
  have ha : ((65536 : ℕ) : ℝ) ≤ x := by exact_mod_cast hx
  rw [sum_Icc_four_twentysix_k7q2]
  have t4 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 4) (p := 397) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t5 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 5) (p := 57) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t6 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 6) (p := 79) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t7 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 7) (p := 121) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t8 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 8) (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t9 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 9) (p := 43) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t10 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 10) (p := 19) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t11 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 11) (p := 17) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t12 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 12) (p := 63) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t13 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 13) (p := 59) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t14 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 14) (p := 11) (q := 200) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t15 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 15) (p := 13) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t16 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 16) (p := 1) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t17 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 17) (p := 6) (q := 125) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t18 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 18) (p := 23) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t19 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 19) (p := 9) (q := 200) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t20 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 20) (p := 11) (q := 250) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t21 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 21) (p := 43) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t22 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 22) (p := 21) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t23 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 23) (p := 41) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t24 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 24) (p := 1) (q := 25) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t25 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 25) (p := 39) (q := 1000) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have t26 := rpow_term_le_k7q2 hx0 (a := 65536) (by norm_num) ha (k := 26) (p := 19) (q := 500) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have hxr : (0:ℝ) ≤ x ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hx0.le _
  nlinarith [t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, hxr]


/-- `θ t ≤ t` for `0 ≤ t ≤ 10000` (table below `100`, kernel certificate above). -/
private theorem theta_le_self_midrange_k7q2 {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 10000) :
    Chebyshev.theta t ≤ t := by
  rcases lt_or_ge t 2 with h | h2
  · rw [Chebyshev.theta_eq_zero_of_lt_two h]; exact ht0
  by_cases ht100 : t ≤ 100
  · exact theta_le_self_of_mem_k7q2 h2 ht100
  · exact le_of_lt (theta_lt_real_mid_k7q2 (not_le.mp ht100) ht)

set_option maxHeartbeats 2000000 in
/-- LEAF: the gap estimate on the first bounded range, from 0 up to 100 inclusive.
This is the small initial finite step. -/
theorem rs1962_psi_theta_gap_range_small (x : ℝ) (hx : 0 < x) (hu : x ≤ 100) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  by_cases h4 : x < 4
  · have hD : ψ x - θ x = 0 := by
      by_cases h2 : x < 2
      · rw [Chebyshev.psi_eq_zero_of_lt_two h2, Chebyshev.theta_eq_zero_of_lt_two h2,
          sub_self]
      · have h2' : 2 ≤ x := le_of_not_gt h2
        have hN : ⌊log x / log 2⌋₊ ≤ 1 := by
          have hlog2 : 0 < log 2 := log_pos one_lt_two
          have hlt : log x / log 2 < 2 := by
            rw [div_lt_iff₀ hlog2]
            have hx4 : x < 4 := h4
            have hlog4 : log x < log 4 := Real.log_lt_log (by linarith) hx4
            have h24 : log 4 = 2 * log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith
          by_contra h
          have h2n : 2 ≤ ⌊log x / log 2⌋₊ := by omega
          have h1 : (2 : ℝ) ≤ log x / log 2 := (Nat.le_floor_iff' (by norm_num)).mp h2n
          linarith
        have h := Chebyshev.psi_eq_theta_add_sum_theta' h2' hN
        rw [h, Finset.Icc_eq_empty_of_lt (by norm_num : (1 : ℕ) < 2), Finset.sum_empty,
          add_sub_cancel_left]
    rw [hD]
    exact add_pos (sqrt_pos.mpr hx) (by positivity : (0:ℝ) < 3 * x ^ (1 / 3 : ℝ))
  · have hN6 := floor_log_le_six_k7q2 (by linarith : (0:ℝ) ≤ x) hu
    have hpsi : ψ x - θ x =
        ∑ n ∈ Finset.Icc (2 : ℕ) (6 : ℕ), Chebyshev.theta (x ^ ((1 : ℝ) / (n : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta' (by linarith : 2 ≤ x) hN6, add_sub_cancel_left]
    simp only [sum_Icc_two_six_k7q2] at hpsi
    by_cases hA : x < 8
    · -- [4, 8)
      have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
        (show (2:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 2 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
        (show (0:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 3 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
        (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 4 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
        (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 5 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
        (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 2 :=
        theta_of_mem_two_three_k7q2 (r2).1 (r2).2
      have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = 0 :=
        Chebyshev.theta_eq_zero_of_lt_two (r3).2
      have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = 0 :=
        Chebyshev.theta_eq_zero_of_lt_two (r4).2
      have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = 0 :=
        Chebyshev.theta_eq_zero_of_lt_two (r5).2
      have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
        Chebyshev.theta_eq_zero_of_lt_two (r6).2
      rw [h2, h3, h4, h5, h6] at hpsi
      have h2le := log_two_le_k7q2
      have h3le := log_three_le_k7q2
      have h5le := log_five_le_k7q2
      have h7le := log_seven_le_k7q2
      have h6le := log_six_le_k7q2
      have h30le := log_thirty_le_k7q2
      have h210le := log_210_le_k7q2
      have hsqrt : (2:ℝ) ≤ Real.sqrt x :=
        (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
      have hcub : (3 / 2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
        have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
          (show (3 / 2 : ℝ) ^ 3 ≤ x by norm_num; linarith)
          (show x < (5:ℝ) ^ 3 by norm_num; linarith)
          (by positivity) (by norm_num)
        exact hh.1
      rw [hpsi]
      linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
    · by_cases hB : x < 9
      · -- [8, 9)
        have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
          (show (2:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 2 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
          (show (2:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 3 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
          (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 4 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
          (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 5 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
          (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 2 :=
          theta_of_mem_two_three_k7q2 (r2).1 (r2).2
        have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 2 :=
          theta_of_mem_two_three_k7q2 (r3).1 (r3).2
        have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = 0 :=
          Chebyshev.theta_eq_zero_of_lt_two (r4).2
        have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = 0 :=
          Chebyshev.theta_eq_zero_of_lt_two (r5).2
        have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
          Chebyshev.theta_eq_zero_of_lt_two (r6).2
        rw [h2, h3, h4, h5, h6] at hpsi
        have h2le := log_two_le_k7q2
        have h3le := log_three_le_k7q2
        have h5le := log_five_le_k7q2
        have h7le := log_seven_le_k7q2
        have h6le := log_six_le_k7q2
        have h30le := log_thirty_le_k7q2
        have h210le := log_210_le_k7q2
        have hsqrt : (2:ℝ) ≤ Real.sqrt x :=
          (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
        have hcub : (2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
          have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
            (show (2 : ℝ) ^ 3 ≤ x by norm_num; linarith)
            (show x < (5:ℝ) ^ 3 by norm_num; linarith)
            (by positivity) (by norm_num)
          exact hh.1
        rw [hpsi]
        linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
      · by_cases hC : x < 16
        · -- [9, 16)
          have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
            (show (3:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 2 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
            (show (2:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 3 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
            (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 4 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
            (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 5 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
            (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 6 :=
            theta_of_mem_three_five_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
          have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 2 :=
            theta_of_mem_two_three_k7q2 (r3).1 (r3).2
          have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = 0 :=
            Chebyshev.theta_eq_zero_of_lt_two (r4).2
          have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = 0 :=
            Chebyshev.theta_eq_zero_of_lt_two (r5).2
          have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
            Chebyshev.theta_eq_zero_of_lt_two (r6).2
          rw [h2, h3, h4, h5, h6] at hpsi
          have h2le := log_two_le_k7q2
          have h3le := log_three_le_k7q2
          have h5le := log_five_le_k7q2
          have h7le := log_seven_le_k7q2
          have h6le := log_six_le_k7q2
          have h30le := log_thirty_le_k7q2
          have h210le := log_210_le_k7q2
          have hsqrt : (3:ℝ) ≤ Real.sqrt x :=
            (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
          have hcub : (2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
            have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
              (show (2 : ℝ) ^ 3 ≤ x by norm_num; linarith)
              (show x < (5:ℝ) ^ 3 by norm_num; linarith)
              (by positivity) (by norm_num)
            exact hh.1
          rw [hpsi]
          linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
        · by_cases hD : x < 25
          · -- [16, 25)
            have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
              (show (4:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 2 by norm_num; linarith)
              (by norm_num) (by norm_num)
            have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
              (show (2:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 3 by norm_num; linarith)
              (by norm_num) (by norm_num)
            have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
              (show (2:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 4 by norm_num; linarith)
              (by norm_num) (by norm_num)
            have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
              (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 5 by norm_num; linarith)
              (by norm_num) (by norm_num)
            have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
              (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
              (by norm_num) (by norm_num)
            have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 6 :=
              theta_of_mem_three_five_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
            have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 2 :=
              theta_of_mem_two_three_k7q2 (r3).1 (r3).2
            have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 2 :=
              theta_of_mem_two_three_k7q2 (r4).1 (r4).2
            have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = 0 :=
              Chebyshev.theta_eq_zero_of_lt_two (r5).2
            have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
              Chebyshev.theta_eq_zero_of_lt_two (r6).2
            rw [h2, h3, h4, h5, h6] at hpsi
            have h2le := log_two_le_k7q2
            have h3le := log_three_le_k7q2
            have h5le := log_five_le_k7q2
            have h7le := log_seven_le_k7q2
            have h6le := log_six_le_k7q2
            have h30le := log_thirty_le_k7q2
            have h210le := log_210_le_k7q2
            have hsqrt : (4:ℝ) ≤ Real.sqrt x :=
              (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
            have hcub : (5 / 2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
              have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                (show (5 / 2 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                (by positivity) (by norm_num)
              exact hh.1
            rw [hpsi]
            linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
          · by_cases hE : x < 27
            · -- [25, 27)
              have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
                (show (5:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (7:ℝ) ^ 2 by norm_num; linarith)
                (by norm_num) (by norm_num)
              have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                (show (2:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 3 by norm_num; linarith)
                (by norm_num) (by norm_num)
              have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
                (show (2:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 4 by norm_num; linarith)
                (by norm_num) (by norm_num)
              have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
                (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 5 by norm_num; linarith)
                (by norm_num) (by norm_num)
              have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
                (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
                (by norm_num) (by norm_num)
              have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 30 :=
                theta_of_mem_five_seven_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
              have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 2 :=
                theta_of_mem_two_three_k7q2 (r3).1 (r3).2
              have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 2 :=
                theta_of_mem_two_three_k7q2 (r4).1 (r4).2
              have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = 0 :=
                Chebyshev.theta_eq_zero_of_lt_two (r5).2
              have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
                Chebyshev.theta_eq_zero_of_lt_two (r6).2
              rw [h2, h3, h4, h5, h6] at hpsi
              have h2le := log_two_le_k7q2
              have h3le := log_three_le_k7q2
              have h5le := log_five_le_k7q2
              have h7le := log_seven_le_k7q2
              have h6le := log_six_le_k7q2
              have h30le := log_thirty_le_k7q2
              have h210le := log_210_le_k7q2
              have hsqrt : (5:ℝ) ≤ Real.sqrt x :=
                (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
              have hcub : (5 / 2 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
                have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                  (show (5 / 2 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                  (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                  (by positivity) (by norm_num)
                exact hh.1
              rw [hpsi]
              linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
            · by_cases hF : x < 32
              · -- [27, 32)
                have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
                  (show (5:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (7:ℝ) ^ 2 by norm_num; linarith)
                  (by norm_num) (by norm_num)
                have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                  (show (3:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                  (by norm_num) (by norm_num)
                have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
                  (show (2:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 4 by norm_num; linarith)
                  (by norm_num) (by norm_num)
                have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
                  (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 5 by norm_num; linarith)
                  (by norm_num) (by norm_num)
                have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
                  (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
                  (by norm_num) (by norm_num)
                have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 30 :=
                  theta_of_mem_five_seven_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
                have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 6 :=
                  theta_of_mem_three_five_k7q2 (by linarith [r3.1]) (by linarith [r3.2])
                have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 2 :=
                  theta_of_mem_two_three_k7q2 (r4).1 (r4).2
                have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = 0 :=
                  Chebyshev.theta_eq_zero_of_lt_two (r5).2
                have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
                  Chebyshev.theta_eq_zero_of_lt_two (r6).2
                rw [h2, h3, h4, h5, h6] at hpsi
                have h2le := log_two_le_k7q2
                have h3le := log_three_le_k7q2
                have h5le := log_five_le_k7q2
                have h7le := log_seven_le_k7q2
                have h6le := log_six_le_k7q2
                have h30le := log_thirty_le_k7q2
                have h210le := log_210_le_k7q2
                have hsqrt : (5:ℝ) ≤ Real.sqrt x :=
                  (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
                have hcub : (3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
                  have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                    (show (3 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                    (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                    (by positivity) (by norm_num)
                  exact hh.1
                rw [hpsi]
                linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
              · by_cases hG : x < 49
                · -- [32, 49)
                  have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
                    (show (5:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (7:ℝ) ^ 2 by norm_num; linarith)
                    (by norm_num) (by norm_num)
                  have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                    (show (3:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                    (by norm_num) (by norm_num)
                  have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
                    (show (2:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 4 by norm_num; linarith)
                    (by norm_num) (by norm_num)
                  have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
                    (show (2:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 5 by norm_num; linarith)
                    (by norm_num) (by norm_num)
                  have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
                    (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
                    (by norm_num) (by norm_num)
                  have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 30 :=
                    theta_of_mem_five_seven_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
                  have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 6 :=
                    theta_of_mem_three_five_k7q2 (by linarith [r3.1]) (by linarith [r3.2])
                  have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 2 :=
                    theta_of_mem_two_three_k7q2 (r4).1 (r4).2
                  have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = Real.log 2 :=
                    theta_of_mem_two_three_k7q2 (r5).1 (r5).2
                  have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
                    Chebyshev.theta_eq_zero_of_lt_two (r6).2
                  rw [h2, h3, h4, h5, h6] at hpsi
                  have h2le := log_two_le_k7q2
                  have h3le := log_three_le_k7q2
                  have h5le := log_five_le_k7q2
                  have h7le := log_seven_le_k7q2
                  have h6le := log_six_le_k7q2
                  have h30le := log_thirty_le_k7q2
                  have h210le := log_210_le_k7q2
                  have hsqrt : (5:ℝ) ≤ Real.sqrt x :=
                    (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
                  have hcub : (3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
                    have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                      (show (3 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                      (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                      (by positivity) (by norm_num)
                    exact hh.1
                  rw [hpsi]
                  linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
                · by_cases hH : x < 64
                  · -- [49, 64)
                    have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
                      (show (7:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (9:ℝ) ^ 2 by norm_num; linarith)
                      (by norm_num) (by norm_num)
                    have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                      (show (3:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                      (by norm_num) (by norm_num)
                    have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
                      (show (2:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 4 by norm_num; linarith)
                      (by norm_num) (by norm_num)
                    have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
                      (show (2:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 5 by norm_num; linarith)
                      (by norm_num) (by norm_num)
                    have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
                      (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 6 by norm_num; linarith)
                      (by norm_num) (by norm_num)
                    have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 210 :=
                      theta_of_mem_seven_eleven_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
                    have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 6 :=
                      theta_of_mem_three_five_k7q2 (by linarith [r3.1]) (by linarith [r3.2])
                    have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 2 :=
                      theta_of_mem_two_three_k7q2 (r4).1 (r4).2
                    have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = Real.log 2 :=
                      theta_of_mem_two_three_k7q2 (r5).1 (r5).2
                    have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = 0 :=
                      Chebyshev.theta_eq_zero_of_lt_two (r6).2
                    rw [h2, h3, h4, h5, h6] at hpsi
                    have h2le := log_two_le_k7q2
                    have h3le := log_three_le_k7q2
                    have h5le := log_five_le_k7q2
                    have h7le := log_seven_le_k7q2
                    have h6le := log_six_le_k7q2
                    have h30le := log_thirty_le_k7q2
                    have h210le := log_210_le_k7q2
                    have hsqrt : (7:ℝ) ≤ Real.sqrt x :=
                      (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
                    have hcub : (3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
                      have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                        (show (3 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                        (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                        (by positivity) (by norm_num)
                      exact hh.1
                    rw [hpsi]
                    linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
                  · by_cases hI : x < 81
                    · -- [64, 81)
                      have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
                        (show (8:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (9:ℝ) ^ 2 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                        (show (4:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
                        (show (2:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 4 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
                        (show (2:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 5 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
                        (show (2:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 6 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 210 :=
                        theta_of_mem_seven_eleven_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
                      have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 6 :=
                        theta_of_mem_three_five_k7q2 (by linarith [r3.1]) (by linarith [r3.2])
                      have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 2 :=
                        theta_of_mem_two_three_k7q2 (r4).1 (r4).2
                      have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = Real.log 2 :=
                        theta_of_mem_two_three_k7q2 (r5).1 (r5).2
                      have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = Real.log 2 :=
                        theta_of_mem_two_three_k7q2 (r6).1 (r6).2
                      rw [h2, h3, h4, h5, h6] at hpsi
                      have h2le := log_two_le_k7q2
                      have h3le := log_three_le_k7q2
                      have h5le := log_five_le_k7q2
                      have h7le := log_seven_le_k7q2
                      have h6le := log_six_le_k7q2
                      have h30le := log_thirty_le_k7q2
                      have h210le := log_210_le_k7q2
                      have hsqrt : (8:ℝ) ≤ Real.sqrt x :=
                        (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
                      have hcub : (4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
                        have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                          (show (4 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                          (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                          (by positivity) (by norm_num)
                        exact hh.1
                      rw [hpsi]
                      linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
                    · -- [81, 100]
                      have r2 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 2) (by norm_num)
                        (show (9:ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (11:ℝ) ^ 2 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r3 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                        (show (4:ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
                        (show (3:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 4 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
                        (show (2:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 5 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
                        (show (2:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 6 by norm_num; linarith)
                        (by norm_num) (by norm_num)
                      have h2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2 : ℕ) : ℝ))) = Real.log 210 :=
                        theta_of_mem_seven_eleven_k7q2 (by linarith [r2.1]) (by linarith [r2.2])
                      have h3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) = Real.log 6 :=
                        theta_of_mem_three_five_k7q2 (by linarith [r3.1]) (by linarith [r3.2])
                      have h4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) = Real.log 6 :=
                        theta_of_mem_three_five_k7q2 (by linarith [r4.1]) (by linarith [r4.2])
                      have h5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) = Real.log 2 :=
                        theta_of_mem_two_three_k7q2 (r5).1 (r5).2
                      have h6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) = Real.log 2 :=
                        theta_of_mem_two_three_k7q2 (r6).1 (r6).2
                      rw [h2, h3, h4, h5, h6] at hpsi
                      have h2le := log_two_le_k7q2
                      have h3le := log_three_le_k7q2
                      have h5le := log_five_le_k7q2
                      have h7le := log_seven_le_k7q2
                      have h6le := log_six_le_k7q2
                      have h30le := log_thirty_le_k7q2
                      have h210le := log_210_le_k7q2
                      have hsqrt : (9:ℝ) ≤ Real.sqrt x :=
                        (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
                      have hcub : (21 / 5 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
                        have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
                          (show (21 / 5 : ℝ) ^ 3 ≤ x by norm_num; linarith)
                          (show x < (5:ℝ) ^ 3 by norm_num; linarith)
                          (by positivity) (by norm_num)
                        exact hh.1
                      rw [hpsi]
                      linarith [h2le, h3le, h5le, h7le, h6le, h30le, h210le, hsqrt, hcub]
set_option maxHeartbeats 2000000 in
/-- LEAF: the gap estimate on the second bounded range, from 100 up to 10^4 inclusive.
This is the lower-middle finite step. -/
theorem rs1962_psi_theta_gap_range_low (x : ℝ) (hx : 100 ≤ x) (hu : x ≤ 10 ^ 4) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  have h0 : (0:ℝ) ≤ x := by linarith
  have hN13 := floor_log_le_thirteen_k7q2 (by linarith : (0:ℝ) < x) hu
  have hsq : x ^ ((1:ℝ) / ((2:ℕ):ℝ)) = Real.sqrt x := by
    have e2 : (1 : ℝ) / ((2:ℕ):ℝ) = 1 / 2 := by norm_num
    rw [e2, ← Real.sqrt_eq_rpow]
  have t2_le : x ^ ((1:ℝ) / ((2:ℕ):ℝ)) ≤ 100 := by
    rw [hsq]
    exact (sqrt_le_left (by norm_num)).mpr (by norm_num; linarith)
  have hpsi : ψ x - θ x =
      ∑ n ∈ Finset.Icc (2 : ℕ) (13 : ℕ), Chebyshev.theta (x ^ ((1 : ℝ) / (n : ℝ))) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta' (by linarith : 2 ≤ x) hN13, add_sub_cancel_left]
  simp only [sum_Icc_two_thirteen_k7q2] at hpsi
  have r2 := root_bounds_k7q2 h0 (k := 2) (by norm_num)
    (show (10 : ℝ) ^ 2 ≤ x by norm_num; linarith) (show x < (101 : ℝ) ^ 2 by norm_num; linarith)
    (by norm_num) (by norm_num)
  have r3 := root_bounds_k7q2 h0 (k := 3) (by norm_num)
    (show (4 : ℝ) ^ 3 ≤ x by norm_num; linarith) (show x < (22 : ℝ) ^ 3 by norm_num; linarith)
    (by norm_num) (by norm_num)
  have t2 : Chebyshev.theta (x ^ ((1:ℝ) / ((2:ℕ):ℝ))) ≤ x ^ ((1:ℝ) / ((2:ℕ):ℝ)) :=
    theta_le_self_of_mem_k7q2 (by linarith [r2.1]) t2_le
  have t3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3:ℕ):ℝ))) ≤ x ^ ((1:ℝ) / ((3:ℕ):ℝ)) :=
    theta_le_self_of_mem_k7q2 (by linarith [r3.1]) (by linarith [r3.2])
  have h2le := log_two_le_k7q2
  have h3le := log_three_le_k7q2
  have h5le := log_five_le_k7q2
  have h7le := log_seven_le_k7q2
  have h6le := log_six_le_k7q2
  have h30le := log_thirty_le_k7q2
  have h210le := log_210_le_k7q2
  rw [hsq] at t2 hpsi
  by_cases hA : x < 512
  · -- [100, 512)
    have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
      (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 4 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
      (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 5 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
      (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 6 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r7 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 7) (by norm_num)
      (show (0:ℝ) ^ 7 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 7 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r8 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 8) (by norm_num)
      (show (0:ℝ) ^ 8 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 8 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r9 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 9) (by norm_num)
      (show (0:ℝ) ^ 9 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 9 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r10 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 10) (by norm_num)
      (show (0:ℝ) ^ 10 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 10 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r11 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 11) (by norm_num)
      (show (0:ℝ) ^ 11 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 11 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r12 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 12) (by norm_num)
      (show (0:ℝ) ^ 12 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 12 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have r13 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 13) (by norm_num)
      (show (0:ℝ) ^ 13 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 13 by norm_num; linarith)
      (by norm_num) (by norm_num)
    have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ Real.log 6 :=
      theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (r4).2
    have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ Real.log 6 :=
      theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r5.2])
    have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ Real.log 2 :=
      theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r6).2
    have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ Real.log 2 :=
      theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r7).2
    have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ Real.log 2 :=
      theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r8).2
    have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ Real.log 2 :=
      theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r9).2
    have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) = 0 :=
      Chebyshev.theta_eq_zero_of_lt_two (r10).2
    have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) = 0 :=
      Chebyshev.theta_eq_zero_of_lt_two (r11).2
    have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) = 0 :=
      Chebyshev.theta_eq_zero_of_lt_two (r12).2
    have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) = 0 :=
      Chebyshev.theta_eq_zero_of_lt_two (r13).2
    have hsqrt : (10:ℝ) ≤ Real.sqrt x :=
      (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
    have hcub : (4 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
      have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
        (show (4 : ℝ) ^ 3 ≤ x by norm_num; linarith)
        (show x < (1000 : ℝ) ^ 3 by norm_num; linarith)
        (by norm_num) (by norm_num)
      exact hh.1
    rw [hpsi]
    linarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, hsqrt, hcub,
      h2le, h3le, h5le, h7le, h6le, h30le, h210le]
  · by_cases hB : x < 3136
    · -- [512, 3136)
      have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
        (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (8:ℝ) ^ 4 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
        (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (6:ℝ) ^ 5 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
        (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 6 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r7 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 7) (by norm_num)
        (show (0:ℝ) ^ 7 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 7 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r8 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 8) (by norm_num)
        (show (0:ℝ) ^ 8 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 8 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r9 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 9) (by norm_num)
        (show (0:ℝ) ^ 9 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 9 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r10 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 10) (by norm_num)
        (show (0:ℝ) ^ 10 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 10 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r11 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 11) (by norm_num)
        (show (0:ℝ) ^ 11 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 11 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r12 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 12) (by norm_num)
        (show (0:ℝ) ^ 12 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 12 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have r13 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 13) (by norm_num)
        (show (0:ℝ) ^ 13 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 13 by norm_num; linarith)
        (by norm_num) (by norm_num)
      have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ Real.log 210 :=
        theta_le_log_210_of_lt_eleven_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r4.2])
      have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ Real.log 30 :=
        theta_le_log_thirty_of_lt_seven_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r5.2])
      have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ Real.log 6 :=
        theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r6.2])
      have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ Real.log 6 :=
        theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r7.2])
      have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ Real.log 2 :=
        theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r8).2
      have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ Real.log 2 :=
        theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r9).2
      have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) ≤ Real.log 2 :=
        theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r10).2
      have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) ≤ Real.log 2 :=
        theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r11).2
      have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) = 0 :=
        Chebyshev.theta_eq_zero_of_lt_two (r12).2
      have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) = 0 :=
        Chebyshev.theta_eq_zero_of_lt_two (r13).2
      have hsqrt : (22:ℝ) ≤ Real.sqrt x :=
        (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
      have hcub : (8 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
        have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
          (show (8 : ℝ) ^ 3 ≤ x by norm_num; linarith)
          (show x < (1000 : ℝ) ^ 3 by norm_num; linarith)
          (by norm_num) (by norm_num)
        exact hh.1
      rw [hpsi]
      linarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, hsqrt, hcub,
        h2le, h3le, h5le, h7le, h6le, h30le, h210le]
    · by_cases hC : x < 4364
      · -- [3136, 4364)
        have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
          (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (9:ℝ) ^ 4 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
          (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (6:ℝ) ^ 5 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
          (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 6 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r7 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 7) (by norm_num)
          (show (0:ℝ) ^ 7 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 7 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r8 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 8) (by norm_num)
          (show (0:ℝ) ^ 8 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 8 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r9 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 9) (by norm_num)
          (show (0:ℝ) ^ 9 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 9 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r10 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 10) (by norm_num)
          (show (0:ℝ) ^ 10 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 10 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r11 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 11) (by norm_num)
          (show (0:ℝ) ^ 11 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 11 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r12 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 12) (by norm_num)
          (show (0:ℝ) ^ 12 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 12 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have r13 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 13) (by norm_num)
          (show (0:ℝ) ^ 13 ≤ x by norm_num; linarith) (show x < (2:ℝ) ^ 13 by norm_num; linarith)
          (by norm_num) (by norm_num)
        have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ Real.log 210 :=
          theta_le_log_210_of_lt_eleven_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r4.2])
        have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ Real.log 30 :=
          theta_le_log_thirty_of_lt_seven_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r5.2])
        have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ Real.log 6 :=
          theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (r6).2
        have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ Real.log 6 :=
          theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r7.2])
        have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ Real.log 2 :=
          theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r8).2
        have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ Real.log 2 :=
          theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r9).2
        have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) ≤ Real.log 2 :=
          theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r10).2
        have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) ≤ Real.log 2 :=
          theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r11).2
        have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) ≤ Real.log 2 :=
          theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r12).2
        have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) = 0 :=
          Chebyshev.theta_eq_zero_of_lt_two (r13).2
        have hsqrt : (56:ℝ) ≤ Real.sqrt x :=
          (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
        have hcub : (14 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
          have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
            (show (14 : ℝ) ^ 3 ≤ x by norm_num; linarith)
            (show x < (1000 : ℝ) ^ 3 by norm_num; linarith)
            (by norm_num) (by norm_num)
          exact hh.1
        rw [hpsi]
        linarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, hsqrt, hcub,
          h2le, h3le, h5le, h7le, h6le, h30le, h210le]
      · -- [4364, 10^4]
          have r4 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 4) (by norm_num)
            (show (0:ℝ) ^ 4 ≤ x by norm_num; linarith) (show x < (11:ℝ) ^ 4 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r5 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 5) (by norm_num)
            (show (0:ℝ) ^ 5 ≤ x by norm_num; linarith) (show x < (7:ℝ) ^ 5 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r6 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 6) (by norm_num)
            (show (0:ℝ) ^ 6 ≤ x by norm_num; linarith) (show x < (5:ℝ) ^ 6 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r7 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 7) (by norm_num)
            (show (0:ℝ) ^ 7 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 7 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r8 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 8) (by norm_num)
            (show (0:ℝ) ^ 8 ≤ x by norm_num; linarith) (show x < (4:ℝ) ^ 8 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r9 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 9) (by norm_num)
            (show (0:ℝ) ^ 9 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 9 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r10 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 10) (by norm_num)
            (show (0:ℝ) ^ 10 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 10 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r11 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 11) (by norm_num)
            (show (0:ℝ) ^ 11 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 11 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r12 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 12) (by norm_num)
            (show (0:ℝ) ^ 12 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 12 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have r13 := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 13) (by norm_num)
            (show (0:ℝ) ^ 13 ≤ x by norm_num; linarith) (show x < (3:ℝ) ^ 13 by norm_num; linarith)
            (by norm_num) (by norm_num)
          have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ Real.log 210 :=
            theta_le_log_210_of_lt_eleven_k7q2 (Real.rpow_nonneg (by linarith) _) (r4).2
          have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ Real.log 30 :=
            theta_le_log_thirty_of_lt_seven_k7q2 (Real.rpow_nonneg (by linarith) _) (r5).2
          have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ Real.log 6 :=
            theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (r6).2
          have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ Real.log 6 :=
            theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r7.2])
          have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ Real.log 6 :=
            theta_le_log_six_of_lt_five_k7q2 (Real.rpow_nonneg (by linarith) _) (by linarith [r8.2])
          have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ Real.log 2 :=
            theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r9).2
          have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) ≤ Real.log 2 :=
            theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r10).2
          have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) ≤ Real.log 2 :=
            theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r11).2
          have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) ≤ Real.log 2 :=
            theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r12).2
          have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) ≤ Real.log 2 :=
            theta_le_log_two_of_lt_three_k7q2 (Real.rpow_nonneg (by linarith) _) (r13).2
          have hsqrt : (66:ℝ) ≤ Real.sqrt x :=
            (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
          have hcub : (16 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
            have hh := root_bounds_k7q2 (show (0:ℝ) ≤ x by linarith) (k := 3) (by norm_num)
              (show (16 : ℝ) ^ 3 ≤ x by norm_num; linarith)
              (show x < (1000 : ℝ) ^ 3 by norm_num; linarith)
              (by norm_num) (by norm_num)
            exact hh.1
          rw [hpsi]
          linarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, hsqrt, hcub,
            h2le, h3le, h5le, h7le, h6le, h30le, h210le]
set_option maxHeartbeats 2000000 in
/-- LEAF: the gap estimate on the third bounded range, from 10^4 up to 10^8 inclusive.
This is the middle finite step. -/
theorem rs1962_psi_theta_gap_range_mid (x : ℝ) (hx : 10 ^ 4 ≤ x) (hu : x ≤ 10 ^ 8) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  have h0 : (0:ℝ) < x := by linarith
  have hsq : x ^ ((1:ℝ) / ((2:ℕ):ℝ)) = Real.sqrt x := by
    have e2 : (1 : ℝ) / ((2:ℕ):ℝ) = 1 / 2 := by norm_num
    rw [e2, ← Real.sqrt_eq_rpow]
  have hsqrt_le : Real.sqrt x ≤ 10000 :=
    (sqrt_le_left (by norm_num)).mpr (by norm_num; linarith)
  have hsqrt_ge : (100:ℝ) ≤ Real.sqrt x :=
    (le_sqrt (by norm_num) (by linarith : (0:ℝ) ≤ x)).mpr (by norm_num; linarith)
  have tk : ∀ k : ℕ, 3 ≤ k → x ^ ((1 : ℝ) / ((k : ℕ) : ℝ)) ≤ 10000 := fun k hk => by
    have h1 : x ^ ((1 : ℝ) / ((k : ℕ) : ℝ)) ≤ x ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ) ≤ x)
      exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3) (by exact_mod_cast hk)
    have h2 : x ^ ((1 : ℝ) / ((3 : ℕ) : ℝ)) ≤ 10000 := by
      have h := root_bounds_k7q2 h0.le (k := 3) (by norm_num)
        (show (0:ℝ) ^ 3 ≤ x by norm_num; linarith)
        (show x < (10000:ℝ) ^ 3 by norm_num; linarith)
        (by norm_num) (by norm_num)
      exact h.2.le
    linarith
  have hxr3 : (0:ℝ) < x ^ ((1:ℝ) / 3) := Real.rpow_pos_of_pos h0 _
  by_cases hA : x < 16384
  · -- [10^4, 16384)
    have hN := floor_log_le_thirteen_of_lt_k7q2 h0 hA
    have hpsi : ψ x - θ x =
        ∑ n ∈ Finset.Icc (2 : ℕ) (13 : ℕ), Chebyshev.theta (x ^ ((1 : ℝ) / ((n : ℕ) : ℝ))) := by
      rw [Chebyshev.psi_eq_theta_add_sum_theta' (by linarith : (2:ℝ) ≤ x) hN, add_sub_cancel_left]
    simp only [sum_Icc_two_thirteen_k7q2] at hpsi
    rw [hsq] at hpsi
    have t2 : Chebyshev.theta (Real.sqrt x) ≤ Real.sqrt x :=
      theta_le_self_midrange_k7q2 (Real.sqrt_nonneg _) hsqrt_le
    have t3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((3 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 3 (by omega))
    have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((4 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 4 (by omega))
    have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((5 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 5 (by omega))
    have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((6 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 6 (by omega))
    have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((7 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 7 (by omega))
    have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((8 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 8 (by omega))
    have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((9 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 9 (by omega))
    have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((10 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 10 (by omega))
    have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((11 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 11 (by omega))
    have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((12 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 12 (by omega))
    have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((13 : ℕ) : ℝ)) :=
      theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 13 (by omega))
    have hS := sum_rpow_le_two_cbrt_segA_k7q2 (by norm_num; linarith : (10000:ℝ) ≤ x)
    rw [sum_Icc_four_thirteen_k7q2] at hS
    rw [hpsi]
    nlinarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, hS, hsqrt_ge, hxr3]
  · by_cases hB : x < 65536
    · -- [16384, 65536)
      have hN := floor_log_le_fifteen_of_lt_k7q2 h0 hB
      have hpsi : ψ x - θ x =
          ∑ n ∈ Finset.Icc (2 : ℕ) (15 : ℕ), Chebyshev.theta (x ^ ((1 : ℝ) / ((n : ℕ) : ℝ))) := by
        rw [Chebyshev.psi_eq_theta_add_sum_theta' (by linarith : (2:ℝ) ≤ x) hN, add_sub_cancel_left]
      simp only [sum_Icc_two_fifteen_k7q2] at hpsi
      rw [hsq] at hpsi
      have t2 : Chebyshev.theta (Real.sqrt x) ≤ Real.sqrt x :=
        theta_le_self_midrange_k7q2 (Real.sqrt_nonneg _) hsqrt_le
      have t3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((3 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 3 (by omega))
      have hB' : (16384:ℝ) ≤ x := not_lt.mp hA
      have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((4 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 4 (by omega))
      have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((5 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 5 (by omega))
      have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((6 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 6 (by omega))
      have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((7 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 7 (by omega))
      have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((8 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 8 (by omega))
      have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((9 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 9 (by omega))
      have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((10 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 10 (by omega))
      have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((11 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 11 (by omega))
      have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((12 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 12 (by omega))
      have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((13 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 13 (by omega))
      have t14 : Chebyshev.theta (x ^ ((1:ℝ) / ((14 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((14 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 14 (by omega))
      have t15 : Chebyshev.theta (x ^ ((1:ℝ) / ((15 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((15 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 15 (by omega))
      have hS := sum_rpow_le_two_cbrt_segB_k7q2 hB'
      rw [sum_Icc_four_fifteen_k7q2] at hS
      rw [hpsi]
      nlinarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, hS, hsqrt_ge, hxr3]
    · -- [65536, 10^8]
      have hN := floor_log_le_twentysix_k7q2 h0 hu
      have hpsi : ψ x - θ x =
          ∑ n ∈ Finset.Icc (2 : ℕ) (26 : ℕ), Chebyshev.theta (x ^ ((1 : ℝ) / ((n : ℕ) : ℝ))) := by
        rw [Chebyshev.psi_eq_theta_add_sum_theta' (by linarith : (2:ℝ) ≤ x) hN, add_sub_cancel_left]
      simp only [sum_Icc_two_twentysix_k7q2] at hpsi
      rw [hsq] at hpsi
      have t2 : Chebyshev.theta (Real.sqrt x) ≤ Real.sqrt x :=
        theta_le_self_midrange_k7q2 (Real.sqrt_nonneg _) hsqrt_le
      have t3 : Chebyshev.theta (x ^ ((1:ℝ) / ((3 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((3 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 3 (by omega))
      have hB' : (65536:ℝ) ≤ x := not_lt.mp hB
      have t4 : Chebyshev.theta (x ^ ((1:ℝ) / ((4 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((4 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 4 (by omega))
      have t5 : Chebyshev.theta (x ^ ((1:ℝ) / ((5 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((5 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 5 (by omega))
      have t6 : Chebyshev.theta (x ^ ((1:ℝ) / ((6 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((6 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 6 (by omega))
      have t7 : Chebyshev.theta (x ^ ((1:ℝ) / ((7 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((7 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 7 (by omega))
      have t8 : Chebyshev.theta (x ^ ((1:ℝ) / ((8 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((8 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 8 (by omega))
      have t9 : Chebyshev.theta (x ^ ((1:ℝ) / ((9 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((9 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 9 (by omega))
      have t10 : Chebyshev.theta (x ^ ((1:ℝ) / ((10 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((10 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 10 (by omega))
      have t11 : Chebyshev.theta (x ^ ((1:ℝ) / ((11 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((11 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 11 (by omega))
      have t12 : Chebyshev.theta (x ^ ((1:ℝ) / ((12 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((12 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 12 (by omega))
      have t13 : Chebyshev.theta (x ^ ((1:ℝ) / ((13 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((13 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 13 (by omega))
      have t14 : Chebyshev.theta (x ^ ((1:ℝ) / ((14 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((14 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 14 (by omega))
      have t15 : Chebyshev.theta (x ^ ((1:ℝ) / ((15 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((15 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 15 (by omega))
      have t16 : Chebyshev.theta (x ^ ((1:ℝ) / ((16 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((16 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 16 (by omega))
      have t17 : Chebyshev.theta (x ^ ((1:ℝ) / ((17 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((17 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 17 (by omega))
      have t18 : Chebyshev.theta (x ^ ((1:ℝ) / ((18 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((18 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 18 (by omega))
      have t19 : Chebyshev.theta (x ^ ((1:ℝ) / ((19 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((19 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 19 (by omega))
      have t20 : Chebyshev.theta (x ^ ((1:ℝ) / ((20 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((20 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 20 (by omega))
      have t21 : Chebyshev.theta (x ^ ((1:ℝ) / ((21 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((21 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 21 (by omega))
      have t22 : Chebyshev.theta (x ^ ((1:ℝ) / ((22 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((22 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 22 (by omega))
      have t23 : Chebyshev.theta (x ^ ((1:ℝ) / ((23 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((23 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 23 (by omega))
      have t24 : Chebyshev.theta (x ^ ((1:ℝ) / ((24 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((24 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 24 (by omega))
      have t25 : Chebyshev.theta (x ^ ((1:ℝ) / ((25 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((25 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 25 (by omega))
      have t26 : Chebyshev.theta (x ^ ((1:ℝ) / ((26 : ℕ) : ℝ))) ≤ x ^ ((1:ℝ) / ((26 : ℕ) : ℝ)) :=
        theta_le_self_midrange_k7q2 (Real.rpow_nonneg h0.le _) (tk 26 (by omega))
      have hS := sum_rpow_le_two_cbrt_segC_k7q2 hB'
      rw [sum_Icc_four_twentysix_k7q2] at hS
      rw [hpsi]
      nlinarith [t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, hS, hsqrt_ge, hxr3]

/-- LEAF: the gap estimate on the fourth bounded range, from 10^8 up to 10^12 inclusive.
This is the upper-middle finite step. -/
theorem rs1962_psi_theta_gap_range_mid_high (x : ℝ) (hx : 10 ^ 8 ≤ x) (hu : x ≤ 10 ^ 12) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- LEAF: the gap estimate on the fifth bounded range, from 10^12 up to 10^16 inclusive.
This is the top finite step. -/
theorem rs1962_psi_theta_gap_range_high (x : ℝ) (hx : 10 ^ 12 ≤ x) (hu : x ≤ 10 ^ 16) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  sorry

/-- The whole-interval gap estimate assembled from the five range leaves. -/
theorem rs1962_psi_theta_gap_split (x : ℝ) (hx : 0 < x) (hu : x ≤ 10 ^ 16) :
    ψ x - θ x < sqrt x + 3 * x ^ (1 / 3 : ℝ) := by
  by_cases h1 : x ≤ 100
  · exact rs1962_psi_theta_gap_range_small x hx h1
  by_cases h2 : x ≤ 10 ^ 4
  · exact rs1962_psi_theta_gap_range_low x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 10 ^ 8
  · exact rs1962_psi_theta_gap_range_mid x (le_of_not_ge h2) h3
  by_cases h4 : x ≤ 10 ^ 12
  · exact rs1962_psi_theta_gap_range_mid_high x (le_of_not_ge h3) h4
  · exact rs1962_psi_theta_gap_range_high x (le_of_not_ge h4) hu

end LeanLab.RieselVaughan1983.Task600
