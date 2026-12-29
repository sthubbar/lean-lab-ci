import LeanLab.LPZ2007.IwaniecFaithful
import LeanLab.PNTPort.DirichletZF.RealZero

/-!
A comparison of the faithful and classical exceptional regions.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.IwaniecFaithful

open Filter
open LeanLab.PNTPort.DirichletZF

/-- For every positive classical constant there is a power of two for
which the reciprocal parameter on Iwaniec 1974 page 97 is larger than
the classical width. This checks the limitation of substituting the
classical region for Theorem 2. -/
theorem iwaniec_region_exceeds_classical_at_smooth_moduli (c : ℝ) (hc : 0 < c) :
    ∃ q : ℕ, 3 ≤ q ∧ c / Real.log (Bt q 0) < 1 / thetaInv q 0 := by
  let x (n : ℕ) : ℝ := ((n : ℝ) + 2) * Real.log 2 + Real.log 3
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog₃ : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hlim : Tendsto x atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    obtain ⟨N, hN⟩ := exists_nat_gt (B / Real.log 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : B / Real.log 2 ≤ (n : ℝ) :=
      hN.le.trans (by exact_mod_cast hn)
    dsimp only [x]
    have ht := (div_le_iff₀ hlog₂).mp hh
    linarith
  have hL := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hlim).eventually_gt_atTop
    (360000 * c)
  obtain ⟨n, hn, hbig⟩ := ((hlim.eventually_ge_atTop (1 : ℝ)).and hL).exists
  let q : ℕ := 2 ^ (n + 2)
  have hq : 3 ≤ q := by
    dsimp only [q]
    rw [pow_add]
    have hh : 0 < (2 : ℕ) ^ n := by positivity
    norm_num
    omega
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqrad : rad q = 2 := by
    dsimp only [rad, q]
    rw [Nat.primeFactors_prime_pow (by omega) Nat.prime_two, Finset.prod_singleton]
  have hx : Real.log ((q : ℝ) * (|0| + 3)) = x n := by
    rw [abs_zero, zero_add, Real.log_mul hq₀.ne' (by norm_num)]
    dsimp only [q, x]
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_add]
    norm_num
  let l := x n
  have hl : 1 ≤ l := hn
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  have hcl : 360000 * c < l ^ (1 / 16 : ℝ) := hbig
  have hlog : Real.log (2 * l) ≤ 8 * l ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := 2 * l) (ε := 1 / 4) (by positivity) (by norm_num)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hl₀.le] at h
    have h₂ : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 2 by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    have hh := mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hl₀.le (1 / 4))
    linarith
  have hlog₀ : 0 ≤ Real.log (2 * l) := Real.log_nonneg (by linarith)
  have hlp : l * Real.log (2 * l) ≤ 8 * l ^ (5 / 4 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlog hl₀.le
    rw [show l * (8 * l ^ (1 / 4 : ℝ)) = 8 * l ^ (5 / 4 : ℝ) by
      rw [← Real.rpow_one l]
      nth_rw 2 [Real.rpow_one]
      rw [mul_left_comm, ← Real.rpow_add hl₀]
      norm_num] at hh
    exact hh
  have hpow : (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) ≤ 8 * l ^ (15 / 16 : ℝ) := by
    refine (Real.rpow_le_rpow (mul_nonneg hl₀.le hlog₀) hlp (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity), ← Real.rpow_mul hl₀.le]
    have h₈ : (8 : ℝ) ^ (3 / 4 : ℝ) ≤ 8 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ 8 by norm_num) (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    norm_num
    exact mul_le_mul_of_nonneg_right h₈ (by positivity)
  have htheta : thetaInv q 0 ≤ 360000 * l ^ (15 / 16 : ℝ) := by
    have hh₁ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hh₂ := Real.one_le_rpow hl (by norm_num : (0 : ℝ) ≤ 15 / 16)
    rw [thetaInv, hx, hqrad, show x n = l by rfl]
    norm_num
    linarith
  have htheta₀ : 0 < thetaInv q 0 := by
    rw [thetaInv, hx, hqrad, show x n = l by rfl]
    positivity
  have hBt : l ≤ Real.log (Bt q 0) := by
    change x n ≤ _
    rw [← hx]
    apply Real.log_le_log (by positivity)
    rw [Bt]
    have hZ : 1 ≤ 2 * Z := by linarith [one_le_Z]
    calc
      _ ≤ ((q : ℝ) * (|0| + 3)) * (2 * Z) :=
        le_mul_of_one_le_right (by positivity) hZ
      _ = _ := by ring
  have hmul : c * thetaInv q 0 < l := calc
    _ ≤ c * (360000 * l ^ (15 / 16 : ℝ)) := mul_le_mul_of_nonneg_left htheta hc.le
    _ = (360000 * c) * l ^ (15 / 16 : ℝ) := by ring
    _ < l ^ (1 / 16 : ℝ) * l ^ (15 / 16 : ℝ) :=
      mul_lt_mul_of_pos_right hcl (Real.rpow_pos_of_pos hl₀ _)
    _ = _ := by rw [← Real.rpow_add hl₀]; norm_num
  exact ⟨q, hq, (div_lt_div_iff₀ (hl₀.trans_le hBt) htheta₀).mpr (by
    rw [one_mul]
    exact hmul.trans_le hBt)⟩

end LeanLab.LPZ2007.IwaniecFaithful
