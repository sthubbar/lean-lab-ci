/-
P0093 page 161 equation 7.1. The two-sided bound at phase zero.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp357i

namespace LeanLab.Linnik1951

open Finset

/-- At phase zero the damped powers of two series differs from the base two
logarithm of the scale by at most three. This gives page 161 equation 7.1
with an explicit bound for the absolute error. -/
theorem power_fourier_zero_log_error776 (N : ℕ) (hN : 1 ≤ N) :
    ‖powerFourier111 N 0 - ((Real.log N / Real.log 2 : ℝ) : ℂ)‖ ≤ 3 := by
  let L := Nat.log 2 N
  let a : ℕ → ℝ := fun m => Real.exp (-((2 ^ (m + 1) : ℕ) : ℝ) / N)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hi : Function.Injective (fun m : ℕ => 2 ^ (m + 1)) :=
    (Nat.pow_right_injective (by norm_num : 2 ≤ (2 : ℕ))).comp (add_left_injective 1)
  have ha : Summable a := (damping_summable111 N hN).comp_injective hi
  have hzero : powerFourier111 N 0 = ((∑' m, a m : ℝ) : ℂ) := by
    unfold powerFourier111
    rw [Complex.ofReal_tsum]
    apply tsum_congr
    intro m
    simp [a]
  have hupper : (∑' m, a m) ≤ Real.log N / Real.log 2 + 2 := by
    have hb := power_abs_le_log357 N hN 0
    simpa only [hzero, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (tsum_nonneg (fun m => (Real.exp_pos _).le) : 0 ≤ ∑' m, a m)] using hb
  have hpow : (2 : ℝ) ^ L ≤ N := by
    exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt (show 0 < N from hN))
  have hgeom := geom_sum_mul (2 : ℝ) L
  norm_num at hgeom
  have hfreq : (∑ m ∈ range L, (2 : ℝ) ^ (m + 1)) / N ≤ 2 := by
    apply (div_le_iff₀ hNpos).mpr
    simp only [pow_succ, ← Finset.sum_mul, hgeom]
    linarith
  have hhead : (L : ℝ) - (∑ m ∈ range L, (2 : ℝ) ^ (m + 1)) / N ≤
      ∑ m ∈ range L, a m := by
    rw [Finset.sum_div]
    have hterm (m : ℕ) : 1 - (2 : ℝ) ^ (m + 1) / N ≤ a m := by
      simpa [a, neg_div] using Real.one_sub_le_exp_neg ((2 : ℝ) ^ (m + 1) / N)
    simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] using Finset.sum_le_sum (s := range L) (fun m _ => hterm m)
  have hprefix : (∑ m ∈ range L, a m) ≤ ∑' m, a m :=
    ha.sum_le_tsum _ (fun m _ => (Real.exp_pos _).le)
  have hlog : Real.log N / Real.log 2 ≤ (L : ℝ) + 1 := by
    have hfloor := Nat.lt_floor_add_one (Real.logb ((2 : ℕ) : ℝ) (N : ℝ))
    rw [Real.natFloor_logb_natCast] at hfloor
    simpa only [Nat.cast_ofNat, Real.logb, L] using hfloor.le
  rw [hzero, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end LeanLab.Linnik1951
