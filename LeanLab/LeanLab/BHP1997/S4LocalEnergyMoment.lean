/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: the coefficient energy of S2, page 9 first display.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib
import LeanLab.BHP1997.Route512Moment

namespace LeanLab.BHP1997.S4LocalEnergy

/-- P0069 page 9, first display, long-sum form of the divisor moment: from the harmonic
bound `∑_{d ≤ N} τ(d)^k / d ≤ (1 + log N)^(2^k)` and `d ≤ N` one gets
`∑_{d ≤ N} τ(d)^k ≤ N (1 + log N)^(2^k)`. -/
theorem s4_divisor_pow_sum_le (k N : ℕ) :
    ∑ d ∈ Finset.Icc 1 N, ((d.divisors.card : ℕ) : ℝ) ^ k
      ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := by
  have h := LeanLab.BHP1997.Route512.harmonic_divisor_pow_sum512m k N
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h hN)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun d hd => ?_)
  rw [Finset.mem_Icc] at hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd.1
  have hdN : (d:ℝ) ≤ N := by exact_mod_cast hd.2
  have hp : (0:ℝ) ≤ ((d.divisors.card : ℕ) : ℝ) ^ k := by positivity
  rw [mul_div_assoc', le_div_iff₀ hd0]
  nlinarith

/-- P0069 page 9, first display, "and the corresponding bound for S2": the divisor
moment over the support J = (Y, 2Y] of the short variable is at most C Y (log Y)^c.
PROVED fable-20261129 S4. -/
theorem s4_short_variable_moment (B : ℝ) :
    ∃ c C : ℝ, ∀ Y : ℝ, C ≤ Y →
      ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤
        C * Y * Real.log Y ^ c := by
  set k : ℕ := ⌈2 * B⌉₊ with hk
  refine ⟨((2 ^ k : ℕ) : ℝ), max 3 (2 * 3 ^ (2 ^ k)), fun Y hY => ?_⟩
  have hY3 : (3:ℝ) ≤ Y := le_trans (le_max_left _ _) hY
  have hC2 : (2:ℝ) * 3 ^ (2 ^ k) ≤ max 3 (2 * 3 ^ (2 ^ k)) := le_max_right _ _
  have hY0 : (0:ℝ) < Y := by linarith
  have hlogY : (1:ℝ) ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hY0]
    have := Real.exp_one_lt_d9
    linarith
  set N : ℕ := ⌊2 * Y⌋₊ with hN
  have hN1 : 1 ≤ N := by
    rw [hN]; apply Nat.le_floor; push_cast; linarith
  have hNle : (N:ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ Real.log 2 + Real.log Y := by
    rw [← Real.log_mul (by norm_num) hY0.ne']
    exact Real.log_le_log hN0 hNle
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
  have hterm : ∀ m ∈ Finset.Ioc ⌊Y⌋₊ N,
      ((m.divisors.card : ℕ) : ℝ) ^ (2 * B) ≤ ((m.divisors.card : ℕ) : ℝ) ^ k := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rw [Finset.mem_Ioc] at hm; omega
    have h1 : (1:ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _)
  have hsub : Finset.Ioc ⌊Y⌋₊ N ⊆ Finset.Icc 1 N := by
    intro m hm
    rw [Finset.mem_Ioc] at hm
    rw [Finset.mem_Icc]
    omega
  have hpow : (1 + Real.log N) ^ (2 ^ k) ≤ (3 * Real.log Y) ^ (2 ^ k) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hLp : (0:ℝ) ≤ Real.log Y ^ (2 ^ k) := by positivity
  calc ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ (2 * B)
      ≤ ∑ m ∈ Finset.Ioc ⌊Y⌋₊ N, ((m.divisors.card : ℕ) : ℝ) ^ k := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ Finset.Icc 1 N, ((m.divisors.card : ℕ) : ℝ) ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => by positivity)
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ k) := s4_divisor_pow_sum_le k N
    _ ≤ (2 * Y) * (3 * Real.log Y) ^ (2 ^ k) :=
        mul_le_mul hNle hpow (by positivity) (by linarith)
    _ = (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) := by rw [mul_pow]; ring
    _ ≤ max 3 (2 * 3 ^ (2 ^ k)) * (Y * Real.log Y ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_right hC2 (mul_nonneg hY0.le hLp)
    _ = max 3 (2 * 3 ^ (2 ^ k)) * Y * Real.log Y ^ (((2 ^ k : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]; ring

end LeanLab.BHP1997.S4LocalEnergy
