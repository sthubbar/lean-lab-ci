import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Counterexamples to two short interval bounds in the lab splits of Wu 1993.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.Cai2002

open Finset Real

/-- A window of length one half starting at an integer has no integer term.
This refutes the unrestricted length in the lab leaf for Wu 1993 page 117
display 3.3 and Huxley 1972. -/
theorem not_wu_R1_huxley_short_interval_909 :
    ¬ (∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 0 < x0 ∧
      ∀ T Δ : ℝ, x0 ≤ T → 0 < Δ →
        |(∑ n ∈ Finset.Ioc ⌊T⌋₊ ⌊T + Δ⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℝ)) - Δ| ≤
          K * Δ / (Real.log T) ^ C) := by
  intro h
  obtain ⟨K, hK, x0, _hx0, hbound⟩ := h 1 zero_lt_one
  let n : ℕ := ⌈max x0 (Real.exp (K + 1))⌉₊
  have hn : max x0 (Real.exp (K + 1)) ≤ (n : ℝ) := Nat.le_ceil _
  have hT : x0 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hlog : K + 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le ((le_max_right _ _).trans hn))).2
      ((le_max_right _ _).trans hn)
  have hlogpos : 0 < Real.log (n : ℝ) := by linarith
  have hfloor : ⌊(n : ℝ) + 1 / 2⌋₊ = n :=
    (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) n])).2
      ⟨by linarith, by linarith⟩
  have htest := hbound (n : ℝ) (1 / 2) hT (by norm_num)
  rw [Nat.floor_natCast, hfloor, Finset.Ioc_self, Finset.sum_empty, zero_sub, abs_neg,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Real.rpow_one] at htest
  have := (le_div_iff₀ hlogpos).1 htest
  linarith

/-- With modulus one and the window from two to three, the inner twisted
sum is log three. This refutes the modulus bound in the lab split for
Wu 1993 pages 124 to 128 display 3.17. -/
theorem not_leaf_trivial_char_sum_inner_le_f_909 :
    ¬ (∀ (f M l : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
      ‖∑ n ∈ (Finset.range (⌊z + h⌋₊ + 1)).filter (fun n : ℕ =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime M),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ (f : ℝ)) := by
  intro h
  have htest := h 1 1 1 (1 : DirichletCharacter ℂ 1) 2 1
  have hset : (Finset.range (⌊(2 : ℝ) + 1⌋₊ + 1)).filter (fun n : ℕ =>
          2 < ((1 * n : ℕ) : ℝ) ∧ ((1 * n : ℕ) : ℝ) ≤ 2 + 1 ∧ n.Coprime 1) = {3} := by
    ext n
    simp only [mem_filter, mem_range, mem_singleton, one_mul]
    constructor
    · rintro ⟨_, hlow, hupp⟩
      have hlow' : 2 < n := by exact_mod_cast hlow
      have hupp' : n ≤ 2 + 1 := by exact_mod_cast hupp.1
      omega
    · rintro rfl
      norm_num
  have hχ : (1 : DirichletCharacter ℂ 1) ((3 : ℕ) : ZMod 1) = 1 := by
    let _ : Subsingleton (ZMod 1) := (ZMod.subsingleton_iff).2 rfl
    exact MulChar.one_apply (isUnit_of_subsingleton _)
  rw [hset, Finset.sum_singleton, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three,
    hχ, mul_one, Complex.norm_real, Real.norm_eq_abs] at htest
  have hlog : (1 : ℝ) < Real.log 3 :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  have hnorm : |Real.log (3 : ℝ)| ≤ 1 := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using htest
  exact hlog.not_ge ((le_abs_self _).trans hnorm)

end LeanLab.Cai2002
