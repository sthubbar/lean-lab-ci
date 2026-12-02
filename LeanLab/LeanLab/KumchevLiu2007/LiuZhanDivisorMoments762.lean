/-
Liu and Zhan 1997 page 381 display 10.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Perelli1996.Divisor103

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset Real
open LeanLab.Perelli1996.Section2 LeanLab.Perelli1996.Divisor103

/-- Liu and Zhan 1997 page 381 display 10. At a prime power, the c-th
power of the divisor count is bounded by the two to c fold divisor count. -/
theorem liu_zhan_multichoose_moment762 (c e : ℕ) :
    (e + 1) ^ c ≤ (2 ^ c).multichoose e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hRatio (j : ℕ) :
        (e + 2) ^ j * (e + 1) ≤ (e + 1) ^ j * (2 ^ j + e) := by
      induction j with
      | zero => simp [Nat.add_comm]
      | succ j h =>
        rw [pow_succ (e + 2), pow_succ (e + 1), pow_succ 2]
        calc
          _ = ((e + 2) ^ j * (e + 1)) * (e + 2) := by ring
          _ ≤ ((e + 1) ^ j * (2 ^ j + e)) * (e + 2) := Nat.mul_le_mul_right _ h
          _ = (e + 1) ^ j * ((2 ^ j + e) * (e + 2)) := by ring
          _ ≤ (e + 1) ^ j * ((e + 1) * (2 ^ j * 2 + e)) := by
            apply Nat.mul_le_mul_left
            have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            have hnonneg : e ≤ e * 2 ^ j := by simpa using Nat.mul_le_mul_left e h2
            nlinarith only [hnonneg]
          _ = _ := by ring
    apply Nat.le_of_mul_le_mul_left (c := e + 1) ?_ (by omega)
    calc
      _ = (e + 2) ^ c * (e + 1) := by rw [Nat.mul_comm]
      _ ≤ (e + 1) ^ c * (2 ^ c + e) := hRatio c
      _ ≤ (2 ^ c).multichoose e * (2 ^ c + e) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.mul_comm, ← multichoose_step]

/-- Liu and Zhan 1997 page 381 display 10. The c-th power divisor moment
up to N has logarithmic exponent two to c minus one. -/
theorem liu_zhan_divisor_moment762 (c N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ c) ≤
      (N : ℝ) * (1 + Real.log N) ^ (2 ^ c - 1 : ℕ) := by
  have hMajor (n : ℕ) (hn : 0 < n) : n.divisors.card ^ c ≤ divisorCount (2 ^ c) n := by
    have hFactor :
        divisorCount (2 ^ c) n =
        ∏ p ∈ n.primeFactors, divisorCount (2 ^ c) (p ^ n.factorization p) := by
      have h := ArithmeticFunction.IsMultiplicative.multiplicative_factorization
        (ArithmeticFunction.zeta ^ (2 ^ c)) ArithmeticFunction.isMultiplicative_zeta.pow hn.ne'
      simpa only [Finsupp.prod, Nat.support_factorization, divisorCount] using h
    rw [hFactor, Nat.card_divisors hn.ne', ← Finset.prod_pow]
    apply Finset.prod_le_prod
    intro p hp
    rw [divisorCount_prime_pow _ p _ (Nat.prime_of_mem_primeFactors hp)]
    exact liu_zhan_multichoose_moment762 c (n.factorization p)
  have hh := divisor_first_moment (2 ^ c - 1) N
  have hTwo : 1 ≤ 2 ^ c := Nat.one_le_two_pow
  rw [show 2 ^ c - 1 + 1 = 2 ^ c by omega] at hh
  have hSet : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp; omega
  refine (Finset.sum_le_sum (g := fun n => (divisorCount (2 ^ c) n : ℝ)) fun n hn => ?_).trans ?_
  · have hp : 0 < n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast hMajor n hp
  · rwa [hSet]

/-- Liu and Zhan 1997 page 381 display 10. Two shifted divisor powers
have a uniform logarithmic moment for shifts up to the summation limit. -/
theorem liu_zhan_shifted_divisor_moment762 (c N r : ℕ) (hr : r ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ c * ((n + r).divisors.card : ℝ) ^ c) ≤
      (2 * (N : ℝ)) * (1 + Real.log (2 * (N : ℝ))) ^ (2 ^ (2 * c) - 1 : ℕ) := by
  let f (n : ℕ) := (n.divisors.card : ℝ) ^ (2 * c : ℕ)
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; positivity
  have hdom := liu_zhan_divisor_moment762 (2 * c) (2 * N)
  push_cast at hdom
  have hFirst : (∑ n ∈ Finset.Icc 1 N, f n) ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
      (fun n _ _ => hf n)
  have hSecond : (∑ n ∈ Finset.Icc 1 N, f (n + r)) ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n := by
    have hinj : Set.InjOn (fun n : ℕ => n + r) (↑(Finset.Icc 1 N) : Set ℕ) := by
      intro a ha b hb hab
      exact Nat.add_right_cancel hab
    rw [← Finset.sum_image (f := f) hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hi1, hiN⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact fun n _ _ => hf n
  have hTerm (n : ℕ) :
      (n.divisors.card : ℝ) ^ c * ((n + r).divisors.card : ℝ) ^ c ≤
      (f n + f (n + r)) / 2 := by
    dsimp only [f]
    rw [mul_comm (2 : ℕ) c, pow_mul, pow_mul]
    nlinarith only [sq_nonneg ((n.divisors.card : ℝ) ^ c - ((n + r).divisors.card : ℝ) ^ c)]
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (f n + f (n + r)) / 2 :=
      Finset.sum_le_sum fun n _ => hTerm n
    _ = ((∑ n ∈ Finset.Icc 1 N, f n) + ∑ n ∈ Finset.Icc 1 N, f (n + r)) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N), f n := by linarith only [hFirst, hSecond]
    _ ≤ _ := hdom

end LeanLab.KumchevLiu2007.BlockSplit628
