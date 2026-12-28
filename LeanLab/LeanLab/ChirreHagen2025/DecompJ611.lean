import LeanLab.ChirreHagen2025.AppendixThetaBound
import LeanLab.ChirreHagen2025.SchoenfeldUpper
import LeanLab.BS2022GRH.SchoenfeldRW599bS76
import LeanLab.BS2022GRH.ThetaInputs224
import LeanLab.ChirreHagen2025.FinitePrimePowers272
import LeanLab.ChirreHagen2025.Decomp377c
import LeanLab.ChirreHagen2025.Additional122
import LeanLab.ChirreHagen2025.DecompJ207

/-!
Decomposition of P0075 Lemma A.2, page 14.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ611

open Real ArithmeticFunction


/-- LEAF. P0075 Lemma A.2, page 14: bound the full sum by a sum over primes and prime powers. -/
theorem leaf_sum_split (x : ℝ) (hx : 10 ^ 13 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n ^ 2 / (n : ℝ)) ≤
      (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) +
        (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊Real.sqrt x⌋₊),
          ∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log (p : ℝ)⌋₊,
            Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ k) := by
  exact Decomp377c.leaf_sum_split x hx

/-- LEAF. P0075 Lemma A.2, page 14: bound the sum over prime powers by the infinite series. -/
theorem leaf_sum_prime_powers (x : ℝ) (hx : 10 ^ 13 ≤ x) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊Real.sqrt x⌋₊),
      ∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log (p : ℝ)⌋₊,
        Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ k) ≤
          ∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ)) := by
  exact FinitePrimePowers272.leaf_sum_prime_powers x hx

/-- LEAF. P0075 Lemma A.2, page 14: numerical bound for the sum over prime powers. -/
theorem leaf_sum_prime_powers_bound :
    (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) < 0.982 :=
  DecompJ207.lemmaA1_part3_assumed.2

/-- P0075 Lemma A.2, page 14. Use the finite prime head and Abel summation.
CONDITIONAL on Schoenfeld 1976 Theorem 10 and the cited Büthe theta estimate. -/
theorem leaf_theta_integral (x : ℝ) (hx : 10 ^ 13 ≤ x) (hRH : RiemannHypothesis) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) ≤
      Real.log x ^ 2 / 2 + 3.5402 := by
  apply AppendixThetaBound.prime_square_sum_of_theta_upper x hx
  · intro y hy
    rcases le_or_gt (Real.exp 16) y with hlarge | hsmall
    · exact ((sub_le_sub_right (Chebyshev.theta_le_psi y) y).trans
        (le_abs_self _)).trans (SchoenfeldUpper.psi_error_of_exp16 hRH y hlarge)
    · have hy19 : y ≤ (1e19 : ℝ) := by
        have h16 : Real.exp 16 ≤ (1e19 : ℝ) := by
          rw [show (16 : ℝ) = ↑(16 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 16).trans (by norm_num)
        exact hsmall.le.trans h16
      have h := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 y (by linarith) hy19
      have hu : Chebyshev.theta y - y ≤ 0 := by linarith [Real.sqrt_nonneg y]
      exact hu.trans (by positivity)
  · have h := LeanLab.BS2022GRH.SchoenfeldRW599bS76.rs62_thm19_small_S76
      (1024 : ℝ) (by norm_num) (by norm_num)
    have hLog : Real.log (1024 : ℝ) ≤ 7 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    rw [show Real.sqrt (1024 : ℝ) = 32 by norm_num] at h
    have hm := mul_le_mul_of_nonneg_left h.le
      (show 0 ≤ Real.log (1024 : ℝ) / 1024 by positivity)
    linarith only [hm, hLog]


theorem lemmaA2_assembled : Additional122.lemmaA2 := by
  intro hRH x hx
  have h1 := leaf_sum_split x hx
  have h2 := leaf_sum_prime_powers x hx
  have h3 := leaf_sum_prime_powers_bound
  have h4 := leaf_theta_integral x hx hRH
  calc
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n ^ 2 / (n : ℝ))
      ≤ (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊x⌋₊), Real.log (p : ℝ) ^ 2 / (p : ℝ)) +
          (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 ⌊Real.sqrt x⌋₊),
            ∑ k ∈ Finset.Icc 2 ⌊Real.log x / Real.log (p : ℝ)⌋₊,
              Real.log (p : ℝ) ^ 2 / (p : ℝ) ^ k) := h1
    _ ≤ (Real.log x ^ 2 / 2 + 3.5402) +
          (∑' p : Nat.Primes, Real.log (p : ℝ) ^ 2 / ((p : ℝ) ^ 2 - (p : ℝ))) := add_le_add h4 h2
    _ ≤ (Real.log x ^ 2 / 2 + 3.5402) + 0.982 := by linarith [h3]
    _ = Real.log x ^ 2 / 2 + 4.5222 := by ring

end LeanLab.ChirreHagen2025.DecompJ611
