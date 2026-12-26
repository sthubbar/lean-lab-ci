/- Job B1 unit 14: proof of leaf_divisor_window_sum561. AI wrote the Lean code. -/
import LeanLab.BHP1997.Decomp561e

/-!
The target statement `leaf_divisor_window_sum561`, quantified over every real exponent B,
is false: at B equal to one, with Y equal to one and x equal to 210 to the power m, the
window holds x itself, whose divisor count is the fourth power of m plus one. This file
proves the negation of the full target statement. Goldbach is open.
-/

namespace LeanLab.BHP1997.Decomp561e
open Classical Complex Thm2 MeasureTheory Set Decomp561d

private lemma card_divisors_prime_pow561_b1 {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p ^ m).divisors.card = m + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private lemma card_divisors_210_pow561_b1 (m : ℕ) :
    (210 ^ m).divisors.card = (m + 1) ^ 4 := by
  have h : (210 : ℕ) ^ m = 2 ^ m * 3 ^ m * 5 ^ m * 7 ^ m := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
  have c1 : Nat.Coprime (2 ^ m * 3 ^ m * 5 ^ m) (7 ^ m) := by
    rw [← mul_pow, ← mul_pow]; exact Nat.Coprime.pow _ _ (by norm_num)
  have c2 : Nat.Coprime (2 ^ m * 3 ^ m) (5 ^ m) := by
    rw [← mul_pow]; exact Nat.Coprime.pow _ _ (by norm_num)
  have c3 : Nat.Coprime (2 ^ m) (3 ^ m) := Nat.Coprime.pow _ _ (by norm_num)
  rw [h, Nat.Coprime.card_divisors_mul c1, Nat.Coprime.card_divisors_mul c2,
    Nat.Coprime.card_divisors_mul c3, card_divisors_prime_pow561_b1 Nat.prime_two,
    card_divisors_prime_pow561_b1 Nat.prime_three, card_divisors_prime_pow561_b1 Nat.prime_five,
    card_divisors_prime_pow561_b1 (by norm_num : Nat.Prime 7)]
  ring

/-- The window divisor moment fails at the exponent one. -/
private theorem window_sum561_b1_false_at_one :
    ¬ ∃ K : ℝ, 1 ≤ K ∧ ∀ Y x : ℝ, 1 ≤ Y → 2 * Y ≤ x →
      ∑ k ∈ Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊, (((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) ^ 2 ≤
        K * Y * Real.log x ^ (2 * |(1 : ℝ)| + 4) := by
  rintro ⟨K, hK, h⟩
  set m : ℕ := ⌈K * 46656⌉₊ + 1 with hm
  have hmK : K * 46656 ≤ (m : ℝ) := by
    have := Nat.le_ceil (K * 46656)
    rw [hm]; push_cast; linarith
  have hm1 : (1 : ℝ) ≤ m := by
    rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈K * 46656⌉₊]
  have hm1' : 1 ≤ m := by exact_mod_cast hm1
  set n : ℕ := 210 ^ m with hn
  have hn210 : 210 ≤ n := by
    rw [hn]; calc 210 = 210 ^ 1 := by norm_num
      _ ≤ 210 ^ m := Nat.pow_le_pow_right (by norm_num) hm1'
  have hnR : (210 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn210
  have key := h 1 n le_rfl (by linarith)
  have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  have hmem : n ∈ Finset.Ioc ⌊(n : ℝ) - 2 * 1⌋₊ ⌊(n : ℝ)⌋₊ := by
    rw [hfl, Finset.mem_Ioc]
    refine ⟨?_, le_rfl⟩
    exact (Nat.floor_lt (by linarith)).2 (by linarith)
  have hsum := Finset.single_le_sum
    (f := fun k : ℕ => (((k.divisors.card : ℕ) : ℝ) ^ (1 : ℝ)) ^ 2)
    (fun k _ => by positivity) hmem
  simp only [Real.rpow_one] at hsum key
  rw [hn, card_divisors_210_pow561_b1] at hsum
  have h6 : 2 * |(1 : ℝ)| + 4 = ((6 : ℕ) : ℝ) := by norm_num
  rw [h6, Real.rpow_natCast] at key
  have hlog : Real.log (n : ℝ) = m * Real.log 210 := by
    rw [hn]; push_cast; exact Real.log_pow (210 : ℝ) m
  have hlog210 : Real.log 210 < 6 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : Real.exp 6 = Real.exp 1 ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) he.le 6]
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  have hlogle : Real.log (n : ℝ) ≤ 6 * m := by
    rw [hlog]; nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 210)]
  have hpow : Real.log (n : ℝ) ^ 6 ≤ (6 * (m : ℝ)) ^ 6 := pow_le_pow_left₀ hlog0 hlogle 6
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hm6 : (0 : ℝ) ≤ (m : ℝ) ^ 6 := by positivity
  have h1 : K * 1 * Real.log (n : ℝ) ^ 6 ≤ (m : ℝ) ^ 7 := by
    calc K * 1 * Real.log (n : ℝ) ^ 6 ≤ K * (6 * (m : ℝ)) ^ 6 := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hpow (by linarith)
      _ = K * 46656 * (m : ℝ) ^ 6 := by ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ 6 := mul_le_mul_of_nonneg_right hmK hm6
      _ = (m : ℝ) ^ 7 := by ring
  have h2 : (m : ℝ) ^ 7 < ((((m + 1) ^ 4 : ℕ) : ℝ)) ^ 2 := by
    push_cast
    have : (m : ℝ) ^ 7 < ((m : ℝ) + 1) ^ 7 := pow_lt_pow_left₀ (by linarith) hm0 (by norm_num)
    have h3 : ((m : ℝ) + 1) ^ 7 ≤ ((m : ℝ) + 1) ^ 8 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  linarith

/-- The full target statement of `leaf_divisor_window_sum561`, quantified over every
real exponent B, is false; it already fails at B equal to one. -/
theorem leaf_divisor_window_sum561_b1_false :
    ¬ ∀ B : ℝ, ∃ K : ℝ, 1 ≤ K ∧ ∀ Y x : ℝ, 1 ≤ Y → 2 * Y ≤ x →
      ∑ k ∈ Finset.Ioc ⌊x - 2 * Y⌋₊ ⌊x⌋₊, (((k.divisors.card : ℕ) : ℝ) ^ B) ^ 2 ≤
        K * Y * Real.log x ^ (2 * |B| + 4) := by
  intro h
  exact window_sum561_b1_false_at_one (h 1)

end LeanLab.BHP1997.Decomp561e
