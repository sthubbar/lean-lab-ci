import LeanLab.HelfgottMajor.DecompF6528
import LeanLab.HelfgottMajor.DecompF6574Cert

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6574

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid

/-! ### Structural helpers for the four leaves.

Each leaf needs `θ(x) < x` on a million-scale interval. Mathlib supplies only
`θ(x) ≤ (log 4) · x` and the weak Chebyshev form of `π`, neither of which yields
the strict bound. DecompF6528 closed the same inequality through `10^4` by a
per-prime Taylor table of about 1230 primes. The four ranges below need the same
style of certified tabulation from `10^6` through `10^7`, about 5.86 · 10^5
primes. The helpers reduce each leaf to a natural-number check; the finite
certificate itself is the remaining gap.
-/

/-- `θ` depends only on the integer part. -/
private theorem theta_eq_floor_F6574 (x : ℝ) :
    Chebyshev.theta x = Chebyshev.theta (⌊x⌋₊ : ℝ) :=
  Chebyshev.theta_eq_theta_coe_floor x

/-- A largest prime `p ≤ n` exists for every `n ≥ 2`. -/
private theorem exists_largest_prime_le_F6574 (n : ℕ) (h : 2 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ n ∧ ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p := by
  classical
  have hne : (Nat.primesLE n).Nonempty :=
    ⟨2, Nat.mem_primesLE.mpr ⟨h, Nat.prime_two⟩⟩
  refine ⟨(Nat.primesLE n).max' hne, ?_, ?_, ?_⟩
  · exact Nat.prime_of_mem_primesLE (Finset.max'_mem _ hne)
  · exact Nat.le_of_mem_primesLE (Finset.max'_mem _ hne)
  · intro q hq hqn
    exact Finset.le_max' _ _ (Nat.mem_primesLE.mpr ⟨hqn, hq⟩)

/-- If `p ≤ n` and every prime `≤ n` is `≤ p`, then `θ(n) = θ(p)`. -/
private theorem theta_eq_of_largest_prime_F6574 (n p : ℕ) (hpn : p ≤ n)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) :
    Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log n, Chebyshev.theta_eq_sum_primesLE_log p]
  congr 1
  ext q
  simp only [Nat.mem_primesLE]
  constructor
  · rintro ⟨hqn, hq⟩
    exact ⟨h q hq hqn, hq⟩
  · rintro ⟨hqp, hq⟩
    exact ⟨le_trans hqp hpn, hq⟩

/-- From `θ(p) < p` at the largest prime `p ≤ n`, deduce `θ(n) < n`. -/
private theorem theta_nat_lt_of_prime_F6574 (n : ℕ) (hn : 2 ≤ n)
    (hprime : ∀ p : ℕ, Nat.Prime p → p ≤ n → Chebyshev.theta (p : ℝ) < (p : ℝ)) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  obtain ⟨p, hp, hpn, hmax⟩ := exists_largest_prime_le_F6574 n hn
  have heq : Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) :=
    theta_eq_of_largest_prime_F6574 n p hpn hmax
  have hlt : Chebyshev.theta (p : ℝ) < (p : ℝ) := hprime p hp hpn
  have hpnn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  linarith

/-- Real `x` in a closed interval reduces to the same bound at `⌊x⌋₊`. -/
private theorem theta_lt_of_floor_F6574 (x : ℝ) (hx0 : 0 ≤ x)
    (hfloor : Chebyshev.theta (⌊x⌋₊ : ℝ) < (⌊x⌋₊ : ℝ)) :
    Chebyshev.theta x < x := by
  rw [theta_eq_floor_F6574 x]
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  linarith

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `10^6 < x ≤ 2·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_two_million (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 2 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  refine theta_lt_of_floor_F6574 x hx0 ?_
  have hN1 : 101000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN2 : ⌊x⌋₊ ≤ 10000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(2 * (10 : ℝ) ^ 6)⌋₊ = 2000000 := by norm_num
    omega
  exact DecompF6574Cert.theta_lt_le_10M ⌊x⌋₊ hN1 hN2

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `2·10^6 < x ≤ 4·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_four_million (x : ℝ) (hx : 2 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 4 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  refine theta_lt_of_floor_F6574 x hx0 ?_
  have hN1 : 101000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN2 : ⌊x⌋₊ ≤ 10000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(4 * (10 : ℝ) ^ 6)⌋₊ = 4000000 := by norm_num
    omega
  exact DecompF6574Cert.theta_lt_le_10M ⌊x⌋₊ hN1 hN2

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `4·10^6 < x ≤ 7·10^6`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_seven_million (x : ℝ) (hx : 4 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 7 * (10 : ℝ) ^ 6) :
    Chebyshev.theta x < x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  refine theta_lt_of_floor_F6574 x hx0 ?_
  have hN1 : 101000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN2 : ⌊x⌋₊ ≤ 10000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊(7 * (10 : ℝ) ^ 6)⌋₊ = 7000000 := by norm_num
    omega
  exact DecompF6574Cert.theta_lt_le_10M ⌊x⌋₊ hN1 hN2

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 18, right inequality `θ(x) < x` for `7·10^6 < x ≤ 10^7`.
Verified by the Rosser-Walker tabulation extended to `10^7`. -/
theorem theta_lt_of_le_ten_million_final (x : ℝ) (hx : 7 * (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  refine theta_lt_of_floor_F6574 x hx0 ?_
  have hN1 : 101000 ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hN2 : ⌊x⌋₊ ≤ 10000000 := by
    have := Nat.floor_le_floor (R := ℝ) hx'
    have e : ⌊((10 : ℝ) ^ 7)⌋₊ = 10000000 := by norm_num
    omega
  exact DecompF6574Cert.theta_lt_le_10M ⌊x⌋₊ hN1 hN2

/-- Assembly theorem: Rosser and Schoenfeld 1962, Theorem 18, right inequality:
`θ(x) < x` for `10^6 < x ≤ 10^7`. Copied character for character from `DecompF6528.lean`. -/
theorem theta_lt_of_le_ten_million_F6574 (x : ℝ) (hx : (10 : ℝ) ^ 6 < x) (hx' : x ≤ 10 ^ 7) :
    Chebyshev.theta x < x := by
  by_cases h₁ : x ≤ 2 * (10 : ℝ) ^ 6
  · -- Case: 10^6 < x ≤ 2·10^6
    exact theta_lt_of_le_two_million x hx h₁
  · -- Case: x > 2·10^6
    by_cases h₂ : x ≤ 4 * (10 : ℝ) ^ 6
    · -- Subcase: 2·10^6 < x ≤ 4·10^6
      exact theta_lt_of_le_four_million x (by linarith) h₂
    · -- Subcase: x > 4·10^6
      by_cases h₃ : x ≤ 7 * (10 : ℝ) ^ 6
      · -- Subcase: 4·10^6 < x ≤ 7·10^6
        exact theta_lt_of_le_seven_million x (by linarith) h₃
      · -- Subcase: 7·10^6 < x ≤ 10^7
        have h₄ : x ≤ 10 ^ 7 := hx'
        have h₅ : 7 * (10 : ℝ) ^ 6 < x := by linarith
        exact theta_lt_of_le_ten_million_final x h₅ h₄

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6574
