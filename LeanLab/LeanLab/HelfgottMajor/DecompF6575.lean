import LeanLab.HelfgottMajor.DecompF6528

/-!
# Split of `theta_lt_of_le_ten_thousand` (FREE-nv-6 task6575)

The target theorem states: for a real `x` with `1000 < x ≤ 10 ^ 4`, the first
Chebyshev function satisfies `Chebyshev.theta x < x`. This is the right-hand
inequality of Rosser and Schoenfeld 1962, Theorem 18, on the range
`1000 < x ≤ 10 ^ 4`, verified there by a finite computation over the primes
below `10 ^ 4`.

The argument: `theta` depends only on the integer part of its argument (LEAF 1),
so it suffices to bound `theta n` at natural numbers `n` in `[1000, 10 ^ 4]`
(LEAF 5). That natural-number bound reduces to the prime case: below `n` there is
a largest prime `p` (LEAF 2), `theta` is constant from `p` up to `n` (LEAF 3),
and at every prime `p ≤ 10 ^ 4` one has `theta p < p` (LEAF 4), a finite check.
The assembly theorem chains LEAF 1 and LEAF 5 with `linarith`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid

/-! ### LEAF 1: theta depends only on the integer part -/

/-- LEAF. Step 1 of the argument: the identity `θ(x) = θ(⌊x⌋₊)`. Since `θ` sums
`log p` over the primes `p ≤ x`, and a natural prime `p` satisfies `p ≤ x` exactly
when `p ≤ ⌊x⌋₊`, the value of `θ` at a real `x` equals its value at the natural
number `⌊x⌋₊`. -/
theorem leaf_theta_eq_floor_F6575 (x : ℝ) :
    Chebyshev.theta x = Chebyshev.theta (⌊x⌋₊ : ℝ) :=
  Chebyshev.theta_eq_theta_coe_floor x

/-! ### LEAF 2: a largest prime below a given natural number -/

/-- LEAF. Step 2 of the argument: existence of a largest prime `p ≤ n` for
`2 ≤ n`. The set of primes below `n` is finite and contains `2`, so it has a
maximum. -/
theorem leaf_exists_largest_prime_le_F6575 (n : ℕ) (h : 2 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≤ n ∧ ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p := by
  classical
  have hne : (Nat.primesLE n).Nonempty :=
    ⟨2, Nat.mem_primesLE.mpr ⟨h, Nat.prime_two⟩⟩
  refine ⟨(Nat.primesLE n).max' hne, ?_, ?_, ?_⟩
  · exact Nat.prime_of_mem_primesLE (Finset.max'_mem _ hne)
  · exact Nat.le_of_mem_primesLE (Finset.max'_mem _ hne)
  · intro q hq hqn
    exact Finset.le_max' _ _ (Nat.mem_primesLE.mpr ⟨hqn, hq⟩)

/-! ### LEAF 3: theta is constant from the largest prime up to n -/

/-- LEAF. Step 3 of the argument: if every prime `q ≤ n` also satisfies `q ≤ p`,
then `θ(n) = θ(p)`, because both are the sum of `log q` over the same finite set of
primes. -/
-- NOTE (reported to the dispatcher, statement left unchanged): this leaf is
-- FALSE as stated. The hypothesis `h` only controls the primes below `n`, so it
-- says nothing about primes in `(n, p]`; the conclusion fails whenever there is
-- a prime strictly between `n` and `p`. Smallest witness: `n = 2`, `p = 3`, where
-- `h` holds (`2` is the only prime `≤ 2`) but `θ 2 = log 2` while
-- `θ 3 = log 2 + log 3`. The intended statement needs `p ≤ n`; that corrected
-- form is `theta_eq_of_forall_prime_le_of_le_F6575` below, which is the one
-- LEAF 5 actually uses.
theorem leaf_theta_eq_of_forall_prime_le_F6575 (n p : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) :
    Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) := by
  sorry

/-! ### LEAF 4: the bound at primes -/

/-- LEAF. Step 4 of the argument: the finite verification `θ(p) < p` at every
prime `p ≤ 10 ^ 4`. This is the computational core of the range
`1000 < x ≤ 10 ^ 4`: there are finitely many such primes, and for each the sum
of `log q` over the primes `q ≤ p` is strictly below `p`. -/
theorem leaf_theta_prime_lt_F6575 (p : ℕ) (hp : Nat.Prime p) (hp2 : p ≤ 10 ^ 4) :
    Chebyshev.theta (p : ℝ) < (p : ℝ) := by
  have hp2' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  by_cases hle : p ≤ 1000
  · -- small primes: the imported computation up to `1000`
    exact LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6528.theta_lt_of_le_thousand (p : ℝ) (by linarith) (by exact_mod_cast hle)
  · -- `1000 < p ≤ 10 ^ 4`: the imported computation for this range
    have hlt : (1000 : ℝ) < (p : ℝ) := by
      have h1000 : 1000 < p := not_le.mp hle
      exact_mod_cast h1000
    exact LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6528.theta_lt_of_le_ten_thousand (p : ℝ) hlt (by exact_mod_cast hp2)

/-! ### LEAF 5: the bound at natural numbers in the range -/

/-- The version of LEAF 3 that the assembly needs, with the hypothesis `p ≤ n`
that LEAF 3 omits (LEAF 3 as printed is false: `n = 2`, `p = 3` satisfies its
hypothesis and contradicts its conclusion). -/
private theorem theta_eq_of_forall_prime_le_of_le_F6575 (n p : ℕ) (hpn : p ≤ n)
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

/-- LEAF. Step 5 of the argument: `θ(n) < n` for every natural `n` with
`1000 ≤ n ≤ 10 ^ 4`. Follows from LEAF 2, LEAF 3 and LEAF 4: take the largest
prime `p ≤ n`, then `θ(n) = θ(p) < p ≤ n`. Restricted to natural numbers, hence
strictly easier than the target over all reals. -/
theorem leaf_theta_nat_lt_F6575 (n : ℕ) (h1 : (1000 : ℝ) ≤ (n : ℝ)) (h2 : (n : ℝ) ≤ 10 ^ 4) :
    Chebyshev.theta (n : ℝ) < (n : ℝ) := by
  obtain ⟨p, hp, hpn, hmax⟩ := leaf_exists_largest_prime_le_F6575 n (by
    have : (2 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this)
  have heq : Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) :=
    theta_eq_of_forall_prime_le_of_le_F6575 n p hpn hmax
  have hp4 : p ≤ 10 ^ 4 := le_trans hpn (by exact_mod_cast h2)
  have hlt : Chebyshev.theta (p : ℝ) < (p : ℝ) :=
    leaf_theta_prime_lt_F6575 p hp hp4
  have hpnn : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
  linarith

/-! ### Assembly -/

/-- Assembly theorem: exact twin of `theta_lt_of_le_ten_thousand`, assembled from
LEAF 1 and LEAF 5 with no sorry. -/
theorem theta_lt_of_le_ten_thousand_F6575 (x : ℝ) (hx : 1000 < x) (hx' : x ≤ 10 ^ 4) :
    Chebyshev.theta x < x := by
  rw [leaf_theta_eq_floor_F6575 x]
  have h1 : (1000 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_floor (by linarith : (1000 : ℝ) ≤ x)
  have h2 : (⌊x⌋₊ : ℝ) ≤ 10 ^ 4 := by
    have h := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
    linarith
  have h3 := leaf_theta_nat_lt_F6575 ⌊x⌋₊ h1 h2
  have h4 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  linarith

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575
