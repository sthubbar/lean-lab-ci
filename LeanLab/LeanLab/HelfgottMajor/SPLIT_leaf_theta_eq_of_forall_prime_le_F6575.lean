import LeanLab.HelfgottMajor.DecompF6575

/-!
# Split of `leaf_theta_eq_of_forall_prime_le_F6575`

The target theorem claims that if every prime `q ≤ n` also satisfies `q ≤ p`,
then `Chebyshev.theta n = Chebyshev.theta p`. The statement is split into three
steps: writing each Chebyshev theta value at a natural number as the sum of
`log q` over the primes `q ≤ m`, comparing the two finite prime sets when
`p ≤ n`, and obtaining `p ≤ n` from the hypothesis. The last step is the missing
range input: it fails at `n = 2`, `p = 3`.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575

open Real
open LeanLab.HelfgottMajor.SplitS3PsiMid

/-- LEAF. Step 1 of the argument: for a natural number `m`, `Chebyshev.theta m`
equals the finite sum of `Real.log q` over the primes `q ≤ m`, as given by
`Chebyshev.theta_eq_sum_primesLE_log`. -/
theorem leaf_theta_cast_eq_sum_primesLE_log_F6575 (m : ℕ) :
    Chebyshev.theta (m : ℝ) = ∑ q ∈ Nat.primesLE m, Real.log q := by
  simpa using (Chebyshev.theta_eq_sum_primesLE_log (m))

/-- LEAF. Step 2 of the argument: if `p ≤ n` and every prime `q ≤ n` satisfies
`q ≤ p`, then the two finite sets of primes below `n` and below `p` are equal,
because each contains the primes `q` with `q ≤ p`. -/
theorem leaf_primesLE_eq_of_le_and_forall_prime_le_F6575 (n p : ℕ) (hpn : p ≤ n)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) :
    Nat.primesLE n = Nat.primesLE p := by
  ext q
  constructor
  · intro hq
    rcases (Nat.mem_primesLE).1 hq with ⟨hqprime, hqle⟩
    have hqle' : q ≤ p := h q hqprime hqle
    exact (Nat.mem_primesLE).2 ⟨hqprime, hqle'⟩
  · intro hq
    rcases (Nat.mem_primesLE).1 hq with ⟨hqprime, hqle⟩
    exact (Nat.mem_primesLE).2 ⟨hqprime, le_trans hqle hpn⟩

/-- LEAF. Step 3 of the argument: the hypothesis on primes below `n` forces
`p ≤ n`. This is the missing range step of the target; it does not hold in
general, with `n = 2`, `p = 3` as a small counterexample. -/
theorem leaf_le_of_forall_prime_le_F6575 (n p : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) : p ≤ n := by
  sorry

/-- Assembly theorem: exact statement of `leaf_theta_eq_of_forall_prime_le_F6575`,
proved from the three leaves with no sorry. -/
theorem leaf_theta_eq_of_forall_prime_le_F6575_split (n p : ℕ)
    (h : ∀ q : ℕ, Nat.Prime q → q ≤ n → q ≤ p) :
    Chebyshev.theta (n : ℝ) = Chebyshev.theta (p : ℝ) := by
  have hpn : p ≤ n := leaf_le_of_forall_prime_le_F6575 n p h
  have hsets : Nat.primesLE n = Nat.primesLE p :=
    leaf_primesLE_eq_of_le_and_forall_prime_le_F6575 n p hpn h
  rw [leaf_theta_cast_eq_sum_primesLE_log_F6575 n,
    leaf_theta_cast_eq_sum_primesLE_log_F6575 p, hsets]

end LeanLab.HelfgottMajor.SplitS3PsiMid.DecompF6575
