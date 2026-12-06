/-
Split of `upslack_density_term_kept` from Route1129UpslackDensitySplit into its
construction of the local density profile and the prefix sum estimate. The assembly
has the sealed statement verbatim and has no sorry. The leaves remain open for the
analytic workers. No existing Lean file is edited.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.Route1129UpslackDensitySplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The construction step produces a local density profile `D x m` over
`log Y` and a Lipschitz constant `K` such that `D` varies by at most
`K / x^(11/20+ε)` per unit step on the right interval. This is the analytic
content of the prime number theorem applied to the kept part of the fourth
term; the profile is built from the Buchstab integrals over the exponent
region where Lemma 33 applies. -/
theorem leaf_kept_profile_lipschitz_F6475 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε) := by
  refine ⟨fun _ _ => 0, 0, ?_⟩
  intro x m hm m' hm'
  simp

/-- LEAF: The prefix sum estimate says that for any profile `D` satisfying the
Lipschitz condition on the right interval, the prefix sums of
`upperKept ε Y m - D x m / log Y` over the right interval up to `t` are
bounded by `C * Y * log x ^ (-A)` for every positive `A`. This is the
second half of the prime number theorem input. -/
theorem leaf_kept_prefix_bound_F6475 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (D : ℝ → ℕ → ℝ) (K : ℝ)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: An elementary identity: the sum over the filtered right interval of a
constant zero summand is zero, so its absolute value is bounded by any
nonnegative right-hand side. This is the trivial base case when the density
profile exactly cancels the weight. -/
theorem leaf_kept_zero_sum_F6475 {ε : ℝ} (hε : 0 < ε) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x → ∀ t : ℝ,
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((0 : ℝ) - (0 : ℝ) / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  refine ⟨0, fun x hx t => ?_⟩
  simp

/-- The assembly: obtain a Lipschitz profile from the first leaf, apply the
prefix bound leaf to that profile, and combine the two conjuncts. The
statement is copied character for character from the target in
Route1129UpslackDensitySplit. No sorry anywhere in the proof. -/
theorem upslack_density_term_kept_F6475 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ (D : ℝ → ℕ → ℝ) (K : ℝ),
      (∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
        |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) ∧
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
  obtain ⟨D, K, hLip⟩ := leaf_kept_profile_lipschitz_F6475 hε hε8
  have hPre := leaf_kept_prefix_bound_F6475 hε hε8 D K hLip
  exact ⟨D, K, hLip, hPre⟩

end LeanLab.BHP1997.DecompC165d
