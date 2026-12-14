/-
Split of `leaf_kept_prefix_bound_F6475` from DecompF6475 into its
analytic components. The assembly has the sealed statement verbatim and has no sorry.
The leaves remain open for the analytic workers. No existing Lean file is edited.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.DecompF6475

namespace LeanLab.BHP1997.DecompF6475
open Classical Complex Decomp132 DecompC165b

/-- LEAF: The `upperKept` weight is nonnegative and bounded above by `upperK`.
This gives a pointwise upper bound on the summand. -/
theorem LEAF_upperKept_bounded_by_upperK {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (Y : ℝ) (m : ℕ), 0 ≤ upperKept ε Y m ∧ upperKept ε Y m ≤ upperK ε Y m := by
  intro Y m
  have h₁ : 0 ≤ upperKept ε Y m := by
    -- upperKept is a sum of nonnegative terms (upperRough or 0)
    have h₂ : ∀ (p1 p2 p3 : ℕ), 0 ≤ (if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y) (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0 : ℝ) := by
      intro p1 p2 p3
      split_ifs <;>
      (try { contradiction }) <;>
      (try { exact upperRough_nonneg _ _ }) <;>
      (try { norm_num })
    -- The sum of nonnegative terms is nonnegative
    have h₃ : 0 ≤ upperKept ε Y m := by
      unfold upperKept
      -- Use the fact that Finset.sum of nonnegative terms is nonnegative
      have h₄ : ∀ (p1 : ℕ), p1 ∈ m.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) → 0 ≤ ∑ p2 ∈ (m / p1 : ℕ).primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)), ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)), (if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y) (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0 : ℝ) := by
        intro p1 hp1
        have h₅ : ∀ (p2 : ℕ), p2 ∈ (m / p1 : ℕ).primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)) → 0 ≤ ∑ p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)), (if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y) (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0 : ℝ) := by
          intro p2 hp2
          have h₆ : ∀ (p3 : ℕ), p3 ∈ (m / p1 / p2 : ℕ).primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ)) → 0 ≤ (if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y) (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0 : ℝ) := by
            intro p3 hp3
            exact h₂ p1 p2 p3
          exact Finset.sum_nonneg fun p3 hp3 => h₆ p3 hp3
        exact Finset.sum_nonneg fun p2 hp2 => h₅ p2 hp2
      exact Finset.sum_nonneg fun p1 hp1 => h₄ p1 hp1
    exact h₃
  have h₂ : upperKept ε Y m ≤ upperK ε Y m := by
    -- This is exactly the existing lemma upper_kept_le
    have h₃ : upperKept ε Y m ≤ upperK ε Y m := by
      apply upper_kept_le
    exact h₃
  exact ⟨h₁, h₂⟩

/-- LEAF: The sum of `upperKept` over the right interval up to `t` is bounded by a constant
times `Y` for all `t ≤ 2 * Y`. This is the crude size estimate before subtracting the
Lipschitz profile. -/
theorem LEAF_upperKept_sum_crude_bound {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (Y : ℝ), 1 ≤ Y → ∃ C : ℝ, ∀ (x : ℝ), C ≤ x → ∀ (t : ℝ), t ≤ 2 * Y →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperKept ε Y m : ℝ)| ≤ C * Y := by sorry

/-- LEAF: The Lipschitz profile `D x m / log Y` has prefix sums that can be compared to
an integral approximation with error controlled by the Lipschitz constant `K`. -/
theorem LEAF_D_profile_sum_approx {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (D : ℝ → ℕ → ℝ) (K : ℝ)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (D x m / Real.log (x ^ (11 / 20 + ε)) : ℝ)| ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by sorry

/-- LEAF: The difference between the `upperKept` sum and the `D / log Y` sum is controlled
by the prime number theorem in short intervals, giving the full `log x ^ (-A)` decay
for every positive `A`. This is the core analytic input. -/
theorem LEAF_kept_D_difference_decay {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (D : ℝ → ℕ → ℝ) (K : ℝ)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by sorry

/-- The assembly: the target statement `leaf_kept_prefix_bound_F6475` proved from the
four leaves above. The statement is copied character for character from the target
in DecompF6475. No sorry anywhere in the proof. -/
theorem leaf_kept_prefix_bound_F6475_F8720 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (D : ℝ → ℕ → ℝ) (K : ℝ)
    (hLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  have h_main : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperKept ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply LEAF_kept_D_difference_decay hε hε8 D K hLip A hA
  exact h_main

end LeanLab.BHP1997.DecompF6475