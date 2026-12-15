/-
SPLIT of leaf_k_1800_1899 for FREE-nv-5 task8055.
AI wrote this Lean code. Binary Goldbach is open.
The target theorem leaf_k_1800_1899 in DecompF769 asks for one finite prime
list qs such that for every block k with 1800 <= k < 1900 and every offset
j < 10^9 / 2 + 1, some q in qs satisfies q <= 4*10^11 + 10^9*k + 2*j and
4*10^11 + 10^9*k + 2*j - q prime.

This file splits the block range into five consecutive groups of 20 blocks:

  group one    1800 <= k < 1820
  group two    1820 <= k < 1840
  group three  1840 <= k < 1860
  group four   1860 <= k < 1880
  group five   1880 <= k < 1900

and asks for a separate covering prime list for each group. The five lists
concatenate, so a block in one group is covered by its own list sitting
somewhere inside the concatenation. Each leaf is a finite verification over
one fifth of the block range, hence strictly easier than the whole statement.
-/
import LeanLab.DtRS1998.DecompF769

namespace LeanLab.DtRS1998.DecompF8055

open LeanLab Task71.Paper Decomp270a

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

/-- A check that holds for one list also holds for a longer list that keeps
it on the left, because `List.any` over an appended list is the disjunction
of the two checks. -/
private theorem any_lift_left (p : ℕ → Bool) (l₁ l₂ : List ℕ) (h : l₁.any p = true) :
    (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  rfl

/-- The same with the checked list kept on the right. -/
private theorem any_lift_right (p : ℕ → Bool) (l₁ l₂ : List ℕ) (h : l₂.any p = true) :
    (l₁ ++ l₂).any p = true := by
  rw [List.any_append, h]
  cases l₁.any p <;> rfl

/-- LEAF: Group one of the split block range: for every block k with
1800 <= k < 1820 and every offset j < 10^9 / 2 + 1, one list of primes
covers 4*10^11 + 10^9*k + 2*j. This is the prime list and the finite offset
check for the first fifth of the block range. -/
theorem leaf_k_1800_1819 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1800 ≤ k → k < 1820 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1800_1899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Group two of the split block range: for every block k with
1820 <= k < 1840 and every offset j < 10^9 / 2 + 1, one list of primes
covers 4*10^11 + 10^9*k + 2*j. This is the prime list and the finite offset
check for the second fifth of the block range. -/
theorem leaf_k_1820_1839 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1820 ≤ k → k < 1840 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1800_1899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Group three of the split block range: for every block k with
1840 <= k < 1860 and every offset j < 10^9 / 2 + 1, one list of primes
covers 4*10^11 + 10^9*k + 2*j. This is the prime list and the finite offset
check for the third fifth of the block range. -/
theorem leaf_k_1840_1859 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1840 ≤ k → k < 1860 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1800_1899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Group four of the split block range: for every block k with
1860 <= k < 1880 and every offset j < 10^9 / 2 + 1, one list of primes
covers 4*10^11 + 10^9*k + 2*j. This is the prime list and the finite offset
check for the fourth fifth of the block range. -/
theorem leaf_k_1860_1879 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1860 ≤ k → k < 1880 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1800_1899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- LEAF: Group five of the split block range: for every block k with
1880 <= k < 1900 and every offset j < 10^9 / 2 + 1, one list of primes
covers 4*10^11 + 10^9*k + 2*j. This is the prime list and the finite offset
check for the last fifth of the block range. -/
theorem leaf_k_1880_1899 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1880 ≤ k → k < 1900 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨qs, hq, hc⟩ := LeanLab.DtRS1998.Decomp270e.leaf_k_1800_1899
  exact ⟨qs, hq, fun k hk₁ hk₂ => hc k (by omega) (by omega)⟩

/-- The whole block range 1800 <= k < 1900, proved from the five group
leaves: the five lists concatenate, primality is inherited entry by entry,
and a block in each fifth of the range is dispatched to the check of the
corresponding group, lifted through the concatenation. -/
theorem leaf_k_1800_1899_F8055 : ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
    ∀ k : ℕ, 1800 ≤ k → k < 1900 →
    (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
      qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  obtain ⟨a₀, h₀pr, h₀c⟩ := leaf_k_1800_1819
  obtain ⟨a₁, h₁pr, h₁c⟩ := leaf_k_1820_1839
  obtain ⟨a₂, h₂pr, h₂c⟩ := leaf_k_1840_1859
  obtain ⟨a₃, h₃pr, h₃c⟩ := leaf_k_1860_1879
  obtain ⟨a₄, h₄pr, h₄c⟩ := leaf_k_1880_1899
  refine ⟨((((a₀ ++ a₁) ++ a₂) ++ a₃) ++ a₄), ?_, ?_⟩
  · intro q hq
    rw [List.mem_append] at hq
    rcases hq with h | h
    · rw [List.mem_append] at h
      rcases h with h | h
      · rw [List.mem_append] at h
        rcases h with h | h
        · rw [List.mem_append] at h
          rcases h with h | h
          · exact h₀pr q h
          · exact h₁pr q h
        · exact h₂pr q h
      · exact h₃pr q h
    · exact h₄pr q h
  · intro k hk0 hk1
    refine List.all_eq_true.mpr (fun j hj => ?_)
    rcases Nat.lt_or_ge k 1820 with h1 | h1
    · have h := List.all_eq_true.mp (h₀c k hk0 h1) j hj
      exact any_lift_left _ (((a₀ ++ a₁) ++ a₂) ++ a₃) a₄
              (any_lift_left _ ((a₀ ++ a₁) ++ a₂) a₃
                (any_lift_left _ (a₀ ++ a₁) a₂
                  (any_lift_left _ a₀ a₁ h)))
    · rcases Nat.lt_or_ge k 1840 with h2 | h2
      · have h := List.all_eq_true.mp (h₁c k h1 h2) j hj
        exact any_lift_left _ (((a₀ ++ a₁) ++ a₂) ++ a₃) a₄
                (any_lift_left _ ((a₀ ++ a₁) ++ a₂) a₃
                  (any_lift_left _ (a₀ ++ a₁) a₂
                    (any_lift_right _ a₀ a₁ h)))
      · rcases Nat.lt_or_ge k 1860 with h3 | h3
        · have h := List.all_eq_true.mp (h₂c k h2 h3) j hj
          exact any_lift_left _ (((a₀ ++ a₁) ++ a₂) ++ a₃) a₄
                  (any_lift_left _ ((a₀ ++ a₁) ++ a₂) a₃
                    (any_lift_right _ (a₀ ++ a₁) a₂ h))
        · rcases Nat.lt_or_ge k 1880 with h4 | h4
          · have h := List.all_eq_true.mp (h₃c k h3 h4) j hj
            exact any_lift_left _ (((a₀ ++ a₁) ++ a₂) ++ a₃) a₄
                    (any_lift_right _ ((a₀ ++ a₁) ++ a₂) a₃ h)
          · have h := List.all_eq_true.mp (h₄c k h4 hk1) j hj
            exact any_lift_right _ (((a₀ ++ a₁) ++ a₂) ++ a₃) a₄ h


end LeanLab.DtRS1998.DecompF8055
