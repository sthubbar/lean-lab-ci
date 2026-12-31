import LeanLab.Richstein2001.Decomp116

namespace LeanLab.Richstein2001

open LeanLab

/-- LEAF. First quarter of the finite range: every even n from 4 through 10 ^ 14 has a partition whose smaller prime is at least 2 and at most 5569. -/
theorem richstein_partitions116_leaf1 :
    ∀ n, Even n → 4 ≤ n → n ≤ 10 ^ 14 →
      ∃ q, 2 ≤ q ∧ q ≤ 5569 ∧ q ≤ n ∧ q.Prime ∧ (n - q).Prime := by
  sorry

/-- LEAF. Second quarter of the finite range: every even n above 10 ^ 14 and at most 2 * 10 ^ 14 has a partition whose smaller prime is at least 2 and at most 5569. -/
theorem richstein_partitions116_leaf2 :
    ∀ n, Even n → 10 ^ 14 < n → n ≤ 2 * 10 ^ 14 →
      ∃ q, 2 ≤ q ∧ q ≤ 5569 ∧ q ≤ n ∧ q.Prime ∧ (n - q).Prime := by
  sorry

/-- LEAF. Third quarter of the finite range: every even n above 2 * 10 ^ 14 and at most 3 * 10 ^ 14 has a partition whose smaller prime is at least 2 and at most 5569. -/
theorem richstein_partitions116_leaf3 :
    ∀ n, Even n → 2 * 10 ^ 14 < n → n ≤ 3 * 10 ^ 14 →
      ∃ q, 2 ≤ q ∧ q ≤ 5569 ∧ q ≤ n ∧ q.Prime ∧ (n - q).Prime := by
  sorry

/-- LEAF. Fourth quarter of the finite range: every even n above 3 * 10 ^ 14 and at most 4 * 10 ^ 14 has a partition whose smaller prime is at least 2 and at most 5569. -/
theorem richstein_partitions116_leaf4 :
    ∀ n, Even n → 3 * 10 ^ 14 < n → n ≤ 4 * 10 ^ 14 →
      ∃ q, 2 ≤ q ∧ q ≤ 5569 ∧ q ≤ n ∧ q.Prime ∧ (n - q).Prime := by
  sorry

/-- Assembly of the four quarter-range leaves into the full bounded range. -/
theorem richstein_partitions116_split :
    ∀ n, Even n → 4 ≤ n → n ≤ 4 * 10 ^ 14 →
      ∃ q, 2 ≤ q ∧ q ≤ 5569 ∧ q ≤ n ∧ q.Prime ∧ (n - q).Prime := by
  intro n hn h4 hB
  by_cases h1 : n ≤ 10 ^ 14
  · exact richstein_partitions116_leaf1 n hn h4 h1
  · by_cases h2 : n ≤ 2 * 10 ^ 14
    · exact richstein_partitions116_leaf2 n hn (by omega) h2
    · by_cases h3 : n ≤ 3 * 10 ^ 14
      · exact richstein_partitions116_leaf3 n hn (by omega) h3
      · exact richstein_partitions116_leaf4 n hn (by omega) hB

end LeanLab.Richstein2001
