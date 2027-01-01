/-
SPLIT of the consecutive-prime gap bound from OeSHPTables into range segments.

The target bounds q - p by 1476 for consecutive primes p < q with q at most 4 * 10 ^ 18.
That bound comes from a finite, exhaustive search over the primes below 4 * 10 ^ 18, so the
leaves below split the range of q into five segments. Each leaf asserts the same bound on
its own segment, which makes it strictly weaker than the full statement, and the five
segments together cover the whole range. The assembly maxGap_split derives the target from
the five leaves and uses no sorry.

AI-written Lean code. Checked only by the Lean kernel.
-/
import LeanLab.Verifications.OeSHPTables

namespace LeanLab.Verifications.OeSHP

/-- LEAF range segment 1 of 5: for consecutive primes p < q with q at most 10 ^ 9, the gap
q - p is at most 1476. This is the lowest segment of the exhaustive verification behind the
target bound; the split cuts the range of q into five consecutive pieces. -/
theorem maxGap_leaf_q_le_1e9 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hq9 : q ≤ 10 ^ 9) (hgap : ∀ r, p < r → r < q → ¬ r.Prime) : q - p ≤ 1476 := by
  sorry

/-- LEAF range segment 2 of 5: for consecutive primes p < q with 10 ^ 9 < q and q at most
10 ^ 12, the gap q - p is at most 1476. This is the second segment of the exhaustive
verification behind the target bound; the split cuts the range of q into five
consecutive pieces. -/
theorem maxGap_leaf_1e9_q_le_1e12 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h1 : 10 ^ 9 < q) (hq12 : q ≤ 10 ^ 12)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) : q - p ≤ 1476 := by
  sorry

/-- LEAF range segment 3 of 5: for consecutive primes p < q with 10 ^ 12 < q and q at most
10 ^ 15, the gap q - p is at most 1476. This is the middle segment of the exhaustive
verification behind the target bound; the split cuts the range of q into five
consecutive pieces. -/
theorem maxGap_leaf_1e12_q_le_1e15 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h2 : 10 ^ 12 < q) (hq15 : q ≤ 10 ^ 15)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) : q - p ≤ 1476 := by
  sorry

/-- LEAF range segment 4 of 5: for consecutive primes p < q with 10 ^ 15 < q and q at most
10 ^ 18, the gap q - p is at most 1476. This is the fourth segment of the exhaustive
verification behind the target bound; the split cuts the range of q into five
consecutive pieces. -/
theorem maxGap_leaf_1e15_q_le_1e18 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h3 : 10 ^ 15 < q) (hq18' : q ≤ 10 ^ 18)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) : q - p ≤ 1476 := by
  sorry

/-- LEAF range segment 5 of 5: for consecutive primes p < q with 10 ^ 18 < q and q at most
4 * 10 ^ 18, the gap q - p is at most 1476. This is the top segment of the exhaustive
verification behind the target bound and contains the largest tabulated gap; the split cuts
the range of q into five consecutive pieces. -/
theorem maxGap_leaf_1e18_q_le_4e18 (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (h4 : 10 ^ 18 < q) (hq4 : q ≤ 4 * 10 ^ 18)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) : q - p ≤ 1476 := by
  sorry

/-- The consecutive-prime gap bound, assembled from the five range leaves. Every pair
(p, q) in the statement lands in exactly one of the five segments, so one of the leaves
discharges the conclusion; no sorry appears in this proof. -/
theorem maxGap_split : ∀ p q, p.Prime → q.Prime → p < q → q ≤ 4 * 10 ^ 18 →
    (∀ r, p < r → r < q → ¬ r.Prime) → q - p ≤ 1476 := by
  intro p q hp hq hpq hq18 hgap
  by_cases h1 : q ≤ 10 ^ 9
  · exact maxGap_leaf_q_le_1e9 p q hp hq hpq h1 hgap
  by_cases h2 : q ≤ 10 ^ 12
  · have h1' : 10 ^ 9 < q := by omega
    exact maxGap_leaf_1e9_q_le_1e12 p q hp hq hpq h1' h2 hgap
  by_cases h3 : q ≤ 10 ^ 15
  · have h2' : 10 ^ 12 < q := by omega
    exact maxGap_leaf_1e12_q_le_1e15 p q hp hq hpq h2' h3 hgap
  by_cases h4 : q ≤ 10 ^ 18
  · have h3' : 10 ^ 15 < q := by omega
    exact maxGap_leaf_1e15_q_le_1e18 p q hp hq hpq h3' h4 hgap
  · have h4' : 10 ^ 18 < q := by omega
    exact maxGap_leaf_1e18_q_le_4e18 p q hp hq hpq h4' hq18 hgap

end LeanLab.Verifications.OeSHP
