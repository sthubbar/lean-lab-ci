/-
SPLIT of BrentRangeS63.brent_table (FREE-nv-5 task6289): the target
`∀ p : ℕ, p.Prime → p < 5 * 10 ^ 9 → ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612`
is decomposed into the already proved small range `p ≤ 3000`
(BrentRangeS63.brent_table_small) plus four LEAF range blocks covering
(3000, 5·10⁹]. The assembly brent_table_F6289 is a pure case split over the
blocks. AI wrote this Lean code; binary Goldbach is OPEN.
-/
import LeanLab.BS2022GRH.BrentRangeS63

namespace LeanLab.BS2022GRH.DecompF6289
open Real
open LeanLab.BS2022GRH.PaperInputs148

noncomputable section

/-- LEAF: first range block of the split of the Brent table bound, primes p with
3000 < p ≤ 10^6: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r1 : ∀ p : ℕ, p.Prime → 3000 < p → p ≤ 10 ^ 6 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  sorry

/-- LEAF: second range block of the split of the Brent table bound, primes p with
10^6 < p ≤ 10^7: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r2 : ∀ p : ℕ, p.Prime → 10 ^ 6 < p → p ≤ 10 ^ 7 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  sorry

/-- LEAF: third range block of the split of the Brent table bound, primes p with
10^7 < p ≤ 10^8: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r3 : ∀ p : ℕ, p.Prime → 10 ^ 7 < p → p ≤ 10 ^ 8 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  sorry

/-- LEAF: fourth range block of the split of the Brent table bound, primes p with
10^8 < p < 5 * 10 ^ 9: floor of liPV p plus 1/2 minus primeCount p is at most 4612. -/
theorem brent_table_F6289_r4 : ∀ p : ℕ, p.Prime → 10 ^ 8 < p → p < 5 * 10 ^ 9 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  sorry

/-- Assembly of the split: the Brent table bound for every prime p < 5·10⁹,
proved by case split over the proved small range and the four LEAF blocks. -/
theorem brent_table_F6289 : ∀ p : ℕ, p.Prime → p < 5 * 10 ^ 9 →
    ((⌊liPV p + 1 / 2⌋ : ℤ) : ℝ) - primeCount p ≤ 4612 := by
  intro p hp hlt
  by_cases h : p ≤ 3000
  · exact BrentRangeS63.brent_table_small p hp h
  · push_neg at h
    by_cases h1 : p ≤ 10 ^ 6
    · exact brent_table_F6289_r1 p hp h h1
    · push_neg at h1
      by_cases h2 : p ≤ 10 ^ 7
      · exact brent_table_F6289_r2 p hp h1 h2
      · push_neg at h2
        by_cases h3 : p ≤ 10 ^ 8
        · exact brent_table_F6289_r3 p hp h2 h3
        · push_neg at h3
          exact brent_table_F6289_r4 p hp h3 hlt

end

end LeanLab.BS2022GRH.DecompF6289
