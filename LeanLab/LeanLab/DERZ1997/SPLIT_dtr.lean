import LeanLab.DERZ1997.Statements
import Mathlib.Tactic

namespace LeanLab.DERZ1997

/-- LEAF: The lower finite computation checks every even integer from 4 through
4 * 10 ^ 11 with the sound Boolean Goldbach checker. -/
theorem leaf_dtr_lower_computation : allEvenGB (4 * 10 ^ 11) = true := by
  sorry

/-- LEAF: The upper finite computation checks each even integer n above
4 * 10 ^ 11 and at most 10 ^ 13 by searching for two primes with the sound Boolean checker. -/
theorem leaf_dtr_upper_computation :
    ∀ n : ℕ, 4 * 10 ^ 11 < n → n ≤ 10 ^ 13 → Even n → gbFrom n (n + 1) 2 = true := by
  sorry

theorem dtr_split : EvenGoldbachUpTo (10 ^ 13) := by
  intro n hn h4 hn13
  by_cases hlower : n ≤ 4 * 10 ^ 11
  · exact allEvenGB_sound (4 * 10 ^ 11) leaf_dtr_lower_computation n hn h4 hlower
  · exact
      gbFrom_sound n (n + 1) 2
        (leaf_dtr_upper_computation n (by omega) hn13 hn)

end LeanLab.DERZ1997
