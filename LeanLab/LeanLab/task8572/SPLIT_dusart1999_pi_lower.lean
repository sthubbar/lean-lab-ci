import LeanLab.task8572.DecompF6289R234

namespace LeanLab.BS2022GRH

namespace DecompF6289Task8572

open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Filter Topology

noncomputable section

/-! ### Range leaves for the explicit lower bound on `Nat.primeCounting` -/

/-- LEAF: the base range step, namely the lower bound on `Nat.primeCounting` for all
integers from 5393 through 10000. -/
theorem pi_lower_low :
    ∀ n : ℕ, 5393 ≤ n → n ≤ 10000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the lower-middle range step, namely the lower bound on `Nat.primeCounting` for all
integers from 10000 through 1000000. -/
theorem pi_lower_mid :
    ∀ n : ℕ, 10000 ≤ n → n ≤ 1000000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the upper-middle range step, namely the lower bound on `Nat.primeCounting` for all
integers from 1000000 through 1000000000. -/
theorem pi_lower_high :
    ∀ n : ℕ, 1000000 ≤ n → n ≤ 1000000000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the tail step, namely the lower bound on `Nat.primeCounting` for all integers at
least 1000000000. -/
theorem pi_lower_tail :
    ∀ n : ℕ, 1000000000 ≤ n →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- The four range steps assemble the full lower bound by cutting the integer line at
10000, 1000000 and 1000000000. -/
theorem dusart1999_pi_lower_split :
    ∀ n : ℕ, 5393 ≤ n → (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  intro n hn
  by_cases h1 : n ≤ 10000
  · exact pi_lower_low n hn h1
  · by_cases h2 : n ≤ 1000000
    · exact pi_lower_mid n (by omega) h2
    · by_cases h3 : n ≤ 1000000000
      · exact pi_lower_high n (by omega) h3
      · exact pi_lower_tail n (by omega)

end

end DecompF6289Task8572

end LeanLab.BS2022GRH
