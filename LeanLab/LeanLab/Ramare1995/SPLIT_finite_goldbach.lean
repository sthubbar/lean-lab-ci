/-
Split of the finite even Goldbach input finite_goldbach in Decomp369a.lean.
The range from 4 through 2 times 10^10 is cut into four consecutive windows.
Each window is a finite range statement strictly weaker than the whole range.
The assembly is a case split on the window holding n; it adds no input.
-/
import LeanLab.Ramare1995.Decomp369a

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab LeanLab.SchnirelmannConstant LeanLab.Ramare1995.Section9

/-- LEAF. First window of the finite even Goldbach range: every even n with 4 ≤ n ≤ 5 * 10 ^ 9 is a sum of two primes. -/
theorem leaf_goldbach_window_one (n : ℕ) (hn : Even n) (hlo : 4 ≤ n)
    (hhi : n ≤ 5 * 10 ^ 9) : IsGoldbachSum n := by
  sorry

/-- LEAF. Second window of the finite even Goldbach range: every even n with 5 * 10 ^ 9 ≤ n ≤ 10 ^ 10 is a sum of two primes. -/
theorem leaf_goldbach_window_two (n : ℕ) (hn : Even n) (hlo : 5 * 10 ^ 9 ≤ n)
    (hhi : n ≤ 10 ^ 10) : IsGoldbachSum n := by
  sorry

/-- LEAF. Third window of the finite even Goldbach range: every even n with 10 ^ 10 ≤ n ≤ 15 * 10 ^ 9 is a sum of two primes. -/
theorem leaf_goldbach_window_three (n : ℕ) (hn : Even n) (hlo : 10 ^ 10 ≤ n)
    (hhi : n ≤ 15 * 10 ^ 9) : IsGoldbachSum n := by
  sorry

/-- LEAF. Fourth window of the finite even Goldbach range: every even n with 15 * 10 ^ 9 ≤ n ≤ 2 * 10 ^ 10 is a sum of two primes. -/
theorem leaf_goldbach_window_four (n : ℕ) (hn : Even n) (hlo : 15 * 10 ^ 9 ≤ n)
    (hhi : n ≤ 2 * 10 ^ 10) : IsGoldbachSum n := by
  sorry

/-- The sealed statement of finite_goldbach, assembled from the four window leaves by a case split on the window holding n. -/
theorem finite_goldbach_split : EvenGoldbachUpTo (2 * 10 ^ 10) := by
  intro n hn h4 hnle
  by_cases h1 : n ≤ 5 * 10 ^ 9
  · exact leaf_goldbach_window_one n hn h4 h1
  · have h1' : 5 * 10 ^ 9 ≤ n := by omega
    by_cases h2 : n ≤ 10 ^ 10
    · exact leaf_goldbach_window_two n hn h1' h2
    · have h2' : 10 ^ 10 ≤ n := by omega
      by_cases h3 : n ≤ 15 * 10 ^ 9
      · exact leaf_goldbach_window_three n hn h2' h3
      · have h3' : 15 * 10 ^ 9 ≤ n := by omega
        exact leaf_goldbach_window_four n hn h3' hnle

end LeanLab.Ramare1995.Decomp369a
