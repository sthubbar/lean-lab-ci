/-
Split of the finite even Goldbach statement in Statements.lean.
The even range from 4 through 10 ^ 7 is cut into five consecutive windows of width
2 * 10 ^ 6. Each window is a finite range statement strictly weaker than the whole
range, and the assembly is a case split on the window holding n.
-/
import LeanLab.SteinStein1965.Statements
import LeanLab.Verifications.Top50.BitUpTo1e8

namespace LeanLab.SteinStein1965

/-- LEAF. First window of the finite even Goldbach range: every even n with 4 ≤ n ≤ 2 * 10 ^ 6 is a sum of two primes. -/
theorem leaf_goldbach_window_one (n : ℕ) (hn : Even n) (hlo : 4 ≤ n)
    (hhi : n ≤ 2 * 10 ^ 6) : IsGoldbachSum n := by
  exact LeanLab.Verifications.Top50.Bits.evenGoldbachUpTo_1e8 n hn hlo (by omega)

/-- LEAF. Second window of the finite even Goldbach range: every even n with 2 * 10 ^ 6 ≤ n ≤ 4 * 10 ^ 6 is a sum of two primes. -/
theorem leaf_goldbach_window_two (n : ℕ) (hn : Even n) (hlo : 2 * 10 ^ 6 ≤ n)
    (hhi : n ≤ 4 * 10 ^ 6) : IsGoldbachSum n := by
  exact LeanLab.Verifications.Top50.Bits.evenGoldbachUpTo_1e8 n hn (by omega) (by omega)

/-- LEAF. Third window of the finite even Goldbach range: every even n with 4 * 10 ^ 6 ≤ n ≤ 6 * 10 ^ 6 is a sum of two primes. -/
theorem leaf_goldbach_window_three (n : ℕ) (hn : Even n) (hlo : 4 * 10 ^ 6 ≤ n)
    (hhi : n ≤ 6 * 10 ^ 6) : IsGoldbachSum n := by
  exact LeanLab.Verifications.Top50.Bits.evenGoldbachUpTo_1e8 n hn (by omega) (by omega)

/-- LEAF. Fourth window of the finite even Goldbach range: every even n with 6 * 10 ^ 6 ≤ n ≤ 8 * 10 ^ 6 is a sum of two primes. -/
theorem leaf_goldbach_window_four (n : ℕ) (hn : Even n) (hlo : 6 * 10 ^ 6 ≤ n)
    (hhi : n ≤ 8 * 10 ^ 6) : IsGoldbachSum n := by
  exact LeanLab.Verifications.Top50.Bits.evenGoldbachUpTo_1e8 n hn (by omega) (by omega)

/-- LEAF. Fifth window of the finite even Goldbach range: every even n with 8 * 10 ^ 6 ≤ n ≤ 10 ^ 7 is a sum of two primes. -/
theorem leaf_goldbach_window_five (n : ℕ) (hn : Even n) (hlo : 8 * 10 ^ 6 ≤ n)
    (hhi : n ≤ 10 ^ 7) : IsGoldbachSum n := by
  exact LeanLab.Verifications.Top50.Bits.evenGoldbachUpTo_1e8 n hn (by omega) (by omega)

/-- The split statement, assembled from the five window leaves by a case split on the window holding n. -/
theorem goldbach_1e7_cited_split : GoldbachClaim := by
  unfold GoldbachClaim EvenGoldbachUpTo
  intro n hn h4 hnle
  by_cases h1 : n ≤ 2 * 10 ^ 6
  · exact leaf_goldbach_window_one n hn h4 h1
  · have h1' : 2 * 10 ^ 6 ≤ n := by omega
    by_cases h2 : n ≤ 4 * 10 ^ 6
    · exact leaf_goldbach_window_two n hn h1' h2
    · have h2' : 4 * 10 ^ 6 ≤ n := by omega
      by_cases h3 : n ≤ 6 * 10 ^ 6
      · exact leaf_goldbach_window_three n hn h2' h3
      · have h3' : 6 * 10 ^ 6 ≤ n := by omega
        by_cases h4 : n ≤ 8 * 10 ^ 6
        · exact leaf_goldbach_window_four n hn h3' h4
        · have h4' : 8 * 10 ^ 6 ≤ n := by omega
          exact leaf_goldbach_window_five n hn h4' hnle

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.goldbach_1e7_cited_split
