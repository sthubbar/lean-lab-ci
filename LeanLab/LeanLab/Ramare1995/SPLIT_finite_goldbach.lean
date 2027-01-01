/-
Split of the finite even Goldbach input finite_goldbach in Decomp369a.lean.
The range from 4 through 2 times 10^10 is cut into four consecutive windows.
Each window is a finite range statement strictly weaker than the whole range.
The assembly is a case split on the window holding n; it adds no input.
-/
import LeanLab.Ramare1995.Decomp369a
import LeanLab.Ramare1995.SPLIT_finite_goldbach_aux_k7q2

namespace LeanLab.Ramare1995.Decomp369a
open LeanLab LeanLab.SchnirelmannConstant LeanLab.Ramare1995.Section9

/-- LEAF. First window of the finite even Goldbach range: every even n with 4 ≤ n ≤ 5 * 10 ^ 9 is a sum of two primes. -/
theorem leaf_goldbach_window_one (n : ℕ) (hn : Even n) (hlo : 4 ≤ n)
    (hhi : n ≤ 5 * 10 ^ 9) : IsGoldbachSum n := by
  have hd : 2 ∣ n := even_iff_two_dvd.mp hn
  by_cases h1 : n ≤ 1000000
  · exact goldbach_direct_1e6_k7q2 n hlo h1 hd
  · have hlo2 : 1000002 ≤ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hEnd : (5 : ℕ) * 10 ^ 9 ≤ 5001005000 := by norm_num
    exact goldbach_shift_leaf1_k7q2 n hlo2 (le_trans hhi hEnd) hd

/-- LEAF. Second window of the finite even Goldbach range: every even n with 5 * 10 ^ 9 ≤ n ≤ 10 ^ 10 is a sum of two primes. -/
theorem leaf_goldbach_window_two (n : ℕ) (hn : Even n) (hlo : 5 * 10 ^ 9 ≤ n)
    (hhi : n ≤ 10 ^ 10) : IsGoldbachSum n := by
  have hd : 2 ∣ n := even_iff_two_dvd.mp hn
  by_cases h1 : n ≤ 5001005000
  · have hlo1 : 1000002 ≤ n := by
      have h5 : (1000002 : ℕ) ≤ 5 * 10 ^ 9 := by norm_num
      exact le_trans h5 hlo
    exact goldbach_shift_leaf1_k7q2 n hlo1 h1 hd
  · have hlo2 : 5001005002 ≤ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hEnd : (10 : ℕ) ^ 10 ≤ 10001010000 := by norm_num
    exact goldbach_shift_leaf2_k7q2 n hlo2 (le_trans hhi hEnd) hd

/-- LEAF. Third window of the finite even Goldbach range: every even n with 10 ^ 10 ≤ n ≤ 15 * 10 ^ 9 is a sum of two primes. -/
theorem leaf_goldbach_window_three (n : ℕ) (hn : Even n) (hlo : 10 ^ 10 ≤ n)
    (hhi : n ≤ 15 * 10 ^ 9) : IsGoldbachSum n := by
  have hd : 2 ∣ n := even_iff_two_dvd.mp hn
  by_cases h1 : n ≤ 10001010000
  · have hlo1 : 5001005002 ≤ n := by
      have h5 : (5001005002 : ℕ) ≤ 10 ^ 10 := by norm_num
      exact le_trans h5 hlo
    exact goldbach_shift_leaf2_k7q2 n hlo1 h1 hd
  · have hlo2 : 10001010002 ≤ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hEnd : (15 : ℕ) * 10 ^ 9 ≤ 15001015000 := by norm_num
    exact goldbach_shift_leaf3_k7q2 n hlo2 (le_trans hhi hEnd) hd

/-- LEAF. Fourth window of the finite even Goldbach range: every even n with 15 * 10 ^ 9 ≤ n ≤ 2 * 10 ^ 10 is a sum of two primes. -/
theorem leaf_goldbach_window_four (n : ℕ) (hn : Even n) (hlo : 15 * 10 ^ 9 ≤ n)
    (hhi : n ≤ 2 * 10 ^ 10) : IsGoldbachSum n := by
  have hd : 2 ∣ n := even_iff_two_dvd.mp hn
  by_cases h1 : n ≤ 15001015000
  · have hlo1 : 10001010002 ≤ n := by
      have h5 : (10001010002 : ℕ) ≤ 15 * 10 ^ 9 := by norm_num
      exact le_trans h5 hlo
    exact goldbach_shift_leaf3_k7q2 n hlo1 h1 hd
  · have hlo2 : 15001015002 ≤ n := by
      obtain ⟨k, hk⟩ := hn
      omega
    have hEnd : (2 : ℕ) * 10 ^ 10 ≤ 20001020000 := by norm_num
    exact goldbach_shift_leaf4_k7q2 n hlo2 (le_trans hhi hEnd) hd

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
