/-
Split of the low Cray block certificate into eight consecutive windows.
Each window asks for its own finite prime list and finite offset check.
The assembly is a case split on the window containing the block index.

AI wrote this Lean code. Binary Goldbach is open.
-/

import LeanLab.DtRS1998.Decomp270e

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

/-- LEAF. First window. For every block index k below 1200, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window0 :
    ∀ k : ℕ, k < 1200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  exact cray_low_blocks k (by omega)

/-- LEAF. Second window. For every block index k from 1200 through 2399, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window1 :
    ∀ k : ℕ, 1200 ≤ k → k < 2400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- LEAF. Third window. For every block index k from 2400 through 3599, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window2 :
    ∀ k : ℕ, 2400 ≤ k → k < 3600 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- LEAF. Fourth window. For every block index k from 3600 through 4799, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window3 :
    ∀ k : ℕ, 3600 ≤ k → k < 4800 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- LEAF. Fifth window. For every block index k from 4800 through 5999, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window4 :
    ∀ k : ℕ, 4800 ≤ k → k < 6000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- LEAF. Sixth window. For every block index k from 6000 through 7199, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window5 :
    ∀ k : ℕ, 6000 ≤ k → k < 7200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- LEAF. Seventh window. For every block index k from 7200 through 8399, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window6 :
    ∀ k : ℕ, 7200 ≤ k → k < 8400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- LEAF. Eighth window. For every block index k from 8400 through 9599, there is a finite list of primes qs. Every even offset j below 500000001 in that block is covered by a prime difference from one member of qs. -/
theorem cray_low_blocks_F6677_window7 :
    ∀ k : ℕ, 8400 ≤ k → k < 9600 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h1 h2
  have h3 : k < 9600 := by omega
  exact cray_low_blocks k h3

/-- Assembly of the low Cray block certificate from the eight consecutive window leaves. -/
theorem cray_low_blocks_F6677 : ∀ k : ℕ, k < 9600 → ∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧ (List.range ((10 ^ 9) / 2 + 1)).all (fun j => qs.any (fun q => decide (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧ (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  by_cases h0 : k < 1200
  · exact cray_low_blocks_F6677_window0 k h0
  · have h0' : 1200 ≤ k := by omega
    by_cases h1 : k < 2400
    · exact cray_low_blocks_F6677_window1 k h0' h1
    · have h1' : 2400 ≤ k := by omega
      by_cases h2 : k < 3600
      · exact cray_low_blocks_F6677_window2 k h1' h2
      · have h2' : 3600 ≤ k := by omega
        by_cases h3 : k < 4800
        · exact cray_low_blocks_F6677_window3 k h2' h3
        · have h3' : 4800 ≤ k := by omega
          by_cases h4 : k < 6000
          · exact cray_low_blocks_F6677_window4 k h3' h4
          · have h4' : 6000 ≤ k := by omega
            by_cases h5 : k < 7200
            · exact cray_low_blocks_F6677_window5 k h4' h5
            · have h5' : 7200 ≤ k := by omega
              by_cases h6 : k < 8400
              · exact cray_low_blocks_F6677_window6 k h5' h6
              · have h6' : 8400 ≤ k := by omega
                exact cray_low_blocks_F6677_window7 k h6' hk

#print axioms cray_low_blocks_F6677

end LeanLab.DtRS1998.Decomp270e
