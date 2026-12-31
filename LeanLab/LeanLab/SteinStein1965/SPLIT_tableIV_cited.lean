/-
Split of the consecutive prime gap count statement in Statements.lean.
The twenty-eight rows of the count are divided into seven consecutive blocks
of four rows each. Each block is strictly weaker than the full claim, and the
assembly selects the block containing the row index k.
-/
import LeanLab.SteinStein1965.Statements

namespace LeanLab.SteinStein1965

/-- LEAF. First row block: for every k with k < 4, the count of consecutive-prime
gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry of tableIVPrimes. -/
theorem leaf_gap_block_one (k : ℕ) (hk : k < 4) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- LEAF. Second row block: for every k with 4 ≤ k < 8, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_two (k : ℕ) (hlo : 4 ≤ k) (hk : k < 8) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- LEAF. Third row block: for every k with 8 ≤ k < 12, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_three (k : ℕ) (hlo : 8 ≤ k) (hk : k < 12) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- LEAF. Fourth row block: for every k with 12 ≤ k < 16, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_four (k : ℕ) (hlo : 12 ≤ k) (hk : k < 16) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- LEAF. Fifth row block: for every k with 16 ≤ k < 20, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_five (k : ℕ) (hlo : 16 ≤ k) (hk : k < 20) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- LEAF. Sixth row block: for every k with 20 ≤ k < 24, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_six (k : ℕ) (hlo : 20 ≤ k) (hk : k < 24) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- LEAF. Seventh row block: for every k with 24 ≤ k < 28, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_seven (k : ℕ) (hlo : 24 ≤ k) (hk : k < 28) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  sorry

/-- The split statement, assembled from the seven row-block leaves by a case
split on the block containing k. -/
theorem tableIV_cited_split : TableIVClaim := by
  unfold TableIVClaim
  intro k hk
  by_cases h0 : k < 4
  · exact leaf_gap_block_one k h0
  · have h0' : 4 ≤ k := by omega
    by_cases h1 : k < 8
    · exact leaf_gap_block_two k h0' h1
    · have h1' : 8 ≤ k := by omega
      by_cases h2 : k < 12
      · exact leaf_gap_block_three k h1' h2
      · have h2' : 12 ≤ k := by omega
        by_cases h3 : k < 16
        · exact leaf_gap_block_four k h2' h3
        · have h3' : 16 ≤ k := by omega
          by_cases h4 : k < 20
          · exact leaf_gap_block_five k h3' h4
          · have h4' : 20 ≤ k := by omega
            by_cases h5 : k < 24
            · exact leaf_gap_block_six k h4' h5
            · have h5' : 24 ≤ k := by omega
              exact leaf_gap_block_seven k h5' hk

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.tableIV_cited_split
