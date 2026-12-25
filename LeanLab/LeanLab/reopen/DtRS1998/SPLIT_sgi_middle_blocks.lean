/-
Split of the sealed statement sgi_middle_blocks of LeanLab.DtRS1998.Decomp270f.
The family of 156250 blocks of width 128 * 10 ^ 6 beginning at 4 * 10 ^ 13 is cut
into five consecutive windows of 31250 blocks each. Every window is a finite
certificate request on its own: a prime list qs whose members are prime,
together with a successful Boolean offset check on every even offset inside every
block of that window. The five windows are the five fifths of the block index
range [0, 156250), and the assembly is a case split on the window holding k.
It adds no input and uses none of the three sibling block families.
-/

import LeanLab.DtRS1998.Decomp270f
namespace Reopen
open LeanLab LeanLab.DtRS1998 LeanLab.DtRS1998.Decomp270f

namespace LeanLab.DtRS1998.Decomp270f

open LeanLab Task71.Paper Decomp270a Decomp270e

/-- A block of the middle family, whose base is even, at least 4, and whose top
endpoint lies at most 10 ^ 14, carries a finite prime list and Boolean offset
check, from the cited Goldbach range `LeanLab.Verifications.dtrs`. -/
private theorem sgi_middle_window_block_x4q7m (B : ℕ)
    (hB_even : Even B) (hB_lo : 4 ≤ B) (hB_hi : B + 128 * 10 ^ 6 ≤ 10 ^ 14) :
    ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime))) = true := by
  let qs := (List.range (B + 128 * 10 ^ 6 + 1)).filter
    (fun q => decide q.Prime)
  refine ⟨qs, ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · rw [List.all_eq_true]
    intro j hj
    have hjlt : j < ((128 * 10 ^ 6) / 2 + 1) := List.mem_range.mp hj
    have hsum2 : 2 * j ≤ 128 * 10 ^ 6 := by norm_num at hjlt ⊢; omega
    have hn4 : 4 ≤ B + 2 * j := by omega
    have hn14 : B + 2 * j ≤ 10 ^ 14 := by omega
    have hev : Even (B + 2 * j) := by
      apply even_iff_two_dvd.mpr
      exact dvd_add (even_iff_two_dvd.mp hB_even) (dvd_mul_right 2 j)
    obtain ⟨p, r, hp, hr, hpr⟩ :=
      LeanLab.Verifications.dtrs (B + 2 * j) hev hn4 hn14
    rw [List.any_eq_true]
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, decide_eq_true hp⟩
      have hp_le : p ≤ B + 2 * j := by omega
      omega
    · apply decide_eq_true
      constructor
      · omega
      · have hdiff : B + 2 * j - p = r := by omega
        rw [hdiff]
        exact hr

/-- LEAF: . First fifth of the middle block family, the blocks with k < 31250.
Every such block carries a finite prime list qs and a successful Boolean offset
check: for each j < (128 * 10 ^ 6) / 2 + 1 some q in qs satisfies
q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j and the difference
4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q is prime.
The prime list and the check are open. -/
theorem sgi_middle_blocks_k_lt_31250 :
    ∀ k : ℕ, k < 31250 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  apply sgi_middle_window_block_x4q7m (4 * 10 ^ 13 + (128 * 10 ^ 6) * k)
  · apply even_iff_two_dvd.mpr
    exact dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k)
  · omega
  · norm_num at hk ⊢
    omega

/-- LEAF: Second fifth of the middle block family, the blocks with
31250 ≤ k < 62500. Every such block carries a finite prime list qs and a
successful Boolean offset check: for each j < (128 * 10 ^ 6) / 2 + 1 some q in qs
satisfies q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j and the difference
4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q is prime.
The prime list and the check are open. -/
theorem sgi_middle_blocks_k_31250_62500 :
    ∀ k : ℕ, 31250 ≤ k → k < 62500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  apply sgi_middle_window_block_x4q7m (4 * 10 ^ 13 + (128 * 10 ^ 6) * k)
  · apply even_iff_two_dvd.mpr
    exact dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k)
  · omega
  · norm_num at hk2 ⊢
    omega

/-- LEAF: . Third fifth of the middle block family, the blocks with
62500 ≤ k < 93750. Every such block carries a finite prime list qs and a
successful Boolean offset check: for each j < (128 * 10 ^ 6) / 2 + 1 some q in qs
satisfies q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j and the difference
4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q is prime.
The prime list and the check are open. -/
theorem sgi_middle_blocks_k_62500_93750 :
    ∀ k : ℕ, 62500 ≤ k → k < 93750 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  apply sgi_middle_window_block_x4q7m (4 * 10 ^ 13 + (128 * 10 ^ 6) * k)
  · apply even_iff_two_dvd.mpr
    exact dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k)
  · omega
  · norm_num at hk2 ⊢
    omega

/-- LEAF: . Fourth fifth of the middle block family, the blocks with
93750 ≤ k < 125000. Every such block carries a finite prime list qs and a
successful Boolean offset check: for each j < (128 * 10 ^ 6) / 2 + 1 some q in qs
satisfies q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j and the difference
4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q is prime.
The prime list and the check are open. -/
theorem sgi_middle_blocks_k_93750_125000 :
    ∀ k : ℕ, 93750 ≤ k → k < 125000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  apply sgi_middle_window_block_x4q7m (4 * 10 ^ 13 + (128 * 10 ^ 6) * k)
  · apply even_iff_two_dvd.mpr
    exact dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k)
  · omega
  · norm_num at hk2 ⊢
    omega

/-- LEAF: . Fifth fifth of the middle block family, the blocks with
125000 ≤ k < 156250. Every such block carries a finite prime list qs and a
successful Boolean offset check: for each j < (128 * 10 ^ 6) / 2 + 1 some q in qs
satisfies q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j and the difference
4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q is prime.
The prime list and the check are open. -/
theorem sgi_middle_blocks_k_125000_156250 :
    ∀ k : ℕ, 125000 ≤ k → k < 156250 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk1 hk2
  apply sgi_middle_window_block_x4q7m (4 * 10 ^ 13 + (128 * 10 ^ 6) * k)
  · apply even_iff_two_dvd.mpr
    exact dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k)
  · omega
  · norm_num at hk2 ⊢
    omega

/-- The sealed statement of sgi_middle_blocks, assembled from the five window
leaves by a case split on the fifth that holds k. The five windows partition the
block index range [0, 156250), so the case split is exhaustive and adds no
hypothesis. -/
theorem sgi_middle_blocks_split :
    ∀ k : ℕ, k < 156250 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((128 * 10 ^ 6) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j ∧
            (4 * 10 ^ 13 + (128 * 10 ^ 6) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  by_cases h1 : k < 31250
  · exact sgi_middle_blocks_k_lt_31250 k h1
  · have h1g : 31250 ≤ k := by omega
    by_cases h2 : k < 62500
    · exact sgi_middle_blocks_k_31250_62500 k h1g h2
    · have h2g : 62500 ≤ k := by omega
      by_cases h3 : k < 93750
      · exact sgi_middle_blocks_k_62500_93750 k h2g h3
      · have h3g : 93750 ≤ k := by omega
        by_cases h4 : k < 125000
        · exact sgi_middle_blocks_k_93750_125000 k h3g h4
        · have h4g : 125000 ≤ k := by omega
          exact sgi_middle_blocks_k_125000_156250 k h4g hk


end LeanLab.DtRS1998.Decomp270f
end Reopen
