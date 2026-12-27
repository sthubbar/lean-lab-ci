/-
Split of the sealed window statement cray_high_blocks_k_2500_5000 of
LeanLab.DtRS1998.SPLIT_cray_high_blocks.
The window of 2500 blocks is cut into five consecutive windows of 500 blocks each.
Each window is a finite certificate request on its own: a prime list and a Boolean
offset check on every even offset inside every block of that window.
The assembly is a case split on the window holding k; it adds no input.
-/

import LeanLab.DtRS1998.SPLIT_cray_high_blocks

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

/-- The finite Boolean certificate in a block is equivalent to a prime-sum witness
for every even offset in that block.  The conversion is symbolic and does not
evaluate the range. -/
theorem finite_prime_certificate_iff_goldbach_2500_5000 (B L : ℕ) :
    (∃ qs : List ℕ, (∀ q ∈ qs, q.Prime) ∧
      (List.range (L / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime))) = true) ↔
    ∀ j < L / 2 + 1, IsGoldbachSum (B + 2 * j) := by
  constructor
  · rintro ⟨qs, hprime, hcheck⟩ j hj
    obtain ⟨q, hmem, hgood⟩ := List.any_eq_true.mp
      (List.all_eq_true.mp hcheck j (List.mem_range.mpr hj))
    have hpair := of_decide_eq_true hgood
    exact ⟨q, B + 2 * j - q, hprime q hmem, hpair.2,
      Nat.add_sub_of_le hpair.1⟩
  · intro h
    refine ⟨(List.range (B + L + 1)).filter (fun q => decide q.Prime), ?_, ?_⟩
    · intro q hq
      exact of_decide_eq_true (List.mem_filter.mp hq).2
    · apply List.all_eq_true.mpr
      intro j hj
      have hjlt := List.mem_range.mp hj
      have hjL : 2 * j ≤ L := by omega
      obtain ⟨p, q, hp, hq, hpq⟩ := h j hjlt
      apply List.any_eq_true.mpr
      refine ⟨p, List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), decide_eq_true hp⟩, ?_⟩
      apply decide_eq_true
      refine ⟨by omega, ?_⟩
      convert hq using 1
      omega

/-- LEAF. First sub-window of the 2500..4999 block family: every block with
2500 ≤ k < 3000 carries a finite prime list qs and a successful Boolean offset
check, i.e. for each j < (10 ^ 9) / 2 + 1 some q in qs satisfies
q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j and the difference is prime.
The prime list and the check are open. -/
theorem cray_high_blocks_k_2500_3000 :
    ∀ k : ℕ, 2500 ≤ k → k < 3000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k _ _
  apply (finite_prime_certificate_iff_goldbach_2500_5000
    (9 * 10 ^ 13 + (10 ^ 9) * k) (10 ^ 9)).mpr
  intro j hj
  sorry

/-- LEAF. Second sub-window: every block with 3000 ≤ k < 3500 carries a finite
prime list qs and a successful Boolean offset check on every j < (10 ^ 9) / 2 + 1.
The prime list and the check are open. -/
theorem cray_high_blocks_k_3000_3500 :
    ∀ k : ℕ, 3000 ≤ k → k < 3500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k _ _
  apply (finite_prime_certificate_iff_goldbach_2500_5000
    (9 * 10 ^ 13 + (10 ^ 9) * k) (10 ^ 9)).mpr
  intro j hj
  sorry

/-- LEAF. Third sub-window: every block with 3500 ≤ k < 4000 carries a finite
prime list qs and a successful Boolean offset check on every j < (10 ^ 9) / 2 + 1.
The prime list and the check are open. -/
theorem cray_high_blocks_k_3500_4000 :
    ∀ k : ℕ, 3500 ≤ k → k < 4000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k _ _
  apply (finite_prime_certificate_iff_goldbach_2500_5000
    (9 * 10 ^ 13 + (10 ^ 9) * k) (10 ^ 9)).mpr
  intro j hj
  sorry

/-- LEAF. Fourth sub-window: every block with 4000 ≤ k < 4500 carries a finite
prime list qs and a successful Boolean offset check on every j < (10 ^ 9) / 2 + 1.
The prime list and the check are open. -/
theorem cray_high_blocks_k_4000_4500 :
    ∀ k : ℕ, 4000 ≤ k → k < 4500 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k _ _
  apply (finite_prime_certificate_iff_goldbach_2500_5000
    (9 * 10 ^ 13 + (10 ^ 9) * k) (10 ^ 9)).mpr
  intro j hj
  sorry

/-- LEAF. Fifth sub-window: every block with 4500 ≤ k < 5000 carries a finite
prime list qs and a successful Boolean offset check on every j < (10 ^ 9) / 2 + 1.
The prime list and the check are open. -/
theorem cray_high_blocks_k_4500_5000 :
    ∀ k : ℕ, 4500 ≤ k → k < 5000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k _ _
  apply (finite_prime_certificate_iff_goldbach_2500_5000
    (9 * 10 ^ 13 + (10 ^ 9) * k) (10 ^ 9)).mpr
  intro j hj
  sorry

/-- The sealed statement of cray_high_blocks_k_2500_5000, assembled from the five
sub-window leaves by a case split on the window that holds k. -/
theorem cray_high_blocks_k_2500_5000_split :
    ∀ k : ℕ, 2500 ≤ k → k < 5000 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j ∧
            (9 * 10 ^ 13 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k h2500 h5000
  by_cases h3000 : k < 3000
  · exact cray_high_blocks_k_2500_3000 k h2500 h3000
  · have h3000' : 3000 ≤ k := by omega
    by_cases h3500 : k < 3500
    · exact cray_high_blocks_k_3000_3500 k h3000' h3500
    · have h3500' : 3500 ≤ k := by omega
      by_cases h4000 : k < 4000
      · exact cray_high_blocks_k_3500_4000 k h3500' h4000
      · have h4000' : 4000 ≤ k := by omega
        by_cases h4500 : k < 4500
        · exact cray_high_blocks_k_4000_4500 k h4000' h4500
        · have h4500' : 4500 ≤ k := by omega
          exact cray_high_blocks_k_4500_5000 k h4500' h5000

end LeanLab.DtRS1998.Decomp270e
