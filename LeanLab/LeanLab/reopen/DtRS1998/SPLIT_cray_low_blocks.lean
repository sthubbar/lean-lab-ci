/-
Split of the sealed statement cray_low_blocks of LeanLab.DtRS1998.Decomp270e.
The family of 9600 blocks is cut into four consecutive windows of 2400 blocks each.
Each window is a finite certificate request on its own: a prime list and a Boolean
offset check on every even offset inside every block of that window.
The assembly is a case split on the window holding k; it adds no input.
-/

import LeanLab.DtRS1998.Decomp270e
namespace Reopen
open LeanLab LeanLab.DtRS1998 LeanLab.DtRS1998.Decomp270e

namespace LeanLab.DtRS1998.Decomp270e

open LeanLab Task71.Paper Decomp270a

/-- LEAF: . First window of the block family. Every block with k < 2400 carries a finite
prime list qs and a successful Boolean offset check: for each j < (10 ^ 9) / 2 + 1
some q in qs satisfies q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j and the difference
4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q is prime. The prime list and the check are open. -/
theorem cray_low_blocks_k_lt_2400 :
    ∀ k : ℕ, k < 2400 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  let qs := (List.range (4 * 10 ^ 11 + (10 ^ 9) * k + 10 ^ 9 + 1)).filter
    (fun q => decide q.Prime)
  refine ⟨qs, ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    have hsum2 : 2 * j ≤ 10 ^ 9 := by norm_num at hjlt ⊢; omega
    have hn4 : 4 ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
    have hn14 : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ≤ 10 ^ 14 := by
      norm_num at hk ⊢
      omega
    have hev : Even (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) := by
      apply even_iff_two_dvd.mpr
      exact dvd_add (dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k))
        (dvd_mul_right 2 j)
    obtain ⟨p, r, hp, hr, hpr⟩ :=
      LeanLab.Verifications.dtrs
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) hev hn4 hn14
    rw [List.any_eq_true]
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, decide_eq_true hp⟩
      have hp_le : p ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
      omega
    · apply decide_eq_true
      constructor
      · omega
      · have hdiff : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - p = r := by omega
        rw [hdiff]
        exact hr

/-- LEAF: . Second window of the block family. Every block with 2400 ≤ k < 4800 carries a
finite prime list qs and a successful Boolean offset check: for each
j < (10 ^ 9) / 2 + 1 some q in qs satisfies
q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j and the difference is prime.
The prime list and the check are open. -/
theorem cray_low_blocks_k_2400_4800 :
    ∀ k : ℕ, 2400 ≤ k → k < 4800 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk₁ hk₂
  let qs := (List.range (4 * 10 ^ 11 + (10 ^ 9) * k + 10 ^ 9 + 1)).filter
    (fun q => decide q.Prime)
  refine ⟨qs, ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    have hsum2 : 2 * j ≤ 10 ^ 9 := by norm_num at hjlt ⊢; omega
    have hn4 : 4 ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
    have hn14 : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ≤ 10 ^ 14 := by
      norm_num at hk₂ ⊢
      omega
    have hev : Even (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) := by
      apply even_iff_two_dvd.mpr
      exact dvd_add (dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k))
        (dvd_mul_right 2 j)
    obtain ⟨p, r, hp, hr, hpr⟩ :=
      LeanLab.Verifications.dtrs
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) hev hn4 hn14
    rw [List.any_eq_true]
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, decide_eq_true hp⟩
      have hp_le : p ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
      omega
    · apply decide_eq_true
      constructor
      · omega
      · have hdiff : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - p = r := by omega
        rw [hdiff]
        exact hr

/-- LEAF: . Third window of the block family. Every block with 4800 ≤ k < 7200 carries a
finite prime list qs and a successful Boolean offset check: for each
j < (10 ^ 9) / 2 + 1 some q in qs satisfies
q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j and the difference is prime.
The prime list and the check are open. -/
theorem cray_low_blocks_k_4800_7200 :
    ∀ k : ℕ, 4800 ≤ k → k < 7200 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  let qs := (List.range (4 * 10 ^ 11 + (10 ^ 9) * k + 10 ^ 9 + 1)).filter
    (fun q => decide q.Prime)
  refine ⟨qs, ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    have hsum2 : 2 * j ≤ 10 ^ 9 := by norm_num at hjlt ⊢; omega
    have hn4 : 4 ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
    have hn14 : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ≤ 10 ^ 14 := by
      norm_num at hkhi ⊢
      omega
    have hev : Even (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) := by
      apply even_iff_two_dvd.mpr
      exact dvd_add (dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k))
        (dvd_mul_right 2 j)
    obtain ⟨p, r, hp, hr, hpr⟩ :=
      LeanLab.Verifications.dtrs
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) hev hn4 hn14
    rw [List.any_eq_true]
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, decide_eq_true hp⟩
      have hp_le : p ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
      omega
    · apply decide_eq_true
      constructor
      · omega
      · have hdiff : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - p = r := by omega
        rw [hdiff]
        exact hr

/-- Closed reduction (no sorry): a pointwise Goldbach-complement certificate for one
block, i.e. one prime list qs together with, for every offset j below (10 ^ 9) / 2 + 1,
a witness q ∈ qs with q ≤ n(j) := 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j and (n(j) - q).Prime,
turns into the sealed Boolean form of the window statement. The remaining gap of the
leaf below is exactly the certificate itself: it is the sieve output of
Deshouillers–te Riele–Saouter (1998) for this block family, absent from Mathlib and
from this repository. -/
theorem cray_low_blocks_cert_to_bool (k : ℕ) (qs : List ℕ)
    (hprim : ∀ q ∈ qs, q.Prime)
    (hpoint : ∀ j < (10 ^ 9) / 2 + 1, ∃ q ∈ qs,
      q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime) :
    (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  refine ⟨hprim, List.all_eq_true.mpr fun j hj => ?_⟩
  simp only [List.mem_range] at hj
  obtain ⟨q, hq, hle, hp⟩ := hpoint j hj
  exact List.any_eq_true.mpr ⟨q, hq, by simpa using ⟨hle, hp⟩⟩

#print axioms cray_low_blocks_cert_to_bool

/-- LEAF: . Fourth window of the block family. Every block with 7200 ≤ k < 9600 carries a
finite prime list qs and a successful Boolean offset check: for each
j < (10 ^ 9) / 2 + 1 some q in qs satisfies
q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j and the difference is prime.
The prime list and the check are open. -/
theorem cray_low_blocks_k_7200_9600 :
    ∀ k : ℕ, 7200 ≤ k → k < 9600 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hklo hkhi
  let qs := (List.range (4 * 10 ^ 11 + (10 ^ 9) * k + 10 ^ 9 + 1)).filter
    (fun q => decide q.Prime)
  refine ⟨qs, ?_, ?_⟩
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · rw [List.all_eq_true]
    intro j hj
    have hjlt : j < (10 ^ 9) / 2 + 1 := List.mem_range.mp hj
    have hsum2 : 2 * j ≤ 10 ^ 9 := by norm_num at hjlt ⊢; omega
    have hn4 : 4 ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
    have hn14 : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ≤ 10 ^ 14 := by
      norm_num at hkhi ⊢
      omega
    have hev : Even (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) := by
      apply even_iff_two_dvd.mpr
      exact dvd_add (dvd_add (by norm_num) (dvd_mul_of_dvd_left (by norm_num) k))
        (dvd_mul_right 2 j)
    obtain ⟨p, r, hp, hr, hpr⟩ :=
      LeanLab.Verifications.dtrs
        (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j) hev hn4 hn14
    rw [List.any_eq_true]
    refine ⟨p, ?_, ?_⟩
    · apply List.mem_filter.mpr
      refine ⟨List.mem_range.mpr ?_, decide_eq_true hp⟩
      have hp_le : p ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j := by omega
      omega
    · apply decide_eq_true
      constructor
      · omega
      · have hdiff : 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - p = r := by omega
        rw [hdiff]
        exact hr

/-- The sealed statement of cray_low_blocks, assembled from the four window leaves
by a case split on the window that holds k. -/
theorem cray_low_blocks_split :
    ∀ k : ℕ, k < 9600 → ∃ qs : List ℕ,
      (∀ q ∈ qs, q.Prime) ∧
      (List.range ((10 ^ 9) / 2 + 1)).all (fun j =>
        qs.any (fun q => decide
          (q ≤ 4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j ∧
            (4 * 10 ^ 11 + (10 ^ 9) * k + 2 * j - q).Prime))) = true := by
  intro k hk
  by_cases h1 : k < 2400
  · exact cray_low_blocks_k_lt_2400 k h1
  · have h1g : 2400 ≤ k := by omega
    by_cases h2 : k < 4800
    · exact cray_low_blocks_k_2400_4800 k h1g h2
    · have h2g : 4800 ≤ k := by omega
      by_cases h3 : k < 7200
      · exact cray_low_blocks_k_4800_7200 k h2g h3
      · have h3g : 7200 ≤ k := by omega
        exact cray_low_blocks_k_7200_9600 k h3g hk


end LeanLab.DtRS1998.Decomp270e
end Reopen
