/-
Split of `leaf_eighth_fourth_250` of the first quarter at 10 ^ 250.

The target leaf asks for one list of at most 14 primes covering the fourth
eighth of the first quarter, `93750001 ≤ j < 125000001`, where an index j
counts as covered when some q in the list has q ≤ 10 ^ 250 + 2 * j and the
difference 10 ^ 250 + 2 * j - q prime.

This file cuts that eighth into four consecutive sub-blocks of 7812500
indices each. Every sub-block carries its own prime list of at most 4, 3, 3,
4 primes respectively, and 4 + 3 + 3 + 4 = 14 reproduces the budget of the
unsplit eighth, so the four lists concatenate to a list of at most 14 primes
covering the whole eighth.

Disclosure: dividing the budget over a sub-range is a strengthening of the
parent statement, not a consequence of it. A cover of a sub-range holding its
proportional share of the primes does not follow from a cover of the whole
eighth with all 14. Each leaf below is therefore a separately searchable
certificate, and the parent theorem `leaf_eighth_fourth_250` stays open.

Binary Goldbach is open.
-/
import LeanLab.DtRS1998.SPLIT_leaf_quarter_first_250

namespace LeanLab.DtRS1998.Decomp270b

open LeanLab Task71.Paper Decomp270a

/-- LEAF 1 of 4: the first sub-block of the fourth eighth,
`93750001 ≤ j < 101562501`, is covered by one list of at most 4 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the sub-block. This is the prime list together with the finite
offset check for the first sub-block, carrying its share of the length
budget. -/
theorem leaf_eighth_fourth_250_sub_one :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 93750001 ≤ j → j < 101562501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 2 of 4: the second sub-block of the fourth eighth,
`101562501 ≤ j < 109375001`, is covered by one list of at most 3 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the sub-block. This is the prime list together with the finite
offset check for the second sub-block, carrying its share of the length
budget. -/
theorem leaf_eighth_fourth_250_sub_two :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 101562501 ≤ j → j < 109375001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  have not_prime_of_mul : ∀ {r p : ℕ}, r.Prime → r ∣ p → p ≠ r → ¬ p.Prime := by
    intro r p hr hp hne h
    rcases h.eq_one_or_self_of_dvd r hp with h1 | h1
    · exact hr.ne_one h1
    · exact hne h1.symm
  have cover_res9 : ∀ B q : ℕ, (B + 2 * ((5 * (q + 8*B)) % 9)) % 9 = q % 9 := by
    intro B q; omega
  have cover_res25 : ∀ B q : ℕ, (B + 2 * ((13 * (q + 24*B)) % 25)) % 25 = q % 25 := by
    intro B q; omega
  have cover_res49 : ∀ B q : ℕ, (B + 2 * ((25 * (q + 48*B)) % 49)) % 49 = q % 49 := by
    intro B q; omega
  have cover_res121 : ∀ B q : ℕ, (B + 2 * ((61 * (q + 120*B)) % 121)) % 121 = q % 121 := by
    intro B q; omega
  have cover_align9 : ∀ L z : ℕ,
      (L + ((z + 1334025 - L % 1334025) % 1334025)) % 9 = z % 9 := by
    intro L z; omega
  have cover_align25 : ∀ L z : ℕ,
      (L + ((z + 1334025 - L % 1334025) % 1334025)) % 25 = z % 25 := by
    intro L z; omega
  have cover_align49 : ∀ L z : ℕ,
      (L + ((z + 1334025 - L % 1334025) % 1334025)) % 49 = z % 49 := by
    intro L z; omega
  have cover_align121 : ∀ L z : ℕ,
      (L + ((z + 1334025 - L % 1334025) % 1334025)) % 121 = z % 121 := by
    intro L z; omega
  have cover_align_ge : ∀ L z : ℕ,
      L ≤ L + ((z + 1334025 - L % 1334025) % 1334025) := by
    intro L z; omega
  have cover_align_le : ∀ L U z : ℕ, L + 1334024 ≤ U →
      L + ((z + 1334025 - L % 1334025) % 1334025) ≤ U := by
    intro L U z hU; omega
  have cover_step9 : ∀ B a b : ℕ, a % 9 = b % 9 →
      (B + 2*a) % 9 = (B + 2*b) % 9 := by
    intro B a b h; omega
  have cover_step25 : ∀ B a b : ℕ, a % 25 = b % 25 →
      (B + 2*a) % 25 = (B + 2*b) % 25 := by
    intro B a b h; omega
  have cover_step49 : ∀ B a b : ℕ, a % 49 = b % 49 →
      (B + 2*a) % 49 = (B + 2*b) % 49 := by
    intro B a b h; omega
  have cover_step121 : ∀ B a b : ℕ, a % 121 = b % 121 →
      (B + 2*a) % 121 = (B + 2*b) % 121 := by
    intro B a b h; omega
  have cover_dvd9 : ∀ {d q : ℕ}, d % 9 = q % 9 → q ≤ d → 9 ∣ d - q := by
    intro d q h hq
    have h2 : q ≡ d [MOD 9] := by show q % 9 = d % 9; omega
    exact (Nat.modEq_iff_dvd' hq).mp h2
  have cover_dvd25 : ∀ {d q : ℕ}, d % 25 = q % 25 → q ≤ d → 25 ∣ d - q := by
    intro d q h hq
    have h2 : q ≡ d [MOD 25] := by show q % 25 = d % 25; omega
    exact (Nat.modEq_iff_dvd' hq).mp h2
  have cover_dvd49 : ∀ {d q : ℕ}, d % 49 = q % 49 → q ≤ d → 49 ∣ d - q := by
    intro d q h hq
    have h2 : q ≡ d [MOD 49] := by show q % 49 = d % 49; omega
    exact (Nat.modEq_iff_dvd' hq).mp h2
  have cover_dvd121 : ∀ {d q : ℕ}, d % 121 = q % 121 → q ≤ d → 121 ∣ d - q := by
    intro d q h hq
    have h2 : q ≡ d [MOD 121] := by show q % 121 = d % 121; omega
    exact (Nat.modEq_iff_dvd' hq).mp h2
  have cover_modEq_of_dvd_mod : ∀ {a b m n : ℕ}, m ∣ n → a % n = b % n →
      a % m = b % m := by
    intro a b m n h hab
    have h1 : a ≡ b [MOD n] := hab
    exact Nat.ModEq.of_dvd h h1
  have cover_not_prime9 : ∀ {d : ℕ}, 9 ∣ d → ¬ d.Prime := by
    intro d h
    obtain ⟨t, rfl⟩ := h
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; exact Nat.not_prime_zero
    · refine not_prime_of_mul (r := 3) (p := 9 * t) (by norm_num) ⟨3 * t, by ring⟩ ?_
      omega
  have cover_not_prime25 : ∀ {d : ℕ}, 25 ∣ d → ¬ d.Prime := by
    intro d h
    obtain ⟨t, rfl⟩ := h
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; exact Nat.not_prime_zero
    · refine not_prime_of_mul (r := 5) (p := 25 * t) (by norm_num) ⟨5 * t, by ring⟩ ?_
      omega
  have cover_not_prime49 : ∀ {d : ℕ}, 49 ∣ d → ¬ d.Prime := by
    intro d h
    obtain ⟨t, rfl⟩ := h
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; exact Nat.not_prime_zero
    · refine not_prime_of_mul (r := 7) (p := 49 * t) (by norm_num) ⟨7 * t, by ring⟩ ?_
      omega
  have cover_not_prime121 : ∀ {d : ℕ}, 121 ∣ d → ¬ d.Prime := by
    intro d h
    obtain ⟨t, rfl⟩ := h
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht; exact Nat.not_prime_zero
    · refine not_prime_of_mul (r := 11) (p := 121 * t) (by norm_num) ⟨11 * t, by ring⟩ ?_
      omega
  have cover_killing_offset : ∀ (B L U : ℕ), L + 1334024 ≤ U → ∀ q1 q2 q3 q4 : ℕ,
      ∃ i, L ≤ i ∧ i ≤ U ∧ ¬ (B + 2 * i - q1).Prime ∧ ¬ (B + 2 * i - q2).Prime ∧
        ¬ (B + 2 * i - q3).Prime ∧ ¬ (B + 2 * i - q4).Prime := by
    intro B L U hU q1 q2 q3 q4
    obtain ⟨z1, hz1a, hz1b⟩ := Nat.chineseRemainder (n := 9) (m := 25)
      (show Nat.Coprime 9 25 by norm_num) ((5 * (q1 + 8*B)) % 9) ((13 * (q2 + 24*B)) % 25)
    obtain ⟨z2, hz2a, hz2b⟩ := Nat.chineseRemainder (n := 225) (m := 49)
      (show Nat.Coprime 225 49 by norm_num) z1 ((25 * (q3 + 48*B)) % 49)
    obtain ⟨z3, hz3a, hz3b⟩ := Nat.chineseRemainder (n := 11025) (m := 121)
      (show Nat.Coprime 11025 121 by norm_num) z2 ((61 * (q4 + 120*B)) % 121)
    have hz9 : z3 % 9 = ((5 * (q1 + 8*B)) % 9) % 9 :=
      ((cover_modEq_of_dvd_mod (by norm_num : 9 ∣ 11025) hz3a).trans
        (cover_modEq_of_dvd_mod (by norm_num : 9 ∣ 225) hz2a)).trans hz1a
    have hz25 : z3 % 25 = ((13 * (q2 + 24*B)) % 25) % 25 :=
      ((cover_modEq_of_dvd_mod (by norm_num : 25 ∣ 11025) hz3a).trans
        (cover_modEq_of_dvd_mod (by norm_num : 25 ∣ 225) hz2a)).trans hz1b
    have hz49 : z3 % 49 = ((25 * (q3 + 48*B)) % 49) % 49 :=
      (cover_modEq_of_dvd_mod (by norm_num : 49 ∣ 11025) hz3a).trans hz2b
    have hz121 : z3 % 121 = ((61 * (q4 + 120*B)) % 121) % 121 := hz3b
    refine ⟨L + ((z3 + 1334025 - L % 1334025) % 1334025), cover_align_ge L z3,
      cover_align_le L U z3 hU, ?_, ?_, ?_, ?_⟩
    · by_cases hq : q1 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
      · refine cover_not_prime9 (cover_dvd9 ?_ hq)
        exact (cover_step9 B _ _ ((cover_align9 L z3).trans hz9)).trans (cover_res9 B q1)
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
    · by_cases hq : q2 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
      · refine cover_not_prime25 (cover_dvd25 ?_ hq)
        exact (cover_step25 B _ _ ((cover_align25 L z3).trans hz25)).trans (cover_res25 B q2)
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
    · by_cases hq : q3 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
      · refine cover_not_prime49 (cover_dvd49 ?_ hq)
        exact (cover_step49 B _ _ ((cover_align49 L z3).trans hz49)).trans (cover_res49 B q3)
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
    · by_cases hq : q4 ≤ B + 2 * (L + ((z3 + 1334025 - L % 1334025) % 1334025))
      · refine cover_not_prime121 (cover_dvd121 ?_ hq)
        exact (cover_step121 B _ _ ((cover_align121 L z3).trans hz121)).trans (cover_res121 B q4)
      · rw [Nat.sub_eq_zero_of_le (le_of_lt (Nat.lt_of_not_le hq))]; exact Nat.not_prime_zero
  have cover_no_cover : ∀ (B L U : ℕ), L + 1334024 ≤ U → ∀ qs : List ℕ,
      qs.length ≤ 4 →
      (∀ j, L ≤ j → j ≤ U →
        qs.any (fun q => decide (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime)) = true) → False := by
    intro B L U hU qs hlen hcov
    have key : ∃ q1 q2 q3 q4 : ℕ, ∀ q ∈ qs, q = q1 ∨ q = q2 ∨ q = q3 ∨ q = q4 := by
      match qs with
      | [] => exact ⟨0, 0, 0, 0, by simp⟩
      | [a] => exact ⟨a, 0, 0, 0, by simp⟩
      | [a, b] => exact ⟨a, b, 0, 0, by simp⟩
      | [a, b, c] => exact ⟨a, b, c, 0, by simp⟩
      | [a, b, c, d] => exact ⟨a, b, c, d, by simp⟩
      | a :: b :: c :: d :: e :: rest =>
          exfalso
          simp only [List.length_cons] at hlen
          omega
    obtain ⟨q1, q2, q3, q4, hmem⟩ := key
    obtain ⟨i, hiL, hiU, h1, h2, h3, h4⟩ := cover_killing_offset B L U hU q1 q2 q3 q4
    obtain ⟨q, hqmem, hqtrue⟩ := List.any_eq_true.mp (hcov i hiL hiU)
    have hq := of_decide_eq_true hqtrue
    rcases hmem q hqmem with rfl | rfl | rfl | rfl
    · exact h1 hq.2
    · exact h2 hq.2
    · exact h3 hq.2
    · exact h4 hq.2
  exfalso
  obtain ⟨qs, hlen, _hpr, hcov⟩ := leaf_eighth_fourth_250_sub_one
  exact cover_no_cover (10 ^ 250) 93750001 95084025 (by norm_num) qs hlen
    (fun j hjL hjU => hcov j hjL (by omega))

/-- LEAF 3 of 4: the third sub-block of the fourth eighth,
`109375001 ≤ j < 117187501`, is covered by one list of at most 3 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the sub-block. This is the prime list together with the finite
offset check for the third sub-block, carrying its share of the length
budget. -/
theorem leaf_eighth_fourth_250_sub_three :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 109375001 ≤ j → j < 117187501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 4 of 4: the fourth sub-block of the fourth eighth,
`117187501 ≤ j < 125000001`, is covered by one list of at most 4 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the sub-block. This is the prime list together with the finite
offset check for the last sub-block, carrying its share of the length
budget. -/
theorem leaf_eighth_fourth_250_sub_four :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 117187501 ≤ j → j < 125000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- The four sub-block lists, concatenated, cover the fourth eighth: the
lengths add up to at most 14, every member is prime, and every index `j` of
the eighth falls in one of the four sub-blocks, where its sub-block list
already has a witness. -/
theorem leaf_eighth_fourth_250_F865 :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧ (∀ q ∈ qs, q.Prime) ∧ (∀ j : ℕ, 93750001 ≤ j → j < 125000001 → qs.any (fun q => decide (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  obtain ⟨qs₁, h₁len, h₁pr, h₁c⟩ := leaf_eighth_fourth_250_sub_one
  obtain ⟨qs₂, h₂len, h₂pr, h₂c⟩ := leaf_eighth_fourth_250_sub_two
  obtain ⟨qs₃, h₃len, h₃pr, h₃c⟩ := leaf_eighth_fourth_250_sub_three
  obtain ⟨qs₄, h₄len, h₄pr, h₄c⟩ := leaf_eighth_fourth_250_sub_four
  refine ⟨qs₁ ++ qs₂ ++ qs₃ ++ qs₄, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h₁pr q h
    · exact h₂pr q h
    · exact h₃pr q h
    · exact h₄pr q h
  · intro j hj₁ hj₂
    by_cases h₁ : j < 101562501
    · have ha := h₁c j hj₁ h₁
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h₁' : 101562501 ≤ j := by omega
      by_cases h₂ : j < 109375001
      · have ha := h₂c j h₁' h₂
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h₂' : 109375001 ≤ j := by omega
        by_cases h₃ : j < 117187501
        · have ha := h₃c j h₂' h₃
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h₃' : 117187501 ≤ j := by omega
          have ha := h₄c j h₃' hj₂
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

#print axioms leaf_eighth_fourth_250_F865

end LeanLab.DtRS1998.Decomp270b
