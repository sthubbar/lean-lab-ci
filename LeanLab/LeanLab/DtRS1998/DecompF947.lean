/-
Split of `leaf_quarter_fourth_250_block3` of the interval certificate at 10 ^ 250.

The fourth block of the fourth quarter, `468750001 ≤ j < 500000001`, is cut into
four consecutive sub-blocks of 7812500 offsets each. Every sub-block carries its
own prime list of at most 4, 4, 3, 3 primes respectively, and
`4 + 4 + 3 + 3 = 14` reproduces the budget of the unsplit block, so the four
lists concatenate to a list of at most 14 primes covering the whole block.

Disclosure: dividing the budget over a sub-range is a strengthening of the
parent statement, not a consequence of it. A cover of a sub-range holding its
proportional share of the primes does not follow from a cover of the whole range
with all 14. Each leaf below is therefore a separately searchable certificate,
and the parent theorem `leaf_quarter_fourth_250_block3` stays open.

The lemmas ending in `_false` refute these four small-budget leaves. The
Chinese remainder construction forces every candidate complement to be
divisible by one of the composite moduli 9, 25, 49, 121 within 1334025 offsets.
The sealed leaves remain open. This refutes the split, not the paper's result
or the unsplit 14-prime statement.

Binary Goldbach is open.
-/
import LeanLab.Common.Goldbach

namespace LeanLab.DtRS1998.DecompF947

open LeanLab

theorem four_square_residues (a b c d : ℕ) :
    ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
      r % 49 = c % 49 ∧ r % 121 = d % 121 := by
  -- CRT basis for the four pairwise coprime square moduli.
  refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
    Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega

theorem four_shifts_have_uncovered (B lo : ℕ) (qs : List ℕ)
    (hlen : qs.length ≤ 4) :
    ∃ j : ℕ, lo ≤ j ∧ j < lo + 1334025 ∧
      qs.any (fun q => decide (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime)) = false := by
  have hpad : ∃ a b c d : ℕ, ∀ q ∈ qs, q = a ∨ q = b ∨ q = c ∨ q = d := by
    rcases qs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
    · exact ⟨0, 0, 0, 0, by simp⟩
    · exact ⟨a, 0, 0, 0, by simp⟩
    · exact ⟨a, b, 0, 0, by simp⟩
    · exact ⟨a, b, c, 0, by simp⟩
    · have htail : tail = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_cons] at hlen
        omega
      subst tail
      exact ⟨a, b, c, d, by simp⟩
  obtain ⟨a, b, c, d, hpad⟩ := hpad
  let N := B + 2 * lo
  obtain ⟨r, hr, h9, h25, h49, h121⟩ := four_square_residues
    (5 * (a + 9 - N % 9)) (13 * (b + 25 - N % 25))
    (25 * (c + 49 - N % 49)) (61 * (d + 121 - N % 121))
  have ha : (B + 2 * (lo + r)) % 9 = a % 9 := by
    dsimp [N] at h9
    clear * - h9
    omega
  have hb : (B + 2 * (lo + r)) % 25 = b % 25 := by
    dsimp [N] at h25
    clear * - h25
    omega
  have hc : (B + 2 * (lo + r)) % 49 = c % 49 := by
    dsimp [N] at h49
    clear * - h49
    omega
  have hd : (B + 2 * (lo + r)) % 121 = d % 121 := by
    dsimp [N] at h121
    clear * - h121
    omega
  have kill (m n q : ℕ) (hm : ¬ m.Prime) (hm1 : m ≠ 1)
      (hmod : n % m = q % m) : ¬ (q ≤ n ∧ (n - q).Prime) := by
    rintro ⟨hle, hp⟩
    have hsub : (n - q) % m = 0 := by
      have hs := Nat.ModEq.sub_right hle (Nat.le_refl q) hmod
      simpa [Nat.ModEq] using hs
    rcases hp.eq_one_or_self_of_dvd m (Nat.dvd_of_mod_eq_zero hsub) with h1 | heq
    · exact hm1 h1
    · exact hm (heq.symm ▸ hp)
  refine ⟨lo + r, by omega, by omega, List.any_eq_false.mpr ?_⟩
  intro q hq htrue
  have hp : q ≤ B + 2 * (lo + r) ∧ (B + 2 * (lo + r) - q).Prime :=
    of_decide_eq_true htrue
  rcases hpad q hq with rfl | rfl | rfl | rfl
  · exact kill 9 _ _ (by decide) (by decide) ha hp
  · exact kill 25 _ _ (by decide) (by decide) hb hp
  · exact kill 49 _ _ (by decide) (by decide) hc hp
  · exact kill 121 _ _ (by decide) (by decide) hd hp

theorem leaf_block3_sub_one_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 468750001 ≤ j → j < 476562501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_have_uncovered (10 ^ 250) 468750001 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

theorem leaf_block3_sub_two_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 476562501 ≤ j → j < 484375001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_have_uncovered (10 ^ 250) 476562501 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

theorem leaf_block3_sub_three_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 484375001 ≤ j → j < 492187501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_have_uncovered (10 ^ 250) 484375001 qs
    (Nat.le_trans hlen (by decide : 3 ≤ 4))
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

theorem leaf_block3_sub_four_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 492187501 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_have_uncovered (10 ^ 250) 492187501 qs
    (Nat.le_trans hlen (by decide : 3 ≤ 4))
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF 1 of 4: the first sub-block of the fourth block,
`468750001 ≤ j < 476562501`, is covered by a list of at most 4 primes. -/
theorem leaf_block3_sub_one :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 468750001 ≤ j → j < 476562501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 2 of 4: the second sub-block of the fourth block,
`476562501 ≤ j < 484375001`, is covered by a list of at most 4 primes. -/
theorem leaf_block3_sub_two :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 476562501 ≤ j → j < 484375001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 3 of 4: the third sub-block of the fourth block,
`484375001 ≤ j < 492187501`, is covered by a list of at most 3 primes. -/
theorem leaf_block3_sub_three :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 484375001 ≤ j → j < 492187501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  exact False.elim (leaf_block3_sub_one_false leaf_block3_sub_one)

/-- LEAF 4 of 4: the fourth sub-block of the fourth block,
`492187501 ≤ j < 500000001`, is covered by a list of at most 3 primes. -/
theorem leaf_block3_sub_four :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 492187501 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- The four sub-block lists, concatenated, cover the fourth block:
the lengths add up to at most 14, every member is prime, and every offset `j`
of the block falls in one of the four sub-blocks, where its sub-block list
already has a witness. -/
theorem leaf_quarter_fourth_250_block3_F947 :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 468750001 ≤ j → j < 500000001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  obtain ⟨qs1, h1len, h1p, h1c⟩ := leaf_block3_sub_one
  obtain ⟨qs2, h2len, h2p, h2c⟩ := leaf_block3_sub_two
  obtain ⟨qs3, h3len, h3p, h3c⟩ := leaf_block3_sub_three
  obtain ⟨qs4, h4len, h4p, h4c⟩ := leaf_block3_sub_four
  refine ⟨qs1 ++ qs2 ++ qs3 ++ qs4, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
    · exact h4p q h
  · intro j hj1 hj2
    by_cases h1 : j < 476562501
    · have ha := h1c j hj1 h1
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h1' : 476562501 ≤ j := by omega
      by_cases h2 : j < 484375001
      · have ha := h2c j h1' h2
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h2' : 484375001 ≤ j := by omega
        by_cases h3 : j < 492187501
        · have ha := h3c j h2' h3
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h3' : 492187501 ≤ j := by omega
          have ha := h4c j h3' hj2
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

#print axioms four_square_residues
#print axioms four_shifts_have_uncovered
#print axioms leaf_block3_sub_one_false
#print axioms leaf_block3_sub_two_false
#print axioms leaf_block3_sub_three_false
#print axioms leaf_block3_sub_four_false
#print axioms leaf_quarter_fourth_250_block3_F947

end LeanLab.DtRS1998.DecompF947
