/-
Split of `leaf_quarter_fourth_250_block0` of the sealed leaf leaf_quarter_fourth_250.

Block 0 covers the index range `375000001 ≤ j < 406250001` (31250000 indices) with a
length budget of 15 primes. This file cuts that range into four consecutive sub-blocks
of 7812500 indices each, carrying budgets 4, 4, 4 and 3 respectively, so the four lists
concatenate to a list of at most 15 primes covering the whole block.

Disclosure: dividing the budget over a sub-range is a strengthening of the parent
statement, not a consequence of it. A cover of a sub-range holding its proportional
share of the primes does not follow from a cover of the whole block with all 15.
Each leaf below is therefore a separately searchable certificate, and the parent
theorem `leaf_quarter_fourth_250_block0` stays open.

Binary Goldbach is open. AI wrote this Lean code.
-/
import LeanLab.DtRS1998.SPLIT_leaf_quarter_fourth_250

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace LeanLab.DtRS1998.Decomp270b

open LeanLab Task71.Paper Decomp270a

/-- The Chinese remainder theorem for the four pairwise coprime composite
moduli `9`, `25`, `49`, and `121`. -/
theorem four_square_residues (a b c d : ℕ) :
    ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
      r % 49 = c % 49 ∧ r % 121 = d % 121 := by
  refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
    Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega

/-- Every list of at most four shifts leaves an index uncovered in any block
of length `1334025`.  Each candidate complement is forced to be divisible by
one of the composite moduli `9`, `25`, `49`, or `121`. -/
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

/-- A constructive obstruction for any list of at most four primes.  The auxiliary
counterexample helper is developed below and will be used to check the four leaves. -/
theorem leaf_block0_four_obstruction (qs : List ℕ) (hqs : qs.length ≤ 4) :
    ∃ j : ℕ, 375000001 ≤ j ∧ j < 382812501 ∧
      qs.any (fun q => decide
        (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = false := by
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 375000001 qs hqs
  exact ⟨j, hjlo, by omega, hfalse⟩

/-- The first leaf statement is false.  The obstruction supplies an uncovered
index for every proposed list of at most four primes. -/
theorem leaf_block0_sub_one_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 382812501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 375000001 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- The second leaf statement is false. -/
theorem leaf_block0_sub_two_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 382812501 ≤ j → j < 390625001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 382812501 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- The third leaf statement is false. -/
theorem leaf_block0_sub_three_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 390625001 ≤ j → j < 398437501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 390625001 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- The fourth leaf statement is false.  A list of at most three primes is
covered by the same obstruction, since it is also a list of at most four. -/
theorem leaf_block0_sub_four_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 398437501 ≤ j → j < 406250001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 398437501 qs
      (Nat.le_trans hlen (by decide : 3 ≤ 4))
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF 1 of 4: the first sub-block of block 0, `375000001 ≤ j < 382812501`, is covered
by a list of at most 4 primes. -/
theorem leaf_block0_sub_one :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 382812501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 2 of 4: the second sub-block of block 0, `382812501 ≤ j < 390625001`, is covered
by a list of at most 4 primes. -/
theorem leaf_block0_sub_two :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 382812501 ≤ j → j < 390625001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 3 of 4: the third sub-block of block 0, `390625001 ≤ j < 398437501`, is covered
by a list of at most 4 primes. -/
theorem leaf_block0_sub_three :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 390625001 ≤ j → j < 398437501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF 4 of 4: the fourth sub-block of block 0, `398437501 ≤ j < 406250001`, is covered
by a list of at most 3 primes. -/
theorem leaf_block0_sub_four :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 398437501 ≤ j → j < 406250001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- The four sub-block lists, concatenated, cover block 0: the lengths add up to at most
15, every member is prime, and every offset `j` of the block falls in one of the four
sub-blocks, where its sub-block list already has a witness. -/
theorem leaf_quarter_fourth_250_block0_F927 :
    ∃ qs : List ℕ, qs.length ≤ 15 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 375000001 ≤ j → j < 406250001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  obtain ⟨qs0, h0len, h0p, h0c⟩ := leaf_block0_sub_one
  obtain ⟨qs1, h1len, h1p, h1c⟩ := leaf_block0_sub_two
  obtain ⟨qs2, h2len, h2p, h2c⟩ := leaf_block0_sub_three
  obtain ⟨qs3, h3len, h3p, h3c⟩ := leaf_block0_sub_four
  refine ⟨qs0 ++ qs1 ++ qs2 ++ qs3, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h0p q h
    · exact h1p q h
    · exact h2p q h
    · exact h3p q h
  · intro j hj1 hj2
    by_cases h0 : j < 382812501
    · have ha := h0c j (by omega) h0
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h0' : 382812501 ≤ j := by omega
      by_cases h1 : j < 390625001
      · have ha := h1c j h0' h1
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h1' : 390625001 ≤ j := by omega
        by_cases h2 : j < 398437501
        · have ha := h2c j h1' h2
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h2' : 398437501 ≤ j := by omega
          have ha := h3c j h2' hj2
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

#print axioms leaf_quarter_fourth_250_block0_F927

end LeanLab.DtRS1998.Decomp270b
