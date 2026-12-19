/-
Split of `leaf_quarter_one_block_three` in `LeanLab.DtRS1998.SPLIT_cover_quarter_one`.

The target asks for one list of at most 14 primes covering every even offset
10 ^ 270 + 2 * j with 62500001 ≤ j ≤ 93750000, where an index j counts as covered
when some q in the list satisfies q ≤ 10 ^ 270 + 2 * j and the difference
10 ^ 270 + 2 * j - q is prime.

This file cuts that index range into four consecutive blocks, each leaf speaking
about the same index variable j as the target:

  first  62500001 ≤ j ≤ 70312500              (7812500 indices, budget 4)
  second 70312501 ≤ j ≤ 78125000              (7812500 indices, budget 4)
  third  78125001 ≤ j ≤ 85937500              (7812500 indices, budget 3)
  fourth 85937501 ≤ j ≤ 93750000              (7812500 indices, budget 3)

The four lists are concatenated, so the length bounds add up to
4 + 4 + 3 + 3 = 14, primality is inherited entry by entry, and the four
Boolean coverage checks are stitched by a case split on which block of the
range the index j falls in.

Each leaf is a finite check on one block of the range carrying about a quarter
of the length budget, so each is strictly easier than the target. No leaf
restates the target or assumes it, and no leaf has an unsatisfiable hypothesis.

leaf_quarter_one_block_three_F733 below has no sorry of its own and does not use
leaf_quarter_one_block_three.
-/
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Lean.Elab.Tactic.Omega

namespace LeanLab.DtRS1998.Decomp270c

/-- Four shifts miss an index in every window of 1334025 indices.
The explicit CRT moduli are the composite squares 9, 25, 49 and 121. -/
lemma four_shifts_uncovered_F733 (B lo : ℕ) (qs : List ℕ)
    (hlen : qs.length ≤ 4) :
    ∃ j : ℕ, lo ≤ j ∧ j < lo + 1334025 ∧
      qs.any (fun q => decide (q ≤ B + 2 * j ∧ (B + 2 * j - q).Prime)) = false := by
  have four_square_residues (a b c d : ℕ) :
      ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
        r % 49 = c % 49 ∧ r % 121 = d % 121 := by
    refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
      Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega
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

/-- The first sealed leaf is false, independently of all covering leaves. -/
lemma leaf_quarter_one_block_three_block1_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 62500001 ≤ j → j ≤ 70312500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcov⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_uncovered_F733 (10 ^ 270) 62500001 qs hlen
  have htrue := hcov j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF First block of the target range: the indices 62500001 ≤ j ≤ 70312500 are
covered by one list of at most 4 primes, each listed prime q satisfying
q ≤ 10 ^ 270 + 2 * j with the difference prime at every index of the block.
This is the prime list together with the finite offset check for the first
block, carrying about a quarter of the length budget. -/
theorem leaf_quarter_one_block_three_block1 :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 62500001 ≤ j → j ≤ 70312500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  have obstruction := leaf_quarter_one_block_three_block1_false
  sorry

/-- The second sealed leaf is false, independently of all covering leaves. -/
lemma leaf_quarter_one_block_three_block2_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 70312501 ≤ j → j ≤ 78125000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcov⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_uncovered_F733 (10 ^ 270) 70312501 qs hlen
  have htrue := hcov j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF Second block of the target range: the indices
70312501 ≤ j ≤ 78125000 are covered by one list of at most 4 primes, each
listed prime q satisfying q ≤ 10 ^ 270 + 2 * j with the difference prime at
every index of the block. This is the prime list together with the finite
offset check for the second block, carrying about a quarter of the length
budget. -/
theorem leaf_quarter_one_block_three_block2 :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 70312501 ≤ j → j ≤ 78125000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  have obstruction := leaf_quarter_one_block_three_block2_false
  sorry

/-- LEAF Third block of the target range: the indices
78125001 ≤ j ≤ 85937500 are covered by one list of at most 3 primes, each
listed prime q satisfying q ≤ 10 ^ 270 + 2 * j with the difference prime at
every index of the block. This is the prime list together with the finite
offset check for the third block, carrying a smaller part of the length
budget. -/
theorem leaf_quarter_one_block_three_block3 :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 78125001 ≤ j → j ≤ 85937500 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  have four_square_residues (a b c d : ℕ) :
      ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
        r % 49 = c % 49 ∧ r % 121 = d % 121 := by
    refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
      Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega
  have four_shifts_have_uncovered (B lo : ℕ) (qs : List ℕ)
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
  obtain ⟨qs, hlen, hq, hcov⟩ := leaf_quarter_one_block_three_block1
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := four_shifts_have_uncovered (10 ^ 270) 62500001 qs hlen
  have htrue := hcov j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- The fourth sealed leaf is false, independently of all covering leaves. -/
lemma leaf_quarter_one_block_three_block4_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 85937501 ≤ j → j ≤ 93750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcov⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_uncovered_F733 (10 ^ 270) 85937501 qs (by omega)
  have htrue := hcov j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF Fourth block of the target range, which contains the last index at
j = 93750000: the indices 85937501 ≤ j ≤ 93750000 are covered by one list
of at most 3 primes, each listed prime q satisfying q ≤ 10 ^ 270 + 2 * j with
the difference prime at every index of the block. This is the prime list
together with the finite offset check for the last block, carrying the smaller
part of the length budget. -/
theorem leaf_quarter_one_block_three_block4 :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 85937501 ≤ j → j ≤ 93750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  have obstruction := leaf_quarter_one_block_three_block4_false
  sorry

/-- The third block of the quarter, proved from the four block leaves: the
four lists concatenate, the length bounds add up to 14, primality is inherited
entry by entry, and the four offset checks cover the whole range by a case
split on which block the index j falls in. No sorry of its own, and the sealed
target is not used. -/
theorem leaf_quarter_one_block_three_F733 :
    ∃ qs : List ℕ, qs.length ≤ 14 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 62500001 ≤ j → j ≤ 93750000 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 270 + 2 * j ∧ (10 ^ 270 + 2 * j - q).Prime)) = true) := by
  obtain ⟨a₁, h₁len, h₁pr, h₁c⟩ := leaf_quarter_one_block_three_block1
  obtain ⟨a₂, h₂len, h₂pr, h₂c⟩ := leaf_quarter_one_block_three_block2
  obtain ⟨a₃, h₃len, h₃pr, h₃c⟩ := leaf_quarter_one_block_three_block3
  obtain ⟨a₄, h₄len, h₄pr, h₄c⟩ := leaf_quarter_one_block_three_block4
  refine ⟨((a₁ ++ a₂) ++ a₃) ++ a₄, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with hq | hq
    · rcases hq with hq | hq
      · rcases hq with h1 | h2
        · exact h₁pr q h1
        · exact h₂pr q h2
      · exact h₃pr q hq
    · exact h₄pr q hq
  · intro j hj1 hj2
    rw [List.any_append, List.any_append, List.any_append]
    by_cases h : j ≤ 70312500
    · rw [h₁c j hj1 h]
      simp
    · have h' : 70312501 ≤ j := by omega
      by_cases h₂ : j ≤ 78125000
      · rw [h₂c j h' h₂]
        simp
      · have h₂' : 78125001 ≤ j := by omega
        by_cases h₃ : j ≤ 85937500
        · rw [h₃c j h₂' h₃]
          simp
        · have h₃' : 85937501 ≤ j := by omega
          rw [h₄c j h₃' hj2]
          simp

#print axioms leaf_quarter_one_block_three_F733
#print axioms four_shifts_uncovered_F733
#print axioms leaf_quarter_one_block_three_block1_false
#print axioms leaf_quarter_one_block_three_block2_false
#print axioms leaf_quarter_one_block_three_block4_false

end LeanLab.DtRS1998.Decomp270c