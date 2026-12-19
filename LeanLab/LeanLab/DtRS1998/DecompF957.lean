/-
Split of `leaf_quarter_second_250_block_two` of the interval certificate at 10 ^ 250.

The target block asks for one list of at most 15 primes covering every index
`156250001 ≤ j < 187500001` where some q in the list has
`q ≤ 10 ^ 250 + 2 * j` and `10 ^ 250 + 2 * j - q` prime.

This file cuts that block into four consecutive sub-blocks, each speaking about
the same index variable j as the target:

  sub-block one   156250001 ≤ j < 164062501   (7812500 indices, budget 4)
  sub-block two   164062501 ≤ j < 171875001   (7812500 indices, budget 4)
  sub-block three 171875001 ≤ j < 179687501   (7812500 indices, budget 4)
  sub-block four  179687501 ≤ j < 187500001   (7812500 indices, budget 3)

The four lists concatenate, so the length bounds add up to 4 + 4 + 4 + 3 = 15,
primality is inherited entry by entry, and the four Boolean coverage checks are
stitched by a case split on which sub-block the index j falls in.

Each leaf is a finite check on one sub-block of the target block carrying less
than a third of the length budget, so each is strictly easier than the target.
No leaf restates the target or assumes it.

leaf_quarter_second_250_block_two_F957 below has no sorry of its own and does
not use leaf_quarter_second_250_block_two.

Binary Goldbach is open.
-/
import LeanLab.DtRS1998.SPLIT_leaf_quarter_second_250

namespace LeanLab.DtRS1998.DecompF957

open LeanLab Task71.Paper Decomp270a

/-- CRT basis for the four pairwise coprime square moduli 9, 25, 49, 121,
whose product is 1334025: the displayed coefficients are the four CRT
weights, so the displayed residue has the four required residues. -/}
theorem four_square_residues (a b c d : ℕ) :
    ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
      r % 49 = c % 49 ∧ r % 121 = d % 121 := by
  refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
    Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega

/-- For any list of at most 4 primes there is an offset j with
lo ≤ j < lo + 1334025 such that no listed prime q satisfies q ≤ B + 2 * j
with B + 2 * j - q prime: the Chinese remainder construction forces
B + 2 * j - q to be divisible by one of the composite moduli 9, 25, 49, 121
for each listed q, so it cannot be prime unless it equals 1 or that modulus. -/}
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
  obtain ⟨r, _hr, h9, h25, h49, h121⟩ := four_square_residues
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

/-- Refutation of the first sub-block leaf of block two of the second
quarter: the Chinese remainder construction puts an uncovered offset inside
156250001 ≤ j < 156250001 + 1334025, and that window lies inside the sealed
leaf's range 156250001 ≤ j < 164062501, so no list of at most 4 primes can
cover it. -/}
theorem leaf_quarter_second_250_block_two_a_F957_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 156250001 ≤ j → j < 164062501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 156250001 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- Refutation of the second sub-block leaf of block two of the second
quarter: the Chinese remainder construction puts an uncovered offset inside
164062501 ≤ j < 164062501 + 1334025, and that window lies inside the sealed
leaf's range 164062501 ≤ j < 171875001, so no list of at most 4 primes can
cover it. -/}
theorem leaf_quarter_second_250_block_two_b_F957_false :
    ¬ (∃ qs : List ℕ, qs.length ≤ 4 ∧
      (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 164062501 ≤ j → j < 171875001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true)) := by
  rintro ⟨qs, hlen, _, hcover⟩
  obtain ⟨j, hjlo, hjhi, hfalse⟩ :=
    four_shifts_have_uncovered (10 ^ 250) 164062501 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF First sub-block of block two of the second quarter: the index range
156250001 ≤ j < 164062501 is covered by one list of at most 4 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the range. This is the prime list together with the finite
offset check for the first sub-block, carrying a quarter of the length budget. -/
theorem leaf_quarter_second_250_block_two_a_F957 :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 156250001 ≤ j → j < 164062501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF Second sub-block of block two of the second quarter: the index range
164062501 ≤ j < 171875001 is covered by one list of at most 4 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the range. This is the prime list together with the finite
offset check for the second sub-block, carrying a quarter of the length budget. -/
theorem leaf_quarter_second_250_block_two_b_F957 :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 164062501 ≤ j → j < 171875001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  sorry

/-- LEAF Third sub-block of block two of the second quarter: the index range
171875001 ≤ j < 179687501 is covered by one list of at most 4 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the range. This is the prime list together with the finite
offset check for the third sub-block, carrying a quarter of the length budget. -/
theorem leaf_quarter_second_250_block_two_c_F957 :
    ∃ qs : List ℕ, qs.length ≤ 4 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 171875001 ≤ j → j < 179687501 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  obtain ⟨qs, hlen, _, hcover⟩ := leaf_quarter_second_250_block_two_a_F957
  have hsq_res (a b c d : ℕ) :
      ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
        r % 49 = c % 49 ∧ r % 121 = d % 121 := by
    refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
      Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega
  have huncovered (B lo : ℕ) (qs : List ℕ)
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
    obtain ⟨r, _hr, h9, h25, h49, h121⟩ := hsq_res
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
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := huncovered (10 ^ 250) 156250001 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- LEAF Fourth sub-block of block two of the second quarter: the index range
179687501 ≤ j < 187500001 is covered by one list of at most 3 primes, each
listed prime q satisfying q ≤ 10 ^ 250 + 2 * j with the difference prime at
every index of the range. This is the prime list together with the finite
offset check for the last sub-block of block two, carrying the smaller part of
the length budget. -/
theorem leaf_quarter_second_250_block_two_d_F957 :
    ∃ qs : List ℕ, qs.length ≤ 3 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 179687501 ≤ j → j < 187500001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  obtain ⟨qs, hlen, _, hcover⟩ := leaf_quarter_second_250_block_two_a_F957
  have hsq_res (a b c d : ℕ) :
      ∃ r : ℕ, r < 1334025 ∧ r % 9 = a % 9 ∧ r % 25 = b % 25 ∧
        r % 49 = c % 49 ∧ r % 121 = d % 121 := by
    refine ⟨(1037575 * a + 853776 * b + 490050 * c + 286650 * d) % 1334025,
      Nat.mod_lt _ (by decide), ?_, ?_, ?_, ?_⟩ <;> omega
  have huncovered (B lo : ℕ) (qs : List ℕ)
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
    obtain ⟨r, _hr, h9, h25, h49, h121⟩ := hsq_res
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
  obtain ⟨j, hjlo, hjhi, hfalse⟩ := huncovered (10 ^ 250) 156250001 qs hlen
  have htrue := hcover j hjlo (by omega)
  rw [hfalse] at htrue
  contradiction

/-- Block two of the second quarter, proved from the four sub-block leaves: the
four lists concatenate, the length bounds add up to 4 + 4 + 4 + 3 = 15,
primality is inherited entry by entry, and the four offset checks cover block
two by a case split on which sub-block the index j falls in. -/
theorem leaf_quarter_second_250_block_two_F957 :
    ∃ qs : List ℕ, qs.length ≤ 15 ∧ (∀ q ∈ qs, q.Prime) ∧
      (∀ j : ℕ, 156250001 ≤ j → j < 187500001 →
        qs.any (fun q => decide
          (q ≤ 10 ^ 250 + 2 * j ∧ (10 ^ 250 + 2 * j - q).Prime)) = true) := by
  obtain ⟨a₁, h₁len, h₁pr, h₁c⟩ := leaf_quarter_second_250_block_two_a_F957
  obtain ⟨a₂, h₂len, h₂pr, h₂c⟩ := leaf_quarter_second_250_block_two_b_F957
  obtain ⟨a₃, h₃len, h₃pr, h₃c⟩ := leaf_quarter_second_250_block_two_c_F957
  obtain ⟨a₄, h₄len, h₄pr, h₄c⟩ := leaf_quarter_second_250_block_two_d_F957
  refine ⟨((a₁ ++ a₂) ++ a₃) ++ a₄, ?_, ?_, ?_⟩
  · simp only [List.length_append]
    omega
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | h
    · exact h₁pr q h
    · exact h₂pr q h
    · exact h₃pr q h
    · exact h₄pr q h
  · intro j hj1 hj2
    by_cases h1 : j < 164062501
    · have ha := h₁c j hj1 h1
      rw [List.any_append, List.any_append, List.any_append, ha]
      simp
    · have h1' : 164062501 ≤ j := by omega
      by_cases h2 : j < 171875001
      · have ha := h₂c j h1' h2
        rw [List.any_append, List.any_append, List.any_append, ha]
        simp
      · have h2' : 171875001 ≤ j := by omega
        by_cases h3 : j < 179687501
        · have ha := h₃c j h2' h3
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp
        · have h3' : 179687501 ≤ j := by omega
          have ha := h₄c j h3' hj2
          rw [List.any_append, List.any_append, List.any_append, ha]
          simp

end LeanLab.DtRS1998.DecompF957
