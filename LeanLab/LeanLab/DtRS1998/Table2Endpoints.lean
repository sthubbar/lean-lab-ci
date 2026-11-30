/-
Table 2 interval endpoints, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Theorem 2 page 206,
Section 5.2 page 212 and Table 2 page 214.

Page 212 describes an array of 7812500 words of 64 bits, the even numbers
B to B + 10 ^ 9 - 2, while Theorem 2 prints the closed interval. This file
settles the two ends of each interval for the RECONSTRUCTED lists of
Table2Lists.lean: the left end B and the right end B + 10 ^ 9 are each a list
entry plus a small prime. Both results are CONDITIONAL ON primality of the
list entries, the hypothesis `hp`, which is the content of the leaves
Table2ListLeaves.rowNNN_primes. No sorry in this file.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Lists

namespace LeanLab.DtRS1998.Table2Endpoints

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Lists

/-- P0037 Section 4.2 page 210 at the first step of the search, with Table 2
page 214 column B - q1: the left end B of each interval is q1 plus the prime
B - q1. CONDITIONAL ON `hp`, primality of the reconstructed list entries. -/
theorem left_end_goldbach (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30)
    (hp : ∀ q ∈ qs i, q.Prime) : IsGoldbachSum (10 ^ (10 * i)) := by
  interval_cases i
  · have hmem : ((10 : ℤ) ^ (10 * 20) + (-97283)).toNat ∈ qs 20 :=
      List.mem_map.mpr ⟨-97283, by decide +kernel, rfl⟩
    exact ⟨_, 97283, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 21) + (-243203)).toNat ∈ qs 21 :=
      List.mem_map.mpr ⟨-243203, by decide +kernel, rfl⟩
    exact ⟨_, 243203, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 22) + (-177539)).toNat ∈ qs 22 :=
      List.mem_map.mpr ⟨-177539, by decide +kernel, rfl⟩
    exact ⟨_, 177539, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 23) + (-112643)).toNat ∈ qs 23 :=
      List.mem_map.mpr ⟨-112643, by decide +kernel, rfl⟩
    exact ⟨_, 112643, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 24) + (-191747)).toNat ∈ qs 24 :=
      List.mem_map.mpr ⟨-191747, by decide +kernel, rfl⟩
    exact ⟨_, 191747, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 25) + (-701699)).toNat ∈ qs 25 :=
      List.mem_map.mpr ⟨-701699, by decide +kernel, rfl⟩
    exact ⟨_, 701699, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 26) + (-174467)).toNat ∈ qs 26 :=
      List.mem_map.mpr ⟨-174467, by decide +kernel, rfl⟩
    exact ⟨_, 174467, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 27) + (-112643)).toNat ∈ qs 27 :=
      List.mem_map.mpr ⟨-112643, by decide +kernel, rfl⟩
    exact ⟨_, 112643, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 28) + (-32003)).toNat ∈ qs 28 :=
      List.mem_map.mpr ⟨-32003, by decide +kernel, rfl⟩
    exact ⟨_, 32003, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 29) + (-115331)).toNat ∈ qs 29 :=
      List.mem_map.mpr ⟨-115331, by decide +kernel, rfl⟩
    exact ⟨_, 115331, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 30) + (-32771)).toNat ∈ qs 30 :=
      List.mem_map.mpr ⟨-32771, by decide +kernel, rfl⟩
    exact ⟨_, 32771, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩

/-- P0037 Theorem 2 page 206 prints the closed interval, and page 212 an array
that stops at B + 10 ^ 9 - 2. For the reconstructed lists the right end
B + 10 ^ 9 is a list entry plus a prime below 10 ^ 9 + 3 in every row.
CONDITIONAL ON `hp`, primality of the reconstructed list entries. -/
theorem right_end_goldbach (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30)
    (hp : ∀ q ∈ qs i, q.Prime) : IsGoldbachSum (10 ^ (10 * i) + 10 ^ 9) := by
  interval_cases i
  · have hmem : ((10 : ℤ) ^ (10 * 20) + (5919357)).toNat ∈ qs 20 :=
      List.mem_map.mpr ⟨5919357, by decide +kernel, rfl⟩
    exact ⟨_, 994080643, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 21) + (2777469)).toNat ∈ qs 21 :=
      List.mem_map.mpr ⟨2777469, by decide +kernel, rfl⟩
    exact ⟨_, 997222531, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 22) + (206973)).toNat ∈ qs 22 :=
      List.mem_map.mpr ⟨206973, by decide +kernel, rfl⟩
    exact ⟨_, 999793027, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 23) + (1188861)).toNat ∈ qs 23 :=
      List.mem_map.mpr ⟨1188861, by decide +kernel, rfl⟩
    exact ⟨_, 998811139, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 24) + (380157)).toNat ∈ qs 24 :=
      List.mem_map.mpr ⟨380157, by decide +kernel, rfl⟩
    exact ⟨_, 999619843, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 25) + (233853)).toNat ∈ qs 25 :=
      List.mem_map.mpr ⟨233853, by decide +kernel, rfl⟩
    exact ⟨_, 999766147, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 26) + (2100477)).toNat ∈ qs 26 :=
      List.mem_map.mpr ⟨2100477, by decide +kernel, rfl⟩
    exact ⟨_, 997899523, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 27) + (139389)).toNat ∈ qs 27 :=
      List.mem_map.mpr ⟨139389, by decide +kernel, rfl⟩
    exact ⟨_, 999860611, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 28) + (137853)).toNat ∈ qs 28 :=
      List.mem_map.mpr ⟨137853, by decide +kernel, rfl⟩
    exact ⟨_, 999862147, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 29) + (890877)).toNat ∈ qs 29 :=
      List.mem_map.mpr ⟨890877, by decide +kernel, rfl⟩
    exact ⟨_, 999109123, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩
  · have hmem : ((10 : ℤ) ^ (10 * 30) + (322557)).toNat ∈ qs 30 :=
      List.mem_map.mpr ⟨322557, by decide +kernel, rfl⟩
    exact ⟨_, 999677443, hp _ hmem, primeB_sound (by decide +kernel), by decide +kernel⟩

end LeanLab.DtRS1998.Table2Endpoints

#print axioms LeanLab.DtRS1998.Table2Endpoints.left_end_goldbach
#print axioms LeanLab.DtRS1998.Table2Endpoints.right_end_goldbach
