/-
Table 2 consistency lemmas, burst fable-20261129.
P0037, Deshouillers, te Riele and Saouter 1998, Table 2 page 214 and
Section 4.2 pages 210 to 211.

Every lemma below is a small arithmetic piece of the printed Table 2: the
three offset columns B - q1, qNq - B and W - B, the notation line for the
worst case W, and the step 128 lattice of the Section 4.2 prime search.
Nothing here proves a Table 2 row. The primality of the 200 to 301 digit
endpoints q1 and qNq is NOT proved here; the worst case decomposition is
CONDITIONAL ON primality of qNq. The right endpoint remark is not treated.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DQ3Decisions

namespace LeanLab.DtRS1998.Table2Consistency

open LeanLab

/-- P0037 Table 2 page 214, printed column B - q1, rows log10 B = 10 i, i = 20 to 30. -/
def offQ1 : ℕ → ℕ
  | 20 => 97283 | 21 => 243203 | 22 => 177539 | 23 => 112643
  | 24 => 191747 | 25 => 701699 | 26 => 174467 | 27 => 112643
  | 28 => 32003 | 29 => 115331 | 30 => 32771 | _ => 0

/-- P0037 Table 2 page 214, printed column qNq - B, rows log10 B = 10 i, i = 20 to 30. -/
def offQN : ℕ → ℕ
  | 20 => 999497853 | 21 => 999503869 | 22 => 999530109 | 23 => 999634941
  | 24 => 999836541 | 25 => 999488509 | 26 => 999837181 | 27 => 999503997
  | 28 => 999714813 | 29 => 999819517 | 30 => 999692157 | _ => 0

/-- P0037 Table 2 page 214, printed column W - B, rows log10 B = 10 i, i = 20 to 30. -/
def offW : ℕ → ℕ
  | 20 => 999786382 | 21 => 999686796 | 22 => 999620578 | 23 => 999983752
  | 24 => 999872854 | 25 => 999991806 | 26 => 999864924 | 27 => 999697006
  | 28 => 999837064 | 29 => 999872646 | 30 => 999821434 | _ => 0

/-- Bookkeeping: in each row the printed qNq - B is below the printed W - B,
so qNq < W and the difference W - qNq is offW - offQN. -/
theorem offQN_lt_offW : ∀ i : ℕ, 20 ≤ i → i ≤ 30 → offQN i < offW i := by
  intro i hlo hhi
  interval_cases i <;> simp [offQN, offW]

/-- Bookkeeping: W - qNq as a difference of the two numbers themselves. -/
theorem W_sub_qN (B : ℕ) : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    (B + offW i) - (B + offQN i) = offW i - offQN i := by
  intro i _ _
  omega

/-- Bookkeeping: W - q1 as a sum of the two printed offsets, whenever
B - q1 ≤ B, which holds for B = 10 ^ (10 i) by `offQ1_le_base`. -/
theorem W_sub_q1 (B : ℕ) (i : ℕ) (h : offQ1 i ≤ B) :
    (B + offW i) - (B - offQ1 i) = offW i + offQ1 i := by
  omega

/-- The printed B - q1 is below B, so q1 = B - offQ1 is a true subtraction. -/
theorem offQ1_le_base : ∀ i : ℕ, 20 ≤ i → i ≤ 30 → offQ1 i ≤ 10 ^ (10 * i) := by
  intro i hlo hhi
  have h1 : offQ1 i ≤ 10 ^ 6 := by
    interval_cases i <;> simp [offQ1]
  have h2 : 10 ^ 6 ≤ 10 ^ (10 * i) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans h1 h2

/-- a. P0037 Table 2 page 214, notation line for W, case i = Nq: W - qNq is
prime. Row by row the values are 288529, 182927, 90469, 348811, 36313,
503297, 27743, 193009, 122251, 53129, 129277. -/
theorem worst_sub_qN_prime : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    (offW i - offQN i).Prime := by
  intro i hlo hhi
  interval_cases i <;> norm_num [offQN, offW]

/-- b. P0037 Table 2 page 214, notation line for W, case i = 1, which applies
since Nq > 1 in every row: W - q1 is composite, with an explicit factor. -/
theorem worst_sub_q1_factor :
    3 ∣ offW 20 + offQ1 20 ∧
    139 ∣ offW 21 + offQ1 21 ∧
    3 ∣ offW 22 + offQ1 22 ∧
    3 ∣ offW 23 + offQ1 23 ∧
    3 ∣ offW 24 + offQ1 24 ∧
    5 ∣ offW 25 + offQ1 25 ∧
    13 ∣ offW 26 + offQ1 26 ∧
    3 ∣ offW 27 + offQ1 27 ∧
    3 ∣ offW 28 + offQ1 28 ∧
    631 ∣ offW 29 + offQ1 29 ∧
    3 ∣ offW 30 + offQ1 30 := by
  simp only [offW, offQ1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- b. The same notation line as a statement on primality: W - q1 is not
prime in any row. -/
theorem worst_sub_q1_not_prime : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    ¬ (offW i + offQ1 i).Prime := by
  intro i hlo hhi
  interval_cases i <;> norm_num [offQ1, offW]

/-- c. P0037 Section 4.2 page 210: the primes are searched in the form
128 * (i - k) + seed - 3, with seed = B, so each q is B - 3 modulo 128.
For q1 = B - offQ1 and qNq = B + offQN this reads 128 ∣ offQ1 - 3 and
128 ∣ offQN + 3. -/
theorem lattice_128 : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    128 ∣ offQ1 i - 3 ∧ 128 ∣ offQN i + 3 := by
  intro i hlo hhi
  interval_cases i <;> simp only [offQ1, offQN] <;> constructor <;> decide

/-- c. Consequence of the lattice for the worst case: W - qNq is
W - B + 3 modulo 128, the form 128 * k + 2 * j + 3 of Section 4.2 page 210. -/
theorem worst_sub_qN_mod : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    (offW i - offQN i) % 128 = (offW i + 3) % 128 := by
  intro i hlo hhi
  interval_cases i <;> simp [offQN, offW]

/-- d. P0037 Table 2 page 214: the printed W - B is even and at most 10 ^ 9. -/
theorem offW_even_le : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    offW i % 2 = 0 ∧ offW i ≤ 10 ^ 9 := by
  intro i hlo hhi
  interval_cases i <;> simp [offW]

/-- d. P0037 Table 2 page 214: the worst case W = B + offW lies in the
interval [B, B + 10 ^ 9] and is even. -/
theorem worst_in_interval : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    10 ^ (10 * i) ≤ 10 ^ (10 * i) + offW i ∧
    10 ^ (10 * i) + offW i ≤ 10 ^ (10 * i) + 10 ^ 9 ∧
    Even (10 ^ (10 * i) + offW i) := by
  intro i hlo hhi
  obtain ⟨hev, hle⟩ := offW_even_le i hlo hhi
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left hle _, ?_⟩
  have hB : Even (10 ^ (10 * i)) :=
    (Nat.even_pow.mpr ⟨by decide, by omega⟩)
  exact hB.add (Nat.even_iff.mpr hev)

/-- e. P0037 Table 2 page 214, notation line for W: the worst case W is a sum
of two primes, namely qNq and W - qNq. CONDITIONAL ON primality of qNq, the
hypothesis `hq`, which the paper certifies by ECPP, Section 5.2 page 212. -/
theorem worst_case_goldbach (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30)
    (hq : (10 ^ (10 * i) + offQN i).Prime) :
    IsGoldbachSum (10 ^ (10 * i) + offW i) := by
  refine ⟨10 ^ (10 * i) + offQN i, offW i - offQN i, hq,
    worst_sub_qN_prime i hlo hhi, ?_⟩
  have h := offQN_lt_offW i hlo hhi
  omega

end LeanLab.DtRS1998.Table2Consistency

#print axioms LeanLab.DtRS1998.Table2Consistency.offQN_lt_offW
#print axioms LeanLab.DtRS1998.Table2Consistency.W_sub_qN
#print axioms LeanLab.DtRS1998.Table2Consistency.W_sub_q1
#print axioms LeanLab.DtRS1998.Table2Consistency.offQ1_le_base
#print axioms LeanLab.DtRS1998.Table2Consistency.worst_sub_qN_prime
#print axioms LeanLab.DtRS1998.Table2Consistency.worst_sub_q1_factor
#print axioms LeanLab.DtRS1998.Table2Consistency.worst_sub_q1_not_prime
#print axioms LeanLab.DtRS1998.Table2Consistency.lattice_128
#print axioms LeanLab.DtRS1998.Table2Consistency.worst_sub_qN_mod
#print axioms LeanLab.DtRS1998.Table2Consistency.offW_even_le
#print axioms LeanLab.DtRS1998.Table2Consistency.worst_in_interval
#print axioms LeanLab.DtRS1998.Table2Consistency.worst_case_goldbach
