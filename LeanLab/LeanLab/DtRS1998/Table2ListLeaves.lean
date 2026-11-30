/-
Table 2 explicit list leaves, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 5.2 page 212 and
Table 2 page 214.

Twenty two sorry leaves on the RECONSTRUCTED lists of Table2Lists.lean: for
each row, primality of every list entry, phase two of page 212, and coverage
of every even number of the interval, the sieve of page 212. Together they
give the named hypothesis DtRSTable2Hyp, and so Theorem 2 through
DQ3.theorem2_of_table2_hyp. None is proved here. The coverage leaves are
the computation that the DQ3 DECISION of run 20261120T0802Z-11103 found out
of reach of the kernel at present speed; they are now stated on explicit data.
Never run norm_num or decide on these goals.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Lists

namespace LeanLab.DtRS1998.Table2ListLeaves

open LeanLab LeanLab.DtRS1998.DQ3 LeanLab.DtRS1998.Table2Lists

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 200: each of the 224 entries of the reconstructed list is prime.
HARD. Needs 224 primality certificates for numbers of 200 to 201 digits; probable primes only so far. -/
theorem row200_primes : ∀ q ∈ qs 20, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 200: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row200_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 20).any (fun q => decide
        (q ≤ 10 ^ (10 * 20) + 2 * j ∧ (10 ^ (10 * 20) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 210: each of the 222 entries of the reconstructed list is prime.
HARD. Needs 222 primality certificates for numbers of 210 to 211 digits; probable primes only so far. -/
theorem row210_primes : ∀ q ∈ qs 21, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 210: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row210_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 21).any (fun q => decide
        (q ≤ 10 ^ (10 * 21) + 2 * j ∧ (10 ^ (10 * 21) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 220: each of the 222 entries of the reconstructed list is prime.
HARD. Needs 222 primality certificates for numbers of 220 to 221 digits; probable primes only so far. -/
theorem row220_primes : ∀ q ∈ qs 22, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 220: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row220_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 22).any (fun q => decide
        (q ≤ 10 ^ (10 * 22) + 2 * j ∧ (10 ^ (10 * 22) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 230: each of the 228 entries of the reconstructed list is prime.
HARD. Needs 228 primality certificates for numbers of 230 to 231 digits; probable primes only so far. -/
theorem row230_primes : ∀ q ∈ qs 23, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 230: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row230_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 23).any (fun q => decide
        (q ≤ 10 ^ (10 * 23) + 2 * j ∧ (10 ^ (10 * 23) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 240: each of the 228 entries of the reconstructed list is prime.
HARD. Needs 228 primality certificates for numbers of 240 to 241 digits; probable primes only so far. -/
theorem row240_primes : ∀ q ∈ qs 24, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 240: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row240_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 24).any (fun q => decide
        (q ≤ 10 ^ (10 * 24) + 2 * j ∧ (10 ^ (10 * 24) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 250: each of the 231 entries of the reconstructed list is prime.
HARD. Needs 231 primality certificates for numbers of 250 to 251 digits; probable primes only so far. -/
theorem row250_primes : ∀ q ∈ qs 25, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 250: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row250_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 25).any (fun q => decide
        (q ≤ 10 ^ (10 * 25) + 2 * j ∧ (10 ^ (10 * 25) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 260: each of the 226 entries of the reconstructed list is prime.
HARD. Needs 226 primality certificates for numbers of 260 to 261 digits; probable primes only so far. -/
theorem row260_primes : ∀ q ∈ qs 26, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 260: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row260_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 26).any (fun q => decide
        (q ≤ 10 ^ (10 * 26) + 2 * j ∧ (10 ^ (10 * 26) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 270: each of the 223 entries of the reconstructed list is prime.
HARD. Needs 223 primality certificates for numbers of 270 to 271 digits; probable primes only so far. -/
theorem row270_primes : ∀ q ∈ qs 27, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 270: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row270_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 27).any (fun q => decide
        (q ≤ 10 ^ (10 * 27) + 2 * j ∧ (10 ^ (10 * 27) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 280: each of the 225 entries of the reconstructed list is prime.
HARD. Needs 225 primality certificates for numbers of 280 to 281 digits; probable primes only so far. -/
theorem row280_primes : ∀ q ∈ qs 28, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 280: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row280_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 28).any (fun q => decide
        (q ≤ 10 ^ (10 * 28) + 2 * j ∧ (10 ^ (10 * 28) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 290: each of the 226 entries of the reconstructed list is prime.
HARD. Needs 226 primality certificates for numbers of 290 to 291 digits; probable primes only so far. -/
theorem row290_primes : ∀ q ∈ qs 29, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 290: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row290_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 29).any (fun q => decide
        (q ≤ 10 ^ (10 * 29) + 2 * j ∧ (10 ^ (10 * 29) + 2 * j - q).Prime))) = true := by sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two, ECPP certification, for Table 2 page 214 row 300: each of the 227 entries of the reconstructed list is prime.
HARD. Needs 227 primality certificates for numbers of 300 to 301 digits; probable primes only so far. -/
theorem row300_primes : ∀ q ∈ qs 30, q.Prime := by sorry

/-- LEAF: P0037 Section 5.2 page 212, the sieve over the bit array, for Table 2 page 214 row 300: every even number B + 2 j of the closed interval is q plus a prime for some list entry q.
HARD. 500000001 offsets; checked in python only, with the small primes below 10 ^ 9 + 3. -/
theorem row300_cover :
    (List.range (10 ^ 9 / 2 + 1)).all (fun j =>
      (qs 30).any (fun q => decide
        (q ≤ 10 ^ (10 * 30) + 2 * j ∧ (10 ^ (10 * 30) + 2 * j - q).Prime))) = true := by sorry

/-- P0037 Section 5.2 page 212 and Table 2 page 214: the named hypothesis
DtRSTable2Hyp from the twenty two leaves above. CONDITIONAL ON those leaves;
this proof has no sorry of its own. -/
theorem table2_hyp_from_list_leaves : DtRSTable2Hyp := by
  refine table2_hyp_of_lists ?_ ?_
  · intro i hlo hhi
    interval_cases i
    · exact row200_primes
    · exact row210_primes
    · exact row220_primes
    · exact row230_primes
    · exact row240_primes
    · exact row250_primes
    · exact row260_primes
    · exact row270_primes
    · exact row280_primes
    · exact row290_primes
    · exact row300_primes
  · intro i hlo hhi
    interval_cases i
    · exact row200_cover
    · exact row210_cover
    · exact row220_cover
    · exact row230_cover
    · exact row240_cover
    · exact row250_cover
    · exact row260_cover
    · exact row270_cover
    · exact row280_cover
    · exact row290_cover
    · exact row300_cover

end LeanLab.DtRS1998.Table2ListLeaves

#print axioms LeanLab.DtRS1998.Table2ListLeaves.table2_hyp_from_list_leaves
