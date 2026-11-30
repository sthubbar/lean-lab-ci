/-
Table 2 endpoint primality, burst fable-20261129, CLOUD S15, continuing S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 5.2 page 212 and
Table 2 page 214.

Page 212: the candidates q were found by sieving plus strong pseudoprime tests
to the bases 2, 3, 5, 7, and in a second phase each was certified prime by
ECPP. Table 2 prints, for B = 10 ^ 200, 10 ^ 210, ..., 10 ^ 300, the first and
last list entries through the columns B - q1 and qNq - B. The 22 LEAF lemmas
below are exactly those 22 certified primality claims for the printed
endpoints, one per number. They are the faithful split of the endpoint part of
the page 212 certification; the interior list entries are not printed.

Proved here without sorry: B - q1 is prime in every row, so the left endpoint
B is q1 plus a prime, the j = 0 step of the Section 4.2 search; and the
assemblies that turn the leaves into the row statements. The assemblies are
CONDITIONAL ON the LEAF lemmas. No Table 2 row, that is no instance of
DtRSTable2Hyp, is proved or assumed here.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Consistency

namespace LeanLab.DtRS1998.Table2Endpoints

open LeanLab Table2Consistency

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 200: q1 = 10 ^ 200 - 97283,
from the printed column B - q1 = 97283, is prime. Class HARD: a 200 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_200 : (10 ^ 200 - 97283).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 200, Nq = 224:
qNq = 10 ^ 200 + 999497853, from the printed column qNq - B = 999497853, is prime.
Class HARD: a 201 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_200 : (10 ^ 200 + 999497853).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 210: q1 = 10 ^ 210 - 243203,
from the printed column B - q1 = 243203, is prime. Class HARD: a 210 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_210 : (10 ^ 210 - 243203).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 210, Nq = 222:
qNq = 10 ^ 210 + 999503869, from the printed column qNq - B = 999503869, is prime.
Class HARD: a 211 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_210 : (10 ^ 210 + 999503869).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 220: q1 = 10 ^ 220 - 177539,
from the printed column B - q1 = 177539, is prime. Class HARD: a 220 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_220 : (10 ^ 220 - 177539).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 220, Nq = 222:
qNq = 10 ^ 220 + 999530109, from the printed column qNq - B = 999530109, is prime.
Class HARD: a 221 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_220 : (10 ^ 220 + 999530109).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 230: q1 = 10 ^ 230 - 112643,
from the printed column B - q1 = 112643, is prime. Class HARD: a 230 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_230 : (10 ^ 230 - 112643).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 230, Nq = 228:
qNq = 10 ^ 230 + 999634941, from the printed column qNq - B = 999634941, is prime.
Class HARD: a 231 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_230 : (10 ^ 230 + 999634941).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 240: q1 = 10 ^ 240 - 191747,
from the printed column B - q1 = 191747, is prime. Class HARD: a 240 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_240 : (10 ^ 240 - 191747).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 240, Nq = 228:
qNq = 10 ^ 240 + 999836541, from the printed column qNq - B = 999836541, is prime.
Class HARD: a 241 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_240 : (10 ^ 240 + 999836541).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 250: q1 = 10 ^ 250 - 701699,
from the printed column B - q1 = 701699, is prime. Class HARD: a 250 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_250 : (10 ^ 250 - 701699).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 250, Nq = 231:
qNq = 10 ^ 250 + 999488509, from the printed column qNq - B = 999488509, is prime.
Class HARD: a 251 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_250 : (10 ^ 250 + 999488509).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 260: q1 = 10 ^ 260 - 174467,
from the printed column B - q1 = 174467, is prime. Class HARD: a 260 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_260 : (10 ^ 260 - 174467).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 260, Nq = 226:
qNq = 10 ^ 260 + 999837181, from the printed column qNq - B = 999837181, is prime.
Class HARD: a 261 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_260 : (10 ^ 260 + 999837181).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 270: q1 = 10 ^ 270 - 112643,
from the printed column B - q1 = 112643, is prime. Class HARD: a 270 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_270 : (10 ^ 270 - 112643).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 270, Nq = 223:
qNq = 10 ^ 270 + 999503997, from the printed column qNq - B = 999503997, is prime.
Class HARD: a 271 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_270 : (10 ^ 270 + 999503997).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 280: q1 = 10 ^ 280 - 32003,
from the printed column B - q1 = 32003, is prime. Class HARD: a 280 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_280 : (10 ^ 280 - 32003).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 280, Nq = 225:
qNq = 10 ^ 280 + 999714813, from the printed column qNq - B = 999714813, is prime.
Class HARD: a 281 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_280 : (10 ^ 280 + 999714813).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 290: q1 = 10 ^ 290 - 115331,
from the printed column B - q1 = 115331, is prime. Class HARD: a 290 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_290 : (10 ^ 290 - 115331).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 290, Nq = 226:
qNq = 10 ^ 290 + 999819517, from the printed column qNq - B = 999819517, is prime.
Class HARD: a 291 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_290 : (10 ^ 290 + 999819517).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
first list entry of Table 2 page 214 row log10 B = 300: q1 = 10 ^ 300 - 32771,
from the printed column B - q1 = 32771, is prime. Class HARD: a 300 digit
primality certificate; the factored part of q1 - 1 by primes below 10 ^ 6 is far
below the cube root, so plain Pocklington does not apply and an ECPP style
certificate is needed. A sympy probable prime test passes. -/
theorem leaf_q1_prime_300 : (10 ^ 300 - 32771).Prime := by
  sorry

/-- LEAF: P0037 Section 5.2 page 212, phase two ECPP certification, for the
last list entry of Table 2 page 214 row log10 B = 300, Nq = 227:
qNq = 10 ^ 300 + 999692157, from the printed column qNq - B = 999692157, is prime.
Class HARD: a 301 digit primality certificate, ECPP style as for q1.
A sympy probable prime test passes. -/
theorem leaf_qN_prime_300 : (10 ^ 300 + 999692157).Prime := by
  sorry

/-- P0037 Table 2 page 214 with Section 4.2 page 210: the printed B - q1 is
itself prime in every row, so the Section 4.2 search, which starts at the least
uncovered number B with j = 0, writes B as q1 plus the prime B - q1. PROVED. -/
theorem offQ1_prime : ∀ i : ℕ, 20 ≤ i → i ≤ 30 → (offQ1 i).Prime := by
  intro i hlo hhi
  interval_cases i <;> norm_num [offQ1]

/-- P0037 Table 2 page 214: the left endpoint B = 10 ^ (10 i) is a sum of two
primes, q1 and B - q1. CONDITIONAL ON primality of q1, the hypothesis `hq`.
PROVED. -/
theorem left_endpoint_goldbach (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30)
    (hq : (10 ^ (10 * i) - offQ1 i).Prime) :
    IsGoldbachSum (10 ^ (10 * i)) := by
  refine ⟨10 ^ (10 * i) - offQ1 i, offQ1 i, hq, offQ1_prime i hlo hhi, ?_⟩
  have h := offQ1_le_base i hlo hhi
  omega

/-- Assembly of the eleven q1 leaves: the first list entry of every Table 2
row is prime. CONDITIONAL ON the LEAF lemmas leaf_q1_prime_200 to
leaf_q1_prime_300; no sorry of its own. -/
theorem q1_prime : ∀ i : ℕ, 20 ≤ i → i ≤ 30 → (10 ^ (10 * i) - offQ1 i).Prime := by
  intro i hlo hhi
  interval_cases i
  · exact leaf_q1_prime_200
  · exact leaf_q1_prime_210
  · exact leaf_q1_prime_220
  · exact leaf_q1_prime_230
  · exact leaf_q1_prime_240
  · exact leaf_q1_prime_250
  · exact leaf_q1_prime_260
  · exact leaf_q1_prime_270
  · exact leaf_q1_prime_280
  · exact leaf_q1_prime_290
  · exact leaf_q1_prime_300

/-- Assembly of the eleven qNq leaves: the last list entry of every Table 2
row is prime. CONDITIONAL ON the LEAF lemmas leaf_qN_prime_200 to
leaf_qN_prime_300; no sorry of its own. -/
theorem qN_prime : ∀ i : ℕ, 20 ≤ i → i ≤ 30 → (10 ^ (10 * i) + offQN i).Prime := by
  intro i hlo hhi
  interval_cases i
  · exact leaf_qN_prime_200
  · exact leaf_qN_prime_210
  · exact leaf_qN_prime_220
  · exact leaf_qN_prime_230
  · exact leaf_qN_prime_240
  · exact leaf_qN_prime_250
  · exact leaf_qN_prime_260
  · exact leaf_qN_prime_270
  · exact leaf_qN_prime_280
  · exact leaf_qN_prime_290
  · exact leaf_qN_prime_300

/-- P0037 Table 2 page 214: in every row both the left endpoint B and the
printed worst case W are sums of two primes, B = q1 + (B - q1) and
W = qNq + (W - qNq). CONDITIONAL ON the 22 LEAF lemmas through `q1_prime`
and `qN_prime`; no sorry of its own. This is a consistency consequence of the
table, not a Table 2 row. -/
theorem endpoints_goldbach : ∀ i : ℕ, 20 ≤ i → i ≤ 30 →
    IsGoldbachSum (10 ^ (10 * i)) ∧ IsGoldbachSum (10 ^ (10 * i) + offW i) :=
  fun i hlo hhi => ⟨left_endpoint_goldbach i hlo hhi (q1_prime i hlo hhi),
    worst_case_goldbach i hlo hhi (qN_prime i hlo hhi)⟩

end LeanLab.DtRS1998.Table2Endpoints

#print axioms LeanLab.DtRS1998.Table2Endpoints.offQ1_prime
#print axioms LeanLab.DtRS1998.Table2Endpoints.left_endpoint_goldbach
#print axioms LeanLab.DtRS1998.Table2Endpoints.q1_prime
#print axioms LeanLab.DtRS1998.Table2Endpoints.qN_prime
#print axioms LeanLab.DtRS1998.Table2Endpoints.endpoints_goldbach
