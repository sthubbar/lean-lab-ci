/-
Table 2 endpoint leaves, burst fable-20261129.
P0037, Deshouillers, te Riele and Saouter 1998, Table 2 page 214 and
Section 5.2 page 212.

Twenty two sorry leaves: for each of the eleven rows log10 B = 200 to 300 the
primality of the two printed endpoint primes q1 = B - (B - q1) and
qNq = B + (qNq - B). The paper certifies them by ECPP and prints no
certificate. All twenty two pass a probable prime test in sympy, which is not
a proof. None is proved here. Never run norm_num or decide on these goals.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6850
import LeanLab.DtRS1998.DQ3Decisions

namespace LeanLab.DtRS1998.Table2EndpointLeaves

/-- LEAF: P0037 Table 2 page 214 row 200 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row200_q1_prime : (10 ^ 200 - 97283).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 200 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row200_qN_prime : (10 ^ 200 + 999497853).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 210 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row210_q1_prime : (10 ^ 210 - 243203).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 210 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row210_qN_prime : (10 ^ 210 + 999503869).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 220 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row220_q1_prime : (10 ^ 220 - 177539).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 220 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row220_qN_prime : (10 ^ 220 + 999530109).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 230 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row230_q1_prime : (10 ^ 230 - 112643).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 230 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row230_qN_prime : (10 ^ 230 + 999634941).Prime := by
  exact _root_.LeanLab.DtRS1998.Table2EndpointLeaves.row230_qN_prime_F6850

/-- LEAF: P0037 Table 2 page 214 row 240 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row240_q1_prime : (10 ^ 240 - 191747).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 240 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row240_qN_prime : (10 ^ 240 + 999836541).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 250 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row250_q1_prime : (10 ^ 250 - 701699).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 250 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row250_qN_prime : (10 ^ 250 + 999488509).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 260 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row260_q1_prime : (10 ^ 260 - 174467).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 260 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row260_qN_prime : (10 ^ 260 + 999837181).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 270 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row270_q1_prime : (10 ^ 270 - 112643).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 270 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row270_qN_prime : (10 ^ 270 + 999503997).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 280 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row280_q1_prime : (10 ^ 280 - 32003).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 280 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row280_qN_prime : (10 ^ 280 + 999714813).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 290 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row290_q1_prime : (10 ^ 290 - 115331).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 290 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row290_qN_prime : (10 ^ 290 + 999819517).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 300 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row300_q1_prime : (10 ^ 300 - 32771).Prime := by sorry

/-- LEAF: P0037 Table 2 page 214 row 300 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row300_qN_prime : (10 ^ 300 + 999692157).Prime := by sorry

end LeanLab.DtRS1998.Table2EndpointLeaves
