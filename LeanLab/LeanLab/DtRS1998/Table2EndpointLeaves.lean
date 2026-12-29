/-
Table 2 endpoint leaves, burst fable-20261129.
P0037, Deshouillers, te Riele and Saouter 1998, Table 2 page 214 and
Section 5.2 page 212.

Primality of both printed endpoints in each of the eleven rows.
The paper describes ECPP on page 212. Lean checks exact certificates.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.DtRS1998.DecompF6850
import LeanLab.DtRS1998.DQ3Decisions
import LeanLab.DtRS1998.Decomp455a
import LeanLab.DtRS1998.Task933EndpointPart0
import LeanLab.DtRS1998.Task933EndpointPart1
import LeanLab.DtRS1998.Task933EndpointPart2
import LeanLab.DtRS1998.Task933EndpointPart3

namespace LeanLab.DtRS1998.Table2EndpointLeaves

/-- LEAF: P0037 Table 2 page 214 row 200 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row200_q1_prime : (10 ^ 200 - 97283).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart0.row200_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 200 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row200_qN_prime : (10 ^ 200 + 999497853).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart0.row200_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 210 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row210_q1_prime : (10 ^ 210 - 243203).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart0.row210_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 210 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row210_qN_prime : (10 ^ 210 + 999503869).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart0.row210_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 220 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row220_q1_prime : (10 ^ 220 - 177539).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart0.row220_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 220 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row220_qN_prime : (10 ^ 220 + 999530109).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart1.row220_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 230 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row230_q1_prime : (10 ^ 230 - 112643).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart1.row230_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 230 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row230_qN_prime : (10 ^ 230 + 999634941).Prime := by
  exact _root_.LeanLab.DtRS1998.Table2EndpointLeaves.row230_qN_prime_F6850

/-- LEAF: P0037 Table 2 page 214 row 240 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row240_q1_prime : (10 ^ 240 - 191747).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart1.row240_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 240 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row240_qN_prime : (10 ^ 240 + 999836541).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart1.row240_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 250 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row250_q1_prime : (10 ^ 250 - 701699).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart1.row250_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 250 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row250_qN_prime : (10 ^ 250 + 999488509).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart2.row250_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 260 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row260_q1_prime : (10 ^ 260 - 174467).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart2.row260_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 260 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row260_qN_prime : (10 ^ 260 + 999837181).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart2.row260_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 270 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row270_q1_prime : (10 ^ 270 - 112643).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart2.row270_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 270 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row270_qN_prime : (10 ^ 270 + 999503997).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart2.row270_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 280 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row280_q1_prime : (10 ^ 280 - 32003).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart3.row280_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 280 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row280_qN_prime : (10 ^ 280 + 999714813).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart3.row280_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 290 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row290_q1_prime : (10 ^ 290 - 115331).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart3.row290_q1_prime

/-- LEAF: P0037 Table 2 page 214 row 290 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row290_qN_prime : (10 ^ 290 + 999819517).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart3.row290_qN_prime

/-- LEAF: P0037 Table 2 page 214 row 300 column B - q1 with Section 5.2 page 212 ECPP certification, q1 is prime.
HARD -/
theorem row300_q1_prime : (10 ^ 300 - 32771).Prime := by
  exact _root_.LeanLab.DtRS1998.Decomp455a.prime_batch0 32771 (by decide +kernel)

/-- LEAF: P0037 Table 2 page 214 row 300 column qNq - B with Section 5.2 page 212 ECPP certification, qNq is prime.
HARD -/
theorem row300_qN_prime : (10 ^ 300 + 999692157).Prime := by
  exact _root_.LeanLab.DtRS1998.Task933.EndpointPart3.row300_qN_prime

#print axioms row200_q1_prime
#print axioms row200_qN_prime
#print axioms row210_q1_prime
#print axioms row210_qN_prime
#print axioms row220_q1_prime
#print axioms row220_qN_prime
#print axioms row230_q1_prime
#print axioms row230_qN_prime
#print axioms row240_q1_prime
#print axioms row240_qN_prime
#print axioms row250_q1_prime
#print axioms row250_qN_prime
#print axioms row260_q1_prime
#print axioms row260_qN_prime
#print axioms row270_q1_prime
#print axioms row270_qN_prime
#print axioms row280_q1_prime
#print axioms row280_qN_prime
#print axioms row290_q1_prime
#print axioms row290_qN_prime
#print axioms row300_q1_prime
#print axioms row300_qN_prime

end LeanLab.DtRS1998.Table2EndpointLeaves
