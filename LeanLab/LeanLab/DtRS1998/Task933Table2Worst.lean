/-
AI wrote this Lean code for CODEX task933.
P0037 Table 2 page 214 and Section 5.2 page 212.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Consistency
import LeanLab.DtRS1998.Table2EndpointLeaves

namespace LeanLab.DtRS1998.Task933

open LeanLab Table2Consistency Table2EndpointLeaves

/-- The last prime printed in each row of Table 2 is prime. -/
theorem table2_last_prime (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30) :
    (10 ^ (10 * i) + offQN i).Prime := by
  interval_cases i
  · exact row200_qN_prime
  · exact row210_qN_prime
  · exact row220_qN_prime
  · exact row230_qN_prime
  · exact row240_qN_prime
  · exact row250_qN_prime
  · exact row260_qN_prime
  · exact row270_qN_prime
  · exact row280_qN_prime
  · exact row290_qN_prime
  · exact row300_qN_prime

/-- Each of the eleven printed worst-case numbers is a sum of two primes. -/
theorem table2_worst_sum (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30) :
    IsGoldbachSum (10 ^ (10 * i) + offW i) :=
  worst_case_goldbach i hlo hhi (table2_last_prime i hlo hhi)

#print axioms table2_last_prime
#print axioms table2_worst_sum

end LeanLab.DtRS1998.Task933
