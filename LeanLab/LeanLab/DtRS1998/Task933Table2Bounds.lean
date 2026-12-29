/-
AI wrote this Lean code for CODEX task933.
P0037 Theorem 2 page 206 and Table 2 page 214.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task933Table2Worst
import LeanLab.DtRS1998.Task933RightCompanions
import LeanLab.DtRS1998.Task302Endpoints260
import LeanLab.DtRS1998.Task302Endpoints270
import LeanLab.DtRS1998.Task302Endpoints280
import LeanLab.DtRS1998.Task302Endpoints290

namespace LeanLab.DtRS1998.Task933

open LeanLab Table2Consistency Table2EndpointLeaves

/-- The first prime printed in each row of Table 2 is prime. -/
theorem table2_first_prime (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30) :
    (10 ^ (10 * i) - offQ1 i).Prime := by
  interval_cases i
  · exact row200_q1_prime
  · exact row210_q1_prime
  · exact row220_q1_prime
  · exact row230_q1_prime
  · exact row240_q1_prime
  · exact row250_q1_prime
  · exact row260_q1_prime
  · exact row270_q1_prime
  · exact row280_q1_prime
  · exact row290_q1_prime
  · exact row300_q1_prime

/-- Each left endpoint is the sum of the printed first prime and its complement. -/
theorem table2_left_sum (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30) :
    IsGoldbachSum (10 ^ (10 * i)) := by
  have hp : (offQ1 i).Prime := by
    interval_cases i <;> exact primeB_sound (by decide +kernel)
  exact ⟨_, _, table2_first_prime i hlo hhi, hp, Nat.sub_add_cancel (offQ1_le_base i hlo hhi)⟩

/-- Each right endpoint is a sum of two primes. -/
theorem table2_right_sum (i : ℕ) (hlo : 20 ≤ i) (hhi : i ≤ 30) :
    IsGoldbachSum (10 ^ (10 * i) + 10 ^ 9) := by
  interval_cases i
  · exact ⟨10 ^ 200 + 5919357, 994080643, RightCompanions.row200_right_companion_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩
  · exact ⟨10 ^ 210 + 2777469, 997222531, RightCompanions.row210_right_companion_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩
  · exact ⟨10 ^ 220 + 999530109, 469891, row220_qN_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩
  · exact ⟨10 ^ 230 + 1188861, 998811139, RightCompanions.row230_right_companion_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩
  · exact ⟨10 ^ 240 + 380157, 999619843, RightCompanions.row240_right_companion_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩
  · exact ⟨10 ^ 250 + 233853, 999766147, RightCompanions.row250_right_companion_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩
  · exact Task302.Endpoints260.upper_endpoint
  · exact Task302.Endpoints270.upper_endpoint
  · exact Task302.Endpoints280.upper_endpoint
  · exact Task302.Endpoints290.upper_endpoint
  · exact ⟨10 ^ 300 + 999692157, 307843, row300_qN_prime,
      primeB_sound (by decide +kernel), by decide +kernel⟩

#print axioms table2_first_prime
#print axioms table2_left_sum
#print axioms table2_right_sum

end LeanLab.DtRS1998.Task933
