/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212 and Table 2 page 214 row 300.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task933Batch1Part00
import LeanLab.DtRS1998.Task933Batch1Part01
import LeanLab.DtRS1998.Task933Batch1Part02
import LeanLab.DtRS1998.Task933Batch1Part03
import LeanLab.DtRS1998.Task933Batch1Part04
import LeanLab.DtRS1998.Task933Batch1Part05
import LeanLab.DtRS1998.Task933Batch1Part06
import LeanLab.DtRS1998.Task933Batch1Part07
import LeanLab.DtRS1998.Task933Batch1Part08
import LeanLab.DtRS1998.Task933Batch1Part09
import LeanLab.DtRS1998.Task933Batch1Part10
import LeanLab.DtRS1998.Task933Batch1Part11

namespace LeanLab.DtRS1998.Task933

/-- Primality of the 71 fixed candidates in batch 1 of the alternative row 300 list. -/
theorem prime_batch1 :
    ∀ a ∈ ([
      48737, 49121, 49299, 50483, 50627, 50771, 50973, 51077, 51617, 51881,
      52049, 53237, 53267, 55113, 55509, 56091, 57497, 57689, 58097, 58571,
      59259, 61779, 62337, 62363, 62579, 64623, 65133, 65967, 66159, 67841,
      68429, 68637, 69227, 69423, 70713, 71091, 71103, 72261, 72387, 72503,
      73619, 73647, 75693, 76019, 76641, 77003, 77213, 77259, 77411, 77579,
      77957, 80709, 81857, 82401, 82557, 83523, 83729, 83783, 84179, 84341,
      85049, 85479, 87323, 87651, 88577, 89301, 90123, 90743, 91341, 91871,
      93429] : List ℕ), (10 ^ 300 - a).Prime := by
  change ∀ a ∈
    ([48737, 49121, 49299, 50483, 50627, 50771] ++
      [50973, 51077, 51617, 51881, 52049, 53237] ++
      [53267, 55113, 55509, 56091, 57497, 57689] ++
      [58097, 58571, 59259, 61779, 62337, 62363] ++
      [62579, 64623, 65133, 65967, 66159, 67841] ++
      [68429, 68637, 69227, 69423, 70713, 71091] ++
      [71103, 72261, 72387, 72503, 73619, 73647] ++
      [75693, 76019, 76641, 77003, 77213, 77259] ++
      [77411, 77579, 77957, 80709, 81857, 82401] ++
      [82557, 83523, 83729, 83783, 84179, 84341] ++
      [85049, 85479, 87323, 87651, 88577, 89301] ++
      [90123, 90743, 91341, 91871, 93429] : List ℕ), (10 ^ 300 - a).Prime
  simp only [List.forall_mem_append, and_assoc]
  exact ⟨Batch1Part00.prime_part, Batch1Part01.prime_part,
    Batch1Part02.prime_part, Batch1Part03.prime_part,
    Batch1Part04.prime_part, Batch1Part05.prime_part,
    Batch1Part06.prime_part, Batch1Part07.prime_part,
    Batch1Part08.prime_part, Batch1Part09.prime_part,
    Batch1Part10.prime_part, Batch1Part11.prime_part⟩

#print axioms prime_batch1

end LeanLab.DtRS1998.Task933
