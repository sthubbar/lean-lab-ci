/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212 and Table 2 page 214 row 300.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task933Batch2Part00
import LeanLab.DtRS1998.Task933Batch2Part01
import LeanLab.DtRS1998.Task933Batch2Part02
import LeanLab.DtRS1998.Task933Batch2Part03
import LeanLab.DtRS1998.Task933Batch2Part04
import LeanLab.DtRS1998.Task933Batch2Part05
import LeanLab.DtRS1998.Task933Batch2Part06
import LeanLab.DtRS1998.Task933Batch2Part07
import LeanLab.DtRS1998.Task933Batch2Part08
import LeanLab.DtRS1998.Task933Batch2Part09
import LeanLab.DtRS1998.Task933Batch2Part10
import LeanLab.DtRS1998.Task933Batch2Part11

namespace LeanLab.DtRS1998.Task933

/-- Primality of the 71 fixed candidates in batch 2 of the alternative row 300 list. -/
theorem prime_batch2 :
    ∀ a ∈ ([
      94239, 95183, 96087, 97071, 97893, 97983, 98097, 98471, 98657, 98661,
      98937, 99479, 100113, 100221, 100433, 101019, 101549, 102297, 104817, 104841,
      107331, 109233, 109263, 109281, 109709, 109769, 110427, 111141, 111213, 112979,
      113783, 115217, 115317, 115401, 116357, 116717, 117023, 117039, 118107, 118419,
      122411, 123351, 123533, 123923, 124449, 125219, 125771, 126219, 126429, 127301,
      131189, 131207, 131337, 131889, 132219, 132729, 133377, 133391, 158457, 291297,
      336179, 421491, 505017, 699059, 969173, 1334189, 1668413, 2240913, 3166973, 3361883,
      3697757] : List ℕ), (10 ^ 300 - a).Prime := by
  change ∀ a ∈
    ([94239, 95183, 96087, 97071, 97893, 97983] ++
      [98097, 98471, 98657, 98661, 98937, 99479] ++
      [100113, 100221, 100433, 101019, 101549, 102297] ++
      [104817, 104841, 107331, 109233, 109263, 109281] ++
      [109709, 109769, 110427, 111141, 111213, 112979] ++
      [113783, 115217, 115317, 115401, 116357, 116717] ++
      [117023, 117039, 118107, 118419, 122411, 123351] ++
      [123533, 123923, 124449, 125219, 125771, 126219] ++
      [126429, 127301, 131189, 131207, 131337, 131889] ++
      [132219, 132729, 133377, 133391, 158457, 291297] ++
      [336179, 421491, 505017, 699059, 969173, 1334189] ++
      [1668413, 2240913, 3166973, 3361883, 3697757] : List ℕ), (10 ^ 300 - a).Prime
  simp only [List.forall_mem_append, and_assoc]
  exact ⟨Batch2Part00.prime_part, Batch2Part01.prime_part,
    Batch2Part02.prime_part, Batch2Part03.prime_part,
    Batch2Part04.prime_part, Batch2Part05.prime_part,
    Batch2Part06.prime_part, Batch2Part07.prime_part,
    Batch2Part08.prime_part, Batch2Part09.prime_part,
    Batch2Part10.prime_part, Batch2Part11.prime_part⟩

#print axioms prime_batch2

end LeanLab.DtRS1998.Task933
