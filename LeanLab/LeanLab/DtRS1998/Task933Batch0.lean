/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212 and Table 2 page 214 row 300.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Task933Batch0Part00
import LeanLab.DtRS1998.Task933Batch0Part01
import LeanLab.DtRS1998.Task933Batch0Part02
import LeanLab.DtRS1998.Task933Batch0Part03
import LeanLab.DtRS1998.Task933Batch0Part04
import LeanLab.DtRS1998.Task933Batch0Part05
import LeanLab.DtRS1998.Task933Batch0Part06
import LeanLab.DtRS1998.Task933Batch0Part07
import LeanLab.DtRS1998.Task933Batch0Part08
import LeanLab.DtRS1998.Task933Batch0Part09
import LeanLab.DtRS1998.Task933Batch0Part10
import LeanLab.DtRS1998.Task933Batch0Part11

namespace LeanLab.DtRS1998.Task933

/-- Primality of the 71 fixed candidates in batch 0 of the alternative row 300 list. -/
theorem prime_batch0 :
    ∀ a ∈ ([
      69, 347, 3759, 4191, 6257, 6393, 6411, 7451, 7971, 8531,
      8883, 8903, 9929, 10029, 10161, 10643, 11741, 12131, 12789, 12857,
      13397, 14817, 15431, 15893, 18017, 20871, 21327, 21927, 22433, 23733,
      24371, 25227, 25617, 25791, 25833, 26373, 27527, 27887, 29259, 29949,
      30063, 30831, 30959, 31169, 31961, 32751, 32771, 33101, 33263, 33369,
      33611, 33779, 34107, 34733, 34977, 35321, 35627, 37383, 37491, 38679,
      39933, 40757, 42821, 43203, 44559, 44589, 44709, 45257, 45971, 46347,
      47777] : List ℕ), (10 ^ 300 - a).Prime := by
  change ∀ a ∈
    ([69, 347, 3759, 4191, 6257, 6393] ++
      [6411, 7451, 7971, 8531, 8883, 8903] ++
      [9929, 10029, 10161, 10643, 11741, 12131] ++
      [12789, 12857, 13397, 14817, 15431, 15893] ++
      [18017, 20871, 21327, 21927, 22433, 23733] ++
      [24371, 25227, 25617, 25791, 25833, 26373] ++
      [27527, 27887, 29259, 29949, 30063, 30831] ++
      [30959, 31169, 31961, 32751, 32771, 33101] ++
      [33263, 33369, 33611, 33779, 34107, 34733] ++
      [34977, 35321, 35627, 37383, 37491, 38679] ++
      [39933, 40757, 42821, 43203, 44559, 44589] ++
      [44709, 45257, 45971, 46347, 47777] : List ℕ), (10 ^ 300 - a).Prime
  simp only [List.forall_mem_append, and_assoc]
  exact ⟨Batch0Part00.prime_part, Batch0Part01.prime_part,
    Batch0Part02.prime_part, Batch0Part03.prime_part,
    Batch0Part04.prime_part, Batch0Part05.prime_part,
    Batch0Part06.prime_part, Batch0Part07.prime_part,
    Batch0Part08.prime_part, Batch0Part09.prime_part,
    Batch0Part10.prime_part, Batch0Part11.prime_part⟩

#print axioms prime_batch0

end LeanLab.DtRS1998.Task933
