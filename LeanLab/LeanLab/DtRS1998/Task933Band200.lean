/-
AI wrote this Lean code for CODEX task933.
P0037 Section 5.2 page 212 and Table 2 page 214 row 200.
The targets belong to the alternate banded list of Table2Band200Data.
PARI GP 2.17.2 supplied data. Lean checks the certificates.
Binary Goldbach is open.
-/
import LeanLab.DtRS1998.Table2Band200Data
import LeanLab.DtRS1998.Task933Band200Part00
import LeanLab.DtRS1998.Task933Band200Part01
import LeanLab.DtRS1998.Task933Band200Part02
import LeanLab.DtRS1998.Task933Band200Part03
import LeanLab.DtRS1998.Task933Band200Part04
import LeanLab.DtRS1998.Task933Band200Part05
import LeanLab.DtRS1998.Task933Band200Part06
import LeanLab.DtRS1998.Task933Band200Part07
import LeanLab.DtRS1998.Task933Band200Part08
import LeanLab.DtRS1998.Task933Band200Part09
import LeanLab.DtRS1998.Task933Band200Part10
import LeanLab.DtRS1998.Task933Band200Part11
import LeanLab.DtRS1998.Task933Band200Part12
import LeanLab.DtRS1998.Task933Band200Part13
import LeanLab.DtRS1998.Task933Band200Part14
import LeanLab.DtRS1998.Task933Band200Part15
import LeanLab.DtRS1998.Task933Band200Part16
import LeanLab.DtRS1998.Task933Band200Part17
import LeanLab.DtRS1998.Task933Band200Part18
import LeanLab.DtRS1998.Task933Band200Part19
import LeanLab.DtRS1998.Task933Band200Part20
import LeanLab.DtRS1998.Task933Band200Part21
import LeanLab.DtRS1998.Task933Band200Part22
import LeanLab.DtRS1998.Task933Band200Part23
import LeanLab.DtRS1998.Task933Band200Part24
import LeanLab.DtRS1998.Task933Band200Part25
import LeanLab.DtRS1998.Task933Band200Part26

namespace LeanLab.DtRS1998.Task933

set_option maxRecDepth 100000

/-- Each offset in the existing banded list yields a prime. -/
theorem band200_offsets_prime :
    ∀ a ∈ Table2Band200.offsets, (10 ^ 200 - a).Prime := by
  change ∀ a ∈ (
    [189, 267, 327, 2217, 2577, 3071, 3443] ++
    [3743, 3951, 4037, 5159, 5967, 6927, 7103] ++
    [7407, 7563, 8001, 8189, 9563, 9633, 9849] ++
    [9881, 10133, 10161, 10307, 11373, 11913, 12023] ++
    [12029, 12531, 13017, 13397, 13403, 13527, 15377] ++
    [16947, 17079, 17081, 17471, 17973, 18101, 18329] ++
    [18509, 18837, 19479, 75257, 72401, 245391, 306359] ++
    [174009, 41147, 358671, 399539, 388749, 93551, 343503] ++
    [90077, 94053, 340127, 150983, 226071, 321821, 206013] ++
    [382439, 373119, 230003, 377391, 252377, 151323, 226709] ++
    [233199, 394721, 151311, 312413, 93819, 388847, 366573] ++
    [50561, 295401, 384179, 235539, 298703, 298443, 42437] ++
    [177111, 247619, 118677, 30521, 321909, 266987, 189693] ++
    [337859, 108189, 299183, 28101, 96551, 95577, 331169] ++
    [128409, 88211, 49833, 326453, 149721, 355067, 82977] ++
    [47339, 96813, 294857, 143349, 313451, 107871, 259223] ++
    [312597, 57827, 271053, 121271, 33261, 198839, 124467] ++
    [207173, 300369, 111917, 176403, 392339, 291071, 395571] ++
    [70013, 203529, 180537, 193613, 194583, 139367, 106137] ++
    [185099, 197181, 311531, 128343, 394019, 206679, 81551] ++
    [289667, 61971, 212757, 89261, 243489, 107633, 190503] ++
    [106463, 228561, 254561, 23787, 366677, 166139, 388581] ++
    [372657, 357299, 84699, 134603, 70803, 358781, 95823] ++
    [75089, 155457, 385127, 91671, 197657, 394449, 368753] ++
    [84519, 393881, 197823, 213749, 328457, 150531, 191783] ++
    [21243, 300363, 80861, 41907, 65411, 374223, 150791] ++
    [348429, 66009, 20369] : List ℕ), (10 ^ 200 - a).Prime
  simp only [List.forall_mem_append, and_assoc]
  exact ⟨
    Band200Part00.prime_part,
    Band200Part01.prime_part,
    Band200Part02.prime_part,
    Band200Part03.prime_part,
    Band200Part04.prime_part,
    Band200Part05.prime_part,
    Band200Part06.prime_part,
    Band200Part07.prime_part,
    Band200Part08.prime_part,
    Band200Part09.prime_part,
    Band200Part10.prime_part,
    Band200Part11.prime_part,
    Band200Part12.prime_part,
    Band200Part13.prime_part,
    Band200Part14.prime_part,
    Band200Part15.prime_part,
    Band200Part16.prime_part,
    Band200Part17.prime_part,
    Band200Part18.prime_part,
    Band200Part19.prime_part,
    Band200Part20.prime_part,
    Band200Part21.prime_part,
    Band200Part22.prime_part,
    Band200Part23.prime_part,
    Band200Part24.prime_part,
    Band200Part25.prime_part,
    Band200Part26.prime_part⟩

/-- The exact candidate-primality assertion of the banded row 200. -/
theorem band200_candidate_primes : ∀ q ∈ Table2Band200.qs, q.Prime := by
  intro q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
  exact band200_offsets_prime a ha

#print axioms band200_offsets_prime
#print axioms band200_candidate_primes

end LeanLab.DtRS1998.Task933
