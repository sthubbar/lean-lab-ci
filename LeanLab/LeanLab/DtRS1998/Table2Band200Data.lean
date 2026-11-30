/-
Table 2 row 200, a banded prime list, burst fable-20261129, CLOUD S10.
P0037, Deshouillers, te Riele and Saouter 1998, Section 2 page 207, Section 5.2
page 212 and Table 2 page 214, row log10 B = 200.
AI wrote the Lean code. Binary Goldbach is open.

NEW DATA, not printed and not the list of the authors. Table 2 prints only the
count Nq = 224; the hypothesis DQ3.Table2RowCert asks for any list of at most
Nq primes that covers the interval. The list here was chosen by a greedy search
in python among the probable primes of the band [B - 399539, B], as in the method
of page 207 with the primes q just below a, so that one shifted bitmap of small
primes checks a whole window, the scheme that proved Table 1 rows 90, 95, 100.
It has 185 entries, at most the printed 224. Every small prime used is below
31700 ^ 2, the bound of the lab's kernel bitmap sieve.
This file asserts no primality of any large candidate and has no sorry.
-/
import LeanLab.DtRS1998.Certificate294
import LeanLab.DtRS1998.DQ3Decisions

namespace LeanLab.DtRS1998.Table2Band200

set_option maxRecDepth 100000

/-- NEW DATA, not printed. The numbers d = B - q of a banded candidate list for
P0037 Table 2 page 214 row 200, B = 10 ^ 200, found by greedy search; the method
is that of P0037 Section 2 page 207, primes q close to and below a. -/
def offsets : List ℕ := [
    189, 267, 327, 2217, 2577, 3071, 3443, 3743, 3951, 4037, 5159, 5967, 6927, 7103, 7407, 7563,
    8001, 8189, 9563, 9633, 9849, 9881, 10133, 10161, 10307, 11373, 11913, 12023, 12029, 12531,
    13017, 13397, 13403, 13527, 15377, 16947, 17079, 17081, 17471, 17973, 18101, 18329, 18509,
    18837, 19479, 75257, 72401, 245391, 306359, 174009, 41147, 358671, 399539, 388749, 93551,
    343503, 90077, 94053, 340127, 150983, 226071, 321821, 206013, 382439, 373119, 230003, 377391,
    252377, 151323, 226709, 233199, 394721, 151311, 312413, 93819, 388847, 366573, 50561, 295401,
    384179, 235539, 298703, 298443, 42437, 177111, 247619, 118677, 30521, 321909, 266987, 189693,
    337859, 108189, 299183, 28101, 96551, 95577, 331169, 128409, 88211, 49833, 326453, 149721,
    355067, 82977, 47339, 96813, 294857, 143349, 313451, 107871, 259223, 312597, 57827, 271053,
    121271, 33261, 198839, 124467, 207173, 300369, 111917, 176403, 392339, 291071, 395571, 70013,
    203529, 180537, 193613, 194583, 139367, 106137, 185099, 197181, 311531, 128343, 394019,
    206679, 81551, 289667, 61971, 212757, 89261, 243489, 107633, 190503, 106463, 228561, 254561,
    23787, 366677, 166139, 388581, 372657, 357299, 84699, 134603, 70803, 358781, 95823, 75089,
    155457, 385127, 91671, 197657, 394449, 368753, 84519, 393881, 197823, 213749, 328457, 150531,
    191783, 21243, 300363, 80861, 41907, 65411, 374223, 150791, 348429, 66009, 20369]

/-- NEW DATA, not printed. The candidate list q = B - d for row 200. -/
def qs : List ℕ := offsets.map (fun d => 10 ^ 200 - d)

/-- P0037 Table 2 page 214 row 200, column Nq = 224: the list has at most the
printed number of entries. -/
theorem length_le : qs.length ≤ 224 := by decide +kernel

/-- The band: every d lies between 189 and 399539. -/
theorem offset_bounds : ∀ d ∈ offsets, 189 ≤ d ∧ d ≤ 399539 := by decide +kernel

#print axioms length_le
#print axioms offset_bounds

end LeanLab.DtRS1998.Table2Band200
