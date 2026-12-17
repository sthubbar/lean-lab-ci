import LeanLab.OpenProblems.CoveringQuotientCertificate

/-!
# Checked residue assignments for the Erdős 273 candidate periods

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.
The source is the public search update of 28 September 2026.
https://github.com/veljjanoski/erdos273
-/

namespace LeanLab.OpenProblems.Feed1122DecompJ1235Split

open LeanLab.OpenProblems.CoveringQuotientCertificate
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

private def periodBatch108 : List ℕ := [6879600, 6890400]

private theorem periodBatch108_checked : periodBatch108.all checkCoveringLCM = true := by decide +kernel

private def periodBatch109 : List ℕ := [6894720, 6922080, 6930000, 6940080, 6945120]

private theorem periodBatch109_checked : periodBatch109.all checkCoveringLCM = true := by decide +kernel

private def periodBatch110 : List ℕ := [6955200, 6966960]

private theorem periodBatch110_checked : periodBatch110.all checkCoveringLCM = true := by decide +kernel

private def period6985440Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 162, 180, 196, 198, 210, 240, 270, 280, 330, 336, 352, 378, 396, 420, 432, 462, 490, 540, 616, 630, 660, 672, 756, 810, 880, 882, 990, 1008, 1296, 1320, 1470, 1620, 1782, 2016, 2160, 2268, 2310, 2376, 2520, 2592, 2646, 2970, 3168, 3360, 3528, 3696, 4158, 4620, 5280, 5880, 6468, 6480, 7056, 7128, 7392, 7560, 7840, 8316, 8820, 9240, 10780, 15120, 15876, 16632, 18480, 21168, 23760, 25872, 28512, 30240, 32340, 35280, 42336, 45360, 47520, 55440, 66528, 77616, 90720, 97020, 99792, 110880, 129360, 145530, 158760, 174636, 211680, 258720, 332640, 388080, 436590, 498960, 776160, 873180, 6985440]

private theorem period6985440Pool_eq : coveringPool 6985440 = period6985440Pool := by decide +kernel

private theorem period6985440Branch3 :
    refute 6985440 (period6985440Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6985440Branch5 :
    refute 6985440 (period6985440Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6985440Branch6 :
    refute 6985440 (period6985440Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6985440Branch4 :
    refute 6985440 (period6985440Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period6985440Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6985440Branch5
  · exact period6985440Branch6

private theorem period6985440Branch2 :
    refute 6985440 (period6985440Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6985440Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6985440Branch3
  · exact period6985440Branch4

private theorem period6985440Branch1 :
    refute 6985440 (period6985440Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6985440Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6985440Branch2

private theorem period6985440_checked : checkCoveringLCM 6985440 = true := by
  exact (congrArg (fun ds => refute 6985440 ds 1 [0]) period6985440Pool_eq).trans period6985440Branch1

private def periodBatch112 : List ℕ := [7001280, 7010640, 7013160, 7015680, 7025760]

private theorem periodBatch112_checked : periodBatch112.all checkCoveringLCM = true := by decide +kernel

private def periodBatch113 : List ℕ := [7030800, 7040880, 7056000, 7068600, 7071120]

private theorem periodBatch113_checked : periodBatch113.all checkCoveringLCM = true := by decide +kernel

private def periodBatch114 : List ℕ := [7076160]

private theorem periodBatch114_checked : periodBatch114.all checkCoveringLCM = true := by decide +kernel

private def periodBatch115 : List ℕ := [7096320, 7104240, 7106400, 7128000, 7136640]

private theorem periodBatch115_checked : periodBatch115.all checkCoveringLCM = true := by decide +kernel

private def periodBatch116 : List ℕ := [7141680, 7151760, 7156800, 7166880, 7182000]

private theorem periodBatch116_checked : periodBatch116.all checkCoveringLCM = true := by decide +kernel

private def periodBatch117 : List ℕ := [7187040, 7197120]

private theorem periodBatch117_checked : periodBatch117.all checkCoveringLCM = true := by decide +kernel

private def periodBatch119 : List ℕ := [7223040, 7232400, 7234920, 7257600, 7262640]

private theorem periodBatch119_checked : periodBatch119.all checkCoveringLCM = true := by decide +kernel

private def periodBatch120 : List ℕ := [7270560, 7272720, 7282800, 7286400, 7302960]

private theorem periodBatch120_checked : periodBatch120.all checkCoveringLCM = true := by decide +kernel

private def periodBatch121 : List ℕ := [7308000]

private theorem periodBatch121_checked : periodBatch121.all checkCoveringLCM = true := by decide +kernel

private def period7318080Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 180, 192, 198, 210, 240, 270, 280, 330, 336, 352, 378, 396, 420, 432, 448, 462, 540, 576, 616, 630, 660, 672, 726, 756, 880, 990, 1008, 1320, 1452, 2016, 2112, 2160, 2178, 2310, 2376, 2520, 2970, 3168, 3360, 3388, 3630, 3696, 4158, 4356, 4620, 5280, 6336, 7392, 7560, 8316, 8640, 8712, 9240, 10890, 11616, 12096, 13552, 15120, 16632, 18480, 19008, 20160, 23760, 25410, 30240, 30492, 34848, 47520, 50820, 55440, 66528, 69696, 76230, 87120, 101640, 110880, 130680, 152460, 174240, 182952, 209088, 332640, 406560, 457380, 487872, 665280, 813120, 1045440, 1463616, 2439360]

private theorem period7318080Pool_eq : coveringPool 7318080 = period7318080Pool := by decide +kernel

private theorem period7318080Branch3 :
    refute 7318080 (period7318080Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7318080Branch5 :
    refute 7318080 (period7318080Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7318080Branch6 :
    refute 7318080 (period7318080Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7318080Branch4 :
    refute 7318080 (period7318080Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7318080Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7318080Branch5
  · exact period7318080Branch6

private theorem period7318080Branch2 :
    refute 7318080 (period7318080Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7318080Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7318080Branch3
  · exact period7318080Branch4

private theorem period7318080Branch1 :
    refute 7318080 (period7318080Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7318080Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7318080Branch2

private theorem period7318080_checked : checkCoveringLCM 7318080 = true := by
  exact (congrArg (fun ds => refute 7318080 ds 1 [0]) period7318080Pool_eq).trans period7318080Branch1

private def periodBatch123 : List ℕ := [7333200, 7338240, 7348320, 7358400, 7368480]

private theorem periodBatch123_checked : periodBatch123.all checkCoveringLCM = true := by decide +kernel

private def periodBatch124 : List ℕ := [7373520, 7378560, 7403760, 7408800, 7413120]

private theorem periodBatch124_checked : periodBatch124.all checkCoveringLCM = true := by decide +kernel

private def periodBatch125 : List ℕ := [7418880, 7428960, 7439040, 7454160, 7459200]

private theorem periodBatch125_checked : periodBatch125.all checkCoveringLCM = true := by decide +kernel

private def periodBatch126 : List ℕ := [7469280]

private theorem periodBatch126_checked : periodBatch126.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch7 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨periodBatch108, periodBatch108_checked⟩,
    ⟨periodBatch109, periodBatch109_checked⟩,
    ⟨periodBatch110, periodBatch110_checked⟩,
    ⟨[6985440], by simpa using period6985440_checked⟩,
    ⟨periodBatch112, periodBatch112_checked⟩,
    ⟨periodBatch113, periodBatch113_checked⟩,
    ⟨periodBatch114, periodBatch114_checked⟩,
    ⟨periodBatch115, periodBatch115_checked⟩,
    ⟨periodBatch116, periodBatch116_checked⟩,
    ⟨periodBatch117, periodBatch117_checked⟩,
    ⟨periodBatch119, periodBatch119_checked⟩,
    ⟨periodBatch120, periodBatch120_checked⟩,
    ⟨periodBatch121, periodBatch121_checked⟩,
    ⟨[7318080], by simpa using period7318080_checked⟩,
    ⟨periodBatch123, periodBatch123_checked⟩,
    ⟨periodBatch124, periodBatch124_checked⟩,
    ⟨periodBatch125, periodBatch125_checked⟩,
    ⟨periodBatch126, periodBatch126_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
