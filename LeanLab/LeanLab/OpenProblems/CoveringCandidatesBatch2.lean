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

private def periodBatch18 : List ℕ := [4520880, 4530240]

private theorem periodBatch18_checked : periodBatch18.all checkCoveringLCM = true := by decide +kernel

private def periodBatch19 : List ℕ := [4536000, 4541040, 4546080, 4554000, 4564560]

private theorem periodBatch19_checked : periodBatch19.all checkCoveringLCM = true := by decide +kernel

private def periodBatch20 : List ℕ := [4573800, 4586400]

private theorem periodBatch20_checked : periodBatch20.all checkCoveringLCM = true := by decide +kernel

private def periodBatch21 : List ℕ := [4593600, 4596480, 4601520, 4611600, 4626720]

private theorem periodBatch21_checked : periodBatch21.all checkCoveringLCM = true := by decide +kernel

private def periodBatch22 : List ℕ := [4633200, 4636800, 4651920]

private theorem periodBatch22_checked : periodBatch22.all checkCoveringLCM = true := by decide +kernel

private def period4656960Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 180, 192, 196, 198, 210, 240, 270, 280, 330, 336, 352, 378, 396, 420, 432, 448, 462, 490, 540, 576, 616, 630, 660, 672, 756, 880, 882, 990, 1008, 1320, 1470, 2016, 2112, 2160, 2310, 2376, 2520, 2646, 2970, 3136, 3168, 3360, 3528, 3696, 4158, 4620, 5280, 5880, 6336, 6468, 7056, 7392, 7560, 7840, 8316, 8640, 8820, 9240, 10780, 12096, 15120, 16632, 18480, 19008, 20160, 21168, 23760, 25872, 30240, 32340, 35280, 42336, 47040, 47520, 55440, 66528, 77616, 84672, 97020, 110880, 129360, 141120, 145530, 211680, 258720, 332640, 388080, 665280, 776160]

private theorem period4656960Pool_eq : coveringPool 4656960 = period4656960Pool := by decide +kernel

private theorem period4656960Branch3 :
    refute 4656960 (period4656960Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4656960Branch5 :
    refute 4656960 (period4656960Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch7 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch8 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch9 :
    refute 4656960 (period4656960Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch10 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch11 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch12 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch13 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch14 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch15 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch16 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4656960Branch17 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4656960Branch18 :
    refute 4656960 (period4656960Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4656960Branch6 :
    refute 4656960 (period4656960Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4656960Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4656960Branch7
  · exact period4656960Branch8
  · exact period4656960Branch9
  · exact period4656960Branch10
  · exact period4656960Branch11
  · exact period4656960Branch12
  · exact period4656960Branch13
  · exact period4656960Branch14
  · exact period4656960Branch15
  · exact period4656960Branch16
  · exact period4656960Branch17
  · exact period4656960Branch18

private theorem period4656960Branch4 :
    refute 4656960 (period4656960Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4656960Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4656960Branch5
  · exact period4656960Branch6

private theorem period4656960Branch2 :
    refute 4656960 (period4656960Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4656960Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4656960Branch3
  · exact period4656960Branch4

private theorem period4656960Branch1 :
    refute 4656960 (period4656960Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4656960Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4656960Branch2

private theorem period4656960_checked : checkCoveringLCM 4656960 = true := by
  exact (congrArg (fun ds => refute 4656960 ds 1 [0]) period4656960Pool_eq).trans period4656960Branch1

private def periodBatch24 : List ℕ := [4662000, 4677120, 4684680, 4687200]

private theorem periodBatch24_checked : periodBatch24.all checkCoveringLCM = true := by decide +kernel

private def period4712400Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 100, 102, 112, 126, 136, 150, 180, 198, 210, 238, 240, 280, 306, 330, 336, 396, 400, 408, 420, 462, 600, 612, 616, 630, 660, 700, 880, 952, 990, 1008, 1020, 1050, 1122, 1200, 1320, 1360, 1428, 1530, 1800, 1870, 2142, 2310, 2380, 2520, 2550, 2800, 2856, 3060, 3300, 3570, 3696, 3850, 4200, 4620, 4950, 5100, 5236, 6120, 6300, 6732, 7480, 9240, 9520, 9900, 10710, 11550, 12240, 12600, 14280, 15400, 16830, 17136, 17850, 18480, 18700, 19800, 22440, 23562, 23800, 28050, 34650, 42840, 52360, 53550, 55440, 56100, 78540, 92400, 94248, 107100, 117810, 157080, 224400, 235620, 314160, 336600, 428400, 471240, 673200, 942480, 1178100, 2356200]

private theorem period4712400Pool_eq : coveringPool 4712400 = period4712400Pool := by decide +kernel

private theorem period4712400Branch3 :
    refute 4712400 (period4712400Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4712400Branch6 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch7 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch8 :
    refute 4712400 (period4712400Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch9 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch10 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch11 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch12 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch13 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch14 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch15 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch16 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4712400Branch17 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4712400Branch5 :
    refute 4712400 (period4712400Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4712400Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4712400Branch6
  · exact period4712400Branch7
  · exact period4712400Branch8
  · exact period4712400Branch9
  · exact period4712400Branch10
  · exact period4712400Branch11
  · exact period4712400Branch12
  · exact period4712400Branch13
  · exact period4712400Branch14
  · exact period4712400Branch15
  · exact period4712400Branch16
  · exact period4712400Branch17

private theorem period4712400Branch19 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch20 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch21 :
    refute 4712400 (period4712400Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch22 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch23 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch24 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch25 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch26 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch27 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch28 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4712400Branch29 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4712400Branch30 :
    refute 4712400 (period4712400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4712400Branch18 :
    refute 4712400 (period4712400Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4712400Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4712400Branch19
  · exact period4712400Branch20
  · exact period4712400Branch21
  · exact period4712400Branch22
  · exact period4712400Branch23
  · exact period4712400Branch24
  · exact period4712400Branch25
  · exact period4712400Branch26
  · exact period4712400Branch27
  · exact period4712400Branch28
  · exact period4712400Branch29
  · exact period4712400Branch30

private theorem period4712400Branch4 :
    refute 4712400 (period4712400Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4712400Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4712400Branch5
  · exact period4712400Branch18

private theorem period4712400Branch2 :
    refute 4712400 (period4712400Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4712400Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4712400Branch3
  · exact period4712400Branch4

private theorem period4712400Branch1 :
    refute 4712400 (period4712400Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4712400Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4712400Branch2

private theorem period4712400_checked : checkCoveringLCM 4712400 = true := by
  exact (congrArg (fun ds => refute 4712400 ds 1 [0]) period4712400Pool_eq).trans period4712400Branch1

private def periodBatch26 : List ℕ := [4717440, 4736160]

private theorem periodBatch26_checked : periodBatch26.all checkCoveringLCM = true := by decide +kernel

private def periodBatch27 : List ℕ := [4737600, 4740120, 4752000, 4752720, 4762800]

private theorem periodBatch27_checked : periodBatch27.all checkCoveringLCM = true := by decide +kernel

private def periodBatch28 : List ℕ := [4767840, 4777920, 4782960, 4788000, 4798080]

private theorem periodBatch28_checked : periodBatch28.all checkCoveringLCM = true := by decide +kernel

private def periodBatch29 : List ℕ := [4804800, 4808160]

private theorem periodBatch29_checked : periodBatch29.all checkCoveringLCM = true := by decide +kernel

private def period4823280Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 58, 60, 66, 70, 72, 88, 108, 112, 126, 180, 198, 210, 232, 240, 270, 280, 330, 336, 348, 378, 396, 420, 432, 462, 522, 540, 616, 630, 660, 756, 880, 990, 1008, 1276, 1320, 1566, 1740, 2088, 2160, 2310, 2376, 2436, 2520, 2970, 3190, 3696, 4158, 4176, 4620, 5742, 6090, 6960, 7308, 7560, 8316, 8932, 9240, 13398, 15120, 15312, 15660, 16632, 18480, 19140, 23760, 28710, 31320, 35728, 36540, 38280, 53592, 55440, 76560, 86130, 87696, 109620, 133980, 146160, 200970, 229680, 267960, 321552, 689040, 964656, 2411640]

private theorem period4823280Pool_eq : coveringPool 4823280 = period4823280Pool := by decide +kernel

private theorem period4823280Branch3 :
    refute 4823280 (period4823280Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4823280Branch4 :
    refute 4823280 (period4823280Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period4823280Branch2 :
    refute 4823280 (period4823280Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4823280Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4823280Branch3
  · exact period4823280Branch4

private theorem period4823280Branch1 :
    refute 4823280 (period4823280Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4823280Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4823280Branch2

private theorem period4823280_checked : checkCoveringLCM 4823280 = true := by
  exact (congrArg (fun ds => refute 4823280 ds 1 [0]) period4823280Pool_eq).trans period4823280Branch1

private def periodBatch31 : List ℕ := [4838400, 4847040, 4848480, 4851000, 4868640]

private theorem periodBatch31_checked : periodBatch31.all checkCoveringLCM = true := by decide +kernel

private def periodBatch32 : List ℕ := [4878720, 4883760, 4898880]

private theorem periodBatch32_checked : periodBatch32.all checkCoveringLCM = true := by decide +kernel

private def periodBatch33 : List ℕ := [4914000, 4918320]

private theorem periodBatch33_checked : periodBatch33.all checkCoveringLCM = true := by decide +kernel

private def periodBatch34 : List ℕ := [4934160, 4939200, 4942080, 4959360, 4969440]

private theorem periodBatch34_checked : periodBatch34.all checkCoveringLCM = true := by decide +kernel

private def periodBatch35 : List ℕ := [4979520, 4984560]

private theorem periodBatch35_checked : periodBatch35.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch2 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨periodBatch18, periodBatch18_checked⟩,
    ⟨periodBatch19, periodBatch19_checked⟩,
    ⟨periodBatch20, periodBatch20_checked⟩,
    ⟨periodBatch21, periodBatch21_checked⟩,
    ⟨periodBatch22, periodBatch22_checked⟩,
    ⟨[4656960], by simpa using period4656960_checked⟩,
    ⟨periodBatch24, periodBatch24_checked⟩,
    ⟨[4712400], by simpa using period4712400_checked⟩,
    ⟨periodBatch26, periodBatch26_checked⟩,
    ⟨periodBatch27, periodBatch27_checked⟩,
    ⟨periodBatch28, periodBatch28_checked⟩,
    ⟨periodBatch29, periodBatch29_checked⟩,
    ⟨[4823280], by simpa using period4823280_checked⟩,
    ⟨periodBatch31, periodBatch31_checked⟩,
    ⟨periodBatch32, periodBatch32_checked⟩,
    ⟨periodBatch33, periodBatch33_checked⟩,
    ⟨periodBatch34, periodBatch34_checked⟩,
    ⟨periodBatch35, periodBatch35_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
