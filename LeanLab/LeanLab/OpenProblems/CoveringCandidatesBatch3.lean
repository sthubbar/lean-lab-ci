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

private def period4989600Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 100, 108, 112, 126, 150, 162, 180, 198, 210, 240, 270, 280, 330, 336, 352, 378, 396, 400, 420, 432, 462, 540, 600, 616, 630, 660, 672, 700, 756, 810, 880, 990, 1008, 1050, 1200, 1296, 1320, 1620, 1782, 1800, 2016, 2160, 2268, 2310, 2376, 2520, 2592, 2800, 2970, 3168, 3300, 3360, 3696, 3850, 4050, 4158, 4200, 4620, 4950, 5280, 6300, 6480, 7128, 7392, 7560, 8100, 8316, 9240, 9900, 11550, 12600, 14850, 15120, 15400, 16632, 18480, 19800, 21600, 23760, 28350, 28512, 30240, 32400, 34650, 45360, 47520, 55440, 56700, 66528, 79200, 89100, 90720, 92400, 99792, 103950, 110880, 118800, 151200, 226800, 332640, 415800, 453600, 498960, 831600, 1247400, 4989600]

private theorem period4989600Pool_eq : coveringPool 4989600 = period4989600Pool := by decide +kernel

private theorem period4989600Branch3 :
    refute 4989600 (period4989600Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4989600Branch6 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch7 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch8 :
    refute 4989600 (period4989600Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch9 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch10 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch11 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch12 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch13 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch14 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch15 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch16 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4989600Branch17 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4989600Branch5 :
    refute 4989600 (period4989600Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4989600Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4989600Branch6
  · exact period4989600Branch7
  · exact period4989600Branch8
  · exact period4989600Branch9
  · exact period4989600Branch10
  · exact period4989600Branch11
  · exact period4989600Branch12
  · exact period4989600Branch13
  · exact period4989600Branch14
  · exact period4989600Branch15
  · exact period4989600Branch16
  · exact period4989600Branch17

private theorem period4989600Branch19 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch20 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch21 :
    refute 4989600 (period4989600Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch22 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch23 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch24 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch25 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch26 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch27 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch28 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4989600Branch29 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4989600Branch30 :
    refute 4989600 (period4989600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4989600Branch18 :
    refute 4989600 (period4989600Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4989600Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4989600Branch19
  · exact period4989600Branch20
  · exact period4989600Branch21
  · exact period4989600Branch22
  · exact period4989600Branch23
  · exact period4989600Branch24
  · exact period4989600Branch25
  · exact period4989600Branch26
  · exact period4989600Branch27
  · exact period4989600Branch28
  · exact period4989600Branch29
  · exact period4989600Branch30

private theorem period4989600Branch4 :
    refute 4989600 (period4989600Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4989600Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4989600Branch5
  · exact period4989600Branch18

private theorem period4989600Branch2 :
    refute 4989600 (period4989600Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4989600Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4989600Branch3
  · exact period4989600Branch4

private theorem period4989600Branch1 :
    refute 4989600 (period4989600Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4989600Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4989600Branch2

private theorem period4989600_checked : checkCoveringLCM 4989600 = true := by
  exact (congrArg (fun ds => refute 4989600 ds 1 [0]) period4989600Pool_eq).trans period4989600Branch1

private def periodBatch37 : List ℕ := [5019840, 5034960, 5040000]

private theorem periodBatch37_checked : periodBatch37.all checkCoveringLCM = true := by decide +kernel

private def period5045040Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 52, 60, 66, 70, 72, 78, 88, 112, 126, 130, 156, 180, 196, 198, 210, 240, 280, 312, 330, 336, 396, 420, 462, 490, 520, 546, 616, 630, 660, 858, 880, 882, 910, 936, 990, 1008, 1092, 1170, 1320, 1470, 1872, 2002, 2310, 2340, 2520, 2548, 2730, 2860, 3120, 3432, 3528, 3696, 3822, 4620, 5880, 6006, 6468, 6552, 7056, 8008, 8190, 8580, 8820, 9240, 10192, 10780, 11466, 15288, 16380, 18480, 20020, 20592, 21840, 25740, 25872, 30576, 32340, 35280, 36036, 42042, 48048, 51480, 55440, 57330, 65520, 72072, 76440, 77616, 97020, 114660, 120120, 126126, 129360, 140140, 180180, 229320, 252252, 336336, 388080, 420420, 560560, 840840, 1009008, 1261260, 2522520, 5045040]

private theorem period5045040Pool_eq : coveringPool 5045040 = period5045040Pool := by decide +kernel

private theorem period5045040Branch3 :
    refute 5045040 (period5045040Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5045040Branch6 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch7 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch8 :
    refute 5045040 (period5045040Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch9 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch10 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch11 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch12 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch13 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch14 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch15 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch16 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5045040Branch17 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5045040Branch5 :
    refute 5045040 (period5045040Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5045040Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5045040Branch6
  · exact period5045040Branch7
  · exact period5045040Branch8
  · exact period5045040Branch9
  · exact period5045040Branch10
  · exact period5045040Branch11
  · exact period5045040Branch12
  · exact period5045040Branch13
  · exact period5045040Branch14
  · exact period5045040Branch15
  · exact period5045040Branch16
  · exact period5045040Branch17

private theorem period5045040Branch19 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch20 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch21 :
    refute 5045040 (period5045040Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch22 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch23 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch24 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch25 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch26 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch27 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch28 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5045040Branch29 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5045040Branch30 :
    refute 5045040 (period5045040Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5045040Branch18 :
    refute 5045040 (period5045040Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5045040Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5045040Branch19
  · exact period5045040Branch20
  · exact period5045040Branch21
  · exact period5045040Branch22
  · exact period5045040Branch23
  · exact period5045040Branch24
  · exact period5045040Branch25
  · exact period5045040Branch26
  · exact period5045040Branch27
  · exact period5045040Branch28
  · exact period5045040Branch29
  · exact period5045040Branch30

private theorem period5045040Branch4 :
    refute 5045040 (period5045040Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5045040Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5045040Branch5
  · exact period5045040Branch18

private theorem period5045040Branch2 :
    refute 5045040 (period5045040Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5045040Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5045040Branch3
  · exact period5045040Branch4

private theorem period5045040Branch1 :
    refute 5045040 (period5045040Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5045040Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5045040Branch2

private theorem period5045040_checked : checkCoveringLCM 5045040 = true := by
  exact (congrArg (fun ds => refute 5045040 ds 1 [0]) period5045040Pool_eq).trans period5045040Branch1

private def periodBatch39 : List ℕ := [5065200, 5080320]

private theorem periodBatch39_checked : periodBatch39.all checkCoveringLCM = true := by decide +kernel

private def period5100480Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 60, 66, 70, 72, 88, 96, 112, 126, 138, 180, 192, 198, 210, 240, 276, 280, 330, 336, 352, 396, 420, 448, 460, 462, 576, 616, 630, 660, 672, 690, 828, 880, 966, 990, 1008, 1012, 1288, 1320, 1380, 1656, 1932, 2016, 2112, 2310, 2520, 2530, 3036, 3168, 3220, 3312, 3360, 3696, 4048, 4620, 4830, 5152, 5280, 5520, 6072, 6336, 7392, 7590, 9108, 9240, 9660, 10626, 11592, 13248, 16192, 16560, 18216, 18480, 20160, 36432, 45540, 51520, 55440, 70840, 85008, 91080, 92736, 106260, 110880, 121440, 212520, 231840, 318780, 340032, 364320, 510048, 850080, 1275120, 1700160]

private theorem period5100480Pool_eq : coveringPool 5100480 = period5100480Pool := by decide +kernel

private theorem period5100480Branch3 :
    refute 5100480 (period5100480Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5100480Branch5 :
    refute 5100480 (period5100480Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch7 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch8 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch9 :
    refute 5100480 (period5100480Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch10 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch11 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch12 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch13 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch14 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch15 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch16 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5100480Branch17 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5100480Branch18 :
    refute 5100480 (period5100480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5100480Branch6 :
    refute 5100480 (period5100480Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5100480Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5100480Branch7
  · exact period5100480Branch8
  · exact period5100480Branch9
  · exact period5100480Branch10
  · exact period5100480Branch11
  · exact period5100480Branch12
  · exact period5100480Branch13
  · exact period5100480Branch14
  · exact period5100480Branch15
  · exact period5100480Branch16
  · exact period5100480Branch17
  · exact period5100480Branch18

private theorem period5100480Branch4 :
    refute 5100480 (period5100480Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5100480Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5100480Branch5
  · exact period5100480Branch6

private theorem period5100480Branch2 :
    refute 5100480 (period5100480Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5100480Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5100480Branch3
  · exact period5100480Branch4

private theorem period5100480Branch1 :
    refute 5100480 (period5100480Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5100480Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5100480Branch2

private theorem period5100480_checked : checkCoveringLCM 5100480 = true := by
  exact (congrArg (fun ds => refute 5100480 ds 1 [0]) period5100480Pool_eq).trans period5100480Branch1

private def periodBatch41 : List ℕ := [5110560, 5115600, 5128200, 5140800]

private theorem periodBatch41_checked : periodBatch41.all checkCoveringLCM = true := by decide +kernel

private def periodBatch42 : List ℕ := [5148000, 5155920, 5166000, 5171040, 5176080]

private theorem periodBatch42_checked : periodBatch42.all checkCoveringLCM = true := by decide +kernel

private def periodBatch43 : List ℕ := [5183640, 5201280, 5211360, 5216400]

private theorem periodBatch43_checked : periodBatch43.all checkCoveringLCM = true := by decide +kernel

private def periodBatch44 : List ℕ := [5221440, 5239080]

private theorem periodBatch44_checked : periodBatch44.all checkCoveringLCM = true := by decide +kernel

private def periodBatch45 : List ℕ := [5241600, 5250960]

private theorem periodBatch45_checked : periodBatch45.all checkCoveringLCM = true := by decide +kernel

private def periodBatch46 : List ℕ := [5261760]

private theorem periodBatch46_checked : periodBatch46.all checkCoveringLCM = true := by decide +kernel

private def period5266800Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 100, 112, 126, 150, 180, 190, 198, 210, 228, 240, 280, 330, 336, 396, 400, 418, 420, 456, 462, 570, 600, 616, 630, 660, 700, 760, 880, 990, 1008, 1050, 1200, 1320, 1596, 1800, 1900, 2128, 2280, 2310, 2520, 2800, 2850, 2926, 3300, 3696, 3850, 4200, 4560, 4620, 4788, 4950, 5700, 6270, 6300, 6840, 8778, 9240, 9900, 11550, 11970, 12540, 12600, 13680, 15400, 18480, 19800, 30096, 34650, 39900, 41800, 43890, 47880, 53200, 55440, 62700, 79800, 92400, 105336, 117040, 119700, 131670, 175560, 219450, 292600, 351120, 478800, 526680, 658350, 1053360]

private theorem period5266800Pool_eq : coveringPool 5266800 = period5266800Pool := by decide +kernel

private theorem period5266800Branch3 :
    refute 5266800 (period5266800Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5266800Branch4 :
    refute 5266800 (period5266800Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period5266800Branch2 :
    refute 5266800 (period5266800Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5266800Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5266800Branch3
  · exact period5266800Branch4

private theorem period5266800Branch1 :
    refute 5266800 (period5266800Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5266800Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5266800Branch2

private theorem period5266800_checked : checkCoveringLCM 5266800 = true := by
  exact (congrArg (fun ds => refute 5266800 ds 1 [0]) period5266800Pool_eq).trans period5266800Branch1

private def periodBatch48 : List ℕ := [5282640, 5285280, 5292000, 5307120, 5312160]

private theorem periodBatch48_checked : periodBatch48.all checkCoveringLCM = true := by decide +kernel

private def period5322240Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 180, 192, 198, 210, 240, 256, 270, 280, 330, 336, 352, 378, 396, 420, 432, 448, 462, 540, 576, 616, 630, 640, 660, 672, 756, 768, 880, 990, 1008, 1152, 1320, 1408, 2016, 2112, 2160, 2310, 2376, 2520, 2688, 2970, 3168, 3360, 3456, 3696, 4158, 4480, 4620, 5280, 6336, 7392, 7560, 7680, 8316, 8640, 9240, 9856, 10752, 12096, 13440, 14080, 15120, 16632, 17920, 18480, 19008, 20160, 21120, 23040, 23760, 26880, 29568, 30240, 32256, 47520, 55440, 63360, 66528, 84480, 96768, 98560, 110880, 118272, 161280, 177408, 241920, 332640, 591360, 665280, 760320, 1064448, 1774080]

private theorem period5322240Pool_eq : coveringPool 5322240 = period5322240Pool := by decide +kernel

private theorem period5322240Branch3 :
    refute 5322240 (period5322240Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5322240Branch5 :
    refute 5322240 (period5322240Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch7 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch8 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch9 :
    refute 5322240 (period5322240Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch10 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch11 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch12 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch13 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch14 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch15 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch16 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5322240Branch17 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5322240Branch18 :
    refute 5322240 (period5322240Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5322240Branch6 :
    refute 5322240 (period5322240Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5322240Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5322240Branch7
  · exact period5322240Branch8
  · exact period5322240Branch9
  · exact period5322240Branch10
  · exact period5322240Branch11
  · exact period5322240Branch12
  · exact period5322240Branch13
  · exact period5322240Branch14
  · exact period5322240Branch15
  · exact period5322240Branch16
  · exact period5322240Branch17
  · exact period5322240Branch18

private theorem period5322240Branch4 :
    refute 5322240 (period5322240Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5322240Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5322240Branch5
  · exact period5322240Branch6

private theorem period5322240Branch2 :
    refute 5322240 (period5322240Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5322240Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5322240Branch3
  · exact period5322240Branch4

private theorem period5322240Branch1 :
    refute 5322240 (period5322240Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5322240Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5322240Branch2

private theorem period5322240_checked : checkCoveringLCM 5322240 = true := by
  exact (congrArg (fun ds => refute 5322240 ds 1 [0]) period5322240Pool_eq).trans period5322240Branch1

private def periodBatch50 : List ℕ := [5332320, 5342400, 5352480, 5353920, 5362560]

private theorem periodBatch50_checked : periodBatch50.all checkCoveringLCM = true := by decide +kernel

private def periodBatch51 : List ℕ := [5367600, 5372640, 5377680, 5382720, 5385600]

private theorem periodBatch51_checked : periodBatch51.all checkCoveringLCM = true := by decide +kernel

private def periodBatch52 : List ℕ := [5397840, 5405400, 5417280, 5433120]

private theorem periodBatch52_checked : periodBatch52.all checkCoveringLCM = true := by decide +kernel

private def periodBatch53 : List ℕ := [5438160, 5443200, 5448240, 5456880, 5464800]

private theorem periodBatch53_checked : periodBatch53.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch3 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨[4989600], by simpa using period4989600_checked⟩,
    ⟨periodBatch37, periodBatch37_checked⟩,
    ⟨[5045040], by simpa using period5045040_checked⟩,
    ⟨periodBatch39, periodBatch39_checked⟩,
    ⟨[5100480], by simpa using period5100480_checked⟩,
    ⟨periodBatch41, periodBatch41_checked⟩,
    ⟨periodBatch42, periodBatch42_checked⟩,
    ⟨periodBatch43, periodBatch43_checked⟩,
    ⟨periodBatch44, periodBatch44_checked⟩,
    ⟨periodBatch45, periodBatch45_checked⟩,
    ⟨periodBatch46, periodBatch46_checked⟩,
    ⟨[5266800], by simpa using period5266800_checked⟩,
    ⟨periodBatch48, periodBatch48_checked⟩,
    ⟨[5322240], by simpa using period5322240_checked⟩,
    ⟨periodBatch50, periodBatch50_checked⟩,
    ⟨periodBatch51, periodBatch51_checked⟩,
    ⟨periodBatch52, periodBatch52_checked⟩,
    ⟨periodBatch53, periodBatch53_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
