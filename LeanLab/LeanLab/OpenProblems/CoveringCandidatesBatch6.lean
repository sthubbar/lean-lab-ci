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

private def period6375600Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 60, 66, 70, 72, 88, 100, 112, 126, 138, 150, 180, 198, 210, 240, 276, 280, 330, 336, 396, 400, 420, 460, 462, 600, 616, 630, 660, 690, 700, 828, 880, 966, 990, 1008, 1012, 1050, 1150, 1200, 1288, 1320, 1380, 1656, 1800, 1932, 2310, 2520, 2530, 2800, 3036, 3220, 3300, 3312, 3696, 3850, 4048, 4200, 4620, 4830, 4950, 5520, 6072, 6300, 7590, 9108, 9240, 9660, 9900, 10626, 11550, 11592, 12600, 15400, 16560, 18216, 18480, 19800, 24150, 25300, 34650, 36432, 37950, 45540, 55440, 70840, 85008, 91080, 92400, 96600, 106260, 113850, 177100, 193200, 212520, 265650, 318780, 455400, 708400, 796950, 910800, 1062600, 1275120]

private theorem period6375600Pool_eq : coveringPool 6375600 = period6375600Pool := by decide +kernel

private theorem period6375600Branch3 :
    refute 6375600 (period6375600Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6375600Branch6 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch7 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch8 :
    refute 6375600 (period6375600Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch9 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch10 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch11 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch12 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch13 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch14 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch15 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch16 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period6375600Branch17 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period6375600Branch5 :
    refute 6375600 (period6375600Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period6375600Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period6375600Branch6
  · exact period6375600Branch7
  · exact period6375600Branch8
  · exact period6375600Branch9
  · exact period6375600Branch10
  · exact period6375600Branch11
  · exact period6375600Branch12
  · exact period6375600Branch13
  · exact period6375600Branch14
  · exact period6375600Branch15
  · exact period6375600Branch16
  · exact period6375600Branch17

private theorem period6375600Branch19 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch20 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch21 :
    refute 6375600 (period6375600Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch22 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch23 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch24 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch25 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch26 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch27 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch28 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period6375600Branch29 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period6375600Branch30 :
    refute 6375600 (period6375600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period6375600Branch18 :
    refute 6375600 (period6375600Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period6375600Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period6375600Branch19
  · exact period6375600Branch20
  · exact period6375600Branch21
  · exact period6375600Branch22
  · exact period6375600Branch23
  · exact period6375600Branch24
  · exact period6375600Branch25
  · exact period6375600Branch26
  · exact period6375600Branch27
  · exact period6375600Branch28
  · exact period6375600Branch29
  · exact period6375600Branch30

private theorem period6375600Branch4 :
    refute 6375600 (period6375600Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period6375600Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6375600Branch5
  · exact period6375600Branch18

private theorem period6375600Branch2 :
    refute 6375600 (period6375600Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6375600Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6375600Branch3
  · exact period6375600Branch4

private theorem period6375600Branch1 :
    refute 6375600 (period6375600Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6375600Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6375600Branch2

private theorem period6375600_checked : checkCoveringLCM 6375600 = true := by
  exact (congrArg (fun ds => refute 6375600 ds 1 [0]) period6375600Pool_eq).trans period6375600Branch1

private def periodBatch91 : List ℕ := [6383520, 6410880, 6415200, 6420960, 6426000]

private theorem periodBatch91_checked : periodBatch91.all checkCoveringLCM = true := by decide +kernel

private def period6431040Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 58, 60, 66, 70, 72, 88, 96, 112, 126, 180, 192, 198, 210, 232, 240, 280, 330, 336, 348, 352, 396, 420, 448, 462, 522, 576, 616, 630, 660, 672, 880, 928, 990, 1008, 1276, 1320, 1740, 2016, 2088, 2112, 2310, 2436, 2520, 3168, 3190, 3360, 3696, 4176, 4620, 5280, 5568, 5742, 6090, 6336, 6960, 7308, 7392, 8352, 8932, 9240, 9280, 13398, 13920, 15312, 18480, 19140, 19488, 20160, 28710, 35728, 36540, 38280, 38976, 41760, 53592, 55440, 76560, 91872, 97440, 110880, 116928, 133980, 146160, 200970, 214368, 229680, 267960, 321552, 357280, 1071840, 1286208, 3215520, 6431040]

private theorem period6431040Pool_eq : coveringPool 6431040 = period6431040Pool := by decide +kernel

private theorem period6431040Branch3 :
    refute 6431040 (period6431040Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6431040Branch4 :
    refute 6431040 (period6431040Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period6431040Branch2 :
    refute 6431040 (period6431040Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6431040Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6431040Branch3
  · exact period6431040Branch4

private theorem period6431040Branch1 :
    refute 6431040 (period6431040Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6431040Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6431040Branch2

private theorem period6431040_checked : checkCoveringLCM 6431040 = true := by
  exact (congrArg (fun ds => refute 6431040 ds 1 [0]) period6431040Pool_eq).trans period6431040Branch1

private def periodBatch93 : List ℕ := [6441120, 6451200, 6462720, 6471360]

private theorem periodBatch93_checked : periodBatch93.all checkCoveringLCM = true := by decide +kernel

private def period6486480Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 52, 60, 66, 70, 72, 78, 88, 108, 112, 126, 130, 156, 162, 180, 198, 210, 240, 270, 280, 312, 330, 336, 378, 396, 420, 432, 462, 520, 540, 546, 616, 630, 660, 756, 810, 858, 880, 910, 936, 990, 1008, 1092, 1170, 1296, 1320, 1620, 1782, 1872, 2002, 2160, 2268, 2310, 2340, 2376, 2520, 2730, 2860, 2970, 3120, 3432, 3510, 3696, 4158, 4620, 6006, 6480, 6552, 7128, 7560, 7722, 8008, 8190, 8316, 8580, 9240, 9828, 10530, 15120, 16380, 16632, 18480, 20020, 20592, 21060, 21840, 23166, 23760, 24570, 25740, 28080, 36036, 38610, 39312, 45360, 48048, 51480, 55440, 65520, 72072, 99792, 108108, 115830, 117936, 120120, 180180, 196560, 216216, 231660, 270270, 308880, 432432, 463320, 498960, 540540, 589680, 648648, 1297296, 1621620, 3243240]

private theorem period6486480Pool_eq : coveringPool 6486480 = period6486480Pool := by decide +kernel

private theorem period6486480Branch3 :
    refute 6486480 (period6486480Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6486480Branch6 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch7 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch8 :
    refute 6486480 (period6486480Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch9 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch10 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch11 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch12 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch13 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch14 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch15 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch16 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period6486480Branch17 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period6486480Branch5 :
    refute 6486480 (period6486480Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period6486480Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period6486480Branch6
  · exact period6486480Branch7
  · exact period6486480Branch8
  · exact period6486480Branch9
  · exact period6486480Branch10
  · exact period6486480Branch11
  · exact period6486480Branch12
  · exact period6486480Branch13
  · exact period6486480Branch14
  · exact period6486480Branch15
  · exact period6486480Branch16
  · exact period6486480Branch17

private theorem period6486480Branch19 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch20 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch21 :
    refute 6486480 (period6486480Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch22 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch23 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch24 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch25 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch26 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch27 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch28 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period6486480Branch29 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period6486480Branch30 :
    refute 6486480 (period6486480Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period6486480Branch18 :
    refute 6486480 (period6486480Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period6486480Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period6486480Branch19
  · exact period6486480Branch20
  · exact period6486480Branch21
  · exact period6486480Branch22
  · exact period6486480Branch23
  · exact period6486480Branch24
  · exact period6486480Branch25
  · exact period6486480Branch26
  · exact period6486480Branch27
  · exact period6486480Branch28
  · exact period6486480Branch29
  · exact period6486480Branch30

private theorem period6486480Branch4 :
    refute 6486480 (period6486480Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period6486480Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6486480Branch5
  · exact period6486480Branch18

private theorem period6486480Branch2 :
    refute 6486480 (period6486480Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6486480Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6486480Branch3
  · exact period6486480Branch4

private theorem period6486480Branch1 :
    refute 6486480 (period6486480Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6486480Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6486480Branch2

private theorem period6486480_checked : checkCoveringLCM 6486480 = true := by
  exact (congrArg (fun ds => refute 6486480 ds 1 [0]) period6486480Pool_eq).trans period6486480Branch1

private def periodBatch95 : List ℕ := [6491520, 6501600, 6511680, 6526800, 6531840]

private theorem periodBatch95_checked : periodBatch95.all checkCoveringLCM = true := by decide +kernel

private def periodBatch96 : List ℕ := [6541920]

private theorem periodBatch96_checked : periodBatch96.all checkCoveringLCM = true := by decide +kernel

private def periodBatch97 : List ℕ := [6552000, 6557760]

private theorem periodBatch97_checked : periodBatch97.all checkCoveringLCM = true := by decide +kernel

private def periodBatch98 : List ℕ := [6562080, 6577200, 6589440]

private theorem periodBatch98_checked : periodBatch98.all checkCoveringLCM = true := by decide +kernel

private def period6597360Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 102, 112, 126, 136, 180, 196, 198, 210, 238, 240, 280, 306, 330, 336, 396, 408, 420, 462, 490, 612, 616, 630, 660, 880, 882, 952, 990, 1008, 1020, 1122, 1320, 1360, 1428, 1470, 1530, 1666, 1870, 2142, 2310, 2380, 2520, 2856, 3060, 3528, 3570, 3696, 4620, 4998, 5236, 5880, 6120, 6468, 6732, 7056, 7480, 8820, 9240, 9520, 10710, 10780, 12240, 14280, 16660, 16830, 17136, 18480, 19992, 22440, 23562, 25872, 29988, 32340, 35280, 36652, 42840, 52360, 54978, 55440, 77616, 78540, 91630, 94248, 97020, 99960, 117810, 119952, 129360, 146608, 157080, 199920, 235620, 299880, 314160, 366520, 388080, 471240, 599760, 824670, 942480, 1319472, 1649340, 2199120, 3298680]

private theorem period6597360Pool_eq : coveringPool 6597360 = period6597360Pool := by decide +kernel

private theorem period6597360Branch3 :
    refute 6597360 (period6597360Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6597360Branch4 :
    refute 6597360 (period6597360Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period6597360Branch2 :
    refute 6597360 (period6597360Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6597360Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6597360Branch3
  · exact period6597360Branch4

private theorem period6597360Branch1 :
    refute 6597360 (period6597360Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6597360Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6597360Branch2

private theorem period6597360_checked : checkCoveringLCM 6597360 = true := by
  exact (congrArg (fun ds => refute 6597360 ds 1 [0]) period6597360Pool_eq).trans period6597360Branch1

private def periodBatch100 : List ℕ := [6607440, 6612480, 6617520, 6622560]

private theorem periodBatch100_checked : periodBatch100.all checkCoveringLCM = true := by decide +kernel

private def period6652800Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 100, 108, 112, 126, 150, 180, 192, 198, 210, 240, 270, 280, 330, 336, 352, 378, 396, 400, 420, 432, 448, 462, 540, 576, 600, 616, 630, 640, 660, 672, 700, 756, 880, 990, 1008, 1050, 1152, 1200, 1320, 1408, 1600, 1800, 2016, 2112, 2160, 2310, 2376, 2520, 2688, 2800, 2970, 3168, 3300, 3360, 3456, 3696, 3850, 4158, 4200, 4480, 4620, 4800, 4950, 5280, 6300, 6336, 7392, 7560, 8316, 8640, 9240, 9600, 9856, 9900, 11550, 12096, 12600, 13440, 14400, 14850, 15120, 15400, 16632, 18480, 19008, 19800, 20160, 21120, 21600, 23760, 29568, 30240, 33600, 34650, 35200, 43200, 47520, 55440, 63360, 66528, 79200, 92400, 100800, 103950, 105600, 110880, 118800, 151200, 201600, 316800, 332640, 415800, 604800, 665280, 739200, 831600, 950400, 1108800, 6652800]

private theorem period6652800Pool_eq : coveringPool 6652800 = period6652800Pool := by decide +kernel

private theorem period6652800Branch3 :
    refute 6652800 (period6652800Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6652800Branch6 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch7 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch8 :
    refute 6652800 (period6652800Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch9 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch10 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch11 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch12 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch13 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch14 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch15 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch16 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period6652800Branch17 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period6652800Branch5 :
    refute 6652800 (period6652800Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period6652800Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period6652800Branch6
  · exact period6652800Branch7
  · exact period6652800Branch8
  · exact period6652800Branch9
  · exact period6652800Branch10
  · exact period6652800Branch11
  · exact period6652800Branch12
  · exact period6652800Branch13
  · exact period6652800Branch14
  · exact period6652800Branch15
  · exact period6652800Branch16
  · exact period6652800Branch17

private theorem period6652800Branch19 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch20 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch21 :
    refute 6652800 (period6652800Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch22 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch23 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch24 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch25 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch26 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch27 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch28 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period6652800Branch29 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period6652800Branch30 :
    refute 6652800 (period6652800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period6652800Branch18 :
    refute 6652800 (period6652800Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period6652800Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period6652800Branch19
  · exact period6652800Branch20
  · exact period6652800Branch21
  · exact period6652800Branch22
  · exact period6652800Branch23
  · exact period6652800Branch24
  · exact period6652800Branch25
  · exact period6652800Branch26
  · exact period6652800Branch27
  · exact period6652800Branch28
  · exact period6652800Branch29
  · exact period6652800Branch30

private theorem period6652800Branch4 :
    refute 6652800 (period6652800Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period6652800Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6652800Branch5
  · exact period6652800Branch18

private theorem period6652800Branch2 :
    refute 6652800 (period6652800Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6652800Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6652800Branch3
  · exact period6652800Branch4

private theorem period6652800Branch1 :
    refute 6652800 (period6652800Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6652800Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6652800Branch2

private theorem period6652800_checked : checkCoveringLCM 6652800 = true := by
  exact (congrArg (fun ds => refute 6652800 ds 1 [0]) period6652800Pool_eq).trans period6652800Branch1

private def period6683040Pool : List ℕ := [4, 6, 10, 12, 16, 18, 28, 30, 36, 40, 42, 52, 60, 70, 72, 78, 96, 102, 108, 112, 126, 130, 136, 156, 180, 210, 238, 240, 270, 280, 306, 312, 336, 378, 408, 420, 432, 442, 520, 540, 546, 612, 630, 672, 756, 910, 918, 936, 952, 1008, 1020, 1092, 1170, 1248, 1326, 1360, 1428, 1530, 1872, 2016, 2080, 2142, 2160, 2340, 2380, 2520, 2730, 2856, 3060, 3120, 3360, 3510, 3570, 3672, 4420, 4590, 6120, 6426, 6552, 7560, 8160, 8190, 8736, 9180, 9282, 9520, 9828, 10710, 12240, 12376, 12852, 14280, 14560, 15120, 15912, 16380, 17136, 17680, 19890, 21840, 23868, 24480, 24570, 26208, 27846, 28080, 30240, 30940, 34272, 36720, 39312, 42840, 46410, 47736, 59670, 63648, 65520, 73440, 74256, 79560, 92820, 128520, 131040, 148512, 167076, 185640, 196560, 222768, 238680, 257040, 371280, 393120, 417690, 445536, 477360, 514080, 954720, 1336608, 1670760, 2227680]

private theorem period6683040Pool_eq : coveringPool 6683040 = period6683040Pool := by decide +kernel

private theorem period6683040Branch3 :
    refute 6683040 (period6683040Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6683040Branch5 :
    refute 6683040 (period6683040Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6683040Branch6 :
    refute 6683040 (period6683040Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6683040Branch4 :
    refute 6683040 (period6683040Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period6683040Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6683040Branch5
  · exact period6683040Branch6

private theorem period6683040Branch2 :
    refute 6683040 (period6683040Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6683040Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6683040Branch3
  · exact period6683040Branch4

private theorem period6683040Branch1 :
    refute 6683040 (period6683040Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6683040Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6683040Branch2

private theorem period6683040_checked : checkCoveringLCM 6683040 = true := by
  exact (congrArg (fun ds => refute 6683040 ds 1 [0]) period6683040Pool_eq).trans period6683040Branch1

private def periodBatch103 : List ℕ := [6692400, 6703200, 6708240, 6713280, 6723360]

private theorem periodBatch103_checked : periodBatch103.all checkCoveringLCM = true := by decide +kernel

private def periodBatch104 : List ℕ := [6726720, 6728400, 6732000, 6748560, 6753600]

private theorem periodBatch104_checked : periodBatch104.all checkCoveringLCM = true := by decide +kernel

private def periodBatch105 : List ℕ := [6763680, 6771600, 6773760, 6781320, 6795360]

private theorem periodBatch105_checked : periodBatch105.all checkCoveringLCM = true := by decide +kernel

private def periodBatch106 : List ℕ := [6804000, 6814080, 6819120, 6834240]

private theorem periodBatch106_checked : periodBatch106.all checkCoveringLCM = true := by decide +kernel

private def periodBatch107 : List ℕ := [6846840, 6854400, 6874560]

private theorem periodBatch107_checked : periodBatch107.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch6 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨[6375600], by simpa using period6375600_checked⟩,
    ⟨periodBatch91, periodBatch91_checked⟩,
    ⟨[6431040], by simpa using period6431040_checked⟩,
    ⟨periodBatch93, periodBatch93_checked⟩,
    ⟨[6486480], by simpa using period6486480_checked⟩,
    ⟨periodBatch95, periodBatch95_checked⟩,
    ⟨periodBatch96, periodBatch96_checked⟩,
    ⟨periodBatch97, periodBatch97_checked⟩,
    ⟨periodBatch98, periodBatch98_checked⟩,
    ⟨[6597360], by simpa using period6597360_checked⟩,
    ⟨periodBatch100, periodBatch100_checked⟩,
    ⟨[6652800], by simpa using period6652800_checked⟩,
    ⟨[6683040], by simpa using period6683040_checked⟩,
    ⟨periodBatch103, periodBatch103_checked⟩,
    ⟨periodBatch104, periodBatch104_checked⟩,
    ⟨periodBatch105, periodBatch105_checked⟩,
    ⟨periodBatch106, periodBatch106_checked⟩,
    ⟨periodBatch107, periodBatch107_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
