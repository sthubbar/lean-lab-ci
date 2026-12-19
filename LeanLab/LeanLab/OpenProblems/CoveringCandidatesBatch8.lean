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

private def period7484400Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 100, 108, 112, 126, 150, 162, 180, 198, 210, 240, 270, 280, 330, 336, 378, 396, 400, 420, 432, 462, 486, 540, 600, 616, 630, 660, 700, 756, 810, 880, 990, 1008, 1050, 1200, 1296, 1320, 1620, 1782, 1800, 2160, 2268, 2310, 2376, 2520, 2800, 2970, 3300, 3696, 3850, 3888, 4050, 4158, 4200, 4620, 4860, 4950, 5346, 6300, 6480, 7128, 7560, 8100, 8316, 9240, 9720, 9900, 11550, 12600, 14850, 15120, 15400, 16632, 17010, 18480, 19440, 19800, 23760, 26730, 28350, 32400, 34650, 37422, 45360, 55440, 56700, 68040, 89100, 92400, 99792, 103950, 106920, 118800, 149688, 170100, 187110, 213840, 226800, 267300, 340200, 415800, 498960, 534600, 680400, 748440, 831600, 1247400, 1496880, 3742200, 7484400]

private theorem period7484400Pool_eq : coveringPool 7484400 = period7484400Pool := by decide +kernel

private theorem period7484400Branch3 :
    refute 7484400 (period7484400Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7484400Branch6 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch7 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch8 :
    refute 7484400 (period7484400Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch9 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch10 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch11 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch12 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch13 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch14 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch15 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch16 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7484400Branch17 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7484400Branch5 :
    refute 7484400 (period7484400Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7484400Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7484400Branch6
  · exact period7484400Branch7
  · exact period7484400Branch8
  · exact period7484400Branch9
  · exact period7484400Branch10
  · exact period7484400Branch11
  · exact period7484400Branch12
  · exact period7484400Branch13
  · exact period7484400Branch14
  · exact period7484400Branch15
  · exact period7484400Branch16
  · exact period7484400Branch17

private theorem period7484400Branch19 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch20 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch21 :
    refute 7484400 (period7484400Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch22 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch23 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch24 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch25 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch26 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch27 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch28 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7484400Branch29 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7484400Branch30 :
    refute 7484400 (period7484400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7484400Branch18 :
    refute 7484400 (period7484400Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7484400Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7484400Branch19
  · exact period7484400Branch20
  · exact period7484400Branch21
  · exact period7484400Branch22
  · exact period7484400Branch23
  · exact period7484400Branch24
  · exact period7484400Branch25
  · exact period7484400Branch26
  · exact period7484400Branch27
  · exact period7484400Branch28
  · exact period7484400Branch29
  · exact period7484400Branch30

private theorem period7484400Branch4 :
    refute 7484400 (period7484400Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7484400Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7484400Branch5
  · exact period7484400Branch18

private theorem period7484400Branch2 :
    refute 7484400 (period7484400Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7484400Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7484400Branch3
  · exact period7484400Branch4

private theorem period7484400Branch1 :
    refute 7484400 (period7484400Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7484400Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7484400Branch2

private theorem period7484400_checked : checkCoveringLCM 7484400 = true := by
  exact (congrArg (fun ds => refute 7484400 ds 1 [0]) period7484400Pool_eq).trans period7484400Branch1

private def periodBatch128 : List ℕ := [7499520, 7529760]

private theorem periodBatch128_checked : periodBatch128.all checkCoveringLCM = true := by decide +kernel

private def period7534800Pool : List ℕ := [4, 6, 10, 12, 16, 18, 28, 30, 36, 40, 42, 46, 52, 60, 70, 72, 78, 100, 112, 126, 130, 138, 150, 156, 180, 210, 240, 276, 280, 312, 336, 400, 420, 460, 520, 546, 598, 600, 630, 690, 700, 828, 910, 936, 966, 1008, 1050, 1092, 1150, 1170, 1200, 1288, 1300, 1380, 1656, 1800, 1872, 1932, 1950, 2340, 2392, 2520, 2730, 2800, 3120, 3220, 3312, 4200, 4830, 5520, 5850, 5980, 6300, 6552, 7176, 8190, 8970, 9660, 11592, 11700, 12600, 14950, 15600, 16380, 16560, 21528, 21840, 24150, 25116, 44850, 54600, 62790, 65520, 71760, 81900, 89700, 96600, 104650, 107640, 109200, 150696, 167440, 193200, 358800, 418600, 502320, 538200, 627900, 1076400, 1255800, 2511600, 7534800]

private theorem period7534800Pool_eq : coveringPool 7534800 = period7534800Pool := by decide +kernel

private theorem period7534800Branch3 :
    refute 7534800 (period7534800Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7534800Branch4 :
    refute 7534800 (period7534800Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period7534800Branch2 :
    refute 7534800 (period7534800Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7534800Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7534800Branch3
  · exact period7534800Branch4

private theorem period7534800Branch1 :
    refute 7534800 (period7534800Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7534800Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7534800Branch2

private theorem period7534800_checked : checkCoveringLCM 7534800 = true := by
  exact (congrArg (fun ds => refute 7534800 ds 1 [0]) period7534800Pool_eq).trans period7534800Branch1

private def period7539840Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 102, 112, 126, 136, 180, 192, 198, 210, 238, 240, 280, 306, 330, 336, 352, 396, 408, 420, 448, 462, 576, 612, 616, 630, 640, 660, 672, 880, 952, 990, 1008, 1020, 1122, 1152, 1320, 1360, 1408, 1428, 1530, 1870, 2016, 2112, 2142, 2310, 2380, 2520, 2688, 2856, 3060, 3168, 3360, 3570, 3696, 4480, 4620, 5236, 5280, 5440, 6120, 6336, 6528, 6732, 7392, 7480, 8160, 9240, 9520, 9856, 10710, 11968, 12240, 13440, 14280, 15232, 16830, 17136, 18480, 20160, 21120, 22440, 23562, 24480, 29568, 29920, 34272, 42840, 45696, 52360, 53856, 55440, 63360, 71808, 78540, 83776, 94248, 107712, 110880, 117810, 137088, 157080, 209440, 235620, 269280, 314160, 359040, 471240, 538560, 837760, 942480, 2513280, 3769920, 7539840]

private theorem period7539840Pool_eq : coveringPool 7539840 = period7539840Pool := by decide +kernel

private theorem period7539840Branch3 :
    refute 7539840 (period7539840Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7539840Branch6 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch7 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch8 :
    refute 7539840 (period7539840Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch9 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch10 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch11 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch12 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch13 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch14 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch15 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch16 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7539840Branch17 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7539840Branch5 :
    refute 7539840 (period7539840Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7539840Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7539840Branch6
  · exact period7539840Branch7
  · exact period7539840Branch8
  · exact period7539840Branch9
  · exact period7539840Branch10
  · exact period7539840Branch11
  · exact period7539840Branch12
  · exact period7539840Branch13
  · exact period7539840Branch14
  · exact period7539840Branch15
  · exact period7539840Branch16
  · exact period7539840Branch17

private theorem period7539840Branch19 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch20 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch21 :
    refute 7539840 (period7539840Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch22 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch23 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch24 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch25 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch26 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch27 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch28 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7539840Branch29 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7539840Branch30 :
    refute 7539840 (period7539840Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7539840Branch18 :
    refute 7539840 (period7539840Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7539840Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7539840Branch19
  · exact period7539840Branch20
  · exact period7539840Branch21
  · exact period7539840Branch22
  · exact period7539840Branch23
  · exact period7539840Branch24
  · exact period7539840Branch25
  · exact period7539840Branch26
  · exact period7539840Branch27
  · exact period7539840Branch28
  · exact period7539840Branch29
  · exact period7539840Branch30

private theorem period7539840Branch4 :
    refute 7539840 (period7539840Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7539840Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7539840Branch5
  · exact period7539840Branch18

private theorem period7539840Branch2 :
    refute 7539840 (period7539840Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7539840Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7539840Branch3
  · exact period7539840Branch4

private theorem period7539840Branch1 :
    refute 7539840 (period7539840Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7539840Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7539840Branch2

private theorem period7539840_checked : checkCoveringLCM 7539840 = true := by
  exact (congrArg (fun ds => refute 7539840 ds 1 [0]) period7539840Pool_eq).trans period7539840Branch1

private def periodBatch131 : List ℕ := [7560000, 7567560, 7585200, 7595280, 7600320]

private theorem periodBatch131_checked : periodBatch131.all checkCoveringLCM = true := by decide +kernel

private def periodBatch132 : List ℕ := [7603200, 7619040, 7620480, 7635600]

private theorem periodBatch132_checked : periodBatch132.all checkCoveringLCM = true := by decide +kernel

private def period7650720Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 46, 60, 66, 70, 72, 88, 96, 108, 112, 126, 138, 180, 198, 210, 240, 270, 276, 280, 330, 336, 352, 378, 396, 420, 432, 460, 462, 540, 616, 630, 660, 672, 690, 756, 828, 880, 966, 990, 1008, 1012, 1288, 1320, 1380, 1656, 1932, 2016, 2160, 2310, 2376, 2520, 2530, 2970, 3036, 3168, 3220, 3312, 3360, 3696, 4048, 4158, 4620, 4830, 4968, 5152, 5280, 5520, 6072, 6210, 7392, 7560, 7590, 8316, 9108, 9240, 9660, 10626, 11592, 12420, 15120, 16560, 16632, 17388, 18216, 18480, 23760, 24840, 30240, 36432, 45540, 47520, 49680, 55440, 66528, 68310, 70840, 85008, 91080, 106260, 109296, 110880, 121440, 136620, 212520, 231840, 318780, 332640, 364320, 382536, 478170, 510048, 850080, 956340, 1092960, 1275120, 1912680]

private theorem period7650720Pool_eq : coveringPool 7650720 = period7650720Pool := by decide +kernel

private theorem period7650720Branch3 :
    refute 7650720 (period7650720Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7650720Branch6 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch7 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch8 :
    refute 7650720 (period7650720Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch9 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch10 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch11 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch12 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch13 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch14 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch15 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch16 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7650720Branch17 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7650720Branch5 :
    refute 7650720 (period7650720Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7650720Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7650720Branch6
  · exact period7650720Branch7
  · exact period7650720Branch8
  · exact period7650720Branch9
  · exact period7650720Branch10
  · exact period7650720Branch11
  · exact period7650720Branch12
  · exact period7650720Branch13
  · exact period7650720Branch14
  · exact period7650720Branch15
  · exact period7650720Branch16
  · exact period7650720Branch17

private theorem period7650720Branch19 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch20 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch21 :
    refute 7650720 (period7650720Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch22 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch23 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch24 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch25 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch26 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch27 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch28 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7650720Branch29 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7650720Branch30 :
    refute 7650720 (period7650720Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7650720Branch18 :
    refute 7650720 (period7650720Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7650720Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7650720Branch19
  · exact period7650720Branch20
  · exact period7650720Branch21
  · exact period7650720Branch22
  · exact period7650720Branch23
  · exact period7650720Branch24
  · exact period7650720Branch25
  · exact period7650720Branch26
  · exact period7650720Branch27
  · exact period7650720Branch28
  · exact period7650720Branch29
  · exact period7650720Branch30

private theorem period7650720Branch4 :
    refute 7650720 (period7650720Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7650720Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7650720Branch5
  · exact period7650720Branch18

private theorem period7650720Branch2 :
    refute 7650720 (period7650720Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7650720Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7650720Branch3
  · exact period7650720Branch4

private theorem period7650720Branch1 :
    refute 7650720 (period7650720Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7650720Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7650720Branch2

private theorem period7650720_checked : checkCoveringLCM 7650720 = true := by
  exact (congrArg (fun ds => refute 7650720 ds 1 [0]) period7650720Pool_eq).trans period7650720Branch1

private def periodBatch134 : List ℕ := [7660800, 7665840, 7674480, 7687680, 7706160]

private theorem periodBatch134_checked : periodBatch134.all checkCoveringLCM = true := by decide +kernel

private def periodBatch135 : List ℕ := [7711200, 7722000, 7731360, 7733880, 7741440]

private theorem periodBatch135_checked : periodBatch135.all checkCoveringLCM = true := by decide +kernel

private def periodBatch136 : List ℕ := [7756560]

private theorem periodBatch136_checked : periodBatch136.all checkCoveringLCM = true := by decide +kernel

private def period7761600Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 100, 112, 126, 150, 180, 192, 196, 198, 210, 240, 280, 330, 336, 352, 396, 400, 420, 448, 462, 490, 576, 600, 616, 630, 660, 672, 700, 880, 882, 990, 1008, 1050, 1200, 1320, 1470, 1600, 1800, 2016, 2112, 2310, 2520, 2800, 3136, 3168, 3300, 3360, 3528, 3696, 3850, 4200, 4620, 4800, 4950, 5280, 5880, 6300, 6336, 6468, 7056, 7350, 7392, 7840, 8820, 9240, 9900, 10780, 11550, 12600, 14400, 15400, 18480, 19800, 20160, 22050, 25872, 26950, 29400, 32340, 33600, 34650, 35280, 44100, 47040, 55440, 77616, 78400, 79200, 92400, 97020, 100800, 110880, 129360, 141120, 176400, 242550, 258720, 388080, 485100, 646800, 776160, 970200, 1108800, 1293600, 1940400, 3880800]

private theorem period7761600Pool_eq : coveringPool 7761600 = period7761600Pool := by decide +kernel

private theorem period7761600Branch3 :
    refute 7761600 (period7761600Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7761600Branch6 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch7 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch8 :
    refute 7761600 (period7761600Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch9 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch10 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch11 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch12 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch13 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch14 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch15 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch16 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7761600Branch17 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7761600Branch5 :
    refute 7761600 (period7761600Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7761600Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7761600Branch6
  · exact period7761600Branch7
  · exact period7761600Branch8
  · exact period7761600Branch9
  · exact period7761600Branch10
  · exact period7761600Branch11
  · exact period7761600Branch12
  · exact period7761600Branch13
  · exact period7761600Branch14
  · exact period7761600Branch15
  · exact period7761600Branch16
  · exact period7761600Branch17

private theorem period7761600Branch19 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch20 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch21 :
    refute 7761600 (period7761600Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch22 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch23 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch24 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch25 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch26 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch27 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch28 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7761600Branch29 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7761600Branch30 :
    refute 7761600 (period7761600Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7761600Branch18 :
    refute 7761600 (period7761600Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7761600Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7761600Branch19
  · exact period7761600Branch20
  · exact period7761600Branch21
  · exact period7761600Branch22
  · exact period7761600Branch23
  · exact period7761600Branch24
  · exact period7761600Branch25
  · exact period7761600Branch26
  · exact period7761600Branch27
  · exact period7761600Branch28
  · exact period7761600Branch29
  · exact period7761600Branch30

private theorem period7761600Branch4 :
    refute 7761600 (period7761600Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7761600Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7761600Branch5
  · exact period7761600Branch18

private theorem period7761600Branch2 :
    refute 7761600 (period7761600Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7761600Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7761600Branch3
  · exact period7761600Branch4

private theorem period7761600Branch1 :
    refute 7761600 (period7761600Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7761600Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7761600Branch2

private theorem period7761600_checked : checkCoveringLCM 7761600 = true := by
  exact (congrArg (fun ds => refute 7761600 ds 1 [0]) period7761600Pool_eq).trans period7761600Branch1

private def periodBatch138 : List ℕ := [7766640, 7786800, 7796880, 7801920, 7809120]

private theorem periodBatch138_checked : periodBatch138.all checkCoveringLCM = true := by decide +kernel

private def periodBatch139 : List ℕ := [7812000, 7817040, 7824960, 7832160, 7840800]

private theorem periodBatch139_checked : periodBatch139.all checkCoveringLCM = true := by decide +kernel

private def periodBatch140 : List ℕ := [7852320]

private theorem periodBatch140_checked : periodBatch140.all checkCoveringLCM = true := by decide +kernel

private def period7862400Pool : List ℕ := [4, 6, 10, 12, 16, 18, 28, 30, 36, 40, 42, 52, 60, 70, 72, 78, 96, 100, 108, 112, 126, 130, 150, 156, 180, 192, 210, 240, 270, 280, 312, 336, 378, 400, 420, 432, 448, 520, 540, 546, 576, 600, 630, 640, 672, 700, 756, 910, 936, 1008, 1050, 1092, 1152, 1170, 1200, 1248, 1300, 1600, 1800, 1872, 1950, 2016, 2080, 2160, 2340, 2520, 2688, 2730, 2800, 3120, 3360, 3456, 3510, 4200, 4480, 4800, 4992, 5850, 6300, 6552, 7488, 7560, 8190, 8640, 8736, 9600, 9828, 11700, 12096, 12600, 13440, 14400, 14560, 15120, 15600, 16380, 17550, 20160, 21600, 21840, 24570, 26208, 28080, 30240, 33600, 37440, 39312, 43200, 54600, 62400, 65520, 70200, 81900, 93600, 100800, 109200, 131040, 140400, 145600, 151200, 174720, 196560, 201600, 218400, 314496, 393120, 436800, 491400, 561600, 604800, 786240, 982800, 1123200, 1572480, 7862400]

private theorem period7862400Pool_eq : coveringPool 7862400 = period7862400Pool := by decide +kernel

private theorem period7862400Branch3 :
    refute 7862400 (period7862400Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7862400Branch6 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch7 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch8 :
    refute 7862400 (period7862400Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch9 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch10 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch11 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch12 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch13 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch14 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch15 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch16 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7862400Branch17 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7862400Branch5 :
    refute 7862400 (period7862400Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7862400Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7862400Branch6
  · exact period7862400Branch7
  · exact period7862400Branch8
  · exact period7862400Branch9
  · exact period7862400Branch10
  · exact period7862400Branch11
  · exact period7862400Branch12
  · exact period7862400Branch13
  · exact period7862400Branch14
  · exact period7862400Branch15
  · exact period7862400Branch16
  · exact period7862400Branch17

private theorem period7862400Branch19 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch20 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch21 :
    refute 7862400 (period7862400Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch22 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch23 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch24 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch25 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch26 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch27 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch28 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7862400Branch29 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7862400Branch30 :
    refute 7862400 (period7862400Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7862400Branch18 :
    refute 7862400 (period7862400Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7862400Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7862400Branch19
  · exact period7862400Branch20
  · exact period7862400Branch21
  · exact period7862400Branch22
  · exact period7862400Branch23
  · exact period7862400Branch24
  · exact period7862400Branch25
  · exact period7862400Branch26
  · exact period7862400Branch27
  · exact period7862400Branch28
  · exact period7862400Branch29
  · exact period7862400Branch30

private theorem period7862400Branch4 :
    refute 7862400 (period7862400Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7862400Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7862400Branch5
  · exact period7862400Branch18

private theorem period7862400Branch2 :
    refute 7862400 (period7862400Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7862400Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7862400Branch3
  · exact period7862400Branch4

private theorem period7862400Branch1 :
    refute 7862400 (period7862400Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7862400Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7862400Branch2

private theorem period7862400_checked : checkCoveringLCM 7862400 = true := by
  exact (congrArg (fun ds => refute 7862400 ds 1 [0]) period7862400Pool_eq).trans period7862400Branch1

private def periodBatch142 : List ℕ := [7872480, 7882560, 7892640, 7900200]

private theorem periodBatch142_checked : periodBatch142.all checkCoveringLCM = true := by decide +kernel

private def periodBatch143 : List ℕ := [7922880]

private theorem periodBatch143_checked : periodBatch143.all checkCoveringLCM = true := by decide +kernel

private def period7927920Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 52, 60, 66, 70, 72, 78, 88, 112, 126, 130, 156, 180, 198, 210, 240, 280, 312, 330, 336, 396, 420, 462, 520, 546, 616, 630, 660, 726, 858, 880, 910, 936, 990, 1008, 1092, 1170, 1320, 1452, 1872, 2002, 2178, 2310, 2340, 2520, 2730, 2860, 3120, 3388, 3432, 3630, 3696, 4356, 4620, 6006, 6552, 8008, 8190, 8580, 8712, 9240, 9438, 10890, 13552, 15730, 16380, 18480, 20020, 20592, 21840, 25168, 25410, 25740, 30492, 36036, 48048, 50820, 51480, 55440, 56628, 62920, 65520, 66066, 72072, 76230, 87120, 101640, 120120, 152460, 180180, 330330, 377520, 440440, 528528, 566280, 660660, 792792, 990990, 1132560, 2642640, 3963960]

private theorem period7927920Pool_eq : coveringPool 7927920 = period7927920Pool := by decide +kernel

private theorem period7927920Branch3 :
    refute 7927920 (period7927920Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7927920Branch5 :
    refute 7927920 (period7927920Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7927920Branch6 :
    refute 7927920 (period7927920Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7927920Branch4 :
    refute 7927920 (period7927920Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7927920Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7927920Branch5
  · exact period7927920Branch6

private theorem period7927920Branch2 :
    refute 7927920 (period7927920Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7927920Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7927920Branch3
  · exact period7927920Branch4

private theorem period7927920Branch1 :
    refute 7927920 (period7927920Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7927920Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7927920Branch2

private theorem period7927920_checked : checkCoveringLCM 7927920 = true := by
  exact (congrArg (fun ds => refute 7927920 ds 1 [0]) period7927920Pool_eq).trans period7927920Branch1

def coveringPeriodBatch8 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨[7484400], by simpa using period7484400_checked⟩,
    ⟨periodBatch128, periodBatch128_checked⟩,
    ⟨[7534800], by simpa using period7534800_checked⟩,
    ⟨[7539840], by simpa using period7539840_checked⟩,
    ⟨periodBatch131, periodBatch131_checked⟩,
    ⟨periodBatch132, periodBatch132_checked⟩,
    ⟨[7650720], by simpa using period7650720_checked⟩,
    ⟨periodBatch134, periodBatch134_checked⟩,
    ⟨periodBatch135, periodBatch135_checked⟩,
    ⟨periodBatch136, periodBatch136_checked⟩,
    ⟨[7761600], by simpa using period7761600_checked⟩,
    ⟨periodBatch138, periodBatch138_checked⟩,
    ⟨periodBatch139, periodBatch139_checked⟩,
    ⟨periodBatch140, periodBatch140_checked⟩,
    ⟨[7862400], by simpa using period7862400_checked⟩,
    ⟨periodBatch142, periodBatch142_checked⟩,
    ⟨periodBatch143, periodBatch143_checked⟩,
    ⟨[7927920], by simpa using period7927920_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
