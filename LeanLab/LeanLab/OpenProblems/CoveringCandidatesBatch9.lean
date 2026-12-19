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

private def periodBatch145 : List ℕ := [7938000, 7963200, 7968240]

private theorem periodBatch145_checked : periodBatch145.all checkCoveringLCM = true := by decide +kernel

private def period7983360Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 162, 180, 192, 198, 210, 240, 256, 270, 280, 330, 336, 352, 378, 396, 420, 432, 448, 462, 540, 576, 616, 630, 640, 660, 672, 756, 768, 810, 880, 990, 1008, 1152, 1296, 1320, 1408, 1620, 1782, 2016, 2112, 2160, 2268, 2310, 2376, 2520, 2592, 2688, 2970, 3168, 3360, 3456, 3696, 4158, 4480, 4620, 5280, 6336, 6480, 7128, 7392, 7560, 8316, 8640, 9240, 9856, 10368, 12096, 13440, 14080, 15120, 16632, 18480, 19008, 20160, 21120, 23760, 26880, 28512, 29568, 30240, 45360, 47520, 55440, 63360, 66528, 72576, 90720, 98560, 99792, 103680, 110880, 177408, 228096, 241920, 285120, 332640, 498960, 665280, 725760, 1995840, 3991680, 7983360]

private theorem period7983360Pool_eq : coveringPool 7983360 = period7983360Pool := by decide +kernel

private theorem period7983360Branch3 :
    refute 7983360 (period7983360Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period7983360Branch6 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch7 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch8 :
    refute 7983360 (period7983360Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch9 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch10 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch11 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch12 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch13 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch14 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch15 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch16 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7983360Branch17 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7983360Branch5 :
    refute 7983360 (period7983360Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7983360Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7983360Branch6
  · exact period7983360Branch7
  · exact period7983360Branch8
  · exact period7983360Branch9
  · exact period7983360Branch10
  · exact period7983360Branch11
  · exact period7983360Branch12
  · exact period7983360Branch13
  · exact period7983360Branch14
  · exact period7983360Branch15
  · exact period7983360Branch16
  · exact period7983360Branch17

private theorem period7983360Branch19 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch20 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch21 :
    refute 7983360 (period7983360Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch22 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch23 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch24 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch25 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch26 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch27 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch28 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period7983360Branch29 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period7983360Branch30 :
    refute 7983360 (period7983360Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period7983360Branch18 :
    refute 7983360 (period7983360Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period7983360Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period7983360Branch19
  · exact period7983360Branch20
  · exact period7983360Branch21
  · exact period7983360Branch22
  · exact period7983360Branch23
  · exact period7983360Branch24
  · exact period7983360Branch25
  · exact period7983360Branch26
  · exact period7983360Branch27
  · exact period7983360Branch28
  · exact period7983360Branch29
  · exact period7983360Branch30

private theorem period7983360Branch4 :
    refute 7983360 (period7983360Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period7983360Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7983360Branch5
  · exact period7983360Branch18

private theorem period7983360Branch2 :
    refute 7983360 (period7983360Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period7983360Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period7983360Branch3
  · exact period7983360Branch4

private theorem period7983360Branch1 :
    refute 7983360 (period7983360Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period7983360Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period7983360Branch2

private theorem period7983360_checked : checkCoveringLCM 7983360 = true := by
  exact (congrArg (fun ds => refute 7983360 ds 1 [0]) period7983360Pool_eq).trans period7983360Branch1

private def periodBatch147 : List ℕ := [7993440, 7998480]

private theorem periodBatch147_checked : periodBatch147.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch9 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨periodBatch145, periodBatch145_checked⟩,
    ⟨[7983360], by simpa using period7983360_checked⟩,
    ⟨periodBatch147, periodBatch147_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
