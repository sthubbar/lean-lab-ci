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

private def periodBatch54 : List ℕ := [5483520, 5488560]

private theorem periodBatch54_checked : periodBatch54.all checkCoveringLCM = true := by decide +kernel

private def periodBatch55 : List ℕ := [5503680, 5512320]

private theorem periodBatch55_checked : periodBatch55.all checkCoveringLCM = true := by decide +kernel

private def periodBatch56 : List ℕ := [5518800, 5525520, 5533920]

private theorem periodBatch56_checked : periodBatch56.all checkCoveringLCM = true := by decide +kernel

private def period5544000Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 100, 112, 126, 150, 180, 192, 198, 210, 240, 250, 280, 330, 336, 352, 396, 400, 420, 448, 462, 576, 600, 616, 630, 660, 672, 700, 750, 880, 990, 1008, 1050, 1200, 1320, 1600, 1800, 2016, 2112, 2250, 2310, 2520, 2800, 3000, 3168, 3300, 3360, 3696, 3850, 4000, 4200, 4620, 4800, 4950, 5280, 5500, 6300, 6336, 7000, 7392, 9000, 9240, 9900, 10500, 11550, 12600, 14400, 15400, 18480, 19800, 20160, 21000, 24000, 28000, 33600, 34650, 38500, 55440, 57750, 79200, 88000, 92400, 100800, 110880, 126000, 132000, 154000, 198000, 231000, 252000, 346500, 396000, 504000, 693000, 1108800, 1386000, 5544000]

private theorem period5544000Pool_eq : coveringPool 5544000 = period5544000Pool := by decide +kernel

private theorem period5544000Branch3 :
    refute 5544000 (period5544000Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5544000Branch5 :
    refute 5544000 (period5544000Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch7 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch8 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch9 :
    refute 5544000 (period5544000Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch10 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch11 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch12 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch13 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch14 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch15 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch16 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5544000Branch17 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5544000Branch18 :
    refute 5544000 (period5544000Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5544000Branch6 :
    refute 5544000 (period5544000Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5544000Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5544000Branch7
  · exact period5544000Branch8
  · exact period5544000Branch9
  · exact period5544000Branch10
  · exact period5544000Branch11
  · exact period5544000Branch12
  · exact period5544000Branch13
  · exact period5544000Branch14
  · exact period5544000Branch15
  · exact period5544000Branch16
  · exact period5544000Branch17
  · exact period5544000Branch18

private theorem period5544000Branch4 :
    refute 5544000 (period5544000Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5544000Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5544000Branch5
  · exact period5544000Branch6

private theorem period5544000Branch2 :
    refute 5544000 (period5544000Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5544000Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5544000Branch3
  · exact period5544000Branch4

private theorem period5544000Branch1 :
    refute 5544000 (period5544000Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5544000Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5544000Branch2

private theorem period5544000_checked : checkCoveringLCM 5544000 = true := by
  exact (congrArg (fun ds => refute 5544000 ds 1 [0]) period5544000Pool_eq).trans period5544000Branch1

private def periodBatch58 : List ℕ := [5554080, 5559840, 5564160]

private theorem periodBatch58_checked : periodBatch58.all checkCoveringLCM = true := by decide +kernel

private def periodBatch59 : List ℕ := [5569200, 5579280]

private theorem periodBatch59_checked : periodBatch59.all checkCoveringLCM = true := by decide +kernel

private def periodBatch60 : List ℕ := [5594400, 5599440, 5624640, 5627160, 5634720]

private theorem periodBatch60_checked : periodBatch60.all checkCoveringLCM = true := by decide +kernel

private def periodBatch61 : List ℕ := [5644800]

private theorem periodBatch61_checked : periodBatch61.all checkCoveringLCM = true := by decide +kernel

private def period5654880Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 102, 108, 112, 126, 136, 180, 198, 210, 238, 240, 270, 280, 306, 330, 336, 352, 378, 396, 408, 420, 432, 462, 540, 612, 616, 630, 660, 672, 756, 880, 918, 952, 990, 1008, 1020, 1122, 1320, 1360, 1428, 1530, 1870, 2016, 2142, 2160, 2310, 2376, 2380, 2520, 2856, 2970, 3060, 3168, 3360, 3570, 3672, 3696, 4158, 4590, 4620, 5236, 5280, 6120, 6426, 6732, 7392, 7480, 7560, 8160, 8316, 9180, 9240, 9520, 10098, 10710, 12240, 12852, 14280, 15120, 16632, 16830, 17136, 18480, 22440, 23562, 23760, 24480, 29920, 30240, 34272, 36720, 42840, 47520, 52360, 53856, 55440, 66528, 70686, 73440, 78540, 94248, 100980, 110880, 117810, 128520, 157080, 161568, 201960, 209440, 235620, 257040, 269280, 314160, 332640, 471240, 514080, 565488, 942480, 5654880]

private theorem period5654880Pool_eq : coveringPool 5654880 = period5654880Pool := by decide +kernel

private theorem period5654880Branch3 :
    refute 5654880 (period5654880Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5654880Branch6 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch7 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch8 :
    refute 5654880 (period5654880Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch9 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch10 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch11 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch12 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch13 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch14 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch15 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch16 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5654880Branch17 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5654880Branch5 :
    refute 5654880 (period5654880Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5654880Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5654880Branch6
  · exact period5654880Branch7
  · exact period5654880Branch8
  · exact period5654880Branch9
  · exact period5654880Branch10
  · exact period5654880Branch11
  · exact period5654880Branch12
  · exact period5654880Branch13
  · exact period5654880Branch14
  · exact period5654880Branch15
  · exact period5654880Branch16
  · exact period5654880Branch17

private theorem period5654880Branch19 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch20 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch21 :
    refute 5654880 (period5654880Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch22 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch23 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch24 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch25 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch26 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch27 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch28 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5654880Branch29 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5654880Branch30 :
    refute 5654880 (period5654880Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5654880Branch18 :
    refute 5654880 (period5654880Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5654880Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5654880Branch19
  · exact period5654880Branch20
  · exact period5654880Branch21
  · exact period5654880Branch22
  · exact period5654880Branch23
  · exact period5654880Branch24
  · exact period5654880Branch25
  · exact period5654880Branch26
  · exact period5654880Branch27
  · exact period5654880Branch28
  · exact period5654880Branch29
  · exact period5654880Branch30

private theorem period5654880Branch4 :
    refute 5654880 (period5654880Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5654880Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5654880Branch5
  · exact period5654880Branch18

private theorem period5654880Branch2 :
    refute 5654880 (period5654880Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5654880Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5654880Branch3
  · exact period5654880Branch4

private theorem period5654880Branch1 :
    refute 5654880 (period5654880Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5654880Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5654880Branch2

private theorem period5654880_checked : checkCoveringLCM 5654880 = true := by
  exact (congrArg (fun ds => refute 5654880 ds 1 [0]) period5654880Pool_eq).trans period5654880Branch1

private def periodBatch63 : List ℕ := [5662800, 5670000, 5680080, 5682600, 5685120]

private theorem periodBatch63_checked : periodBatch63.all checkCoveringLCM = true := by decide +kernel

private def periodBatch64 : List ℕ := [5700240, 5702400, 5710320, 5715360, 5738040]

private theorem periodBatch64_checked : periodBatch64.all checkCoveringLCM = true := by decide +kernel

private def periodBatch65 : List ℕ := [5745600]

private theorem periodBatch65_checked : periodBatch65.all checkCoveringLCM = true := by decide +kernel

private def period5765760Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 52, 60, 66, 70, 72, 78, 88, 96, 112, 126, 130, 156, 180, 192, 198, 210, 240, 280, 312, 330, 336, 352, 396, 420, 448, 462, 520, 546, 576, 616, 630, 640, 660, 672, 858, 880, 910, 936, 990, 1008, 1092, 1152, 1170, 1248, 1320, 1408, 1872, 2002, 2016, 2080, 2112, 2310, 2340, 2520, 2688, 2730, 2860, 3120, 3168, 3360, 3432, 3696, 4480, 4620, 4992, 5280, 6006, 6336, 6552, 7392, 7488, 8008, 8190, 8580, 8736, 9240, 9856, 13440, 13728, 14560, 16380, 18480, 20020, 20160, 20592, 21120, 21840, 25740, 26208, 27456, 29568, 36036, 37440, 48048, 51480, 55440, 63360, 65520, 72072, 96096, 110880, 120120, 131040, 164736, 174720, 180180, 192192, 411840, 576576, 823680, 960960, 1153152, 1921920]

private theorem period5765760Pool_eq : coveringPool 5765760 = period5765760Pool := by decide +kernel

private theorem period5765760Branch3 :
    refute 5765760 (period5765760Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5765760Branch6 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch7 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch8 :
    refute 5765760 (period5765760Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch9 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch10 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch11 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch12 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch13 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch14 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch15 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch16 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5765760Branch17 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5765760Branch5 :
    refute 5765760 (period5765760Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5765760Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5765760Branch6
  · exact period5765760Branch7
  · exact period5765760Branch8
  · exact period5765760Branch9
  · exact period5765760Branch10
  · exact period5765760Branch11
  · exact period5765760Branch12
  · exact period5765760Branch13
  · exact period5765760Branch14
  · exact period5765760Branch15
  · exact period5765760Branch16
  · exact period5765760Branch17

private theorem period5765760Branch19 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch20 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch21 :
    refute 5765760 (period5765760Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch22 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch23 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch24 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch25 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch26 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch27 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch28 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5765760Branch29 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5765760Branch30 :
    refute 5765760 (period5765760Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5765760Branch18 :
    refute 5765760 (period5765760Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5765760Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5765760Branch19
  · exact period5765760Branch20
  · exact period5765760Branch21
  · exact period5765760Branch22
  · exact period5765760Branch23
  · exact period5765760Branch24
  · exact period5765760Branch25
  · exact period5765760Branch26
  · exact period5765760Branch27
  · exact period5765760Branch28
  · exact period5765760Branch29
  · exact period5765760Branch30

private theorem period5765760Branch4 :
    refute 5765760 (period5765760Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5765760Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5765760Branch5
  · exact period5765760Branch18

private theorem period5765760Branch2 :
    refute 5765760 (period5765760Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5765760Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5765760Branch3
  · exact period5765760Branch4

private theorem period5765760Branch1 :
    refute 5765760 (period5765760Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5765760Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5765760Branch2

private theorem period5765760_checked : checkCoveringLCM 5765760 = true := by
  exact (congrArg (fun ds => refute 5765760 ds 1 [0]) period5765760Pool_eq).trans period5765760Branch1

private def periodBatch67 : List ℕ := [5785920, 5796000, 5806080]

private theorem periodBatch67_checked : periodBatch67.all checkCoveringLCM = true := by decide +kernel

private def period5821200Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 100, 108, 112, 126, 150, 180, 196, 198, 210, 240, 270, 280, 330, 336, 378, 396, 400, 420, 432, 462, 490, 540, 600, 616, 630, 660, 700, 756, 880, 882, 990, 1008, 1050, 1200, 1320, 1470, 1800, 2160, 2310, 2376, 2520, 2646, 2800, 2970, 3300, 3528, 3696, 3850, 4158, 4200, 4620, 4950, 5880, 6300, 6468, 7056, 7350, 7560, 8316, 8820, 9240, 9900, 10780, 11550, 12600, 14850, 15120, 15400, 16632, 18480, 19800, 21168, 22050, 23760, 25872, 26950, 29400, 32340, 34650, 35280, 44100, 55440, 77616, 92400, 97020, 103950, 118800, 129360, 145530, 176400, 242550, 264600, 388080, 415800, 485100, 646800, 831600, 970200, 1455300, 1940400]

private theorem period5821200Pool_eq : coveringPool 5821200 = period5821200Pool := by decide +kernel

private theorem period5821200Branch3 :
    refute 5821200 (period5821200Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5821200Branch5 :
    refute 5821200 (period5821200Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch7 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch8 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch9 :
    refute 5821200 (period5821200Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch10 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch11 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch12 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch13 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch14 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch15 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch16 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5821200Branch17 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5821200Branch18 :
    refute 5821200 (period5821200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5821200Branch6 :
    refute 5821200 (period5821200Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5821200Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5821200Branch7
  · exact period5821200Branch8
  · exact period5821200Branch9
  · exact period5821200Branch10
  · exact period5821200Branch11
  · exact period5821200Branch12
  · exact period5821200Branch13
  · exact period5821200Branch14
  · exact period5821200Branch15
  · exact period5821200Branch16
  · exact period5821200Branch17
  · exact period5821200Branch18

private theorem period5821200Branch4 :
    refute 5821200 (period5821200Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5821200Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5821200Branch5
  · exact period5821200Branch6

private theorem period5821200Branch2 :
    refute 5821200 (period5821200Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5821200Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5821200Branch3
  · exact period5821200Branch4

private theorem period5821200Branch1 :
    refute 5821200 (period5821200Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5821200Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5821200Branch2

private theorem period5821200_checked : checkCoveringLCM 5821200 = true := by
  exact (congrArg (fun ds => refute 5821200 ds 1 [0]) period5821200Pool_eq).trans period5821200Branch1

private def periodBatch69 : List ℕ := [5826240, 5829120, 5831280, 5846400, 5866560]

private theorem periodBatch69_checked : periodBatch69.all checkCoveringLCM = true := by decide +kernel

private def periodBatch70 : List ℕ := [5868720, 5876640]

private theorem periodBatch70_checked : periodBatch70.all checkCoveringLCM = true := by decide +kernel

private def period5896800Pool : List ℕ := [4, 6, 10, 12, 16, 18, 28, 30, 36, 40, 42, 52, 60, 70, 72, 78, 96, 100, 108, 112, 126, 130, 150, 156, 162, 180, 210, 240, 270, 280, 312, 336, 378, 400, 420, 432, 520, 540, 546, 600, 630, 672, 700, 756, 810, 910, 936, 1008, 1050, 1092, 1170, 1200, 1248, 1296, 1300, 1620, 1800, 1872, 1950, 2016, 2080, 2160, 2268, 2340, 2520, 2592, 2730, 2800, 3120, 3360, 3510, 4050, 4200, 5850, 6300, 6480, 6552, 7560, 8100, 8190, 8736, 9828, 10530, 11700, 12600, 14560, 15120, 15600, 16380, 17550, 21060, 21600, 21840, 24570, 26208, 28080, 28350, 30240, 32400, 39312, 45360, 54600, 56700, 65520, 70200, 81900, 90720, 93600, 109200, 117936, 131040, 140400, 151200, 168480, 196560, 210600, 218400, 226800, 368550, 393120, 453600, 491400, 589680, 982800]

private theorem period5896800Pool_eq : coveringPool 5896800 = period5896800Pool := by decide +kernel

private theorem period5896800Branch3 :
    refute 5896800 (period5896800Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5896800Branch5 :
    refute 5896800 (period5896800Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch7 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch8 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch9 :
    refute 5896800 (period5896800Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch10 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch11 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch12 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch13 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch14 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch15 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch16 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5896800Branch17 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5896800Branch18 :
    refute 5896800 (period5896800Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5896800Branch6 :
    refute 5896800 (period5896800Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5896800Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5896800Branch7
  · exact period5896800Branch8
  · exact period5896800Branch9
  · exact period5896800Branch10
  · exact period5896800Branch11
  · exact period5896800Branch12
  · exact period5896800Branch13
  · exact period5896800Branch14
  · exact period5896800Branch15
  · exact period5896800Branch16
  · exact period5896800Branch17
  · exact period5896800Branch18

private theorem period5896800Branch4 :
    refute 5896800 (period5896800Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5896800Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5896800Branch5
  · exact period5896800Branch6

private theorem period5896800Branch2 :
    refute 5896800 (period5896800Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5896800Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5896800Branch3
  · exact period5896800Branch4

private theorem period5896800Branch1 :
    refute 5896800 (period5896800Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5896800Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5896800Branch2

private theorem period5896800_checked : checkCoveringLCM 5896800 = true := by
  exact (congrArg (fun ds => refute 5896800 ds 1 [0]) period5896800Pool_eq).trans period5896800Branch1

def coveringPeriodBatch4 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨periodBatch54, periodBatch54_checked⟩,
    ⟨periodBatch55, periodBatch55_checked⟩,
    ⟨periodBatch56, periodBatch56_checked⟩,
    ⟨[5544000], by simpa using period5544000_checked⟩,
    ⟨periodBatch58, periodBatch58_checked⟩,
    ⟨periodBatch59, periodBatch59_checked⟩,
    ⟨periodBatch60, periodBatch60_checked⟩,
    ⟨periodBatch61, periodBatch61_checked⟩,
    ⟨[5654880], by simpa using period5654880_checked⟩,
    ⟨periodBatch63, periodBatch63_checked⟩,
    ⟨periodBatch64, periodBatch64_checked⟩,
    ⟨periodBatch65, periodBatch65_checked⟩,
    ⟨[5765760], by simpa using period5765760_checked⟩,
    ⟨periodBatch67, periodBatch67_checked⟩,
    ⟨[5821200], by simpa using period5821200_checked⟩,
    ⟨periodBatch69, periodBatch69_checked⟩,
    ⟨periodBatch70, periodBatch70_checked⟩,
    ⟨[5896800], by simpa using period5896800_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
