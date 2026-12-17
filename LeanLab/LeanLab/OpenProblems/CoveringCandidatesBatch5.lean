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

private def periodBatch72 : List ℕ := [5911920, 5927040, 5932080, 5947200, 5962320]

private theorem periodBatch72_checked : periodBatch72.all checkCoveringLCM = true := by decide +kernel

private def periodBatch73 : List ℕ := [5971680, 5972400]

private theorem periodBatch73_checked : periodBatch73.all checkCoveringLCM = true := by decide +kernel

private def period5987520Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 162, 180, 192, 198, 210, 240, 270, 280, 330, 336, 352, 378, 396, 420, 432, 448, 462, 486, 540, 576, 616, 630, 660, 672, 756, 810, 880, 990, 1008, 1296, 1320, 1620, 1782, 2016, 2112, 2160, 2268, 2310, 2376, 2520, 2592, 2970, 3168, 3360, 3696, 3888, 4158, 4620, 4860, 5280, 5346, 6336, 6480, 7128, 7392, 7560, 8316, 8640, 9240, 9720, 12096, 15120, 16632, 17010, 18480, 19008, 19440, 20160, 23760, 26730, 28512, 30240, 37422, 45360, 47520, 55440, 66528, 68040, 77760, 90720, 99792, 106920, 110880, 149688, 187110, 213840, 285120, 332640, 427680, 498960, 665280, 748440, 1496880, 1995840]

private theorem period5987520Pool_eq : coveringPool 5987520 = period5987520Pool := by decide +kernel

private theorem period5987520Branch3 :
    refute 5987520 (period5987520Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period5987520Branch6 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch7 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch8 :
    refute 5987520 (period5987520Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch9 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch10 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch11 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch12 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch13 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch14 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch15 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch16 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5987520Branch17 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5987520Branch5 :
    refute 5987520 (period5987520Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5987520Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5987520Branch6
  · exact period5987520Branch7
  · exact period5987520Branch8
  · exact period5987520Branch9
  · exact period5987520Branch10
  · exact period5987520Branch11
  · exact period5987520Branch12
  · exact period5987520Branch13
  · exact period5987520Branch14
  · exact period5987520Branch15
  · exact period5987520Branch16
  · exact period5987520Branch17

private theorem period5987520Branch19 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch20 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch21 :
    refute 5987520 (period5987520Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch22 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch23 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch24 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch25 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch26 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch27 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch28 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period5987520Branch29 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period5987520Branch30 :
    refute 5987520 (period5987520Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period5987520Branch18 :
    refute 5987520 (period5987520Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period5987520Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period5987520Branch19
  · exact period5987520Branch20
  · exact period5987520Branch21
  · exact period5987520Branch22
  · exact period5987520Branch23
  · exact period5987520Branch24
  · exact period5987520Branch25
  · exact period5987520Branch26
  · exact period5987520Branch27
  · exact period5987520Branch28
  · exact period5987520Branch29
  · exact period5987520Branch30

private theorem period5987520Branch4 :
    refute 5987520 (period5987520Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period5987520Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5987520Branch5
  · exact period5987520Branch18

private theorem period5987520Branch2 :
    refute 5987520 (period5987520Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period5987520Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period5987520Branch3
  · exact period5987520Branch4

private theorem period5987520Branch1 :
    refute 5987520 (period5987520Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period5987520Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period5987520Branch2

private theorem period5987520_checked : checkCoveringLCM 5987520 = true := by
  exact (congrArg (fun ds => refute 5987520 ds 1 [0]) period5987520Pool_eq).trans period5987520Branch1

private def periodBatch75 : List ℕ := [5997600, 6006000, 6019200]

private theorem periodBatch75_checked : periodBatch75.all checkCoveringLCM = true := by decide +kernel

private def periodBatch76 : List ℕ := [6027840, 6032880]

private theorem periodBatch76_checked : periodBatch76.all checkCoveringLCM = true := by decide +kernel

private def periodBatch77 : List ℕ := [6042960, 6048000, 6058800, 6078240, 6093360]

private theorem periodBatch77_checked : periodBatch77.all checkCoveringLCM = true := by decide +kernel

private def period6098400Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 100, 112, 126, 150, 180, 198, 210, 240, 280, 330, 336, 352, 396, 400, 420, 462, 600, 616, 630, 660, 672, 700, 726, 880, 990, 1008, 1050, 1200, 1320, 1452, 1800, 2016, 2178, 2310, 2520, 2800, 3168, 3300, 3360, 3388, 3630, 3696, 3850, 4200, 4356, 4620, 4950, 5280, 6300, 7392, 8712, 9240, 9900, 10890, 11550, 11616, 12100, 12600, 13552, 15400, 18480, 19800, 25410, 30492, 34650, 34848, 50820, 55440, 76230, 79200, 84700, 87120, 92400, 101640, 110880, 127050, 152460, 174240, 217800, 381150, 406560, 508200, 762300, 1016400, 3049200, 6098400]

private theorem period6098400Pool_eq : coveringPool 6098400 = period6098400Pool := by decide +kernel

private theorem period6098400Branch3 :
    refute 6098400 (period6098400Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6098400Branch4 :
    refute 6098400 (period6098400Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period6098400Branch2 :
    refute 6098400 (period6098400Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6098400Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6098400Branch3
  · exact period6098400Branch4

private theorem period6098400Branch1 :
    refute 6098400 (period6098400Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6098400Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6098400Branch2

private theorem period6098400_checked : checkCoveringLCM 6098400 = true := by
  exact (congrArg (fun ds => refute 6098400 ds 1 [0]) period6098400Pool_eq).trans period6098400Branch1

private def periodBatch79 : List ℕ := [6108480, 6123600, 6126120, 6128640, 6138720]

private theorem periodBatch79_checked : periodBatch79.all checkCoveringLCM = true := by decide +kernel

private def periodBatch80 : List ℕ := [6143760, 6148800]

private theorem periodBatch80_checked : periodBatch80.all checkCoveringLCM = true := by decide +kernel

private def period6153840Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 108, 112, 126, 148, 180, 198, 210, 222, 240, 270, 280, 330, 336, 378, 396, 420, 432, 462, 540, 592, 616, 630, 660, 756, 880, 990, 1008, 1320, 1480, 1776, 1998, 2160, 2220, 2310, 2376, 2520, 2590, 2970, 3108, 3256, 3330, 3696, 4158, 4440, 4620, 4662, 6216, 6660, 7560, 7992, 8316, 9240, 9768, 12210, 12432, 14652, 15120, 15540, 16632, 18480, 23310, 23760, 24420, 26640, 31080, 32560, 51282, 55440, 69930, 93240, 109890, 136752, 139860, 146520, 186480, 205128, 219780, 307692, 410256, 512820, 769230, 1025640, 1230768, 1538460, 2051280, 3076920]

private theorem period6153840Pool_eq : coveringPool 6153840 = period6153840Pool := by decide +kernel

private theorem period6153840Branch3 :
    refute 6153840 (period6153840Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6153840Branch4 :
    refute 6153840 (period6153840Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period6153840Branch2 :
    refute 6153840 (period6153840Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6153840Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6153840Branch3
  · exact period6153840Branch4

private theorem period6153840Branch1 :
    refute 6153840 (period6153840Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6153840Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6153840Branch2

private theorem period6153840_checked : checkCoveringLCM 6153840 = true := by
  exact (congrArg (fun ds => refute 6153840 ds 1 [0]) period6153840Pool_eq).trans period6153840Branch1

private def periodBatch82 : List ℕ := [6158880, 6168960, 6177600, 6193440]

private theorem periodBatch82_checked : periodBatch82.all checkCoveringLCM = true := by decide +kernel

private def periodBatch83 : List ℕ := [6199200]

private theorem periodBatch83_checked : periodBatch83.all checkCoveringLCM = true := by decide +kernel

private def period6209280Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 112, 126, 180, 192, 196, 198, 210, 240, 256, 280, 330, 336, 352, 396, 420, 448, 462, 490, 576, 616, 630, 640, 660, 672, 768, 880, 882, 990, 1008, 1152, 1320, 1408, 1470, 2016, 2112, 2310, 2520, 2688, 3136, 3168, 3360, 3528, 3696, 4480, 4620, 5280, 5880, 6336, 6468, 7056, 7392, 7840, 8820, 9240, 9856, 10780, 13440, 14080, 18480, 20160, 21120, 25872, 26880, 29568, 32340, 35280, 37632, 47040, 55440, 63360, 68992, 77616, 97020, 98560, 110880, 129360, 141120, 177408, 258720, 282240, 388080, 564480, 620928, 689920, 776160, 1241856, 2069760, 3104640]

private theorem period6209280Pool_eq : coveringPool 6209280 = period6209280Pool := by decide +kernel

private theorem period6209280Branch3 :
    refute 6209280 (period6209280Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6209280Branch4 :
    refute 6209280 (period6209280Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period6209280Branch2 :
    refute 6209280 (period6209280Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6209280Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6209280Branch3
  · exact period6209280Branch4

private theorem period6209280Branch1 :
    refute 6209280 (period6209280Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6209280Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6209280Branch2

private theorem period6209280_checked : checkCoveringLCM 6209280 = true := by
  exact (congrArg (fun ds => refute 6209280 ds 1 [0]) period6209280Pool_eq).trans period6209280Branch1

private def periodBatch85 : List ℕ := [6224400, 6229440, 6237000, 6246240, 6249600]

private theorem periodBatch85_checked : periodBatch85.all checkCoveringLCM = true := by decide +kernel

private def periodBatch86 : List ℕ := [6259680, 6264720, 6274800, 6283200]

private theorem periodBatch86_checked : periodBatch86.all checkCoveringLCM = true := by decide +kernel

private def periodBatch87 : List ℕ := [6289920]

private theorem periodBatch87_checked : periodBatch87.all checkCoveringLCM = true := by decide +kernel

private def period6320160Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 108, 112, 126, 180, 190, 198, 210, 228, 240, 270, 280, 330, 336, 352, 378, 396, 418, 420, 432, 456, 462, 540, 570, 616, 630, 660, 672, 756, 760, 880, 990, 1008, 1320, 1596, 2016, 2052, 2128, 2160, 2280, 2310, 2376, 2520, 2926, 2970, 3040, 3168, 3360, 3696, 4158, 4560, 4620, 4788, 5280, 6270, 6688, 6840, 7392, 7560, 8208, 8316, 8778, 9240, 11286, 11970, 12540, 13680, 15120, 16416, 16632, 18480, 20520, 22572, 23760, 27360, 28728, 30096, 30240, 35910, 43890, 46816, 47520, 47880, 55440, 56430, 57456, 63840, 66528, 71820, 90288, 105336, 110880, 114912, 117040, 131670, 140448, 143640, 175560, 180576, 225720, 287280, 300960, 332640, 351120, 451440, 526680, 790020, 1053360, 1264032, 1580040, 2106720, 6320160]

private theorem period6320160Pool_eq : coveringPool 6320160 = period6320160Pool := by decide +kernel

private theorem period6320160Branch3 :
    refute 6320160 (period6320160Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period6320160Branch5 :
    refute 6320160 (period6320160Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6320160Branch6 :
    refute 6320160 (period6320160Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period6320160Branch4 :
    refute 6320160 (period6320160Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period6320160Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6320160Branch5
  · exact period6320160Branch6

private theorem period6320160Branch2 :
    refute 6320160 (period6320160Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period6320160Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period6320160Branch3
  · exact period6320160Branch4

private theorem period6320160Branch1 :
    refute 6320160 (period6320160Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period6320160Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period6320160Branch2

private theorem period6320160_checked : checkCoveringLCM 6320160 = true := by
  exact (congrArg (fun ds => refute 6320160 ds 1 [0]) period6320160Pool_eq).trans period6320160Branch1

private def periodBatch89 : List ℕ := [6340320, 6350400, 6355440]

private theorem periodBatch89_checked : periodBatch89.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch5 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨periodBatch72, periodBatch72_checked⟩,
    ⟨periodBatch73, periodBatch73_checked⟩,
    ⟨[5987520], by simpa using period5987520_checked⟩,
    ⟨periodBatch75, periodBatch75_checked⟩,
    ⟨periodBatch76, periodBatch76_checked⟩,
    ⟨periodBatch77, periodBatch77_checked⟩,
    ⟨[6098400], by simpa using period6098400_checked⟩,
    ⟨periodBatch79, periodBatch79_checked⟩,
    ⟨periodBatch80, periodBatch80_checked⟩,
    ⟨[6153840], by simpa using period6153840_checked⟩,
    ⟨periodBatch82, periodBatch82_checked⟩,
    ⟨periodBatch83, periodBatch83_checked⟩,
    ⟨[6209280], by simpa using period6209280_checked⟩,
    ⟨periodBatch85, periodBatch85_checked⟩,
    ⟨periodBatch86, periodBatch86_checked⟩,
    ⟨periodBatch87, periodBatch87_checked⟩,
    ⟨[6320160], by simpa using period6320160_checked⟩,
    ⟨periodBatch89, periodBatch89_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
