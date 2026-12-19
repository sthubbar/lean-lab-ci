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

private def periodBatch0 : List ℕ := [4006800, 4015440, 4019400, 4021920, 4032000]

private theorem periodBatch0_checked : periodBatch0.all checkCoveringLCM = true := by decide +kernel

private def periodBatch1 : List ℕ := [4039200, 4047120, 4052160, 4057200, 4062240]

private theorem periodBatch1_checked : periodBatch1.all checkCoveringLCM = true := by decide +kernel

private def periodBatch2 : List ℕ := [4082400, 4084080, 4092480, 4102560]

private theorem periodBatch2_checked : periodBatch2.all checkCoveringLCM = true := by decide +kernel

private def periodBatch3 : List ℕ := [4112640, 4118400, 4127760, 4132800]

private theorem periodBatch3_checked : periodBatch3.all checkCoveringLCM = true := by decide +kernel

private def periodBatch4 : List ℕ := [4134240, 4144140]

private theorem periodBatch4_checked : periodBatch4.all checkCoveringLCM = true := by decide +kernel

private def period4158000Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 100, 108, 112, 126, 150, 180, 198, 210, 240, 250, 270, 280, 330, 336, 378, 396, 400, 420, 432, 462, 540, 600, 616, 630, 660, 700, 750, 756, 880, 990, 1008, 1050, 1200, 1320, 1800, 2160, 2250, 2310, 2376, 2520, 2800, 2970, 3000, 3300, 3696, 3850, 4158, 4200, 4620, 4950, 5500, 6300, 7000, 7560, 8316, 9000, 9240, 9900, 10500, 11550, 12600, 14850, 15120, 15400, 16632, 18480, 19800, 21000, 23760, 34650, 38500, 47250, 54000, 55440, 57750, 92400, 103950, 118800, 126000, 148500, 154000, 189000, 198000, 231000, 346500, 415800, 519750, 693000, 831600, 1386000, 4158000]

private theorem period4158000Pool_eq : coveringPool 4158000 = period4158000Pool := by decide +kernel

private theorem period4158000Branch3 :
    refute 4158000 (period4158000Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4158000Branch5 :
    refute 4158000 (period4158000Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4158000Branch6 :
    refute 4158000 (period4158000Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4158000Branch4 :
    refute 4158000 (period4158000Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4158000Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4158000Branch5
  · exact period4158000Branch6

private theorem period4158000Branch2 :
    refute 4158000 (period4158000Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4158000Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4158000Branch3
  · exact period4158000Branch4

private theorem period4158000Branch1 :
    refute 4158000 (period4158000Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4158000Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4158000Branch2

private theorem period4158000_checked : checkCoveringLCM 4158000 = true := by
  exact (congrArg (fun ds => refute 4158000 ds 1 [0]) period4158000Pool_eq).trans period4158000Branch1

private def periodBatch6 : List ℕ := [4173120, 4183200, 4193280]

private theorem periodBatch6_checked : periodBatch6.all checkCoveringLCM = true := by decide +kernel

private def period4213440Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 112, 126, 180, 190, 192, 198, 210, 228, 240, 280, 330, 336, 352, 396, 418, 420, 448, 456, 462, 570, 576, 616, 630, 660, 672, 760, 880, 990, 1008, 1216, 1320, 1596, 2016, 2112, 2128, 2280, 2310, 2520, 2926, 3040, 3168, 3360, 3696, 4560, 4620, 4788, 5280, 6270, 6336, 6688, 6840, 7392, 8512, 8778, 9240, 11970, 12540, 13680, 18480, 20160, 25536, 27360, 30096, 40128, 43890, 46816, 47880, 54720, 55440, 63840, 105336, 110880, 117040, 127680, 131670, 140448, 175560, 280896, 300960, 351120, 383040, 526680, 842688, 1053360, 2106720]

private theorem period4213440Pool_eq : coveringPool 4213440 = period4213440Pool := by decide +kernel

private theorem period4213440Branch3 :
    refute 4213440 (period4213440Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4213440Branch4 :
    refute 4213440 (period4213440Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  decide +kernel

private theorem period4213440Branch2 :
    refute 4213440 (period4213440Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4213440Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4213440Branch3
  · exact period4213440Branch4

private theorem period4213440Branch1 :
    refute 4213440 (period4213440Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4213440Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4213440Branch2

private theorem period4213440_checked : checkCoveringLCM 4213440 = true := by
  exact (congrArg (fun ds => refute 4213440 ds 1 [0]) period4213440Pool_eq).trans period4213440Branch1

private def periodBatch8 : List ℕ := [4221360, 4233600, 4241160, 4250400, 4258800]

private theorem periodBatch8_checked : periodBatch8.all checkCoveringLCM = true := by decide +kernel

private def periodBatch9 : List ℕ := [4263840, 4268880, 4276800, 4284000, 4289040]

private theorem periodBatch9_checked : periodBatch9.all checkCoveringLCM = true := by decide +kernel

private def periodBatch10 : List ℕ := [4294080, 4309200]

private theorem periodBatch10_checked : periodBatch10.all checkCoveringLCM = true := by decide +kernel

private def period4324320Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 52, 60, 66, 70, 72, 78, 88, 96, 108, 112, 126, 130, 156, 180, 198, 210, 240, 270, 280, 312, 330, 336, 352, 378, 396, 420, 432, 462, 520, 540, 546, 616, 630, 660, 672, 756, 858, 880, 910, 936, 990, 1008, 1092, 1170, 1248, 1320, 1872, 2002, 2016, 2080, 2160, 2310, 2340, 2376, 2520, 2730, 2860, 2970, 3120, 3168, 3360, 3432, 3510, 3696, 4158, 4620, 5280, 6006, 6552, 7392, 7560, 7722, 8008, 8190, 8316, 8580, 8736, 9240, 9828, 13728, 14560, 15120, 16380, 16632, 18480, 20020, 20592, 21840, 23760, 24570, 25740, 26208, 28080, 30240, 36036, 38610, 39312, 47520, 48048, 51480, 55440, 65520, 66528, 72072, 96096, 108108, 110880, 120120, 123552, 131040, 180180, 196560, 216216, 270270, 308880, 332640, 393120, 432432, 540540, 617760, 4324320]

private theorem period4324320Pool_eq : coveringPool 4324320 = period4324320Pool := by decide +kernel

private theorem period4324320Branch4 :
    refute 4324320 (period4324320Pool.drop 3) 60 [1, 2, 3, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 31, 33, 34, 35, 37, 38, 39, 41, 43, 45, 46, 47, 49, 51, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch6 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch7 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 10, 14, 15, 17, 19, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 43, 45, 46, 47, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch8 :
    refute 4324320 (period4324320Pool.drop 4) 60 [3, 5, 7, 9, 10, 13, 15, 17, 19, 22, 23, 25, 27, 29, 33, 34, 35, 37, 39, 43, 45, 46, 47, 49, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch9 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 5, 7, 9, 10, 13, 14, 17, 19, 22, 23, 25, 26, 29, 33, 34, 35, 37, 38, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch10 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch11 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 7, 9, 10, 13, 14, 15, 19, 22, 23, 25, 26, 27, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch12 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch13 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 9, 10, 13, 14, 15, 17, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 45, 46, 47, 49, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch14 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch15 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 34, 35, 37, 38, 39, 43, 46, 47, 49, 50, 53, 55, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch16 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 13, 14, 15, 17, 19, 23, 25, 26, 27, 29, 33, 35, 37, 38, 39, 43, 45, 47, 49, 50, 53, 55, 57, 59] = true := by
  decide +kernel

private theorem period4324320Branch17 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 25, 26, 27, 29, 33, 34, 37, 38, 39, 43, 45, 46, 49, 50, 53, 55, 57, 58] = true := by
  decide +kernel

private theorem period4324320Branch5 :
    refute 4324320 (period4324320Pool.drop 3) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4324320Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch6
  · exact period4324320Branch7
  · exact period4324320Branch8
  · exact period4324320Branch9
  · exact period4324320Branch10
  · exact period4324320Branch11
  · exact period4324320Branch12
  · exact period4324320Branch13
  · exact period4324320Branch14
  · exact period4324320Branch15
  · exact period4324320Branch16
  · exact period4324320Branch17

private theorem period4324320Branch3 :
    refute 4324320 (period4324320Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4324320Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch4
  · exact period4324320Branch5

private theorem period4324320Branch20 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch21 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch22 :
    refute 4324320 (period4324320Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch23 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch24 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch25 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch26 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch27 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch28 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch29 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch30 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4324320Branch31 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4324320Branch19 :
    refute 4324320 (period4324320Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4324320Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch20
  · exact period4324320Branch21
  · exact period4324320Branch22
  · exact period4324320Branch23
  · exact period4324320Branch24
  · exact period4324320Branch25
  · exact period4324320Branch26
  · exact period4324320Branch27
  · exact period4324320Branch28
  · exact period4324320Branch29
  · exact period4324320Branch30
  · exact period4324320Branch31

private theorem period4324320Branch33 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch34 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch35 :
    refute 4324320 (period4324320Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch36 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch37 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch38 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch39 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch40 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch41 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch42 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4324320Branch43 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4324320Branch44 :
    refute 4324320 (period4324320Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4324320Branch32 :
    refute 4324320 (period4324320Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4324320Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch33
  · exact period4324320Branch34
  · exact period4324320Branch35
  · exact period4324320Branch36
  · exact period4324320Branch37
  · exact period4324320Branch38
  · exact period4324320Branch39
  · exact period4324320Branch40
  · exact period4324320Branch41
  · exact period4324320Branch42
  · exact period4324320Branch43
  · exact period4324320Branch44

private theorem period4324320Branch18 :
    refute 4324320 (period4324320Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4324320Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch19
  · exact period4324320Branch32

private theorem period4324320Branch2 :
    refute 4324320 (period4324320Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4324320Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch3
  · exact period4324320Branch18

private theorem period4324320Branch1 :
    refute 4324320 (period4324320Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4324320Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4324320Branch2

private theorem period4324320_checked : checkCoveringLCM 4324320 = true := by
  exact (congrArg (fun ds => refute 4324320 ds 1 [0]) period4324320Pool_eq).trans period4324320Branch1

private def periodBatch12 : List ℕ := [4334400, 4339440, 4354560, 4369680, 4371840]

private theorem periodBatch12_checked : periodBatch12.all checkCoveringLCM = true := by decide +kernel

private def periodBatch13 : List ℕ := [4379760, 4384800, 4389840, 4404960, 4415040]

private theorem periodBatch13_checked : periodBatch13.all checkCoveringLCM = true := by decide +kernel

private def periodBatch14 : List ℕ := [4427280]

private theorem periodBatch14_checked : periodBatch14.all checkCoveringLCM = true := by decide +kernel

private def period4435200Pool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 60, 66, 70, 72, 88, 96, 100, 112, 126, 150, 180, 192, 198, 210, 240, 256, 280, 330, 336, 352, 396, 400, 420, 448, 462, 576, 600, 616, 630, 640, 660, 672, 700, 768, 880, 990, 1008, 1050, 1152, 1200, 1320, 1408, 1600, 1800, 2016, 2112, 2310, 2520, 2688, 2800, 3168, 3300, 3360, 3696, 3850, 4200, 4480, 4620, 4800, 4950, 5280, 6300, 6336, 7392, 9240, 9600, 9856, 9900, 11550, 12600, 13440, 14080, 14400, 15400, 18480, 19800, 20160, 21120, 26880, 29568, 33600, 34650, 35200, 55440, 57600, 63360, 79200, 92400, 98560, 100800, 105600, 110880, 134400, 177408, 201600, 316800, 739200, 1108800, 1478400]

private theorem period4435200Pool_eq : coveringPool 4435200 = period4435200Pool := by decide +kernel

private theorem period4435200Branch3 :
    refute 4435200 (period4435200Pool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  decide +kernel

private theorem period4435200Branch6 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch7 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch8 :
    refute 4435200 (period4435200Pool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch9 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch10 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch11 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch12 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch13 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch14 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch15 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch16 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4435200Branch17 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4435200Branch5 :
    refute 4435200 (period4435200Pool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4435200Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4435200Branch6
  · exact period4435200Branch7
  · exact period4435200Branch8
  · exact period4435200Branch9
  · exact period4435200Branch10
  · exact period4435200Branch11
  · exact period4435200Branch12
  · exact period4435200Branch13
  · exact period4435200Branch14
  · exact period4435200Branch15
  · exact period4435200Branch16
  · exact period4435200Branch17

private theorem period4435200Branch19 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch20 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch21 :
    refute 4435200 (period4435200Pool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch22 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch23 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch24 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch25 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch26 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch27 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch28 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem period4435200Branch29 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem period4435200Branch30 :
    refute 4435200 (period4435200Pool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem period4435200Branch18 :
    refute 4435200 (period4435200Pool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := period4435200Pool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact period4435200Branch19
  · exact period4435200Branch20
  · exact period4435200Branch21
  · exact period4435200Branch22
  · exact period4435200Branch23
  · exact period4435200Branch24
  · exact period4435200Branch25
  · exact period4435200Branch26
  · exact period4435200Branch27
  · exact period4435200Branch28
  · exact period4435200Branch29
  · exact period4435200Branch30

private theorem period4435200Branch4 :
    refute 4435200 (period4435200Pool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := period4435200Pool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4435200Branch5
  · exact period4435200Branch18

private theorem period4435200Branch2 :
    refute 4435200 (period4435200Pool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := period4435200Pool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact period4435200Branch3
  · exact period4435200Branch4

private theorem period4435200Branch1 :
    refute 4435200 (period4435200Pool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := period4435200Pool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact period4435200Branch2

private theorem period4435200_checked : checkCoveringLCM 4435200 = true := by
  exact (congrArg (fun ds => refute 4435200 ds 1 [0]) period4435200Pool_eq).trans period4435200Branch1

private def periodBatch16 : List ℕ := [4445280, 4455360]

private theorem periodBatch16_checked : periodBatch16.all checkCoveringLCM = true := by decide +kernel

private def periodBatch17 : List ℕ := [4460400, 4462920, 4475520, 4490640, 4514400]

private theorem periodBatch17_checked : periodBatch17.all checkCoveringLCM = true := by decide +kernel

def coveringPeriodBatch1 : List { periods : List ℕ // periods.all checkCoveringLCM = true } :=
  [
    ⟨periodBatch0, periodBatch0_checked⟩,
    ⟨periodBatch1, periodBatch1_checked⟩,
    ⟨periodBatch2, periodBatch2_checked⟩,
    ⟨periodBatch3, periodBatch3_checked⟩,
    ⟨periodBatch4, periodBatch4_checked⟩,
    ⟨[4158000], by simpa using period4158000_checked⟩,
    ⟨periodBatch6, periodBatch6_checked⟩,
    ⟨[4213440], by simpa using period4213440_checked⟩,
    ⟨periodBatch8, periodBatch8_checked⟩,
    ⟨periodBatch9, periodBatch9_checked⟩,
    ⟨periodBatch10, periodBatch10_checked⟩,
    ⟨[4324320], by simpa using period4324320_checked⟩,
    ⟨periodBatch12, periodBatch12_checked⟩,
    ⟨periodBatch13, periodBatch13_checked⟩,
    ⟨periodBatch14, periodBatch14_checked⟩,
    ⟨[4435200], by simpa using period4435200_checked⟩,
    ⟨periodBatch16, periodBatch16_checked⟩,
    ⟨periodBatch17, periodBatch17_checked⟩
  ]

end LeanLab.OpenProblems.Feed1122DecompJ1235Split
