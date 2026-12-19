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

private def worstPool : List ℕ := [4, 6, 10, 12, 16, 18, 22, 28, 30, 36, 40, 42, 52, 60, 66, 70, 72, 78, 88, 96, 100, 112, 126, 130, 150, 156, 180, 198, 210, 240, 280, 312, 330, 336, 352, 396, 400, 420, 462, 520, 546, 600, 616, 630, 660, 672, 700, 858, 880, 910, 936, 990, 1008, 1050, 1092, 1170, 1200, 1248, 1300, 1320, 1800, 1872, 1950, 2002, 2016, 2080, 2310, 2340, 2520, 2730, 2800, 2860, 3120, 3168, 3300, 3360, 3432, 3696, 3850, 4200, 4620, 4950, 5280, 5850, 6006, 6300, 6552, 7150, 7392, 8008, 8190, 8580, 8736, 9240, 9900, 11550, 11700, 12600, 13728, 14560, 15400, 15600, 16380, 18480, 19800, 20020, 20592, 21840, 25740, 26208, 34650, 36036, 42900, 48048, 50050, 51480, 54600, 55440, 65520, 72072, 79200, 81900, 92400, 93600, 96096, 109200, 110880, 120120, 131040, 150150, 180180, 200200, 218400, 257400, 300300, 450450, 600600, 800800, 1029600, 1201200, 2402400, 3603600]

private theorem worstPool_eq : coveringPool 7207200 = worstPool := by decide +kernel

private theorem coverBranch4 :
    refute 7207200 (worstPool.drop 3) 60 [1, 2, 3, 5, 7, 9, 11, 13, 14, 15, 17, 19, 21, 22, 23, 25, 26, 27, 29, 31, 33, 34, 35, 37, 38, 39, 41, 43, 45, 46, 47, 49, 51, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch6 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch7 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 10, 14, 15, 17, 19, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 43, 45, 46, 47, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch8 :
    refute 7207200 (worstPool.drop 4) 60 [3, 5, 7, 9, 10, 13, 15, 17, 19, 22, 23, 25, 27, 29, 33, 34, 35, 37, 39, 43, 45, 46, 47, 49, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch9 :
    refute 7207200 (worstPool.drop 4) 60 [2, 5, 7, 9, 10, 13, 14, 17, 19, 22, 23, 25, 26, 29, 33, 34, 35, 37, 38, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch10 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch11 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 7, 9, 10, 13, 14, 15, 19, 22, 23, 25, 26, 27, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch12 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch13 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 9, 10, 13, 14, 15, 17, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 45, 46, 47, 49, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch14 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch15 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 34, 35, 37, 38, 39, 43, 46, 47, 49, 50, 53, 55, 58, 59] = true := by
  decide +kernel

private theorem coverBranch16 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 13, 14, 15, 17, 19, 23, 25, 26, 27, 29, 33, 35, 37, 38, 39, 43, 45, 47, 49, 50, 53, 55, 57, 59] = true := by
  decide +kernel

private theorem coverBranch17 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 25, 26, 27, 29, 33, 34, 37, 38, 39, 43, 45, 46, 49, 50, 53, 55, 57, 58] = true := by
  decide +kernel

private theorem coverBranch5 :
    refute 7207200 (worstPool.drop 3) 60 [2, 3, 5, 7, 9, 10, 13, 14, 15, 17, 19, 22, 23, 25, 26, 27, 29, 33, 34, 35, 37, 38, 39, 43, 45, 46, 47, 49, 50, 53, 55, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := worstPool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact coverBranch6
  · exact coverBranch7
  · exact coverBranch8
  · exact coverBranch9
  · exact coverBranch10
  · exact coverBranch11
  · exact coverBranch12
  · exact coverBranch13
  · exact coverBranch14
  · exact coverBranch15
  · exact coverBranch16
  · exact coverBranch17

private theorem coverBranch3 :
    refute 7207200 (worstPool.drop 2) 12 [1, 2, 3, 5, 7, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := worstPool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact coverBranch4
  · exact coverBranch5

private theorem coverBranch20 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch21 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch22 :
    refute 7207200 (worstPool.drop 4) 60 [3, 5, 6, 9, 11, 15, 17, 18, 21, 22, 23, 27, 29, 33, 34, 35, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch24 :
    refute 7207200 (worstPool.drop 5) 240 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59, 62, 65, 66, 69, 71, 74, 77, 78, 81, 82, 83, 86, 89, 93, 94, 95, 98, 101, 102, 105, 106, 107, 113, 114, 117, 118, 119, 122, 125, 126, 129, 131, 134, 137, 138, 141, 142, 143, 146, 149, 153, 154, 155, 158, 161, 162, 165, 166, 167, 173, 174, 177, 178, 179, 182, 185, 186, 189, 191, 194, 197, 198, 201, 202, 203, 206, 209, 213, 214, 215, 218, 221, 222, 225, 226, 227, 233, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch25 :
    refute 7207200 (worstPool.drop 5) 240 [2, 5, 6, 9, 11, 14, 18, 21, 22, 23, 26, 29, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59, 62, 66, 69, 71, 74, 77, 78, 82, 83, 86, 89, 93, 94, 95, 98, 101, 102, 105, 106, 107, 114, 117, 118, 119, 122, 125, 126, 131, 134, 137, 138, 141, 142, 143, 146, 149, 153, 154, 155, 158, 162, 165, 166, 167, 173, 174, 178, 179, 182, 185, 186, 189, 191, 194, 197, 198, 201, 202, 203, 206, 213, 214, 215, 218, 221, 222, 226, 227, 233, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch26 :
    refute 7207200 (worstPool.drop 5) 240 [5, 6, 9, 11, 14, 17, 21, 22, 23, 26, 29, 33, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59, 62, 65, 69, 71, 74, 77, 78, 81, 83, 86, 89, 93, 94, 95, 101, 102, 105, 106, 107, 113, 117, 118, 119, 122, 125, 126, 129, 131, 134, 137, 138, 141, 142, 143, 149, 153, 154, 155, 158, 161, 165, 166, 167, 173, 174, 177, 179, 182, 185, 186, 189, 191, 197, 198, 201, 202, 203, 206, 209, 213, 214, 215, 218, 221, 222, 225, 227, 233, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch27 :
    refute 7207200 (worstPool.drop 5) 240 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59, 62, 65, 66, 69, 71, 74, 77, 78, 81, 82, 86, 89, 93, 94, 95, 98, 101, 102, 105, 106, 107, 113, 114, 117, 118, 119, 122, 125, 126, 129, 134, 137, 138, 141, 142, 143, 146, 149, 153, 154, 155, 158, 161, 162, 165, 166, 167, 173, 174, 177, 178, 182, 185, 186, 189, 191, 194, 197, 198, 201, 202, 203, 206, 209, 213, 214, 215, 218, 221, 222, 225, 226, 233, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch23 :
    refute 7207200 (worstPool.drop 4) 60 [2, 5, 6, 9, 11, 14, 17, 18, 21, 22, 23, 26, 29, 33, 34, 35, 38, 41, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 16) (ms := worstPool.drop 5) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 4 := hr
  clear hr
  interval_cases r
  · exact coverBranch24
  · exact coverBranch25
  · exact coverBranch26
  · exact coverBranch27

private theorem coverBranch28 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch30 :
    refute 7207200 (worstPool.drop 5) 240 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59, 62, 63, 66, 69, 71, 74, 75, 78, 81, 82, 83, 86, 87, 93, 94, 95, 98, 99, 102, 105, 106, 107, 111, 114, 117, 118, 119, 122, 123, 126, 129, 131, 134, 135, 138, 141, 142, 143, 146, 147, 153, 154, 155, 158, 159, 162, 165, 166, 167, 171, 174, 177, 178, 179, 182, 183, 186, 189, 191, 194, 195, 198, 201, 202, 203, 206, 207, 213, 214, 215, 218, 219, 222, 225, 226, 227, 231, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch31 :
    refute 7207200 (worstPool.drop 5) 240 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59, 62, 63, 66, 69, 71, 74, 75, 78, 82, 83, 86, 87, 93, 94, 95, 98, 99, 102, 105, 106, 107, 111, 114, 117, 118, 119, 122, 123, 126, 131, 134, 135, 138, 141, 142, 143, 146, 147, 153, 154, 155, 158, 159, 162, 165, 166, 167, 171, 174, 178, 179, 182, 183, 186, 189, 191, 194, 195, 198, 201, 202, 203, 206, 207, 213, 214, 215, 218, 219, 222, 226, 227, 231, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch32 :
    refute 7207200 (worstPool.drop 5) 240 [3, 6, 9, 11, 14, 15, 21, 22, 23, 26, 27, 33, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59, 62, 63, 69, 71, 74, 75, 78, 81, 83, 86, 87, 93, 94, 95, 99, 102, 105, 106, 107, 111, 117, 118, 119, 122, 123, 126, 129, 131, 134, 135, 138, 141, 142, 143, 147, 153, 154, 155, 158, 159, 165, 166, 167, 171, 174, 177, 179, 182, 183, 186, 189, 191, 195, 198, 201, 202, 203, 206, 207, 213, 214, 215, 218, 219, 222, 225, 227, 231, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch33 :
    refute 7207200 (worstPool.drop 5) 240 [2, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 38, 39, 42, 45, 46, 47, 54, 57, 58, 59, 62, 63, 66, 69, 71, 74, 75, 78, 81, 82, 86, 87, 93, 94, 95, 98, 102, 105, 106, 107, 111, 114, 117, 118, 119, 122, 123, 126, 129, 134, 135, 138, 141, 142, 143, 146, 153, 154, 155, 158, 159, 162, 165, 166, 167, 171, 174, 177, 178, 182, 183, 186, 189, 191, 194, 198, 201, 202, 203, 206, 207, 213, 214, 215, 218, 219, 222, 225, 226, 231, 234, 237, 238, 239] = true := by
  decide +kernel

private theorem coverBranch29 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 6, 9, 11, 14, 15, 18, 21, 22, 23, 26, 27, 33, 34, 35, 38, 39, 42, 45, 46, 47, 51, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 16) (ms := worstPool.drop 5) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 4 := hr
  clear hr
  interval_cases r
  · exact coverBranch30
  · exact coverBranch31
  · exact coverBranch32
  · exact coverBranch33

private theorem coverBranch34 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 9, 11, 14, 15, 17, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 45, 46, 47, 51, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch35 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch36 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch38 :
    refute 7207200 (worstPool.drop 5) 240 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59, 62, 63, 65, 66, 71, 74, 75, 77, 78, 82, 83, 86, 87, 89, 94, 95, 98, 99, 101, 102, 106, 107, 111, 113, 114, 118, 119, 122, 123, 125, 126, 131, 134, 135, 137, 138, 142, 143, 146, 147, 149, 154, 155, 158, 159, 161, 162, 166, 167, 171, 173, 174, 178, 179, 182, 183, 185, 186, 191, 194, 195, 197, 198, 202, 203, 206, 207, 209, 214, 215, 218, 219, 221, 222, 226, 227, 231, 233, 234, 238, 239] = true := by
  decide +kernel

private theorem coverBranch39 :
    refute 7207200 (worstPool.drop 5) 240 [2, 3, 5, 6, 11, 14, 15, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59, 62, 63, 66, 71, 74, 75, 77, 78, 82, 83, 86, 87, 89, 94, 95, 98, 99, 101, 102, 106, 107, 111, 114, 118, 119, 122, 123, 125, 126, 131, 134, 135, 137, 138, 142, 143, 146, 147, 149, 154, 155, 158, 159, 162, 166, 167, 171, 173, 174, 178, 179, 182, 183, 185, 186, 191, 194, 195, 197, 198, 202, 203, 206, 207, 214, 215, 218, 219, 221, 222, 226, 227, 231, 233, 234, 238, 239] = true := by
  decide +kernel

private theorem coverBranch40 :
    refute 7207200 (worstPool.drop 5) 240 [3, 5, 6, 11, 14, 15, 17, 22, 23, 26, 27, 29, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59, 62, 63, 65, 71, 74, 75, 77, 78, 83, 86, 87, 89, 94, 95, 99, 101, 102, 106, 107, 111, 113, 118, 119, 122, 123, 125, 126, 131, 134, 135, 137, 138, 142, 143, 147, 149, 154, 155, 158, 159, 161, 166, 167, 171, 173, 174, 179, 182, 183, 185, 186, 191, 195, 197, 198, 202, 203, 206, 207, 209, 214, 215, 218, 219, 221, 222, 227, 231, 233, 234, 238, 239] = true := by
  decide +kernel

private theorem coverBranch41 :
    refute 7207200 (worstPool.drop 5) 240 [2, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 38, 39, 41, 42, 46, 47, 53, 54, 58, 59, 62, 63, 65, 66, 71, 74, 75, 77, 78, 82, 86, 87, 89, 94, 95, 98, 101, 102, 106, 107, 111, 113, 114, 118, 119, 122, 123, 125, 126, 134, 135, 137, 138, 142, 143, 146, 149, 154, 155, 158, 159, 161, 162, 166, 167, 171, 173, 174, 178, 182, 183, 185, 186, 191, 194, 197, 198, 202, 203, 206, 207, 209, 214, 215, 218, 219, 221, 222, 226, 231, 233, 234, 238, 239] = true := by
  decide +kernel

private theorem coverBranch37 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 11, 14, 15, 17, 18, 22, 23, 26, 27, 29, 34, 35, 38, 39, 41, 42, 46, 47, 51, 53, 54, 58, 59] = true := by
  refine refute_of_children (m := 16) (ms := worstPool.drop 5) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 4 := hr
  clear hr
  interval_cases r
  · exact coverBranch38
  · exact coverBranch39
  · exact coverBranch40
  · exact coverBranch41

private theorem coverBranch42 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 23, 26, 27, 29, 33, 35, 38, 39, 41, 42, 45, 47, 51, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem coverBranch44 :
    refute 7207200 (worstPool.drop 5) 240 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58, 62, 63, 65, 66, 69, 74, 75, 77, 78, 81, 82, 86, 87, 89, 93, 94, 98, 99, 101, 102, 105, 106, 111, 113, 114, 117, 118, 122, 123, 125, 126, 129, 134, 135, 137, 138, 141, 142, 146, 147, 149, 153, 154, 158, 159, 161, 162, 165, 166, 171, 173, 174, 177, 178, 182, 183, 185, 186, 189, 194, 195, 197, 198, 201, 202, 206, 207, 209, 213, 214, 218, 219, 221, 222, 225, 226, 231, 233, 234, 237, 238] = true := by
  decide +kernel

private theorem coverBranch45 :
    refute 7207200 (worstPool.drop 5) 240 [2, 3, 5, 6, 9, 14, 15, 18, 21, 22, 26, 27, 29, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58, 62, 63, 66, 69, 74, 75, 77, 78, 82, 86, 87, 89, 93, 94, 98, 99, 101, 102, 105, 106, 111, 114, 117, 118, 122, 123, 125, 126, 134, 135, 137, 138, 141, 142, 146, 147, 149, 153, 154, 158, 159, 162, 165, 166, 171, 173, 174, 178, 182, 183, 185, 186, 189, 194, 195, 197, 198, 201, 202, 206, 207, 213, 214, 218, 219, 221, 222, 226, 231, 233, 234, 237, 238] = true := by
  decide +kernel

private theorem coverBranch46 :
    refute 7207200 (worstPool.drop 5) 240 [3, 5, 6, 9, 14, 15, 17, 21, 22, 26, 27, 29, 33, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58, 62, 63, 65, 69, 74, 75, 77, 78, 81, 86, 87, 89, 93, 94, 99, 101, 102, 105, 106, 111, 113, 117, 118, 122, 123, 125, 126, 129, 134, 135, 137, 138, 141, 142, 147, 149, 153, 154, 158, 159, 161, 165, 166, 171, 173, 174, 177, 182, 183, 185, 186, 189, 195, 197, 198, 201, 202, 206, 207, 209, 213, 214, 218, 219, 221, 222, 225, 231, 233, 234, 237, 238] = true := by
  decide +kernel

private theorem coverBranch47 :
    refute 7207200 (worstPool.drop 5) 240 [2, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 53, 54, 57, 58, 62, 63, 65, 66, 69, 74, 75, 77, 78, 81, 82, 86, 87, 89, 93, 94, 98, 101, 102, 105, 106, 111, 113, 114, 117, 118, 122, 123, 125, 126, 129, 134, 135, 137, 138, 141, 142, 146, 149, 153, 154, 158, 159, 161, 162, 165, 166, 171, 173, 174, 177, 178, 182, 183, 185, 186, 189, 194, 197, 198, 201, 202, 206, 207, 209, 213, 214, 218, 219, 221, 222, 225, 226, 231, 233, 234, 237, 238] = true := by
  decide +kernel

private theorem coverBranch43 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 21, 22, 26, 27, 29, 33, 34, 38, 39, 41, 42, 45, 46, 51, 53, 54, 57, 58] = true := by
  refine refute_of_children (m := 16) (ms := worstPool.drop 5) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 4 := hr
  clear hr
  interval_cases r
  · exact coverBranch44
  · exact coverBranch45
  · exact coverBranch46
  · exact coverBranch47

private theorem coverBranch19 :
    refute 7207200 (worstPool.drop 3) 60 [2, 3, 5, 6, 9, 11, 14, 15, 17, 18, 21, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 41, 42, 45, 46, 47, 51, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := worstPool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact coverBranch20
  · exact coverBranch21
  · exact coverBranch22
  · exact coverBranch23
  · exact coverBranch28
  · exact coverBranch29
  · exact coverBranch34
  · exact coverBranch35
  · exact coverBranch36
  · exact coverBranch37
  · exact coverBranch42
  · exact coverBranch43

private theorem coverBranch49 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch50 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch51 :
    refute 7207200 (worstPool.drop 4) 60 [3, 5, 6, 9, 10, 15, 17, 18, 22, 23, 27, 29, 30, 33, 34, 35, 39, 42, 45, 46, 47, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch52 :
    refute 7207200 (worstPool.drop 4) 60 [2, 5, 6, 9, 10, 14, 17, 18, 22, 23, 26, 29, 30, 33, 34, 35, 38, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch53 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch54 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 6, 9, 10, 14, 15, 18, 22, 23, 26, 27, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch55 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 9, 10, 14, 15, 17, 22, 23, 26, 27, 29, 33, 34, 35, 38, 39, 45, 46, 47, 50, 53, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch56 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch57 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  decide +kernel

private theorem coverBranch58 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 34, 35, 38, 39, 42, 46, 47, 50, 53, 54, 58, 59] = true := by
  decide +kernel

private theorem coverBranch59 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 14, 15, 17, 18, 23, 26, 27, 29, 30, 33, 35, 38, 39, 42, 45, 47, 50, 53, 54, 57, 59] = true := by
  decide +kernel

private theorem coverBranch60 :
    refute 7207200 (worstPool.drop 4) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 26, 27, 29, 30, 33, 34, 38, 39, 42, 45, 46, 50, 53, 54, 57, 58] = true := by
  decide +kernel

private theorem coverBranch48 :
    refute 7207200 (worstPool.drop 3) 60 [2, 3, 5, 6, 9, 10, 14, 15, 17, 18, 22, 23, 26, 27, 29, 30, 33, 34, 35, 38, 39, 42, 45, 46, 47, 50, 53, 54, 57, 58, 59] = true := by
  refine refute_of_children (m := 12) (ms := worstPool.drop 4) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 12 := hr
  clear hr
  interval_cases r
  · exact coverBranch49
  · exact coverBranch50
  · exact coverBranch51
  · exact coverBranch52
  · exact coverBranch53
  · exact coverBranch54
  · exact coverBranch55
  · exact coverBranch56
  · exact coverBranch57
  · exact coverBranch58
  · exact coverBranch59
  · exact coverBranch60

private theorem coverBranch18 :
    refute 7207200 (worstPool.drop 2) 12 [2, 3, 5, 6, 9, 10, 11] = true := by
  refine refute_of_children (m := 10) (ms := worstPool.drop 3) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact coverBranch19
  · exact coverBranch48

private theorem coverBranch2 :
    refute 7207200 (worstPool.drop 1) 4 [1, 2, 3] = true := by
  refine refute_of_children (m := 6) (ms := worstPool.drop 2) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 2 := hr
  clear hr
  interval_cases r
  · exact coverBranch3
  · exact coverBranch18

private theorem coverBranch1 :
    refute 7207200 (worstPool.drop 0) 1 [0] = true := by
  refine refute_of_children (m := 4) (ms := worstPool.drop 1) (by decide +kernel) ?_
  intro r hr
  have hr' : r < 1 := hr
  clear hr
  interval_cases r
  · exact coverBranch2

theorem cover7207200_checked : checkCoveringLCM 7207200 = true := by
  exact (congrArg (fun ds => refute 7207200 ds 1 [0]) worstPool_eq).trans coverBranch1


end LeanLab.OpenProblems.Feed1122DecompJ1235Split
