import LeanLab.OpenProblems.WindowDivisorCountData

/-!
# Exact divisor-count certificates for the two larger Erdős 273 windows

AI wrote this Lean code. Erdős Problem 273 and binary Goldbach are open.

The finite exception lists are the lab's middle and upper window lists. Four upper
periods were kept separate in the original split.
-/

namespace LeanLab.OpenProblems.WindowDivisorCount

open LeanLab.OpenProblems.ReciprocalCertificate

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 45000


private theorem windowTree_1_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1 [1] = true := by
  decide +kernel

private theorem windowTree_3_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 3 [1, 3] = true := by
  decide +kernel

private theorem windowTree_9_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 9 [1, 3, 9] = true := by
  decide +kernel

private theorem windowTree_27_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 27 [1, 3, 9, 27] = true := by
  decide +kernel

private theorem windowTree_81_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 81 [1, 3, 9, 27, 81] = true := by
  decide +kernel

private theorem windowTree_243_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 243 [1, 3, 9, 27, 81, 243] = true := by
  decide +kernel

private theorem windowTree_729_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 729 [1, 3, 9, 27, 81, 243, 729] = true := by
  decide +kernel

private theorem windowTree_2187_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 2187 [1, 3, 9, 27, 81, 243, 729, 2187] = true := by
  decide +kernel

private theorem windowTree_6561_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 6561 [1, 3, 9, 27, 81, 243, 729, 2187, 6561] = true := by
  decide +kernel

private theorem windowTree_19683_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 19683 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683] = true := by
  decide +kernel

private theorem windowTree_59049_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 59049 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049] = true := by
  decide +kernel

private theorem windowTree_177147_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 177147 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147] = true := by
  decide +kernel

private theorem windowTree_531441_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 531441 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441] = true := by
  decide +kernel

private theorem windowTree_1594323_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1594323 [1, 3, 9, 27, 81, 243, 729, 2187, 6561, 19683, 59049, 177147, 531441, 1594323] = true := by
  decide +kernel

theorem windowTree_1_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 1 [1] = true := by
  refine checkWindowTree_of_children (p := 3) (ps := smallPrimes.drop 2) (by decide) (by decide) ?_
  intro e he
  have he' : e < 14 := he
  clear he
  interval_cases e
  · exact windowTree_1_5
  · exact windowTree_3_5
  · exact windowTree_9_5
  · exact windowTree_27_5
  · exact windowTree_81_5
  · exact windowTree_243_5
  · exact windowTree_729_5
  · exact windowTree_2187_5
  · exact windowTree_6561_5
  · exact windowTree_19683_5
  · exact windowTree_59049_5
  · exact windowTree_177147_5
  · exact windowTree_531441_5
  · exact windowTree_1594323_5

private theorem windowTree_2_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 2 [1, 2] = true := by
  decide +kernel

private theorem windowTree_6_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 6 [1, 2, 3, 6] = true := by
  decide +kernel

private theorem windowTree_18_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 18 [1, 2, 3, 6, 9, 18] = true := by
  decide +kernel

private theorem windowTree_90_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 90 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90] = true := by
  decide +kernel

private theorem windowTree_630_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 630 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630] = true := by
  decide +kernel

private theorem windowTree_6930_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 6930 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 11, 22, 33, 66, 99, 198, 55, 110, 165, 330, 495, 990, 77, 154, 231, 462, 693, 1386, 385, 770, 1155, 2310, 3465, 6930] = true := by
  decide +kernel

private theorem windowTree_76230_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 76230 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 11, 22, 33, 66, 99, 198, 55, 110, 165, 330, 495, 990, 77, 154, 231, 462, 693, 1386, 385, 770, 1155, 2310, 3465, 6930, 121, 242, 363, 726, 1089, 2178, 605, 1210, 1815, 3630, 5445, 10890, 847, 1694, 2541, 5082, 7623, 15246, 4235, 8470, 12705, 25410, 38115, 76230] = true := by
  decide +kernel

private theorem windowTree_838530_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 838530 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 11, 22, 33, 66, 99, 198, 55, 110, 165, 330, 495, 990, 77, 154, 231, 462, 693, 1386, 385, 770, 1155, 2310, 3465, 6930, 121, 242, 363, 726, 1089, 2178, 605, 1210, 1815, 3630, 5445, 10890, 847, 1694, 2541, 5082, 7623, 15246, 4235, 8470, 12705, 25410, 38115, 76230, 1331, 2662, 3993, 7986, 11979, 23958, 6655, 13310, 19965, 39930, 59895, 119790, 9317, 18634, 27951, 55902, 83853, 167706, 46585, 93170, 139755, 279510, 419265, 838530] = true := by
  decide +kernel

private theorem windowTree_630_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 630 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_630_13
  · exact windowTree_6930_13
  · exact windowTree_76230_13
  · exact windowTree_838530_13

private theorem windowTree_4410_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 4410 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 49, 98, 147, 294, 441, 882, 245, 490, 735, 1470, 2205, 4410] = true := by
  decide +kernel

private theorem windowTree_30870_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 30870 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 49, 98, 147, 294, 441, 882, 245, 490, 735, 1470, 2205, 4410, 343, 686, 1029, 2058, 3087, 6174, 1715, 3430, 5145, 10290, 15435, 30870] = true := by
  decide +kernel

private theorem windowTree_216090_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 216090 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 49, 98, 147, 294, 441, 882, 245, 490, 735, 1470, 2205, 4410, 343, 686, 1029, 2058, 3087, 6174, 1715, 3430, 5145, 10290, 15435, 30870, 2401, 4802, 7203, 14406, 21609, 43218, 12005, 24010, 36015, 72030, 108045, 216090] = true := by
  decide +kernel

private theorem windowTree_1512630_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1512630 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 7, 14, 21, 42, 63, 126, 35, 70, 105, 210, 315, 630, 49, 98, 147, 294, 441, 882, 245, 490, 735, 1470, 2205, 4410, 343, 686, 1029, 2058, 3087, 6174, 1715, 3430, 5145, 10290, 15435, 30870, 2401, 4802, 7203, 14406, 21609, 43218, 12005, 24010, 36015, 72030, 108045, 216090, 16807, 33614, 50421, 100842, 151263, 302526, 84035, 168070, 252105, 504210, 756315, 1512630] = true := by
  decide +kernel

private theorem windowTree_90_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 90 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_90_11
  · exact windowTree_630_11
  · exact windowTree_4410_11
  · exact windowTree_30870_11
  · exact windowTree_216090_11
  · exact windowTree_1512630_11

private theorem windowTree_450_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 450 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450] = true := by
  decide +kernel

private theorem windowTree_2250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 2250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250] = true := by
  decide +kernel

private theorem windowTree_11250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 11250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250] = true := by
  decide +kernel

private theorem windowTree_56250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 56250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250, 3125, 6250, 9375, 18750, 28125, 56250] = true := by
  decide +kernel

private theorem windowTree_281250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 281250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250, 3125, 6250, 9375, 18750, 28125, 56250, 15625, 31250, 46875, 93750, 140625, 281250] = true := by
  decide +kernel

private theorem windowTree_1406250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1406250 [1, 2, 3, 6, 9, 18, 5, 10, 15, 30, 45, 90, 25, 50, 75, 150, 225, 450, 125, 250, 375, 750, 1125, 2250, 625, 1250, 1875, 3750, 5625, 11250, 3125, 6250, 9375, 18750, 28125, 56250, 15625, 31250, 46875, 93750, 140625, 281250, 78125, 156250, 234375, 468750, 703125, 1406250] = true := by
  decide +kernel

private theorem windowTree_18_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 18 [1, 2, 3, 6, 9, 18] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact windowTree_18_7
  · exact windowTree_90_7
  · exact windowTree_450_7
  · exact windowTree_2250_7
  · exact windowTree_11250_7
  · exact windowTree_56250_7
  · exact windowTree_281250_7
  · exact windowTree_1406250_7

private theorem windowTree_54_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 54 [1, 2, 3, 6, 9, 18, 27, 54] = true := by
  decide +kernel

private theorem windowTree_270_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 270 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270] = true := by
  decide +kernel

private theorem windowTree_1890_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1890 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 7, 14, 21, 42, 63, 126, 189, 378, 35, 70, 105, 210, 315, 630, 945, 1890] = true := by
  decide +kernel

private theorem windowTree_13230_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 13230 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 7, 14, 21, 42, 63, 126, 189, 378, 35, 70, 105, 210, 315, 630, 945, 1890, 49, 98, 147, 294, 441, 882, 1323, 2646, 245, 490, 735, 1470, 2205, 4410, 6615, 13230] = true := by
  decide +kernel

private theorem windowTree_92610_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 92610 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 7, 14, 21, 42, 63, 126, 189, 378, 35, 70, 105, 210, 315, 630, 945, 1890, 49, 98, 147, 294, 441, 882, 1323, 2646, 245, 490, 735, 1470, 2205, 4410, 6615, 13230, 343, 686, 1029, 2058, 3087, 6174, 9261, 18522, 1715, 3430, 5145, 10290, 15435, 30870, 46305, 92610] = true := by
  decide +kernel

private theorem windowTree_648270_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 648270 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 7, 14, 21, 42, 63, 126, 189, 378, 35, 70, 105, 210, 315, 630, 945, 1890, 49, 98, 147, 294, 441, 882, 1323, 2646, 245, 490, 735, 1470, 2205, 4410, 6615, 13230, 343, 686, 1029, 2058, 3087, 6174, 9261, 18522, 1715, 3430, 5145, 10290, 15435, 30870, 46305, 92610, 2401, 4802, 7203, 14406, 21609, 43218, 64827, 129654, 12005, 24010, 36015, 72030, 108045, 216090, 324135, 648270] = true := by
  decide +kernel

private theorem windowTree_270_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 270 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact windowTree_270_11
  · exact windowTree_1890_11
  · exact windowTree_13230_11
  · exact windowTree_92610_11
  · exact windowTree_648270_11

private theorem windowTree_1350_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1350 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350] = true := by
  decide +kernel

private theorem windowTree_6750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 6750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750] = true := by
  decide +kernel

private theorem windowTree_33750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 33750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750] = true := by
  decide +kernel

private theorem windowTree_168750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 168750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750] = true := by
  decide +kernel

private theorem windowTree_843750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 843750 [1, 2, 3, 6, 9, 18, 27, 54, 5, 10, 15, 30, 45, 90, 135, 270, 25, 50, 75, 150, 225, 450, 675, 1350, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750, 15625, 31250, 46875, 93750, 140625, 281250, 421875, 843750] = true := by
  decide +kernel

private theorem windowTree_54_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 54 [1, 2, 3, 6, 9, 18, 27, 54] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact windowTree_54_7
  · exact windowTree_270_7
  · exact windowTree_1350_7
  · exact windowTree_6750_7
  · exact windowTree_33750_7
  · exact windowTree_168750_7
  · exact windowTree_843750_7

private theorem windowTree_162_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 162 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162] = true := by
  decide +kernel

private theorem windowTree_810_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 810 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810] = true := by
  decide +kernel

private theorem windowTree_5670_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 5670 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670] = true := by
  decide +kernel

private theorem windowTree_73710_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 73710 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 13, 26, 39, 78, 117, 234, 351, 702, 1053, 2106, 65, 130, 195, 390, 585, 1170, 1755, 3510, 5265, 10530, 91, 182, 273, 546, 819, 1638, 2457, 4914, 7371, 14742, 455, 910, 1365, 2730, 4095, 8190, 12285, 24570, 36855, 73710] = true := by
  decide +kernel

private theorem windowTree_958230_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 958230 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 13, 26, 39, 78, 117, 234, 351, 702, 1053, 2106, 65, 130, 195, 390, 585, 1170, 1755, 3510, 5265, 10530, 91, 182, 273, 546, 819, 1638, 2457, 4914, 7371, 14742, 455, 910, 1365, 2730, 4095, 8190, 12285, 24570, 36855, 73710, 169, 338, 507, 1014, 1521, 3042, 4563, 9126, 13689, 27378, 845, 1690, 2535, 5070, 7605, 15210, 22815, 45630, 68445, 136890, 1183, 2366, 3549, 7098, 10647, 21294, 31941, 63882, 95823, 191646, 5915, 11830, 17745, 35490, 53235, 106470, 159705, 319410, 479115, 958230] = true := by
  decide +kernel

private theorem windowTree_5670_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 5670 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670] = true := by
  refine checkWindowTree_of_children (p := 13) (ps := smallPrimes.drop 6) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_5670_17
  · exact windowTree_73710_17
  · exact windowTree_958230_17

private theorem windowTree_62370_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 62370 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 11, 22, 33, 66, 99, 198, 297, 594, 891, 1782, 55, 110, 165, 330, 495, 990, 1485, 2970, 4455, 8910, 77, 154, 231, 462, 693, 1386, 2079, 4158, 6237, 12474, 385, 770, 1155, 2310, 3465, 6930, 10395, 20790, 31185, 62370] = true := by
  decide +kernel

private theorem windowTree_686070_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 686070 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 11, 22, 33, 66, 99, 198, 297, 594, 891, 1782, 55, 110, 165, 330, 495, 990, 1485, 2970, 4455, 8910, 77, 154, 231, 462, 693, 1386, 2079, 4158, 6237, 12474, 385, 770, 1155, 2310, 3465, 6930, 10395, 20790, 31185, 62370, 121, 242, 363, 726, 1089, 2178, 3267, 6534, 9801, 19602, 605, 1210, 1815, 3630, 5445, 10890, 16335, 32670, 49005, 98010, 847, 1694, 2541, 5082, 7623, 15246, 22869, 45738, 68607, 137214, 4235, 8470, 12705, 25410, 38115, 76230, 114345, 228690, 343035, 686070] = true := by
  decide +kernel

private theorem windowTree_5670_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 5670 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_5670_13
  · exact windowTree_62370_13
  · exact windowTree_686070_13

private theorem windowTree_39690_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 39690 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 49, 98, 147, 294, 441, 882, 1323, 2646, 3969, 7938, 245, 490, 735, 1470, 2205, 4410, 6615, 13230, 19845, 39690] = true := by
  decide +kernel

private theorem windowTree_277830_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 277830 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 49, 98, 147, 294, 441, 882, 1323, 2646, 3969, 7938, 245, 490, 735, 1470, 2205, 4410, 6615, 13230, 19845, 39690, 343, 686, 1029, 2058, 3087, 6174, 9261, 18522, 27783, 55566, 1715, 3430, 5145, 10290, 15435, 30870, 46305, 92610, 138915, 277830] = true := by
  decide +kernel

private theorem windowTree_1944810_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1944810 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 7, 14, 21, 42, 63, 126, 189, 378, 567, 1134, 35, 70, 105, 210, 315, 630, 945, 1890, 2835, 5670, 49, 98, 147, 294, 441, 882, 1323, 2646, 3969, 7938, 245, 490, 735, 1470, 2205, 4410, 6615, 13230, 19845, 39690, 343, 686, 1029, 2058, 3087, 6174, 9261, 18522, 27783, 55566, 1715, 3430, 5145, 10290, 15435, 30870, 46305, 92610, 138915, 277830, 2401, 4802, 7203, 14406, 21609, 43218, 64827, 129654, 194481, 388962, 12005, 24010, 36015, 72030, 108045, 216090, 324135, 648270, 972405, 1944810] = true := by
  decide +kernel

private theorem windowTree_810_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 810 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact windowTree_810_11
  · exact windowTree_5670_11
  · exact windowTree_39690_11
  · exact windowTree_277830_11
  · exact windowTree_1944810_11

private theorem windowTree_4050_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 4050 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050] = true := by
  decide +kernel

private theorem windowTree_20250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 20250 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250] = true := by
  decide +kernel

private theorem windowTree_101250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 101250 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 50625, 101250] = true := by
  decide +kernel

private theorem windowTree_506250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 506250 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 50625, 101250, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750, 253125, 506250] = true := by
  decide +kernel

private theorem windowTree_2531250_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 2531250 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 50625, 101250, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750, 253125, 506250, 15625, 31250, 46875, 93750, 140625, 281250, 421875, 843750, 1265625, 2531250] = true := by
  decide +kernel

private theorem windowTree_162_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 162 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact windowTree_162_7
  · exact windowTree_810_7
  · exact windowTree_4050_7
  · exact windowTree_20250_7
  · exact windowTree_101250_7
  · exact windowTree_506250_7
  · exact windowTree_2531250_7

private theorem windowTree_486_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 486 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486] = true := by
  decide +kernel

private theorem windowTree_2430_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 2430 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 1215, 2430] = true := by
  decide +kernel

private theorem windowTree_12150_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 12150 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 1215, 2430, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 6075, 12150] = true := by
  decide +kernel

private theorem windowTree_60750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 60750 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 1215, 2430, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 6075, 12150, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250, 30375, 60750] = true := by
  decide +kernel

private theorem windowTree_303750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 303750 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 1215, 2430, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 6075, 12150, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250, 30375, 60750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 50625, 101250, 151875, 303750] = true := by
  decide +kernel

private theorem windowTree_1518750_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1518750 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 5, 10, 15, 30, 45, 90, 135, 270, 405, 810, 1215, 2430, 25, 50, 75, 150, 225, 450, 675, 1350, 2025, 4050, 6075, 12150, 125, 250, 375, 750, 1125, 2250, 3375, 6750, 10125, 20250, 30375, 60750, 625, 1250, 1875, 3750, 5625, 11250, 16875, 33750, 50625, 101250, 151875, 303750, 3125, 6250, 9375, 18750, 28125, 56250, 84375, 168750, 253125, 506250, 759375, 1518750] = true := by
  decide +kernel

private theorem windowTree_486_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 486 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_486_7
  · exact windowTree_2430_7
  · exact windowTree_12150_7
  · exact windowTree_60750_7
  · exact windowTree_303750_7
  · exact windowTree_1518750_7

private theorem windowTree_1458_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1458 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458] = true := by
  decide +kernel

private theorem windowTree_4374_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 4374 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374] = true := by
  decide +kernel

private theorem windowTree_13122_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 13122 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122] = true := by
  decide +kernel

private theorem windowTree_39366_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 39366 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366] = true := by
  decide +kernel

private theorem windowTree_118098_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 118098 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098] = true := by
  decide +kernel

private theorem windowTree_354294_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 354294 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098, 177147, 354294] = true := by
  decide +kernel

private theorem windowTree_1062882_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1062882 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098, 177147, 354294, 531441, 1062882] = true := by
  decide +kernel

private theorem windowTree_3188646_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 3188646 [1, 2, 3, 6, 9, 18, 27, 54, 81, 162, 243, 486, 729, 1458, 2187, 4374, 6561, 13122, 19683, 39366, 59049, 118098, 177147, 354294, 531441, 1062882, 1594323, 3188646] = true := by
  decide +kernel

theorem windowTree_2_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 2 [1, 2] = true := by
  refine checkWindowTree_of_children (p := 3) (ps := smallPrimes.drop 2) (by decide) (by decide) ?_
  intro e he
  have he' : e < 14 := he
  clear he
  interval_cases e
  · exact windowTree_2_5
  · exact windowTree_6_5
  · exact windowTree_18_5
  · exact windowTree_54_5
  · exact windowTree_162_5
  · exact windowTree_486_5
  · exact windowTree_1458_5
  · exact windowTree_4374_5
  · exact windowTree_13122_5
  · exact windowTree_39366_5
  · exact windowTree_118098_5
  · exact windowTree_354294_5
  · exact windowTree_1062882_5
  · exact windowTree_3188646_5


end LeanLab.OpenProblems.WindowDivisorCount
