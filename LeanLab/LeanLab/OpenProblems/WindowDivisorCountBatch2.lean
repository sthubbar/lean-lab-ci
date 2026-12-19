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


private theorem windowTree_4_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 4 [1, 2, 4] = true := by
  decide +kernel

private theorem windowTree_12_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 12 [1, 2, 4, 3, 6, 12] = true := by
  decide +kernel

private theorem windowTree_60_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 60 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60] = true := by
  decide +kernel

private theorem windowTree_420_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 420 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420] = true := by
  decide +kernel

private theorem windowTree_5460_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 5460 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 13, 26, 52, 39, 78, 156, 65, 130, 260, 195, 390, 780, 91, 182, 364, 273, 546, 1092, 455, 910, 1820, 1365, 2730, 5460] = true := by
  decide +kernel

private theorem windowTree_70980_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 70980 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 13, 26, 52, 39, 78, 156, 65, 130, 260, 195, 390, 780, 91, 182, 364, 273, 546, 1092, 455, 910, 1820, 1365, 2730, 5460, 169, 338, 676, 507, 1014, 2028, 845, 1690, 3380, 2535, 5070, 10140, 1183, 2366, 4732, 3549, 7098, 14196, 5915, 11830, 23660, 17745, 35490, 70980] = true := by
  decide +kernel

private theorem windowTree_922740_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 922740 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 13, 26, 52, 39, 78, 156, 65, 130, 260, 195, 390, 780, 91, 182, 364, 273, 546, 1092, 455, 910, 1820, 1365, 2730, 5460, 169, 338, 676, 507, 1014, 2028, 845, 1690, 3380, 2535, 5070, 10140, 1183, 2366, 4732, 3549, 7098, 14196, 5915, 11830, 23660, 17745, 35490, 70980, 2197, 4394, 8788, 6591, 13182, 26364, 10985, 21970, 43940, 32955, 65910, 131820, 15379, 30758, 61516, 46137, 92274, 184548, 76895, 153790, 307580, 230685, 461370, 922740] = true := by
  decide +kernel

private theorem windowTree_420_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 420 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420] = true := by
  refine checkWindowTree_of_children (p := 13) (ps := smallPrimes.drop 6) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_420_17
  · exact windowTree_5460_17
  · exact windowTree_70980_17
  · exact windowTree_922740_17

private theorem windowTree_4620_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 4620 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 11, 22, 44, 33, 66, 132, 55, 110, 220, 165, 330, 660, 77, 154, 308, 231, 462, 924, 385, 770, 1540, 1155, 2310, 4620] = true := by
  decide +kernel

private theorem windowTree_60060_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 60060 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 11, 22, 44, 33, 66, 132, 55, 110, 220, 165, 330, 660, 77, 154, 308, 231, 462, 924, 385, 770, 1540, 1155, 2310, 4620, 13, 26, 52, 39, 78, 156, 65, 130, 260, 195, 390, 780, 91, 182, 364, 273, 546, 1092, 455, 910, 1820, 1365, 2730, 5460, 143, 286, 572, 429, 858, 1716, 715, 1430, 2860, 2145, 4290, 8580, 1001, 2002, 4004, 3003, 6006, 12012, 5005, 10010, 20020, 15015, 30030, 60060] = true := by
  decide +kernel

private theorem windowTree_780780_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 780780 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 11, 22, 44, 33, 66, 132, 55, 110, 220, 165, 330, 660, 77, 154, 308, 231, 462, 924, 385, 770, 1540, 1155, 2310, 4620, 13, 26, 52, 39, 78, 156, 65, 130, 260, 195, 390, 780, 91, 182, 364, 273, 546, 1092, 455, 910, 1820, 1365, 2730, 5460, 143, 286, 572, 429, 858, 1716, 715, 1430, 2860, 2145, 4290, 8580, 1001, 2002, 4004, 3003, 6006, 12012, 5005, 10010, 20020, 15015, 30030, 60060, 169, 338, 676, 507, 1014, 2028, 845, 1690, 3380, 2535, 5070, 10140, 1183, 2366, 4732, 3549, 7098, 14196, 5915, 11830, 23660, 17745, 35490, 70980, 1859, 3718, 7436, 5577, 11154, 22308, 9295, 18590, 37180, 27885, 55770, 111540, 13013, 26026, 52052, 39039, 78078, 156156, 65065, 130130, 260260, 195195, 390390, 780780] = true := by
  decide +kernel

private theorem windowTree_4620_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 4620 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 11, 22, 44, 33, 66, 132, 55, 110, 220, 165, 330, 660, 77, 154, 308, 231, 462, 924, 385, 770, 1540, 1155, 2310, 4620] = true := by
  refine checkWindowTree_of_children (p := 13) (ps := smallPrimes.drop 6) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_4620_17
  · exact windowTree_60060_17
  · exact windowTree_780780_17

private theorem windowTree_50820_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 50820 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 11, 22, 44, 33, 66, 132, 55, 110, 220, 165, 330, 660, 77, 154, 308, 231, 462, 924, 385, 770, 1540, 1155, 2310, 4620, 121, 242, 484, 363, 726, 1452, 605, 1210, 2420, 1815, 3630, 7260, 847, 1694, 3388, 2541, 5082, 10164, 4235, 8470, 16940, 12705, 25410, 50820] = true := by
  decide +kernel

private theorem windowTree_559020_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 559020 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 11, 22, 44, 33, 66, 132, 55, 110, 220, 165, 330, 660, 77, 154, 308, 231, 462, 924, 385, 770, 1540, 1155, 2310, 4620, 121, 242, 484, 363, 726, 1452, 605, 1210, 2420, 1815, 3630, 7260, 847, 1694, 3388, 2541, 5082, 10164, 4235, 8470, 16940, 12705, 25410, 50820, 1331, 2662, 5324, 3993, 7986, 15972, 6655, 13310, 26620, 19965, 39930, 79860, 9317, 18634, 37268, 27951, 55902, 111804, 46585, 93170, 186340, 139755, 279510, 559020] = true := by
  decide +kernel

private theorem windowTree_420_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 420 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_420_13
  · exact windowTree_4620_13
  · exact windowTree_50820_13
  · exact windowTree_559020_13

private theorem windowTree_2940_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 2940 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 49, 98, 196, 147, 294, 588, 245, 490, 980, 735, 1470, 2940] = true := by
  decide +kernel

private theorem windowTree_20580_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 20580 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 49, 98, 196, 147, 294, 588, 245, 490, 980, 735, 1470, 2940, 343, 686, 1372, 1029, 2058, 4116, 1715, 3430, 6860, 5145, 10290, 20580] = true := by
  decide +kernel

private theorem windowTree_144060_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 144060 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 49, 98, 196, 147, 294, 588, 245, 490, 980, 735, 1470, 2940, 343, 686, 1372, 1029, 2058, 4116, 1715, 3430, 6860, 5145, 10290, 20580, 2401, 4802, 9604, 7203, 14406, 28812, 12005, 24010, 48020, 36015, 72030, 144060] = true := by
  decide +kernel

private theorem windowTree_1008420_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1008420 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 7, 14, 28, 21, 42, 84, 35, 70, 140, 105, 210, 420, 49, 98, 196, 147, 294, 588, 245, 490, 980, 735, 1470, 2940, 343, 686, 1372, 1029, 2058, 4116, 1715, 3430, 6860, 5145, 10290, 20580, 2401, 4802, 9604, 7203, 14406, 28812, 12005, 24010, 48020, 36015, 72030, 144060, 16807, 33614, 67228, 50421, 100842, 201684, 84035, 168070, 336140, 252105, 504210, 1008420] = true := by
  decide +kernel

private theorem windowTree_60_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 60 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_60_11
  · exact windowTree_420_11
  · exact windowTree_2940_11
  · exact windowTree_20580_11
  · exact windowTree_144060_11
  · exact windowTree_1008420_11

private theorem windowTree_300_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 300 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300] = true := by
  decide +kernel

private theorem windowTree_1500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500] = true := by
  decide +kernel

private theorem windowTree_7500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 7500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500] = true := by
  decide +kernel

private theorem windowTree_37500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 37500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500, 3125, 6250, 12500, 9375, 18750, 37500] = true := by
  decide +kernel

private theorem windowTree_187500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 187500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500, 3125, 6250, 12500, 9375, 18750, 37500, 15625, 31250, 62500, 46875, 93750, 187500] = true := by
  decide +kernel

private theorem windowTree_937500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 937500 [1, 2, 4, 3, 6, 12, 5, 10, 20, 15, 30, 60, 25, 50, 100, 75, 150, 300, 125, 250, 500, 375, 750, 1500, 625, 1250, 2500, 1875, 3750, 7500, 3125, 6250, 12500, 9375, 18750, 37500, 15625, 31250, 62500, 46875, 93750, 187500, 78125, 156250, 312500, 234375, 468750, 937500] = true := by
  decide +kernel

private theorem windowTree_12_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 12 [1, 2, 4, 3, 6, 12] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact windowTree_12_7
  · exact windowTree_60_7
  · exact windowTree_300_7
  · exact windowTree_1500_7
  · exact windowTree_7500_7
  · exact windowTree_37500_7
  · exact windowTree_187500_7
  · exact windowTree_937500_7

private theorem windowTree_36_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 36 [1, 2, 4, 3, 6, 12, 9, 18, 36] = true := by
  decide +kernel

private theorem windowTree_180_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 180 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180] = true := by
  decide +kernel

private theorem windowTree_1260_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1260 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260] = true := by
  decide +kernel

private theorem windowTree_8820_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 8820 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820] = true := by
  decide +kernel

private theorem windowTree_61740_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 61740 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740] = true := by
  decide +kernel

private theorem windowTree_432180_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 432180 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180] = true := by
  decide +kernel

private theorem windowTree_3025260_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 3025260 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180, 16807, 33614, 67228, 50421, 100842, 201684, 151263, 302526, 605052, 84035, 168070, 336140, 252105, 504210, 1008420, 756315, 1512630, 3025260] = true := by
  decide +kernel

private theorem windowTree_180_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 180 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_180_11
  · exact windowTree_1260_11
  · exact windowTree_8820_11
  · exact windowTree_61740_11
  · exact windowTree_432180_11
  · exact windowTree_3025260_11

private theorem windowTree_900_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900] = true := by
  decide +kernel

private theorem windowTree_9900_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 9900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 11, 22, 44, 33, 66, 132, 99, 198, 396, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900] = true := by
  decide +kernel

private theorem windowTree_108900_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 108900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 11, 22, 44, 33, 66, 132, 99, 198, 396, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 3025, 6050, 12100, 9075, 18150, 36300, 27225, 54450, 108900] = true := by
  decide +kernel

private theorem windowTree_1197900_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 1197900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 11, 22, 44, 33, 66, 132, 99, 198, 396, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 3025, 6050, 12100, 9075, 18150, 36300, 27225, 54450, 108900, 1331, 2662, 5324, 3993, 7986, 15972, 11979, 23958, 47916, 6655, 13310, 26620, 19965, 39930, 79860, 59895, 119790, 239580, 33275, 66550, 133100, 99825, 199650, 399300, 299475, 598950, 1197900] = true := by
  decide +kernel

private theorem windowTree_900_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_900_13
  · exact windowTree_9900_13
  · exact windowTree_108900_13
  · exact windowTree_1197900_13

private theorem windowTree_6300_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 6300 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300] = true := by
  decide +kernel

private theorem windowTree_69300_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 69300 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 11, 22, 44, 33, 66, 132, 99, 198, 396, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900, 77, 154, 308, 231, 462, 924, 693, 1386, 2772, 385, 770, 1540, 1155, 2310, 4620, 3465, 6930, 13860, 1925, 3850, 7700, 5775, 11550, 23100, 17325, 34650, 69300] = true := by
  decide +kernel

private theorem windowTree_762300_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 762300 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 11, 22, 44, 33, 66, 132, 99, 198, 396, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900, 77, 154, 308, 231, 462, 924, 693, 1386, 2772, 385, 770, 1540, 1155, 2310, 4620, 3465, 6930, 13860, 1925, 3850, 7700, 5775, 11550, 23100, 17325, 34650, 69300, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 3025, 6050, 12100, 9075, 18150, 36300, 27225, 54450, 108900, 847, 1694, 3388, 2541, 5082, 10164, 7623, 15246, 30492, 4235, 8470, 16940, 12705, 25410, 50820, 38115, 76230, 152460, 21175, 42350, 84700, 63525, 127050, 254100, 190575, 381150, 762300] = true := by
  decide +kernel

private theorem windowTree_6300_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 6300 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_6300_13
  · exact windowTree_69300_13
  · exact windowTree_762300_13

private theorem windowTree_44100_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 44100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 1225, 2450, 4900, 3675, 7350, 14700, 11025, 22050, 44100] = true := by
  decide +kernel

private theorem windowTree_308700_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 308700 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 1225, 2450, 4900, 3675, 7350, 14700, 11025, 22050, 44100, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 8575, 17150, 34300, 25725, 51450, 102900, 77175, 154350, 308700] = true := by
  decide +kernel

private theorem windowTree_2160900_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 2160900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 7, 14, 28, 21, 42, 84, 63, 126, 252, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 1225, 2450, 4900, 3675, 7350, 14700, 11025, 22050, 44100, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 8575, 17150, 34300, 25725, 51450, 102900, 77175, 154350, 308700, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180, 60025, 120050, 240100, 180075, 360150, 720300, 540225, 1080450, 2160900] = true := by
  decide +kernel

private theorem windowTree_900_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact windowTree_900_11
  · exact windowTree_6300_11
  · exact windowTree_44100_11
  · exact windowTree_308700_11
  · exact windowTree_2160900_11

private theorem windowTree_4500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 4500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500] = true := by
  decide +kernel

private theorem windowTree_22500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 22500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500] = true := by
  decide +kernel

private theorem windowTree_112500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 112500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500] = true := by
  decide +kernel

private theorem windowTree_562500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 562500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 15625, 31250, 62500, 46875, 93750, 187500, 140625, 281250, 562500] = true := by
  decide +kernel

private theorem windowTree_2812500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 2812500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 5, 10, 20, 15, 30, 60, 45, 90, 180, 25, 50, 100, 75, 150, 300, 225, 450, 900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 15625, 31250, 62500, 46875, 93750, 187500, 140625, 281250, 562500, 78125, 156250, 312500, 234375, 468750, 937500, 703125, 1406250, 2812500] = true := by
  decide +kernel

private theorem windowTree_36_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 36 [1, 2, 4, 3, 6, 12, 9, 18, 36] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact windowTree_36_7
  · exact windowTree_180_7
  · exact windowTree_900_7
  · exact windowTree_4500_7
  · exact windowTree_22500_7
  · exact windowTree_112500_7
  · exact windowTree_562500_7
  · exact windowTree_2812500_7

private theorem windowTree_108_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 108 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108] = true := by
  decide +kernel

private theorem windowTree_756_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 756 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756] = true := by
  decide +kernel

private theorem windowTree_5292_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 5292 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292] = true := by
  decide +kernel

private theorem windowTree_37044_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 37044 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044] = true := by
  decide +kernel

private theorem windowTree_259308_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 259308 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 64827, 129654, 259308] = true := by
  decide +kernel

private theorem windowTree_1815156_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1815156 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 64827, 129654, 259308, 16807, 33614, 67228, 50421, 100842, 201684, 151263, 302526, 605052, 453789, 907578, 1815156] = true := by
  decide +kernel

private theorem windowTree_108_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 108 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_108_11
  · exact windowTree_756_11
  · exact windowTree_5292_11
  · exact windowTree_37044_11
  · exact windowTree_259308_11
  · exact windowTree_1815156_11

private theorem windowTree_540_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540] = true := by
  decide +kernel

private theorem windowTree_5940_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 5940 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940] = true := by
  decide +kernel

private theorem windowTree_77220_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 77220 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 13, 26, 52, 39, 78, 156, 117, 234, 468, 351, 702, 1404, 65, 130, 260, 195, 390, 780, 585, 1170, 2340, 1755, 3510, 7020, 143, 286, 572, 429, 858, 1716, 1287, 2574, 5148, 3861, 7722, 15444, 715, 1430, 2860, 2145, 4290, 8580, 6435, 12870, 25740, 19305, 38610, 77220] = true := by
  decide +kernel

private theorem windowTree_1003860_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 1003860 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 13, 26, 52, 39, 78, 156, 117, 234, 468, 351, 702, 1404, 65, 130, 260, 195, 390, 780, 585, 1170, 2340, 1755, 3510, 7020, 143, 286, 572, 429, 858, 1716, 1287, 2574, 5148, 3861, 7722, 15444, 715, 1430, 2860, 2145, 4290, 8580, 6435, 12870, 25740, 19305, 38610, 77220, 169, 338, 676, 507, 1014, 2028, 1521, 3042, 6084, 4563, 9126, 18252, 845, 1690, 3380, 2535, 5070, 10140, 7605, 15210, 30420, 22815, 45630, 91260, 1859, 3718, 7436, 5577, 11154, 22308, 16731, 33462, 66924, 50193, 100386, 200772, 9295, 18590, 37180, 27885, 55770, 111540, 83655, 167310, 334620, 250965, 501930, 1003860] = true := by
  decide +kernel

private theorem windowTree_5940_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 5940 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940] = true := by
  refine checkWindowTree_of_children (p := 13) (ps := smallPrimes.drop 6) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_5940_17
  · exact windowTree_77220_17
  · exact windowTree_1003860_17

private theorem windowTree_65340_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 65340 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 3267, 6534, 13068, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 16335, 32670, 65340] = true := by
  decide +kernel

private theorem windowTree_718740_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 718740 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 3267, 6534, 13068, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 16335, 32670, 65340, 1331, 2662, 5324, 3993, 7986, 15972, 11979, 23958, 47916, 35937, 71874, 143748, 6655, 13310, 26620, 19965, 39930, 79860, 59895, 119790, 239580, 179685, 359370, 718740] = true := by
  decide +kernel

private theorem windowTree_540_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_540_13
  · exact windowTree_5940_13
  · exact windowTree_65340_13
  · exact windowTree_718740_13

private theorem windowTree_3780_19 :
    checkWindowTree windowExceptions (smallPrimes.drop 7) [17, 13, 11, 7, 5, 3, 2] 3780 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780] = true := by
  decide +kernel

private theorem windowTree_64260_19 :
    checkWindowTree windowExceptions (smallPrimes.drop 7) [17, 13, 11, 7, 5, 3, 2] 64260 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 17, 34, 68, 51, 102, 204, 153, 306, 612, 459, 918, 1836, 85, 170, 340, 255, 510, 1020, 765, 1530, 3060, 2295, 4590, 9180, 119, 238, 476, 357, 714, 1428, 1071, 2142, 4284, 3213, 6426, 12852, 595, 1190, 2380, 1785, 3570, 7140, 5355, 10710, 21420, 16065, 32130, 64260] = true := by
  decide +kernel

private theorem windowTree_1092420_19 :
    checkWindowTree windowExceptions (smallPrimes.drop 7) [17, 13, 11, 7, 5, 3, 2] 1092420 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 17, 34, 68, 51, 102, 204, 153, 306, 612, 459, 918, 1836, 85, 170, 340, 255, 510, 1020, 765, 1530, 3060, 2295, 4590, 9180, 119, 238, 476, 357, 714, 1428, 1071, 2142, 4284, 3213, 6426, 12852, 595, 1190, 2380, 1785, 3570, 7140, 5355, 10710, 21420, 16065, 32130, 64260, 289, 578, 1156, 867, 1734, 3468, 2601, 5202, 10404, 7803, 15606, 31212, 1445, 2890, 5780, 4335, 8670, 17340, 13005, 26010, 52020, 39015, 78030, 156060, 2023, 4046, 8092, 6069, 12138, 24276, 18207, 36414, 72828, 54621, 109242, 218484, 10115, 20230, 40460, 30345, 60690, 121380, 91035, 182070, 364140, 273105, 546210, 1092420] = true := by
  decide +kernel

private theorem windowTree_3780_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 3780 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780] = true := by
  refine checkWindowTree_of_children (p := 17) (ps := smallPrimes.drop 7) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_3780_19
  · exact windowTree_64260_19
  · exact windowTree_1092420_19

private theorem windowTree_49140_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 49140 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 13, 26, 52, 39, 78, 156, 117, 234, 468, 351, 702, 1404, 65, 130, 260, 195, 390, 780, 585, 1170, 2340, 1755, 3510, 7020, 91, 182, 364, 273, 546, 1092, 819, 1638, 3276, 2457, 4914, 9828, 455, 910, 1820, 1365, 2730, 5460, 4095, 8190, 16380, 12285, 24570, 49140] = true := by
  decide +kernel

private theorem windowTree_638820_17 :
    checkWindowTree windowExceptions (smallPrimes.drop 6) [13, 11, 7, 5, 3, 2] 638820 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 13, 26, 52, 39, 78, 156, 117, 234, 468, 351, 702, 1404, 65, 130, 260, 195, 390, 780, 585, 1170, 2340, 1755, 3510, 7020, 91, 182, 364, 273, 546, 1092, 819, 1638, 3276, 2457, 4914, 9828, 455, 910, 1820, 1365, 2730, 5460, 4095, 8190, 16380, 12285, 24570, 49140, 169, 338, 676, 507, 1014, 2028, 1521, 3042, 6084, 4563, 9126, 18252, 845, 1690, 3380, 2535, 5070, 10140, 7605, 15210, 30420, 22815, 45630, 91260, 1183, 2366, 4732, 3549, 7098, 14196, 10647, 21294, 42588, 31941, 63882, 127764, 5915, 11830, 23660, 17745, 35490, 70980, 53235, 106470, 212940, 159705, 319410, 638820] = true := by
  decide +kernel

private theorem windowTree_3780_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 3780 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780] = true := by
  refine checkWindowTree_of_children (p := 13) (ps := smallPrimes.drop 6) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_3780_17
  · exact windowTree_49140_17
  · exact windowTree_638820_17

private theorem windowTree_41580_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 41580 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 77, 154, 308, 231, 462, 924, 693, 1386, 2772, 2079, 4158, 8316, 385, 770, 1540, 1155, 2310, 4620, 3465, 6930, 13860, 10395, 20790, 41580] = true := by
  decide +kernel

private theorem windowTree_457380_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 457380 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 77, 154, 308, 231, 462, 924, 693, 1386, 2772, 2079, 4158, 8316, 385, 770, 1540, 1155, 2310, 4620, 3465, 6930, 13860, 10395, 20790, 41580, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 3267, 6534, 13068, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 16335, 32670, 65340, 847, 1694, 3388, 2541, 5082, 10164, 7623, 15246, 30492, 22869, 45738, 91476, 4235, 8470, 16940, 12705, 25410, 50820, 38115, 76230, 152460, 114345, 228690, 457380] = true := by
  decide +kernel

private theorem windowTree_3780_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 3780 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_3780_13
  · exact windowTree_41580_13
  · exact windowTree_457380_13

private theorem windowTree_26460_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 26460 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460] = true := by
  decide +kernel

private theorem windowTree_185220_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 185220 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220] = true := by
  decide +kernel

private theorem windowTree_1296540_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1296540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 64827, 129654, 259308, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180, 324135, 648270, 1296540] = true := by
  decide +kernel

private theorem windowTree_540_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 540 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact windowTree_540_11
  · exact windowTree_3780_11
  · exact windowTree_26460_11
  · exact windowTree_185220_11
  · exact windowTree_1296540_11

private theorem windowTree_2700_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 2700 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700] = true := by
  decide +kernel

private theorem windowTree_13500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 13500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500] = true := by
  decide +kernel

private theorem windowTree_67500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 67500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500] = true := by
  decide +kernel

private theorem windowTree_337500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 337500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500] = true := by
  decide +kernel

private theorem windowTree_1687500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1687500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500, 15625, 31250, 62500, 46875, 93750, 187500, 140625, 281250, 562500, 421875, 843750, 1687500] = true := by
  decide +kernel

private theorem windowTree_108_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 108 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 7 := he
  clear he
  interval_cases e
  · exact windowTree_108_7
  · exact windowTree_540_7
  · exact windowTree_2700_7
  · exact windowTree_13500_7
  · exact windowTree_67500_7
  · exact windowTree_337500_7
  · exact windowTree_1687500_7

private theorem windowTree_324_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 324 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324] = true := by
  decide +kernel

private theorem windowTree_1620_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1620 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620] = true := by
  decide +kernel

private theorem windowTree_11340_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 11340 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340] = true := by
  decide +kernel

private theorem windowTree_79380_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 79380 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380] = true := by
  decide +kernel

private theorem windowTree_555660_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 555660 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 27783, 55566, 111132, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220, 138915, 277830, 555660] = true := by
  decide +kernel

private theorem windowTree_3889620_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 3889620 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 27783, 55566, 111132, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220, 138915, 277830, 555660, 2401, 4802, 9604, 7203, 14406, 28812, 21609, 43218, 86436, 64827, 129654, 259308, 194481, 388962, 777924, 12005, 24010, 48020, 36015, 72030, 144060, 108045, 216090, 432180, 324135, 648270, 1296540, 972405, 1944810, 3889620] = true := by
  decide +kernel

private theorem windowTree_1620_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1620 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact windowTree_1620_11
  · exact windowTree_11340_11
  · exact windowTree_79380_11
  · exact windowTree_555660_11
  · exact windowTree_3889620_11

private theorem windowTree_8100_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 8100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100] = true := by
  decide +kernel

private theorem windowTree_89100_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 89100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 891, 1782, 3564, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 4455, 8910, 17820, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900, 7425, 14850, 29700, 22275, 44550, 89100] = true := by
  decide +kernel

private theorem windowTree_980100_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 980100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 891, 1782, 3564, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 4455, 8910, 17820, 275, 550, 1100, 825, 1650, 3300, 2475, 4950, 9900, 7425, 14850, 29700, 22275, 44550, 89100, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 3267, 6534, 13068, 9801, 19602, 39204, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 16335, 32670, 65340, 49005, 98010, 196020, 3025, 6050, 12100, 9075, 18150, 36300, 27225, 54450, 108900, 81675, 163350, 326700, 245025, 490050, 980100] = true := by
  decide +kernel

private theorem windowTree_8100_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 8100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_8100_13
  · exact windowTree_89100_13
  · exact windowTree_980100_13

private theorem windowTree_56700_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 56700 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 4725, 9450, 18900, 14175, 28350, 56700] = true := by
  decide +kernel

private theorem windowTree_396900_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 396900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 4725, 9450, 18900, 14175, 28350, 56700, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380, 1225, 2450, 4900, 3675, 7350, 14700, 11025, 22050, 44100, 33075, 66150, 132300, 99225, 198450, 396900] = true := by
  decide +kernel

private theorem windowTree_2778300_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 2778300 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 175, 350, 700, 525, 1050, 2100, 1575, 3150, 6300, 4725, 9450, 18900, 14175, 28350, 56700, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380, 1225, 2450, 4900, 3675, 7350, 14700, 11025, 22050, 44100, 33075, 66150, 132300, 99225, 198450, 396900, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 27783, 55566, 111132, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220, 138915, 277830, 555660, 8575, 17150, 34300, 25725, 51450, 102900, 77175, 154350, 308700, 231525, 463050, 926100, 694575, 1389150, 2778300] = true := by
  decide +kernel

private theorem windowTree_8100_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 8100 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_8100_11
  · exact windowTree_56700_11
  · exact windowTree_396900_11
  · exact windowTree_2778300_11

private theorem windowTree_40500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 40500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500] = true := by
  decide +kernel

private theorem windowTree_202500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 202500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500] = true := by
  decide +kernel

private theorem windowTree_1012500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1012500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500, 253125, 506250, 1012500] = true := by
  decide +kernel

private theorem windowTree_324_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 324 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_324_7
  · exact windowTree_1620_7
  · exact windowTree_8100_7
  · exact windowTree_40500_7
  · exact windowTree_202500_7
  · exact windowTree_1012500_7

private theorem windowTree_972_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 972 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972] = true := by
  decide +kernel

private theorem windowTree_4860_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 4860 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860] = true := by
  decide +kernel

private theorem windowTree_53460_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 53460 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 891, 1782, 3564, 2673, 5346, 10692, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 4455, 8910, 17820, 13365, 26730, 53460] = true := by
  decide +kernel

private theorem windowTree_588060_13 :
    checkWindowTree windowExceptions (smallPrimes.drop 5) [11, 7, 5, 3, 2] 588060 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 11, 22, 44, 33, 66, 132, 99, 198, 396, 297, 594, 1188, 891, 1782, 3564, 2673, 5346, 10692, 55, 110, 220, 165, 330, 660, 495, 990, 1980, 1485, 2970, 5940, 4455, 8910, 17820, 13365, 26730, 53460, 121, 242, 484, 363, 726, 1452, 1089, 2178, 4356, 3267, 6534, 13068, 9801, 19602, 39204, 29403, 58806, 117612, 605, 1210, 2420, 1815, 3630, 7260, 5445, 10890, 21780, 16335, 32670, 65340, 49005, 98010, 196020, 147015, 294030, 588060] = true := by
  decide +kernel

private theorem windowTree_4860_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 4860 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860] = true := by
  refine checkWindowTree_of_children (p := 11) (ps := smallPrimes.drop 5) (by decide) (by decide) ?_
  intro e he
  have he' : e < 3 := he
  clear he
  interval_cases e
  · exact windowTree_4860_13
  · exact windowTree_53460_13
  · exact windowTree_588060_13

private theorem windowTree_34020_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 34020 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 1701, 3402, 6804, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 8505, 17010, 34020] = true := by
  decide +kernel

private theorem windowTree_238140_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 238140 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 1701, 3402, 6804, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 8505, 17010, 34020, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 11907, 23814, 47628, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380, 59535, 119070, 238140] = true := by
  decide +kernel

private theorem windowTree_1666980_11 :
    checkWindowTree windowExceptions (smallPrimes.drop 4) [7, 5, 3, 2] 1666980 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 7, 14, 28, 21, 42, 84, 63, 126, 252, 189, 378, 756, 567, 1134, 2268, 1701, 3402, 6804, 35, 70, 140, 105, 210, 420, 315, 630, 1260, 945, 1890, 3780, 2835, 5670, 11340, 8505, 17010, 34020, 49, 98, 196, 147, 294, 588, 441, 882, 1764, 1323, 2646, 5292, 3969, 7938, 15876, 11907, 23814, 47628, 245, 490, 980, 735, 1470, 2940, 2205, 4410, 8820, 6615, 13230, 26460, 19845, 39690, 79380, 59535, 119070, 238140, 343, 686, 1372, 1029, 2058, 4116, 3087, 6174, 12348, 9261, 18522, 37044, 27783, 55566, 111132, 83349, 166698, 333396, 1715, 3430, 6860, 5145, 10290, 20580, 15435, 30870, 61740, 46305, 92610, 185220, 138915, 277830, 555660, 416745, 833490, 1666980] = true := by
  decide +kernel

private theorem windowTree_4860_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 4860 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860] = true := by
  refine checkWindowTree_of_children (p := 7) (ps := smallPrimes.drop 4) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_4860_11
  · exact windowTree_34020_11
  · exact windowTree_238140_11
  · exact windowTree_1666980_11

private theorem windowTree_24300_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 24300 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300] = true := by
  decide +kernel

private theorem windowTree_121500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 121500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 30375, 60750, 121500] = true := by
  decide +kernel

private theorem windowTree_607500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 607500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 30375, 60750, 121500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500, 151875, 303750, 607500] = true := by
  decide +kernel

private theorem windowTree_3037500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 3037500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 30375, 60750, 121500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500, 151875, 303750, 607500, 3125, 6250, 12500, 9375, 18750, 37500, 28125, 56250, 112500, 84375, 168750, 337500, 253125, 506250, 1012500, 759375, 1518750, 3037500] = true := by
  decide +kernel

private theorem windowTree_972_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 972 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 6 := he
  clear he
  interval_cases e
  · exact windowTree_972_7
  · exact windowTree_4860_7
  · exact windowTree_24300_7
  · exact windowTree_121500_7
  · exact windowTree_607500_7
  · exact windowTree_3037500_7

private theorem windowTree_2916_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 2916 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916] = true := by
  decide +kernel

private theorem windowTree_14580_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 14580 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 3645, 7290, 14580] = true := by
  decide +kernel

private theorem windowTree_72900_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 72900 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 3645, 7290, 14580, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300, 18225, 36450, 72900] = true := by
  decide +kernel

private theorem windowTree_364500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 364500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 3645, 7290, 14580, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300, 18225, 36450, 72900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 30375, 60750, 121500, 91125, 182250, 364500] = true := by
  decide +kernel

private theorem windowTree_1822500_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1822500 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 5, 10, 20, 15, 30, 60, 45, 90, 180, 135, 270, 540, 405, 810, 1620, 1215, 2430, 4860, 3645, 7290, 14580, 25, 50, 100, 75, 150, 300, 225, 450, 900, 675, 1350, 2700, 2025, 4050, 8100, 6075, 12150, 24300, 18225, 36450, 72900, 125, 250, 500, 375, 750, 1500, 1125, 2250, 4500, 3375, 6750, 13500, 10125, 20250, 40500, 30375, 60750, 121500, 91125, 182250, 364500, 625, 1250, 2500, 1875, 3750, 7500, 5625, 11250, 22500, 16875, 33750, 67500, 50625, 101250, 202500, 151875, 303750, 607500, 455625, 911250, 1822500] = true := by
  decide +kernel

private theorem windowTree_2916_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 2916 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 5 := he
  clear he
  interval_cases e
  · exact windowTree_2916_7
  · exact windowTree_14580_7
  · exact windowTree_72900_7
  · exact windowTree_364500_7
  · exact windowTree_1822500_7

private theorem windowTree_8748_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 8748 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748] = true := by
  decide +kernel

private theorem windowTree_26244_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 26244 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244] = true := by
  decide +kernel

private theorem windowTree_78732_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 78732 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732] = true := by
  decide +kernel

private theorem windowTree_236196_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 236196 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732, 59049, 118098, 236196] = true := by
  decide +kernel

private theorem windowTree_708588_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 708588 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732, 59049, 118098, 236196, 177147, 354294, 708588] = true := by
  decide +kernel

private theorem windowTree_2125764_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 2125764 [1, 2, 4, 3, 6, 12, 9, 18, 36, 27, 54, 108, 81, 162, 324, 243, 486, 972, 729, 1458, 2916, 2187, 4374, 8748, 6561, 13122, 26244, 19683, 39366, 78732, 59049, 118098, 236196, 177147, 354294, 708588, 531441, 1062882, 2125764] = true := by
  decide +kernel

theorem windowTree_4_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 4 [1, 2, 4] = true := by
  refine checkWindowTree_of_children (p := 3) (ps := smallPrimes.drop 2) (by decide) (by decide) ?_
  intro e he
  have he' : e < 13 := he
  clear he
  interval_cases e
  · exact windowTree_4_5
  · exact windowTree_12_5
  · exact windowTree_36_5
  · exact windowTree_108_5
  · exact windowTree_324_5
  · exact windowTree_972_5
  · exact windowTree_2916_5
  · exact windowTree_8748_5
  · exact windowTree_26244_5
  · exact windowTree_78732_5
  · exact windowTree_236196_5
  · exact windowTree_708588_5
  · exact windowTree_2125764_5


end LeanLab.OpenProblems.WindowDivisorCount
