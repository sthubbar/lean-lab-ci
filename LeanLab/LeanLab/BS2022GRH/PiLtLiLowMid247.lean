/-
AI wrote this Lean code for AGY task247. Binary Goldbach is open.
Verified window certificates for `primeCount p < liPV p` on `10201 ≤ p < 10 ^ 7`.
-/
import LeanLab.BS2022GRH.PiLtLiWindow247

namespace LeanLab.BS2022GRH.PiLtLiLowMid247

open Real Finset
open LeanLab.BS2022GRH.PiLtLiWindow247

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem wchk_0 :
    checkWindow 10201 64 7 1252 9230248 1000000 1267111230 1000000 = some 1298 := by
  decide +kernel

private theorem wchk_1 :
    checkWindow 10649 64 8 1298 9273224 1000000 1315531837 1000000 = some 1351 := by
  decide +kernel

private theorem wchk_2 :
    checkWindow 11161 64 8 1351 9320182 1000000 1370601432 1000000 = some 1400 := by
  decide +kernel

private theorem wchk_3 :
    checkWindow 11673 64 9 1400 9365034 1000000 1425400787 1000000 = some 1463 := by
  decide +kernel

private theorem wchk_4 :
    checkWindow 12249 64 9 1463 9413200 1000000 1486744132 1000000 = some 1529 := by
  decide +kernel

private theorem wchk_5 :
    checkWindow 12825 64 10 1529 9459152 1000000 1547781959 1000000 = some 1596 := by
  decide +kernel

private theorem wchk_6 :
    checkWindow 13465 64 10 1596 9507850 1000000 1615262829 1000000 = some 1662 := by
  decide +kernel

private theorem wchk_7 :
    checkWindow 14105 64 11 1662 9554285 1000000 1682407376 1000000 = some 1734 := by
  decide +kernel

private theorem wchk_8 :
    checkWindow 14809 64 11 1734 9602991 1000000 1755899129 1000000 = some 1811 := by
  decide +kernel

private theorem wchk_9 :
    checkWindow 15513 64 12 1811 9649434 1000000 1829028163 1000000 = some 1891 := by
  decide +kernel

private theorem wchk_10 :
    checkWindow 16281 64 12 1891 9697755 1000000 1908414152 1000000 = some 1967 := by
  decide +kernel

private theorem wchk_11 :
    checkWindow 17049 64 13 1967 9744000 1000000 1987415132 1000000 = some 2048 := by
  decide +kernel

private theorem wchk_12 :
    checkWindow 17881 64 13 2048 9791569 1000000 2072587193 1000000 = some 2135 := by
  decide +kernel

private theorem wchk_13 :
    checkWindow 18713 64 14 2135 9837010 1000000 2157356360 1000000 = some 2224 := by
  decide +kernel

private theorem wchk_14 :
    checkWindow 19609 64 15 2224 9883759 1000000 2248219272 1000000 = some 2321 := by
  decide +kernel

private theorem wchk_15 :
    checkWindow 20569 64 16 2321 9931546 1000000 2345107755 1000000 = some 2424 := by
  decide +kernel

private theorem wchk_16 :
    checkWindow 21593 64 16 2424 9980127 1000000 2447955137 1000000 = some 2525 := by
  decide +kernel

private theorem wchk_17 :
    checkWindow 22617 64 17 2525 10026458 1000000 2550315269 1000000 = some 2637 := by
  decide +kernel

private theorem wchk_18 :
    checkWindow 23705 64 18 2637 10073442 1000000 2658567851 1000000 = some 2748 := by
  decide +kernel

private theorem wchk_19 :
    checkWindow 24857 64 19 2748 10120895 1000000 2772652113 1000000 = some 2866 := by
  decide +kernel

private theorem wchk_20 :
    checkWindow 26073 64 20 2866 10168656 1000000 2892509220 1000000 = some 2991 := by
  decide +kernel

private theorem wchk_21 :
    checkWindow 27353 64 21 2991 10216582 1000000 3018082369 1000000 = some 3125 := by
  decide +kernel

private theorem wchk_22 :
    checkWindow 28697 64 22 3125 10264548 1000000 3149316875 1000000 = some 3255 := by
  decide +kernel

private theorem wchk_23 :
    checkWindow 30105 64 28 3255 10312447 1000000 3286160201 1000000 = some 3426 := by
  decide +kernel

private theorem wchk_24 :
    checkWindow 31897 64 29 3426 10370268 1000000 3459429276 1000000 = some 3614 := by
  decide +kernel

private theorem wchk_25 :
    checkWindow 33753 64 31 3614 10427001 1000000 3637900364 1000000 = some 3797 := by
  decide +kernel

private theorem wchk_26 :
    checkWindow 35737 64 33 3797 10484018 1000000 3827639275 1000000 = some 4002 := by
  decide +kernel

private theorem wchk_27 :
    checkWindow 37849 64 35 4002 10541389 1000000 4028520972 1000000 = some 4210 := by
  decide +kernel

private theorem wchk_28 :
    checkWindow 40089 64 37 4210 10598867 1000000 4240420180 1000000 = some 4439 := by
  decide +kernel

private theorem wchk_29 :
    checkWindow 42457 64 39 4439 10656250 1000000 4463217715 1000000 = some 4669 := by
  decide +kernel

private theorem wchk_30 :
    checkWindow 44953 64 42 4669 10713374 1000000 4696800352 1000000 = some 4911 := by
  decide +kernel

private theorem wchk_31 :
    checkWindow 47641 64 44 4911 10771450 1000000 4947001509 1000000 = some 5176 := by
  decide +kernel

private theorem wchk_32 :
    checkWindow 50457 64 47 5176 10828877 1000000 5207716040 1000000 = some 5451 := by
  decide +kernel

private theorem wchk_33 :
    checkWindow 53465 64 50 5451 10886783 1000000 5484727237 1000000 = some 5745 := by
  decide +kernel

private theorem wchk_34 :
    checkWindow 56665 64 53 5745 10944913 1000000 5777853653 1000000 = some 6062 := by
  decide +kernel

private theorem wchk_35 :
    checkWindow 60057 64 56 6062 11003050 1000000 6086921814 1000000 = some 6379 := by
  decide +kernel

private theorem wchk_36 :
    checkWindow 63641 64 59 6379 11061014 1000000 6411766364 1000000 = some 6714 := by
  decide +kernel

private theorem wchk_37 :
    checkWindow 67417 64 63 6714 11118832 1000000 6752229951 1000000 = some 7077 := by
  decide +kernel

private theorem wchk_38 :
    checkWindow 71449 64 66 7077 11176816 1000000 7113882701 1000000 = some 7454 := by
  decide +kernel

private theorem wchk_39 :
    checkWindow 75673 64 70 7454 11234206 1000000 7490808357 1000000 = some 7847 := by
  decide +kernel

private theorem wchk_40 :
    checkWindow 80153 64 75 7847 11291703 1000000 7888539681 1000000 = some 8272 := by
  decide +kernel

private theorem wchk_41 :
    checkWindow 84953 64 79 8272 11349857 1000000 8312503330 1000000 = some 8715 := by
  decide +kernel

private theorem wchk_42 :
    checkWindow 90009 64 84 8715 11407666 1000000 8756803546 1000000 = some 9194 := by
  decide +kernel

private theorem wchk_43 :
    checkWindow 95385 64 89 9194 11465677 1000000 9226831891 1000000 = some 9678 := by
  decide +kernel

private theorem wchk_44 :
    checkWindow 101081 64 94 9678 11523678 1000000 9722325263 1000000 = some 10206 := by
  decide +kernel

private theorem wchk_45 :
    checkWindow 107097 64 100 10206 11581491 1000000 10243032671 1000000 = some 10749 := by
  decide +kernel

private theorem wchk_46 :
    checkWindow 113497 64 106 10749 11639532 1000000 10794212863 1000000 = some 11324 := by
  decide +kernel

private theorem wchk_47 :
    checkWindow 120281 64 112 11324 11697586 1000000 11375557633 1000000 = some 11936 := by
  decide +kernel

private theorem wchk_48 :
    checkWindow 127449 64 119 11936 11755472 1000000 11986772731 1000000 = some 12583 := by
  decide +kernel

private theorem wchk_49 :
    checkWindow 135065 64 126 12583 11813687 1000000 12632994557 1000000 = some 13272 := by
  decide +kernel

private theorem wchk_50 :
    checkWindow 143129 64 134 13272 11871576 1000000 13313867757 1000000 = some 14000 := by
  decide +kernel

private theorem wchk_51 :
    checkWindow 151705 64 142 14000 11929722 1000000 14034442488 1000000 = some 14752 := by
  decide +kernel

private theorem wchk_52 :
    checkWindow 160793 64 150 14752 11987883 1000000 14794324575 1000000 = some 15535 := by
  decide +kernel

private theorem wchk_53 :
    checkWindow 170393 64 159 15535 12045866 1000000 15593139029 1000000 = some 16390 := by
  decide +kernel

private theorem wchk_54 :
    checkWindow 180569 64 169 16390 12103869 1000000 16435816077 1000000 = some 17273 := by
  decide +kernel

private theorem wchk_55 :
    checkWindow 191385 64 179 17273 12162043 1000000 17327203527 1000000 = some 18211 := by
  decide +kernel

private theorem wchk_56 :
    checkWindow 202841 128 126 18211 12220178 1000000 18266832525 1000000 = some 19522 := by
  decide +kernel

private theorem wchk_57 :
    checkWindow 218969 128 136 19522 12296686 1000000 19582323314 1000000 = some 20931 := by
  decide +kernel

private theorem wchk_58 :
    checkWindow 236377 128 147 20931 12373184 1000000 20993413049 1000000 = some 22458 := by
  decide +kernel

private theorem wchk_59 :
    checkWindow 255193 128 159 22458 12449776 1000000 22509229395 1000000 = some 24083 := by
  decide +kernel

private theorem wchk_60 :
    checkWindow 275545 128 172 24083 12526639 1000000 24138721689 1000000 = some 25811 := by
  decide +kernel

private theorem wchk_61 :
    checkWindow 297561 128 185 25811 12603414 1000000 25890651048 1000000 = some 27707 := by
  decide +kernel

private theorem wchk_62 :
    checkWindow 321241 128 200 27707 12679957 1000000 27763575322 1000000 = some 29725 := by
  decide +kernel

private theorem wchk_63 :
    checkWindow 346841 128 216 29725 12756624 1000000 29776165317 1000000 = some 31861 := by
  decide +kernel

private theorem wchk_64 :
    checkWindow 374489 128 234 31861 12833318 1000000 31936738240 1000000 = some 34189 := by
  decide +kernel

private theorem wchk_65 :
    checkWindow 404441 128 252 34189 12910262 1000000 34263390255 1000000 = some 36699 := by
  decide +kernel

private theorem wchk_66 :
    checkWindow 436697 128 272 36699 12986995 1000000 36754150516 1000000 = some 39347 := by
  decide +kernel

private theorem wchk_67 :
    checkWindow 471513 128 294 39347 13063702 1000000 39426757548 1000000 = some 42225 := by
  decide +kernel

private theorem wchk_68 :
    checkWindow 509145 128 318 42225 13140489 1000000 42298611624 1000000 = some 45313 := by
  decide +kernel

private theorem wchk_69 :
    checkWindow 549849 128 343 45313 13217536 1000000 45386790450 1000000 = some 48631 := by
  decide +kernel

private theorem wchk_70 :
    checkWindow 593753 128 371 48631 13294260 1000000 48698405229 1000000 = some 52167 := by
  decide +kernel

private theorem wchk_71 :
    checkWindow 641241 128 400 52167 13371171 1000000 52259728243 1000000 = some 55991 := by
  decide +kernel

private theorem wchk_72 :
    checkWindow 692441 128 432 55991 13447981 1000000 56077429106 1000000 = some 60068 := by
  decide +kernel

private theorem wchk_73 :
    checkWindow 747737 128 467 60068 13524807 1000000 60177064658 1000000 = some 64506 := by
  decide +kernel

private theorem wchk_74 :
    checkWindow 807513 128 504 64506 13601715 1000000 64583732919 1000000 = some 69234 := by
  decide +kernel

private theorem wchk_75 :
    checkWindow 872025 128 545 69234 13678574 1000000 69312735418 1000000 = some 74326 := by
  decide +kernel

private theorem wchk_76 :
    checkWindow 941785 128 588 74326 13755533 1000000 74397768987 1000000 = some 79759 := by
  decide +kernel

private theorem wchk_77 :
    checkWindow 1017049 256 397 79759 13832416 1000000 79853418517 1000000 = some 87080 := by
  decide +kernel

private theorem wchk_78 :
    checkWindow 1118681 256 436 87080 13927767 1000000 87174257796 1000000 = some 95067 := by
  decide +kernel

private theorem wchk_79 :
    checkWindow 1230297 256 480 95067 14022789 1000000 95159472297 1000000 = some 103776 := by
  decide +kernel

private theorem wchk_80 :
    checkWindow 1353177 256 528 103776 14117969 1000000 103891143948 1000000 = some 113333 := by
  decide +kernel

private theorem wchk_81 :
    checkWindow 1488345 256 581 113333 14213176 1000000 113431455341 1000000 = some 123763 := by
  decide +kernel

private theorem wchk_82 :
    checkWindow 1637081 256 639 123763 14308426 1000000 123859322657 1000000 = some 135120 := by
  decide +kernel

private theorem wchk_83 :
    checkWindow 1800665 256 703 135120 14403667 1000000 135252106051 1000000 = some 147577 := by
  decide +kernel

private theorem wchk_84 :
    checkWindow 1980633 256 773 147577 14498928 1000000 147703352802 1000000 = some 161224 := by
  decide +kernel

private theorem wchk_85 :
    checkWindow 2178521 256 850 161224 14594313 1000000 161304784654 1000000 = some 176015 := by
  decide +kernel

private theorem wchk_86 :
    checkWindow 2396121 256 935 176015 14689397 1000000 176163679815 1000000 = some 192269 := by
  decide +kernel

private theorem wchk_87 :
    checkWindow 2635481 256 1029 192269 14784582 1000000 192403020332 1000000 = some 210025 := by
  decide +kernel

private theorem wchk_88 :
    checkWindow 2898905 256 1132 210025 14879845 1000000 210160272141 1000000 = some 229436 := by
  decide +kernel

private theorem wchk_89 :
    checkWindow 3188697 512 976 229436 14975123 1000000 229570323609 1000000 = some 262613 := by
  decide +kernel

private theorem wchk_90 :
    checkWindow 3688409 512 976 262613 15120706 1000000 262765194573 1000000 = some 295538 := by
  decide +kernel

private theorem wchk_91 :
    checkWindow 4188121 512 976 295538 15247763 1000000 295665330784 1000000 = some 328185 := by
  decide +kernel

private theorem wchk_92 :
    checkWindow 4687833 512 976 328185 15360533 1000000 328309911594 1000000 = some 360602 := by
  decide +kernel

private theorem wchk_93 :
    checkWindow 5187545 512 976 360602 15461779 1000000 360729234000 1000000 = some 392758 := by
  decide +kernel

private theorem wchk_94 :
    checkWindow 5687257 512 976 392758 15553740 1000000 392947736144 1000000 = some 424806 := by
  decide +kernel

private theorem wchk_95 :
    checkWindow 6186969 512 976 424806 15637956 1000000 424985080813 1000000 = some 456639 := by
  decide +kernel

private theorem wchk_96 :
    checkWindow 6686681 512 976 456639 15715629 1000000 456857629817 1000000 = some 488454 := by
  decide +kernel

private theorem wchk_97 :
    checkWindow 7186393 512 976 488454 15787700 1000000 488579163913 1000000 = some 520021 := by
  decide +kernel

private theorem wchk_98 :
    checkWindow 7686105 512 976 520021 15854925 1000000 520161441644 1000000 = some 551434 := by
  decide +kernel

private theorem wchk_99 :
    checkWindow 8185817 512 976 551434 15917914 1000000 551614598065 1000000 = some 582797 := by
  decide +kernel

private theorem wchk_100 :
    checkWindow 8685529 512 976 582797 15977333 1000000 582947459173 1000000 = some 613983 := by
  decide +kernel

private theorem wchk_101 :
    checkWindow 9185241 512 976 613983 16033180 1000000 614167455440 1000000 = some 645142 := by
  decide +kernel

private theorem wchk_102 :
    checkWindow 9684953 512 615 645142 16086114 1000000 645281943547 1000000 = some 664566 := by
  decide +kernel

private theorem wchk_103 :
    checkWindow 9999833 167 1 664566 16118096 1000000 664836808799 1000000 = some 664579 := by
  decide +kernel

private theorem wlog_0 : log (10201 : ℝ) ≤ (9230248 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (6183 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_1 : log (10649 : ℝ) ≤ (9273224 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (5735 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_2 : log (11161 : ℝ) ≤ (9320182 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (5223 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_3 : log (11673 : ℝ) ≤ (9365034 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (4711 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_4 : log (12249 : ℝ) ≤ (9413200 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (4135 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_5 : log (12825 : ℝ) ≤ (9459152 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (3559 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_6 : log (13465 : ℝ) ≤ (9507850 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (2919 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_7 : log (14105 : ℝ) ≤ (9554285 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (2279 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_8 : log (14809 : ℝ) ≤ (9602991 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (1575 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_9 : log (15513 : ℝ) ≤ (9649434 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (871 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_10 : log (16281 : ℝ) ≤ (9697755 : ℝ) / 1000000 :=
  le_trans (log_le_ser 14 (103 / 16384 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_11 : log (17049 : ℝ) ≤ (9744000 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (15719 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_12 : log (17881 : ℝ) ≤ (9791569 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (14887 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_13 : log (18713 : ℝ) ≤ (9837010 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (14055 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_14 : log (19609 : ℝ) ≤ (9883759 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (13159 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_15 : log (20569 : ℝ) ≤ (9931546 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (12199 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_16 : log (21593 : ℝ) ≤ (9980127 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (11175 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_17 : log (22617 : ℝ) ≤ (10026458 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (10151 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_18 : log (23705 : ℝ) ≤ (10073442 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (9063 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_19 : log (24857 : ℝ) ≤ (10120895 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (7911 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_20 : log (26073 : ℝ) ≤ (10168656 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (6695 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_21 : log (27353 : ℝ) ≤ (10216582 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (5415 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_22 : log (28697 : ℝ) ≤ (10264548 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (4071 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_23 : log (30105 : ℝ) ≤ (10312447 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (2663 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_24 : log (31897 : ℝ) ≤ (10370268 : ℝ) / 1000000 :=
  le_trans (log_le_ser 15 (871 / 32768 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_25 : log (33753 : ℝ) ≤ (10427001 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (31783 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_26 : log (35737 : ℝ) ≤ (10484018 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (29799 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_27 : log (37849 : ℝ) ≤ (10541389 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (27687 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_28 : log (40089 : ℝ) ≤ (10598867 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (25447 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_29 : log (42457 : ℝ) ≤ (10656250 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (23079 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_30 : log (44953 : ℝ) ≤ (10713374 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (20583 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_31 : log (47641 : ℝ) ≤ (10771450 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (17895 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_32 : log (50457 : ℝ) ≤ (10828877 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (15079 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_33 : log (53465 : ℝ) ≤ (10886783 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (12071 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_34 : log (56665 : ℝ) ≤ (10944913 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (8871 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_35 : log (60057 : ℝ) ≤ (11003050 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (5479 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_36 : log (63641 : ℝ) ≤ (11061014 : ℝ) / 1000000 :=
  le_trans (log_le_ser 16 (1895 / 65536 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_37 : log (67417 : ℝ) ≤ (11118832 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (63655 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_38 : log (71449 : ℝ) ≤ (11176816 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (59623 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_39 : log (75673 : ℝ) ≤ (11234206 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (55399 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_40 : log (80153 : ℝ) ≤ (11291703 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (50919 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_41 : log (84953 : ℝ) ≤ (11349857 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (46119 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_42 : log (90009 : ℝ) ≤ (11407666 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (41063 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_43 : log (95385 : ℝ) ≤ (11465677 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (35687 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_44 : log (101081 : ℝ) ≤ (11523678 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (29991 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_45 : log (107097 : ℝ) ≤ (11581491 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (23975 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_46 : log (113497 : ℝ) ≤ (11639532 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (17575 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_47 : log (120281 : ℝ) ≤ (11697586 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (10791 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_48 : log (127449 : ℝ) ≤ (11755472 : ℝ) / 1000000 :=
  le_trans (log_le_ser 17 (3623 / 131072 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_49 : log (135065 : ℝ) ≤ (11813687 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (127079 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_50 : log (143129 : ℝ) ≤ (11871576 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (119015 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_51 : log (151705 : ℝ) ≤ (11929722 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (110439 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_52 : log (160793 : ℝ) ≤ (11987883 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (101351 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_53 : log (170393 : ℝ) ≤ (12045866 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (91751 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_54 : log (180569 : ℝ) ≤ (12103869 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (81575 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_55 : log (191385 : ℝ) ≤ (12162043 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (70759 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_56 : log (202841 : ℝ) ≤ (12220178 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (59303 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_57 : log (218969 : ℝ) ≤ (12296686 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (43175 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_58 : log (236377 : ℝ) ≤ (12373184 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (25767 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_59 : log (255193 : ℝ) ≤ (12449776 : ℝ) / 1000000 :=
  le_trans (log_le_ser 18 (6951 / 262144 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_60 : log (275545 : ℝ) ≤ (12526639 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (248743 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_61 : log (297561 : ℝ) ≤ (12603414 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (226727 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_62 : log (321241 : ℝ) ≤ (12679957 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (203047 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_63 : log (346841 : ℝ) ≤ (12756624 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (177447 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_64 : log (374489 : ℝ) ≤ (12833318 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (149799 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_65 : log (404441 : ℝ) ≤ (12910262 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (119847 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_66 : log (436697 : ℝ) ≤ (12986995 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (87591 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_67 : log (471513 : ℝ) ≤ (13063702 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (52775 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_68 : log (509145 : ℝ) ≤ (13140489 : ℝ) / 1000000 :=
  le_trans (log_le_ser 19 (15143 / 524288 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_69 : log (549849 : ℝ) ≤ (13217536 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (498727 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_70 : log (593753 : ℝ) ≤ (13294260 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (454823 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_71 : log (641241 : ℝ) ≤ (13371171 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (407335 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_72 : log (692441 : ℝ) ≤ (13447981 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (356135 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_73 : log (747737 : ℝ) ≤ (13524807 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (300839 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_74 : log (807513 : ℝ) ≤ (13601715 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (241063 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_75 : log (872025 : ℝ) ≤ (13678574 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (176551 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_76 : log (941785 : ℝ) ≤ (13755533 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (106791 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_77 : log (1017049 : ℝ) ≤ (13832416 : ℝ) / 1000000 :=
  le_trans (log_le_ser 20 (31527 / 1048576 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_78 : log (1118681 : ℝ) ≤ (13927767 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (978471 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_79 : log (1230297 : ℝ) ≤ (14022789 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (866855 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_80 : log (1353177 : ℝ) ≤ (14117969 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (743975 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_81 : log (1488345 : ℝ) ≤ (14213176 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (608807 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_82 : log (1637081 : ℝ) ≤ (14308426 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (460071 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_83 : log (1800665 : ℝ) ≤ (14403667 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (296487 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_84 : log (1980633 : ℝ) ≤ (14498928 : ℝ) / 1000000 :=
  le_trans (log_le_ser 21 (116519 / 2097152 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_85 : log (2178521 : ℝ) ≤ (14594313 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (2015783 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_86 : log (2396121 : ℝ) ≤ (14689397 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (1798183 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_87 : log (2635481 : ℝ) ≤ (14784582 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (1558823 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_88 : log (2898905 : ℝ) ≤ (14879845 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (1295399 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_89 : log (3188697 : ℝ) ≤ (14975123 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (1005607 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_90 : log (3688409 : ℝ) ≤ (15120706 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (505895 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_91 : log (4188121 : ℝ) ≤ (15247763 : ℝ) / 1000000 :=
  le_trans (log_le_ser 22 (6183 / 4194304 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_92 : log (4687833 : ℝ) ≤ (15360533 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (3700775 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_93 : log (5187545 : ℝ) ≤ (15461779 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (3201063 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_94 : log (5687257 : ℝ) ≤ (15553740 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (2701351 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_95 : log (6186969 : ℝ) ≤ (15637956 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (2201639 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_96 : log (6686681 : ℝ) ≤ (15715629 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (1701927 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_97 : log (7186393 : ℝ) ≤ (15787700 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (1202215 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_98 : log (7686105 : ℝ) ≤ (15854925 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (702503 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_99 : log (8185817 : ℝ) ≤ (15917914 : ℝ) / 1000000 :=
  le_trans (log_le_ser 23 (202791 / 8388608 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_100 : log (8685529 : ℝ) ≤ (15977333 : ℝ) / 1000000 :=
  le_trans (log_le_ser 24 (8091687 / 16777216 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_101 : log (9185241 : ℝ) ≤ (16033180 : ℝ) / 1000000 :=
  le_trans (log_le_ser 24 (7591975 / 16777216 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_102 : log (9684953 : ℝ) ≤ (16086114 : ℝ) / 1000000 :=
  le_trans (log_le_ser 24 (7092263 / 16777216 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

private theorem wlog_103 : log (9999833 : ℝ) ≤ (16118096 : ℝ) / 1000000 :=
  le_trans (log_le_ser 24 (6777383 / 16777216 : ℝ) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num [Finset.sum_range_succ])

theorem pi_lt_li_10201_to_1e7
    (hpi0 : ((range 10201).filter Nat.Prime).card = 1252)
    (hli0 : (1267111230 : ℝ) / 1000000 ≤ liPV (10201 : ℝ)) :
    ((range 10000000).filter Nat.Prime).card = 664579 ∧
    (664836808799 : ℝ) / 1000000 ≤ liPV (10000000 : ℝ) ∧
    (∀ p : ℕ, p.Prime → 10201 ≤ p → p < 10000000 →
      (((range (p + 1)).filter Nat.Prime).card : ℝ) < liPV (p : ℝ)) := by
  have ⟨hpi_1, hr_0⟩ :=
    checkWindow_sound hpi0 hli0 wlog_0 wchk_0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_1 : (1315531837 : ℝ) / 1000000 ≤ liPV (10649 : ℝ) :=
    liPV_step_rat hli0 wlog_0
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_0 := hr_0
  have ⟨hpi_2, hr_1⟩ :=
    checkWindow_sound hpi_1 hli_1 wlog_1 wchk_1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_2 : (1370601432 : ℝ) / 1000000 ≤ liPV (11161 : ℝ) :=
    liPV_step_rat hli_1 wlog_1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_1 := range_join hall_0 hr_1
  have ⟨hpi_3, hr_2⟩ :=
    checkWindow_sound hpi_2 hli_2 wlog_2 wchk_2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_3 : (1425400787 : ℝ) / 1000000 ≤ liPV (11673 : ℝ) :=
    liPV_step_rat hli_2 wlog_2
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_2 := range_join hall_1 hr_2
  have ⟨hpi_4, hr_3⟩ :=
    checkWindow_sound hpi_3 hli_3 wlog_3 wchk_3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_4 : (1486744132 : ℝ) / 1000000 ≤ liPV (12249 : ℝ) :=
    liPV_step_rat hli_3 wlog_3
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_3 := range_join hall_2 hr_3
  have ⟨hpi_5, hr_4⟩ :=
    checkWindow_sound hpi_4 hli_4 wlog_4 wchk_4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_5 : (1547781959 : ℝ) / 1000000 ≤ liPV (12825 : ℝ) :=
    liPV_step_rat hli_4 wlog_4
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_4 := range_join hall_3 hr_4
  have ⟨hpi_6, hr_5⟩ :=
    checkWindow_sound hpi_5 hli_5 wlog_5 wchk_5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_6 : (1615262829 : ℝ) / 1000000 ≤ liPV (13465 : ℝ) :=
    liPV_step_rat hli_5 wlog_5
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_5 := range_join hall_4 hr_5
  have ⟨hpi_7, hr_6⟩ :=
    checkWindow_sound hpi_6 hli_6 wlog_6 wchk_6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_7 : (1682407376 : ℝ) / 1000000 ≤ liPV (14105 : ℝ) :=
    liPV_step_rat hli_6 wlog_6
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_6 := range_join hall_5 hr_6
  have ⟨hpi_8, hr_7⟩ :=
    checkWindow_sound hpi_7 hli_7 wlog_7 wchk_7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_8 : (1755899129 : ℝ) / 1000000 ≤ liPV (14809 : ℝ) :=
    liPV_step_rat hli_7 wlog_7
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_7 := range_join hall_6 hr_7
  have ⟨hpi_9, hr_8⟩ :=
    checkWindow_sound hpi_8 hli_8 wlog_8 wchk_8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_9 : (1829028163 : ℝ) / 1000000 ≤ liPV (15513 : ℝ) :=
    liPV_step_rat hli_8 wlog_8
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_8 := range_join hall_7 hr_8
  have ⟨hpi_10, hr_9⟩ :=
    checkWindow_sound hpi_9 hli_9 wlog_9 wchk_9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_10 : (1908414152 : ℝ) / 1000000 ≤ liPV (16281 : ℝ) :=
    liPV_step_rat hli_9 wlog_9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_9 := range_join hall_8 hr_9
  have ⟨hpi_11, hr_10⟩ :=
    checkWindow_sound hpi_10 hli_10 wlog_10 wchk_10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_11 : (1987415132 : ℝ) / 1000000 ≤ liPV (17049 : ℝ) :=
    liPV_step_rat hli_10 wlog_10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_10 := range_join hall_9 hr_10
  have ⟨hpi_12, hr_11⟩ :=
    checkWindow_sound hpi_11 hli_11 wlog_11 wchk_11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_12 : (2072587193 : ℝ) / 1000000 ≤ liPV (17881 : ℝ) :=
    liPV_step_rat hli_11 wlog_11
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_11 := range_join hall_10 hr_11
  have ⟨hpi_13, hr_12⟩ :=
    checkWindow_sound hpi_12 hli_12 wlog_12 wchk_12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_13 : (2157356360 : ℝ) / 1000000 ≤ liPV (18713 : ℝ) :=
    liPV_step_rat hli_12 wlog_12
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_12 := range_join hall_11 hr_12
  have ⟨hpi_14, hr_13⟩ :=
    checkWindow_sound hpi_13 hli_13 wlog_13 wchk_13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_14 : (2248219272 : ℝ) / 1000000 ≤ liPV (19609 : ℝ) :=
    liPV_step_rat hli_13 wlog_13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_13 := range_join hall_12 hr_13
  have ⟨hpi_15, hr_14⟩ :=
    checkWindow_sound hpi_14 hli_14 wlog_14 wchk_14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_15 : (2345107755 : ℝ) / 1000000 ≤ liPV (20569 : ℝ) :=
    liPV_step_rat hli_14 wlog_14
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_14 := range_join hall_13 hr_14
  have ⟨hpi_16, hr_15⟩ :=
    checkWindow_sound hpi_15 hli_15 wlog_15 wchk_15
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_16 : (2447955137 : ℝ) / 1000000 ≤ liPV (21593 : ℝ) :=
    liPV_step_rat hli_15 wlog_15
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_15 := range_join hall_14 hr_15
  have ⟨hpi_17, hr_16⟩ :=
    checkWindow_sound hpi_16 hli_16 wlog_16 wchk_16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_17 : (2550315269 : ℝ) / 1000000 ≤ liPV (22617 : ℝ) :=
    liPV_step_rat hli_16 wlog_16
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_16 := range_join hall_15 hr_16
  have ⟨hpi_18, hr_17⟩ :=
    checkWindow_sound hpi_17 hli_17 wlog_17 wchk_17
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_18 : (2658567851 : ℝ) / 1000000 ≤ liPV (23705 : ℝ) :=
    liPV_step_rat hli_17 wlog_17
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_17 := range_join hall_16 hr_17
  have ⟨hpi_19, hr_18⟩ :=
    checkWindow_sound hpi_18 hli_18 wlog_18 wchk_18
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_19 : (2772652113 : ℝ) / 1000000 ≤ liPV (24857 : ℝ) :=
    liPV_step_rat hli_18 wlog_18
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_18 := range_join hall_17 hr_18
  have ⟨hpi_20, hr_19⟩ :=
    checkWindow_sound hpi_19 hli_19 wlog_19 wchk_19
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_20 : (2892509220 : ℝ) / 1000000 ≤ liPV (26073 : ℝ) :=
    liPV_step_rat hli_19 wlog_19
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_19 := range_join hall_18 hr_19
  have ⟨hpi_21, hr_20⟩ :=
    checkWindow_sound hpi_20 hli_20 wlog_20 wchk_20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_21 : (3018082369 : ℝ) / 1000000 ≤ liPV (27353 : ℝ) :=
    liPV_step_rat hli_20 wlog_20
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_20 := range_join hall_19 hr_20
  have ⟨hpi_22, hr_21⟩ :=
    checkWindow_sound hpi_21 hli_21 wlog_21 wchk_21
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_22 : (3149316875 : ℝ) / 1000000 ≤ liPV (28697 : ℝ) :=
    liPV_step_rat hli_21 wlog_21
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_21 := range_join hall_20 hr_21
  have ⟨hpi_23, hr_22⟩ :=
    checkWindow_sound hpi_22 hli_22 wlog_22 wchk_22
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_23 : (3286160201 : ℝ) / 1000000 ≤ liPV (30105 : ℝ) :=
    liPV_step_rat hli_22 wlog_22
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_22 := range_join hall_21 hr_22
  have ⟨hpi_24, hr_23⟩ :=
    checkWindow_sound hpi_23 hli_23 wlog_23 wchk_23
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_24 : (3459429276 : ℝ) / 1000000 ≤ liPV (31897 : ℝ) :=
    liPV_step_rat hli_23 wlog_23
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_23 := range_join hall_22 hr_23
  have ⟨hpi_25, hr_24⟩ :=
    checkWindow_sound hpi_24 hli_24 wlog_24 wchk_24
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_25 : (3637900364 : ℝ) / 1000000 ≤ liPV (33753 : ℝ) :=
    liPV_step_rat hli_24 wlog_24
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_24 := range_join hall_23 hr_24
  have ⟨hpi_26, hr_25⟩ :=
    checkWindow_sound hpi_25 hli_25 wlog_25 wchk_25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_26 : (3827639275 : ℝ) / 1000000 ≤ liPV (35737 : ℝ) :=
    liPV_step_rat hli_25 wlog_25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_25 := range_join hall_24 hr_25
  have ⟨hpi_27, hr_26⟩ :=
    checkWindow_sound hpi_26 hli_26 wlog_26 wchk_26
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_27 : (4028520972 : ℝ) / 1000000 ≤ liPV (37849 : ℝ) :=
    liPV_step_rat hli_26 wlog_26
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_26 := range_join hall_25 hr_26
  have ⟨hpi_28, hr_27⟩ :=
    checkWindow_sound hpi_27 hli_27 wlog_27 wchk_27
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_28 : (4240420180 : ℝ) / 1000000 ≤ liPV (40089 : ℝ) :=
    liPV_step_rat hli_27 wlog_27
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_27 := range_join hall_26 hr_27
  have ⟨hpi_29, hr_28⟩ :=
    checkWindow_sound hpi_28 hli_28 wlog_28 wchk_28
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_29 : (4463217715 : ℝ) / 1000000 ≤ liPV (42457 : ℝ) :=
    liPV_step_rat hli_28 wlog_28
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_28 := range_join hall_27 hr_28
  have ⟨hpi_30, hr_29⟩ :=
    checkWindow_sound hpi_29 hli_29 wlog_29 wchk_29
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_30 : (4696800352 : ℝ) / 1000000 ≤ liPV (44953 : ℝ) :=
    liPV_step_rat hli_29 wlog_29
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_29 := range_join hall_28 hr_29
  have ⟨hpi_31, hr_30⟩ :=
    checkWindow_sound hpi_30 hli_30 wlog_30 wchk_30
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_31 : (4947001509 : ℝ) / 1000000 ≤ liPV (47641 : ℝ) :=
    liPV_step_rat hli_30 wlog_30
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_30 := range_join hall_29 hr_30
  have ⟨hpi_32, hr_31⟩ :=
    checkWindow_sound hpi_31 hli_31 wlog_31 wchk_31
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_32 : (5207716040 : ℝ) / 1000000 ≤ liPV (50457 : ℝ) :=
    liPV_step_rat hli_31 wlog_31
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_31 := range_join hall_30 hr_31
  have ⟨hpi_33, hr_32⟩ :=
    checkWindow_sound hpi_32 hli_32 wlog_32 wchk_32
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_33 : (5484727237 : ℝ) / 1000000 ≤ liPV (53465 : ℝ) :=
    liPV_step_rat hli_32 wlog_32
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_32 := range_join hall_31 hr_32
  have ⟨hpi_34, hr_33⟩ :=
    checkWindow_sound hpi_33 hli_33 wlog_33 wchk_33
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_34 : (5777853653 : ℝ) / 1000000 ≤ liPV (56665 : ℝ) :=
    liPV_step_rat hli_33 wlog_33
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_33 := range_join hall_32 hr_33
  have ⟨hpi_35, hr_34⟩ :=
    checkWindow_sound hpi_34 hli_34 wlog_34 wchk_34
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_35 : (6086921814 : ℝ) / 1000000 ≤ liPV (60057 : ℝ) :=
    liPV_step_rat hli_34 wlog_34
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_34 := range_join hall_33 hr_34
  have ⟨hpi_36, hr_35⟩ :=
    checkWindow_sound hpi_35 hli_35 wlog_35 wchk_35
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_36 : (6411766364 : ℝ) / 1000000 ≤ liPV (63641 : ℝ) :=
    liPV_step_rat hli_35 wlog_35
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_35 := range_join hall_34 hr_35
  have ⟨hpi_37, hr_36⟩ :=
    checkWindow_sound hpi_36 hli_36 wlog_36 wchk_36
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_37 : (6752229951 : ℝ) / 1000000 ≤ liPV (67417 : ℝ) :=
    liPV_step_rat hli_36 wlog_36
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_36 := range_join hall_35 hr_36
  have ⟨hpi_38, hr_37⟩ :=
    checkWindow_sound hpi_37 hli_37 wlog_37 wchk_37
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_38 : (7113882701 : ℝ) / 1000000 ≤ liPV (71449 : ℝ) :=
    liPV_step_rat hli_37 wlog_37
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_37 := range_join hall_36 hr_37
  have ⟨hpi_39, hr_38⟩ :=
    checkWindow_sound hpi_38 hli_38 wlog_38 wchk_38
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_39 : (7490808357 : ℝ) / 1000000 ≤ liPV (75673 : ℝ) :=
    liPV_step_rat hli_38 wlog_38
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_38 := range_join hall_37 hr_38
  have ⟨hpi_40, hr_39⟩ :=
    checkWindow_sound hpi_39 hli_39 wlog_39 wchk_39
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_40 : (7888539681 : ℝ) / 1000000 ≤ liPV (80153 : ℝ) :=
    liPV_step_rat hli_39 wlog_39
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_39 := range_join hall_38 hr_39
  have ⟨hpi_41, hr_40⟩ :=
    checkWindow_sound hpi_40 hli_40 wlog_40 wchk_40
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_41 : (8312503330 : ℝ) / 1000000 ≤ liPV (84953 : ℝ) :=
    liPV_step_rat hli_40 wlog_40
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_40 := range_join hall_39 hr_40
  have ⟨hpi_42, hr_41⟩ :=
    checkWindow_sound hpi_41 hli_41 wlog_41 wchk_41
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_42 : (8756803546 : ℝ) / 1000000 ≤ liPV (90009 : ℝ) :=
    liPV_step_rat hli_41 wlog_41
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_41 := range_join hall_40 hr_41
  have ⟨hpi_43, hr_42⟩ :=
    checkWindow_sound hpi_42 hli_42 wlog_42 wchk_42
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_43 : (9226831891 : ℝ) / 1000000 ≤ liPV (95385 : ℝ) :=
    liPV_step_rat hli_42 wlog_42
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_42 := range_join hall_41 hr_42
  have ⟨hpi_44, hr_43⟩ :=
    checkWindow_sound hpi_43 hli_43 wlog_43 wchk_43
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_44 : (9722325263 : ℝ) / 1000000 ≤ liPV (101081 : ℝ) :=
    liPV_step_rat hli_43 wlog_43
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_43 := range_join hall_42 hr_43
  have ⟨hpi_45, hr_44⟩ :=
    checkWindow_sound hpi_44 hli_44 wlog_44 wchk_44
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_45 : (10243032671 : ℝ) / 1000000 ≤ liPV (107097 : ℝ) :=
    liPV_step_rat hli_44 wlog_44
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_44 := range_join hall_43 hr_44
  have ⟨hpi_46, hr_45⟩ :=
    checkWindow_sound hpi_45 hli_45 wlog_45 wchk_45
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_46 : (10794212863 : ℝ) / 1000000 ≤ liPV (113497 : ℝ) :=
    liPV_step_rat hli_45 wlog_45
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_45 := range_join hall_44 hr_45
  have ⟨hpi_47, hr_46⟩ :=
    checkWindow_sound hpi_46 hli_46 wlog_46 wchk_46
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_47 : (11375557633 : ℝ) / 1000000 ≤ liPV (120281 : ℝ) :=
    liPV_step_rat hli_46 wlog_46
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_46 := range_join hall_45 hr_46
  have ⟨hpi_48, hr_47⟩ :=
    checkWindow_sound hpi_47 hli_47 wlog_47 wchk_47
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_48 : (11986772731 : ℝ) / 1000000 ≤ liPV (127449 : ℝ) :=
    liPV_step_rat hli_47 wlog_47
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_47 := range_join hall_46 hr_47
  have ⟨hpi_49, hr_48⟩ :=
    checkWindow_sound hpi_48 hli_48 wlog_48 wchk_48
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_49 : (12632994557 : ℝ) / 1000000 ≤ liPV (135065 : ℝ) :=
    liPV_step_rat hli_48 wlog_48
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_48 := range_join hall_47 hr_48
  have ⟨hpi_50, hr_49⟩ :=
    checkWindow_sound hpi_49 hli_49 wlog_49 wchk_49
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_50 : (13313867757 : ℝ) / 1000000 ≤ liPV (143129 : ℝ) :=
    liPV_step_rat hli_49 wlog_49
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_49 := range_join hall_48 hr_49
  have ⟨hpi_51, hr_50⟩ :=
    checkWindow_sound hpi_50 hli_50 wlog_50 wchk_50
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_51 : (14034442488 : ℝ) / 1000000 ≤ liPV (151705 : ℝ) :=
    liPV_step_rat hli_50 wlog_50
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_50 := range_join hall_49 hr_50
  have ⟨hpi_52, hr_51⟩ :=
    checkWindow_sound hpi_51 hli_51 wlog_51 wchk_51
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_52 : (14794324575 : ℝ) / 1000000 ≤ liPV (160793 : ℝ) :=
    liPV_step_rat hli_51 wlog_51
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_51 := range_join hall_50 hr_51
  have ⟨hpi_53, hr_52⟩ :=
    checkWindow_sound hpi_52 hli_52 wlog_52 wchk_52
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_53 : (15593139029 : ℝ) / 1000000 ≤ liPV (170393 : ℝ) :=
    liPV_step_rat hli_52 wlog_52
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_52 := range_join hall_51 hr_52
  have ⟨hpi_54, hr_53⟩ :=
    checkWindow_sound hpi_53 hli_53 wlog_53 wchk_53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_54 : (16435816077 : ℝ) / 1000000 ≤ liPV (180569 : ℝ) :=
    liPV_step_rat hli_53 wlog_53
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_53 := range_join hall_52 hr_53
  have ⟨hpi_55, hr_54⟩ :=
    checkWindow_sound hpi_54 hli_54 wlog_54 wchk_54
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_55 : (17327203527 : ℝ) / 1000000 ≤ liPV (191385 : ℝ) :=
    liPV_step_rat hli_54 wlog_54
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_54 := range_join hall_53 hr_54
  have ⟨hpi_56, hr_55⟩ :=
    checkWindow_sound hpi_55 hli_55 wlog_55 wchk_55
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_56 : (18266832525 : ℝ) / 1000000 ≤ liPV (202841 : ℝ) :=
    liPV_step_rat hli_55 wlog_55
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_55 := range_join hall_54 hr_55
  have ⟨hpi_57, hr_56⟩ :=
    checkWindow_sound hpi_56 hli_56 wlog_56 wchk_56
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_57 : (19582323314 : ℝ) / 1000000 ≤ liPV (218969 : ℝ) :=
    liPV_step_rat hli_56 wlog_56
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_56 := range_join hall_55 hr_56
  have ⟨hpi_58, hr_57⟩ :=
    checkWindow_sound hpi_57 hli_57 wlog_57 wchk_57
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_58 : (20993413049 : ℝ) / 1000000 ≤ liPV (236377 : ℝ) :=
    liPV_step_rat hli_57 wlog_57
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_57 := range_join hall_56 hr_57
  have ⟨hpi_59, hr_58⟩ :=
    checkWindow_sound hpi_58 hli_58 wlog_58 wchk_58
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_59 : (22509229395 : ℝ) / 1000000 ≤ liPV (255193 : ℝ) :=
    liPV_step_rat hli_58 wlog_58
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_58 := range_join hall_57 hr_58
  have ⟨hpi_60, hr_59⟩ :=
    checkWindow_sound hpi_59 hli_59 wlog_59 wchk_59
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_60 : (24138721689 : ℝ) / 1000000 ≤ liPV (275545 : ℝ) :=
    liPV_step_rat hli_59 wlog_59
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_59 := range_join hall_58 hr_59
  have ⟨hpi_61, hr_60⟩ :=
    checkWindow_sound hpi_60 hli_60 wlog_60 wchk_60
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_61 : (25890651048 : ℝ) / 1000000 ≤ liPV (297561 : ℝ) :=
    liPV_step_rat hli_60 wlog_60
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_60 := range_join hall_59 hr_60
  have ⟨hpi_62, hr_61⟩ :=
    checkWindow_sound hpi_61 hli_61 wlog_61 wchk_61
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_62 : (27763575322 : ℝ) / 1000000 ≤ liPV (321241 : ℝ) :=
    liPV_step_rat hli_61 wlog_61
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_61 := range_join hall_60 hr_61
  have ⟨hpi_63, hr_62⟩ :=
    checkWindow_sound hpi_62 hli_62 wlog_62 wchk_62
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_63 : (29776165317 : ℝ) / 1000000 ≤ liPV (346841 : ℝ) :=
    liPV_step_rat hli_62 wlog_62
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_62 := range_join hall_61 hr_62
  have ⟨hpi_64, hr_63⟩ :=
    checkWindow_sound hpi_63 hli_63 wlog_63 wchk_63
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_64 : (31936738240 : ℝ) / 1000000 ≤ liPV (374489 : ℝ) :=
    liPV_step_rat hli_63 wlog_63
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_63 := range_join hall_62 hr_63
  have ⟨hpi_65, hr_64⟩ :=
    checkWindow_sound hpi_64 hli_64 wlog_64 wchk_64
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_65 : (34263390255 : ℝ) / 1000000 ≤ liPV (404441 : ℝ) :=
    liPV_step_rat hli_64 wlog_64
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_64 := range_join hall_63 hr_64
  have ⟨hpi_66, hr_65⟩ :=
    checkWindow_sound hpi_65 hli_65 wlog_65 wchk_65
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_66 : (36754150516 : ℝ) / 1000000 ≤ liPV (436697 : ℝ) :=
    liPV_step_rat hli_65 wlog_65
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_65 := range_join hall_64 hr_65
  have ⟨hpi_67, hr_66⟩ :=
    checkWindow_sound hpi_66 hli_66 wlog_66 wchk_66
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_67 : (39426757548 : ℝ) / 1000000 ≤ liPV (471513 : ℝ) :=
    liPV_step_rat hli_66 wlog_66
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_66 := range_join hall_65 hr_66
  have ⟨hpi_68, hr_67⟩ :=
    checkWindow_sound hpi_67 hli_67 wlog_67 wchk_67
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_68 : (42298611624 : ℝ) / 1000000 ≤ liPV (509145 : ℝ) :=
    liPV_step_rat hli_67 wlog_67
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_67 := range_join hall_66 hr_67
  have ⟨hpi_69, hr_68⟩ :=
    checkWindow_sound hpi_68 hli_68 wlog_68 wchk_68
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_69 : (45386790450 : ℝ) / 1000000 ≤ liPV (549849 : ℝ) :=
    liPV_step_rat hli_68 wlog_68
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_68 := range_join hall_67 hr_68
  have ⟨hpi_70, hr_69⟩ :=
    checkWindow_sound hpi_69 hli_69 wlog_69 wchk_69
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_70 : (48698405229 : ℝ) / 1000000 ≤ liPV (593753 : ℝ) :=
    liPV_step_rat hli_69 wlog_69
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_69 := range_join hall_68 hr_69
  have ⟨hpi_71, hr_70⟩ :=
    checkWindow_sound hpi_70 hli_70 wlog_70 wchk_70
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_71 : (52259728243 : ℝ) / 1000000 ≤ liPV (641241 : ℝ) :=
    liPV_step_rat hli_70 wlog_70
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_70 := range_join hall_69 hr_70
  have ⟨hpi_72, hr_71⟩ :=
    checkWindow_sound hpi_71 hli_71 wlog_71 wchk_71
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_72 : (56077429106 : ℝ) / 1000000 ≤ liPV (692441 : ℝ) :=
    liPV_step_rat hli_71 wlog_71
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_71 := range_join hall_70 hr_71
  have ⟨hpi_73, hr_72⟩ :=
    checkWindow_sound hpi_72 hli_72 wlog_72 wchk_72
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_73 : (60177064658 : ℝ) / 1000000 ≤ liPV (747737 : ℝ) :=
    liPV_step_rat hli_72 wlog_72
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_72 := range_join hall_71 hr_72
  have ⟨hpi_74, hr_73⟩ :=
    checkWindow_sound hpi_73 hli_73 wlog_73 wchk_73
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_74 : (64583732919 : ℝ) / 1000000 ≤ liPV (807513 : ℝ) :=
    liPV_step_rat hli_73 wlog_73
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_73 := range_join hall_72 hr_73
  have ⟨hpi_75, hr_74⟩ :=
    checkWindow_sound hpi_74 hli_74 wlog_74 wchk_74
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_75 : (69312735418 : ℝ) / 1000000 ≤ liPV (872025 : ℝ) :=
    liPV_step_rat hli_74 wlog_74
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_74 := range_join hall_73 hr_74
  have ⟨hpi_76, hr_75⟩ :=
    checkWindow_sound hpi_75 hli_75 wlog_75 wchk_75
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_76 : (74397768987 : ℝ) / 1000000 ≤ liPV (941785 : ℝ) :=
    liPV_step_rat hli_75 wlog_75
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_75 := range_join hall_74 hr_75
  have ⟨hpi_77, hr_76⟩ :=
    checkWindow_sound hpi_76 hli_76 wlog_76 wchk_76
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_77 : (79853418517 : ℝ) / 1000000 ≤ liPV (1017049 : ℝ) :=
    liPV_step_rat hli_76 wlog_76
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_76 := range_join hall_75 hr_76
  have ⟨hpi_78, hr_77⟩ :=
    checkWindow_sound hpi_77 hli_77 wlog_77 wchk_77
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_78 : (87174257796 : ℝ) / 1000000 ≤ liPV (1118681 : ℝ) :=
    liPV_step_rat hli_77 wlog_77
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_77 := range_join hall_76 hr_77
  have ⟨hpi_79, hr_78⟩ :=
    checkWindow_sound hpi_78 hli_78 wlog_78 wchk_78
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_79 : (95159472297 : ℝ) / 1000000 ≤ liPV (1230297 : ℝ) :=
    liPV_step_rat hli_78 wlog_78
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_78 := range_join hall_77 hr_78
  have ⟨hpi_80, hr_79⟩ :=
    checkWindow_sound hpi_79 hli_79 wlog_79 wchk_79
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_80 : (103891143948 : ℝ) / 1000000 ≤ liPV (1353177 : ℝ) :=
    liPV_step_rat hli_79 wlog_79
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_79 := range_join hall_78 hr_79
  have ⟨hpi_81, hr_80⟩ :=
    checkWindow_sound hpi_80 hli_80 wlog_80 wchk_80
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_81 : (113431455341 : ℝ) / 1000000 ≤ liPV (1488345 : ℝ) :=
    liPV_step_rat hli_80 wlog_80
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_80 := range_join hall_79 hr_80
  have ⟨hpi_82, hr_81⟩ :=
    checkWindow_sound hpi_81 hli_81 wlog_81 wchk_81
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_82 : (123859322657 : ℝ) / 1000000 ≤ liPV (1637081 : ℝ) :=
    liPV_step_rat hli_81 wlog_81
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_81 := range_join hall_80 hr_81
  have ⟨hpi_83, hr_82⟩ :=
    checkWindow_sound hpi_82 hli_82 wlog_82 wchk_82
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_83 : (135252106051 : ℝ) / 1000000 ≤ liPV (1800665 : ℝ) :=
    liPV_step_rat hli_82 wlog_82
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_82 := range_join hall_81 hr_82
  have ⟨hpi_84, hr_83⟩ :=
    checkWindow_sound hpi_83 hli_83 wlog_83 wchk_83
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_84 : (147703352802 : ℝ) / 1000000 ≤ liPV (1980633 : ℝ) :=
    liPV_step_rat hli_83 wlog_83
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_83 := range_join hall_82 hr_83
  have ⟨hpi_85, hr_84⟩ :=
    checkWindow_sound hpi_84 hli_84 wlog_84 wchk_84
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_85 : (161304784654 : ℝ) / 1000000 ≤ liPV (2178521 : ℝ) :=
    liPV_step_rat hli_84 wlog_84
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_84 := range_join hall_83 hr_84
  have ⟨hpi_86, hr_85⟩ :=
    checkWindow_sound hpi_85 hli_85 wlog_85 wchk_85
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_86 : (176163679815 : ℝ) / 1000000 ≤ liPV (2396121 : ℝ) :=
    liPV_step_rat hli_85 wlog_85
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_85 := range_join hall_84 hr_85
  have ⟨hpi_87, hr_86⟩ :=
    checkWindow_sound hpi_86 hli_86 wlog_86 wchk_86
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_87 : (192403020332 : ℝ) / 1000000 ≤ liPV (2635481 : ℝ) :=
    liPV_step_rat hli_86 wlog_86
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_86 := range_join hall_85 hr_86
  have ⟨hpi_88, hr_87⟩ :=
    checkWindow_sound hpi_87 hli_87 wlog_87 wchk_87
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_88 : (210160272141 : ℝ) / 1000000 ≤ liPV (2898905 : ℝ) :=
    liPV_step_rat hli_87 wlog_87
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_87 := range_join hall_86 hr_87
  have ⟨hpi_89, hr_88⟩ :=
    checkWindow_sound hpi_88 hli_88 wlog_88 wchk_88
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_89 : (229570323609 : ℝ) / 1000000 ≤ liPV (3188697 : ℝ) :=
    liPV_step_rat hli_88 wlog_88
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_88 := range_join hall_87 hr_88
  have ⟨hpi_90, hr_89⟩ :=
    checkWindow_sound hpi_89 hli_89 wlog_89 wchk_89
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_90 : (262765194573 : ℝ) / 1000000 ≤ liPV (3688409 : ℝ) :=
    liPV_step_rat hli_89 wlog_89
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_89 := range_join hall_88 hr_89
  have ⟨hpi_91, hr_90⟩ :=
    checkWindow_sound hpi_90 hli_90 wlog_90 wchk_90
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_91 : (295665330784 : ℝ) / 1000000 ≤ liPV (4188121 : ℝ) :=
    liPV_step_rat hli_90 wlog_90
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_90 := range_join hall_89 hr_90
  have ⟨hpi_92, hr_91⟩ :=
    checkWindow_sound hpi_91 hli_91 wlog_91 wchk_91
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_92 : (328309911594 : ℝ) / 1000000 ≤ liPV (4687833 : ℝ) :=
    liPV_step_rat hli_91 wlog_91
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_91 := range_join hall_90 hr_91
  have ⟨hpi_93, hr_92⟩ :=
    checkWindow_sound hpi_92 hli_92 wlog_92 wchk_92
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_93 : (360729234000 : ℝ) / 1000000 ≤ liPV (5187545 : ℝ) :=
    liPV_step_rat hli_92 wlog_92
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_92 := range_join hall_91 hr_92
  have ⟨hpi_94, hr_93⟩ :=
    checkWindow_sound hpi_93 hli_93 wlog_93 wchk_93
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_94 : (392947736144 : ℝ) / 1000000 ≤ liPV (5687257 : ℝ) :=
    liPV_step_rat hli_93 wlog_93
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_93 := range_join hall_92 hr_93
  have ⟨hpi_95, hr_94⟩ :=
    checkWindow_sound hpi_94 hli_94 wlog_94 wchk_94
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_95 : (424985080813 : ℝ) / 1000000 ≤ liPV (6186969 : ℝ) :=
    liPV_step_rat hli_94 wlog_94
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_94 := range_join hall_93 hr_94
  have ⟨hpi_96, hr_95⟩ :=
    checkWindow_sound hpi_95 hli_95 wlog_95 wchk_95
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_96 : (456857629817 : ℝ) / 1000000 ≤ liPV (6686681 : ℝ) :=
    liPV_step_rat hli_95 wlog_95
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_95 := range_join hall_94 hr_95
  have ⟨hpi_97, hr_96⟩ :=
    checkWindow_sound hpi_96 hli_96 wlog_96 wchk_96
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_97 : (488579163913 : ℝ) / 1000000 ≤ liPV (7186393 : ℝ) :=
    liPV_step_rat hli_96 wlog_96
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_96 := range_join hall_95 hr_96
  have ⟨hpi_98, hr_97⟩ :=
    checkWindow_sound hpi_97 hli_97 wlog_97 wchk_97
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_98 : (520161441644 : ℝ) / 1000000 ≤ liPV (7686105 : ℝ) :=
    liPV_step_rat hli_97 wlog_97
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_97 := range_join hall_96 hr_97
  have ⟨hpi_99, hr_98⟩ :=
    checkWindow_sound hpi_98 hli_98 wlog_98 wchk_98
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_99 : (551614598065 : ℝ) / 1000000 ≤ liPV (8185817 : ℝ) :=
    liPV_step_rat hli_98 wlog_98
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_98 := range_join hall_97 hr_98
  have ⟨hpi_100, hr_99⟩ :=
    checkWindow_sound hpi_99 hli_99 wlog_99 wchk_99
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_100 : (582947459173 : ℝ) / 1000000 ≤ liPV (8685529 : ℝ) :=
    liPV_step_rat hli_99 wlog_99
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_99 := range_join hall_98 hr_99
  have ⟨hpi_101, hr_100⟩ :=
    checkWindow_sound hpi_100 hli_100 wlog_100 wchk_100
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_101 : (614167455440 : ℝ) / 1000000 ≤ liPV (9185241 : ℝ) :=
    liPV_step_rat hli_100 wlog_100
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_100 := range_join hall_99 hr_100
  have ⟨hpi_102, hr_101⟩ :=
    checkWindow_sound hpi_101 hli_101 wlog_101 wchk_101
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_102 : (645281943547 : ℝ) / 1000000 ≤ liPV (9684953 : ℝ) :=
    liPV_step_rat hli_101 wlog_101
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_101 := range_join hall_100 hr_101
  have ⟨hpi_103, hr_102⟩ :=
    checkWindow_sound hpi_102 hli_102 wlog_102 wchk_102
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_103 : (664836808799 : ℝ) / 1000000 ≤ liPV (9999833 : ℝ) :=
    liPV_step_rat hli_102 wlog_102
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_102 := range_join hall_101 hr_102
  have ⟨hpi_104, hr_103⟩ :=
    checkWindow_sound hpi_103 hli_103 wlog_103 wchk_103
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hli_104 : (664847169818 : ℝ) / 1000000 ≤ liPV (10000000 : ℝ) :=
    liPV_step_rat hli_103 wlog_103
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num)
  have hall_103 := range_join hall_102 hr_103
  exact ⟨hpi_104, hli_104, hall_103⟩

#print axioms pi_lt_li_10201_to_1e7

end LeanLab.BS2022GRH.PiLtLiLowMid247
