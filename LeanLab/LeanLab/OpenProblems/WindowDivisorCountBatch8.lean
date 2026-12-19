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


private theorem windowTree_512_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 512 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] = true := by
  decide +kernel

private theorem windowTree_1536_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536] = true := by
  decide +kernel

private theorem windowTree_4608_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 4608 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608] = true := by
  decide +kernel

private theorem windowTree_13824_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 13824 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824] = true := by
  decide +kernel

private theorem windowTree_69120_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 69120 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 5, 10, 20, 40, 80, 160, 320, 640, 1280, 2560, 15, 30, 60, 120, 240, 480, 960, 1920, 3840, 7680, 45, 90, 180, 360, 720, 1440, 2880, 5760, 11520, 23040, 135, 270, 540, 1080, 2160, 4320, 8640, 17280, 34560, 69120] = true := by
  decide +kernel

private theorem windowTree_345600_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 345600 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 5, 10, 20, 40, 80, 160, 320, 640, 1280, 2560, 15, 30, 60, 120, 240, 480, 960, 1920, 3840, 7680, 45, 90, 180, 360, 720, 1440, 2880, 5760, 11520, 23040, 135, 270, 540, 1080, 2160, 4320, 8640, 17280, 34560, 69120, 25, 50, 100, 200, 400, 800, 1600, 3200, 6400, 12800, 75, 150, 300, 600, 1200, 2400, 4800, 9600, 19200, 38400, 225, 450, 900, 1800, 3600, 7200, 14400, 28800, 57600, 115200, 675, 1350, 2700, 5400, 10800, 21600, 43200, 86400, 172800, 345600] = true := by
  decide +kernel

private theorem windowTree_1728000_7 :
    checkWindowTree windowExceptions (smallPrimes.drop 3) [5, 3, 2] 1728000 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 5, 10, 20, 40, 80, 160, 320, 640, 1280, 2560, 15, 30, 60, 120, 240, 480, 960, 1920, 3840, 7680, 45, 90, 180, 360, 720, 1440, 2880, 5760, 11520, 23040, 135, 270, 540, 1080, 2160, 4320, 8640, 17280, 34560, 69120, 25, 50, 100, 200, 400, 800, 1600, 3200, 6400, 12800, 75, 150, 300, 600, 1200, 2400, 4800, 9600, 19200, 38400, 225, 450, 900, 1800, 3600, 7200, 14400, 28800, 57600, 115200, 675, 1350, 2700, 5400, 10800, 21600, 43200, 86400, 172800, 345600, 125, 250, 500, 1000, 2000, 4000, 8000, 16000, 32000, 64000, 375, 750, 1500, 3000, 6000, 12000, 24000, 48000, 96000, 192000, 1125, 2250, 4500, 9000, 18000, 36000, 72000, 144000, 288000, 576000, 3375, 6750, 13500, 27000, 54000, 108000, 216000, 432000, 864000, 1728000] = true := by
  decide +kernel

private theorem windowTree_13824_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 13824 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824] = true := by
  refine checkWindowTree_of_children (p := 5) (ps := smallPrimes.drop 3) (by decide) (by decide) ?_
  intro e he
  have he' : e < 4 := he
  clear he
  interval_cases e
  · exact windowTree_13824_7
  · exact windowTree_69120_7
  · exact windowTree_345600_7
  · exact windowTree_1728000_7

private theorem windowTree_41472_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 41472 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472] = true := by
  decide +kernel

private theorem windowTree_124416_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 124416 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416] = true := by
  decide +kernel

private theorem windowTree_373248_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 373248 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248] = true := by
  decide +kernel

private theorem windowTree_1119744_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1119744 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872, 1119744] = true := by
  decide +kernel

private theorem windowTree_3359232_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 3359232 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872, 1119744, 6561, 13122, 26244, 52488, 104976, 209952, 419904, 839808, 1679616, 3359232] = true := by
  decide +kernel

theorem windowTree_512_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 512 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512] = true := by
  refine checkWindowTree_of_children (p := 3) (ps := smallPrimes.drop 2) (by decide) (by decide) ?_
  intro e he
  have he' : e < 9 := he
  clear he
  interval_cases e
  · exact windowTree_512_5
  · exact windowTree_1536_5
  · exact windowTree_4608_5
  · exact windowTree_13824_5
  · exact windowTree_41472_5
  · exact windowTree_124416_5
  · exact windowTree_373248_5
  · exact windowTree_1119744_5
  · exact windowTree_3359232_5

private theorem windowTree_1024_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 1024 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] = true := by
  decide +kernel

private theorem windowTree_3072_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 3072 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072] = true := by
  decide +kernel

private theorem windowTree_9216_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 9216 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 9216] = true := by
  decide +kernel

private theorem windowTree_27648_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 27648 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 9216, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 27648] = true := by
  decide +kernel

private theorem windowTree_82944_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 82944 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 9216, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 27648, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 82944] = true := by
  decide +kernel

private theorem windowTree_248832_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 248832 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 9216, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 27648, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 82944, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 248832] = true := by
  decide +kernel

private theorem windowTree_746496_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 746496 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 9216, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 27648, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 82944, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 248832, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248, 746496] = true := by
  decide +kernel

private theorem windowTree_2239488_5 :
    checkWindowTree windowExceptions (smallPrimes.drop 2) [3, 2] 2239488 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 3, 6, 12, 24, 48, 96, 192, 384, 768, 1536, 3072, 9, 18, 36, 72, 144, 288, 576, 1152, 2304, 4608, 9216, 27, 54, 108, 216, 432, 864, 1728, 3456, 6912, 13824, 27648, 81, 162, 324, 648, 1296, 2592, 5184, 10368, 20736, 41472, 82944, 243, 486, 972, 1944, 3888, 7776, 15552, 31104, 62208, 124416, 248832, 729, 1458, 2916, 5832, 11664, 23328, 46656, 93312, 186624, 373248, 746496, 2187, 4374, 8748, 17496, 34992, 69984, 139968, 279936, 559872, 1119744, 2239488] = true := by
  decide +kernel

theorem windowTree_1024_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 1024 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024] = true := by
  refine checkWindowTree_of_children (p := 3) (ps := smallPrimes.drop 2) (by decide) (by decide) ?_
  intro e he
  have he' : e < 8 := he
  clear he
  interval_cases e
  · exact windowTree_1024_5
  · exact windowTree_3072_5
  · exact windowTree_9216_5
  · exact windowTree_27648_5
  · exact windowTree_82944_5
  · exact windowTree_248832_5
  · exact windowTree_746496_5
  · exact windowTree_2239488_5

theorem windowTree_2048_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 2048 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048] = true := by
  decide +kernel

theorem windowTree_4096_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 4096 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096] = true := by
  decide +kernel

theorem windowTree_8192_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 8192 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192] = true := by
  decide +kernel

theorem windowTree_16384_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 16384 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384] = true := by
  decide +kernel

theorem windowTree_32768_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 32768 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768] = true := by
  decide +kernel

theorem windowTree_65536_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 65536 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536] = true := by
  decide +kernel

theorem windowTree_131072_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 131072 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072] = true := by
  decide +kernel

theorem windowTree_262144_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 262144 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144] = true := by
  decide +kernel

theorem windowTree_524288_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 524288 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288] = true := by
  decide +kernel

theorem windowTree_1048576_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 1048576 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576] = true := by
  decide +kernel

theorem windowTree_2097152_3 :
    checkWindowTree windowExceptions (smallPrimes.drop 1) [2] 2097152 [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768, 65536, 131072, 262144, 524288, 1048576, 2097152] = true := by
  decide +kernel


end LeanLab.OpenProblems.WindowDivisorCount
