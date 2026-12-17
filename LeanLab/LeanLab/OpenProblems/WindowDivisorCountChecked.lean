import LeanLab.OpenProblems.WindowDivisorCountBatch1
import LeanLab.OpenProblems.WindowDivisorCountBatch2
import LeanLab.OpenProblems.WindowDivisorCountBatch3
import LeanLab.OpenProblems.WindowDivisorCountBatch4
import LeanLab.OpenProblems.WindowDivisorCountBatch5
import LeanLab.OpenProblems.WindowDivisorCountBatch6
import LeanLab.OpenProblems.WindowDivisorCountBatch7
import LeanLab.OpenProblems.WindowDivisorCountBatch8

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


private theorem windowTree_1_2 :
    checkWindowTree windowExceptions (smallPrimes.drop 0) [] 1 [1] = true := by
  refine checkWindowTree_of_children (p := 2) (ps := smallPrimes.drop 1) (by decide) (by decide) ?_
  intro e he
  have he' : e < 22 := he
  clear he
  interval_cases e
  · exact windowTree_1_3
  · exact windowTree_2_3
  · exact windowTree_4_3
  · exact windowTree_8_3
  · exact windowTree_16_3
  · exact windowTree_32_3
  · exact windowTree_64_3
  · exact windowTree_128_3
  · exact windowTree_256_3
  · exact windowTree_512_3
  · exact windowTree_1024_3
  · exact windowTree_2048_3
  · exact windowTree_4096_3
  · exact windowTree_8192_3
  · exact windowTree_16384_3
  · exact windowTree_32768_3
  · exact windowTree_65536_3
  · exact windowTree_131072_3
  · exact windowTree_262144_3
  · exact windowTree_524288_3
  · exact windowTree_1048576_3
  · exact windowTree_2097152_3

theorem windowExceptions_checked :
    checkWindowTree windowExceptions smallPrimes [] 1 [1] = true :=
  windowTree_1_2

theorem count_window (L : ℕ) (hlo : 1965600 ≤ L) (hhi : L < 8000000)
    (hnot : L ∉ windowExceptions) (T : Finset ℕ)
    (hdvd : ∀ d ∈ T, d ∣ L) (hform : ∀ d ∈ T, ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ d = p - 1) :
    T.card < 100 :=
  count_window_of_check windowExceptions_checked L hlo hhi hnot T hdvd hform

end LeanLab.OpenProblems.WindowDivisorCount
