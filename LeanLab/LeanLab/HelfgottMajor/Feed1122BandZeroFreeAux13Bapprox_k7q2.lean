import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13Data_k7q2
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
/-!
# Helper module for Feed1122BandZeroFree: conductor thirteen B approximations (tag k7q2)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13
open LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
set_option maxHeartbeats 40000000
set_option Elab.async false

lemma B_approx_thirteen_k7q2 (i : Fin 29) (n : ℕ) (hn2 : 2 ≤ n) (hn64 : n ≤ 64) :
    ‖(n : ℂ) ^ (-(((cellSig13_k7q2 i.val : ℚ) : ℂ) + ((cellT13_k7q2 i.val : ℚ) : ℂ) * Complex.I)) -
      (((Btab13_k7q2 i.val n).1 : ℂ) + ((Btab13_k7q2 i.val n).2 : ℂ) * Complex.I)‖ ≤ 1 / 50000 := by
  fin_cases i <;> dsimp only [cellSig13_k7q2, cellT13_k7q2]
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((17:ℚ)/(32)) ((407:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 0 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((17:ℚ)/(32)) ((421:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 1 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((19:ℚ)/(32)) ((407:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 2 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((19:ℚ)/(32)) ((421:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 3 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((17:ℚ)/(32)) ((87:ℚ)/(80))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 4 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((17:ℚ)/(32)) ((449:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 5 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((19:ℚ)/(32)) ((87:ℚ)/(80))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 6 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((19:ℚ)/(32)) ((449:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 7 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((9:ℚ)/(16)) ((47:ℚ)/(40))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 8 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((9:ℚ)/(16)) ((249:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 9 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((9:ℚ)/(16)) ((263:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 10 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((21:ℚ)/(32)) ((407:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 11 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((21:ℚ)/(32)) ((421:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 12 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((23:ℚ)/(32)) ((407:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 13 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((23:ℚ)/(32)) ((421:ℚ)/(400))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 14 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((11:ℚ)/(16)) ((221:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 15 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((11:ℚ)/(16)) ((47:ℚ)/(40))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 16 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((11:ℚ)/(16)) ((249:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 17 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((11:ℚ)/(16)) ((263:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 18 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((13:ℚ)/(16)) ((207:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 19 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((13:ℚ)/(16)) ((221:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 20 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((13:ℚ)/(16)) ((47:ℚ)/(40))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 21 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((13:ℚ)/(16)) ((249:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 22 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((13:ℚ)/(16)) ((263:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 23 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((15:ℚ)/(16)) ((207:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 24 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((15:ℚ)/(16)) ((221:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 25 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((15:ℚ)/(16)) ((47:ℚ)/(40))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 26 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((15:ℚ)/(16)) ((249:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 27 n) (by interval_cases n <;> decide +kernel)
    exact h
  · have h := base_chain_approx32_z4q7 n hn2 hn64 ((15:ℚ)/(16)) ((263:ℚ)/(200))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (Btab13_k7q2 28 n) (by interval_cases n <;> decide +kernel)
    exact h

lemma Btab13_one_k7q2 (i : Fin 29) : Btab13_k7q2 i.val 1 = (1, 0) := by
  fin_cases i <;> decide +kernel

end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux13
