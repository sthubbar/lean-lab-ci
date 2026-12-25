import LeanLab.HelfgottMajor.Window813AuxBase_k7q2
namespace LeanLab.HelfgottMajor.Window813

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tripleA_2005_k7q2 (u : Fin 200) :
    fastSampleSquare_k7q2 2 (1000+(2005+u.val)) ≤ (69/50)^2 ∧
    fastSampleSquare_k7q2 3 (1000+(2005+u.val)) ≤ (69/50)^2 ∧
    fastSampleSquare_k7q2 4 (1000+(2005+u.val)) ≤ (69/50)^2 := by
  rw [rows234_pair_le_iff_r4x7n_k7q2]
  fin_cases u <;> decide +kernel
end LeanLab.HelfgottMajor.Window813
