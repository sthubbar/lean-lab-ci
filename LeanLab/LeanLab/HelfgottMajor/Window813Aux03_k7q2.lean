import LeanLab.HelfgottMajor.Window813AuxBase_k7q2
namespace LeanLab.HelfgottMajor.Window813

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem samples_three_quadratic_1605_2404_k7q2 (u : Fin 800) :
    fastSampleSquare_k7q2 0 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  rw [row0_le_iff_k7q2]
  fin_cases u <;> decide +kernel
end LeanLab.HelfgottMajor.Window813
