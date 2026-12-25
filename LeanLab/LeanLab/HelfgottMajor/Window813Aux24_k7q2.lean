import LeanLab.HelfgottMajor.Window813AuxBase_k7q2
namespace LeanLab.HelfgottMajor.Window813

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem triple_2405_k7q2 (u : Fin 195) :
    fastSampleSquare_k7q2 2 (1000+(2405+u.val)) ≤ (69/50)^2 ∧
    fastSampleSquare_k7q2 3 (1000+(2405+u.val)) ≤ (69/50)^2 ∧
    fastSampleSquare_k7q2 4 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  rw [rows234_pair_le_iff_r4x7n_k7q2]
  fin_cases u <;> decide +kernel

theorem samples_five_quartic_pos_2405_2599_k7q2 (u : Fin 195) :
    fastSampleSquare_k7q2 3 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  exact (triple_2405_k7q2 u).2.1

theorem samples_five_quartic_neg_2405_2599_k7q2 (u : Fin 195) :
    fastSampleSquare_k7q2 4 (1000+(2405+u.val)) ≤ (69/50)^2 := by
  exact (triple_2405_k7q2 u).2.2

end LeanLab.HelfgottMajor.Window813
