import LeanLab.HelfgottMajor.Window813AuxBase_k7q2
import LeanLab.HelfgottMajor.Window813Aux20_k7q2
namespace LeanLab.HelfgottMajor.Window813

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem tripleB_1605_k7q2 (u : Fin 200) :
    fastSampleSquare_k7q2 2 (1000+(1805+u.val)) ≤ (69/50)^2 ∧
    fastSampleSquare_k7q2 3 (1000+(1805+u.val)) ≤ (69/50)^2 ∧
    fastSampleSquare_k7q2 4 (1000+(1805+u.val)) ≤ (69/50)^2 := by
  rw [rows234_pair_le_iff_r4x7n_k7q2]
  fin_cases u <;> decide +kernel

set_option maxRecDepth 10000 in
theorem samples_five_quadratic_1605_2004_k7q2 (u : Fin 400) :
    fastSampleSquare_k7q2 2 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  by_cases h : u.val < 200
  · exact (tripleA_1605_k7q2 ⟨u.val, h⟩).1
  · have he : 1000+(1605+u.val) = 1000+(1805+(u.val-200)) := by omega
    rw [he]
    exact (tripleB_1605_k7q2 ⟨u.val-200, by omega⟩).1

set_option maxRecDepth 10000 in
theorem samples_five_quartic_pos_1605_2004_k7q2 (u : Fin 400) :
    fastSampleSquare_k7q2 3 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  by_cases h : u.val < 200
  · exact (tripleA_1605_k7q2 ⟨u.val, h⟩).2.1
  · have he : 1000+(1605+u.val) = 1000+(1805+(u.val-200)) := by omega
    rw [he]
    exact (tripleB_1605_k7q2 ⟨u.val-200, by omega⟩).2.1

set_option maxRecDepth 10000 in
theorem samples_five_quartic_neg_1605_2004_k7q2 (u : Fin 400) :
    fastSampleSquare_k7q2 4 (1000+(1605+u.val)) ≤ (69/50)^2 := by
  by_cases h : u.val < 200
  · exact (tripleA_1605_k7q2 ⟨u.val, h⟩).2.2
  · have he : 1000+(1605+u.val) = 1000+(1805+(u.val-200)) := by omega
    rw [he]
    exact (tripleB_1605_k7q2 ⟨u.val-200, by omega⟩).2.2

end LeanLab.HelfgottMajor.Window813
