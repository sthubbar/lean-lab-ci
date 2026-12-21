/- AI wrote this Lean code. Schoenfeld 1976 p. 340. Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldTheta887

namespace LeanLab.BS2022GRH.SchoenfeldTheta887

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_12 :
    windowWeight 100000000 99750000 62500 16 =
      finalWindowUnits 12 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_13 :
    windowWeight 100000000 99812500 62500 16 =
      finalWindowUnits 13 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_14 :
    windowWeight 100000000 99875000 62500 16 =
      finalWindowUnits 14 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_15 :
    windowWeight 100000000 99937500 62500 16 =
      finalWindowUnits 15 := by
  decide +kernel

#print axioms checkChunk99_12
#print axioms checkChunk99_13
#print axioms checkChunk99_14
#print axioms checkChunk99_15

end LeanLab.BS2022GRH.SchoenfeldTheta887
