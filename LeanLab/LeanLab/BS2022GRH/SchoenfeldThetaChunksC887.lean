/- AI wrote this Lean code. Schoenfeld 1976 p. 340. Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldTheta887

namespace LeanLab.BS2022GRH.SchoenfeldTheta887

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_08 :
    windowWeight 100000000 99500000 62500 16 =
      finalWindowUnits 8 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_09 :
    windowWeight 100000000 99562500 62500 16 =
      finalWindowUnits 9 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_10 :
    windowWeight 100000000 99625000 62500 16 =
      finalWindowUnits 10 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_11 :
    windowWeight 100000000 99687500 62500 16 =
      finalWindowUnits 11 := by
  decide +kernel

#print axioms checkChunk99_08
#print axioms checkChunk99_09
#print axioms checkChunk99_10
#print axioms checkChunk99_11

end LeanLab.BS2022GRH.SchoenfeldTheta887
