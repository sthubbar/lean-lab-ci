/- AI wrote this Lean code. Schoenfeld 1976 p. 340. Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldTheta887

namespace LeanLab.BS2022GRH.SchoenfeldTheta887

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_04 :
    windowWeight 100000000 99250000 62500 16 =
      finalWindowUnits 4 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_05 :
    windowWeight 100000000 99312500 62500 16 =
      finalWindowUnits 5 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_06 :
    windowWeight 100000000 99375000 62500 16 =
      finalWindowUnits 6 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_07 :
    windowWeight 100000000 99437500 62500 16 =
      finalWindowUnits 7 := by
  decide +kernel

#print axioms checkChunk99_04
#print axioms checkChunk99_05
#print axioms checkChunk99_06
#print axioms checkChunk99_07

end LeanLab.BS2022GRH.SchoenfeldTheta887
