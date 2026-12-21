/- AI wrote this Lean code. Schoenfeld 1976 p. 340. Goldbach is open. -/
import LeanLab.BS2022GRH.SchoenfeldTheta887

namespace LeanLab.BS2022GRH.SchoenfeldTheta887

set_option Elab.async false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_00 :
    windowWeight 100000000 99000000 62500 16 =
      finalWindowUnits 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_01 :
    windowWeight 100000000 99062500 62500 16 =
      finalWindowUnits 1 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_02 :
    windowWeight 100000000 99125000 62500 16 =
      finalWindowUnits 2 := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checkChunk99_03 :
    windowWeight 100000000 99187500 62500 16 =
      finalWindowUnits 3 := by
  decide +kernel

#print axioms checkChunk99_00
#print axioms checkChunk99_01
#print axioms checkChunk99_02
#print axioms checkChunk99_03

end LeanLab.BS2022GRH.SchoenfeldTheta887
