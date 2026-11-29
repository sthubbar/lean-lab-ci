/-
P0088 pages 5 to 7. Existing proof pieces live unchanged in Prep1121DKLMajorCore711.
The parent checks remain here after their consumer is imported.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Prep1121KLMajorArc
import LeanLab.KumchevLiu2007.Prep1121DKLMajorCore711

namespace LeanLab.KumchevLiu2007.Prep1121DKLMajorCut

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d Prep1121KLMajor
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

example : type_of% @bound24 := bound24_of_pieces

example : type_of% @bound20 := bound20_of_pieces

example : type_of% @bound26 := bound26_of_pieces

end LeanLab.KumchevLiu2007.Prep1121DKLMajorCut
