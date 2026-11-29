/-
P0088 pages 5 to 7, displays 17 to 28, the four term bounds of the major arcs.

Merge repair 2026-11-29. The split of Prep1121DKLMajorCut into named pieces
exists on main as Prep1121DKLMajorCut over Prep1121DKLMajorCore711: the pieces
S2star_minor_mean_square, bound20_of_pieces, bound24_of_pieces,
S1_sub_S1star_on_M0, S2star_M0_L1 and bound26_of_pieces all live there. This
module previously carried a second copy of them under the same names in the
same namespace, which cannot be imported together with main's copy. It now
re-exports main's modules, so every statement is main's and no declaration is
duplicated.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Prep1121DKLMajorCut
import LeanLab.KumchevLiu2007.MajorArcBase686
