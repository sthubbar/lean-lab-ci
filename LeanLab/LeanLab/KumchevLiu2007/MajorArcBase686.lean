/-
P0088 pages 5 to 7, displays 17 to 28, the major arc block pieces.

Merge repair 2026-11-29. The split of Prep1121KLMajorArc into named pieces
exists on main as Prep1121KLMajorArc itself: the helpers b24_pw, b24_off_M0,
b24_S2MS and the results bound20, bound24, bound26 with the single block
assembly major_arc_block_of_char_inputs. This module previously carried a
second copy of those declarations under the same names in the same namespace,
which cannot be imported together with main's copy. It now re-exports main's
module, so every statement is main's and no declaration is duplicated.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Prep1121KLMajorArc
