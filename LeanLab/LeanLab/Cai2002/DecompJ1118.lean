/-
P0044, Cai 2002.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Statements
import LeanLab.Cai2002.Decomp118Wire

open Finset Filter Asymptotics
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF. Page 598. Main Theorem. -/
theorem main_theorem_leaf : MainTheorem := by
  exact main_theorem_wire337

/-- The exact cited MainTheorem. -/
theorem main_theorem_assembly : MainTheorem := by
  exact main_theorem_leaf

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.main_theorem_leaf
#print axioms LeanLab.Cai2002.main_theorem_assembly
