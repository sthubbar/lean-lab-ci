/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: the wiring of the split to the sealed statement of the HARD leaf.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4LocalEnergyFinal
import LeanLab.BHP1997.S130CoprimeLocalEnergy

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Complex Thm2 MeasureTheory Set
open LeanLab.BHP1997.Section2MS

/-- P0069 pages 9 and 10 displays 2.11 to 2.15: exactly the statement of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime, from the assembly
s4_local_energy_from_characters_coprime. CONDITIONAL on the leaves of this split. -/
theorem leaf_local_energy_from_characters_coprime_of_s4 :
    type_of% @S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime :=
  s4_local_energy_from_characters_coprime

end LeanLab.BHP1997.S4LocalEnergy
