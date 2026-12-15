/-
Gallagher 1975 page 125, Theorem 2 display 4, and pages 139 to 141.
P0045 page 1. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.GallagherTransfer780
import LeanLab.Linnik.Decomp1532c

namespace LeanLab.LPZ2007

/-- Gallagher's asymptotic at base two as quoted on P0045 page 1. -/
theorem gallagherAsymp : GallagherAsymp :=
  gallagherAsymp_of_display6Large780 LeanLab.Linnik.Decomp1532c.display6Large_of_leaves

end LeanLab.LPZ2007
