import LeanLab.KumchevLiu2007.P15FormulaCore947
import LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
Supply Davenport's half-weighted formula to the primitive character reduction.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

/-- CONDITIONAL on the fixed-modulus density estimate of Ramachandra
1973 page 170 Remark 1 and Prachar chapter VIII Satz 6.2. The explicit
formula is the proved Davenport chapter 19 formula of the lab. -/
theorem psc_leaf_siegel_walfisz_short_of_P15
    (hDensity : type_of% @LeanLab.Perelli1996.Decomp582a.leaf_zero_density)
    (hPrachar : LeanLab.Perelli1996.PracharRegion1801.PracharSatz62) :
    type_of% @psc_leaf_siegel_walfisz_short :=
  psc_leaf_siegel_walfisz_short_of_P15_and_formula
    LeanLab.PNTPort.ExplicitPsi1.CharHalfAssembly1122.davenport_half_formula_assembled
    hDensity hPrachar

end LeanLab.KumchevLiu2007.Task556a
