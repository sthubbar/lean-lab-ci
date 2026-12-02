import LeanLab.HelfgottMajor.BookTailIntegral757
import LeanLab.HelfgottMajor.BookTailCertified757
import LeanLab.HelfgottMajor.S16GaussTail

/-!
The large side budgets around Helfgott Major arcs page 41 display 4.35.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real S16LargeSide S16LargeNumeric

/-- The complete large side budget at conductor at least three.
CONDITIONAL ON the corrected closed form scalar inequality. -/
theorem large_budget_of_scalar (hScalar : type_of% @S16LargeNumeric.large_scalar) :
    type_of% @S16LargeSide.large_budget_numeric := by
  intro q hq δ T hδ hT
  have : NeZero q := ⟨by omega⟩
  have hIntegral := book_env_integral_of_tangent q δ T hδ hT
  have hExp := expTail_lower q T ((le_max_right _ _).trans hT)
  have hGauss := S16GaussTail.gaussTail_lower_proved q δ T hδ hT
  have hSmall := S16SmallBound.smallBound_le_expTail q δ T hT
  have hComparison := hScalar q hq δ T hδ hT
  linarith

/-- The complete large side budget for the trivial character.
CONDITIONAL ON the corrected modulus one scalar inequality. -/
theorem large_budget_zeta_of_scalar (hScalar : type_of% @S16LargeNumeric.large_scalar_zeta) :
    type_of% @S16LargeSide.large_budget_numeric_zeta := by
  intro δ T hδ hT
  have hIntegral := book_env_integral_of_tangent 1 δ T hδ hT
  have hExp := expTail_lower 1 T ((le_max_right _ _).trans hT)
  have hGauss := S16GaussTail.gaussTail_lower_proved 1 δ T hδ hT
  have hSmall := S16SmallBound.smallBound_le_expTail 1 δ T hT
  have hComparison := hScalar δ T hδ hT
  linarith

/-- The full large side integral budget at conductor at least three. -/
theorem large_budget_certified : type_of% @S16LargeSide.large_budget_numeric :=
  large_budget_of_scalar large_scalar_certified

/-- The full large side integral budget for the trivial character. -/
theorem large_budget_zeta_certified : type_of% @S16LargeSide.large_budget_numeric_zeta :=
  large_budget_zeta_of_scalar large_scalar_zeta_certified

end LeanLab.HelfgottMajor.BookTail757
