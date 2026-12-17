/-
P0069 page 53. The deleted integral with varying total exponent is Lipschitz.
The moving cutoff is handled by the length of its interval in the last coordinate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1129DeletedDensitySplit
import LeanLab.BHP1997.UpperDeletedIntegrable
import LeanLab.BHP1997.Decomp514a

namespace LeanLab.BHP1997.DecompC165d
open Classical MeasureTheory Set
open LeanLab.ChenDoubleSieve.Wu04Functional

/-- P0069 page 53. The width of the moving cutoff strip controls the
variation of the full deleted profile. This proves the exact Lipschitz leaf. -/
theorem upslack_deleted_profile_lipschitz_task794 : type_of% @upslack_deleted_profile_lipschitz :=
  upslack_deleted_profile_lipschitz

end LeanLab.BHP1997.DecompC165d
