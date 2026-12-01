import LeanLab.HelfgottMajor.Decomp388a
import LeanLab.HelfgottMajor.MainBook123

/-!
The explicit upper count used in the first tall band.
Helfgott arXiv pages 37 and 38, displays 4.25 and 4.26.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp388a
open Real ZeroCount1623

/-- The original band budget is supplied by the cited book count in the full range at least one.
CONDITIONAL ON `MainHyps123.BookZeroCount`. -/
theorem zero_count_upper_of_book_count (hB : MainHyps123.BookZeroCount) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (ht : 1 ≤ t) :
    zeroCount χ t ≤ t / π * log (q * t / (2 * π * exp 1)) +
      0.5 * log (q * t) + 17.7 := by
  have hb := MainBook123.strip_count_of_book hB χ hχ t ht
  have heq : zeroCount χ t = ∑' ρ : ZeroIdx χ t, (mult χ ρ.val : ℝ) := by
    classical
    unfold zeroCount zeroWeight
    exact (tsum_subtype _ _).symm
  rw [heq]
  exact hb

end LeanLab.HelfgottMajor.Decomp388a
