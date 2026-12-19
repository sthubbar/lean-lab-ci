import LeanLab.HelfgottMajor.SPLIT_negative_mass_bottom_le

/-!
Moved leaf for the repair of unit free-gq-1 task10241.

The branch `free-gq-1/task10241` added to
`LeanLab/LeanLab/HelfgottMajor/SPLIT_negative_bottom_gaussian_sup_le.lean` a local
`gaussianMellin` placeholder and a declaration `negative_bottom_gaussian_sup_le` carrying a
sorry, and proved the two leaves of that file from it. The repair restores main's import
and statements in the split file and moves that sorry here as a leaf of its own.

This is the sealed weight comparison on the whole negative bottom ordinate window, between
minus three halves and minus one: the norm of the Gaussian Mellin transform at real part
one half is at most twice its value at height minus one. Helfgott, Major arcs for
Goldbach's problem, arXiv 1305.2897v4, Section 4.6, takes this weight comparability from
the bound on the Gaussian Mellin transform. The same statement is LEAF 3 of 3 of
`SPLIT_negative_mass_bottom_le`, still open; the split file imports that module and cannot
import a second copy under the same name, so the leaf is named separately here.

OPEN LEAF. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Decomp431a
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b Decomp389b

/-- LEAF: Weight comparability on the whole negative bottom ordinate window between minus
three halves and minus one, the Gaussian Mellin norm at real part one half is at most twice
its value at height minus one. Helfgott, Major arcs for Goldbach's problem, arXiv
1305.2897v4, Section 4.6, weight comparability step; the same input as LEAF 3 of 3 of
`SPLIT_negative_mass_bottom_le`. -/
theorem leaf_negative_bottom_gaussian_sup_le_10241 (δ : ℝ) {t : ℝ}
    (hlo : -(3 / 2) ≤ t) (hhi : t ≤ -1) :
    ‖gaussianMellin δ ((1 / 2 : ℂ) + (t : ℝ) * Complex.I)‖ ≤
      2 * ‖gaussianMellin δ ((1 / 2 : ℂ) - Complex.I)‖ := by
  sorry

end LeanLab.HelfgottMajor.Decomp431a
