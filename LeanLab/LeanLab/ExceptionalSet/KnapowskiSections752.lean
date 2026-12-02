import LeanLab.ExceptionalSet.KnapowskiCount752
import LeanLab.ExceptionalSet.KnapowskiResidues752
import LeanLab.ExceptionalSet.KnapowskiShiftBound752

/-!
Knapowski 1962, pages 176 to 177, displays 7.2, 8.1 and 2.1.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task752

open LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
open LeanLab.ExceptionalSet.UpJ200.SplitKnapowskiDisplay72_1129

/-- Knapowski page 177 display 8.1, with the two shifted terms absorbed into its error. -/
theorem knapowski_display81_proved : Display81_1129 :=
  display81_of_leaves1129 leaf_d72_mellin_1129 leaf_d72_contour_shift_1129_proved
    leaf_d72_shifted_bound_1129_proved

/-- Knapowski's conclusion from display 7.2, conditional on the divisor weight formula. -/
theorem knapowski_display72_to_21_of_prachar
    (hPrachar : type_of% @leaf_d72_prachar362_1129) :
    type_of% @leaf_knapowski_display72_to_21_1129 :=
  knapowski_display72_to_21_of_five1129 leaf_d72_count_1129_proved hPrachar
    leaf_d72_mellin_1129 leaf_d72_contour_shift_1129_proved leaf_d72_shifted_bound_1129_proved


end LeanLab.ExceptionalSet.Task752
