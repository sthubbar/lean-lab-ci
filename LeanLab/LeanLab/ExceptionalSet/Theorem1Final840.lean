/-
Brüdern and Perelli 1998, Theorem 1, page 354.
Binary Goldbach remains open. This theorem does not prove it.
AI wrote the Lean code.
-/
import LeanLab.ExceptionalSet.Theorem1Relative779
import LeanLab.ExceptionalSet.SPLIT_leaf_empty_product_relative_window
import LeanLab.ExceptionalSet.SPLIT_knapowski_sections3to6_1129

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

theorem relative_window_proved840 : type_of% @leaf_empty_product_relative_window :=
  leaf_empty_product_relative_window_of_knapowski_contour_far
    KnapowskiSec36Split1129.leaf_knapowski_display41_42_1129
    KnapowskiSec36Split1129.leaf_knapowski_display51_far_1129

theorem theorem1_proved840 : BrudernPerelli1998.Theorem1 :=
  theorem1_of_relative_window relative_window_proved840

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
