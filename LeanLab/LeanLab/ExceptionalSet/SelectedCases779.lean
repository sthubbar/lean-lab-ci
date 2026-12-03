import LeanLab.ExceptionalSet.DecompF2975
import LeanLab.ExceptionalSet.CoprimeSelected750
import LeanLab.ExceptionalSet.DecompF1256
import LeanLab.ExceptionalSet.Integrate1122

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- Brüdern and Perelli pages 362 to 364, Lemma 7.
CONDITIONAL ON the empty product estimate for a small selected conductor.
The three other coefficient estimates use their proved twins.
AI wrote the Lean code. Goldbach is open. -/
theorem pointwise_major_character_of_near_zero_selected
    (h : type_of% @leaf_near_zero_selected) :
    type_of% @pointwise_major_character_from_selected_cases :=
  Integrate1122.pointwise_major_character_of_leaves leaf_absent_selected_F2975
    PrimeProduct750.leaf_coprime_selected_task750 leaf_prime_product_selected_F1256 h

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
