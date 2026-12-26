import LeanLab.BakerHarmanPintz1997.Statements
import LeanLab.BakerHarmanPintz1997.DecompJ381

namespace LeanLab.BakerHarmanPintz1997

/-- Lemma 10 as encoded is refuted by `lemma10_false`: constant short factors and a principal
sample at `x = 16 * J^8` violate the claimed `Concl39` bound. -/
theorem not_lemma10 : ¬ (type_of% @lemma10) := lemma10_false

end LeanLab.BakerHarmanPintz1997
