import LeanLab.ExceptionalSet.Lemma9EndToEnd1129
import LeanLab.ExceptionalSet.ProgressionDisplay16732
import LeanLab.ExceptionalSet.Decomp465a
import LeanLab.ExceptionalSet.UpJ200.Decomp527a

/-!
P0082 page 360 display 16 and pages 360 to 362 Lemma 5.
The progression estimate also supplies the divisor error envelope.
AI wrote the Lean code. Goldbach is open.
https://doi.org/10.5802/aif.1621
-/
namespace LeanLab.ExceptionalSet.BP1998Inputs744

open LeanLab.ExceptionalSet.U1539.KaracubaSplit (lemma4_of_elimination leaf_karLemma2_elimination)

/-- P0082 page 360 display 16 on the full half interval. -/
theorem floor_progression_discrepancy :
    type_of% (floor_progression_discrepancy732 (lemma4_of_elimination leaf_karLemma2_elimination)) :=
  floor_progression_discrepancy732 (lemma4_of_elimination leaf_karLemma2_elimination)

/-- P0082 pages 360 to 362 Lemma 5. The positive divisor error envelope
has a small first moment on the lab floor window. -/
theorem divisor_error_mean : type_of% @Supply465.leaf_error_mean :=
  UpJ200.Decomp527a.error_mean (lemma4_of_elimination leaf_karLemma2_elimination)

end LeanLab.ExceptionalSet.BP1998Inputs744
