import LeanLab.Halupczok2012.Decomp598Theorem6

/-!
Halupczok journal pages 338 to 340, display 2.4 and Theorem 3.1.
https://doi.org/10.5802/jtnb.839
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

/-- Halupczok Theorem 3.1 follows from the adapted Kawada first moment
in display 2.4. The pointwise estimate and the even overlap moment are
proved. CONDITIONAL ON the adapted Kawada first moment. -/
theorem theorem6_of_kawada_first_moment
    (hKawada : type_of% @Decomp598Theorem6.kawada_thm22_display24) : Theorem6 :=
  Decomp598Theorem6.theorem6_of_inputs hKawada Decomp598Theorem6.inner_error_pointwise
    Decomp598Lemma21.fixed_even_moment_via_lemma21

end LeanLab.Halupczok2012
