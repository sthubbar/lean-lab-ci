import LeanLab.Teravainen2016.VinogradovCutoff
import LeanLab.Teravainen2016.DyadicApproxSplit
import LeanLab.Teravainen2016.TernaryTransference
import LeanLab.Teravainen2016.GT42SmallSet1122d
import LeanLab.Teravainen2016.SingularLower1122d
import LeanLab.Teravainen2016.Lemma71Choice1122d
import LeanLab.Teravainen2016.VDecay1122b
import LeanLab.Teravainen2016.DecompF6016

open Finset
open scoped Classical
namespace LeanLab.Teravainen2016

example : type_of% @leaf_vinogradov_cutoff_S11 := Vinogradov.vinogradov_cutoff
example : type_of% @GT42SmallSet1122d.leaf_pair_main := small_set_rational_kernel
example : type_of% @LevelSet1122b.gt42_small_set := @EnvelopingRestriction.gt42_small_set
example : type_of% @paper_enveloping_level_set_input := @EnvelopingRestriction.level_set_bound
example : type_of% @enveloping_v_decay := @enveloping_v_decay_twin
example : type_of% @leaf_fourier_decay_F6016 := @enveloping_v_decay_twin
example : type_of% @leaf_mertens_mod4_bias := @SingularLower1122d.mertens_mod4_bias_proved1122d
example : type_of% @singular_series_lower := @SingularLower1122d.singular_series_lower_proved
example : type_of% @paper_ternary_transference_input := TernaryTransference.ternary_transference
example : ¬ type_of% @lemma71_choice := lemma71_choice_refuted

/-- The uniform level set bound covers the large delta range from the lab split. -/
theorem large_delta_from_restriction : type_of% @paper_level_set_large_delta := by
  intro A D hAD ε hε
  obtain ⟨K,hK,H⟩ := EnvelopingRestriction.level_set_bound A D hAD ε hε
  refine ⟨1,one_pos,K,hK,?_⟩
  intro J w hJ hw b hb hbW hamen M hM hB a δ hδ _
  exact H J w hJ hw b hb hbW hamen M hM hB a δ hδ

#print axioms EnvelopingRestriction.gt42_small_set
#print axioms large_delta_from_restriction
#print axioms enveloping_v_decay_twin
#print axioms SingularLower1122d.mertens_mod4_bias_proved1122d
#print axioms SingularLower1122d.singular_series_lower_proved
#print axioms lemma71_choice_refuted
end LeanLab.Teravainen2016
