/-
P0069 Baker Harman Pintz 1997, "The exceptional set for Goldbach's problem in short intervals",
pages 43 to 52, the lower short weight b0, display 1.9.

WIRING file of CLOUD S5 burst fable-20261129. It feeds the frontier theorems of
`Fable1129RouteFrontier` the closed twins and reductions pushed in the same burst, and so
records what the sealed statements `LowerShortC165.lower_exceptional_mean_square` and
`DecompC165d.lower_short_weight_analytic` are now CONDITIONAL ON.

The nine frontier hypotheses and what is fed for each:

1. 5.1 for b0, `DQLeaf518Split.leaf_518_E_M0`: fed `Fable1129EM0Split.leaf_518_E_M0_of_prefix`,
   CONDITIONAL ON the open LEAF `Fable1129EM0Split.leaf_518_E_M0_prefix`.
2. 5.2 for b0, `DQLeaf518Split.leaf_518_M1`: fed `Fable1129M1Split.leaf_518_M1_of_prefix`,
   CONDITIONAL ON the open LEAF `Fable1129M1Split.leaf_518_M1_prefix`.
3. Lemma 29 principal case, `Prep1121LowExc.leaf_char_principal`: fed the closed twin
   `Fable1129CharPrincipal.leaf_char_principal_closed`.
4. 5.19 at z0, Perron step, `DQSub519Principal.leaf_perron_window_z0`: fed the closed twin
   `Fable1129Z0Perron.leaf_perron_window_z0_closed`.
5. 5.19 at z0, Harman mean value, `DQSub519Principal.leaf_harman_mean_z0`: fed the closed twin
   `Fable1129Z0Harman.leaf_harman_mean_z0_closed`.
6. 5.19 at z0, integrability, `DQSub519Principal.leaf_window_integrable_z0`: fed the closed
   twin `Fable1129Z0Integrable.leaf_window_integrable_z0_closed`.
7. The two prime main term in 5.17 uses the proved `DQ517Window.leaf_two_main_window`.
8. The four prime main term in 5.17 uses the proved `DQ517Window.leaf_four_main_window`.
9. 5.21, `DQLowerExceptionalMeanSquare.leaf_521`: fed the declaration itself, which has no
   admitted step after the merge of the branch `claude/BHP1997-mvt521-bypass`.

The two original assemblies below carry `sorryAx` through the open prefix moments in items 1 and 2.
The new implication takes the two lower moments as explicit hypotheses. In addition the splitter of `leaf_518_M1` reports, by the proved identity
`Fable1129M1Kept.rawLower_kept_identity` on the branch `claude/BHP1997-m1-split-p2`, that the
lab b0 keeps a family of balanced products p1 p2 that the lemmas of the paper do not cover; that is an
open QUESTION under review by an independent falsifier, and until it is settled 5.1 and 5.2 for
the lab b0, items 1 and 2, are BLOCKED on it.

No new definition. No admitted step in this file. AI wrote the Lean code. Binary Goldbach is open;
nothing here proves it.
-/
import LeanLab.BHP1997.Fable1129RouteFrontier
import LeanLab.BHP1997.Fable1129CharPrincipal
import LeanLab.BHP1997.Fable1129Z0Perron
import LeanLab.BHP1997.Fable1129Z0Harman
import LeanLab.BHP1997.Fable1129Z0Integrable
import LeanLab.BHP1997.Fable1129EM0Split
import LeanLab.BHP1997.Fable1129M1Split

namespace LeanLab.BHP1997.Fable1129RouteClosed

/-- P0069 pages 43 and 52. The two lower weight moments of displays 5.1 and 5.2
give the exceptional window mean square in display 1.9. -/
theorem lower_exceptional_mean_square_of_moments
    (h51 : type_of% @DQLeaf518Split.leaf_518_E_M0)
    (h52 : type_of% @DQLeaf518Split.leaf_518_M1) :
    type_of% @LowerShortC165.lower_exceptional_mean_square :=
  Fable1129RouteFrontier.lower_exceptional_mean_square_of_frontier h51 h52
    @Prep1121LowExc.leaf_char_principal
    @DQSub519Principal.leaf_perron_window_z0
    @DQSub519Principal.leaf_harman_mean_z0
    @DQSub519Principal.leaf_window_integrable_z0
    @DQ517Window.leaf_two_main_window
    @DQ517Window.leaf_four_main_window
    @DQLowerExceptionalMeanSquare.leaf_521

/-- P0069 Baker Harman Pintz 1997, page 3 display 1.9 for b0, page 52 "Now (1.9) follows from
(5.18), (5.23) and (5.22)": the sealed statement of
`LowerShortC165.lower_exceptional_mean_square`, by
`Fable1129RouteFrontier.lower_exceptional_mean_square_of_frontier` fed the closed twins of this
burst. CONDITIONAL ON the two open prefix moments. These are
`Fable1129EM0Split.leaf_518_E_M0_prefix` for display 5.1 and
`Fable1129M1Split.leaf_518_M1_prefix` for display 5.2. -/
theorem lower_exceptional_mean_square_closed :
    type_of% @LowerShortC165.lower_exceptional_mean_square :=
  lower_exceptional_mean_square_of_moments
    @Fable1129EM0Split.leaf_518_E_M0_of_prefix
    @Fable1129M1Split.leaf_518_M1_of_prefix

/-- P0069 pages 43 to 52, the lower short weight b0: the sealed statement of
`DecompC165d.lower_short_weight_analytic`, by
`Fable1129RouteFrontier.lower_short_weight_analytic_of_frontier` fed the closed twins of this
burst. No admitted step of its own. CONDITIONAL ON the same two open prefix moments as
`lower_exceptional_mean_square_closed`. -/
theorem lower_short_weight_analytic_closed :
    type_of% @DecompC165d.lower_short_weight_analytic :=
  Fable1129RouteFrontier.lower_short_weight_analytic_of_frontier
    @Fable1129EM0Split.leaf_518_E_M0_of_prefix
    @Fable1129M1Split.leaf_518_M1_of_prefix
    @Fable1129CharPrincipal.leaf_char_principal_closed
    @Fable1129Z0Perron.leaf_perron_window_z0_closed
    @Fable1129Z0Harman.leaf_harman_mean_z0_closed
    @Fable1129Z0Integrable.leaf_window_integrable_z0_closed
    @DQ517Window.leaf_two_main_window
    @DQ517Window.leaf_four_main_window
    @DQLowerExceptionalMeanSquare.leaf_521

example : type_of% @lower_exceptional_mean_square_closed =
    type_of% @LowerShortC165.lower_exceptional_mean_square := rfl

example : type_of% @lower_short_weight_analytic_closed =
    type_of% @DecompC165d.lower_short_weight_analytic := rfl

end LeanLab.BHP1997.Fable1129RouteClosed
