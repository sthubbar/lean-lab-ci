import LeanLab.LanguascoPintzZaccagnini2007.Wiring1129g
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_relative1129

/-!
P0045 page 9 conclusion on J of X. WIRING step closure3 of S18, ROUTE BURST fable-20261129: the
repaired main statement `RepairedMainJ131` with no hypothesis, CONDITIONAL ON cited open steps
only.

The four inputs of `repaired_mainJ131_of_elaz_relative1129` of `ElazRelative1129.lean` are all
supplied by declarations of this folder:

* `elazTheorem10Relative_split1129` of `SPLIT_elaz_relative1129.lean`, the explicit formula input
  in its relative form, from four cited steps of Pintz;
* `jutilaStatement481_wired7_1129` of `Wiring1129g.lean`, display 1.8 of Jutila 1977 on the range
  that P0045 uses;
* `real_zero_bound481` of `Decomp481b.lean`, with no open step;
* `iwaniecStatement481_wired3_1129` of `Wiring1129d.lean`.

So no cited hypothesis Prop is left on the route. The result is not proved outright: it rests on
the open steps that the closing command prints. No new open step is stated in this file.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

noncomputable section

/-- P0045 journal page 776 onward, the repaired main statement on J of X, display 25 with the
corrected coefficient, with every input supplied inside the folder. CONDITIONAL ON the cited open
steps printed by the closing command of this file: those under `jutilaStatement481_wired7_1129`
and `iwaniecStatement481_wired3_1129`, and the four steps of Pintz under
`elazTheorem10Relative_split1129`. -/
theorem repaired_mainJ131_wired8_1129 : RepairedMainJ131 :=
  repaired_mainJ131_of_elaz_relative1129 elazTheorem10Relative_split1129
    jutilaStatement481_wired7_1129 real_zero_bound481 iwaniecStatement481_wired3_1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.repaired_mainJ131_wired8_1129
#print axioms LeanLab.LPZ2007.elazTheorem10Relative_split1129
#print axioms LeanLab.LPZ2007.real_zero_bound481

#sorry_leaves1129 LeanLab.LPZ2007.repaired_mainJ131_wired8_1129
#sorry_leaves1129 LeanLab.LPZ2007.elazTheorem10Relative_split1129
#sorry_leaves1129 LeanLab.LPZ2007.jutilaStatement481_wired7_1129
#sorry_leaves1129 LeanLab.LPZ2007.iwaniecStatement481_wired3_1129
#sorry_leaves1129 LeanLab.LPZ2007.real_zero_bound481
