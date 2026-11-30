import LeanLab.LanguascoPintzZaccagnini2007.Wiring1129b
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_theorem18_1129

/-!
P0045 page 9 conclusion on J of X. Third WIRING step, S14, FABLE RESET BURST fable-20261129:
the Jutila density input `JutilaStatement481` taken from `jutilaStatement481_split1129`, the
three section 3 LEAFs of Jutila 1977, in place of a hypothesis.

Leaves of `repaired_mainJ131_wired3_1129`: the hypothesis `ElazTheorem10Statement1762`, CITED,
the three Jutila LEAFs of SPLIT_jutila_theorem18_1129, the four Lemma 8 LEAFs of
SPLIT_iwaniec_lemma8_1122 and, until claude/LanguascoPintzZaccagnini2007-sqfree_parts merges,
`iwaniec_zeta_real_upper1122` and `iwaniec_squarefree_saving1122`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

/-- `RepairedMainJ131`, CONDITIONAL ON the printed Pintz ELAZ Theorem 10, CITED, with Jutila
display 1.8 from its three section 3 LEAFs and the Iwaniec region from the split chain. -/
theorem repaired_mainJ131_wired3_1129 (hE : ElazTheorem10Statement1762) : RepairedMainJ131 :=
  repaired_mainJ131_wired2_1129 hE jutilaStatement481_split1129

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.repaired_mainJ131_wired3_1129
