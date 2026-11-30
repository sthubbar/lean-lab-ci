import LeanLab.LanguascoPintzZaccagnini2007.Wiring1129d
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_nonprincipal1129

/-!
P0045 page 9 conclusion on J of X. Final WIRING step of S14, FABLE RESET BURST fable-20261129:
the Jutila display 1.8 assembly repeated with the proved split of its nonprincipal near one leaf,
and the Iwaniec chain of Wiring1129d, giving one closure statement for `RepairedMainJ131`.

Leaves of `repaired_mainJ131_wired5_1129`: the hypothesis `ElazTheorem10Statement1762`, CITED,
the per block LEAFs `iwaniec_lemma8_block16_1129` and `iwaniec_lemma8_block17_1129`, and the
Jutila LEAFs `leaf_jutila_far_range1129`, `leaf_jutila_zeta_near_one1129`,
`leaf_jutila_linnik_lemma8_1129`, `leaf_jutila_wellspaced_count1129`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 page 46, display 1.8, from the section 3 leaves with the nonprincipal near one
part taken from its split. -/
theorem jutilaTheorem18_wired1129 : JutilaTheorem18_481 := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := leaf_jutila_far_range1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_zeta_near_one1129 ε hε
  obtain ⟨C3, hC3, h3⟩ := leaf_jutila_nonprincipal_near_one1129_split ε hε
  refine ⟨C1 + (C2 + C3), by positivity, ?_⟩
  intro α T Q hα hα1 hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hfar : α < 1 - ε
  · have a := h1 α T Q hα hfar hT F hF
    nlinarith
  · rw [not_lt] at hfar
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h2 α T Q hα hfar hα1 hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h3 α T Q hα hfar hα1 hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    nlinarith

/-- `JutilaStatement481` from the wired display 1.8. -/
theorem jutilaStatement481_wired1129 : JutilaStatement481 :=
  jutilaStatement481_of_theorem18 jutilaTheorem18_wired1129

/-- `RepairedMainJ131`, the repaired main statement of P0045 on J of X, CONDITIONAL ON the printed
Pintz ELAZ Theorem 10, CITED, with the remaining LEAFs listed in the module docstring. -/
theorem repaired_mainJ131_wired5_1129 (hE : ElazTheorem10Statement1762) : RepairedMainJ131 :=
  repaired_mainJ131_wired4_1129 hE jutilaStatement481_wired1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutilaTheorem18_wired1129
#print axioms LeanLab.LPZ2007.jutilaStatement481_wired1129
#print axioms LeanLab.LPZ2007.repaired_mainJ131_wired5_1129
