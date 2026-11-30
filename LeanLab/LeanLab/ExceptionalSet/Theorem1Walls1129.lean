/-
Burst fable-20261129 session S1, step theorem1-walls, stacked on Lemma9Proved1129.

Brudern and Perelli, Ann. Inst. Fourier 48 (1998), P0082: Theorem 1 p. 354 and Lemma 8 p. 365.
The two Vinogradov inputs of Karacuba 1971 are no longer hypotheses: Karacuba's Theorem 1 is
`karacubaThm1Named_proved`. What is left are the Montgomery and Vaughan 1975 citation walls
only. Each theorem is the existing assembly with the proved Karacuba theorem in place of
`karacubaThm1Named_of_vinogradov hK1 hK2`; the other arguments are unchanged.

CONDITIONAL ON the named hypotheses in each signature. Theorem 1 of P0082 is NOT proved
outright. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.Integrate1122WallsMV
import LeanLab.ExceptionalSet.Lemma8Inputs737
import LeanLab.ExceptionalSet.ConditionalBrudernPerelli732

namespace LeanLab.ExceptionalSet.Theorem1Walls1129

open LeanLab.ExceptionalSet.BrudernPerelli1998 (Theorem1)
open LeanLab.ExceptionalSet.U1539.KaracubaSplit LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.Prep1122MainWire

/-- P0082 page 354 Theorem 1, CONDITIONAL ON two named citation walls only:
`Lemma2NoExcBP`, P0082 Lemma 2 page 357, and `BPLemma3Hyp`, P0082 Lemma 3 page 358, both from
Montgomery and Vaughan 1975. The assembly is `Integrate1122Walls4.theorem1_of_four_walls`
with Karacuba's Theorem 1 proved. -/
theorem theorem1_of_two_walls
    (hL : LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected.Lemma2NoExcBP)
    (hL3 : LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.BPLemma3Hyp) :
    Theorem1 :=
  LeanLab.ExceptionalSet.Integrate1122.theorem1_of_karacuba_and_leaves
    karacubaThm1Named_proved
    (LeanLab.ExceptionalSet.UpJ200.Prep1122Decomp559bWire.leaf_absent_selected_wired hL)
    (LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3.leaf_coprime_selected_of_lemma3 hL3)
    (LeanLab.ExceptionalSet.UpJ200.Prep1122Decomp559bWire.leaf_prime_product_selected_wired
      (LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.prime_product_selected_of_lemma3 hL3))
    (LeanLab.ExceptionalSet.UpJ200.Prep1122Decomp559bWire.leaf_near_zero_selected_wired
      (LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3.caseIIdMajorLowerHyp_of_lemma3 hL3))

open Filter in
/-- P0082 page 354: the exceptional set has density zero for each `1 < γ < 3/2`,
CONDITIONAL ON the same two named citation walls. -/
theorem densityZero_of_two_walls
    (hL : LeanLab.ExceptionalSet.UpJ200.DQLeafAbsentSelected.Lemma2NoExcBP)
    (hL3 : LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.BPLemma3Hyp)
    {γ : ℝ} (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    Tendsto (fun N : ℕ => (LeanLab.ExceptionalSet.BrudernPerelli1998.Eγ γ N : ℝ) / N)
      atTop (nhds 0) :=
  LeanLab.ExceptionalSet.BrudernPerelli1998.densityZero_of_theorem1
    (theorem1_of_two_walls hL hL3) h1 h2

/-- P0082 page 354 Theorem 1, CONDITIONAL ON three printed results: `rem66_lemma55`, P0015
Lemma 5.5 display 5.4; `mv_gallagher_lemma43`, P0015 Lemma 4.3; `BPLemma3Hyp`, P0082 Lemma 3.
The assembly is `Integrate1122WallsMV.theorem1_of_mv_walls` with Karacuba's Theorem 1 proved. -/
theorem theorem1_of_mv_three_walls
    (hL55 : type_of% @LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.rem66_lemma55)
    (hG43 : type_of% @LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit.mv_gallagher_lemma43)
    (hL3 : LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.BPLemma3Hyp) :
    Theorem1 :=
  LeanLab.ExceptionalSet.Integrate1122.theorem1_of_karacuba_and_leaves
    karacubaThm1Named_proved
    (LeanLab.ExceptionalSet.Integrate1122WallsMV.leaf_absent_selected_of_mv hL55 hG43)
    (LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3.leaf_coprime_selected_of_lemma3 hL3)
    (LeanLab.ExceptionalSet.UpJ200.Prep1122Decomp559bWire.leaf_prime_product_selected_wired
      (LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.prime_product_selected_of_lemma3 hL3))
    (LeanLab.ExceptionalSet.UpJ200.Prep1122Decomp559bWire.leaf_near_zero_selected_wired
      (LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3.caseIIdMajorLowerHyp_of_lemma3 hL3))

/-- P0082 page 354 Theorem 1, CONDITIONAL ON ONE named citation wall: `BPLemma3Hyp`, P0082
Lemma 3 page 358 with displays 12 to 15, from Montgomery and Vaughan 1975 formulas 6.17, 6.19
and 7.1. P0015 Lemma 5.5 is `Wire1122Lemma55.rem66_lemma55_proved` and P0015 Lemma 4.3 is
`AbsentSelected732.absent_gallagher_43`, both proved on main; the assembly is
`brudern_perelli_of_three_inputs732` with Karacuba's Theorem 1 proved. -/
theorem theorem1_of_lemma3
    (hL3 : LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.BPLemma3Hyp) :
    Theorem1 :=
  theorem1_of_mv_three_walls LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved
    LeanLab.ExceptionalSet.UpJ200.AbsentSelected732.absent_gallagher_43 hL3

open Filter in
/-- P0082 page 354: density zero of the exceptional set for each `1 < γ < 3/2`,
CONDITIONAL ON `BPLemma3Hyp` alone. -/
theorem densityZero_of_lemma3
    (hL3 : LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082.BPLemma3Hyp)
    {γ : ℝ} (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    Tendsto (fun N : ℕ => (LeanLab.ExceptionalSet.BrudernPerelli1998.Eγ γ N : ℝ) / N)
      atTop (nhds 0) :=
  LeanLab.ExceptionalSet.BrudernPerelli1998.densityZero_of_theorem1
    (theorem1_of_lemma3 hL3) h1 h2

/-- P0082 Lemma 8, page 365, CONDITIONAL ON P0082 Lemmas 2 and 3 only. The body is that of
`Task737.lemma8_of_four_inputs` with Karacuba's Theorem 1 proved. -/
theorem lemma8_of_two_walls
    (h2 : DQLeafAbsentSelected.Lemma2NoExcBP) (h3 : DQCaseIIbP0082.BPLemma3Hyp) :
    U1539.Lemma8 := by
  classical
  have hK := karacubaThm1Named_proved
  have h4 := Prep1121Lemma9Wire.lemma4_of_karacuba hK
  have h9 := Prep1121Lemma9Wire.lemma9_of_karacuba hK
  have h10 := U1539.DQLemma10.lemma10_of_karacuba_named hK
  have hpoint := Integrate1122.pointwise_lower_of_leaves
    (Prep1122Decomp559bWire.leaf_absent_selected_wired h2)
    (CaseIIaFromLemma3.leaf_coprime_selected_of_lemma3 h3)
    (Prep1122Decomp559bWire.leaf_prime_product_selected_wired
      (DQCaseIIbP0082.prime_product_selected_of_lemma3 h3))
    (Prep1122Decomp559bWire.leaf_near_zero_selected_wired
      (CaseIIdFromLemma3.caseIIdMajorLowerHyp_of_lemma3 h3))
  have hcoeff := coefficient_lower_of_inputs (Integrate1122.adjacent_count_of_leaves h4 hpoint)
    (odd_moment_of_inputs h4 h9 h10)
  intro γ hγ hγ'
  obtain ⟨δ₀, hδ₀, hδ⟩ := major_bound_of_inputs hcoeff h4 γ hγ hγ'
  refine ⟨δ₀, hδ₀, fun δ hd hd' => ?_⟩
  obtain ⟨κ, hκ, hcap⟩ := hδ δ hd hd'
  obtain ⟨c, B, hc, _, N₀, hb⟩ := hcap κ hκ le_rfl
  refine ⟨κ, c, B, hκ, hc, N₀, fun N hN => ?_⟩
  simpa [LeanLab.ExceptionalSet.DecompJ200.Eγ_major_block,
    LeanLab.ExceptionalSet.DecompJ200.window, LeanLab.ExceptionalSet.DecompJ200.majorInt,
    Finset.filter_filter, and_assoc] using hb N hN

example : type_of% @LeanLab.ExceptionalSet.U1539.lemma8 = U1539.Lemma8 := rfl

end LeanLab.ExceptionalSet.Theorem1Walls1129

#print axioms LeanLab.ExceptionalSet.Theorem1Walls1129.theorem1_of_two_walls
#print axioms LeanLab.ExceptionalSet.Theorem1Walls1129.densityZero_of_two_walls
#print axioms LeanLab.ExceptionalSet.Theorem1Walls1129.theorem1_of_mv_three_walls
#print axioms LeanLab.ExceptionalSet.Theorem1Walls1129.lemma8_of_two_walls
#print axioms LeanLab.ExceptionalSet.Theorem1Walls1129.theorem1_of_lemma3
#print axioms LeanLab.ExceptionalSet.Theorem1Walls1129.densityZero_of_lemma3
