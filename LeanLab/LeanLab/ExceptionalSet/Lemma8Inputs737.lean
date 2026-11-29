import LeanLab.ExceptionalSet.Integrate1122Walls4

/-! Brüdern and Perelli, Lemma 8 on page 365, with its four analytic inputs explicit.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open U1539.KaracubaSplit UpJ200 Prep1122MainWire

/-- P0082 Lemma 8, conditional on the two Vinogradov estimates and P0082 Lemmas 2 and 3. -/
theorem lemma8_of_four_inputs (hK1 : KarLemma1) (hK2 : KarLemma2)
    (h2 : DQLeafAbsentSelected.Lemma2NoExcBP) (h3 : DQCaseIIbP0082.BPLemma3Hyp) :
    U1539.Lemma8 := by
  classical
  have hK := karacubaThm1Named_of_vinogradov hK1 hK2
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

end LeanLab.ExceptionalSet.Task737
