import LeanLab.ExceptionalSet.DecompF2975
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.Theorem1FromShortSums

namespace LeanLab.ExceptionalSet.Task754

open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.Prep1122MainWire

/-- Brüdern and Perelli 1998 page 365 Lemma 8. CONDITIONAL ON the exceptional
short interval estimate in Montgomery and Vaughan 1975 pages 357 and 358,
Lemma 4.3. AI wrote the Lean code. Binary Goldbach is open. -/
theorem lemma8_of_exceptional_short_sums
    (hShort : type_of% @PrimeProduct731.leaf_prime_product_mv_short_sums731) :
    U1539.Lemma8 := by
  classical
  have h4 := U1539.KaracubaSplit.lemma4_proved
  have h9 := U1539.KaracubaSplit.lemma9_proved
  have h10 := U1539.KaracubaSplit.lemma10_proved
  have hPoint := Integrate1122.pointwise_lower_of_leaves
    Decomp559b.leaf_absent_selected_F2975
    (Theorem1FromShortSums.leaf_coprime_selected_of_short hShort)
    (Theorem1FromShortSums.leaf_prime_product_selected_of_short' hShort)
    (Theorem1FromShortSums.leaf_near_zero_selected_of_short hShort)
  have hCoeff := coefficient_lower_of_inputs (Integrate1122.adjacent_count_of_leaves h4 hPoint)
    (odd_moment_of_inputs h4 h9 h10)
  intro γ hγ hγ'
  obtain ⟨δ₀, hδ₀, hδ⟩ := major_bound_of_inputs hCoeff h4 γ hγ hγ'
  refine ⟨δ₀, hδ₀, fun δ hδpos hδsmall => ?_⟩
  obtain ⟨κ, hκ, hcap⟩ := hδ δ hδpos hδsmall
  obtain ⟨c, B, hc, _, N₀, hbound⟩ := hcap κ hκ le_rfl
  refine ⟨κ, c, B, hκ, hc, N₀, fun N hN => ?_⟩
  simpa [LeanLab.ExceptionalSet.DecompJ200.Eγ_major_block,
    LeanLab.ExceptionalSet.DecompJ200.window, LeanLab.ExceptionalSet.DecompJ200.majorInt,
    Finset.filter_filter, and_assoc] using hbound N hN

end LeanLab.ExceptionalSet.Task754
