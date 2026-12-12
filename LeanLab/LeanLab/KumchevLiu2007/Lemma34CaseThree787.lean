/-
Kumchev and Liu 2007, arXiv 0801.0130, page 12 Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34Case3General1122
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_general
import LeanLab.KumchevLiu2007.TypeTwoDivisorWeights787

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Page 12 Case 3 of Lemma 3.4. The separated sum with its coefficients
chosen before integration supplies the exact bilinear statement of
`Lemma34Case3General1122.leaf_case3_lemma33_general`. -/
theorem case_three_separation_clean : type_of% @Lemma34Case3General1122.leaf_case3_lemma33_general := by
  refine ⟨20, by norm_num, fun B hB => ⟨max 6 (Real.exp 3), by linarith [le_max_left (6 : ℝ) (Real.exp 3)], ?_⟩⟩
  intro x y hx _hy hyx α z hz2 hz D _hD
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog : 3 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2 ((le_max_right _ _).trans hx)
  have hL : 0 < Real.log x := by linarith
  obtain ⟨M, hMP, hMV, w, v, hw, hv, hsep⟩ :=
    upper_half_case_three_general B x y z D α hB hx6 hlog hyx hz2 hz
  have hMpos : 0 < M := (Real.rpow_pos_of_pos hL B).trans_le hMP
  have hcard (n : ℕ) (hn : n ≠ 0) : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
  refine ⟨M, hMP, hMV, w, v, ?_, ?_, ?_⟩
  · exact fun n hn => (hw n).trans (Real.one_le_rpow (hcard n hn) (by norm_num))
  · intro n hn
    refine (hv n).trans ?_
    calc
      (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (hcard n hn) (by norm_num)
  · rw [type_two_energy_eq_grouped x y M α hxpos hyx hMpos w v]
    exact hsep.trans (le_add_of_nonneg_right (Real.rpow_nonneg hL.le _))

/-- Page 12 display 42 in Case 3. Bound the dyadic Möbius block by one
separated Type II mean. Increase the requested Type II saving by twenty
to absorb the cost of the comparisons. -/
theorem case_three_energy_clean : type_of% @Prep1122KLLemma34Cases.case_three := by
  intro A hA
  obtain ⟨B0, hB0, h⟩ := upper_half_type_two (A + 20) (by linarith)
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, max x0 (max 6 (Real.exp 3)), hC, hx0.trans (le_max_left _ _), ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα z hz2 hz D hD
  have hx0' : x0 ≤ x := (le_max_left _ _).trans hx
  have hx6 : 6 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hlog3 : 3 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).2
    (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  have hL : 0 < Real.log x := by linarith
  have hBpos := hB0.trans_le hB
  let P := Real.log x ^ B
  let V := y / Real.sqrt x / P
  have hP : 0 < P := Real.rpow_pos_of_pos hL _
  have hP1 : 1 ≤ P := Real.one_le_rpow (by linarith) hBpos.le
  have hV : 1 < V := by
    have hPP : Real.log x ^ (2 * B) = P * P := by
      rw [show 2 * B = B + B by ring, Real.rpow_add hL]
    have hz' := hz2.trans hz
    rw [hPP, le_div_iff₀ (mul_pos hP hP)] at hz'
    have hV' : 2 * P ≤ V :=
      (le_div_iff₀ hP).2 (by simpa only [mul_assoc] using hz')
    linarith
  obtain ⟨M, hMP, hMV, w, v, hw, hv, hsep⟩ :=
    upper_half_case_three_general B x y z D α hBpos hx6 hlog3 hyx hz2 hz
  have hbound := h x y hx0' hxy hyx α q a hcop hqL hqU hα w v hw hv M hMP hMV
  have hscale : Real.log x ^ (20 : ℝ) * (C * y ^ 2 / Real.log x ^ (A + 20)) =
      C * y ^ 2 / Real.log x ^ A := by
    rw [Real.rpow_add hL]
    field_simp
  refine (le_of_eq ?_).trans
    (hsep.trans ((mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hL.le _)).trans_eq hscale))
  refine intervalIntegral.integral_congr fun t _ => ?_
  apply congrArg (fun v : ℂ => ‖v‖ ^ (2 : ℕ))
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Lemma34Case3General1122.block_eq_case3 z V D hV hD n]

end LeanLab.KumchevLiu2007.BlockSplit628
