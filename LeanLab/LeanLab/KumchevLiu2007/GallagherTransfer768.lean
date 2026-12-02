/-
Display 20 of P0088 from the proved relative window transfer.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.FloorWindowAveraging628

import LeanLab.KumchevLiu2007.DQThm1Integrate1122c
import LeanLab.KumchevLiu2007.DQRoughBlockBulkDecisions

namespace LeanLab.KumchevLiu2007.Task768

open Real Complex MeasureTheory Task556a Task556d Prep1121KLMajor Prep1122KLGallagherCut
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 Page 6 before display 20. Gallagher on the integer square frequencies and the proved Saffari and Vaughan window comparison bound the local Fourier integral by one relative window integral plus its boundary term. -/
theorem gallagher_relative_window : type_of% @Prep1122KLGallagherCut.gallagher_saffari_vaughan := by
  intro B hB ε hε hε'
  obtain ⟨C, c, X0, hC, hc, kS⟩ := BlockSplit628.saffari_vaughan_device_clean B hB ε hε hε'
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (eventually_big B)
  refine ⟨C, c, max X0 X1, hC, hc, ?_⟩
  intro X H hX hlo hhi q hq hqP χ
  obtain ⟨hXa, hL1, hbig⟩ := hX1 X (le_trans (le_max_right _ _) hX)
  obtain ⟨δ, h1, h2, h3⟩ := kS X H (le_trans (le_max_left _ _) hX) hlo hhi q hq hqP χ
  refine ⟨δ, h1, h2, le_trans ?_ h3⟩
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  set P := Real.log X ^ B with hPdef
  have hP0 : 0 < P := by linarith
  have hX7 : X ^ (7 / 18 : ℝ) ≤ X ^ (7 / 18 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hXa (by linarith)
  have hP4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hH2 : 2 * P ^ 2 ≤ H := by
    have hb : 2 * P ^ 2 * P ^ 4 ≤ X ^ (7 / 18 + ε) := by
      have : 2 * P ^ 2 * P ^ 4 = 2 * P ^ 6 := by ring
      rw [this]; linarith
    have hp4 : 0 < P ^ 4 := by positivity
    calc 2 * P ^ 2 = 2 * P ^ 2 * P ^ 4 * (P ^ 4)⁻¹ := by field_simp
      _ ≤ X ^ (7 / 18 + ε) * (P ^ 4)⁻¹ := by gcongr
      _ = X ^ (7 / 18 + ε) * P ^ (-4 : ℤ) := by rw [hP4]
      _ ≤ H := hlo
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ2 : 2 ≤ (q : ℝ) * (H / P) := by
    have : 2 * P ≤ H / P := by rw [le_div_iff₀ hP0]; nlinarith
    nlinarith
  set L := ⌊(q : ℝ) * (H / P) / 2⌋₊ with hLdef
  have hL : 0 < L := Nat.floor_pos.mpr (by linarith)
  have hLle : (L : ℝ) ≤ (q : ℝ) * (H / P) / 2 := Nat.floor_le (by linarith)
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hrL : ((q : ℝ) * (H / P))⁻¹ ≤ 1 / (2 * L) := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  exact gallagher_squares _ _ L hL _ (inv_nonneg.mpr (by linarith)) hrL

/-- P0088 Page 6 before display 20. Each character contributes at most a constant times P to the minus four on its arc. CONDITIONAL ON A22Corr for the relative window integral. -/
theorem character_arc_of_relative_window : type_of% @Prep1122KLGallagherCut.arc_char_mean_square := by
  intro h
  intro B hB ε hε hε'
  obtain ⟨C, c, X0, hC, hc, kG⟩ := gallagher_relative_window B hB ε hε hε'
  obtain ⟨CA, XA, hCA, kA⟩ := h B hB ε hε hε'
  refine ⟨C * (CA + 1), max (max X0 XA) 3, by positivity, ?_⟩
  intro X H hX hlo hhi q hq hqP χ
  have hX0 : X0 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXA : XA ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL B
  have hY : 0 < windowY X ε := Real.rpow_pos_of_pos (by linarith) _
  have hH : 0 < H := lt_of_lt_of_le (by
    have : 0 < X ^ (7 / 18 + ε) := Real.rpow_pos_of_pos (by linarith) _
    positivity) hlo
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hqQ : 0 < (q : ℝ) * (H / P) := by positivity
  obtain ⟨δ, hδ1, hδ2, hI⟩ := kG X H hX0 hlo hhi q hq hqP χ
  have hδ : 0 < δ := lt_of_lt_of_le (by positivity) hδ1
  have hA := kA X H hXA hlo hhi q hq hqP χ δ hδ hδ2
  have hP4 : 0 < P ^ (-4 : ℤ) := zpow_pos hP _
  have hδP : δ ≤ P ^ (-4 : ℤ) := by
    have h1 : (q : ℝ) * (H / P) ≤ H := by
      calc (q : ℝ) * (H / P) ≤ P * (H / P) :=
            mul_le_mul_of_nonneg_right hqP (by positivity)
        _ = H := by field_simp
    have h2 : H / Y ≤ P ^ (-4 : ℤ) := by
      rw [div_le_iff₀ hY]; linarith
    calc δ ≤ (q : ℝ) * (H / P) / Y := hδ2
      _ ≤ H / Y := div_le_div_of_nonneg_right h1 hY.le
      _ ≤ P ^ (-4 : ℤ) := h2
  have hz : 0 ≤ ((q : ℝ) * (H / P)) ^ (-2 : ℤ) := (zpow_pos hqQ _).le
  have hone : ((q : ℝ) * (H / P)) ^ (-2 : ℤ) * ((q : ℝ) * (H / P)) ^ 2 = 1 := by
    rw [zpow_neg, zpow_two, sq]
    field_simp
  calc _ ≤ C * (((q : ℝ) * (H / P)) ^ (-2 : ℤ) *
          (∫ t in Y / 4..Y, ‖roughDefect χ Y P δ t‖ ^ 2) + δ) := hI
    _ ≤ C * (((q : ℝ) * (H / P)) ^ (-2 : ℤ) *
          (CA * ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ)) + P ^ (-4 : ℤ)) := by
        gcongr
    _ = C * (CA + 1) * P ^ (-4 : ℤ) := by
        rw [show ((q : ℝ) * (H / P)) ^ (-2 : ℤ) * (CA * ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ))
            = CA * P ^ (-4 : ℤ) * (((q : ℝ) * (H / P)) ^ (-2 : ℤ) * ((q : ℝ) * (H / P)) ^ 2)
            by ring, hone]
        ring

/-- P0088 Pages 5 and 6 displays 18 to 20. The squared rough correction on the union of major arcs is at most a constant times P to the minus one half. CONDITIONAL ON A22Corr. -/
theorem major_square_mean_of_relative_window : type_of% @Prep1121DKLMajorCut.S2_sub_S2star_major_mean_square := by
  intro h B hB ε hε hε'
  obtain ⟨C1, X1, hC1, k1⟩ := character_arc_of_relative_window h B hB ε hε hε'
  obtain ⟨X2, k2⟩ := arc_localization B hB ε hε hε'
  obtain ⟨X3, k3⟩ := Filter.eventually_atTop.mp (roughWeight_eventually_coprime B ε hε)
  refine ⟨2 * C1, max (max X1 X2) (max X3 3), by positivity, ?_⟩
  intro X H hX hlo hhi
  have hX1 : X1 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hX3' : (3 : ℝ) ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hP1 : 1 ≤ Real.log X ^ B := Real.one_le_rpow hL1 hB.le
  have hcopX := k3 X hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP0 : 0 < P := by linarith
  have hP4 : 0 < P ^ (-4 : ℤ) := zpow_pos hP0 _
  have hH : 0 < H := lt_of_lt_of_le (by
    have : 0 < X ^ (7 / 18 + ε) := Real.rpow_pos_of_pos (by linarith) _
    positivity) hlo
  have harc : ∀ v ∈ arcPairs P,
      (∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
        ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
          U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2) ≤
        P * (C1 * P ^ (-4 : ℤ)) := by
    intro v hv
    obtain ⟨hvp, -, hcop⟩ := Finset.mem_filter.mp hv
    have hq := (Finset.mem_Icc.mp (Finset.mem_product.mp hvp).1)
    have hq1 : 1 ≤ v.1 := hq.1
    have hqP : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hP0.le)
    have : NeZero v.1 := ⟨by omega⟩
    have hr : -((v.1 : ℝ) * (H / P))⁻¹ ≤ ((v.1 : ℝ) * (H / P))⁻¹ := by
      have : 0 ≤ ((v.1 : ℝ) * (H / P))⁻¹ := by positivity
      linarith
    have hW : ∀ χ : DirichletCharacter ℂ v.1, Continuous (fun β : ℝ =>
        ‖∑ m ∈ squareWindow Y,
          (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
            (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
             else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2) := fun χ =>
      (Prep1121DKLMajorCut.trig_continuous _ _ (fun m => ((m ^ 2 : ℕ) : ℤ))).norm.pow 2
    have hT2 : Continuous (fun β : ℝ => T2 Y P β) := by
      unfold T2
      exact Prep1121DKLMajorCut.trig_continuous _ _ (fun m => ((m ^ 2 : ℕ) : ℤ))
    have hL : Continuous (fun β : ℝ => ‖roughSum Y P ((v.2 : ℝ) / v.1 + β) -
          U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P β‖ ^ 2) :=
      (((Prep1121DKLMajorCut.cont_S2 Y P).comp (continuous_const.add continuous_id)).sub
        (continuous_const.mul hT2)).norm.pow 2
    have hcard : (Finset.univ : Finset (DirichletCharacter ℂ v.1)).card = Nat.totient v.1 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ v.1
    have htot : ((Nat.totient v.1 : ℕ) : ℝ) ≤ P :=
      (Nat.cast_le.mpr (Nat.totient_le v.1)).trans hqP
    calc _ ≤ ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
          ∑ χ : DirichletCharacter ℂ v.1,
            ‖∑ m ∈ squareWindow Y,
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
                (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                 else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 := by
          refine intervalIntegral.integral_mono_on hr (hL.intervalIntegrable _ _)
            ((continuous_finsetSum _ fun χ _ => hW χ).intervalIntegrable _ _) ?_
          intro β _
          exact char_orthogonality_18 Y P v.1 v.2 hq1 hcop
            (fun m hm => hcopX v.1 (by omega) hqP m hm) β
      _ = ∑ χ : DirichletCharacter ℂ v.1, ∫ β in -((v.1 : ℝ) * (H / P))⁻¹..((v.1 : ℝ) * (H / P))⁻¹,
            ‖∑ m ∈ squareWindow Y,
              (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m * χ m -
                (if χ = 1 then ((Task556a.f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ)
                 else 0)) * fourier ((m ^ 2 : ℕ) : ℤ) (β : AddCircle (1 : ℝ))‖ ^ 2 :=
          intervalIntegral.integral_finsetSum fun χ _ => (hW χ).intervalIntegrable _ _
      _ ≤ ∑ _χ : DirichletCharacter ℂ v.1, C1 * P ^ (-4 : ℤ) :=
          Finset.sum_le_sum fun χ _ => k1 X H hX1 hlo hhi v.1 hq1 hqP χ
      _ = (Nat.totient v.1 : ℝ) * (C1 * P ^ (-4 : ℤ)) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ P * (C1 * P ^ (-4 : ℤ)) := by gcongr
  have hcardA := card_arcPairs_le hP1
  calc _ ≤ _ := k2 X H hX2 hlo hhi
    _ ≤ ∑ _v ∈ arcPairs P, P * (C1 * P ^ (-4 : ℤ)) := Finset.sum_le_sum harc
    _ = ((arcPairs P).card : ℝ) * (P * (C1 * P ^ (-4 : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P ^ 2) * (P * (C1 * P ^ (-4 : ℤ))) := by gcongr
    _ = 2 * C1 * P ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, zpow_neg]
        field_simp
    _ ≤ 2 * C1 * P ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num))
          (by positivity)

/-- P0088 page 6 display 20. CONDITIONAL ON A22Corr. The rough major
arc mean square and Cauchy Schwarz bound the term containing S1. -/
theorem bound20_of_relative_window : type_of% @Prep1121KLMajor.bound20 :=
  DQThm1Integrate1122c.bound20_of_mean major_square_mean_of_relative_window

/-- P0088 page 7 display 28. CONDITIONAL ON the corrected character
hypotheses A12Corr and A22Corr in the corrected block range. -/
theorem major_block_of_character_inputs (hp : A12Corr) (hr : A22Corr) :
    DQMajorArcBlock.MajorArcBlockHyp :=
  DQMajorArcChar.major_arc_block_of_bounds (bound27 T1_bound T2_bound)
    (bound20_of_relative_window hr) (bound24 T2_bound) (bound26 hp T2_bound)

/-- P0088 pages 5 to 8 and 15 to 16. The count down to any fixed
logarithmic discount follows from the corrected character hypotheses
and A2.3 on its cited range. CONDITIONAL ON precisely the three inputs
shown here. -/
theorem low_H_count_of_three_arc_hypotheses (hp : A12Corr) (hr : A22Corr)
    (hm : DQRoughBlockBulk.RoughA23Hyp) :
    type_of% (@low_H_count_with_log_slack Task628.weighted_block_mean_square) :=
  @low_H_count_with_log_slack (DQMajorArcBlock.weighted_block_mean_square_of_hyps
    (major_block_of_character_inputs hp hr) (DQRoughBlockBulk.rough_block_bulk_of_hyp hm))

end LeanLab.KumchevLiu2007.Task768

#print axioms LeanLab.KumchevLiu2007.Task768.gallagher_relative_window
#print axioms LeanLab.KumchevLiu2007.Task768.character_arc_of_relative_window
#print axioms LeanLab.KumchevLiu2007.Task768.major_square_mean_of_relative_window
#print axioms LeanLab.KumchevLiu2007.Task768.bound20_of_relative_window
#print axioms LeanLab.KumchevLiu2007.Task768.major_block_of_character_inputs

#print axioms LeanLab.KumchevLiu2007.Task768.low_H_count_of_three_arc_hypotheses
