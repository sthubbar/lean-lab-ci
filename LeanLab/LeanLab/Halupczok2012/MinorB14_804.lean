import LeanLab.Halupczok2012.MinorArcClosure804
import LeanLab.Halupczok2012.MinorMoment804
import LeanLab.Halupczok2012.MinorWeightDensity804
import LeanLab.Halupczok2012.ScaleChecks804

/-!
Perelli and Pintz 1993 pages 46 through 48, displays 14, 15, 20 and 26.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Task804MinorB14

open Finset MeasureTheory
open scoped Classical
open LeanLab.Halupczok2012.Decomp398a
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Task804MinorArcClosure (arc_energy_split)
open LeanLab.Halupczok2012.Task804MinorMoment (character_moment_of_relative_window)
open LeanLab.Halupczok2012.Task804MinorWeightDensity (good_character_zero_density)
open LeanLab.Halupczok2012.Task804ScaleChecks (nested_character_error_le)

set_option maxHeartbeats 900000 in
/-- PP1993 page 48 after display 26. This is the exact B14 implication.
It uses the stronger nested error premise from the sealed B8 and the
proved common zero weight bound. CONDITIONAL ON its explicit premises. -/
theorem pp1993_minor_closure : type_of% @Split398aMinor.leaf_B14 := by
  intro hD hB3 hB4 _hB7 hB8 _hB9 _hB11 _hB12 hB13 ε A hε hε' hA
  obtain ⟨N3, h3⟩ := hB3 ε A hε hA
  obtain ⟨C4, N4, h4⟩ := hB4 ε A hε hA
  obtain ⟨C8, N8, h8⟩ := hB8 ε A hε hA
  obtain ⟨K, Nm, hm⟩ := character_moment_of_relative_window hB13
    (good_character_zero_density hD) ε A hε hε' hA
  obtain ⟨N0, h0⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 12)).eventually_ge_atTop 64)
  refine ⟨4 * (C4 + |C8| * (K + 2)),
    max (max N3 N4) (max (max N8 Nm) (max N0 (Real.exp 1))), ?_⟩
  intro N Y hN hlo hhi ξ
  have hN34 := (le_max_left _ _).trans hN
  have hNtail := (le_max_right _ _).trans hN
  have hN8m := (le_max_left _ _).trans hNtail
  have hN0e := (le_max_right _ _).trans hNtail
  have hN3 := (le_max_left N3 N4).trans hN34
  have hN4 := (le_max_right N3 N4).trans hN34
  have hN8 := (le_max_left N8 Nm).trans hN8m
  have hNm := (le_max_right N8 Nm).trans hN8m
  have hN0 := (le_max_left N0 (Real.exp 1)).trans hN0e
  have hNe := (le_max_right N0 (Real.exp 1)).trans hN0e
  have hNp : 0 < N := (Real.exp_pos _).trans_le hNe
  have hN1 : 1 ≤ N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hY64 : 64 ≤ Y := (h0 N hN0).trans
    ((Real.rpow_le_rpow_of_exponent_le hN1 (show (7 / 12 : ℝ) ≤ 7 / 12 + ε by linarith)).trans hlo)
  have hYp : 0 < Y := by linarith
  let Q := Qs Y ε
  have hQ : 1 ≤ Q := by
    have hs := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 64) hY64 (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h4 : (64 : ℝ) ^ (1 / 3 : ℝ) = 4 := by
      rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num [Real.rpow_natCast],
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h4] at hs
    have hs' := Real.sqrt_le_sqrt (hs.trans (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ Y by linarith) (show (1 / 3 : ℝ) ≤ 1 / 3 + ε by linarith)))
    rw [show Real.sqrt 4 = 2 by norm_num] at hs'
    dsimp [Q, Qs, Split398aMinor.Hs]
    linarith
  have hQp : 0 < Q := by linarith
  let E := Y * Real.log N ^ (-(2 * A + 3))
  have hE : 0 ≤ E := mul_nonneg hYp.le (Real.rpow_nonneg (Real.log_nonneg hN1) _)
  have hArc (q a : ℕ) (hq : 1 ≤ q) (hqQ : (q : ℝ) ≤ Qs Y ε) (ha : a.Coprime q) :
      arcS2 N Y ε A q a ≤ 2 * (C4 + |C8| * (K + 2)) * E := by
    let _ : NeZero q := ⟨by omega⟩
    let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
    let J := Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q))
    let U := (q : ℝ) / q.totient * ∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2
    let D := (q : ℝ) / q.totient * ∑ _χ ∈ G, ∫ _η : ℝ in J, E
    have hU : 0 ≤ U := mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    have hD0 : 0 ≤ D := mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => integral_nonneg fun _ => hE)
    have hU' : U ≤ K * E := by simpa only [U, G, J, Q, E, mul_assoc] using hm N Y hNm hlo hhi q hqQ
    have hD' : D ≤ 2 * E := (nested_character_error_le G hQp hE).trans
      ((div_le_self (by positivity) hQ))
    have hsplit (χ : DirichletCharacter ℂ q) :
        (∫ η in J, ‖W2 Y χ η‖ ^ 2 + E) =
          (∫ η in J, ‖W2 Y χ η‖ ^ 2) + ∫ _η : ℝ in J, E := by
      have hc : Continuous (fun η => ‖W2 Y χ η‖ ^ 2) := by
        unfold W2 phase LeanLab.PNTPort.LargeSieve.e
        fun_prop
      exact integral_add hc.integrableOn_Icc continuous_const.integrableOn_Icc
    have hbound := h8 N Y hN8 hlo hhi q a hqQ ha
    change (∫ α in fareyArc Y ε q a ∩ Split398aMinor.minorArcs N Y ε A,
        ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2) ≤
      C8 * ((q : ℝ) / q.totient * ∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2 + E) at hbound
    simp_rw [hsplit] at hbound
    rw [sum_add_distrib, mul_add] at hbound
    change _ ≤ C8 * (U + D) at hbound
    have hR : C8 * (U + D) ≤ |C8| * ((K + 2) * E) := by
      calc
        _ ≤ |C8| * (U + D) := mul_le_mul_of_nonneg_right (le_abs_self _) (add_nonneg hU hD0)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h4' := h4 N Y hN4 hlo hhi q a hq hqQ ha
    rw [mul_assoc] at h4'
    exact (arc_energy_split N Y ε A q a).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h4' (by norm_num))
        (mul_le_mul_of_nonneg_left (hbound.trans hR) (by norm_num))).trans_eq (by ring))
  have hlast := h3 N Y hN3 hlo hhi _ hArc ξ
  convert hlast using 1
  dsimp [E]
  ring

end LeanLab.Halupczok2012.Task804MinorB14
