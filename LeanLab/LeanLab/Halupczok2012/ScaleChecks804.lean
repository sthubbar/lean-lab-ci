import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.Split398aMinor

/-!
Scale comparisons for Perelli and Pintz 1993 pages 45 and 47.
Source https://doi.org/10.1112/jlms/s2-47.1.41.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Task804ScaleChecks

open Finset MeasureTheory
open scoped Classical
open LeanLab.Halupczok2012.Split398aMinor
open LeanLab.Halupczok2012.Split398aMajor (log_rpow_le_eventually)

/-- PP1993 page 45 display 6 reaches windows below the threshold of PPS1984
page 530. For the fixed epsilon one over 120, the bottom window in the former
range is eventually shorter than any fixed positive multiple of N to three fifths. -/
theorem pps1984_scale_gap {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℝ in Filter.atTop,
      N ^ (7 / 12 + 1 / 120 : ℝ) < c * N ^ (3 / 5 : ℝ) ∧
      N ^ (7 / 12 + 1 / 120 : ℝ) ≤ N := by
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 120 by norm_num)).eventually_gt_atTop c⁻¹
  filter_upwards [hlarge, Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
  have hNp : 0 < N := by linarith
  have hmul : 1 < c * N ^ (1 / 120 : ℝ) := by
    calc
      1 = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
      _ < N ^ (1 / 120 : ℝ) * c := mul_lt_mul_of_pos_right hN hc
      _ = c * N ^ (1 / 120 : ℝ) := mul_comm _ _
  constructor
  · calc
      _ = 1 * N ^ (7 / 12 + 1 / 120 : ℝ) := (one_mul _).symm
      _ < (c * N ^ (1 / 120 : ℝ)) * N ^ (7 / 12 + 1 / 120 : ℝ) :=
        mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hNp _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hNp]
        norm_num
  · exact (Real.rpow_le_rpow_of_exponent_le hN1
      (show (7 / 12 + 1 / 120 : ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)

/-- PP1993 page 47 display 20. Moving a constant error inside each character
integral gives a total at most twice that constant divided by the Farey order. -/
theorem nested_character_error_le {q : ℕ} [NeZero q]
    (G : Finset (DirichletCharacter ℂ q)) {Q E : ℝ} (hQ : 0 < Q) (hE : 0 ≤ E) :
    (q : ℝ) / q.totient * (∑ χ ∈ G,
      ∫ _η : ℝ in Set.Icc (-(1 / ((q : ℝ) * Q))) (1 / ((q : ℝ) * Q)), E) ≤ 2 * E / Q := by
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hG : (G.card : ℝ) ≤ q.totient := by
    have h := Finset.card_le_univ G
    rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h
    exact_mod_cast h
  let r : ℝ := 1 / ((q : ℝ) * Q)
  have hr : 0 < r := by dsimp [r]; positivity
  have hi : (∫ _η : ℝ in Set.Icc (-r) r, E) = (2 * r) * E := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ r - -r), smul_eq_mul]
    ring
  change (q : ℝ) / q.totient * (∑ _χ ∈ G, ∫ _η : ℝ in Set.Icc (-r) r, E) ≤ _
  simp_rw [hi, sum_const, nsmul_eq_mul]
  calc
    _ ≤ (q : ℝ) / q.totient * ((q.totient : ℝ) * ((2 * r) * E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hG (by positivity)) (by positivity)
    _ = _ := by dsimp [r]; field_simp

/-- PP1993 page 47 display 20. A reciprocal Farey order reduces the error
by a positive power of the endpoint. No fixed extra logarithmic saving
absorbs that reduction along the diagonal N equal to Y. -/
theorem character_error_scale_gap (P E : ℝ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ N : ℝ in Filter.atTop,
      C * (N * Real.log N ^ (-E) / Qs N (1 / 12)) < N * Real.log N ^ (-P) := by
  have hh := log_rpow_le_eventually (P - E) (by norm_num : (0 : ℝ) < 5 / 24)
    (show 0 < 1 / (4 * C) by positivity)
  filter_upwards [hh, Filter.eventually_ge_atTop (Real.exp 1)] with N hN hNe
  have hNp := (Real.exp_pos 1).trans_le hNe
  have hLp : 0 < Real.log N := by linarith [(Real.le_log_iff_exp_le hNp).mpr hNe]
  have hQ : Qs N (1 / 12) = N ^ (5 / 24 : ℝ) / 2 := by
    unfold Qs Split398aMinor.Hs
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNp.le]
    norm_num
  have hQp : 0 < Qs N (1 / 12) := by rw [hQ]; positivity
  have hratio : C * Real.log N ^ (P - E) ≤ Qs N (1 / 12) / 2 := by
    calc
      _ ≤ C * (1 / (4 * C) * N ^ (5 / 24 : ℝ)) := mul_le_mul_of_nonneg_left hN hC.le
      _ = _ := by rw [hQ]; field_simp; ring
  have hrewrite : Real.log N ^ (-E) = Real.log N ^ (-P) * Real.log N ^ (P - E) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  have hscale : C * Real.log N ^ (P - E) / Qs N (1 / 12) < 1 := by
    apply (div_lt_one hQp).2
    exact hratio.trans_lt (by linarith)
  calc
    _ = (N * Real.log N ^ (-P)) * (C * Real.log N ^ (P - E) / Qs N (1 / 12)) := by
      rw [hrewrite]
      ring
    _ < _ := mul_lt_of_lt_one_right (by positivity) hscale

end LeanLab.Halupczok2012.Task804ScaleChecks
