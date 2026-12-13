import LeanLab.Halupczok2012.MinorCharacters832
import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Tchudakov1938.Decomp113b

/-!
The separation of good and bad characters in Perelli Pintz 1993
page 47 display 20.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory
open scoped Classical
open LeanLab.BhowmikGrimmelt2026 (cChi)
open LeanLab.PNTPort
open LeanLab.Halupczok2012.Decomp398a (phase secondPoly)

set_option maxHeartbeats 1000000 in
/-- Display 20 before applying the bounds for the bad characters.
The bad part is estimated by their count and Parseval. -/
theorem character_arc_energy_of_bad_count {q : ℕ} [NeZero q] {a : ℕ}
    (ha : a.Coprime q) (N Y ε A : ℝ) (hY : 1 ≤ Y) (hQ : 2 ≤ Qs Y ε) :
    let J := Set.Icc (-(1 / ((q : ℝ) * Qs Y ε))) (1 / ((q : ℝ) * Qs Y ε))
    let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
    let B := univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)
    (∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A, ‖R2 Y q a (α - (a : ℝ) / q)‖ ^ 2) ≤
      3 * ((q : ℝ) / q.totient * (∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2) +
        (q : ℝ) / (q.totient : ℝ) ^ 2 * ((B.card : ℝ) ^ 2 * (Y * (Real.log Y + 1) ^ 2)) +
        BV.psiBad Y q ^ 2) := by
  classical
  dsimp only
  let c := (a : ℝ) / q
  let d := 1 / ((q : ℝ) * Qs Y ε)
  let J := Set.Icc (-d) d
  let G := univ.filter (fun χ : DirichletCharacter ℂ q => ¬ badChar N Y ε A χ)
  let B := univ.filter (fun χ : DirichletCharacter ℂ q => badChar N Y ε A χ)
  let v (S : Finset (DirichletCharacter ℂ q)) (η : ℝ) : ℂ :=
    (∑ χ ∈ S, cChi χ⁻¹ (a : ℤ) * W2 Y χ η) / q.totient
  let w (S : Finset (DirichletCharacter ℂ q)) (η : ℝ) : ℝ := ∑ χ ∈ S, ‖W2 Y χ η‖ ^ 2
  let E := BV.psiBad Y q
  let φ := (q.totient : ℝ)
  have hφ : 0 < φ := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hd' : d ≤ 1 / 2 := by
    dsimp [d]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul hq hQ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 0 ≤ (q : ℝ))]
  have hCG : (G.card : ℝ) ≤ φ := by
    have hg : G.card ≤ Fintype.card (DirichletCharacter ℂ q) := card_le_univ _
    have hcard := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    rw [Nat.card_eq_fintype_card] at hcard
    rw [hcard] at hg
    exact Nat.cast_le.mpr hg
  have hG (η : ℝ) : ‖v G η‖ ^ 2 ≤ (q : ℝ) / φ * w G η := calc
    _ ≤ (q : ℝ) / φ ^ 2 * (G.card * w G η) := character_polynomial_cauchy ha G Y η
    _ ≤ (q : ℝ) / φ ^ 2 * (φ * w G η) := by gcongr
    _ = _ := by field_simp
  have hB (η : ℝ) : ‖v B η‖ ^ 2 ≤ (q : ℝ) / φ ^ 2 * (B.card * w B η) :=
    character_polynomial_cauchy ha B Y η
  have hnorm (η : ℝ) : ‖R2 Y q a η‖ ≤ ‖v G η‖ + ‖v B η‖ + E := by
    have hE := second_remainder_character_expansion ha Y η (by linarith)
    have hs : (∑ χ : DirichletCharacter ℂ q, cChi χ⁻¹ (a : ℤ) * W2 Y χ η) / q.totient =
        v G η + v B η := by
      unfold v B G
      rw [← add_div, add_comm, sum_filter_add_sum_filter_not]
    rw [hs] at hE
    calc
      _ = ‖(R2 Y q a η - (v G η + v B η)) + (v G η + v B η)‖ := by rw [sub_add_cancel]
      _ ≤ ‖R2 Y q a η - (v G η + v B η)‖ + ‖v G η + v B η‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (v G η) (v B η)]
  let g (η : ℝ) := 3 * ((q : ℝ) / φ * w G η + ((q : ℝ) / φ ^ 2 * B.card) * w B η + E ^ 2)
  have hpoint (η : ℝ) : ‖R2 Y q a η‖ ^ 2 ≤ g η := by
    have h3 : (‖v G η‖ + ‖v B η‖ + E) ^ 2 ≤
        3 * (‖v G η‖ ^ 2 + ‖v B η‖ ^ 2 + E ^ 2) := by
      nlinarith [sq_nonneg (‖v G η‖ - ‖v B η‖), sq_nonneg (‖v G η‖ - E), sq_nonneg (‖v B η‖ - E)]
    exact ((pow_le_pow_left₀ (norm_nonneg _) (hnorm η) 2).trans h3).trans (by
      dsimp [g]
      nlinarith only [hG η, hB η])
  have hR : Continuous (fun η : ℝ => ‖R2 Y q a η‖ ^ 2) := by
    unfold R2 T2 secondPoly phase LargeSieve.e
    fun_prop
  have hW (χ : DirichletCharacter ℂ q) : Continuous (fun η : ℝ => ‖W2 Y χ η‖ ^ 2) := by
    unfold W2 phase LargeSieve.e
    fun_prop
  have hw (S : Finset (DirichletCharacter ℂ q)) : Continuous (w S) :=
    continuous_finsetSum _ fun χ _ => hW χ
  have hg : Continuous g := by
    dsimp only [g]
    fun_prop (disch := exact hw _)
  have hL : (∫ α in fareyArc Y ε q a ∩ minorArcs N Y ε A, ‖R2 Y q a (α - c)‖ ^ 2) ≤
      ∫ η in J, ‖R2 Y q a η‖ ^ 2 := by
    have hRc : Continuous (fun α : ℝ => ‖R2 Y q a (α - c)‖ ^ 2) :=
      hR.comp (continuous_id.sub continuous_const)
    calc
      _ ≤ ∫ α in fareyArc Y ε q a, ‖R2 Y q a (α - c)‖ ^ 2 := by
        exact setIntegral_mono_set hRc.integrableOn_Icc
          (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall Set.inter_subset_left)
      _ = _ := by
        change (∫ α in Set.Icc (c - d) (c + d), ‖R2 Y q a (α - c)‖ ^ 2) =
          ∫ η in Set.Icc (-d) d, ‖R2 Y q a η‖ ^ 2
        rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : c - d ≤ c + d),
          intervalIntegral.integral_comp_sub_right (f := fun η : ℝ => ‖R2 Y q a η‖ ^ 2) c,
          intervalIntegral.integral_of_le (by linarith : c - d - c ≤ c + d - c)]
        rw [show c - d - c = -d by ring, show c + d - c = d by ring]
  have hsum (S : Finset (DirichletCharacter ℂ q)) :
      (∫ η in J, w S η) = ∑ χ ∈ S, ∫ η in J, ‖W2 Y χ η‖ ^ 2 := by
    unfold w
    exact integral_finsetSum _ fun χ _ => (hW χ).integrableOn_Icc
  have hbadint : (∫ η in J, w B η) ≤ B.card * (Y * (Real.log Y + 1) ^ 2) := by
    rw [hsum]
    refine (sum_le_sum (fun χ (_ : χ ∈ B) => ?_)).trans_eq (sum_const _ |>.trans (nsmul_eq_mul _ _))
    have hs : J ⊆ Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := Set.Icc_subset_Icc (by linarith) hd'
    exact (setIntegral_mono_set (hW χ).integrableOn_Icc (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hs)).trans (second_character_parseval χ Y hY)
  have hvol : volume.real J = 2 * d := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ d - -d)]
    ring
  have hRI : IntegrableOn (fun η => ‖R2 Y q a η‖ ^ 2) J := hR.integrableOn_Icc
  have hgI : IntegrableOn g J := hg.integrableOn_Icc
  have hI := setIntegral_mono_on hRI hgI measurableSet_Icc (fun η _ => hpoint η)
  refine (hL.trans hI).trans ?_
  have hwG : IntegrableOn (fun η => (q : ℝ) / φ * w G η) J := (hw G).integrableOn_Icc.const_mul _
  have hwB : IntegrableOn (fun η => ((q : ℝ) / φ ^ 2 * B.card) * w B η) J :=
    (hw B).integrableOn_Icc.const_mul _
  have he : IntegrableOn (fun _ : ℝ => E ^ 2) J :=
    integrableOn_const measure_Icc_lt_top.ne
  have hsplit := integral_add (hwG.add hwB) he
  simp only [Pi.add_apply] at hsplit
  dsimp only [g]
  rw [integral_const_mul, hsplit, integral_add hwG hwB, integral_const_mul,
    integral_const_mul, setIntegral_const, hvol, smul_eq_mul, hsum G]
  change _ ≤ 3 * ((q : ℝ) / φ * (∑ χ ∈ G, ∫ η in J, ‖W2 Y χ η‖ ^ 2) +
    (q : ℝ) / φ ^ 2 * ((B.card : ℝ) ^ 2 * (Y * (Real.log Y + 1) ^ 2)) + E ^ 2)
  have hb := mul_le_mul_of_nonneg_left hbadint (show 0 ≤ (q : ℝ) / φ ^ 2 * B.card by positivity)
  have he' := mul_le_mul_of_nonneg_right (show 2 * d ≤ 1 by linarith) (sq_nonneg E)
  nlinarith only [hb, he']

end LeanLab.Halupczok2012.Split398aMinor
