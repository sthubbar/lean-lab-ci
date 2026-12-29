import LeanLab.KumchevLiu2007.SPLIT_P09_nonprincipal_one_width
import LeanLab.KumchevLiu2007.SPLIT_P09_principal_one_width_leaves_t368

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Single-window reduction for the centered principal distinct semiprime term.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. CITED. P0088 page 5 hypothesis A2.2 and page 15.
Use the principal mean square at the single relative width equal to
exp of one over the cutoff minus one. Subtract the prime term from both
the indicator and the model. The remaining integral is the principal
model for the semiprime contribution. The cutoff boundary and the
equal-factor diagonal contribute bounded counts in each window.
CONDITIONAL ON leaf_P09_principal_scalar_budget_t368,
leaf_P09_principal_low_band_t368, leaf_P09_principal_model_mid_band_t368,
and leaf_P09_principal_semiprime_mid_band_t368.
https://arxiv.org/abs/0801.0130 -/
theorem leaf_P09_principal_one_width (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      relativeSquareEnergy Y (Real.exp (1 / T) - 1)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
        K * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  obtain ⟨D, hD, htail⟩ := leaf_mellin_tail
  obtain ⟨XM, hmodel⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  obtain ⟨XS, hscalar⟩ := Filter.eventually_atTop.mp (leaf_P09_principal_scalar_budget_t368 B ε hB hε)
  obtain ⟨K1, X1, hK1, hlow⟩ := leaf_P09_principal_low_band_t368 B ε hB hε hε'
  obtain ⟨K2, X2, hK2, hmidM⟩ := leaf_P09_principal_model_mid_band_t368 B ε hB hε hε'
  obtain ⟨K3, X3, hK3, hmidS⟩ := leaf_P09_principal_semiprime_mid_band_t368 B ε hB hε hε'
  let K := 16 * (K1 + 2 * K3 + 2 * K2) + 8 * D
  refine ⟨K, max (max XM XS) (max X1 (max X2 X3)), by dsimp [K]; positivity, ?_⟩
  intro X hX
  have hXM : XM ≤ X := ((le_max_left XM XS).trans (le_max_left _ _)).trans hX
  have hXS : XS ≤ X := ((le_max_right XM XS).trans (le_max_left _ _)).trans hX
  have hX1 : X1 ≤ X := ((le_max_left X1 (max X2 X3)).trans (le_max_right _ _)).trans hX
  have hX2 : X2 ≤ X :=
    ((le_max_left X2 X3).trans ((le_max_right X1 (max X2 X3)).trans (le_max_right _ _))).trans hX
  have hX3 : X3 ≤ X :=
    ((le_max_right X2 X3).trans ((le_max_right X1 (max X2 X3)).trans (le_max_right _ _))).trans hX
  dsimp only
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T := highCutoff Y P
  let T' := T * P ^ 2
  let δ := Real.exp (1 / T) - 1
  obtain ⟨hY1, hP1, hT1, hT'1, hδsq, hbudget⟩ := hscalar X hXS
  have hY0 : 0 < Y := zero_lt_one.trans_le hY1
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  have hT'0 : 0 < T' := zero_lt_one.trans_le hT'1
  have hδ0 : 0 < δ := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  let c1 : ℕ → ℂ := fun m => if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m
  let c2 : ℕ → ℂ := fun m =>
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let c : ℕ → ℂ := fun m => c1 m - c2 m
  have hc (m : ℕ) (hm : m ∈ squareWindow Y) : ‖c m‖ ≤ 4 := by
    have hw : ‖c1 m‖ ≤ 1 := by
      dsimp [c1]
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    have hf : ‖c2 m‖ ≤ 3 := hmodel X hXM m hm
    exact (norm_sub_le _ _).trans (by linarith)
  let s := Icc (-T') T'
  let low := Icc (-(P ^ (64 : ℕ))) (P ^ (64 : ℕ))
  let F (t : ℝ) := ‖logPolynomial (squareWindow Y) c t‖ ^ 2
  let F1 (t : ℝ) := ‖logPolynomial (squareWindow Y) c1 t‖ ^ 2
  let F2 (t : ℝ) := ‖logPolynomial (squareWindow Y) c2 t‖ ^ 2
  have hFcont : Continuous F := by
    unfold F logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hF1cont : Continuous F1 := by
    unfold F1 logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hF2cont : Continuous F2 := by
    unfold F2 logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hIs : IntegrableOn F s := hFcont.integrableOn_Icc
  have hIlow : IntegrableOn F low := hFcont.integrableOn_Icc
  have hmeas : MeasurableSet (s ∩ low) := measurableSet_Icc.inter measurableSet_Icc
  have hpart := setIntegral_sdiff hmeas hIs (inter_subset_left : s ∩ low ⊆ s)
  have hset : s \ (s ∩ low) = s \ low := by
    ext t
    by_cases ht : t ∈ s <;> simp [ht]
  rw [hset] at hpart
  have hinter : (∫ t in s ∩ low, F t) ≤ K1 * Y * P ^ (-4 : ℤ) :=
    (setIntegral_mono_set hIlow (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)).trans (hlow X hX1)
  have hpt (t : ℝ) : F t ≤ 2 * F1 t + 2 * F2 t := by
    have hsub : logPolynomial (squareWindow Y) c t =
        logPolynomial (squareWindow Y) c1 t - logPolynomial (squareWindow Y) c2 t := by
      unfold logPolynomial c
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    dsimp only [F, F1, F2]
    rw [hsub]
    have htri : ‖logPolynomial (squareWindow Y) c1 t - logPolynomial (squareWindow Y) c2 t‖ ≤
        ‖logPolynomial (squareWindow Y) c1 t‖ + ‖logPolynomial (squareWindow Y) c2 t‖ :=
      norm_sub_le _ _
    have hsq : (‖logPolynomial (squareWindow Y) c1 t‖ + ‖logPolynomial (squareWindow Y) c2 t‖) ^ 2 ≤
        2 * ‖logPolynomial (squareWindow Y) c1 t‖ ^ 2 +
          2 * ‖logPolynomial (squareWindow Y) c2 t‖ ^ 2 := by
      nlinarith [sq_nonneg (‖logPolynomial (squareWindow Y) c1 t‖ -
        ‖logPolynomial (squareWindow Y) c2 t‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hIsdiff : IntegrableOn F (s \ low) := hIs.mono_set diff_subset
  have hI1diff : IntegrableOn F1 (s \ low) := hF1cont.integrableOn_Icc.mono_set diff_subset
  have hI2diff : IntegrableOn F2 (s \ low) := hF2cont.integrableOn_Icc.mono_set diff_subset
  have hmid_le : (∫ t in s \ low, F t) ≤ (2 * K3 + 2 * K2) * Y * P ^ (-4 : ℤ) := by
    have hmono : (∫ t in s \ low, F t) ≤ ∫ t in s \ low, (2 * F1 t + 2 * F2 t) :=
      setIntegral_mono_on hIsdiff ((hI1diff.const_mul 2).add (hI2diff.const_mul 2))
        (measurableSet_Icc.diff measurableSet_Icc) (fun t _ => hpt t)
    rw [integral_add (hI1diff.const_mul 2) (hI2diff.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    have h1 : (∫ t in s \ low, F1 t) ≤ K3 * Y * P ^ (-4 : ℤ) := hmidS X hX3
    have h2 : (∫ t in s \ low, F2 t) ≤ K2 * Y * P ^ (-4 : ℤ) := hmidM X hX2
    linarith
  have hband : (∫ t in s, F t) ≤ (K1 + 2 * K3 + 2 * K2) * Y * P ^ (-4 : ℤ) := by
    linarith
  have hband_nn : 0 ≤ ∫ t in s, F t :=
    setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
  have hbandScaled : 4 * Y * (δ ^ 2 * (∫ t in s, F t)) ≤
      16 * (K1 + 2 * K3 + 2 * K2) * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    calc
      4 * Y * (δ ^ 2 * (∫ t in s, F t))
          ≤ 4 * Y * ((4 / T ^ 2) * ((K1 + 2 * K3 + 2 * K2) * Y * P ^ (-4 : ℤ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul hδsq hband hband_nn (by positivity)
      _ = 16 * (K1 + 2 * K3 + 2 * K2) * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
            rw [div_pow]
            ring
  have htailScaled : 4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) ≤
      8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
    calc
      4 * Y * (∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2)
          ≤ 4 * Y * (D * (Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2)) :=
            mul_le_mul_of_nonneg_left (htail Y T' hY1 hT'1 c hc) (by positivity)
      _ = 4 * D * (Y * (Real.sqrt Y / T' + (Real.sqrt Y / T') ^ 2)) := by ring
      _ ≤ 4 * D * (2 * (Y / T) ^ 2 * P ^ (-4 : ℤ)) :=
            mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = 8 * D * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by ring
  change relativeSquareEnergy Y δ c ≤ K * (Y / T) ^ 2 * P ^ (-4 : ℤ)
  have hmellin : relativeSquareEnergy Y δ c ≤
      4 * Y * (δ ^ 2 * (∫ t in s, F t) +
        ∫ t in {t : ℝ | T' < |t|}, F t / t ^ 2) :=
    leaf_mellin_window hY0 hT'0 hδ0 c
  dsimp only [K]
  linarith

/-- P0088 page 5 hypothesis A2.2 and page 15. The sealed estimate follows
from the principal one-width input and the logarithmic window leaves.
CONDITIONAL ON those inputs. -/
theorem p09_principal_energy_of_one_width (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨K, XK, hK, hfixed⟩ := leaf_P09_principal_one_width B ε hB hε hε'
  obtain ⟨C, hC, henergy⟩ := p09_energy_from_one_width K hK
  obtain ⟨XS, hscalar⟩ := Filter.eventually_atTop.mp (p09_scalar_conditions B ε hB hε)
  obtain ⟨XM, hmodel⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  refine ⟨C, max XK (max XS XM), hC, ?_⟩
  intro X hX W hW _ δ hδ _ hδhi
  have hX' := (le_max_right XK (max XS XM)).trans hX
  obtain ⟨hY, hP, hT, hPT, hTN, hbudget⟩ := hscalar X ((le_max_left _ _).trans hX')
  let c : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hc (m : ℕ) (hm : m ∈ squareWindow (windowY X ε)) : ‖c m‖ ≤ 4 := by
    have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    have hf : ‖((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ 3 :=
      hmodel X ((le_max_right _ _).trans hX') m hm
    exact (norm_sub_le _ _).trans (by linarith)
  exact henergy hY hP hT hPT hTN hδ hδhi (hbudget W hW) c hc
    (hfixed X ((le_max_left _ _).trans hX))

end LeanLab.KumchevLiu2007.BlockSplit628
