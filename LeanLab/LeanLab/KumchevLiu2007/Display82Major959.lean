import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Kumchev and Liu, arXiv 0801.0130, page 22 displays 78 to 82.
The major arc partition is page 6 display 23.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007

open MeasureTheory Set

/-- CONDITIONAL on the four estimates in displays 78 to 81.
For nested major arc sets, the three replacement errors and the inner
major arc evaluation give the main term and error in display 82.
The phase may be the Fourier character of modulus one. -/
theorem display82_of_major_arc_estimates
    (M M0 : Set ℝ) (hM : MeasurableSet M) (hM0 : MeasurableSet M0) (hsub : M0 ⊆ M)
    (S1 S2 S1star S2star phase : ℝ → ℂ) (hphase : ∀ t, ‖phase t‖ = 1)
    (Y P η S3 I C78 C79 C80 C81 : ℝ)
    (_hY : 0 ≤ Y) (hP : 1 ≤ P) (hη : 0 ≤ η)
    (hC80 : 0 ≤ C80) (hC81 : 0 ≤ C81)
    (hA : IntegrableOn (fun t => S1 t * S2 t * phase t) M)
    (hB : IntegrableOn (fun t => S1 t * S2star t * phase t) M)
    (hC : IntegrableOn (fun t => S1star t * S2star t * phase t) M0)
    (h78 : (∫ t in M, ‖S1 t * (S2 t - S2star t)‖) ≤
      C78 * Real.sqrt Y * P ^ (-1 / 2 + η))
    (h79 : (∫ t in M \ M0, ‖S1 t * S2star t‖) ≤
      C79 * Real.sqrt Y * P ^ (-1 / 2 + η))
    (h80 : (∫ t in M0, ‖(S1 t - S1star t) * S2star t‖) ≤
      C80 * Real.sqrt Y * P ^ (-1 + η))
    (h81 : ‖(∫ t in M0, S1star t * S2star t * phase t) -
      ((Real.pi / 4 * S3 * I : ℝ) : ℂ)‖ ≤ C81 * Real.sqrt Y * P ^ (-1 : ℝ)) :
    ‖(∫ t in M, S1 t * S2 t * phase t) - ((Real.pi / 4 * S3 * I : ℝ) : ℂ)‖ ≤
      (C78 + C79 + C80 + C81) * Real.sqrt Y * P ^ (-1 / 2 + η) := by
  let A (t : ℝ) := S1 t * S2 t * phase t
  let B (t : ℝ) := S1 t * S2star t * phase t
  let C (t : ℝ) := S1star t * S2star t * phase t
  let main : ℂ := ((Real.pi / 4 * S3 * I : ℝ) : ℂ)
  let E := P ^ (-1 / 2 + η)
  let u := ∫ t in M, A t - B t
  let v := ∫ t in M \ M0, B t
  let w := ∫ t in M0, B t - C t
  let z := (∫ t in M0, C t) - main
  have hDu : ‖u‖ ≤ C78 * Real.sqrt Y * E := calc
    _ ≤ ∫ t in M, ‖A t - B t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in M, ‖S1 t * (S2 t - S2star t)‖ := by
      refine setIntegral_congr_fun hM fun t _ => ?_
      have h : A t - B t = (S1 t * (S2 t - S2star t)) * phase t := by
        dsimp [A, B]
        ring
      rw [h, norm_mul, hphase, mul_one]
    _ ≤ _ := h78
  have hDv : ‖v‖ ≤ C79 * Real.sqrt Y * E := calc
    _ ≤ ∫ t in M \ M0, ‖B t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in M \ M0, ‖S1 t * S2star t‖ := by
      refine setIntegral_congr_fun (hM.diff hM0) fun t _ => ?_
      unfold B
      rw [norm_mul, hphase, mul_one]
    _ ≤ _ := h79
  have hDw : ‖w‖ ≤ C80 * Real.sqrt Y * E := calc
    _ ≤ ∫ t in M0, ‖B t - C t‖ := norm_integral_le_integral_norm _
    _ = ∫ t in M0, ‖(S1 t - S1star t) * S2star t‖ := by
      refine setIntegral_congr_fun hM0 fun t _ => ?_
      have h : B t - C t = ((S1 t - S1star t) * S2star t) * phase t := by
        dsimp [B, C]
        ring
      rw [h, norm_mul, hphase, mul_one]
    _ ≤ C80 * Real.sqrt Y * P ^ (-1 + η) := h80
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
      (mul_nonneg hC80 (Real.sqrt_nonneg _))
  have hDz : ‖z‖ ≤ C81 * Real.sqrt Y * E := h81.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
    (mul_nonneg hC81 (Real.sqrt_nonneg _)))
  have hBI : IntegrableOn B M := hB
  have hAI : IntegrableOn A M := hA
  have hCI : IntegrableOn C M0 := hC
  have hsum : (∫ t in M, A t) - main = u + v + w + z := by
    dsimp only [u, v, w, z]
    rw [integral_sub hAI hBI, setIntegral_sdiff hM0 hBI hsub,
      integral_sub (hBI.mono_set hsub) hCI]
    ring
  change ‖(∫ t in M, A t) - main‖ ≤ _
  rw [hsum]
  calc
    _ ≤ ‖u + v + w‖ + ‖z‖ := norm_add_le _ _
    _ ≤ ‖u + v‖ + ‖w‖ + ‖z‖ :=
      add_le_add (norm_add_le (u + v) w) le_rfl
    _ ≤ ‖u‖ + ‖v‖ + ‖w‖ + ‖z‖ :=
      add_le_add (add_le_add (norm_add_le u v) le_rfl) le_rfl
    _ ≤ _ := by
      have h := add_le_add (add_le_add (add_le_add hDu hDv) hDw) hDz
      unfold E at h
      convert h using 1
      ring

end LeanLab.KumchevLiu2007
