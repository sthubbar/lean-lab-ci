import LeanLab.HelfgottMajor.DQTailCountSplit
import LeanLab.HelfgottMajor.Prep1121TailRepair

/-!
Exact proof supplies for the two DQTailCountSplit statements.
The correction to P0014 page 38 keeps both endpoint errors.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733

open Real MeasureTheory Prep1121TailRepair

/-- P0014 page 38, the count increment in display 4.27, with both errors retained for the
two-sided count. Conditional on the named book zero count. -/
theorem envelope_sum_le_stieltjes_count :
    type_of% @DQTailCountSplit.envelope_sum_le_stieltjes_count := by
  intro hB q _ χ hχ δ T hT
  have hT1 : (1 : ℝ) ≤ T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) 100).trans hT]
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  let U : ℝ → ℝ := fun t => 2 * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
    2 * (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T)
  have hU t (ht : T < t) : twoSidedCount χ t - twoSidedCount χ T ≤ U t :=
    count_increment_le hB χ hχ hT1 ht.le
  obtain ⟨hg, _⟩ := tailEnv_eq_integral δ hT0
  obtain ⟨hm, he⟩ := ibp_integrable q δ hT1
  have hgU : IntegrableOn (fun t => tailEnvDeriv δ t * U t) (Set.Ioi T) := by
    have hsum : IntegrableOn (fun t =>
        (2 * (tailEnvDeriv δ t * (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
          2 * (tailEnvDeriv δ t * ZeroCount1623.bookError q t)) +
          (2 * ZeroCount1623.bookError q T) * tailEnvDeriv δ t) (Set.Ioi T) :=
      ((hm.const_mul 2).add (he.const_mul 2)).add
        (hg.const_mul (2 * ZeroCount1623.bookError q T))
    refine hsum.congr_fun (fun t _ => ?_) measurableSet_Ioi
    dsimp [U]
    ring
  have h := (layer_cake_le χ T (tailEnvDeriv δ) U
    (fun t ht => tailEnvDeriv_nonneg δ (hT0.trans ht.le)) hg hU hgU).2
  have henv (ρ : TailIdx χ T) :
      (∫ t in Set.Ioi |ρ.val.im|, tailEnvDeriv δ t) = tailEnv δ |ρ.val.im| :=
    (tailEnv_eq_integral δ (abs_nonneg _)).2.symm
  simp_rw [henv] at h
  refine h.trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  unfold U tailEnvDeriv
  norm_num1
  ring

/-- P0014 page 38, display 4.28 and the correction to the error integration that follows it.
The derivative of the book error fits in the density of display 4.35 on page 41. -/
theorem stieltjes_integral_le_tail :
    type_of% @DQTailCountSplit.stieltjes_integral_le_tail := by
  intro q _ δ T hT
  have hT1 : (1 : ℝ) ≤ T := by linarith [(le_max_right (4 * π ^ 2 * |δ|) 100).trans hT]
  have hT0 : (0 : ℝ) ≤ T := zero_le_one.trans hT1
  obtain ⟨hg, hGT⟩ := tailEnv_eq_integral δ hT0
  obtain ⟨hm, he⟩ := ibp_integrable q δ hT1
  have hmain := ibp_main q δ hT1
  have herr := ibp_error q δ hT1
  have hdensity := density_integral_le q δ hT1
  have hsplit := tailEnv_integral_split q δ hT1
  let A : ℝ → ℝ := fun t => 2 * (tailEnvDeriv δ t *
    (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T))
  let B : ℝ → ℝ := fun t => 2 * (tailEnvDeriv δ t * ZeroCount1623.bookError q t)
  let C : ℝ → ℝ := fun t => (2 * ZeroCount1623.bookError q T) * tailEnvDeriv δ t
  have hA : IntegrableOn A (Set.Ioi T) := hm.const_mul 2
  have hB : IntegrableOn B (Set.Ioi T) := he.const_mul 2
  have hC : IntegrableOn C (Set.Ioi T) := hg.const_mul _
  calc
    _ = ∫ t in Set.Ioi T, (A t + B t) + C t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      simp only [A, B, C, tailEnvDeriv]
      norm_num1
      ring
    _ ≤ _ := by
      have hint := integral_add (hA.add hB) hC
      simp only [Pi.add_apply] at hint
      rw [hint, integral_add hA hB]
      unfold A B C
      simp only [integral_const_mul, ← hGT, hmain, herr]
      have hsplit' :
          (∫ t in Set.Ioi T, tailEnv δ t * mainDensity q t) +
              (∫ t in Set.Ioi T, tailEnv δ t * (0.15 / t)) ≤
            TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T :=
        hdensity.trans_eq hsplit
      rw [show |T| = T from abs_of_nonneg hT0]
      change _ ≤ 2 * _ + 4 * tailEnv δ T * _
      linarith

end LeanLab.HelfgottMajor.Task733
