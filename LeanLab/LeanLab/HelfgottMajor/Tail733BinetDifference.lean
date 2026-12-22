import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.FrullaniIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
The recurrence of the real Laplace term in Binet's first formula.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733
open Filter MeasureTheory Set
open scoped Topology

private theorem binet_kernel_norm_le (s : ℝ) (hs : 0 < s) :
    ‖1 / 2 - 1 / s + 1 / (Real.exp s - 1)‖ ≤ (1 / 2 : ℝ) := by
  have hsE : s ≤ Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
  have hE : 0 < Real.exp s - 1 := hs.trans_le hsE
  have hupper := one_div_le_one_div_of_le hs hsE
  have hlower : 1 / s - 1 ≤ 1 / (Real.exp s - 1) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-s)) (Real.exp_pos s).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)] at h
    have hl : (1 - s) * (Real.exp s - 1) ≤ s := by linarith
    have hdiff : 1 / s - 1 = (1 - s) / s := by field_simp
    rw [hdiff]
    exact (div_le_div_iff₀ hs hE).2 (by simpa using hl)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private theorem integrable_binet_laplace_kernel (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s)) *
      (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) (Ioi 0) := by
  have h := (integrableOn_exp_mul_Ioi (a := -x) (neg_neg_of_pos hx) 0).const_mul (1 / 2 : ℝ)
  apply h.mono' (by fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), neg_mul, mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (binet_kernel_norm_le s hs) (Real.exp_nonneg _)

private theorem frullani_exp_one (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi 0, s⁻¹ * (Real.exp (-(x * s)) - Real.exp (-((x + 1) * s)))) =
      Real.log (x + 1) - Real.log x := by
  have hx1 : 0 < x + 1 := by positivity
  let f := fun s : ℝ ↦ Real.exp (-s)
  have hfc : Continuous f := by fun_prop
  have hfi : LocallyIntegrableOn f (Ioi 0) := hfc.locallyIntegrable.locallyIntegrableOn _
  have hL : Tendsto f (𝓝[>] 0) (𝓝 1) := by simpa [f] using
    (hfc.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hR : Tendsto f atTop (𝓝 0) := Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hExpSub (s : ℝ) : f (x * s) - f ((x + 1) * s) =
      Real.exp (-(x * s)) * (1 - Real.exp (-s)) := by
    have he : -((x + 1) * s) = -(x * s) + -s := by ring
    simp [f, he, Real.exp_add, mul_sub]
  have hInt : IntegrableOn (fun s : ℝ ↦ s⁻¹ • (f (x * s) - f ((x + 1) * s))) (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (a := -x) (neg_neg_of_pos hx) 0).mono' (by fun_prop)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hpos : 0 ≤ 1 - Real.exp (-s) := by
      refine sub_nonneg.mpr ?_
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr hs0.le)
    have hle : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
    have hinv : s⁻¹ * (1 - Real.exp (-s)) ≤ 1 := by
      simpa [div_eq_inv_mul] using (div_le_one hs0).2 hle
    rw [smul_eq_mul, hExpSub, Real.norm_of_nonneg (by positivity)]
    calc
      s⁻¹ * (Real.exp (-(x * s)) * (1 - Real.exp (-s))) =
          Real.exp (-(x * s)) * (s⁻¹ * (1 - Real.exp (-s))) := by ring
      _ ≤ Real.exp (-(x * s)) * 1 := mul_le_mul_of_nonneg_left hinv (Real.exp_nonneg _)
      _ = _ := by rw [mul_one, neg_mul]
  simpa [f, Real.log_div hx1.ne' hx.ne', smul_eq_mul] using
    Frullani.integral_Ioi_eq hfi hx hx1 hL hR hInt

/-- The difference of the Laplace terms associated with Binet's first formula.
Whittaker and Watson pages 248 to 251, sections 12.31 and 12.32.
Cancel the common denominator and use Frullani's integral. -/
theorem binetLaplace_sub (x : ℝ) (hx : 0 < x) :
    (∫ s in Ioi (0 : ℝ), Real.exp (-((x + 1) * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) -
      (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1))) =
      Real.log (x + 1) - Real.log x - 1 / (2 * (x + 1)) - 1 / (2 * x) := by
  have hx1 : 0 < x + 1 := by positivity
  have hd := integrable_binet_laplace_kernel (x + 1) hx1
  have he := integrable_binet_laplace_kernel x hx
  have hsplit (s : ℝ) (hs : 0 < s) :
      Real.exp (-((x + 1) * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) -
        Real.exp (-(x * s)) * (1 / 2 - 1 / s + 1 / (Real.exp s - 1)) =
      s⁻¹ * (Real.exp (-(x * s)) - Real.exp (-((x + 1) * s))) -
        (Real.exp (-((x + 1) * s)) / 2 + Real.exp (-(x * s)) / 2) := by
    have hel : -((x + 1) * s) = -(x * s) + -s := by ring
    have hinv : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hE : 0 < Real.exp s - 1 := by linarith [Real.add_one_le_exp s]
    field_simp [hs.ne', hE.ne']
    rw [hel, Real.exp_add]
    linear_combination 2 * s * Real.exp (-(x * s)) * hinv
  have hsingle {y : ℝ} (hy : 0 < y) :
      IntegrableOn (fun s : ℝ ↦ Real.exp (-(y * s)) / 2) (Ioi 0) := by
    simpa [IntegrableOn, div_eq_mul_inv, ← neg_mul] using
      (integrableOn_exp_mul_Ioi (a := -y) (neg_neg_of_pos hy) 0).mul_const (2 : ℝ)⁻¹
  have hfirst : IntegrableOn (fun s : ℝ ↦
      s⁻¹ * (Real.exp (-(x * s)) - Real.exp (-((x + 1) * s)))) (Ioi 0) := by
    apply ((hd.sub he).add ((hsingle hx1).add (hsingle hx))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    dsimp
    rw [hsplit s hs]
    ring
  rw [← integral_sub hd he]
  calc
    _ = ∫ s in Ioi (0 : ℝ), s⁻¹ * (Real.exp (-(x * s)) - Real.exp (-((x + 1) * s))) -
        (Real.exp (-((x + 1) * s)) / 2 + Real.exp (-(x * s)) / 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact hsplit
    _ = _ := by
      have hsub := integral_sub hfirst ((hsingle hx1).add (hsingle hx))
      have hadd := integral_add (hsingle hx1) (hsingle hx)
      dsimp at hsub hadd
      rw [hsub, frullani_exp_one x hx, hadd]
      have halved {y : ℝ} (hy : 0 < y) :
          (∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) / 2) = 1 / (2 * y) := by
        simp_rw [div_eq_mul_inv, ← neg_mul, integral_mul_const]
        rw [integral_exp_mul_Ioi (a := -y) (neg_neg_of_pos hy)]
        simp
      rw [halved hx1, halved hx]
      ring

end LeanLab.HelfgottMajor.Task733
