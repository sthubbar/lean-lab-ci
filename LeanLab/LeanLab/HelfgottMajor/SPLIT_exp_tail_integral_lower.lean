import LeanLab.HelfgottMajor.Prep1121TailRepair

namespace LeanLab.HelfgottMajor.Decomp269c

open Real MeasureTheory Prep1121TailRepair

/-- A unit interval of the density integral of P0014 display 4.35 on page 41
already contributes a tenth of the exponential weight times the initial logarithm. -/
theorem exp_tail_integral_lower (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    0.1 * exp (-0.1598 * T) * log ((q : ℝ) * T / (2 * π)) ≤
      TailIntegral123.expTailIntegral q T := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hqt : (0 : ℝ) < (q : ℝ) * T / (2 * π) := by
    have hq0 : (0 : ℝ) < q := by linarith
    positivity
  let L := log ((q : ℝ) * T / (2 * π))
  have hL : 0 ≤ L := by
    apply log_nonneg
    rw [le_div_iff₀ (by positivity), one_mul]
    have H : T ≤ (q : ℝ) * T := by
      simpa using mul_le_mul_of_nonneg_right hq hT0.le
    linarith [pi_lt_four]
  have hpi : (1 / 8 : ℝ) ≤ 1 / (2 * π) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [pi_lt_four])
  have hρ {t : ℝ} (ht : T ≤ t) : L / 8 ≤ TailIntegral123.countDensity q t := by
    have ht0 : 0 < t := hT0.trans_le ht
    have hlog : L ≤ log ((q : ℝ) * t / (2 * π)) := by
      apply log_le_log hqt
      gcongr
    have H := mul_le_mul hpi hlog hL (by positivity)
    unfold TailIntegral123.countDensity
    rw [div_eq_inv_mul]
    linarith [show 0 ≤ (1 : ℝ) / (4 * t) by positivity]
  let f : ℝ → ℝ := fun t => exp (-0.1598 * t) * TailIntegral123.countDensity q t
  have hI : IntegrableOn f (Set.Ioi T) := by
    have hi := (integrable_env_mul 0 hT1 _ (continuousOn_countDensity q hT1)
      (fun t ht => countDensity_bound q (hT1.trans ht))).1
    simpa [tailEnv, f] using hi
  let K := 0.1 * exp (-0.1598 * T) * L
  have hsub : Set.Ioc T (T + 1) ⊆ Set.Ioi T := fun _ ht => ht.1
  have hI' : IntegrableOn f (Set.Ioc T (T + 1)) := hI.mono_set hsub
  have hc : IntegrableOn (fun _ : ℝ => K) (Set.Ioc T (T + 1)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  calc
    K = ∫ _ in Set.Ioc T (T + 1), K := by
      simp [Real.volume_real_Ioc_of_le (show T ≤ T + 1 by linarith)]
    _ ≤ ∫ t in Set.Ioc T (T + 1), f t := by
      refine setIntegral_mono_on hc hI' measurableSet_Ioc ?_
      intro t ht
      have h₁ : 0.8402 * exp (-0.1598 * T) ≤ exp (-0.1598 * t) := by
        calc
          _ ≤ exp (-0.1598) * exp (-0.1598 * T) :=
            mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (-0.1598 : ℝ)])
              (exp_nonneg _)
          _ = exp (-0.1598 * (T + 1)) := by rw [← exp_add]; congr 2; ring
          _ ≤ _ := exp_le_exp.mpr (by linarith [ht.2])
      have h₂ := hρ ht.1.le
      have hh := mul_le_mul h₁ h₂ (by positivity : 0 ≤ L / 8) (exp_nonneg _)
      have hLexp := mul_nonneg (exp_nonneg (-0.1598 * T)) hL
      dsimp [K, f]
      nlinarith only [hh, hLexp]
    _ ≤ TailIntegral123.expTailIntegral q T := by
      apply setIntegral_mono_set hI ?_ (ae_of_all _ hsub)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg (exp_nonneg _) ((by positivity : 0 ≤ L / 8).trans (hρ ht.le))

end LeanLab.HelfgottMajor.Decomp269c
