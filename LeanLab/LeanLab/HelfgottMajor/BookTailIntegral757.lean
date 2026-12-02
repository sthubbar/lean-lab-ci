import LeanLab.HelfgottMajor.BookTailRates757

/-!
The integral comparison in Helfgott Part IV pages 437 to 439 with the corrected rates.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookTail757
open Real Set MeasureTheory
open S16LargeSide S16LargeNumeric

/-- The exponential tangent comparison gives the stated integral bound with the corrected rates. -/
theorem book_env_integral_of_tangent : type_of% @S16LargeNumeric.bookEnv_integral_le := by
  intro q inst δ T hδ hT
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hTδ : 4 * π ^ 2 * |δ| ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have hd0 : 0 < |δ| := abs_pos.mpr hδ
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  let d := 2 * π * |δ|
  let p := (π * δ) ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hdsq : d ^ 2 = (2 * π * δ) ^ 2 := by
    dsimp only [d]
    rw [mul_pow, mul_pow (2 * π) δ, sq_abs]
  let G (t : ℝ) := BookE.E (t / p) * t
  let w := arccos (1 / BookE.ups (T / p)) / 2
  let a := if T < d ^ 2 then 1 / (2 * T) else 0
  let L := log ((q : ℝ) * T / (2 * π))
  let b := 1 / (T * L)
  have hL : 0 < L := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity), one_mul]
    have hqt : T ≤ (q : ℝ) * T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
    linarith [Real.pi_lt_four]
  have hInv : rateInv δ T = w - a := by
    dsimp only [rateInv, w, a, p]
    rw [hdsq]
  have hMain : rateMain q δ T = (w - a) - b := by
    unfold rateMain
    rw [hInv]
  obtain ⟨hRateMain, hRateInv⟩ := book_tail_rates_pos q δ T hδ hT
  have hG (t : ℝ) (ht : T ≤ t) : w * (t - T) ≤ G t - G T := by
    have hs := S16EnvLow.rE_tangent (div_pos hT0 hp) (div_le_div_of_nonneg_right ht hp.le)
    change w * (t / p - T / p) ≤ t / p * BookE.E (t / p) - T / p * BookE.E (T / p) at hs
    have hs' := mul_le_mul_of_nonneg_right hs hp.le
    rw [show w * (t / p - T / p) * p = w * (t - T) by field_simp,
      sub_mul, show t / p * BookE.E (t / p) * p = G t by dsimp [G]; field_simp,
      show T / p * BookE.E (T / p) * p = G T by dsimp [G]; field_simp] at hs'
    exact hs'
  have hframe (t : ℝ) (ht : T ≤ t) :
      min 1 (√t / d) ≤ min 1 (√T / d) * exp (a * (t - T)) := by
    by_cases hcase : T < d ^ 2
    · have hmin : min 1 (√T / d) = √T / d :=
        min_eq_right ((div_le_one hd).2 (Real.sqrt_le_iff.2 ⟨hd.le, hcase.le⟩))
      have harg : t / T ≤ exp ((t - T) / T) := by
        have h := Real.add_one_le_exp ((t - T) / T)
        have he : (t - T) / T + 1 = t / T := by field_simp; ring
        rwa [he] at h
      have hs : √t ≤ √T * exp (1 / (2 * T) * (t - T)) := by
        rw [show 1 / (2 * T) * (t - T) = ((t - T) / T) / 2 by ring, exp_half,
          ← Real.sqrt_mul hT0.le]
        apply sqrt_le_sqrt
        calc
          t = T * (t / T) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left harg hT0.le
      rw [hmin, show a = 1 / (2 * T) by simp [a, hcase]]
      calc
        _ ≤ √t / d := min_le_right _ _
        _ ≤ (√T * exp (1 / (2 * T) * (t - T))) / d := div_le_div_of_nonneg_right hs hd.le
        _ = _ := by ring
    · have hmin : min 1 (√T / d) = 1 := by
        apply min_eq_left
        rw [le_div_iff₀ hd, one_mul]
        exact Real.le_sqrt_of_sq_le (le_of_not_gt hcase)
      simp [hmin, a, hcase]
  have henv (t : ℝ) (ht : T ≤ t) :
      bookEnv δ t ≤ bookEnv δ T * exp (-rateInv δ T * (t - T)) := by
    have ht0 := hT0.trans_le ht
    have hcoef : 1 + 5.6 / t ≤ 1 + 5.6 / T :=
      add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5.6) hT0 ht) 1
    have hexp : exp (-G t) ≤ exp (-G T - w * (t - T)) :=
      Real.exp_le_exp.2 (by linarith [hG t ht])
    have hA : 0 ≤ min 1 (√t / d) := le_min zero_le_one (by positivity)
    have hB : 0 ≤ min 1 (√T / d) := le_min zero_le_one (by positivity)
    rw [hInv]
    unfold bookEnv
    simp only [neg_mul]
    change (1 + 5.6 / t) * (√(2 * π) * min 1 (√t / d)) * exp (-G t) ≤
      (1 + 5.6 / T) * (√(2 * π) * min 1 (√T / d)) * exp (-G T) *
        exp (-((w - a) * (t - T)))
    calc
      _ ≤ (1 + 5.6 / T) * (√(2 * π) * (min 1 (√T / d) * exp (a * (t - T)))) *
          exp (-G T - w * (t - T)) := by
        exact mul_le_mul
          (mul_le_mul hcoef (mul_le_mul_of_nonneg_left (hframe t ht) (sqrt_nonneg _))
            (by positivity) (by positivity)) hexp (exp_pos _).le (by positivity)
      _ = _ := by
        rw [show -((w - a) * (t - T)) = a * (t - T) + -(w * (t - T)) by ring,
          exp_add, sub_eq_add_neg (-G T), exp_add]
        ring
  have hlog (t : ℝ) (ht : T ≤ t) :
      log ((q : ℝ) * t / (2 * π)) ≤ L * exp (b * (t - T)) := by
    have ht0 := hT0.trans_le ht
    have hdiff := log_le_sub_one_of_pos (div_pos ht0 hT0)
    have he : (q : ℝ) * t / (2 * π) = ((q : ℝ) * T / (2 * π)) * (t / T) := by
      field_simp
    have hlogeq : log ((q : ℝ) * t / (2 * π)) = L + log (t / T) := by
      have hq0 : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      rw [he, Real.log_mul (div_ne_zero (mul_ne_zero hq0.ne' hT0.ne') (by positivity))
        (div_ne_zero ht0.ne' hT0.ne')]
    have hlin : L * (b * (t - T) + 1) = L + (t / T - 1) := by
      have hLne : L ≠ 0 := ne_of_gt hL
      dsimp only [b]
      field_simp [hLne, hT0.ne']; ring
    calc
      _ ≤ L + (t / T - 1) := by rw [hlogeq]; linarith
      _ = L * (b * (t - T) + 1) := hlin.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) hL.le
  have hTfirst : 4 * π * |δ| ≤ T := by
    have h' : 4 * π ≤ 4 * π ^ 2 := by nlinarith [Real.pi_gt_three, sq_nonneg (π - 3)]
    exact (mul_le_mul_of_nonneg_right h' hd0.le).trans hTδ
  have hi := S16EnvProof.bookEnv_integrable_S16 q δ T hδ (max_le hTfirst (by linarith : (40 : ℝ) ≤ T))
  let C := bookEnv δ T * (L / (2 * π))
  let D := bookEnv δ T * (1 / (4 * T))
  have hmajor (t : ℝ) (ht : t ∈ Ioi T) :
      bookEnv δ t * TailIntegral123.countDensity q t ≤
        C * exp (-rateMain q δ T * (t - T)) + D * exp (-rateInv δ T * (t - T)) := by
    have ht' : T ≤ t := le_of_lt ht
    have ht0 := hT0.trans_le ht'
    have hlog0 : 0 ≤ log ((q : ℝ) * t / (2 * π)) := by
      have hle : (q : ℝ) * T / (2 * π) ≤ (q : ℝ) * t / (2 * π) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht' (by positivity)) (by positivity)
      exact hL.le.trans (Real.log_le_log (by positivity) hle)
    have hj : 1 / (4 * t) ≤ 1 / (4 * T) := one_div_le_one_div_of_le (by positivity) (by linarith)
    unfold TailIntegral123.countDensity
    rw [mul_add]
    apply add_le_add
    · calc
        _ ≤ (bookEnv δ T * exp (-rateInv δ T * (t - T))) *
            (1 / (2 * π) * (L * exp (b * (t - T)))) := by
          apply mul_le_mul (henv t ht')
          · exact mul_le_mul_of_nonneg_left (hlog t ht') (by positivity)
          · positivity
          · exact mul_nonneg (S16LargeCount.bookEnv_nonneg δ hT0) (exp_pos _).le
        _ = _ := by
          simp only [C, hMain, hInv]
          rw [show -((w - a) - b) * (t - T) = -(w - a) * (t - T) + b * (t - T) by ring, exp_add]
          ring
    · calc
        _ ≤ (bookEnv δ T * exp (-rateInv δ T * (t - T))) * (1 / (4 * T)) :=
          mul_le_mul (henv t ht') hj (by positivity)
            (mul_nonneg (S16LargeCount.bookEnv_nonneg δ hT0) (exp_pos _).le)
        _ = _ := by dsimp [D]; ring
  have hshift (K R : ℝ) (hR : 0 < R) :
      IntegrableOn (fun t => K * exp (-R * (t - T))) (Ioi T) ∧
        (∫ t in Ioi T, K * exp (-R * (t - T))) = K / R := by
    have he : (fun t => K * exp (-R * (t - T))) =
        (fun t => (K * exp (R * T)) * exp (-R * t)) := by
      funext t
      rw [show -R * (t - T) = R * T + -R * t by ring, exp_add, mul_assoc]
    rw [he]
    refine ⟨(integrableOn_exp_mul_Ioi (neg_neg_of_pos hR) T).const_mul _, ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hR), neg_div_neg_eq, ← mul_div_assoc,
      mul_assoc, ← exp_add, show R * T + -R * T = 0 by ring, exp_zero, mul_one]
  obtain ⟨hiC, hc⟩ := hshift C (rateMain q δ T) hRateMain
  obtain ⟨hiD, hD⟩ := hshift D (rateInv δ T) hRateInv
  calc
    _ ≤ ∫ t in Ioi T, C * exp (-rateMain q δ T * (t - T)) +
        D * exp (-rateInv δ T * (t - T)) := setIntegral_mono_on hi (hiC.add hiD) measurableSet_Ioi hmajor
    _ = C / rateMain q δ T + D / rateInv δ T := by rw [integral_add hiC hiD, hc, hD]
    _ = _ := by dsimp [C, D, L]; ring

end LeanLab.HelfgottMajor.BookTail757
