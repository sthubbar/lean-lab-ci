import LeanLab.HelfgottMajor.BookP1617
import LeanLab.HelfgottMajor.ZeroCount1623
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A decreasing weight for the source question on pages 431 and 432.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Real Set MeasureTheory ZeroCount1623
open scoped Topology

/-- Reciprocal integer powers on the half line above one are integrable and have an exact integral. -/
theorem reciprocal_power_tail {k : ℕ} (hk : 2 ≤ k) :
    IntegrableOn (fun t : ℝ => 1/t^k) (Ioi 1) ∧
    (∫ t in Ioi (1:ℝ), 1/t^k) = 1/((k:ℝ)-1) := by
  have hr : -(k:ℝ) < -1 := by exact_mod_cast (show (1:ℤ) < (k:ℤ) by omega) |> neg_lt_neg
  have he (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : x^(-(k:ℝ)) = 1/x^k := by
    rw [Real.rpow_neg (by change 1<x at hx; linarith), Real.rpow_natCast,one_div]
  constructor
  · exact (integrableOn_Ioi_rpow_of_lt hr zero_lt_one).congr_fun he measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_Ioi_rpow_of_lt hr zero_lt_one]
    simp only [Real.one_rpow]
    rw [show -(k:ℝ)+1 = -((k:ℝ)-1) by ring]
    field_simp <;> ring

/-- At modulus one and lower height one the fourth reciprocal power gives a
strict failure of the decreasing weight error for every nonnegative zero sum. -/
theorem decreasing_fourth_power_exceeds_printed_error {S : ℝ} (hS : 0 ≤ S) :
    0.15 * (∫ t in Ioi (1:ℝ), (1/t^4)/t) <
      |S - (∫ t in Ioi (1:ℝ), (1/t^4)*Real.log (t/(2*Real.pi))) / (2*Real.pi)| := by
  obtain ⟨hi3,h3⟩ := reciprocal_power_tail (k := 3) (by decide)
  obtain ⟨hi4,h4⟩ := reciprocal_power_tail (k := 4) (by decide)
  obtain ⟨_,h5⟩ := reciprocal_power_tail (k := 5) (by decide)
  norm_num only [Nat.cast_ofNat, show (3:ℝ)-1=2 by norm_num, show (4:ℝ)-1=3 by norm_num, show (5:ℝ)-1=4 by norm_num] at h3 h4 h5
  have hlog : IntegrableOn (fun t : ℝ => (1/t^4)*log t) (Ioi 1) := by
    apply hi3.mono'
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      change 1<t at ht
      have : t ≠ 0 := by linarith
      fun_prop (disch := positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 1<t at ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (log_nonneg ht.le))]
      calc _ ≤ (1/t^4)*t := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos ht0]) (by positivity)
           _ = _ := by field_simp <;> ring
  have hupper : (∫ t in Ioi (1:ℝ), (1/t^4)*log t) ≤ 1/2-1/3 := by
    rw [← h3,← h4,← integral_sub hi3 hi4]
    apply integral_mono_ae hlog (hi3.sub hi4)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1<t at ht
    have ht0 : 0 < t := by linarith
    change (1/t^4)*log t ≤ 1/t^3 - 1/t^4
    calc _ ≤ (1/t^4)*(t-1) := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos ht0) (by positivity)
         _ = _ := by field_simp <;> ring
  have hm : (∫ t in Ioi (1:ℝ), (1/t^4)*log (t/(2*π))) =
      (∫ t in Ioi (1:ℝ), (1/t^4)*log t) - (1/3)*log (2*π) := by
    rw [← h4, ← integral_mul_const, ← integral_sub hlog (hi4.mul_const _)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 1<t at ht
    change (1/t^4)*log (t/(2*π)) = (1/t^4)*log t-(1/t^4)*log (2*π)
    rw [log_div (by linarith : t≠0) (by positivity : (2*π:ℝ)≠0)]
    ring
  have herr : (∫ t in Ioi (1:ℝ), (1/t^4)/t) = 1/4 := by
    rw [← h5]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    ring
  rw [hm,herr]
  apply lt_of_lt_of_le _ (le_abs_self _)
  have hp : 0 < 2*π := by positivity
  have hl : 1.8 < log (2*π) := by
    rw [log_mul (by norm_num) pi_pos.ne']
    linarith [BookP1617.log_pi_gt, Real.log_two_gt_d9]
  have hdiv : ((∫ t in Ioi (1:ℝ), (1/t^4)*log t) - (1/3)*log (2*π)) / (2*π) < -0.0375 := by
    apply (div_lt_iff₀ hp).mpr
    linarith [Real.pi_lt_four]
  linarith

/-- The fourth reciprocal power is strictly decreasing above one and satisfies both
integrability assumptions of the book lemma. -/
theorem decreasing_fourth_power_admissible :
    StrictAntiOn (fun t : ℝ => 1/t^4) (Ici 1) ∧
    ContDiffOn ℝ 1 (fun t : ℝ => 1/t^4) (Ici 1) ∧
    IntegrableOn (fun t : ℝ => (1/t^4)*log t) (Ioi 1) ∧
    IntegrableOn (fun t : ℝ => deriv (fun u : ℝ => 1/u^4) t*t*log t) (Ioi 1) := by
  have hlog : IntegrableOn (fun t : ℝ => (1/t^4)*log t) (Ioi 1) := by
    apply (reciprocal_power_tail (k := 3) (by decide)).1.mono'
    · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      intro t ht
      change 1 < t at ht
      have ht0 : 0 < t := by linarith
      fun_prop (disch := positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      change 1<t at ht
      have ht0 : 0 < t := by linarith
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (log_nonneg ht.le))]
      calc _ ≤ (1/t^4)*t := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos ht0]) (by positivity)
           _ = _ := by field_simp <;> ring
  refine ⟨?_,?_,hlog,?_⟩
  · intro x hx y hy hxy
    change 1 ≤ x at hx
    exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_left₀ hxy (by linarith) (by decide))
  · intro t ht
    change 1 ≤ t at ht
    have : 0 < t := by linarith
    fun_prop (disch := positivity)
  · apply IntegrableOn.congr_fun (f := fun t : ℝ => -4*((1/t^4)*log t)) (hlog.const_mul (-4:ℝ)) _ measurableSet_Ioi
    intro t ht
    change 1<t at ht
    have hne : t ≠ 0 := by linarith
    have hd := (hasDerivAt_const t (1:ℝ)).div ((hasDerivAt_id t).pow 4) (pow_ne_zero 4 hne)
    change -4*((1/t^4)*log t) = deriv (fun u : ℝ => 1/u^4) t*t*log t
    have hd' : HasDerivAt (fun u : ℝ => 1/u^4) _ t := hd
    rw [hd'.deriv]
    dsimp
    field_simp <;> ring

/-- The principal character at modulus one gives a nonnegative sum for the
admissible decreasing weight. The signed mean misses it by more than the printed error. -/
theorem decreasing_fourth_power_zeta_zero_sum :
    let χ : DirichletCharacter ℂ 1 := 1
    let Z := {ρ : ℂ // χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 1 < ρ.im}
    χ.IsPrimitive ∧ 0.15 * (∫ t in Ioi (1:ℝ), (1/t^4)/t) <
      |(∑' ρ : Z, (mult χ ρ.val : ℝ) * (1/ρ.val.im^4)) -
        (∫ t in Ioi (1:ℝ), (1/t^4)*Real.log (t/(2*Real.pi))) / (2*Real.pi)| := by
  refine ⟨DirichletCharacter.isPrimitive_one_level_one, decreasing_fourth_power_exceeds_printed_error ?_⟩
  exact tsum_nonneg (fun z => mul_nonneg (Nat.cast_nonneg _) (by positivity))

end LeanLab.HelfgottMajor
