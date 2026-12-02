import LeanLab.HelfgottMajor.SPLIT_exp_tail_integral_lower
import LeanLab.HelfgottMajor.S11TailSplit

/-! Zero shift in the small side allowance of the Mellin tail.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Real MeasureTheory S11TailSplit Prep1121TailRepair

/-- At heights at least one hundred the zero shift small envelope uses at most
one hundredth of the exponential branch of the tail. -/
theorem small_zero_shift_pointwise {t : ℝ} (ht : 100 ≤ t) :
    smallEnv 0 t ≤ 0.01 * exp (-0.1598 * t) := by
  have ht0 : 0 ≤ t := by linarith
  have hs : sqrt t ≤ exp (t/2) := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (exp_nonneg _)).mp
    rw [sq_sqrt ht0,pow_two,← exp_add,show t/2+t/2=t by ring]
    linarith [add_one_le_exp t]
  have h6 : 50 ≤ exp (6:ℝ) := by
    rw [show (6:ℝ) = 6*(1:ℝ) by norm_num,show (6:ℝ) = (6:ℕ) by norm_num,exp_nat_mul]
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [exp_one_gt_d9] : (2:ℝ) ≤ exp 1) 6
    norm_num at h ⊢
    linarith
  have hneg : exp (-6:ℝ) ≤ 0.02 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    norm_num
    exact h6
  have hrate : π/2+t/2+ (-(π/4)*t) ≤ -6+(-0.1598*t) := by
    nlinarith [pi_lt_four, mul_nonneg (sub_nonneg.mpr pi_gt_three.le) ht0]
  unfold smallEnv
  simp only [abs_zero,mul_zero,zero_div,add_zero,mul_one]
  calc
    _ ≤ exp (π/2) * exp (t/2) / 2 * exp (-(π/4)*t) := by gcongr
    _ = exp (π/2+t/2+ (-(π/4)*t))/2 := by rw [exp_add,exp_add]; ring
    _ ≤ exp (-6+(-0.1598*t))/2 := by gcongr
    _ ≤ _ := by rw [exp_add]; nlinarith [mul_le_mul_of_nonneg_right hneg (exp_nonneg (-0.1598*t))]

/-- The boundary count error is at most six times the positive logarithm in
the density integral lower bound from display 4.35. -/
theorem zero_shift_count_error_bound (q : ℕ) [NeZero q] {T : ℝ} (hT : 100 ≤ T) :
    0 ≤ ZeroCount1623.bookError q T ∧
      ZeroCount1623.bookError q T ≤ 6 * log ((q:ℝ)*T/(2*π)) := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hT0 : 0 < T := by linarith
  have hqT : T ≤ (q:ℝ)*T := by simpa using mul_le_mul_of_nonneg_right hq hT0.le
  have hpos : 0 < (q:ℝ)*T := hT0.trans_le hqT
  have hlog : 1 ≤ log ((q:ℝ)*T/(2*π)) := by
    apply (le_log_iff_exp_le (by positivity)).2
    rw [le_div_iff₀ (by positivity)]
    calc exp 1 * (2*π) ≤ 3*8 := by gcongr <;> linarith [exp_one_lt_three,pi_lt_four]
         _ ≤ _ := by linarith
  have hb := log_le_sub_one_of_pos (by positivity : 0 < 2*π)
  have he := log_div hpos.ne' (by positivity : 2*π ≠ 0)
  unfold ZeroCount1623.bookError
  constructor
  · have hh := log_nonneg (by linarith : 1 ≤ (q:ℝ)*T)
    linarith
  · linarith [pi_lt_four]

/-- At zero shift the small side allowance fits into the exponential integral
with coefficient 4.226. This supplies the zero shift case of the book route. -/
theorem small_bound_zero_shift_proved (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    smallBound q 0 T ≤ 4.226 * TailIntegral123.expTailIntegral q T := by
  have hT1 : 1 ≤ T := by linarith
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hcd (t : ℝ) (ht : T < t) : 0 ≤ TailIntegral123.countDensity q t := by
    have ht0 : 0 < t := by linarith
    have hqt : t ≤ (q:ℝ)*t := by simpa using mul_le_mul_of_nonneg_right hq ht0.le
    have hlog : 0 ≤ log ((q:ℝ)*t/(2*π)) := by
      apply log_nonneg
      rw [le_div_iff₀ (by positivity),one_mul]
      linarith [pi_lt_four]
    unfold TailIntegral123.countDensity
    positivity
  have hi : IntegrableOn (fun t => exp (-0.1598*t)*TailIntegral123.countDensity q t) (Set.Ioi T) := by
    have h := (integrable_env_mul 0 hT1 _ (continuousOn_countDensity q hT1)
      (fun t ht => countDensity_bound q (hT1.trans ht))).1
    simpa [tailEnv] using h
  have hmass : (∫ t in Set.Ioi T, smallEnv 0 t * TailIntegral123.countDensity q t) ≤
      0.01 * TailIntegral123.expTailIntegral q T := by
    unfold TailIntegral123.expTailIntegral
    rw [← integral_const_mul]
    apply setIntegral_mono_of_nonneg _ _ (hi.const_mul 0.01)
    · intro t ht
      exact mul_nonneg (smallEnv_nonneg _ (by linarith [Set.mem_Ioi.mp ht])) (hcd t ht)
    · intro t ht
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (small_zero_shift_pointwise (hT.trans (Set.mem_Ioi.mp ht).le)) (hcd t ht)
  have herr := zero_shift_count_error_bound q hT
  have hen := small_zero_shift_pointwise hT
  have hl := Decomp269c.exp_tail_integral_lower q T hT
  have hbd := mul_le_mul hen herr.2 herr.1 (by positivity)
  have hlog : 0 ≤ log ((q:ℝ)*T/(2*π)) := by linarith [herr.1,herr.2]
  have hE : 0 ≤ TailIntegral123.expTailIntegral q T :=
    (mul_nonneg (mul_nonneg (by norm_num) (exp_nonneg _)) hlog).trans hl
  unfold smallBound
  nlinarith only [hmass,hbd,hl,hE]

end LeanLab.HelfgottMajor
