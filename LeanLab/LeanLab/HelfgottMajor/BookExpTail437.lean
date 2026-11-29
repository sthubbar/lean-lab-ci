import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
The same sign exponential tail in Helfgott Part IV page 437.
The two displays use the same decay rate. The logarithmic display requires a positive denominator.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookExpTail437
open Real MeasureTheory Set

/-- Display 16.33 holds for every positive cutoff. -/
theorem inverse_height_tail {T : ℝ} (hT : 0 < T) :
    (∫ t : ℝ in Ioi T, exp (-(π / 4) * t) / t) ≤ exp (-(π / 4) * T) / (π / 4 * T) := by
  have hrate : -(π / 4) < 0 := neg_lt_zero.mpr (by positivity)
  have hmajor := (integrableOn_exp_mul_Ioi hrate T).div_const T
  have hpt (t : ℝ) (ht : t ∈ Ioi T) : exp (-(π / 4) * t) / t ≤ exp (-(π / 4) * t) / T :=
    div_le_div_of_nonneg_left (exp_pos _).le hT ht.le
  have hint : IntegrableOn (fun t : ℝ => exp (-(π / 4) * t) / t) (Ioi T) := by
    refine hmajor.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (exp_pos _).le (hT.trans ht).le)]
    exact hpt t ht
  calc
    _ ≤ ∫ t : ℝ in Ioi T, exp (-(π / 4) * t) / T :=
      setIntegral_mono_on hint hmajor measurableSet_Ioi hpt
    _ = _ := by
      rw [integral_div, integral_exp_mul_Ioi hrate, neg_div, div_neg, neg_neg, div_div]

/-- Display 16.32 under the cutoff required by the positive denominator. -/
theorem log_height_tail {q : ℕ} (hq : 0 < q) {T : ℝ}
    (hT : max (2 * π * exp 1 / q) (4 / π) < T) :
    (∫ t : ℝ in Ioi T, exp (-(π / 4) * t) * log ((q : ℝ) * t / (2 * π))) ≤
      exp (-(π / 4) * T) * log ((q : ℝ) * T / (2 * π)) / (π / 4 - 1 / T) := by
  let L : ℝ := log ((q : ℝ) * T / (2 * π))
  let r : ℝ := 1 / T - π / 4
  have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hsize, hpos⟩ := max_lt_iff.mp hT
  have hT₀ : 0 < T := (by positivity : 0 < 4 / π).trans hpos
  have hr : r < 0 := by
    dsimp only [r]
    apply sub_neg.mpr
    rw [div_lt_iff₀ hT₀]
    have := (div_lt_iff₀ pi_pos).mp hpos
    nlinarith only [this]
  have hL : 1 ≤ L := by
    rw [← log_exp 1]
    apply log_le_log (exp_pos 1)
    apply (le_div_iff₀ (by positivity)).mpr
    have hmul := (div_lt_iff₀ hq₀).mp hsize
    nlinarith only [hmul]
  let f (t : ℝ) := exp (-(π / 4) * t) * log ((q : ℝ) * t / (2 * π))
  let g (t : ℝ) := (L * exp (-1)) * exp (r * t)
  have hpt (t : ℝ) (ht : t ∈ Ioi T) : 0 ≤ f t ∧ f t ≤ g t := by
    have ht₀ : 0 < t := hT₀.trans ht
    have hv : 0 ≤ t / T - 1 := sub_nonneg.mpr ((le_div_iff₀ hT₀).mpr (by simpa using ht.le))
    have hlog_eq : log ((q : ℝ) * t / (2 * π)) = L + log (t / T) := by
      dsimp only [L]
      rw [← log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have hlog₀ : 0 ≤ log ((q : ℝ) * t / (2 * π)) := by
      rw [hlog_eq]
      exact add_nonneg (by linarith) (log_nonneg (by linarith only [hv]))
    have hlog_le : log ((q : ℝ) * t / (2 * π)) ≤ L * exp (t / T - 1) := by
      calc
        _ ≤ L + (t / T - 1) := by rw [hlog_eq]; linarith [log_le_sub_one_of_pos (div_pos ht₀ hT₀)]
        _ ≤ L * ((t / T - 1) + 1) := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) hv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith)
    refine ⟨mul_nonneg (exp_pos _).le hlog₀, (mul_le_mul_of_nonneg_left hlog_le (exp_pos _).le).trans_eq ?_⟩
    dsimp only [g, r]
    rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
    congr 1
    ring_nf
  have hg : IntegrableOn g (Ioi T) := (integrableOn_exp_mul_Ioi hr T).const_mul _
  have hf : IntegrableOn f (Ioi T) := by
    refine hg.mono' (Measurable.aestronglyMeasurable (by dsimp only [f]; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt t ht).1]
    exact (hpt t ht).2
  change (∫ t in Ioi T, f t) ≤ exp (-(π / 4) * T) * L / (π / 4 - 1 / T)
  calc
    _ ≤ ∫ t in Ioi T, g t := setIntegral_mono_on hf hg measurableSet_Ioi (fun t ht => (hpt t ht).2)
    _ = _ := by
      dsimp only [g]
      rw [integral_const_mul, integral_exp_mul_Ioi hr, neg_div, ← div_neg, ← mul_div_assoc]
      have hrate : -r = π / 4 - 1 / T := by dsimp only [r]; ring
      have harg : -1 + r * T = -(π / 4) * T := by
        dsimp only [r]
        rw [sub_mul, one_div_mul_cancel hT₀.ne']
        ring
      rw [hrate, mul_assoc, ← exp_add, harg, mul_comm L]

/-- At modulus 100 and cutoff one the printed hypothesis of Lemma 16.13 holds and the logarithmic
bound in display 16.32 fails. -/
theorem log_height_tail_printed_counterexample :
    max (2 * π * exp 1 / 100) (π / 4) < (1 : ℝ) ∧
      exp (-(π / 4) * 1) * log (100 * 1 / (2 * π)) / (π / 4 - 1 / 1) <
        ∫ t : ℝ in Ioi 1, exp (-(π / 4) * t) * log (100 * t / (2 * π)) := by
  have hπ : π < 4 := by linarith [pi_lt_d4]
  have hE : exp 1 < 3 := exp_one_lt_three
  constructor
  · apply max_lt_iff.mpr
    constructor
    · rw [div_lt_iff₀ (by norm_num)]
      nlinarith [mul_pos (sub_pos.mpr hπ) (exp_pos (1 : ℝ)), mul_pos pi_pos (sub_pos.mpr hE)]
    · linarith
  · have hlog (t : ℝ) (ht : 1 ≤ t) : 0 < log (100 * t / (2 * π)) := by
      apply log_pos
      apply (lt_div_iff₀ (by positivity)).mpr
      linarith
    have hbound : exp (-(π / 4) * 1) * log (100 * 1 / (2 * π)) /
        (π / 4 - 1 / 1) < 0 :=
      div_neg_of_pos_of_neg (mul_pos (exp_pos _) (hlog 1 le_rfl)) (by linarith)
    exact hbound.trans_le (setIntegral_nonneg measurableSet_Ioi fun t ht =>
      mul_nonneg (exp_pos _).le (hlog t ht.le).le)

end LeanLab.HelfgottMajor.BookExpTail437
