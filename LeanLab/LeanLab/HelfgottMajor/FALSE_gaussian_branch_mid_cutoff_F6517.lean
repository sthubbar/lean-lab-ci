import LeanLab.HelfgottMajor.SPLIT_tail_mass_gaussian_branch_F6517
import LeanLab.HelfgottMajor.Tail733HighZero

/-!
Refutation of the LEAF `gaussian_branch_mid_cutoff_F6517`, conditional on the leaf's
own hypothesis `BookZeroCount`.  At modulus one, shift `1/1000` and cutoff `1`, the
density `countDensity 1 t` is negative near `t = 1` and the Gaussian concentrates the
integral there, so the Gaussian tail integral is strictly negative, while a Hardy
critical-line zero above 100 gives a strictly positive summand.
AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.F6517GaussianFalse

open Real Filter Topology MeasureTheory
open LeanLab.HelfgottMajor.MainTail123
open LeanLab.HelfgottMajor.TailIntegral123

/-- A zero of `L(·, χ)` inside the open strip has multiplicity at least one. -/
private theorem one_le_mult_m8q3z {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {ρ : ℂ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (h1 : ρ.re < 1) :
    1 ≤ ZeroCount1623.mult χ ρ := by
  have hne1 : ρ ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  have han : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) ({1}ᶜ : Set ℂ) := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_compl_singleton
    intro s hs
    exact (χ.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
  have h2mem : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hρmem : ρ ∈ ({1}ᶜ : Set ℂ) := by simpa using hne1
  have h2 : analyticOrderAt (DirichletCharacter.LFunction χ) (2 : ℂ) ≠ ⊤ := by
    have hz : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (s := 2)
        (Or.inr (by norm_num)) (by norm_num)
    have hzero : analyticOrderAt (DirichletCharacter.LFunction χ) (2 : ℂ) = 0 :=
      (han 2 h2mem).analyticOrderAt_eq_zero.mpr hz
    rw [hzero]; exact ENat.zero_ne_top
  have hρtop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected hpc h2mem hρmem h2
  have hρzero : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ 0 := by
    have ha := han ρ hρmem
    rw [ha.analyticOrderAt_ne_zero, hρ]
  have hcast : (ZeroCount1623.mult χ ρ : ℕ∞) =
      analyticOrderAt (DirichletCharacter.LFunction χ) ρ :=
    Nat.cast_analyticOrderNatAt hρtop
  have hge : (1 : ℕ∞) ≤ analyticOrderAt (DirichletCharacter.LFunction χ) ρ := by
    rcases eq_or_ne (analyticOrderAt (DirichletCharacter.LFunction χ) ρ) 0 with h | h
    · exact absurd h hρzero
    · exact Order.one_le_iff_ne_zero.mpr h
  have this : (1 : ℕ∞) ≤ (ZeroCount1623.mult χ ρ : ℕ∞) := by rw [hcast]; exact hge
  exact_mod_cast this

/-- On the interval `[1, 2]`, the density at modulus one is at most `-1/1000`. -/
private theorem countDensity_one_le_neg_m8q3z (t : ℝ) (h1 : 1 ≤ t) (h2 : t ≤ 2) :
    countDensity 1 t ≤ -(1 / 1000) := by
  have ht0 : 0 < t := by linarith
  have hpi_pos : 0 < π := Real.pi_pos
  have hlog2 : (0.69 : ℝ) ≤ log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_up : log 2 ≤ 0.7 := by
    have hbase : (2.71 : ℝ) ≤ Real.exp 1 := by
      linarith [Real.exp_one_gt_d9]
    have hexp_law : Real.exp (0.7 : ℝ) ^ 10 = Real.exp 1 ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      norm_num
    have hpow : (2 : ℝ) ^ 10 ≤ Real.exp (0.7 : ℝ) ^ 10 := by
      rw [hexp_law]
      have h1 : (2 : ℝ) ^ 10 ≤ (2.71 : ℝ) ^ 7 := by norm_num
      exact h1.trans (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.71) hbase 7)
    have hexp_ge : (2 : ℝ) ≤ Real.exp (0.7 : ℝ) := by
      by_contra hlt
      push_neg at hlt
      have hst : Real.exp (0.7 : ℝ) ^ 10 < (2 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num : 10 ≠ 0)
      linarith
    exact (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mpr hexp_ge
  have hlog3 : (1.09 : ℝ) ≤ log 3 := by
    have h32 : (2 / 5 : ℝ) ≤ log (3 / 2) := by
      have h := Real.le_log_one_add_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num)
      have heq : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
      rw [heq] at h
      norm_num at h ⊢
      exact h
    have h3 : log 3 = log 2 + log (3 / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)]
      norm_num
    have : (0.69 : ℝ) + 2 / 5 ≤ log 3 := by rw [h3]; linarith
    linarith
  have hlogpi : (1.13 : ℝ) ≤ log π := by
    have hpi3 : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
    have hlog3pi : log π = log 3 + log (π / 3) := by
      rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by positivity : (π / 3 : ℝ) ≠ 0)]
      congr 1
      ring
    have hpart : log (π / 3) ≥ 1 - 3 / π := by
      have hu : (0 : ℝ) < π / 3 := by positivity
      have h := Real.one_sub_inv_le_log_of_pos hu
      have hinv : (π / 3)⁻¹ = 3 / π := by field_simp
      rw [hinv] at h
      exact h
    have h3pi : 3 / π ≤ 0.955 := by
      rw [div_le_iff₀ hpi_pos]
      nlinarith [Real.pi_gt_d6]
    have hlog3' : (1.13 : ℝ) ≤ log 3 + log (π / 3) := by
      have : (0.045 : ℝ) ≤ log (π / 3) := by linarith
      linarith
    rw [hlog3pi]
    linarith
  have hL : (1.8 : ℝ) ≤ log (2 * π) := by
    have hmul : log (2 * π) = log 2 + log π :=
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (π : ℝ) ≠ 0)
    linarith
  have hlogt : log t ≤ log 2 + (t - 2) / 2 := by
    have hu : (0 : ℝ) < t / 2 := by positivity
    have hlu := Real.log_le_sub_one_of_pos hu
    have hmul : log t = log 2 + log (t / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (t / 2 : ℝ) ≠ 0)]
      congr 1
      ring
    linarith
  have hrect : 1 / (4 * t) ≤ (3 - t) / 8 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t) (by norm_num : (0 : ℝ) < 8)]
    have hprod : (t - 1) * (t - 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith [hprod]
  have hlogdiv : log (1 * t / (2 * π)) = log t - log (2 * π) := by
    rw [one_mul, Real.log_div ht0.ne' (by positivity : (2 * π) ≠ 0)]
  have hlogA : log (1 * t / (2 * π)) ≤ 0.7 + (t - 2) / 2 - 1.8 := by
    rw [hlogdiv]
    have hlt : log t ≤ 0.7 + (t - 2) / 2 := by linarith [hlogt, hlog2_up]
    linarith
  have hcoef_pos : (0 : ℝ) ≤ 1 / (2 * π) := by positivity
  have hstep1 : (1 / (2 * π)) * log (1 * t / (2 * π)) ≤
      (1 / (2 * π)) * (0.7 + (t - 2) / 2 - 1.8) :=
    mul_le_mul_of_nonneg_left hlogA hcoef_pos
  have hcoef_low : (10 / 63 : ℝ) ≤ (1 / (2 * π)) := by
    have h2pile : 2 * π ≤ 63 / 10 := by
      nlinarith [Real.pi_lt_d6, hpi_pos]
    have h := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * π) h2pile
    norm_num at h ⊢
    exact h
  have hcomb : (1 / (2 * π)) * (0.7 + (t - 2) / 2 - 1.8) + (3 - t) / 8 ≤
      (1 / (2 * π)) * (0.7 + (1 - 2 : ℝ) / 2 - 1.8) + (3 - 1 : ℝ) / 8 := by
    have hcoefneg : (1 / (2 * π)) * (1 / 2 : ℝ) - 1 / 8 ≤ 0 := by
      have hpi3 : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
      have hinv : (1 / (2 * π)) ≤ 1 / 6 := by
        have h : (1 : ℝ) / (2 * π) ≤ 1 / 6 :=
          one_div_le_one_div_of_le (a := 6) (by norm_num : (0 : ℝ) < 6)
            (by linarith [hpi3])
        exact h
      nlinarith
    have heq : (1 / (2 * π)) * (0.7 + (t - 2) / 2 - 1.8) + (3 - t) / 8 -
        ((1 / (2 * π)) * (0.7 + (1 - 2 : ℝ) / 2 - 1.8) + (3 - 1 : ℝ) / 8)
        = (t - 1) * ((1 / (2 * π)) * (1 / 2 : ℝ) - 1 / 8) := by ring
    have htm : 0 ≤ t - 1 := by linarith
    have hprod : (t - 1) * ((1 / (2 * π)) * (1 / 2 : ℝ) - 1 / 8) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos htm hcoefneg
    linarith
  have hfinal_val : (1 / (2 * π)) * (0.7 + (1 - 2 : ℝ) / 2 - 1.8) +
      (3 - 1 : ℝ) / 8 ≤ -(1 / 1000) := by
    have hc : (1 / (2 * π)) * (0.7 + (1 - 2 : ℝ) / 2 - 1.8) =
        -(1.6 : ℝ) * (1 / (2 * π)) := by ring
    have hneg : -(1.6 : ℝ) * (1 / (2 * π)) ≤ -(1.6 : ℝ) * (10 / 63) := by
      nlinarith [hcoef_low]
    rw [hc]
    norm_num at hneg ⊢
    linarith
  unfold countDensity
  calc (1 / (2 * π)) * log (1 * t / (2 * π)) + 1 / (4 * t)
      ≤ (1 / (2 * π)) * log (1 * t / (2 * π)) + (3 - t) / 8 := by linarith
    _ ≤ (1 / (2 * π)) * (0.7 + (t - 2) / 2 - 1.8) + (3 - t) / 8 := by linarith
    _ ≤ (1 / (2 * π)) * (0.7 + (1 - 2 : ℝ) / 2 - 1.8) + (3 - 1 : ℝ) / 8 := hcomb
    _ ≤ -(1 / 1000) := hfinal_val

/-- On `[2, ∞)`, the density at modulus one is at most `(7/24) t`. -/
private theorem countDensity_one_le_tail_m8q3z (t : ℝ) (ht : 2 ≤ t) :
    countDensity 1 t ≤ (7 / 24) * t := by
  have ht0 : 0 < t := by linarith
  have hlog_le : log (1 * t / (2 * π)) ≤ t := by
    have h1 : log (t / (2 * π)) ≤ log t := by
      rw [Real.log_div ht0.ne' (by positivity : (2 * π) ≠ 0)]
      have hpos : 0 ≤ log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
      linarith
    have h2 : log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
    have heq : (1 : ℝ) * t / (2 * π) = t / (2 * π) := by ring
    rw [heq]
    linarith
  have hcoef : (1 / (2 * π)) * log (1 * t / (2 * π)) ≤ (1 / 6) * t := by
    have hpi3 : (3 : ℝ) ≤ π := le_of_lt Real.pi_gt_three
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (2 * π))
    have hinv : (1 / (2 * π)) ≤ (1 / 6 : ℝ) := by
      have h : (1 : ℝ) / (2 * π) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (a := 6) (by norm_num : (0 : ℝ) < 6)
          (by linarith [hpi3])
      exact h
    have htpos : (0 : ℝ) ≤ t := by linarith
    calc (1 / (2 * π)) * log (1 * t / (2 * π)) ≤ (1 / (2 * π)) * t := hmul
      _ ≤ (1 / 6) * t := mul_le_mul_of_nonneg_right hinv htpos
  have hinv4 : 1 / (4 * t) ≤ t / 8 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 4 * t) (by norm_num : (0 : ℝ) < 8)]
    nlinarith
  unfold countDensity
  linarith [hcoef, hinv4]

/-- The density times a Gaussian is integrable on `(1, ∞)`. -/
private theorem integrableOn_gaussian_density_m8q3z (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t) (Set.Ioi 1) := by
  have hbase : Integrable (fun t : ℝ => t * Real.exp (-a * t^2)) :=
    integrable_mul_exp_neg_mul_sq ha
  have hint : IntegrableOn (fun t : ℝ => (20 : ℝ) * (t * Real.exp (-a * t^2)))
      (Set.Ioi 1) := (hbase.const_mul 20).integrableOn
  refine hint.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have hcont_exp : ContinuousOn (fun t : ℝ => Real.exp (-a * t^2)) (Set.Ioi 1) := by
      fun_prop
    have hcont_D : ContinuousOn (fun t : ℝ => countDensity 1 t) (Set.Ioi 1) := by
      unfold countDensity
      apply ContinuousOn.add
      · apply ContinuousOn.mul continuousOn_const
        apply ContinuousOn.log _ ?_
        · fun_prop
        · intro t ht
          have ht1 : (1 : ℝ) < t := ht
          have : (0 : ℝ) < t := by linarith
          positivity
      · apply ContinuousOn.div continuousOn_const
        · fun_prop
        · intro t ht
          have ht1 : (1 : ℝ) < t := ht
          have : (0 : ℝ) < t := by linarith
          positivity
    exact hcont_exp.mul hcont_D
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have ht0 : 0 < t := by linarith
    have hlog_upper : log (1 * t / (2 * π)) ≤ t := by
      have h1 : log (t / (2 * π)) ≤ log t := by
        rw [Real.log_div ht0.ne' (by positivity : (2 * π) ≠ 0)]
        have hpos : 0 ≤ log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
        linarith
      have h2 : log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht0
      have heq : (1 : ℝ) * t / (2 * π) = t / (2 * π) := by ring
      rw [heq]
      linarith
    have hlog_lower : -7 * t ≤ log (1 * t / (2 * π)) := by
      have hu : (0 : ℝ) < (1 : ℝ) * t / (2 * π) := by positivity
      have heq : log (1 * t / (2 * π)) = -log ((1 * t / (2 * π))⁻¹) := by
        rw [Real.log_inv]; ring
      rw [heq]
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hu)
      have hinv : ((1 : ℝ) * t / (2 * π))⁻¹ = 2 * π / t := by field_simp
      rw [hinv] at hle ⊢
      have hbound : 2 * π / t ≤ 8 := by
        rw [div_le_iff₀ ht0]
        nlinarith [Real.pi_lt_four, ht1]
      linarith [hle, hbound, ht1]
    have hlogabs : |log (1 * t / (2 * π))| ≤ 7 * t := by
      rw [abs_le]
      constructor <;> nlinarith
    have h1 : |(1 / (2 * π)) * log (1 * t / (2 * π))| ≤ 7 * t := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * π))]
      have hcoef : (1 / (2 * π)) ≤ 1 := by
        rw [div_le_one (by positivity : (0 : ℝ) < 2 * π)]
        nlinarith [Real.pi_gt_three]
      calc (1 / (2 * π)) * |log (1 * t / (2 * π))|
          ≤ 1 * (7 * t) :=
            mul_le_mul hcoef hlogabs (abs_nonneg _) (by positivity)
        _ = 7 * t := by ring
    have h2 : |1 / (4 * t)| ≤ 7 * t := by
      rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * t))]
      have hle : 1 / (4 * t) ≤ 7 * t := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * t)]
        nlinarith
      exact hle
    have hDabs : |countDensity 1 t| ≤ 20 * t := by
      unfold countDensity
      calc |(1 / (2 * π)) * log (1 * t / (2 * π)) + 1 / (4 * t)|
          ≤ |(1 / (2 * π)) * log (1 * t / (2 * π))| + |1 / (4 * t)| := abs_add_le _ _
        _ ≤ 7 * t + 7 * t := add_le_add h1 h2
        _ ≤ 20 * t := by nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-a * t^2) * |countDensity 1 t|
        ≤ Real.exp (-a * t^2) * (20 * t) :=
          mul_le_mul_of_nonneg_left hDabs (Real.exp_pos _).le
      _ = 20 * (t * Real.exp (-a * t^2)) := by ring

/-- An explicit Gaussian moment on a half line. -/
private theorem integral_Ioi_mul_exp_neg_sq_m8q3z (a : ℝ) (ha : 0 < a) (T : ℝ) (hT : 0 ≤ T) :
    ∫ t in Set.Ioi T, t * Real.exp (-a * t^2) = Real.exp (-a * T^2) / (2 * a) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => -Real.exp (-a * s^2) / (2 * a))
      (t * Real.exp (-a * t^2)) t := by
    intro t
    have harg : HasDerivAt (fun s : ℝ => -a * s^2) (-2 * a * t) t := by
      have h := (hasDerivAt_pow 2 t).const_mul (-a)
      convert h using 1 <;> ring
    have hexp := harg.exp
    have hdiv := hexp.div_const (2 * a)
    have hneg' : HasDerivAt (fun s : ℝ => -(Real.exp (-a * s^2) / (2 * a)))
        (-(Real.exp (-a * t^2) * (-2 * a * t) / (2 * a))) t := hdiv.neg
    have hfun_eq : (fun s : ℝ => -Real.exp (-a * s^2) / (2 * a)) =
        fun s : ℝ => -(Real.exp (-a * s^2) / (2 * a)) := by
      funext s
      ring
    rw [hfun_eq]
    convert hneg' using 1
    field_simp [ha.ne']
  have hcont : ContinuousWithinAt (fun s : ℝ => -Real.exp (-a * s^2) / (2 * a))
      (Set.Ici T) T :=
    (by fun_prop : Continuous (fun s : ℝ => -Real.exp (-a * s^2) / (2 * a))).continuousWithinAt
  have hpos : ∀ t ∈ Set.Ioi T, 0 ≤ t * Real.exp (-a * t^2) := by
    intro t ht
    have hTt : T < t := ht
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have htend : Tendsto (fun s : ℝ => -Real.exp (-a * s^2) / (2 * a)) atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => Real.exp (-a * t^2)) atTop (nhds 0) :=
      (exp_neg_mul_sq_isLittleO_exp_neg ha).tendsto_zero_of_tendsto
        Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun t : ℝ => -(1 / (2 * a)) * Real.exp (-a * t^2)) atTop (nhds 0) := by
      simpa using h0.const_mul (-(1 / (2 * a)))
    have heq : (fun s : ℝ => -Real.exp (-a * s^2) / (2 * a)) =
        fun t : ℝ => -(1 / (2 * a)) * Real.exp (-a * t^2) := by
      funext t
      field_simp
    rw [heq]
    exact h1
  have h := integral_Ioi_of_hasDerivAt_of_nonneg (a := T)
    (g := fun s : ℝ => -Real.exp (-a * s^2) / (2 * a))
    (g' := fun t : ℝ => t * Real.exp (-a * t^2)) (l := 0) hcont
    (fun t _ => hderiv t) hpos htend
  rw [h]
  simp
  field_simp
  try ring

/-- The Gaussian density integral at modulus one, shift `1/1000`, cutoff `1` is negative. -/
private theorem gaussian_density_integral_neg_m8q3z :
    ∫ t in Set.Ioi 1, Real.exp (-(0.1065 * (1000 / π)^2) * t^2) * countDensity 1 t < 0 := by
  set a : ℝ := 0.1065 * (1000 / π)^2 with ha_def
  have ha_pos : 0 < a := by rw [ha_def]; positivity
  have ha_ge : (10000 : ℝ) ≤ a := by
    rw [ha_def]
    have hpi2 : π^2 ≤ 10 := by
      nlinarith [Real.pi_lt_d6, pi_pos]
    have hsq : (1000 / π)^2 = 1000000 / π^2 := by
      field_simp
      norm_num
    rw [hsq]
    have hval : (0.1065 : ℝ) * (1000000 / π^2) = 106500 / π^2 := by norm_num; ring
    rw [hval, le_div_iff₀ (by positivity : (0 : ℝ) < π^2)]
    nlinarith [hpi2]
  have hf_int : IntegrableOn
      (fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t) (Set.Ioi 1) :=
    integrableOn_gaussian_density_m8q3z a ha_pos
  have hsplit : ∫ t in Set.Ioi 1, Real.exp (-a * t^2) * countDensity 1 t
      = (∫ t in Set.Ioc 1 2, Real.exp (-a * t^2) * countDensity 1 t)
        + ∫ t in Set.Ioi 2, Real.exp (-a * t^2) * countDensity 1 t := by
    have hf1 : IntegrableOn (fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t)
        (Set.Ioc 1 2) := hf_int.mono_set (fun x hx => hx.1)
    have hf2 : IntegrableOn (fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t)
        (Set.Ioi 2) := hf_int.mono_set (fun x hx => by
          show (1 : ℝ) < x
          have hx2 : (2 : ℝ) < x := hx
          linarith)
    have hdisj : Disjoint (Set.Ioc (1 : ℝ) 2) (Set.Ioi 2) :=
      Set.disjoint_left.mpr (fun x hx hx2 => not_lt_of_ge hx.2 hx2)
    have h := setIntegral_union (f := fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t)
      (μ := volume) hdisj measurableSet_Ioi hf1 hf2
    rw [Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)] at h
    exact h
  set E : ℝ := Real.exp (-a * 4) with hE_def
  have hEpos : 0 < E := Real.exp_pos _
  have hleft : ∫ t in Set.Ioc 1 2, Real.exp (-a * t^2) * countDensity 1 t ≤
      -(1 / 1000) * E := by
    have hf1 : IntegrableOn (fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t)
        (Set.Ioc 1 2) := hf_int.mono_set (fun x hx => hx.1)
    have hconst : IntegrableOn (fun _ : ℝ => -(1 / 1000) * E) (Set.Ioc 1 2) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hmono := setIntegral_mono_on hf1 hconst measurableSet_Ioc (fun t ht => by
      have h1 : (1 : ℝ) ≤ t := le_of_lt ht.1
      have h2 : t ≤ 2 := ht.2
      have hD := countDensity_one_le_neg_m8q3z t h1 h2
      have hgsq : E ≤ Real.exp (-a * t^2) := by
        rw [hE_def]
        apply Real.exp_le_exp.mpr
        have ht2 : t ^ 2 ≤ 4 := by nlinarith
        nlinarith [ha_pos]
      calc Real.exp (-a * t^2) * countDensity 1 t
          ≤ Real.exp (-a * t^2) * (-(1 / 1000)) :=
            mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
        _ = -(1 / 1000) * Real.exp (-a * t^2) := by ring
        _ ≤ -(1 / 1000) * E := mul_le_mul_of_nonpos_left hgsq (by norm_num))
    calc ∫ t in Set.Ioc 1 2, Real.exp (-a * t^2) * countDensity 1 t
        ≤ ∫ _ in Set.Ioc 1 2, -(1 / 1000) * E := hmono
      _ = -(1 / 1000) * E := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
          norm_num
  have hright : ∫ t in Set.Ioi 2, Real.exp (-a * t^2) * countDensity 1 t ≤
      (7 / 24) * (E / (2 * a)) := by
    have hf2 : IntegrableOn (fun t : ℝ => Real.exp (-a * t^2) * countDensity 1 t)
        (Set.Ioi 2) := hf_int.mono_set (fun x hx => by
          show (1 : ℝ) < x
          have hx2 : (2 : ℝ) < x := hx
          linarith)
    have hmaj_int : IntegrableOn
        (fun t : ℝ => (7 / 24) * (t * Real.exp (-a * t^2))) (Set.Ioi 2) :=
      ((integrable_mul_exp_neg_mul_sq ha_pos).const_mul (7 / 24)).integrableOn
    have hmono := setIntegral_mono_on hf2 hmaj_int measurableSet_Ioi (fun t ht => by
      have ht2 : (2 : ℝ) ≤ t := le_of_lt ht
      have hD := countDensity_one_le_tail_m8q3z t ht2
      calc Real.exp (-a * t^2) * countDensity 1 t
          ≤ Real.exp (-a * t^2) * ((7 / 24) * t) :=
            mul_le_mul_of_nonneg_left hD (Real.exp_pos _).le
        _ = (7 / 24) * (t * Real.exp (-a * t^2)) := by ring)
    calc ∫ t in Set.Ioi 2, Real.exp (-a * t^2) * countDensity 1 t
        ≤ ∫ t in Set.Ioi 2, (7 / 24) * (t * Real.exp (-a * t^2)) := hmono
      _ = (7 / 24) * ∫ t in Set.Ioi 2, t * Real.exp (-a * t^2) := by
          rw [integral_const_mul]
      _ = (7 / 24) * (E / (2 * a)) := by
          rw [integral_Ioi_mul_exp_neg_sq_m8q3z a ha_pos 2 (by norm_num)]
          rw [hE_def]
          norm_num
  have hsmall : (7 / 24) * (E / (2 * a)) ≤ (1 / 10000) * E := by
    have hcoef : (7 / 24) * (E / (2 * a)) = (7 / (48 * a)) * E := by
      field_simp
      ring
    rw [hcoef]
    have hle : 7 / (48 * a) ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 48 * a) (by norm_num : (0 : ℝ) < 10000)]
      nlinarith [ha_ge]
    exact mul_le_mul_of_nonneg_right hle hEpos.le
  rw [hsplit]
  have hright' := hright.trans hsmall
  have hsumle : (∫ t in Set.Ioc 1 2, Real.exp (-a * t^2) * countDensity 1 t) +
      ∫ t in Set.Ioi 2, Real.exp (-a * t^2) * countDensity 1 t ≤
      -(1 / 1000) * E + (1 / 10000) * E := add_le_add hleft hright'
  have hnegE : -(1 / 1000 : ℝ) * E + (1 / 10000) * E < 0 := by
    nlinarith [hEpos]
  exact lt_of_le_of_lt hsumle hnegE

/-- The Gaussian tail integral at modulus one, shift `1/1000`, cutoff `1` is negative. -/
private theorem gaussianTailIntegral_one_1000_one_m8q3z :
    TailIntegral123.gaussianTailIntegral 1 (1 / 1000 : ℝ) 1 < 0 := by
  unfold TailIntegral123.gaussianTailIntegral
  rw [if_neg (by norm_num : (1 / 1000 : ℝ) ≠ 0)]
  have hint_eq : ∫ t in Set.Ioi 1,
      Real.exp (-0.1065 * (t / (π * |(1 / 1000 : ℝ)|)) ^ 2) * countDensity 1 t =
      ∫ t in Set.Ioi 1, Real.exp (-(0.1065 * (1000 / π)^2) * t^2) * countDensity 1 t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    congr 1
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    have h1 : t / (π * (1 / 1000)) = (1000 / π) * t := by field_simp
    rw [h1, show ((1000 / π) * t) ^ 2 = (1000 / π)^2 * t^2 by ring_nf]
    ring_nf
  rw [hint_eq]
  exact gaussian_density_integral_neg_m8q3z

/-- Conditional refutation of `gaussian_branch_mid_cutoff_F6517` from its own
hypothesis `BookZeroCount`. -/
theorem not_gaussian_branch_mid_cutoff_F6517 (hB : MainHyps123.BookZeroCount) :
    ¬ (type_of% @gaussian_branch_mid_cutoff_F6517) := by
  intro hleaf
  obtain ⟨γ, hγ, hzero⟩ := Task733.exists_critical_line_zero_above 100
  let χ : DirichletCharacter ℂ 1 := 1
  let z : ℂ := (1 / 2 : ℂ) + (γ : ℂ) * Complex.I
  have hprim : χ.IsPrimitive := DirichletCharacter.isPrimitive_one_level_one
  have hsum_g : Summable (fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ (1 : ℝ) < ρ.im} =>
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if (1 / 1000 : ℝ) = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |(1 / 1000 : ℝ)|)) ^ 2)) :=
    gaussian_branch_summable_F6517 hB 1 χ hprim (1 / 1000) 1
  have hTlt : (1 : ℝ) < max (4 * π ^ 2 * |(1 / 1000 : ℝ)|) 100 := by
    have := le_max_right (4 * π ^ 2 * |(1 / 1000 : ℝ)|) (100 : ℝ)
    linarith
  have hle_raw := hleaf hB 1 χ hprim (1 / 1000) 1 (by norm_num) zero_lt_one hTlt hsum_g
  have hle : (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ (1 : ℝ) < ρ.im},
        (ZeroCount1623.mult χ ρ.val : ℝ) *
          if (1 / 1000 : ℝ) = 0 then 0 else
            Real.exp (-0.1065 * (ρ.val.im / (π * |(1 / 1000 : ℝ)|)) ^ 2)) ≤
      TailIntegral123.gaussianTailIntegral (1 : ℝ) (1 / 1000) 1 := by
    simpa only [Nat.cast_one] using hle_raw
  have hnegint : TailIntegral123.gaussianTailIntegral (1 : ℝ) (1 / 1000) 1 < 0 :=
    gaussianTailIntegral_one_1000_one_m8q3z
  have hL : DirichletCharacter.LFunction χ z = 0 := by
    dsimp [χ, z]
    exact DirichletCharacter.LFunction_modOne_eq.symm ▸ hzero
  have hre : z.re = 1 / 2 := by simp [z]
  have him : z.im = γ := by simp [z]
  have h0 : 0 < z.re := by rw [hre]; norm_num
  have h1 : z.re < 1 := by rw [hre]; norm_num
  have himpos : 0 < z.im := by rw [him]; linarith
  have him1 : (1 : ℝ) < z.im := by rw [him]; linarith
  let z' : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ (1 : ℝ) < ρ.im} :=
    ⟨z, hL, h0, h1, himpos, him1⟩
  have hterm := hsum_g.le_tsum z' (fun _ _ => by
    simp only [show (1 / 1000 : ℝ) ≠ 0 by norm_num, ite_false]; positivity)
  have hm : 1 ≤ ZeroCount1623.mult χ z := one_le_mult_m8q3z χ hL h1
  have hmR : (1 : ℝ) ≤ (ZeroCount1623.mult χ z : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (ZeroCount1623.mult χ z' : ℝ) *
      (if (1 / 1000 : ℝ) = 0 then 0 else
        Real.exp (-0.1065 * (z'.val.im / (π * |(1 / 1000 : ℝ)|)) ^ 2)) := by
    simp only [z', show (1 / 1000 : ℝ) ≠ 0 by norm_num, ite_false]
    apply mul_pos (by linarith) (Real.exp_pos _)
  have hle0 : (ZeroCount1623.mult χ z'.val : ℝ) *
      (if (1 / 1000 : ℝ) = 0 then 0 else
        Real.exp (-0.1065 * (z'.val.im / (π * |(1 / 1000 : ℝ)|)) ^ 2)) < 0 :=
    lt_of_le_of_lt (hterm.trans hle) hnegint
  exact absurd hle0 (not_lt.mpr (le_of_lt hpos))

end LeanLab.HelfgottMajor.F6517GaussianFalse
