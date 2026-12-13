import LeanLab.ChenDoubleSieve.Table1Algebra
import LeanLab.ChenDoubleSieve.KernelIntegrability
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit2
import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_right

/-!
# Feed 1122 split of `Burst9Matrix.entry_3_0`: toolkit

Work in progress file (results/).  `p2_kit2` transitively provides `p2_kit`; both are sorry free
and import only `Table1Algebra`, so no cycle arises.
-/

noncomputable section
namespace LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_3_0

open Real Set MeasureTheory intervalIntegral
open LeanLab.ChenDoubleSieve.Wu04Table
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit2

/-- Pointwise alternating-series bound with an absolute remainder, for `log (t + γ)` expanded
around a rational centre `c` (so `σ = c + γ` is the value of the argument at the centre).  Both
the increasing and the decreasing case are covered: the only hypothesis on the sign is that `σ` is
positive and `|(t - c)/σ| ≤ r`. -/
private theorem log_shift_series_abs {γ c σ r t : ℝ} (hσ : σ = c + γ) (hσ0 : 0 < σ)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (ht : |(t - c) / σ| ≤ r) (n : ℕ) :
    |log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1))| ≤
      r ^ (n + 1) / (1 - r) := by
  set u : ℝ := (t - c) / σ with hudef
  have hu1 : |u| < 1 := lt_of_le_of_lt ht hr1
  have hS := Real.abs_log_sub_add_sum_range_le (x := -u) (by rwa [abs_neg]) n
  have hsum : (∑ i ∈ Finset.range n, (-u) ^ (i + 1) / ((i : ℝ) + 1)) =
      -∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (-u : ℝ) = (-1) * u by ring, mul_pow]
    ring
  have hone : (1 : ℝ) - -u = 1 + u := by ring
  simp only [hsum, hone, abs_neg] at hS
  have hb : |u| ^ (n + 1) / (1 - |u|) ≤ r ^ (n + 1) / (1 - r) := by
    refine div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) ht _)
      (by linarith) (by linarith)
  have h1u : (0 : ℝ) < 1 + u := by
    have h3 := (abs_lt.mp hu1).1
    linarith
  have htγ : t + γ = σ * (1 + u) := by
    have h1 : t + γ = σ + (t - c) := by rw [hσ]; ring
    rw [h1, hudef]
    have hσne : σ ≠ 0 := hσ0.ne'
    field_simp
  have hlog : log (t + γ) = log σ + log (1 + u) := by
    rw [htγ, Real.log_mul hσ0.ne' h1u.ne']
  have he : log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1)) =
      -(∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1)) + log (1 + u) := by
    rw [hlog]; ring
  have he' : log (t + γ) - (log σ +
        ∑ i ∈ Finset.range n, (-1) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1)) =
      -(∑ i ∈ Finset.range n, (-1) ^ i * u ^ (i + 1) / ((i : ℝ) + 1)) + log (1 + u) := he
  rw [he']
  exact le_trans hS hb

/-- The integral form of the alternating-series bound: `∫ log (t + γ)/t` against its series
expansion around a rational centre `c`, with the absolute remainder integrated against `1/t`. -/
private theorem integral_log_shift_abs {a b γ c σ r : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hσ : σ = c + γ) (hσ0 : 0 < σ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hxr : ∀ t ∈ Set.Icc a b, |(t - c) / σ| ≤ r) (n : ℕ) :
    |(∫ t in a..b, log (t + γ) / t) -
      (log σ * log (b / a) +
        ∑ i ∈ Finset.range n, (-1) ^ i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) *
          (∫ t in a..b, (t - c) ^ (i + 1) / t))| ≤
      r ^ (n + 1) / (1 - r) * log (b / a) := by
  set E : ℝ := r ^ (n + 1) / (1 - r) with hEdef
  set S : ℝ → ℝ := fun t => log σ +
    ∑ i ∈ Finset.range n, (-1) ^ i * ((t - c) / σ) ^ (i + 1) / ((i : ℝ) + 1) with hSdef
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hmem : ∀ t ∈ uIcc a b, (0 : ℝ) < t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact lt_of_lt_of_le ha ht.1
  have hmem' : ∀ t ∈ Set.Icc a b, (0 : ℝ) < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hxr' : ∀ t ∈ uIcc a b, |(t - c) / σ| ≤ r := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact hxr t ht
  have hlogb : 0 ≤ log (b / a) := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ ha]
    linarith
  have hpt : ∀ t ∈ Set.Icc a b, |log (t + γ) / t - S t / t| ≤ E / t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := hmem' t ht
    rw [← sub_div, abs_div, abs_of_pos ht0, hEdef]
    exact div_le_div_of_nonneg_right (log_shift_series_abs hσ hσ0 hr0 hr1 (hxr t ht) n) ht0.le
  have hle1 : ∀ t ∈ Set.Icc a b, S t / t - E / t ≤ log (t + γ) / t := by
    intro t ht
    have h := (abs_le.mp (hpt t ht)).1
    linarith
  have hle2 : ∀ t ∈ Set.Icc a b, log (t + γ) / t ≤ S t / t + E / t := by
    intro t ht
    have h := (abs_le.mp (hpt t ht)).2
    linarith
  have hScont : ContinuousOn S (uIcc a b) := by
    rw [hSdef]
    refine ContinuousOn.add continuousOn_const ?_
    refine continuousOn_finsetSum (Finset.range n) (fun i _ => ?_)
    exact (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).div_const σ).pow (i + 1))).div_const _
  have hinvcont : ContinuousOn (fun t : ℝ => 1 / t) (uIcc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => (hmem t ht).ne')
  have h1 : ContinuousOn (fun t : ℝ => S t / t - E / t) (uIcc a b) :=
    (hScont.div continuousOn_id (fun t ht => (hmem t ht).ne')).sub
      (continuousOn_const.div continuousOn_id (fun t ht => (hmem t ht).ne'))
  have h2 : ContinuousOn (fun t : ℝ => log (t + γ) / t) (uIcc a b) := by
    refine ContinuousOn.div ?_ continuousOn_id (fun t ht => (hmem t ht).ne')
    refine ContinuousOn.log (continuousOn_id.add continuousOn_const) ?_
    intro t ht
    have h3 : (t - c) / σ < 1 := (abs_lt.mp (lt_of_le_of_lt (hxr' t ht) hr1)).2
    have h6 : t - c < σ := (div_lt_one hσ0).mp h3
    have h3b : -1 < (t - c) / σ := (abs_lt.mp (lt_of_le_of_lt (hxr' t ht) hr1)).1
    have h6b : -σ < t - c := by
      have := (lt_div_iff₀ hσ0).mp h3b
      linarith
    have h7 : (0 : ℝ) < t + γ := by
      have hh : t + γ = σ + (t - c) := by rw [hσ]; ring
      rw [hh]; linarith
    exact h7.ne'
  have h3 : ContinuousOn (fun t : ℝ => S t / t + E / t) (uIcc a b) :=
    (hScont.div continuousOn_id (fun t ht => (hmem t ht).ne')).add
      (continuousOn_const.div continuousOn_id (fun t ht => (hmem t ht).ne'))
  have m1 := intervalIntegral.integral_mono_on (μ := volume) hab h1.intervalIntegrable
    h2.intervalIntegrable hle1
  have m2 := intervalIntegral.integral_mono_on (μ := volume) hab h2.intervalIntegrable
    h3.intervalIntegrable hle2
  -- evaluate `∫ S / t`
  have hterm : ∀ i ∈ Finset.range n, IntervalIntegrable
      (fun t : ℝ => (-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * ((t - c) ^ (i + 1) / t))
      volume a b := by
    intro i _
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul ?_
    exact ((continuousOn_id.sub continuousOn_const).pow _).div continuousOn_id
      (fun t ht => (hmem t ht).ne')
  have hinv : IntervalIntegrable (fun t : ℝ => 1 / t) volume a b :=
    hinvcont.intervalIntegrable
  have hsplit : ∀ t ∈ uIcc a b, S t / t = log σ * (1 / t) +
      ∑ i ∈ Finset.range n, ((-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * ((t - c) ^ (i + 1) / t)) := by
    intro t ht
    have ht0 : t ≠ 0 := (hmem t ht).ne'
    rw [hSdef]
    simp only []
    rw [add_div, Finset.sum_div]
    congr 1
    · rw [div_eq_mul_one_div]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hσne : σ ≠ 0 := hσ0.ne'
      have h1i : ((i : ℝ) + 1) ≠ 0 := by positivity
      rw [div_pow]
      field_simp
      try ring
  have hSumInt : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range n,
      (-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) * ((t - c) ^ (i + 1) / t)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_finsetSum (Finset.range n) (fun i _ => ?_)
    exact continuousOn_const.mul (((continuousOn_id.sub continuousOn_const).pow (i + 1)).div
      continuousOn_id (fun t ht => (hmem t ht).ne'))
  have hval : (∫ t in a..b, S t / t) = log σ * log (b / a) +
      ∑ i ∈ Finset.range n, (-1)^i * (1 / ((i : ℝ) + 1) * (1 / σ ^ (i + 1))) *
        (∫ t in a..b, (t - c) ^ (i + 1) / t) := by
    rw [intervalIntegral.integral_congr hsplit]
    rw [intervalIntegral.integral_add (hinv.const_mul _) hSumInt]
    rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]
    rw [intervalIntegral.integral_finsetSum hterm]
    simp only [intervalIntegral.integral_const_mul]
  have hEint : (∫ t in a..b, E / t) = E * log (b / a) := by
    rw [show (∫ t in a..b, E / t) = ∫ t in a..b, E * (1 / t) from by
      refine intervalIntegral.integral_congr (fun t _ => by ring)]
    rw [intervalIntegral.integral_const_mul, integral_one_div_exp ha hab]
  have m1' : (∫ t in a..b, S t / t) - E * log (b / a) ≤ ∫ t in a..b, log (t + γ) / t := by
    have h : (∫ t in a..b, (S t / t - E / t)) = (∫ t in a..b, S t / t) - ∫ t in a..b, E / t :=
      intervalIntegral.integral_sub ((hScont.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable) ((continuousOn_const.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable)
    rw [h, hEint] at m1
    exact m1
  have m2' : (∫ t in a..b, log (t + γ) / t) ≤ (∫ t in a..b, S t / t) + E * log (b / a) := by
    have h : (∫ t in a..b, (S t / t + E / t)) = (∫ t in a..b, S t / t) + ∫ t in a..b, E / t :=
      intervalIntegral.integral_add ((hScont.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable) ((continuousOn_const.div continuousOn_id
        (fun t ht => (hmem t ht).ne')).intervalIntegrable)
    rw [h, hEint] at m2
    exact m2
  rw [hval] at m1' m2'
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : E * log (b / a) = r ^ (n + 1) / (1 - r) * log (b / a) := by rw [hEdef]
    linarith
  · have : E * log (b / a) = r ^ (n + 1) / (1 - r) * log (b / a) := by rw [hEdef]
    linarith


/-! ### sigma0 left panel: series bound -/

private theorem sig_logpoly {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/5) :
    (∑ i ∈ Finset.range 12, (-1)^i * x^(i+1) / ((i:ℝ)+1)) - (5/4)*x^13 ≤ log (1 + x) := by
  have hx : |(-x : ℝ)| < 1 := by
    rw [abs_neg, abs_of_nonneg h0]; linarith
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) hx 12
  have hsum : (∑ i ∈ Finset.range 12, (-x)^(i+1) / ((i:ℝ)+1))
      = -(∑ i ∈ Finset.range 12, (-1)^i * x^(i+1) / ((i:ℝ)+1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [show (-x : ℝ) = (-1)*x by ring, mul_pow]; ring
  have hone : (1 : ℝ) - -x = 1 + x := by ring
  rw [hsum, hone, abs_neg] at h
  have hsub : -(∑ i ∈ Finset.range 12, (-1)^i * x^(i+1) / ((i:ℝ)+1)) + log (1+x)
      = log (1+x) - (∑ i ∈ Finset.range 12, (-1)^i * x^(i+1) / ((i:ℝ)+1)) := by ring
  rw [hsub, abs_of_nonneg h0] at h
  have hx13 : (0:ℝ) ≤ x^13 := pow_nonneg h0 13
  have hden : x^13/(1-x) ≤ (5/4)*x^13 := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < 1 - x)]
    have h5 : (0:ℝ) ≤ x^13 * (1 - 5*x) := mul_nonneg hx13 (by linarith)
    linarith
  have h2 := (abs_le.mp h).1
  have hpow : x^(12+1) = x^13 := by norm_num
  rw [hpow] at h2
  have hA : (∑ i ∈ Finset.range 12, (-1)^i * x^(i+1) / ((i:ℝ)+1)) - (5/4)*x^13 ≤ log (1+x) := by linarith only [h2, hden]
  linarith only [hA]

private theorem sig_PP (x : ℝ) :
    ((1/3 : ℝ) * (x)^1 + (-1/18 : ℝ) * (x)^2 + (1/81 : ℝ) * (x)^3 + (-1/324 : ℝ) * (x)^4 + (1/1215 : ℝ) * (x)^5 + (-1/4374 : ℝ) * (x)^6 + (1/15309 : ℝ) * (x)^7 + (-1/52488 : ℝ) * (x)^8 + (1/177147 : ℝ) * (x)^9 + (-1/590490 : ℝ) * (x)^10 + (1/1948617 : ℝ) * (x)^11 + (-1/6377292 : ℝ) * (x)^12 + (-5/6377292 : ℝ) * (x)^13) = (∑ i ∈ Finset.range 12, (-1)^i * (x/3)^(i+1) / ((i:ℝ)+1)) - (5/4)*(x/3)^13 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  field_simp
  ring

private theorem sig_pp_le {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 8/5) :
    ((1/3 : ℝ) * ((t-1))^1 + (-1/18 : ℝ) * ((t-1))^2 + (1/81 : ℝ) * ((t-1))^3 + (-1/324 : ℝ) * ((t-1))^4 + (1/1215 : ℝ) * ((t-1))^5 + (-1/4374 : ℝ) * ((t-1))^6 + (1/15309 : ℝ) * ((t-1))^7 + (-1/52488 : ℝ) * ((t-1))^8 + (1/177147 : ℝ) * ((t-1))^9 + (-1/590490 : ℝ) * ((t-1))^10 + (1/1948617 : ℝ) * ((t-1))^11 + (-1/6377292 : ℝ) * ((t-1))^12 + (-5/6377292 : ℝ) * ((t-1))^13) ≤ log ((t + 2) / 3) := by
  have hx0 : (0:ℝ) ≤ (t-1)/3 := by linarith
  have hx1 : (t-1)/3 ≤ 1/5 := by linarith
  have h := sig_logpoly hx0 hx1
  have e : Real.log (1 + (t-1)/3) = Real.log ((t+2)/3) := by
    rw [show (1 + (t-1)/3 : ℝ) = (t+2)/3 by ring]
  rw [e] at h
  have hp := sig_PP (t-1)
  linarith [hp, h]

set_option maxHeartbeats 2000000 in
/-- Derivative of the rational antiderivative `R t + C log (t+1)`: it is `PP (t-1)/(t+1)`. -/
private theorem sig_dR (t : ℝ) (ht : 0 < t + 1) :
    HasDerivAt (fun t : ℝ => (37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13 + (-74417468/68201595 : ℝ) * log (t + 1))
      (((1/3 : ℝ) * (t-1)^1 + (-1/18 : ℝ) * (t-1)^2 + (1/81 : ℝ) * (t-1)^3 + (-1/324 : ℝ) * (t-1)^4 + (1/1215 : ℝ) * (t-1)^5 + (-1/4374 : ℝ) * (t-1)^6 + (1/15309 : ℝ) * (t-1)^7 + (-1/52488 : ℝ) * (t-1)^8 + (1/177147 : ℝ) * (t-1)^9 + (-1/590490 : ℝ) * (t-1)^10 + (1/1948617 : ℝ) * (t-1)^11 + (-1/6377292 : ℝ) * (t-1)^12 + (-5/6377292 : ℝ) * (t-1)^13) / (t+1)) t := by
  have hw : HasDerivAt (fun t : ℝ => (t - 1 : ℝ)) (1:ℝ) t := (hasDerivAt_id t).sub_const 1
  have hp1 : HasDerivAt (fun t : ℝ => (37208734/68201595 : ℝ) * (t-1)^1) ((37208734/68201595 : ℝ) * (1 * (t-1)^0 * 1)) t := by
    simpa using (hw.pow 1).const_mul ((37208734/68201595 : ℝ))
  have hp2 : HasDerivAt (fun t : ℝ => (-14474869/272806380 : ℝ) * (t-1)^2) ((-14474869/272806380 : ℝ) * (2 * (t-1)^1 * 1)) t := by
    simpa using (hw.pow 2).const_mul ((-14474869/272806380 : ℝ))
  have hp3 : HasDerivAt (fun t : ℝ => (3448457/409209570 : ℝ) * (t-1)^3) ((3448457/409209570 : ℝ) * (3 * (t-1)^2 * 1)) t := by
    simpa using (hw.pow 3).const_mul ((3448457/409209570 : ℝ))
  have hp4 : HasDerivAt (fun t : ℝ => (-1764467/1091225520 : ℝ) * (t-1)^4) ((-1764467/1091225520 : ℝ) * (4 * (t-1)^3 * 1)) t := by
    simpa using (hw.pow 4).const_mul ((-1764467/1091225520 : ℝ))
  have hp5 : HasDerivAt (fun t : ℝ => (115309/341007975 : ℝ) * (t-1)^5) ((115309/341007975 : ℝ) * (5 * (t-1)^4 * 1)) t := by
    simpa using (hw.pow 5).const_mul ((115309/341007975 : ℝ))
  have hp6 : HasDerivAt (fun t : ℝ => (-14794/204604785 : ℝ) * (t-1)^6) ((-14794/204604785 : ℝ) * (6 * (t-1)^5 * 1)) t := by
    simpa using (hw.pow 6).const_mul ((-14794/204604785 : ℝ))
  have hp7 : HasDerivAt (fun t : ℝ => (27991/1909644660 : ℝ) * (t-1)^7) ((27991/1909644660 : ℝ) * (7 * (t-1)^6 * 1)) t := by
    simpa using (hw.pow 7).const_mul ((27991/1909644660 : ℝ))
  have hp8 : HasDerivAt (fun t : ℝ => (-1453/623557440 : ℝ) * (t-1)^8) ((-1453/623557440 : ℝ) * (8 * (t-1)^7 * 1)) t := by
    simpa using (hw.pow 8).const_mul ((-1453/623557440 : ℝ))
  have hp9 : HasDerivAt (fun t : ℝ => (-2/87687765 : ℝ) * (t-1)^9) ((-2/87687765 : ℝ) * (9 * (t-1)^8 * 1)) t := by
    simpa using (hw.pow 9).const_mul ((-2/87687765 : ℝ))
  have hp10 : HasDerivAt (fun t : ℝ => (19/64953900 : ℝ) * (t-1)^10) ((19/64953900 : ℝ) * (10 * (t-1)^9 * 1)) t := by
    simpa using (hw.pow 10).const_mul ((19/64953900 : ℝ))
  have hp11 : HasDerivAt (fun t : ℝ => (-1/4763286 : ℝ) * (t-1)^11) ((-1/4763286 : ℝ) * (11 * (t-1)^10 * 1)) t := by
    simpa using (hw.pow 11).const_mul ((-1/4763286 : ℝ))
  have hp12 : HasDerivAt (fun t : ℝ => (1/8503056 : ℝ) * (t-1)^12) ((1/8503056 : ℝ) * (12 * (t-1)^11 * 1)) t := by
    simpa using (hw.pow 12).const_mul ((1/8503056 : ℝ))
  have hp13 : HasDerivAt (fun t : ℝ => (-5/82904796 : ℝ) * (t-1)^13) ((-5/82904796 : ℝ) * (13 * (t-1)^12 * 1)) t := by
    simpa using (hw.pow 13).const_mul ((-5/82904796 : ℝ))
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 1)) (1/(t+1)) t :=
    (hasDerivAt_id (t:ℝ) |>.add_const 1).log (by simpa using ne_of_gt ht)
  have htot : HasDerivAt (fun t : ℝ => (37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13 + (-74417468/68201595 : ℝ) * log (t + 1))
      (((37208734/68201595 : ℝ) * (1 * (t-1)^0 * 1) + (-14474869/272806380 : ℝ) * (2 * (t-1)^1 * 1) + (3448457/409209570 : ℝ) * (3 * (t-1)^2 * 1) + (-1764467/1091225520 : ℝ) * (4 * (t-1)^3 * 1) + (115309/341007975 : ℝ) * (5 * (t-1)^4 * 1) + (-14794/204604785 : ℝ) * (6 * (t-1)^5 * 1) + (27991/1909644660 : ℝ) * (7 * (t-1)^6 * 1) + (-1453/623557440 : ℝ) * (8 * (t-1)^7 * 1) + (-2/87687765 : ℝ) * (9 * (t-1)^8 * 1) + (19/64953900 : ℝ) * (10 * (t-1)^9 * 1) + (-1/4763286 : ℝ) * (11 * (t-1)^10 * 1) + (1/8503056 : ℝ) * (12 * (t-1)^11 * 1) + (-5/82904796 : ℝ) * (13 * (t-1)^12 * 1)) + (-74417468/68201595 : ℝ) * (1/(t+1))) t :=
    hp1 |>.add hp2 |>.add hp3 |>.add hp4 |>.add hp5 |>.add hp6 |>.add hp7 |>.add hp8 |>.add hp9 |>.add hp10 |>.add hp11 |>.add hp12 |>.add hp13 |>.add (hlog.const_mul _)
  have hkey : (t + 1) * (((37208734/68201595 : ℝ) * (1 * (t-1)^0 * 1) + (-14474869/272806380 : ℝ) * (2 * (t-1)^1 * 1) + (3448457/409209570 : ℝ) * (3 * (t-1)^2 * 1) + (-1764467/1091225520 : ℝ) * (4 * (t-1)^3 * 1) + (115309/341007975 : ℝ) * (5 * (t-1)^4 * 1) + (-14794/204604785 : ℝ) * (6 * (t-1)^5 * 1) + (27991/1909644660 : ℝ) * (7 * (t-1)^6 * 1) + (-1453/623557440 : ℝ) * (8 * (t-1)^7 * 1) + (-2/87687765 : ℝ) * (9 * (t-1)^8 * 1) + (19/64953900 : ℝ) * (10 * (t-1)^9 * 1) + (-1/4763286 : ℝ) * (11 * (t-1)^10 * 1) + (1/8503056 : ℝ) * (12 * (t-1)^11 * 1) + (-5/82904796 : ℝ) * (13 * (t-1)^12 * 1))) + (-74417468/68201595 : ℝ) = ((1/3 : ℝ) * (t-1)^1 + (-1/18 : ℝ) * (t-1)^2 + (1/81 : ℝ) * (t-1)^3 + (-1/324 : ℝ) * (t-1)^4 + (1/1215 : ℝ) * (t-1)^5 + (-1/4374 : ℝ) * (t-1)^6 + (1/15309 : ℝ) * (t-1)^7 + (-1/52488 : ℝ) * (t-1)^8 + (1/177147 : ℝ) * (t-1)^9 + (-1/590490 : ℝ) * (t-1)^10 + (1/1948617 : ℝ) * (t-1)^11 + (-1/6377292 : ℝ) * (t-1)^12 + (-5/6377292 : ℝ) * (t-1)^13) := by ring
  have hval : (((1/3 : ℝ) * (t-1)^1 + (-1/18 : ℝ) * (t-1)^2 + (1/81 : ℝ) * (t-1)^3 + (-1/324 : ℝ) * (t-1)^4 + (1/1215 : ℝ) * (t-1)^5 + (-1/4374 : ℝ) * (t-1)^6 + (1/15309 : ℝ) * (t-1)^7 + (-1/52488 : ℝ) * (t-1)^8 + (1/177147 : ℝ) * (t-1)^9 + (-1/590490 : ℝ) * (t-1)^10 + (1/1948617 : ℝ) * (t-1)^11 + (-1/6377292 : ℝ) * (t-1)^12 + (-5/6377292 : ℝ) * (t-1)^13) / (t+1)) = (((37208734/68201595 : ℝ) * (1 * (t-1)^0 * 1) + (-14474869/272806380 : ℝ) * (2 * (t-1)^1 * 1) + (3448457/409209570 : ℝ) * (3 * (t-1)^2 * 1) + (-1764467/1091225520 : ℝ) * (4 * (t-1)^3 * 1) + (115309/341007975 : ℝ) * (5 * (t-1)^4 * 1) + (-14794/204604785 : ℝ) * (6 * (t-1)^5 * 1) + (27991/1909644660 : ℝ) * (7 * (t-1)^6 * 1) + (-1453/623557440 : ℝ) * (8 * (t-1)^7 * 1) + (-2/87687765 : ℝ) * (9 * (t-1)^8 * 1) + (19/64953900 : ℝ) * (10 * (t-1)^9 * 1) + (-1/4763286 : ℝ) * (11 * (t-1)^10 * 1) + (1/8503056 : ℝ) * (12 * (t-1)^11 * 1) + (-5/82904796 : ℝ) * (13 * (t-1)^12 * 1)) + (-74417468/68201595 : ℝ) * (1/(t+1))) := by
    rw [div_eq_iff (ne_of_gt ht)]
    field_simp
    linarith [hkey]
  rw [hval]
  exact htot

/-- `∫_1^t PP (s-1)/(s+1) = R t + C log ((t+1)/2)` on the left half panel. -/
private theorem sig_Hform {t : ℝ} (ht : 1 ≤ t) (ht2 : t ≤ 8/5) :
    (∫ s in (1:ℝ)..t, ((1/3 : ℝ) * (s-1)^1 + (-1/18 : ℝ) * (s-1)^2 + (1/81 : ℝ) * (s-1)^3 + (-1/324 : ℝ) * (s-1)^4 + (1/1215 : ℝ) * (s-1)^5 + (-1/4374 : ℝ) * (s-1)^6 + (1/15309 : ℝ) * (s-1)^7 + (-1/52488 : ℝ) * (s-1)^8 + (1/177147 : ℝ) * (s-1)^9 + (-1/590490 : ℝ) * (s-1)^10 + (1/1948617 : ℝ) * (s-1)^11 + (-1/6377292 : ℝ) * (s-1)^12 + (-5/6377292 : ℝ) * (s-1)^13)/(s+1))
      = ((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t+1) - Real.log 2) := by
  have hderiv : ∀ x ∈ Set.Ioo (1:ℝ) t, HasDerivAt (fun s : ℝ => (37208734/68201595 : ℝ) * (s-1)^1 + (-14474869/272806380 : ℝ) * (s-1)^2 + (3448457/409209570 : ℝ) * (s-1)^3 + (-1764467/1091225520 : ℝ) * (s-1)^4 + (115309/341007975 : ℝ) * (s-1)^5 + (-14794/204604785 : ℝ) * (s-1)^6 + (27991/1909644660 : ℝ) * (s-1)^7 + (-1453/623557440 : ℝ) * (s-1)^8 + (-2/87687765 : ℝ) * (s-1)^9 + (19/64953900 : ℝ) * (s-1)^10 + (-1/4763286 : ℝ) * (s-1)^11 + (1/8503056 : ℝ) * (s-1)^12 + (-5/82904796 : ℝ) * (s-1)^13 + (-74417468/68201595 : ℝ) * Real.log (s + 1))
      (((1/3 : ℝ) * (x-1)^1 + (-1/18 : ℝ) * (x-1)^2 + (1/81 : ℝ) * (x-1)^3 + (-1/324 : ℝ) * (x-1)^4 + (1/1215 : ℝ) * (x-1)^5 + (-1/4374 : ℝ) * (x-1)^6 + (1/15309 : ℝ) * (x-1)^7 + (-1/52488 : ℝ) * (x-1)^8 + (1/177147 : ℝ) * (x-1)^9 + (-1/590490 : ℝ) * (x-1)^10 + (1/1948617 : ℝ) * (x-1)^11 + (-1/6377292 : ℝ) * (x-1)^12 + (-5/6377292 : ℝ) * (x-1)^13) / (x+1)) x := by
    intro x hx
    exact sig_dR x (by linarith [hx.1])
  have hcont : ContinuousOn (fun s : ℝ => (37208734/68201595 : ℝ) * (s-1)^1 + (-14474869/272806380 : ℝ) * (s-1)^2 + (3448457/409209570 : ℝ) * (s-1)^3 + (-1764467/1091225520 : ℝ) * (s-1)^4 + (115309/341007975 : ℝ) * (s-1)^5 + (-14794/204604785 : ℝ) * (s-1)^6 + (27991/1909644660 : ℝ) * (s-1)^7 + (-1453/623557440 : ℝ) * (s-1)^8 + (-2/87687765 : ℝ) * (s-1)^9 + (19/64953900 : ℝ) * (s-1)^10 + (-1/4763286 : ℝ) * (s-1)^11 + (1/8503056 : ℝ) * (s-1)^12 + (-5/82904796 : ℝ) * (s-1)^13 + (-74417468/68201595 : ℝ) * Real.log (s + 1)) (Set.Icc (1:ℝ) t) := by
    refine ContinuousOn.add (by fun_prop) (ContinuousOn.const_mul (ContinuousOn.log (by fun_prop) ?_) _)
    intro s hs
    have : (0:ℝ) < s + 1 := by linarith [hs.1]
    positivity
  have hint : IntervalIntegrable (fun s : ℝ => ((1/3 : ℝ) * (s-1)^1 + (-1/18 : ℝ) * (s-1)^2 + (1/81 : ℝ) * (s-1)^3 + (-1/324 : ℝ) * (s-1)^4 + (1/1215 : ℝ) * (s-1)^5 + (-1/4374 : ℝ) * (s-1)^6 + (1/15309 : ℝ) * (s-1)^7 + (-1/52488 : ℝ) * (s-1)^8 + (1/177147 : ℝ) * (s-1)^9 + (-1/590490 : ℝ) * (s-1)^10 + (1/1948617 : ℝ) * (s-1)^11 + (-1/6377292 : ℝ) * (s-1)^12 + (-5/6377292 : ℝ) * (s-1)^13)/(s+1)) volume (1:ℝ) t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have : (0:ℝ) < s + 1 := by linarith [hs.1]
    positivity
  have h := integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
  have hR1 : ((37208734/68201595 : ℝ) * (1-1)^1 + (-14474869/272806380 : ℝ) * (1-1)^2 + (3448457/409209570 : ℝ) * (1-1)^3 + (-1764467/1091225520 : ℝ) * (1-1)^4 + (115309/341007975 : ℝ) * (1-1)^5 + (-14794/204604785 : ℝ) * (1-1)^6 + (27991/1909644660 : ℝ) * (1-1)^7 + (-1453/623557440 : ℝ) * (1-1)^8 + (-2/87687765 : ℝ) * (1-1)^9 + (19/64953900 : ℝ) * (1-1)^10 + (-1/4763286 : ℝ) * (1-1)^11 + (1/8503056 : ℝ) * (1-1)^12 + (-5/82904796 : ℝ) * (1-1)^13) = 0 := by norm_num
  rw [hR1] at h
  rw [h]
  ring_nf

set_option maxHeartbeats 2000000 in
/-- Pointwise: `sigma0` dominates the reciprocal-normalised antiderivative. -/
private theorem sig_pt {t : ℝ} (ht : 1 ≤ t) (ht2 : t ≤ 8/5) :
    (1 - Wu04Integral.sigma 3 5 4)⁻¹ * (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))
      ≤ Wu04Integral.sigma0 t := by
  have hK : (0:ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hftc : (∫ s in (1:ℝ)..t, (Real.log ((s + 2) / 3) / (s + 1)) / (1 - Wu04Integral.sigma 3 5 4))
      = Wu04Integral.sigma0 t - Wu04Integral.sigma0 1 := by
    refine integral_eq_sub_of_hasDerivAt_of_le (a := (1:ℝ)) (b := t) (f := Wu04Integral.sigma0) (f' := fun s : ℝ => (Real.log ((s + 2) / 3) / (s + 1)) / (1 - Wu04Integral.sigma 3 5 4)) ht ?_ ?_ ?_
    · refine continuousOn_sigma0_Icc.mono (fun x hx => ⟨hx.1, by linarith [hx.2, ht2]⟩)
    · intro x hx
      exact sigma0_hasDerivAt hx.1 hK
    · refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div (ContinuousOn.div ?_ (by fun_prop) ?_) (by fun_prop) ?_
      · refine ContinuousOn.log (by fun_prop) ?_
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        have h2 : (0:ℝ) < (s + 2) / 3 := by linarith [hs.1]
        positivity
      · intro s hs
        rw [Set.uIcc_of_le ht] at hs
        have h2 : (0:ℝ) < s + 1 := by linarith [hs.1]
        positivity
      · intro s hs
        exact hK.ne'
  have hsig01 : Wu04Integral.sigma0 1 = 0 := by
    have h : Wu04Integral.sigma 3 (1+2) (1+1) = 0 := by
      rw [show (1:ℝ) + 2 = 3 by norm_num, show (1:ℝ) + 1 = 2 by norm_num]
      simp [Wu04Integral.sigma]
    simp only [Wu04Integral.sigma0, h, zero_div]
  rw [hsig01, sub_zero] at hftc
  have h1 : (1 - Wu04Integral.sigma 3 5 4)⁻¹ * (∫ s in (1:ℝ)..t, Real.log ((s + 2) / 3) / (s + 1))
      = Wu04Integral.sigma0 t := by
    rw [← hftc, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    rw [div_eq_inv_mul]
    ring
  have hpt : ∀ s ∈ Set.Icc (1:ℝ) t, ((1/3 : ℝ) * (s-1)^1 + (-1/18 : ℝ) * (s-1)^2 + (1/81 : ℝ) * (s-1)^3 + (-1/324 : ℝ) * (s-1)^4 + (1/1215 : ℝ) * (s-1)^5 + (-1/4374 : ℝ) * (s-1)^6 + (1/15309 : ℝ) * (s-1)^7 + (-1/52488 : ℝ) * (s-1)^8 + (1/177147 : ℝ) * (s-1)^9 + (-1/590490 : ℝ) * (s-1)^10 + (1/1948617 : ℝ) * (s-1)^11 + (-1/6377292 : ℝ) * (s-1)^12 + (-5/6377292 : ℝ) * (s-1)^13)/(s+1) ≤ Real.log ((s + 2) / 3) / (s + 1) := by
    intro s hs
    have hs1 : (1:ℝ) ≤ s := hs.1
    have hs2 : s ≤ 8/5 := le_trans hs.2 ht2
    have hle := sig_pp_le hs1 hs2
    have hs0 : (0:ℝ) < s + 1 := by linarith
    exact div_le_div_of_nonneg_right hle hs0.le
  have hcont1 : ContinuousOn (fun s : ℝ => ((1/3 : ℝ) * (s-1)^1 + (-1/18 : ℝ) * (s-1)^2 + (1/81 : ℝ) * (s-1)^3 + (-1/324 : ℝ) * (s-1)^4 + (1/1215 : ℝ) * (s-1)^5 + (-1/4374 : ℝ) * (s-1)^6 + (1/15309 : ℝ) * (s-1)^7 + (-1/52488 : ℝ) * (s-1)^8 + (1/177147 : ℝ) * (s-1)^9 + (-1/590490 : ℝ) * (s-1)^10 + (1/1948617 : ℝ) * (s-1)^11 + (-1/6377292 : ℝ) * (s-1)^12 + (-5/6377292 : ℝ) * (s-1)^13)/(s+1)) (Set.uIcc (1:ℝ) t) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have : (0:ℝ) < s + 1 := by linarith [hs.1]
    positivity
  have hcont2 : ContinuousOn (fun s : ℝ => Real.log ((s + 2) / 3) / (s + 1)) (Set.uIcc (1:ℝ) t) := by
    refine ContinuousOn.div (ContinuousOn.log (by fun_prop) ?_) (by fun_prop) ?_
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have h2 : (0:ℝ) < (s + 2) / 3 := by linarith [hs.1]
      positivity
    · intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have h2 : (0:ℝ) < s + 1 := by linarith [hs.1]
      positivity
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht hcont1.intervalIntegrable
    hcont2.intervalIntegrable hpt
  have hH := sig_Hform ht ht2
  calc (1 - Wu04Integral.sigma 3 5 4)⁻¹ * (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))
      = (1 - Wu04Integral.sigma 3 5 4)⁻¹ * (∫ s in (1:ℝ)..t, ((1/3 : ℝ) * (s-1)^1 + (-1/18 : ℝ) * (s-1)^2 + (1/81 : ℝ) * (s-1)^3 + (-1/324 : ℝ) * (s-1)^4 + (1/1215 : ℝ) * (s-1)^5 + (-1/4374 : ℝ) * (s-1)^6 + (1/15309 : ℝ) * (s-1)^7 + (-1/52488 : ℝ) * (s-1)^8 + (1/177147 : ℝ) * (s-1)^9 + (-1/590490 : ℝ) * (s-1)^10 + (1/1948617 : ℝ) * (s-1)^11 + (-1/6377292 : ℝ) * (s-1)^12 + (-5/6377292 : ℝ) * (s-1)^13)/(s+1)) := by rw [hH]
    _ ≤ (1 - Wu04Integral.sigma 3 5 4)⁻¹ * (∫ s in (1:ℝ)..t, Real.log ((s + 2) / 3) / (s + 1)) :=
        mul_le_mul_of_nonneg_left hmono (le_of_lt (inv_pos.mpr hK))
    _ = Wu04Integral.sigma0 t := h1

/-- `Ad` is `R t / t`, in the powers-of-`t` form. -/
private theorem sig_Adval {t : ℝ} (ht : 0 < t) :
    (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/t)) = (((-119759381636663/196617014193600 : ℝ) * t^0 + (3367019459/4910514840 : ℝ) * t^1 + (-303938903/3273676560 : ℝ) * t^2 + (99443843/4910514840 : ℝ) * t^3 + (-94939109/19642059360 : ℝ) * t^4 + (2362321/2728063800 : ℝ) * t^5 + (433241/3273676560 : ℝ) * t^6 + (-3076883/11457867960 : ℝ) * t^7 + (113183/623557440 : ℝ) * t^8 + (-7321/87687765 : ℝ) * t^9 + (96851/3507510600 : ℝ) * t^10 + (-1627/257217444 : ℝ) * t^11 + (23/25509168 : ℝ) * t^12 + (-5/82904796 : ℝ) * t^13)/t) := by
  rw [eq_div_iff (ne_of_gt ht)]
  have h2 : (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/t)) * t = t * (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1)) + (-119759381636663/196617014193600 : ℝ) := by field_simp
  rw [h2]
  ring

set_option maxHeartbeats 2000000 in
/-- Derivative of the antiderivative of `R t / t` in powers of `t`. -/
private theorem sig_Rderiv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * t^1 + ((-303938903/3273676560 : ℝ))/2 * t^2 + ((99443843/4910514840 : ℝ))/3 * t^3 + ((-94939109/19642059360 : ℝ))/4 * t^4 + ((2362321/2728063800 : ℝ))/5 * t^5 + ((433241/3273676560 : ℝ))/6 * t^6 + ((-3076883/11457867960 : ℝ))/7 * t^7 + ((113183/623557440 : ℝ))/8 * t^8 + ((-7321/87687765 : ℝ))/9 * t^9 + ((96851/3507510600 : ℝ))/10 * t^10 + ((-1627/257217444 : ℝ))/11 * t^11 + ((23/25509168 : ℝ))/12 * t^12 + ((-5/82904796 : ℝ))/13 * t^13 + (-119759381636663/196617014193600 : ℝ) * Real.log t) (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/t)) t := by
  have hw : HasDerivAt (fun t : ℝ => t) (1:ℝ) t := hasDerivAt_id t
  have hq1 : HasDerivAt (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * t^1) (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1)) t := by
    simpa using (hw.pow 1).const_mul (((3367019459/4910514840 : ℝ))/1)
  have hq2 : HasDerivAt (fun t : ℝ => ((-303938903/3273676560 : ℝ))/2 * t^2) (((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1)) t := by
    simpa using (hw.pow 2).const_mul (((-303938903/3273676560 : ℝ))/2)
  have hq3 : HasDerivAt (fun t : ℝ => ((99443843/4910514840 : ℝ))/3 * t^3) (((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1)) t := by
    simpa using (hw.pow 3).const_mul (((99443843/4910514840 : ℝ))/3)
  have hq4 : HasDerivAt (fun t : ℝ => ((-94939109/19642059360 : ℝ))/4 * t^4) (((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1)) t := by
    simpa using (hw.pow 4).const_mul (((-94939109/19642059360 : ℝ))/4)
  have hq5 : HasDerivAt (fun t : ℝ => ((2362321/2728063800 : ℝ))/5 * t^5) (((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1)) t := by
    simpa using (hw.pow 5).const_mul (((2362321/2728063800 : ℝ))/5)
  have hq6 : HasDerivAt (fun t : ℝ => ((433241/3273676560 : ℝ))/6 * t^6) (((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1)) t := by
    simpa using (hw.pow 6).const_mul (((433241/3273676560 : ℝ))/6)
  have hq7 : HasDerivAt (fun t : ℝ => ((-3076883/11457867960 : ℝ))/7 * t^7) (((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1)) t := by
    simpa using (hw.pow 7).const_mul (((-3076883/11457867960 : ℝ))/7)
  have hq8 : HasDerivAt (fun t : ℝ => ((113183/623557440 : ℝ))/8 * t^8) (((113183/623557440 : ℝ))/8 * (8 * t^7 * 1)) t := by
    simpa using (hw.pow 8).const_mul (((113183/623557440 : ℝ))/8)
  have hq9 : HasDerivAt (fun t : ℝ => ((-7321/87687765 : ℝ))/9 * t^9) (((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1)) t := by
    simpa using (hw.pow 9).const_mul (((-7321/87687765 : ℝ))/9)
  have hq10 : HasDerivAt (fun t : ℝ => ((96851/3507510600 : ℝ))/10 * t^10) (((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1)) t := by
    simpa using (hw.pow 10).const_mul (((96851/3507510600 : ℝ))/10)
  have hq11 : HasDerivAt (fun t : ℝ => ((-1627/257217444 : ℝ))/11 * t^11) (((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1)) t := by
    simpa using (hw.pow 11).const_mul (((-1627/257217444 : ℝ))/11)
  have hq12 : HasDerivAt (fun t : ℝ => ((23/25509168 : ℝ))/12 * t^12) (((23/25509168 : ℝ))/12 * (12 * t^11 * 1)) t := by
    simpa using (hw.pow 12).const_mul (((23/25509168 : ℝ))/12)
  have hq13 : HasDerivAt (fun t : ℝ => ((-5/82904796 : ℝ))/13 * t^13) (((-5/82904796 : ℝ))/13 * (13 * t^12 * 1)) t := by
    simpa using (hw.pow 13).const_mul (((-5/82904796 : ℝ))/13)
  have hlog : HasDerivAt (fun t : ℝ => Real.log t) (1/t) t := by
    simpa [one_div] using Real.hasDerivAt_log (ne_of_gt ht)
  have htot : HasDerivAt (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * t^1 + ((-303938903/3273676560 : ℝ))/2 * t^2 + ((99443843/4910514840 : ℝ))/3 * t^3 + ((-94939109/19642059360 : ℝ))/4 * t^4 + ((2362321/2728063800 : ℝ))/5 * t^5 + ((433241/3273676560 : ℝ))/6 * t^6 + ((-3076883/11457867960 : ℝ))/7 * t^7 + ((113183/623557440 : ℝ))/8 * t^8 + ((-7321/87687765 : ℝ))/9 * t^9 + ((96851/3507510600 : ℝ))/10 * t^10 + ((-1627/257217444 : ℝ))/11 * t^11 + ((23/25509168 : ℝ))/12 * t^12 + ((-5/82904796 : ℝ))/13 * t^13 + (-119759381636663/196617014193600 : ℝ) * Real.log t) (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/t)) t :=
    hq1 |>.add hq2 |>.add hq3 |>.add hq4 |>.add hq5 |>.add hq6 |>.add hq7 |>.add hq8 |>.add hq9 |>.add hq10 |>.add hq11 |>.add hq12 |>.add hq13 |>.add (hlog.const_mul (-119759381636663/196617014193600 : ℝ))
  exact htot

/-- `∫_1^(8/5) R t / t` in closed form. -/
private theorem sig_Rint :
    (∫ t in (1:ℝ)..(8/5:ℝ), ((-119759381636663/196617014193600 : ℝ) * t^0 + (3367019459/4910514840 : ℝ) * t^1 + (-303938903/3273676560 : ℝ) * t^2 + (99443843/4910514840 : ℝ) * t^3 + (-94939109/19642059360 : ℝ) * t^4 + (2362321/2728063800 : ℝ) * t^5 + (433241/3273676560 : ℝ) * t^6 + (-3076883/11457867960 : ℝ) * t^7 + (113183/623557440 : ℝ) * t^8 + (-7321/87687765 : ℝ) * t^9 + (96851/3507510600 : ℝ) * t^10 + (-1627/257217444 : ℝ) * t^11 + (23/25509168 : ℝ) * t^12 + (-5/82904796 : ℝ) * t^13)/t) = (9090282835336627687263257/25626774896848125000000000 : ℝ) + (-119759381636663/196617014193600 : ℝ) * Real.log (8/5) := by
  have hderiv : ∀ x ∈ Set.Ioo (1:ℝ) (8/5), HasDerivAt (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * t^1 + ((-303938903/3273676560 : ℝ))/2 * t^2 + ((99443843/4910514840 : ℝ))/3 * t^3 + ((-94939109/19642059360 : ℝ))/4 * t^4 + ((2362321/2728063800 : ℝ))/5 * t^5 + ((433241/3273676560 : ℝ))/6 * t^6 + ((-3076883/11457867960 : ℝ))/7 * t^7 + ((113183/623557440 : ℝ))/8 * t^8 + ((-7321/87687765 : ℝ))/9 * t^9 + ((96851/3507510600 : ℝ))/10 * t^10 + ((-1627/257217444 : ℝ))/11 * t^11 + ((23/25509168 : ℝ))/12 * t^12 + ((-5/82904796 : ℝ))/13 * t^13 + (-119759381636663/196617014193600 : ℝ) * Real.log t) (((3367019459/4910514840 : ℝ))/1 * (1 * x^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * x^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * x^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * x^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * x^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * x^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * x^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * x^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * x^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * x^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * x^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * x^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * x^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/x)) x := by
    intro x hx
    exact (sig_Rderiv x (by linarith [hx.1]))
  have hcont : ContinuousOn (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * t^1 + ((-303938903/3273676560 : ℝ))/2 * t^2 + ((99443843/4910514840 : ℝ))/3 * t^3 + ((-94939109/19642059360 : ℝ))/4 * t^4 + ((2362321/2728063800 : ℝ))/5 * t^5 + ((433241/3273676560 : ℝ))/6 * t^6 + ((-3076883/11457867960 : ℝ))/7 * t^7 + ((113183/623557440 : ℝ))/8 * t^8 + ((-7321/87687765 : ℝ))/9 * t^9 + ((96851/3507510600 : ℝ))/10 * t^10 + ((-1627/257217444 : ℝ))/11 * t^11 + ((23/25509168 : ℝ))/12 * t^12 + ((-5/82904796 : ℝ))/13 * t^13 + (-119759381636663/196617014193600 : ℝ) * Real.log t) (Set.Icc (1:ℝ) (8/5)) := by
    refine ContinuousOn.add (by fun_prop) ?_
    refine ContinuousOn.const_mul (ContinuousOn.log ?_ ?_) _
    · fun_prop
    · intro x hx
      have : (0:ℝ) < x := by linarith [hx.1]
      positivity
  have hint : IntervalIntegrable (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/t)) volume (1:ℝ) (8/5) := by
    have hpoly : ContinuousOn (fun t : ℝ => ((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1)) (Set.uIcc (1:ℝ) (8/5)) := by fun_prop
    have hinv : ContinuousOn (fun t : ℝ => (1:ℝ)/t) (Set.uIcc (1:ℝ) (8/5)) := by
      refine continuousOn_const.div continuousOn_id ?_
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
      have hx0 : (0:ℝ) < x := by linarith [hx.1]
      exact hx0.ne'
    have hsum : ContinuousOn (fun t : ℝ => (((3367019459/4910514840 : ℝ))/1 * (1 * t^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * t^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * t^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * t^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * t^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * t^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * t^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * t^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * t^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * t^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * t^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * t^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * t^12 * 1)) + (-119759381636663/196617014193600 : ℝ) * (1/t)) (Set.uIcc (1:ℝ) (8/5)) := by
      exact hpoly.add (hinv.const_mul _)
    exact hsum.intervalIntegrable
  have h := integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (1:ℝ) ≤ 8/5) hcont hderiv hint
  have heq : (∫ x in (1:ℝ)..(8/5:ℝ), (((3367019459/4910514840 : ℝ))/1 * (1 * x^0 * 1) + ((-303938903/3273676560 : ℝ))/2 * (2 * x^1 * 1) + ((99443843/4910514840 : ℝ))/3 * (3 * x^2 * 1) + ((-94939109/19642059360 : ℝ))/4 * (4 * x^3 * 1) + ((2362321/2728063800 : ℝ))/5 * (5 * x^4 * 1) + ((433241/3273676560 : ℝ))/6 * (6 * x^5 * 1) + ((-3076883/11457867960 : ℝ))/7 * (7 * x^6 * 1) + ((113183/623557440 : ℝ))/8 * (8 * x^7 * 1) + ((-7321/87687765 : ℝ))/9 * (9 * x^8 * 1) + ((96851/3507510600 : ℝ))/10 * (10 * x^9 * 1) + ((-1627/257217444 : ℝ))/11 * (11 * x^10 * 1) + ((23/25509168 : ℝ))/12 * (12 * x^11 * 1) + ((-5/82904796 : ℝ))/13 * (13 * x^12 * 1) + (-119759381636663/196617014193600 : ℝ) * (1/x))) = (∫ x in (1:ℝ)..(8/5:ℝ), ((-119759381636663/196617014193600 : ℝ) * x^0 + (3367019459/4910514840 : ℝ) * x^1 + (-303938903/3273676560 : ℝ) * x^2 + (99443843/4910514840 : ℝ) * x^3 + (-94939109/19642059360 : ℝ) * x^4 + (2362321/2728063800 : ℝ) * x^5 + (433241/3273676560 : ℝ) * x^6 + (-3076883/11457867960 : ℝ) * x^7 + (113183/623557440 : ℝ) * x^8 + (-7321/87687765 : ℝ) * x^9 + (96851/3507510600 : ℝ) * x^10 + (-1627/257217444 : ℝ) * x^11 + (23/25509168 : ℝ) * x^12 + (-5/82904796 : ℝ) * x^13)/x) := by
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
    exact sig_Adval (by linarith [hx.1])
  rw [heq] at h
  rw [h]
  have hl1 : (Real.log (1:ℝ)) = 0 := Real.log_one
  rw [hl1]
  have hArith : ((((3367019459/4910514840 : ℝ))/1 * (8/5)^1 + ((-303938903/3273676560 : ℝ))/2 * (8/5)^2 + ((99443843/4910514840 : ℝ))/3 * (8/5)^3 + ((-94939109/19642059360 : ℝ))/4 * (8/5)^4 + ((2362321/2728063800 : ℝ))/5 * (8/5)^5 + ((433241/3273676560 : ℝ))/6 * (8/5)^6 + ((-3076883/11457867960 : ℝ))/7 * (8/5)^7 + ((113183/623557440 : ℝ))/8 * (8/5)^8 + ((-7321/87687765 : ℝ))/9 * (8/5)^9 + ((96851/3507510600 : ℝ))/10 * (8/5)^10 + ((-1627/257217444 : ℝ))/11 * (8/5)^11 + ((23/25509168 : ℝ))/12 * (8/5)^12 + ((-5/82904796 : ℝ))/13 * (8/5)^13) : ℝ) - ((((3367019459/4910514840 : ℝ))/1 + ((-303938903/3273676560 : ℝ))/2 + ((99443843/4910514840 : ℝ))/3 + ((-94939109/19642059360 : ℝ))/4 + ((2362321/2728063800 : ℝ))/5 + ((433241/3273676560 : ℝ))/6 + ((-3076883/11457867960 : ℝ))/7 + ((113183/623557440 : ℝ))/8 + ((-7321/87687765 : ℝ))/9 + ((96851/3507510600 : ℝ))/10 + ((-1627/257217444 : ℝ))/11 + ((23/25509168 : ℝ))/12 + ((-5/82904796 : ℝ))/13) : ℝ) = (9090282835336627687263257/25626774896848125000000000 : ℝ) := by norm_num
  linarith [hArith]

set_option maxHeartbeats 4000000 in
/-- `log (8/5)` to 26 digits. -/
private theorem sig_l85 : (80752841251764781233160413035188102394395285132494778848/171813229147522523159153424328145947783553385227499601975 : ℝ) ≤ Real.log (8/5) ∧ Real.log (8/5) ≤ (1292045460028236499730566653672435489453362688289771292973/2749011666360360370546454789250335164536854163639993631600 : ℝ) := by
  have h := log_enclosure (y := (8/5 : ℝ)) (x := (3/13 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 20
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
/-- `log (23/10)` to 16 digits. -/
private theorem sig_l2310 : (18017409602165655690414368259147356262255238791644295489603193911609088/21631903296573063916268594064155022941407094271396708525555536811264975 : ℝ) ≤ Real.log (23/10) ∧ Real.log (23/10) ≤ (72069638408662628058666118691434012564422970026412726273497379498202737/86527613186292255665074376256620091765628377085586834102222147245059900 : ℝ) := by
  have h := log_enclosure (y := (23/10 : ℝ)) (x := (13/33 : ℝ)) (by norm_num) (by norm_num) (by norm_num) 20
  constructor
  · refine le_trans ?_ h.1
    norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_
    norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
/-- `∫_1^(8/5) log (t+1)/t`: 16 series terms about `13/10`, ratio `3/23`. -/
private theorem sig_Ilog :
    (1163696657142486593121419931743811134607523267169926424705547144901030989213661004237410503033522678471941361101329431865700740058886056533514849497/3020157226998955676703570663174555224007280291931828319074100359190246418162733004955460959295651561934519028838094804794124949883181543391868280000 : ℝ) ≤ ∫ t in (1:ℝ)..(8/5:ℝ), Real.log (t + 1)/t ∧
    (∫ t in (1:ℝ)..(8/5:ℝ), Real.log (t + 1)/t) ≤ (4654786628569958676647943825048634499924325928963011519249621586794593028881948311659036457150966926763748939666413848579064765271968417186997127013/12080628907995822706814282652698220896029121167727313276296401436760985672650932019821843837182606247738076115352379219176499799532726173567473120000 : ℝ) := by
  have hxr : ∀ t ∈ Set.Icc (1:ℝ) (8/5), |(t - (13/10 : ℝ)) / (23/10 : ℝ)| ≤ (3/23 : ℝ) := by
    intro t ht
    have h1 : |t - (13/10 : ℝ)| ≤ (3/10 : ℝ) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < (23/10 : ℝ))]
    have h2 : |t - (13/10 : ℝ)| / (23/10 : ℝ) ≤ (3/10 : ℝ)/(23/10 : ℝ) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((3/10 : ℝ)/(23/10 : ℝ)) ≤ (3/23 : ℝ) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := (1:ℝ)) (b := (8/5:ℝ)) (γ := (1:ℝ))
    (c := (13/10 : ℝ)) (σ := (23/10 : ℝ)) (r := (3/23 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 16
  have hclosed : Real.log ((23/10 : ℝ)) * Real.log ((8/5 : ℝ) / (1:ℝ)) +
      ∑ i ∈ Finset.range 16, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((23/10 : ℝ)) ^ (i + 1))) *
        (∫ t in (1:ℝ)..(8/5:ℝ), (t - (13/10 : ℝ)) ^ (i + 1) / t) =
      (Real.log ((23/10 : ℝ)) + (-283179732294652475180824523/339991921445354565098397840 : ℝ)) * Real.log (8/5) + (35514925641976726779762267236/92173226536841644908863564415 : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := (1:ℝ)) (b := (8/5:ℝ)) (m := (13/10:ℝ)) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((3/23 : ℝ)) ^ (16 + 1) / (1 - (3/23 : ℝ))) = ((3/23:ℝ)^17/(1-(3/23:ℝ))) := rfl
  have hEpos : (0:ℝ) ≤ ((3/23:ℝ)^17/(1-(3/23:ℝ))) := by positivity
  have hl85 := sig_l85.1
  have h85u := sig_l85.2
  have hl2310 := sig_l2310.1
  have h2310u := sig_l2310.2
  have hDl : (716802320246546777631997875210985827463156465672176846685417518626839938673139107221941/92285242064395201739680505407615641079041110166827466270374330352727030205328121753307437200 : ℝ) ≤ Real.log (23/10) + (-283179732294652475180824523/339991921445354565098397840 : ℝ) := by linarith [hl2310]
  have hDu : Real.log (23/10) + (-283179732294652475180824523/339991921445354565098397840 : ℝ) ≤ (716802320252196254221962257844695222057324087293768534882747729115207480339208393304721/92285242064395201739680505407615641079041110166827466270374330352727030205328121753307437200 : ℝ) := by linarith [h2310u]
  have hDlpos : (0:ℝ) ≤ (716802320246546777631997875210985827463156465672176846685417518626839938673139107221941/92285242064395201739680505407615641079041110166827466270374330352727030205328121753307437200 : ℝ) := by norm_num
  have hDupos : (0:ℝ) ≤ (716802320252196254221962257844695222057324087293768534882747729115207480339208393304721/92285242064395201739680505407615641079041110166827466270374330352727030205328121753307437200 : ℝ) := by norm_num
  have hl85pos : (0:ℝ) ≤ Real.log (8/5) := by linarith [hl85]
  have hprod : ((716802320246546777631997875210985827463156465672176846685417518626839938673139107221941/92285242064395201739680505407615641079041110166827466270374330352727030205328121753307437200 : ℝ)) * ((80752841251764781233160413035188102394395285132494778848/171813229147522523159153424328145947783553385227499601975 : ℝ)) ≤ (Real.log (23/10) + (-283179732294652475180824523/339991921445354565098397840 : ℝ)) * Real.log (8/5) :=
    mul_le_mul hDl hl85 (by norm_num) (by linarith [hDl, hDlpos])
  have hEup : ((3/23:ℝ)^17/(1-(3/23:ℝ))) * Real.log (8/5) ≤ (166854961311456446177754833737622867714992038463859256007253974599/337172351559002487646717611727809130420943934566815331608315127742124879135352000 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left h85u hEpos
    have h2 : ((3/23:ℝ)^17/(1-(3/23:ℝ))) * ((1292045460028236499730566653672435489453362688289771292973/2749011666360360370546454789250335164536854163639993631600 : ℝ)) ≤ (166854961311456446177754833737622867714992038463859256007253974599/337172351559002487646717611727809130420943934566815331608315127742124879135352000 : ℝ) := by norm_num
    linarith [h1, h2]
  have hC0lo : (1163696657142486593121419931743811134607523267169926424705547144901030989213661004237410503033522678471941361101329431865700740058886056533514849497/3020157226998955676703570663174555224007280291931828319074100359190246418162733004955460959295651561934519028838094804794124949883181543391868280000 : ℝ) ≤ (Real.log (23/10) + (-283179732294652475180824523/339991921445354565098397840 : ℝ)) * Real.log (8/5) + (35514925641976726779762267236/92173226536841644908863564415 : ℝ) - ((3/23:ℝ)^17/(1-(3/23:ℝ))) * Real.log (8/5) := by
    linarith [hprod, hEup]
  have hC0hi : (Real.log (23/10) + (-283179732294652475180824523/339991921445354565098397840 : ℝ)) * Real.log (8/5) + (35514925641976726779762267236/92173226536841644908863564415 : ℝ) + ((3/23:ℝ)^17/(1-(3/23:ℝ))) * Real.log (8/5) ≤ (4654786628569958676647943825048634499924325928963011519249621586794593028881948311659036457150966926763748939666413848579064765271968417186997127013/12080628907995822706814282652698220896029121167727313276296401436760985672650932019821843837182606247738076115352379219176499799532726173567473120000 : ℝ) := by
    have hprod2 : (Real.log (23/10) + (-283179732294652475180824523/339991921445354565098397840 : ℝ)) * Real.log (8/5) ≤ ((716802320252196254221962257844695222057324087293768534882747729115207480339208393304721/92285242064395201739680505407615641079041110166827466270374330352727030205328121753307437200 : ℝ)) * ((1292045460028236499730566653672435489453362688289771292973/2749011666360360370546454789250335164536854163639993631600 : ℝ)) :=
      mul_le_mul hDu h85u hl85pos hDupos
    have hEup2 : ((3/23:ℝ)^17/(1-(3/23:ℝ))) * Real.log (8/5) ≤ (166854961311456446177754833737622867714992038463859256007253974599/337172351559002487646717611727809130420943934566815331608315127742124879135352000 : ℝ) := hEup
    linarith [hprod2, hEup2]
  constructor
  · have hle := (abs_le.mp h).1
    linarith [hle, hC0lo]
  · have hle := (abs_le.mp h).2
    linarith [hle, hC0hi]

set_option maxHeartbeats 4000000 in
/-- `∫_1^(8/5) (R t + C log ((t+1)/2))/t` in closed form. -/
private theorem sig_Hint :
    (∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t)
      = (9090282835336627687263257/25626774896848125000000000 : ℝ) + (-119759381636663/196617014193600 : ℝ) * Real.log (8/5) + (-74417468/68201595 : ℝ) * (∫ t in (1:ℝ)..(8/5:ℝ), Real.log (t + 1)/t) - (-74417468/68201595 : ℝ) * Real.log 2 * Real.log (8/5) := by
  have hIA : IntervalIntegrable (fun t : ℝ => ((-119759381636663/196617014193600 : ℝ) * t^0 + (3367019459/4910514840 : ℝ) * t^1 + (-303938903/3273676560 : ℝ) * t^2 + (99443843/4910514840 : ℝ) * t^3 + (-94939109/19642059360 : ℝ) * t^4 + (2362321/2728063800 : ℝ) * t^5 + (433241/3273676560 : ℝ) * t^6 + (-3076883/11457867960 : ℝ) * t^7 + (113183/623557440 : ℝ) * t^8 + (-7321/87687765 : ℝ) * t^9 + (96851/3507510600 : ℝ) * t^10 + (-1627/257217444 : ℝ) * t^11 + (23/25509168 : ℝ) * t^12 + (-5/82904796 : ℝ) * t^13)/t) volume (1:ℝ) (8/5) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
    exact (by linarith [hx.1] : (0:ℝ) < x).ne'
  have hIB : IntervalIntegrable (fun t : ℝ => Real.log (t + 1)/t) volume (1:ℝ) (8/5) :=
    log_succ_div_integrable_exp (a := (1:ℝ)) (b := (8/5:ℝ)) (by norm_num) (by norm_num)
  have hIC : IntervalIntegrable (fun t : ℝ => (1:ℝ)/t) volume (1:ℝ) (8/5) :=
    inv_integrable_exp (by norm_num) (by norm_num)
  have hpt : ∀ t ∈ Set.uIcc (1:ℝ) (8/5), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t = ((-119759381636663/196617014193600 : ℝ) * t^0 + (3367019459/4910514840 : ℝ) * t^1 + (-303938903/3273676560 : ℝ) * t^2 + (99443843/4910514840 : ℝ) * t^3 + (-94939109/19642059360 : ℝ) * t^4 + (2362321/2728063800 : ℝ) * t^5 + (433241/3273676560 : ℝ) * t^6 + (-3076883/11457867960 : ℝ) * t^7 + (113183/623557440 : ℝ) * t^8 + (-7321/87687765 : ℝ) * t^9 + (96851/3507510600 : ℝ) * t^10 + (-1627/257217444 : ℝ) * t^11 + (23/25509168 : ℝ) * t^12 + (-5/82904796 : ℝ) * t^13)/t + (-74417468/68201595 : ℝ) * (Real.log (t + 1)/t) - (-74417468/68201595 : ℝ) * Real.log 2 * (1/t) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0:ℝ) < t).ne'
    field_simp
    try ring
  have key : (∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t) = (∫ t in (1:ℝ)..(8/5:ℝ), ((-119759381636663/196617014193600 : ℝ) * t^0 + (3367019459/4910514840 : ℝ) * t^1 + (-303938903/3273676560 : ℝ) * t^2 + (99443843/4910514840 : ℝ) * t^3 + (-94939109/19642059360 : ℝ) * t^4 + (2362321/2728063800 : ℝ) * t^5 + (433241/3273676560 : ℝ) * t^6 + (-3076883/11457867960 : ℝ) * t^7 + (113183/623557440 : ℝ) * t^8 + (-7321/87687765 : ℝ) * t^9 + (96851/3507510600 : ℝ) * t^10 + (-1627/257217444 : ℝ) * t^11 + (23/25509168 : ℝ) * t^12 + (-5/82904796 : ℝ) * t^13)/t) + ((-74417468/68201595 : ℝ)) * (∫ t in (1:ℝ)..(8/5:ℝ), Real.log (t + 1)/t) - ((-74417468/68201595 : ℝ)) * Real.log 2 * (∫ t in (1:ℝ)..(8/5:ℝ), (1:ℝ)/t) := by
    rw [intervalIntegral.integral_congr hpt]
    rw [intervalIntegral.integral_sub (hIA.add (hIB.const_mul _)) (hIC.const_mul _)]
    rw [intervalIntegral.integral_add hIA (hIB.const_mul _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [key, sig_Rint, integral_one_div_exp (by norm_num) (by norm_num)]
  norm_num
  try ring

set_option maxHeartbeats 4000000 in
/-- The `sigma0` term of row 4 over the left half panel `[1, 8/5]`. -/
private theorem sig_int_lb :
    (8415742/10000000000 : ℝ) ≤ ∫ t in (1:ℝ)..(8/5:ℝ), Wu04Integral.sigma0 t / (5*t) := by
  have hK : (0:ℝ) < 1 - Wu04Integral.sigma 3 5 4 := by linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - Wu04Integral.sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
    linarith [sigma_3_5_4_bounds_exact.1]
  have hinv : (165661317/200000000 : ℝ)⁻¹ ≤ (1 - Wu04Integral.sigma 3 5 4)⁻¹ := by
    rw [show ((165661317/200000000 : ℝ)⁻¹) = 1/(165661317/200000000 : ℝ) from by ring,
      show ((1 - Wu04Integral.sigma 3 5 4)⁻¹) = 1/(1 - Wu04Integral.sigma 3 5 4) from by ring]
    exact one_div_le_one_div_of_le hK hKhi
  have hpt : ∀ t ∈ Set.Icc (1:ℝ) (8/5), ((1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))))/(5*t) ≤ Wu04Integral.sigma0 t/(5*t) := by
    intro t ht
    have hp := sig_pt ht.1 ht.2
    have h5 : (0:ℝ) < 5*t := by linarith [ht.1]
    exact div_le_div_of_nonneg_right hp h5.le
  have hI1 : IntervalIntegrable (fun t : ℝ => ((1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))))/(5*t)) volume (1:ℝ) (8/5) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (ContinuousOn.const_mul ?_ _) (by fun_prop) ?_
    · refine ContinuousOn.add (by fun_prop) (ContinuousOn.const_mul (ContinuousOn.sub (ContinuousOn.log ?_ ?_) continuousOn_const) _)
      · fun_prop
      · intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
        exact (by linarith [hx.1] : (0:ℝ) < x + 1).ne'
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
      exact (by linarith [hx.1] : (0:ℝ) < 5*x).ne'
  have hI2 : IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t/(5*t)) volume (1:ℝ) (8/5) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.div (continuousOn_sigma0_Icc.mono ?_) (by fun_prop) ?_
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
      exact ⟨hx.1, by linarith [hx.2]⟩
    · intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at hx
      exact (by linarith [hx.1] : (0:ℝ) < 5*x).ne'
  have hmono := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (1:ℝ) ≤ 8/5) hI1 hI2 hpt
  have e1 : (∫ t in (1:ℝ)..(8/5:ℝ), ((1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))))/(5*t))
      = (1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((1/5) * (∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t)) := by
    have h1 : (∫ t in (1:ℝ)..(8/5:ℝ), (1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((1/5) * ((((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t)))
        = (1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((1/5) * (∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← h1]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 8/5)] at ht
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0:ℝ) < t).ne'
    field_simp
    try ring
  rw [e1] at hmono
  have hV := sig_Hint
  have hIl := sig_Ilog.1
  have hIu := sig_Ilog.2
  have h85l := sig_l85.1
  have h85u := sig_l85.2
  have h2l := b9_log_two_tight.1
  have h2u := b9_log_two_tight.2
  have hid : (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ) = (9090282835336627687263257/25626774896848125000000000 : ℝ) + (-119759381636663/196617014193600 : ℝ) * (1292045460028236499730566653672435489453362688289771292973/2749011666360360370546454789250335164536854163639993631600 : ℝ) + (-74417468/68201595 : ℝ) * (4654786628569958676647943825048634499924325928963011519249621586794593028881948311659036457150966926763748939666413848579064765271968417186997127013/12080628907995822706814282652698220896029121167727313276296401436760985672650932019821843837182606247738076115352379219176499799532726173567473120000 : ℝ) - (-74417468/68201595 : ℝ) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) * (80752841251764781233160413035188102394395285132494778848/171813229147522523159153424328145947783553385227499601975 : ℝ) := by norm_num
  have hVlo : (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ) ≤ ∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t := by
    rw [hV]
    have h1 : (-119759381636663/196617014193600 : ℝ) * (1292045460028236499730566653672435489453362688289771292973/2749011666360360370546454789250335164536854163639993631600 : ℝ) ≤ (-119759381636663/196617014193600 : ℝ) * Real.log (8/5) :=
      mul_le_mul_of_nonpos_left h85u (by norm_num)
    have h2b : (-74417468/68201595 : ℝ) * (∫ t in (1:ℝ)..(8/5:ℝ), Real.log (t + 1)/t) ≥ (-74417468/68201595 : ℝ) * (4654786628569958676647943825048634499924325928963011519249621586794593028881948311659036457150966926763748939666413848579064765271968417186997127013/12080628907995822706814282652698220896029121167727313276296401436760985672650932019821843837182606247738076115352379219176499799532726173567473120000 : ℝ) :=
      mul_le_mul_of_nonpos_left hIu (by norm_num)
    have hA : (0:ℝ) ≤ -(-74417468/68201595 : ℝ) := by norm_num
    have h31 : (-(-74417468/68201595 : ℝ)) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) ≤ (-(-74417468/68201595 : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_left h2l hA
    have h3 : (-(-74417468/68201595 : ℝ)) * (346573590279972654708616060729/500000000000000000000000000000 : ℝ) * (80752841251764781233160413035188102394395285132494778848/171813229147522523159153424328145947783553385227499601975 : ℝ) ≤ (-(-74417468/68201595 : ℝ)) * Real.log 2 * Real.log (8/5) :=
      mul_le_mul h31 h85l (by norm_num) (by linarith [h31, hA])
    linarith [h1, h2b, h3, hid]
  have hfin : (8415742/10000000000 : ℝ) ≤ (1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((1/5) * (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ)) := by
    have hpos : (0:ℝ) < (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ) := by norm_num
    have h1 : (1/5) * ((165661317/200000000 : ℝ)⁻¹ * (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ)) ≤ (1/5) * ((1 - Wu04Integral.sigma 3 5 4)⁻¹ * (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hpos.le) (by norm_num)
    have h2 : (8415742/10000000000 : ℝ) ≤ (1/5) * ((165661317/200000000 : ℝ)⁻¹ * (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ)) := by norm_num
    linarith [h1, h2]
  have hposinv : (0:ℝ) < (1 - Wu04Integral.sigma 3 5 4)⁻¹ := inv_pos.mpr hK
  have ha : (1/5) * (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ) ≤ (1/5) * (∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t) :=
    mul_le_mul_of_nonneg_left hVlo (by norm_num)
  have hmul : (1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((1/5) * (22785630701448715157483343804663945034659553469932953261910483039641896402587692845499203140058288122528340356271505550442074712604580169963411356281073501479171037104078572022433/6537436573284609195096050289326810512713438715292021958377181103342334677984764859527269135728798022818069539111127470278927213738438926124347283781215332031250000000000000000000000 : ℝ)) ≤ (1 - Wu04Integral.sigma 3 5 4)⁻¹ * ((1/5) * (∫ t in (1:ℝ)..(8/5:ℝ), (((37208734/68201595 : ℝ) * (t-1)^1 + (-14474869/272806380 : ℝ) * (t-1)^2 + (3448457/409209570 : ℝ) * (t-1)^3 + (-1764467/1091225520 : ℝ) * (t-1)^4 + (115309/341007975 : ℝ) * (t-1)^5 + (-14794/204604785 : ℝ) * (t-1)^6 + (27991/1909644660 : ℝ) * (t-1)^7 + (-1453/623557440 : ℝ) * (t-1)^8 + (-2/87687765 : ℝ) * (t-1)^9 + (19/64953900 : ℝ) * (t-1)^10 + (-1/4763286 : ℝ) * (t-1)^11 + (1/8503056 : ℝ) * (t-1)^12 + (-5/82904796 : ℝ) * (t-1)^13) + (-74417468/68201595 : ℝ) * (Real.log (t + 1) - Real.log 2))/t)) :=
    mul_le_mul_of_nonneg_left ha hposinv.le
  linarith [hmono, hfin, hmul]

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15: the kernel of row 4 is interval integrable on the panel
`[1, 11/5]`; it is a finite sum of window indicators times continuous functions and the
continuous term `σ₀(t)`. MEDIUM. -/
theorem leaf_integrable :
    IntervalIntegrable (tableKernel 3) volume (1 : ℝ) (11/5 : ℝ) := by
  have h := LeanLab.ChenDoubleSieve.Burst8P2.table_kernel_integrable 3
  apply h.mono_set
  exact Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) (by rw [Set.mem_uIcc]; norm_num)

/-- LEAF: Wu 2004 display 7.1, kernel Xi2 of display 3.22, page 15, left half panel `[1, 8/5]` of `a_{4,1}`:
quadrature value 0.028980830855, stated bound leaves 2.37e-08. HARD. -/
theorem leaf_left :
    (28980807159/1000000000000 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), tableKernel 3 t := by
  sorry



set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a : ((69314718055994530941/100000000000000000000 : ℝ)) ≤ log ((2 : ℝ)) ∧ log ((2 : ℝ)) ≤ ((34657359027997265471/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((2 : ℝ))) (x := ((1/3 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx0941c354 : ((-3506890789400140833/50000000000000000000 : ℝ)) ≤ log ((62500/67041 : ℝ)) ∧ log ((62500/67041 : ℝ)) ≤ ((-1402756315760056333/20000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((1:ℝ) / ((62500/67041 : ℝ)))) (x := ((4541/129541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 50
  have h1 : log ((62500/67041 : ℝ)) = -log ((1:ℝ) / ((62500/67041 : ℝ))) := by
    rw [show ((1:ℝ) / ((62500/67041 : ℝ))) = ((62500/67041 : ℝ))⁻¹ by field_simp]
    rw [Real.log_inv]
    ring
  constructor <;> rw [h1] <;> linarith [h.1, h.2]

set_option maxHeartbeats 4000000 in
private theorem lgx59b05e09 : ((28141245943818553129/100000000000000000000 : ℝ)) ≤ log ((53/40 : ℝ)) ∧ log ((53/40 : ℝ)) ≤ ((2814124594381855313/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((53/40 : ℝ))) (x := ((13/93 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx0674e18e : ((3704127168034908451/100000000000000000000 : ℝ)) ≤ log ((55/53 : ℝ)) ∧ log ((55/53 : ℝ)) ≤ ((926031792008727113/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((55/53 : ℝ))) (x := ((1/54 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx33eed911 : ((40546510810816438197/100000000000000000000 : ℝ)) ≤ log ((3/2 : ℝ)) ∧ log ((3/2 : ℝ)) ≤ ((20273255405408219099/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3/2 : ℝ))) (x := ((1/5 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxf0b830ac : ((158711050055000961211/100000000000000000000 : ℝ)) ≤ log ((3056/625 : ℝ)) ∧ log ((3056/625 : ℝ)) ≤ ((39677762513750240303/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((3056/625 : ℝ))) (x := ((2431/3681 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgx171b6d42 : ((1402756315760056333/20000000000000000000 : ℝ)) ≤ log ((67041/62500 : ℝ)) ∧ log ((67041/62500 : ℝ)) ≤ ((3506890789400140833/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((67041/62500 : ℝ))) (x := ((4541/129541 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxbdd432a4 : ((105082162483176122149/100000000000000000000 : ℝ)) ≤ log ((143/50 : ℝ)) ∧ log ((143/50 : ℝ)) ≤ ((2101643249663522443/2000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((143/50 : ℝ))) (x := ((93/193 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxa47e4dd1 : ((28141245943818553129/100000000000000000000 : ℝ)) ≤ log ((((53/25 : ℝ)) / ((8/5 : ℝ)))) ∧ log ((((53/25 : ℝ)) / ((8/5 : ℝ)))) ≤ ((2814124594381855313/10000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((53/25 : ℝ)) / ((8/5 : ℝ))))) (x := ((13/93 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a0 : ((23111172096338662927/100000000000000000000 : ℝ)) ≤ log ((63/50 : ℝ)) ∧ log ((63/50 : ℝ)) ≤ ((1444448256021166433/6250000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((63/50 : ℝ))) (x := ((13/113 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a1 : ((23111172096338662927/100000000000000000000 : ℝ)) ≤ log ((((63/25 : ℝ)) / ((2 : ℝ)))) ∧ log ((((63/25 : ℝ)) / ((2 : ℝ)))) ≤ ((1444448256021166433/6250000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((63/25 : ℝ)) / ((2 : ℝ))))) (x := ((13/113 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a2 : ((115057202759882074497/100000000000000000000 : ℝ)) ≤ log ((79/25 : ℝ)) ∧ log ((79/25 : ℝ)) ≤ ((57528601379941037249/50000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((79/25 : ℝ))) (x := ((27/52 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
private theorem lgxca9a4b7a3 : ((3704127168034908451/100000000000000000000 : ℝ)) ≤ log ((((11/5 : ℝ)) / ((53/25 : ℝ)))) ∧ log ((((11/5 : ℝ)) / ((53/25 : ℝ)))) ≤ ((926031792008727113/25000000000000000000 : ℝ)) := by
  have h := log_enclosure (y := ((((11/5 : ℝ)) / ((53/25 : ℝ))))) (x := ((1/54 : ℝ))) (by norm_num) (by norm_num) (by norm_num) 60
  constructor
  · refine le_trans ?_ h.1; norm_num [Finset.sum_range_succ]
  · refine le_trans h.2 ?_; norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(8/5 : ℝ), (53/25 : ℝ)]`, lower bound: 12 series terms about `(93/50 : ℝ)`,
ratio `(1/11 : ℝ)`, margin 8.96e-15. -/
private theorem iI1 :
    ((1838270997538449701/6250000000000000000 : ℝ)) ≤ ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((8/5 : ℝ)) ((53/25 : ℝ)), |(t - ((93/50 : ℝ))) / ((143/50 : ℝ))| ≤ ((1/11 : ℝ)) := by
    intro t ht
    have h1 : |t - ((93/50 : ℝ))| ≤ ((13/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((143/50 : ℝ)))]
    have h2 : |t - ((93/50 : ℝ))| / ((143/50 : ℝ)) ≤ ((13/50 : ℝ)) / ((143/50 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/50 : ℝ)) / ((143/50 : ℝ)) ≤ ((1/11 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((93/50 : ℝ))) (σ := ((143/50 : ℝ))) (r := ((1/11 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 12
  have hclosed : log ((143/50 : ℝ)) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) +
      ∑ i ∈ Finset.range 12, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((143/50 : ℝ)) ^ (i + 1))) *
        (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), (t - ((93/50 : ℝ))) ^ (i + 1) / t) =
      (log ((143/50 : ℝ)) + ((-21498958721983432905210185079/20473424012063603082366144280 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) + ((1804382959597672675486775185889/6139074305925033289649886628575 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (m := ((93/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/11 : ℝ) : ℝ) ^ (12 + 1) / (1 - ((1/11 : ℝ)))) = ((1/31384283767210 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) := by norm_num
  have hmono : ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) ≤ (log ((143/50 : ℝ)) + ((-21498958721983432905210185079/20473424012063603082366144280 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) := by
    have h1 : ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) ≤ log ((143/50 : ℝ)) + ((-21498958721983432905210185079/20473424012063603082366144280 : ℝ)) := by linarith [lgxbdd432a4.1]
    exact mul_le_mul h1 lgxa47e4dd1.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/31384283767210 : ℝ)) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) ≤ ((1/31384283767210 : ℝ)) * ((2814124594381855313/10000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lgxa47e4dd1.2 (by norm_num)
  have hnum : ((1838270997538449701/6250000000000000000 : ℝ)) ≤ ((37394910607095603624828528218259914385941443/51183560030159007705915360700000000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) + ((1804382959597672675486775185889/6139074305925033289649886628575 : ℝ)) - ((1/31384283767210 : ℝ)) * ((2814124594381855313/10000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (((78/25 : ℝ)) - t) / t` on `[(8/5 : ℝ), (53/25 : ℝ)]`, upper bound: 16 series terms about `(93/50 : ℝ)`,
ratio `(13/63 : ℝ)`, margin 7.91e-13. -/
private theorem iI3 :
    ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / t ≤ ((3287375271475468149/50000000000000000000 : ℝ)) := by
  have hxr : ∀ t ∈ Set.Icc ((8/5 : ℝ)) ((53/25 : ℝ)), |(t - ((93/50 : ℝ))) / (((78/25 : ℝ)) - ((93/50 : ℝ)))| ≤ ((13/63 : ℝ)) := by
    intro t ht
    have h1 : |t - ((93/50 : ℝ))| ≤ ((13/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((78/25 : ℝ)) - ((93/50 : ℝ)))]
    have h2 : |t - ((93/50 : ℝ))| / (((78/25 : ℝ)) - ((93/50 : ℝ))) ≤ ((13/50 : ℝ)) / (((78/25 : ℝ)) - ((93/50 : ℝ))) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/50 : ℝ)) / (((78/25 : ℝ)) - ((93/50 : ℝ))) ≤ ((13/63 : ℝ)) := by norm_num
    linarith
  have h := integral_log_affine_upper (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (al := ((78/25 : ℝ))) (m := ((93/50 : ℝ)))
    (r := ((13/63 : ℝ))) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 16
  have h2 : (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  have hEnorm : (((13/63 : ℝ) : ℝ) ^ (16 + 1) / (1 - ((13/63 : ℝ)))) = ((8650415919381337933/3079064564009108245716374272050 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hclosed : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((8650415919381337933/3079064564009108245716374272050 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) -
      ∑ i ∈ Finset.range 16, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((93/50 : ℝ))) ^ (i + 1))) *
        (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), (t - ((93/50 : ℝ))) ^ (i + 1) / t) =
      (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) + ((6443286795791157800689299086900204/1303983842857857342060884504213175 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((8/5 : ℝ))) (b := ((53/25 : ℝ))) (m := ((93/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  have hscaled : 2 * (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t)) ≤
      (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((8650415919381337933/3079064564009108245716374272050 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) -
      ∑ i ∈ Finset.range 16, (1 / ((i:ℝ) + 1) * (1 / (((78/25 : ℝ)) - ((93/50 : ℝ))) ^ (i + 1))) *
        (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), (t - ((93/50 : ℝ))) ^ (i + 1) / t) := by linarith [h]
  rw [hclosed] at hscaled
  have hIeq : (∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / t) =
      2 * ∫ t in ((8/5 : ℝ))..((53/25 : ℝ)), log (((78/25 : ℝ)) - t) / (2 * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => by ring)
  rw [hIeq]
  clear h
  have hmono : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) ≤
      ((-953540867362180875815339448005217670801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) := by
    have h1 : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * log (((53/25 : ℝ)) / ((8/5 : ℝ))) ≤
        (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * ((28141245943818553129/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lgxa47e4dd1.1 (by linarith [lgxca9a4b7a0.2])
    have h2 : (log (((78/25 : ℝ)) - ((93/50 : ℝ))) + ((-61840694960614856347866194852588573/3522449861226419833099532167225200 : ℝ))) * ((28141245943818553129/100000000000000000000 : ℝ)) ≤ ((-953540867362180875815339448005217670801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lgxca9a4b7a0.2]) (by norm_num)
    linarith
  have hnum : ((-953540867362180875815339448005217670801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) * ((28141245943818553129/100000000000000000000 : ℝ)) + ((6443286795791157800689299086900204/1303983842857857342060884504213175 : ℝ)) ≤ ((3287375271475468149/50000000000000000000 : ℝ)) := by norm_num
  nlinarith [hscaled, hmono]
set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((-1 : ℝ))) / t` on `[(2 : ℝ), (63/25 : ℝ)]`, lower bound: 16 series terms about `(113/50 : ℝ)`,
ratio `(13/63 : ℝ)`, margin 6.49e-13. -/
private theorem iI4 :
    ((4989392499258575117/100000000000000000000 : ℝ)) ≤ ∫ t in ((2 : ℝ))..((63/25 : ℝ)), log (t + ((-1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((2 : ℝ)) ((63/25 : ℝ)), |(t - ((113/50 : ℝ))) / ((63/50 : ℝ))| ≤ ((13/63 : ℝ)) := by
    intro t ht
    have h1 : |t - ((113/50 : ℝ))| ≤ ((13/50 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((63/50 : ℝ)))]
    have h2 : |t - ((113/50 : ℝ))| / ((63/50 : ℝ)) ≤ ((13/50 : ℝ)) / ((63/50 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((13/50 : ℝ)) / ((63/50 : ℝ)) ≤ ((13/63 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((2 : ℝ))) (b := ((63/25 : ℝ))) (γ := ((-1 : ℝ)))
    (c := ((113/50 : ℝ))) (σ := ((63/50 : ℝ))) (r := ((13/63 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 16
  have hclosed : log ((63/50 : ℝ)) * log (((63/25 : ℝ)) / ((2 : ℝ))) +
      ∑ i ∈ Finset.range 16, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((63/50 : ℝ)) ^ (i + 1))) *
        (∫ t in ((2 : ℝ))..((63/25 : ℝ)), (t - ((113/50 : ℝ))) ^ (i + 1) / t) =
      (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * log (((63/25 : ℝ)) / ((2 : ℝ))) + ((973777413881920566059237995152508556/2347170917144143215709592107583715 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((2 : ℝ))) (b := ((63/25 : ℝ))) (m := ((113/50 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((13/63 : ℝ) : ℝ) ^ (16 + 1) / (1 - ((13/63 : ℝ)))) = ((8650415919381337933/3079064564009108245716374272050 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hKhi : ((-98788325389599642511384813127474530045801999707520721/55038279081662809892180190112893750000000000000000 : ℝ)) ≤ (0:ℝ) := by norm_num
  have hmono : ((-1580613206233594280182165816164245546782414744150749599/880612465306604958274883041806300000000000000000000 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) ≤ (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * log (((63/25 : ℝ)) / ((2 : ℝ))) := by
    have h1 : (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * log (((63/25 : ℝ)) / ((2 : ℝ))) ≥ (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * ((1444448256021166433/6250000000000000000 : ℝ)) :=
      mul_le_mul_of_nonpos_left lgxca9a4b7a1.2 (by linarith [lgxca9a4b7a0.2])
    have h2 : (log ((63/50 : ℝ)) + ((-1264653380876762480204862502067724913/704489972245283966619906433445040 : ℝ))) * ((1444448256021166433/6250000000000000000 : ℝ)) ≥ ((-1580613206233594280182165816164245546782414744150749599/880612465306604958274883041806300000000000000000000 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [lgxca9a4b7a0.1]) (by norm_num)
    linarith
  have hE : ((8650415919381337933/3079064564009108245716374272050 : ℝ)) * log (((63/25 : ℝ)) / ((2 : ℝ))) ≤ ((8650415919381337933/3079064564009108245716374272050 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lgxca9a4b7a1.2 (by norm_num)
  have hnum : ((4989392499258575117/100000000000000000000 : ℝ)) ≤ ((-1580613206233594280182165816164245546782414744150749599/880612465306604958274883041806300000000000000000000 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) + ((973777413881920566059237995152508556/2347170917144143215709592107583715 : ℝ)) - ((8650415919381337933/3079064564009108245716374272050 : ℝ)) * ((1444448256021166433/6250000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]

set_option maxHeartbeats 2000000 in
/-- `∫ log (t + ((1 : ℝ))) / t` on `[(53/25 : ℝ), (11/5 : ℝ)]`, lower bound: 6 series terms about `(54/25 : ℝ)`,
ratio `(1/79 : ℝ)`, margin 1.95e-15. -/
private theorem iI6 :
    ((2130738353664707391/50000000000000000000 : ℝ)) ≤ ∫ t in ((53/25 : ℝ))..((11/5 : ℝ)), log (t + ((1 : ℝ))) / t := by
  have hxr : ∀ t ∈ Set.Icc ((53/25 : ℝ)) ((11/5 : ℝ)), |(t - ((54/25 : ℝ))) / ((79/25 : ℝ))| ≤ ((1/79 : ℝ)) := by
    intro t ht
    have h1 : |t - ((54/25 : ℝ))| ≤ ((1/25 : ℝ)) := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < ((79/25 : ℝ)))]
    have h2 : |t - ((54/25 : ℝ))| / ((79/25 : ℝ)) ≤ ((1/25 : ℝ)) / ((79/25 : ℝ)) :=
      div_le_div_of_nonneg_right h1 (by norm_num)
    have h3 : ((1/25 : ℝ)) / ((79/25 : ℝ)) ≤ ((1/79 : ℝ)) := by norm_num
    linarith
  have h := integral_log_shift_abs (a := ((53/25 : ℝ))) (b := ((11/5 : ℝ))) (γ := ((1 : ℝ)))
    (c := ((54/25 : ℝ))) (σ := ((79/25 : ℝ))) (r := ((1/79 : ℝ))) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hxr 6
  have hclosed : log ((79/25 : ℝ)) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) +
      ∑ i ∈ Finset.range 6, (-1)^i * (1 / ((i:ℝ) + 1) * (1 / ((79/25 : ℝ)) ^ (i + 1))) *
        (∫ t in ((53/25 : ℝ))..((11/5 : ℝ)), (t - ((54/25 : ℝ))) ^ (i + 1) / t) =
      (log ((79/25 : ℝ)) + ((-1367415401976/1215437277605 : ℝ))) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) + ((2279073809687/54694677492225 : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [integral_pow_sub_div (a := ((53/25 : ℝ))) (b := ((11/5 : ℝ))) (m := ((54/25 : ℝ))) (by norm_num) (by norm_num)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.choose]
    ring
  rw [hclosed] at h
  have hEnorm : (((1/79 : ℝ) : ℝ) ^ (6 + 1) / (1 - ((1/79 : ℝ)))) = ((1/18960821530638 : ℝ)) := by norm_num
  rw [hEnorm] at h
  have hK : (0:ℝ) < ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) := by norm_num
  have hmono : ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) * ((3704127168034908451/100000000000000000000 : ℝ)) ≤ (log ((79/25 : ℝ)) + ((-1367415401976/1215437277605 : ℝ))) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) := by
    have h1 : ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) ≤ log ((79/25 : ℝ)) + ((-1367415401976/1215437277605 : ℝ)) := by linarith [lgxca9a4b7a2.1]
    exact mul_le_mul h1 lgxca9a4b7a3.1 (by norm_num) (by linarith [h1, hK])
  have hE : ((1/18960821530638 : ℝ)) * log (((11/5 : ℝ)) / ((53/25 : ℝ))) ≤ ((1/18960821530638 : ℝ)) * ((926031792008727113/25000000000000000000 : ℝ)) :=
    mul_le_mul_of_nonneg_left lgxca9a4b7a3.2 (by norm_num)
  have hnum : ((2130738353664707391/50000000000000000000 : ℝ)) ≤ ((620654618743512227494695947937/24308745552100000000000000000000 : ℝ)) * ((3704127168034908451/100000000000000000000 : ℝ)) + ((2279073809687/54694677492225 : ℝ)) - ((1/18960821530638 : ℝ)) * ((926031792008727113/25000000000000000000 : ℝ)) := by norm_num
  have hle := (abs_le.mp h).1
  nlinarith [hle, hmono, hE, hnum]


/-! ## The two smooth representatives of `Xi2 (tableParams 3)` on `[8/5, 11/5]` -/

set_option maxHeartbeats 2000000 in
/-- On `(8/5, 53/25)` the row-4 kernel is the `sigma0` term plus four window terms; the windows
`[a1,3]`, `[a8,a0]`, `[a6,a4]`, `[a4,a7]`, `[a5,a7]` are disjoint from the piece. -/
private theorem hs1 : ∀ t ∈ Set.uIoo (8/5:ℝ) (53/25),
    Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t = (log (1024 / (536328/15625:ℝ)) * (Wu04Integral.sigma0 t / (5*t)) + ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (8/5:ℝ) ≤ 53/25),
    max_eq_right (by norm_num : (8/5:ℝ) ≤ 53/25)] at ht
  have i1 : Wu04Functional.ind (53/25) 3 t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨h1, -⟩; linarith [ht.2])
  have i2 : Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i3 : Wu04Functional.ind (184/125) (53/25) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have i5 : Wu04Functional.ind (39/25) (53/25) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have i6 : Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i7 : Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i8 : Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i9 : Wu04Functional.ind (1001572/647475) (53/25) t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨by linarith [ht.1], le_of_lt ht.2⟩
  have hA : log ((t + 1) / (3/2 * (78/25 - t))) = log (t+1) - log (3/2) - log (78/25 - t) := by
    have ht1 : (0:ℝ) < t + 1 := by linarith [ht.1]
    have h2 : (0:ℝ) < 78/25 - t := by linarith [ht.2]
    rw [Real.log_div ht1.ne' (by positivity), Real.log_mul (by norm_num) h2.ne']
    ring
  have hB : log ((t + 1)^2 / (3056/625)) = 2 * log (t+1) - log (3056/625) := by
    have ht1 : (0:ℝ) < t + 1 := by linarith [ht.1]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  have hC : (1:ℝ)/(5*t*(1 - t/(103/25))) * log (78/25 - t) =
      (1/5)*(1/t + 1/(103/25 - t))*log (78/25 - t) := by
    have ht0 : t ≠ 0 := by
      have hh : (0:ℝ) < t := by linarith [ht.1]
      exact hh.ne'
    have hsp : (103/25 : ℝ) - t ≠ 0 := by
      have hh : (0:ℝ) < 103/25 - t := by linarith [ht.2]
      exact hh.ne'
    have e1 : (1:ℝ)/(5*t*(1 - t/(103/25))) = (103/25)/(5*t*((103/25:ℝ) - t)) := by
      field_simp
    have e2 : (1/5)*(1/t + 1/(103/25 - t)) = (103/25)/(5*t*((103/25:ℝ) - t)) := by
      have hco' : 1 + t * 25 / (103 - t*25) = 103 / (103 - t*25) := by
        have hh : (103 - t*25 : ℝ) ≠ 0 := by
          have hh2 : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
          exact hh2.ne'
        field_simp
        ring
      field_simp
      exact hco'
    rw [e1, e2]
  rw [Wu04Functional.Xi2, Wu04Functional.alpha, Wu04Functional.tableParams]
  norm_num
  rw [i1, i2, i3, i5, i6, i7, i8, i9]
  rw [hA, hB, hC]
  have ht0 : t ≠ 0 := by
    have hh : (0:ℝ) < t := by linarith [ht.1]
    exact hh.ne'
  have hsp2 : (103 - t*25 : ℝ) ≠ 0 := by
    have hh : (0:ℝ) < 103 - t*25 := by linarith [ht.2]
    exact hh.ne'
  field_simp
  ring

set_option maxHeartbeats 2000000 in
/-- On `(53/25, 11/5)` only the `(t+1)^5` window survives. -/
private theorem hs2 : ∀ t ∈ Set.uIoo (53/25:ℝ) (11/5),
    Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t = (log (1024 / (536328/15625:ℝ)) * (Wu04Integral.sigma0 t / (5*t)) + (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) := by
  intro t ht
  rw [Set.uIoo, min_eq_left (by norm_num : (53/25:ℝ) ≤ 11/5),
    max_eq_right (by norm_num : (53/25:ℝ) ≤ 11/5)] at ht
  have i1 : Wu04Functional.ind (53/25) 3 t = 1 := by
    unfold Wu04Functional.ind
    exact if_pos ⟨le_of_lt ht.1, by linarith [ht.2]⟩
  have i2 : Wu04Functional.ind (9724/7275) (39/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i3 : Wu04Functional.ind (184/125) (53/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i5 : Wu04Functional.ind (39/25) (53/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i6 : Wu04Functional.ind (14626/11125) (184/125) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i7 : Wu04Functional.ind (184/125) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i8 : Wu04Functional.ind (9373/7275) (1001572/647475) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have i9 : Wu04Functional.ind (1001572/647475) (53/25) t = 0 := by
    unfold Wu04Functional.ind
    exact if_neg (by rintro ⟨-, h2⟩; linarith [ht.1])
  have hA : log ((t + 1)^5 / (536328/15625)) = 5*log (t+1) - log (536328/15625) := by
    have ht1 : (0:ℝ) < t + 1 := by linarith [ht.1]
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    push_cast
    ring
  rw [Wu04Functional.Xi2, Wu04Functional.alpha, Wu04Functional.tableParams]
  norm_num
  rw [i1, i2, i3, i5, i6, i7, i8, i9]
  rw [hA]
  ring_nf


/-! ## The two pieces -/

/-- `log (c - t)/t` is interval integrable on `[8/5, 53/25]` for `c > 53/25`. -/
private theorem int_log_dec_div {c : ℝ} (hc : (53/25:ℝ) < c) :
    IntervalIntegrable (fun t : ℝ => log (c - t) / t) volume (8/5:ℝ) (53/25) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  refine ContinuousOn.div ?_ continuousOn_id ?_
  · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    have h1 : (0:ℝ) < c - t := by linarith [ht.2]
    exact h1.ne'
  · intro t ht
    have h1 : (0:ℝ) < t := by linarith [ht.1]
    exact h1.ne'

/-- `(1/5) log (78/25 - t)/(103/25 - t)` is interval integrable on `[8/5, 53/25]`. -/
private theorem int_log_dec_div_sub :
    IntervalIntegrable (fun t : ℝ => (1/5) * (log (78/25 - t) / ((103/25:ℝ) - t)))
      volume (8/5:ℝ) (53/25) := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le (by norm_num)]
  refine ContinuousOn.mul continuousOn_const ?_
  refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id) ?_
  · refine ContinuousOn.log (continuousOn_const.sub continuousOn_id) ?_
    intro t ht
    exact (show (0:ℝ) < 78/25 - t by linarith [ht.2]).ne'
  · intro t ht
    exact (show (0:ℝ) < 103/25 - t by linarith [ht.2]).ne'

/-- `sigma0/(5t)` is interval integrable on any `[a,b] ⊆ [1, 11/5]`. -/
private theorem sigma0_div_five_int {a b : ℝ} (ha : (1:ℝ) ≤ a) (hb : b ≤ 11/5) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => Wu04Integral.sigma0 t / (5*t)) volume a b := by
  have h := (sigma0_div_two_integrable_Icc ha hb hab).const_mul (2/5)
  refine h.congr_uIoo (fun t _ => ?_)
  show (2/5) * (Wu04Integral.sigma0 t / (2 * t)) = Wu04Integral.sigma0 t / (5 * t)
  field_simp
  try ring

set_option maxHeartbeats 2000000 in
/-- The first piece's non-`sigma0` part over `[8/5, 53/25]`. -/
private theorem int_G1 : IntervalIntegrable (fun t : ℝ => ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) volume (8/5:ℝ) (53/25) := by
  have hB : IntervalIntegrable (fun t : ℝ => (4/5) * (log (t + 1) / t)) volume (8/5:ℝ) (53/25) := by
    have h := (log_succ_div_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (4/5)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((2*log (3/2) + log (3056/625))/5)) * (1/t)) volume (8/5:ℝ) (53/25) := by
    have h := (inv_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (-((2*log (3/2) + log (3056/625))/5))
    convert h using 1
    try ext t
    try ring
  have hD : IntervalIntegrable (fun t : ℝ => (-((1:ℝ)/5)) * (log (78/25 - t) / t)) volume (8/5:ℝ) (53/25) :=
    (int_log_dec_div (c := 78/25) (by norm_num)).const_mul (-((1:ℝ)/5))
  have hE := int_log_dec_div_sub
  exact hB.add (hC1.add (hD.add hE))

set_option maxHeartbeats 2000000 in
/-- The second piece's non-`sigma0` part over `[53/25, 11/5]`. -/
private theorem int_G2 : IntervalIntegrable (fun t : ℝ => (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) volume (53/25:ℝ) (11/5) := by
  have hB : IntervalIntegrable (fun t : ℝ => log (t + 1) / t) volume (53/25:ℝ) (11/5) := by
    have h := log_succ_div_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((log (536328/15625))/5)) * (1/t)) volume (53/25:ℝ) (11/5) := by
    have h := (inv_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)).const_mul (-((log (536328/15625))/5))
    convert h using 1
    try ext t
    try ring
  exact hB.add hC1

set_option maxHeartbeats 4000000 in
/-- The first piece's non-`sigma0` integral from below (margin 1e-12). -/
private theorem p1 : ((60725165256194955054496202500225748587/625000000000000000000000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (8/5:ℝ)..(53/25:ℝ), ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t)))))) := by
  have hB : IntervalIntegrable (fun t : ℝ => (4/5) * (log (t + 1) / t)) volume (8/5:ℝ) (53/25) := by
    have h := (log_succ_div_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (4/5)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((2*log (3/2) + log (3056/625))/5)) * (1/t)) volume (8/5:ℝ) (53/25) := by
    have h := (inv_integrable_exp (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num)).const_mul (-((2*log (3/2) + log (3056/625))/5))
    convert h using 1
    try ext t
    try ring
  have hD : IntervalIntegrable (fun t : ℝ => (-((1:ℝ)/5)) * (log (78/25 - t) / t)) volume (8/5:ℝ) (53/25) :=
    (int_log_dec_div (c := 78/25) (by norm_num)).const_mul (-((1:ℝ)/5))
  have hE := int_log_dec_div_sub
  have e : (∫ t in (8/5:ℝ)..(53/25:ℝ), ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) =
      (4/5) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (t + 1) / t) +
        ((-((2*log (3/2) + log (3056/625))/5)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), (1:ℝ)/t) +
          (((-((1:ℝ)/5))) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / t) +
            ((1/5) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / ((103/25:ℝ) - t))))) := by
    simp only [intervalIntegral.integral_add hB (hC1.add (hD.add hE)),
      intervalIntegral.integral_add hC1 (hD.add hE),
      intervalIntegral.integral_add hD hE,
      intervalIntegral.integral_const_mul]
    try ring
  rw [e]
  have hsub : (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / ((103/25:ℝ) - t)) =
      ∫ u in (2:ℝ)..(63/25:ℝ), log (u - 1)/u := by
    have h1 : (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / ((103/25:ℝ) - t)) =
        ∫ t in (8/5:ℝ)..(53/25:ℝ), (fun u : ℝ => log (u - 1)/u) ((103/25:ℝ) - t) := by
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      show log (78/25 - t) / ((103/25:ℝ) - t) = log (((103/25:ℝ) - t) - 1) / ((103/25:ℝ) - t)
      rw [show ((103/25:ℝ) - t) - 1 = 78/25 - t by ring]
    rw [h1, intervalIntegral.integral_comp_sub_left (f := fun u : ℝ => log (u - 1)/u) (d := (103/25:ℝ))]
    norm_num
  rw [hsub]
  have h2 : (∫ t in (8/5:ℝ)..(53/25:ℝ), (1:ℝ)/t) = log (53/40) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
    norm_num
  rw [h2]
  have h1 := iI1
  have h3 := iI3
  have h4 := iI4
  have h2u : log (53/40 : ℝ) ≤ ((2814124594381855313/10000000000000000000 : ℝ) : ℝ) := lgx59b05e09.2
  have hcl : (-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5) : ℝ) ≤ (-((2*log (3/2) + log (3056/625))/5)) := by
    linarith [lgx33eed911.2, lgxf0b830ac.2]
  have hc2 : (-((2*log (3/2) + log (3056/625))/5) : ℝ) ≤ 0 := by
    linarith [lgx33eed911.1, lgxf0b830ac.1]
  have hmul : (-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) ≤
      (-((2*log (3/2) + log (3056/625))/5)) * log (53/40 : ℝ) := by
    have hA1 : (-((2*log (3/2) + log (3056/625))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) ≤
        (-((2*log (3/2) + log (3056/625))/5)) * log (53/40 : ℝ) :=
      mul_le_mul_of_nonpos_left h2u hc2
    have hA2 : (-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) ≤
        (-((2*log (3/2) + log (3056/625))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcl (by norm_num : (0:ℝ) ≤ ((2814124594381855313/10000000000000000000 : ℝ)))
    linarith
  have hD' : (-((1:ℝ)/5)) * ((3287375271475468149/50000000000000000000 : ℝ)) ≤ ((-((1:ℝ)/5))) * (∫ t in (8/5:ℝ)..(53/25:ℝ), log (78/25 - t) / t) :=
    mul_le_mul_of_nonpos_left h3 (by norm_num : (-((1:ℝ)/5)) ≤ 0)
  have hE' : (1/5) * ((4989392499258575117/100000000000000000000 : ℝ)) ≤ (1/5) * (∫ u in (2:ℝ)..(63/25:ℝ), log (u - 1)/u) :=
    mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ) ≤ 1/5)
  have hnum : ((60725165256194955054496202500225748587/625000000000000000000000000000000000000 : ℝ) : ℝ) ≤ (4/5) * ((1838270997538449701/6250000000000000000 : ℝ)) + ((-((2*(20273255405408219099/50000000000000000000 : ℝ) + (39677762513750240303/25000000000000000000 : ℝ))/5)) * ((2814124594381855313/10000000000000000000 : ℝ)) +
      ((-((1:ℝ)/5)) * ((3287375271475468149/50000000000000000000 : ℝ)) + (1/5) * ((4989392499258575117/100000000000000000000 : ℝ)))) := by norm_num
  nlinarith [h1, hmul, hD', hE', hnum]

set_option maxHeartbeats 4000000 in
/-- The second piece's non-`sigma0` integral from below (margin 1e-12). -/
private theorem p2 : ((25656430102767647200880775343863104689/1562500000000000000000000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (53/25:ℝ)..(11/5:ℝ), (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t))) := by
  have hB : IntervalIntegrable (fun t : ℝ => log (t + 1) / t) volume (53/25:ℝ) (11/5) := by
    have h := log_succ_div_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    try ext t
    try ring
  have hC1 : IntervalIntegrable (fun t : ℝ => (-((log (536328/15625))/5)) * (1/t)) volume (53/25:ℝ) (11/5) := by
    have h := (inv_integrable_exp (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num)).const_mul (-((log (536328/15625))/5))
    convert h using 1
    try ext t
    try ring
  have e : (∫ t in (53/25:ℝ)..(11/5:ℝ), (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) =
      (∫ t in (53/25:ℝ)..(11/5:ℝ), log (t + 1) / t) +
        ((-((log (536328/15625))/5)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), (1:ℝ)/t)) := by
    simp only [intervalIntegral.integral_add hB hC1, intervalIntegral.integral_const_mul]
    try ring
  rw [e]
  have h2 : (∫ t in (53/25:ℝ)..(11/5:ℝ), (1:ℝ)/t) = log (55/53) := by
    rw [integral_one_div_exp (by norm_num) (by norm_num)]
    norm_num
  rw [h2]
  have h1 := iI6
  have h2u : log (55/53 : ℝ) ≤ ((926031792008727113/25000000000000000000 : ℝ) : ℝ) := lgx0674e18e.2
  have hP : log ((536328/15625):ℝ) = 5 * log 2 + log ((536328/500000):ℝ) := by
    rw [show ((536328/15625):ℝ) = 32 * ((536328/500000):ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
    push_cast
    ring
  have hcl : (-(((44198421482346617047/12500000000000000000 : ℝ))/5) : ℝ) ≤ (-((log (536328/15625))/5)) := by
    rw [hP]
    linarith [lgxca9a4b7a.2, lgx171b6d42.2]
  have hc2 : (-((log (536328/15625))/5) : ℝ) ≤ 0 := by
    rw [hP]
    linarith [lgxca9a4b7a.1, lgx171b6d42.1]
  have hmul : (-(((44198421482346617047/12500000000000000000 : ℝ))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) ≤
      (-((log (536328/15625))/5)) * log (55/53 : ℝ) := by
    have hA1 : (-((log (536328/15625))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) ≤
        (-((log (536328/15625))/5)) * log (55/53 : ℝ) :=
      mul_le_mul_of_nonpos_left h2u hc2
    have hA2 : (-(((44198421482346617047/12500000000000000000 : ℝ))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) ≤
        (-((log (536328/15625))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcl (by norm_num : (0:ℝ) ≤ ((926031792008727113/25000000000000000000 : ℝ)))
    linarith
  have hnum : ((25656430102767647200880775343863104689/1562500000000000000000000000000000000000 : ℝ) : ℝ) ≤ ((2130738353664707391/50000000000000000000 : ℝ)) + (-(((44198421482346617047/12500000000000000000 : ℝ))/5)) * ((926031792008727113/25000000000000000000 : ℝ)) := by norm_num
  nlinarith [h1, hmul, hnum]
set_option maxHeartbeats 2000000 in
/-- The certified `sigma0` quadrature over `[8/5, 11/5]`, from the public
`r5_I_sigma_right` of `…entry_5_0_p2_right`. -/
private theorem hsig : ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤ ∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t) := by
  have h := LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_right.r5_I_sigma_right
  have he : (∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) =
      (2/5) * ∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (2*t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    field_simp
    try ring
  rw [he]
  have h2 : (2/5) * (909201015164161089/100000000000000000000 : ℝ) ≤
      (2/5) * ∫ t in (8/5:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (2*t) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have hnum : ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤ (2/5) * (909201015164161089/100000000000000000000 : ℝ) := by norm_num
  linarith



set_option maxHeartbeats 4000000 in
theorem leaf_right :
    (62964746421/500000000000 : ℝ) ≤ ∫ t in (8/5 : ℝ)..(11/5 : ℝ), tableKernel 3 t := by
  have hX : ∀ t : ℝ, tableKernel 3 t =
      Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t := by
    intro t
    simp only [Wu04Table.tableKernel]
    norm_num
  simp only [hX]
  -- integrability of the kernel and of its two pieces
  have hm : IntervalIntegrable
      (fun t : ℝ => Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t)
      volume (8/5:ℝ) (11/5) := by
    have h := leaf_integrable
    have h2 : IntervalIntegrable (fun t : ℝ => tableKernel 3 t) volume (8/5:ℝ) (11/5) :=
      h.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.mem_uIcc]; norm_num : (8/5:ℝ) ∈ Set.uIcc (1:ℝ) (11/5))
        (by rw [Set.mem_uIcc]; norm_num : (11/5:ℝ) ∈ Set.uIcc (1:ℝ) (11/5)))
    exact h2.congr_uIoo (fun t _ => hX t)
  have hIa := hm.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
    (by rw [Set.mem_uIcc]; norm_num : (53/25:ℝ) ∈ Set.uIcc (8/5:ℝ) (11/5)))
  have hIb := hm.mono_set (Set.uIcc_subset_uIcc
    (by rw [Set.mem_uIcc]; norm_num : (53/25:ℝ) ∈ Set.uIcc (8/5:ℝ) (11/5))
    Set.right_mem_uIcc)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hIa hIb
  rw [← hsplit]
  -- the sigma0 pieces
  have hS0a := sigma0_div_five_int (a := (8/5:ℝ)) (b := (53/25:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hS0b := sigma0_div_five_int (a := (53/25:ℝ)) (b := (11/5:ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have e1 : (∫ t in (8/5:ℝ)..(53/25:ℝ),
        Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t) =
      log (1024/(536328/15625:ℝ)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
        (∫ t in (8/5:ℝ)..(53/25:ℝ), ((4/5) * (log (t + 1) / t) + (((-((2*log (3/2) + log (3056/625))/5)) * (1/t)) + (((-((1:ℝ)/5)) * (log (78/25 - t) / t)) + ((1/5) * (log (78/25 - t) / ((103/25:ℝ) - t))))))) := by
    simp only [intervalIntegral.integral_congr_uIoo hs1,
      intervalIntegral.integral_add (hS0a.const_mul _) int_G1,
      intervalIntegral.integral_const_mul]
  have e2 : (∫ t in (53/25:ℝ)..(11/5:ℝ),
        Wu04Functional.Xi2 (Wu04Functional.tableParams ⟨3, by norm_num⟩) t) =
      log (1024/(536328/15625:ℝ)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) +
        (∫ t in (53/25:ℝ)..(11/5:ℝ), (log (t + 1) / t + ((-((log (536328/15625:ℝ))/5)) * (1/t)))) := by
    simp only [intervalIntegral.integral_congr_uIoo hs2,
      intervalIntegral.integral_add (hS0b.const_mul _) int_G2,
      intervalIntegral.integral_const_mul]
  rw [e1, e2]
  have hS0add := intervalIntegral.integral_add_adjacent_intervals hS0a hS0b
  have hc0 : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) ≤ log (1024/(536328/15625:ℝ)) := by
    rw [show log (1024/(536328/15625:ℝ)) = 5 * log 2 + log (62500/67041) from by
      rw [show (1024/(536328/15625:ℝ)) = 32 * (62500/67041) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
      rw [show (32:ℝ) = 2^5 by norm_num, Real.log_pow]
      push_cast
      ring]
    linarith [lgxca9a4b7a.1, lgx0941c354.1]
  have hc0nn : (0:ℝ) ≤ log (1024/(536328/15625:ℝ)) :=
    le_trans (by norm_num : (0:ℝ) ≤ ((339559808701172373039/100000000000000000000 : ℝ) : ℝ)) hc0
  have hSIG : ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤ (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
      (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) := by
    linarith [hS0add, hsig]
  have hmul : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤
      log (1024/(536328/15625:ℝ)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
        log (1024/(536328/15625:ℝ)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) := by
    have h1 : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((909201015164161089/250000000000000000000 : ℝ) : ℝ) ≤
        ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) :=
      mul_le_mul_of_nonneg_left hSIG (by norm_num)
    have h2 : ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) ≤
        log (1024/(536328/15625:ℝ)) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) :=
      mul_le_mul_of_nonneg_right hc0 (by
        have h3 := hSIG
        linarith [hSIG, show (0:ℝ) < ((909201015164161089/250000000000000000000 : ℝ) : ℝ) by norm_num])
    have h3 : log (1024/(536328/15625:ℝ)) * ((∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t))) =
        log (1024/(536328/15625:ℝ)) * (∫ t in (8/5:ℝ)..(53/25:ℝ), Wu04Integral.sigma0 t / (5*t)) +
          log (1024/(536328/15625:ℝ)) * (∫ t in (53/25:ℝ)..(11/5:ℝ), Wu04Integral.sigma0 t / (5*t)) := by
      ring
    linarith [h1, h2, h3]
  have hnum : (62964746421/500000000000 : ℝ) ≤ ((339559808701172373039/100000000000000000000 : ℝ) : ℝ) * ((909201015164161089/250000000000000000000 : ℝ) : ℝ) + ((60725165256194955054496202500225748587/625000000000000000000000000000000000000 : ℝ) : ℝ) + ((25656430102767647200880775343863104689/1562500000000000000000000000000000000000 : ℝ) : ℝ) := by norm_num
  linarith [hmul, p1, p2, hnum]


/-- `Burst9Matrix.entry_3_0` from the three leaves: additivity of the integral at `8/5`. -/
theorem entry_3_0_of_leaves : (candidateMatrixQ 3 0 : ℝ) ≤ integralMatrix 3 0 := by
  have hc : (candidateMatrixQ 3 0 : ℝ) = (1549103/10000000 : ℝ) := by
    norm_num [candidateMatrixQ]
  have he : integralMatrix 3 0 = ∫ t in (1 : ℝ)..(11/5 : ℝ), tableKernel 3 t := by
    simp only [integralMatrix, Wu04Functional.grid]
    norm_num
  have hI := leaf_integrable
  have h1 : IntervalIntegrable (tableKernel 3) volume (1 : ℝ) (8/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rw [Set.mem_uIcc]; norm_num))
  have h2 : IntervalIntegrable (tableKernel 3) volume (8/5 : ℝ) (11/5 : ℝ) :=
    hI.mono_set (Set.uIcc_subset_uIcc (by rw [Set.mem_uIcc]; norm_num) Set.right_mem_uIcc)
  rw [hc, he, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl := leaf_left
  have hr := leaf_right
  have hn : (1549103/10000000 : ℝ) ≤ (28980807159/1000000000000 : ℝ) + (62964746421/500000000000 : ℝ) := by norm_num
  linarith



end LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_3_0
