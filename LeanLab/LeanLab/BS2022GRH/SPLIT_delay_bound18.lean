/-
Split of the three HARD leaves delay_odd_at_three_bound, delay_even_bound_two_three and
delay_even_bound_three_four of SPLIT_delay_odd_summable and SPLIT_delay_even_summable, all
instances of BJS arXiv 2207.09452v6 display 18 with c_n equal to 0.9607, Lemma 8, cited by BJS
from Nathanson Lemma 9.7.

BJS Remark 1 after Lemma 10 says Lemma 8 is Nathanson's induction driven by the bound
H of s at most alpha s h of s, where H of s is the integral of h of t minus 1 over t above s,
display 24, and h is display 7, the existing definition hS. This file proves that induction in
Lean: the case n equal to 1 from display 15, and the step from displays 16 and 17 with
integral monotonicity. The two remaining LEAFs are the pure real bounds of BJS Lemma 10,
display 25 at s0 equal to 2 and display 26; they mention no delay term.

This file adds no definition and changes no existing file.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BS2022GRH.SPLIT_delay_even_summable

namespace LeanLab.BS2022GRH.Decomp327a
open Real Finset Classical ChenThresholdGRH Decomp148f DecompC169d MeasureTheory Set
noncomputable section

/-! ### The value of `∫₃^∞ e^{-u}/u du` to five digits

The only input the two Lemma 10 leaves need that is not already in the tree is the value of
`∫₃^∞ e^{-u}/u du` (an exponential integral `E1 3`), to about five digits; Mathlib has no `E1`.
It is computed here from scratch. On a unit slice `[k, k+1]` put `w = u - k`. The finite
geometric identity

  `(k + w) * Σ_{j ≤ n} (-w)^j / k^{j+1} = 1 + w^{n+1} / k^{n+1}`   (n even)

shows `1/(k+w) ≤ Σ_{j ≤ n} (-w)^j / k^{j+1}`, a polynomial majorant `P` of `1/u` on the slice
(the remainder `-w^{n+1}/(k^{n+1}(k+w))` is negative because `n` is even). Integrating
`e^{-u} P(u-k)` uses the explicit antiderivative `-e^{-u} Q(u-k)`, where `Q - Q' = P`; the
endpoint value `e^{-k} Q(0) - e^{-(k+1)} Q(1)` is rational in `e^{-k}` and `e^{-(k+1)}`, which
are bounded by powers of `exp (-1)` from `Real.exp_neg_one_lt_d9` and `Real.exp_neg_one_gt_d9`.
Slices past 9 are bounded by the constant `1/k`, and the tail from 13 by `1/13`. The degree of
`P` is chosen per slice so that every truncation error is far below the final margin. -/

/-- `e^{-x}` has derivative `-e^{-x}`. -/
private lemma hasDerivAt_exp_neg (u : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-u)) u := by
  have h := (hasDerivAt_neg u).exp
  convert h using 1
  ring

/-- `-e^{-x}` has derivative `e^{-x}`. -/
private lemma hasDerivAt_neg_exp (u : ℝ) :
    HasDerivAt (fun u : ℝ => -Real.exp (-u)) (Real.exp (-u)) u := by
  convert (hasDerivAt_exp_neg u).neg using 1
  ring_nf

private lemma exp_neg_eq_pow (m : ℕ) : exp (-(m:ℝ)) = (exp (-1))^m := by
  rw [show (-(m:ℝ)) = (m:ℝ) * (-1) by ring, Real.exp_nat_mul]

private lemma exp_neg_le_pow (m : ℕ) {x : ℝ} (hx : exp (-1) ≤ x) : exp (-(m:ℝ)) ≤ x^m := by
  rw [exp_neg_eq_pow]
  exact pow_le_pow_left₀ (exp_pos (-1)).le hx m

private lemma pow_le_exp_neg (m : ℕ) {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ exp (-1)) :
    x^m ≤ exp (-(m:ℝ)) := by
  rw [exp_neg_eq_pow]
  exact pow_le_pow_left₀ h0 hx m

private lemma integrableOn_exp_div (a : ℝ) (ha : 1 ≤ a) :
    IntegrableOn (fun u : ℝ => exp (-u) / u) (Set.Ioi a) := by
  have hb : IntegrableOn (fun u : ℝ => exp (-u)) (Set.Ioi a) := integrableOn_exp_neg_Ioi a
  have hcont : ContinuousOn (fun u : ℝ => exp (-u) / u) (Set.Ioi a) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro x hx
      have : a < x := hx
      linarith
  refine hb.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : a < u := hu
  have hu0 : (0:ℝ) < u := by linarith
  have hle : exp (-u)/u ≤ exp (-u) := by
    rw [div_le_iff₀ hu0]; nlinarith [exp_pos (-u)]
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  exact hle

private lemma intervalIntegrable_exp_div {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine (integrableOn_exp_div 1 le_rfl).mono_set ?_
  intro x hx
  simp only [Set.mem_Ioc] at hx
  simp only [Set.mem_Ioi]
  linarith [hx.1]


/-- Slice `[3,4]`: polynomial majorant of `1/u` of degree 8, exact antiderivative. -/
private lemma slice_le_3 : ∫ u in (3:ℝ)..4, exp (-u) / u ≤ 0.00926905498 := by
  have hP : ∀ u ∈ Set.Icc (3:ℝ) 4,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/3) - ((1:ℝ)/9) * (u - 3)^1 + ((1:ℝ)/27) * (u - 3)^2 - ((1:ℝ)/81) * (u - 3)^3 + ((1:ℝ)/243) * (u - 3)^4 - ((1:ℝ)/729) * (u - 3)^5 + ((1:ℝ)/2187) * (u - 3)^6 - ((1:ℝ)/6561) * (u - 3)^7 + ((1:ℝ)/19683) * (u - 3)^8) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 3 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/3) - ((1:ℝ)/9) * (u - 3)^1 + ((1:ℝ)/27) * (u - 3)^2 - ((1:ℝ)/81) * (u - 3)^3 + ((1:ℝ)/243) * (u - 3)^4 - ((1:ℝ)/729) * (u - 3)^5 + ((1:ℝ)/2187) * (u - 3)^6 - ((1:ℝ)/6561) * (u - 3)^7 + ((1:ℝ)/19683) * (u - 3)^8) * u = exp (-u) * (1 + (u - 3)^9 / (3:ℝ)^9) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 3)^9 / (3:ℝ)^9 :=
      div_nonneg (pow_nonneg hw 9) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 3 4 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/3) - ((1:ℝ)/9) * (u - 3)^1 + ((1:ℝ)/27) * (u - 3)^2 - ((1:ℝ)/81) * (u - 3)^3 + ((1:ℝ)/243) * (u - 3)^4 - ((1:ℝ)/729) * (u - 3)^5 + ((1:ℝ)/2187) * (u - 3)^6 - ((1:ℝ)/6561) * (u - 3)^7 + ((1:ℝ)/19683) * (u - 3)^8)) volume 3 4 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (3:ℝ) 4,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((((1:ℝ)/19683)) * (u - 3)^8 + (((5:ℝ)/19683)) * (u - 3)^7 + (((44:ℝ)/19683)) * (u - 3)^6 + (((79:ℝ)/6561)) * (u - 3)^5 + (((422:ℝ)/6561)) * (u - 3)^4 + (((1607:ℝ)/6561)) * (u - 3)^3 + (((1688:ℝ)/2187)) * (u - 3)^2 + (((3133:ℝ)/2187)) * (u - 3)^1 + (((3862:ℝ)/2187)))) (exp (-u) * (((1:ℝ)/3) - ((1:ℝ)/9) * (u - 3)^1 + ((1:ℝ)/27) * (u - 3)^2 - ((1:ℝ)/81) * (u - 3)^3 + ((1:ℝ)/243) * (u - 3)^4 - ((1:ℝ)/729) * (u - 3)^5 + ((1:ℝ)/2187) * (u - 3)^6 - ((1:ℝ)/6561) * (u - 3)^7 + ((1:ℝ)/19683) * (u - 3)^8)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 3) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 3
    have hb := ((((((((((h3.pow 8).const_mul (((1:ℝ)/19683))).add ((h3.pow 7).const_mul (((5:ℝ)/19683)))).add ((h3.pow 6).const_mul (((44:ℝ)/19683)))).add ((h3.pow 5).const_mul (((79:ℝ)/6561)))).add ((h3.pow 4).const_mul (((422:ℝ)/6561)))).add ((h3.pow 3).const_mul (((1607:ℝ)/6561)))).add ((h3.pow 2).const_mul (((1688:ℝ)/2187)))).add ((h3.pow 1).const_mul (((3133:ℝ)/2187)))).add_const (((3862:ℝ)/2187)))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (3:ℝ)..4, exp (-u) * (((1:ℝ)/3) - ((1:ℝ)/9) * (u - 3)^1 + ((1:ℝ)/27) * (u - 3)^2 - ((1:ℝ)/81) * (u - 3)^3 + ((1:ℝ)/243) * (u - 3)^4 - ((1:ℝ)/729) * (u - 3)^5 + ((1:ℝ)/2187) * (u - 3)^6 - ((1:ℝ)/6561) * (u - 3)^7 + ((1:ℝ)/19683) * (u - 3)^8)
      = exp (-(3:ℝ)) * (((3862:ℝ)/2187)) - exp (-(4:ℝ)) * (((84521:ℝ)/19683)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (3:ℝ) ≤ 4) hi hg hP
  have h1 : exp (-(3:ℝ)) ≤ 0.0497870684 := by
    have hq := exp_neg_le_pow 3 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(3:ℝ)) ≤ (0.3678794412)^3 := hq
      _ ≤ 0.0497870684 := by norm_num
  have h2 : 0.018315638886 ≤ exp (-(4:ℝ)) := by
    have hq := pow_le_exp_neg 4 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.018315638886 ≤ (0.36787944116)^4 := by norm_num
      _ ≤ exp (-((4:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[4,5]`: polynomial majorant of `1/u` of degree 6, exact antiderivative. -/
private lemma slice_le_4 : ∫ u in (4:ℝ)..5, exp (-u) / u ≤ 0.002631068665 := by
  have hP : ∀ u ∈ Set.Icc (4:ℝ) 5,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/4) - ((1:ℝ)/16) * (u - 4)^1 + ((1:ℝ)/64) * (u - 4)^2 - ((1:ℝ)/256) * (u - 4)^3 + ((1:ℝ)/1024) * (u - 4)^4 - ((1:ℝ)/4096) * (u - 4)^5 + ((1:ℝ)/16384) * (u - 4)^6) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 4 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/4) - ((1:ℝ)/16) * (u - 4)^1 + ((1:ℝ)/64) * (u - 4)^2 - ((1:ℝ)/256) * (u - 4)^3 + ((1:ℝ)/1024) * (u - 4)^4 - ((1:ℝ)/4096) * (u - 4)^5 + ((1:ℝ)/16384) * (u - 4)^6) * u = exp (-u) * (1 + (u - 4)^7 / (4:ℝ)^7) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 4)^7 / (4:ℝ)^7 :=
      div_nonneg (pow_nonneg hw 7) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 4 5 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/4) - ((1:ℝ)/16) * (u - 4)^1 + ((1:ℝ)/64) * (u - 4)^2 - ((1:ℝ)/256) * (u - 4)^3 + ((1:ℝ)/1024) * (u - 4)^4 - ((1:ℝ)/4096) * (u - 4)^5 + ((1:ℝ)/16384) * (u - 4)^6)) volume 4 5 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (4:ℝ) 5,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((((1:ℝ)/16384)) * (u - 4)^6 + (((1:ℝ)/8192)) * (u - 4)^5 + (((13:ℝ)/8192)) * (u - 4)^4 + (0.00244140625) * (u - 4)^3 + (0.02294921875) * (u - 4)^2 + (-0.0166015625) * (u - 4)^1 + (0.2333984375))) (exp (-u) * (((1:ℝ)/4) - ((1:ℝ)/16) * (u - 4)^1 + ((1:ℝ)/64) * (u - 4)^2 - ((1:ℝ)/256) * (u - 4)^3 + ((1:ℝ)/1024) * (u - 4)^4 - ((1:ℝ)/4096) * (u - 4)^5 + ((1:ℝ)/16384) * (u - 4)^6)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 4) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 4
    have hb := ((((((((h3.pow 6).const_mul (((1:ℝ)/16384))).add ((h3.pow 5).const_mul (((1:ℝ)/8192)))).add ((h3.pow 4).const_mul (((13:ℝ)/8192)))).add ((h3.pow 3).const_mul (0.00244140625))).add ((h3.pow 2).const_mul (0.02294921875))).add ((h3.pow 1).const_mul (-0.0166015625))).add_const (0.2333984375))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (4:ℝ)..5, exp (-u) * (((1:ℝ)/4) - ((1:ℝ)/16) * (u - 4)^1 + ((1:ℝ)/64) * (u - 4)^2 - ((1:ℝ)/256) * (u - 4)^3 + ((1:ℝ)/1024) * (u - 4)^4 - ((1:ℝ)/4096) * (u - 4)^5 + ((1:ℝ)/16384) * (u - 4)^6)
      = exp (-(4:ℝ)) * (0.2333984375) - exp (-(5:ℝ)) * (((3997:ℝ)/16384)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (4:ℝ) ≤ 5) hi hg hP
  have h1 : exp (-(4:ℝ)) ≤ 0.0183156389 := by
    have hq := exp_neg_le_pow 4 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(4:ℝ)) ≤ (0.3678794412)^4 := hq
      _ ≤ 0.0183156389 := by norm_num
  have h2 : 0.006737946998 ≤ exp (-(5:ℝ)) := by
    have hq := pow_le_exp_neg 5 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.006737946998 ≤ (0.36787944116)^5 := by norm_num
      _ ≤ exp (-((5:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[5,6]`: polynomial majorant of `1/u` of degree 4, exact antiderivative. -/
private lemma slice_le_5 : ∫ u in (5:ℝ)..6, exp (-u) / u ≤ 0.000788239494 := by
  have hP : ∀ u ∈ Set.Icc (5:ℝ) 6,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/5) - ((1:ℝ)/25) * (u - 5)^1 + ((1:ℝ)/125) * (u - 5)^2 - ((1:ℝ)/625) * (u - 5)^3 + ((1:ℝ)/3125) * (u - 5)^4) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 5 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/5) - ((1:ℝ)/25) * (u - 5)^1 + ((1:ℝ)/125) * (u - 5)^2 - ((1:ℝ)/625) * (u - 5)^3 + ((1:ℝ)/3125) * (u - 5)^4) * u = exp (-u) * (1 + (u - 5)^5 / (5:ℝ)^5) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 5)^5 / (5:ℝ)^5 :=
      div_nonneg (pow_nonneg hw 5) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 5 6 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/5) - ((1:ℝ)/25) * (u - 5)^1 + ((1:ℝ)/125) * (u - 5)^2 - ((1:ℝ)/625) * (u - 5)^3 + ((1:ℝ)/3125) * (u - 5)^4)) volume 5 6 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (5:ℝ) 6,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((0.00032) * (u - 5)^4 + (-0.00032) * (u - 5)^3 + (0.00704) * (u - 5)^2 + (-0.02592) * (u - 5)^1 + (0.17408))) (exp (-u) * (((1:ℝ)/5) - ((1:ℝ)/25) * (u - 5)^1 + ((1:ℝ)/125) * (u - 5)^2 - ((1:ℝ)/625) * (u - 5)^3 + ((1:ℝ)/3125) * (u - 5)^4)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 5) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 5
    have hb := ((((((h3.pow 4).const_mul (0.00032)).add ((h3.pow 3).const_mul (-0.00032))).add ((h3.pow 2).const_mul (0.00704))).add ((h3.pow 1).const_mul (-0.02592))).add_const (0.17408))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (5:ℝ)..6, exp (-u) * (((1:ℝ)/5) - ((1:ℝ)/25) * (u - 5)^1 + ((1:ℝ)/125) * (u - 5)^2 - ((1:ℝ)/625) * (u - 5)^3 + ((1:ℝ)/3125) * (u - 5)^4)
      = exp (-(5:ℝ)) * (0.17408) - exp (-(6:ℝ)) * (0.1552) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (5:ℝ) ≤ 6) hi hg hP
  have h1 : exp (-(5:ℝ)) ≤ 0.0067379471 := by
    have hq := exp_neg_le_pow 5 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(5:ℝ)) ≤ (0.3678794412)^5 := hq
      _ ≤ 0.0067379471 := by norm_num
  have h2 : 0.002478752176 ≤ exp (-(6:ℝ)) := by
    have hq := pow_le_exp_neg 6 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.002478752176 ≤ (0.36787944116)^6 := by norm_num
      _ ≤ exp (-((6:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[6,7]`: polynomial majorant of `1/u` of degree 2, exact antiderivative. -/
private lemma slice_le_6 : ∫ u in (6:ℝ)..7, exp (-u) / u ≤ 0.000244793951 := by
  have hP : ∀ u ∈ Set.Icc (6:ℝ) 7,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/6) - ((1:ℝ)/36) * (u - 6)^1 + ((1:ℝ)/216) * (u - 6)^2) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 6 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/6) - ((1:ℝ)/36) * (u - 6)^1 + ((1:ℝ)/216) * (u - 6)^2) * u = exp (-u) * (1 + (u - 6)^3 / (6:ℝ)^3) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 6)^3 / (6:ℝ)^3 :=
      div_nonneg (pow_nonneg hw 3) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 6 7 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/6) - ((1:ℝ)/36) * (u - 6)^1 + ((1:ℝ)/216) * (u - 6)^2)) volume 6 7 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (6:ℝ) 7,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((((1:ℝ)/216)) * (u - 6)^2 + (((-1:ℝ)/54)) * (u - 6)^1 + (((4:ℝ)/27)))) (exp (-u) * (((1:ℝ)/6) - ((1:ℝ)/36) * (u - 6)^1 + ((1:ℝ)/216) * (u - 6)^2)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 6) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 6
    have hb := ((((h3.pow 2).const_mul (((1:ℝ)/216))).add ((h3.pow 1).const_mul (((-1:ℝ)/54)))).add_const (((4:ℝ)/27)))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (6:ℝ)..7, exp (-u) * (((1:ℝ)/6) - ((1:ℝ)/36) * (u - 6)^1 + ((1:ℝ)/216) * (u - 6)^2)
      = exp (-(6:ℝ)) * (((4:ℝ)/27)) - exp (-(7:ℝ)) * (((29:ℝ)/216)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (6:ℝ) ≤ 7) hi hg hP
  have h1 : exp (-(6:ℝ)) ≤ 0.0024787522 := by
    have hq := exp_neg_le_pow 6 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(6:ℝ)) ≤ (0.3678794412)^6 := hq
      _ ≤ 0.0024787522 := by norm_num
  have h2 : 0.000911881965 ≤ exp (-(7:ℝ)) := by
    have hq := pow_le_exp_neg 7 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.000911881965 ≤ (0.36787944116)^7 := by norm_num
      _ ≤ exp (-((7:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[7,8]`: polynomial majorant of `1/u` of degree 2, exact antiderivative. -/
private lemma slice_le_7 : ∫ u in (7:ℝ)..8, exp (-u) / u ≤ 0.000077855111 := by
  have hP : ∀ u ∈ Set.Icc (7:ℝ) 8,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/7) - ((1:ℝ)/49) * (u - 7)^1 + ((1:ℝ)/343) * (u - 7)^2) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 7 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/7) - ((1:ℝ)/49) * (u - 7)^1 + ((1:ℝ)/343) * (u - 7)^2) * u = exp (-u) * (1 + (u - 7)^3 / (7:ℝ)^3) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 7)^3 / (7:ℝ)^3 :=
      div_nonneg (pow_nonneg hw 3) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 7 8 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/7) - ((1:ℝ)/49) * (u - 7)^1 + ((1:ℝ)/343) * (u - 7)^2)) volume 7 8 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (7:ℝ) 8,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((((1:ℝ)/343)) * (u - 7)^2 + (((-5:ℝ)/343)) * (u - 7)^1 + (((44:ℝ)/343)))) (exp (-u) * (((1:ℝ)/7) - ((1:ℝ)/49) * (u - 7)^1 + ((1:ℝ)/343) * (u - 7)^2)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 7) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 7
    have hb := ((((h3.pow 2).const_mul (((1:ℝ)/343))).add ((h3.pow 1).const_mul (((-5:ℝ)/343)))).add_const (((44:ℝ)/343)))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (7:ℝ)..8, exp (-u) * (((1:ℝ)/7) - ((1:ℝ)/49) * (u - 7)^1 + ((1:ℝ)/343) * (u - 7)^2)
      = exp (-(7:ℝ)) * (((44:ℝ)/343)) - exp (-(8:ℝ)) * (((40:ℝ)/343)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (7:ℝ) ≤ 8) hi hg hP
  have h1 : exp (-(7:ℝ)) ≤ 0.000911882 := by
    have hq := exp_neg_le_pow 7 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(7:ℝ)) ≤ (0.3678794412)^7 := hq
      _ ≤ 0.000911882 := by norm_num
  have h2 : 0.000335462627 ≤ exp (-(8:ℝ)) := by
    have hq := pow_le_exp_neg 8 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.000335462627 ≤ (0.36787944116)^8 := by norm_num
      _ ≤ exp (-((8:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[8,9]`: polynomial majorant of `1/u` of degree 2, exact antiderivative. -/
private lemma slice_le_8 : ∫ u in (8:ℝ)..9, exp (-u) / u ≤ 0.000025226791 := by
  have hP : ∀ u ∈ Set.Icc (8:ℝ) 9,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/8) - ((1:ℝ)/64) * (u - 8)^1 + ((1:ℝ)/512) * (u - 8)^2) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 8 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/8) - ((1:ℝ)/64) * (u - 8)^1 + ((1:ℝ)/512) * (u - 8)^2) * u = exp (-u) * (1 + (u - 8)^3 / (8:ℝ)^3) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 8)^3 / (8:ℝ)^3 :=
      div_nonneg (pow_nonneg hw 3) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 8 9 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/8) - ((1:ℝ)/64) * (u - 8)^1 + ((1:ℝ)/512) * (u - 8)^2)) volume 8 9 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (8:ℝ) 9,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((0.001953125) * (u - 8)^2 + (-0.01171875) * (u - 8)^1 + (0.11328125))) (exp (-u) * (((1:ℝ)/8) - ((1:ℝ)/64) * (u - 8)^1 + ((1:ℝ)/512) * (u - 8)^2)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 8) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 8
    have hb := ((((h3.pow 2).const_mul (0.001953125)).add ((h3.pow 1).const_mul (-0.01171875))).add_const (0.11328125))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (8:ℝ)..9, exp (-u) * (((1:ℝ)/8) - ((1:ℝ)/64) * (u - 8)^1 + ((1:ℝ)/512) * (u - 8)^2)
      = exp (-(8:ℝ)) * (0.11328125) - exp (-(9:ℝ)) * (0.103515625) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (8:ℝ) ≤ 9) hi hg hP
  have h1 : exp (-(8:ℝ)) ≤ 0.0003354627 := by
    have hq := exp_neg_le_pow 8 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(8:ℝ)) ≤ (0.3678794412)^8 := hq
      _ ≤ 0.0003354627 := by norm_num
  have h2 : 0.000123409804 ≤ exp (-(9:ℝ)) := by
    have hq := pow_le_exp_neg 9 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.000123409804 ≤ (0.36787944116)^9 := by norm_num
      _ ≤ exp (-((9:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[9,10]`: polynomial majorant of `1/u` of degree 2, exact antiderivative. -/
private lemma slice_le_9 : ∫ u in (9:ℝ)..10, exp (-u) / u ≤ 0.00000829237 := by
  have hP : ∀ u ∈ Set.Icc (9:ℝ) 10,
      exp (-u) / u ≤ exp (-u) * (((1:ℝ)/9) - ((1:ℝ)/81) * (u - 9)^1 + ((1:ℝ)/729) * (u - 9)^2) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    have hw : (0:ℝ) ≤ u - 9 := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    have hid : exp (-u) * (((1:ℝ)/9) - ((1:ℝ)/81) * (u - 9)^1 + ((1:ℝ)/729) * (u - 9)^2) * u = exp (-u) * (1 + (u - 9)^3 / (9:ℝ)^3) := by ring
    rw [hid]
    have h9 : (0:ℝ) ≤ (u - 9)^3 / (9:ℝ)^3 :=
      div_nonneg (pow_nonneg hw 3) (by positivity)
    nlinarith [exp_pos (-u)]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 9 10 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u) * (((1:ℝ)/9) - ((1:ℝ)/81) * (u - 9)^1 + ((1:ℝ)/729) * (u - 9)^2)) volume 9 10 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (9:ℝ) 10,
      HasDerivAt (fun u : ℝ => -exp (-u) * ((((1:ℝ)/729)) * (u - 9)^2 + (((-7:ℝ)/729)) * (u - 9)^1 + (((74:ℝ)/729)))) (exp (-u) * (((1:ℝ)/9) - ((1:ℝ)/81) * (u - 9)^1 + ((1:ℝ)/729) * (u - 9)^2)) u := by
    intro u _
    have h3 : HasDerivAt (fun u : ℝ => u - 9) 1 u := by
      simpa using (hasDerivAt_id u).sub_const 9
    have hb := ((((h3.pow 2).const_mul (((1:ℝ)/729))).add ((h3.pow 1).const_mul (((-7:ℝ)/729)))).add_const (((74:ℝ)/729)))
    have hm := (hasDerivAt_neg_exp u).mul hb
    convert hm using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring_nf
  have heq : ∫ u in (9:ℝ)..10, exp (-u) * (((1:ℝ)/9) - ((1:ℝ)/81) * (u - 9)^1 + ((1:ℝ)/729) * (u - 9)^2)
      = exp (-(9:ℝ)) * (((74:ℝ)/729)) - exp (-(10:ℝ)) * (((68:ℝ)/729)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring_nf
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (9:ℝ) ≤ 10) hi hg hP
  have h1 : exp (-(9:ℝ)) ≤ 0.0001234099 := by
    have hq := exp_neg_le_pow 9 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(9:ℝ)) ≤ (0.3678794412)^9 := hq
      _ ≤ 0.0001234099 := by norm_num
  have h2 : 0.000045399929 ≤ exp (-(10:ℝ)) := by
    have hq := pow_le_exp_neg 10 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.000045399929 ≤ (0.36787944116)^10 := by norm_num
      _ ≤ exp (-((10:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[10,11]`: the constant majorant `1/u ≤ 1/10` already suffices. -/
private lemma slice_le_10 : ∫ u in (10:ℝ)..11, exp (-u) / u ≤ 0.00000286983 := by
  have hP : ∀ u ∈ Set.Icc (10:ℝ) 11, exp (-u) / u ≤ ((1:ℝ)/10) * exp (-u) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    nlinarith [exp_pos (-u), hu.1]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 10 11 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have heg : IntervalIntegrable (fun u : ℝ => exp (-u)) volume 10 11 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg : IntervalIntegrable (fun u : ℝ => ((1:ℝ)/10) * exp (-u)) volume 10 11 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (10:ℝ) 11, HasDerivAt (fun u : ℝ => -exp (-u)) (exp (-u)) u := by
    intro u _; exact hasDerivAt_neg_exp u
  have hval : ∫ u in (10:ℝ)..11, exp (-u) = exp (-(10:ℝ)) - exp (-(11:ℝ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF heg]
    ring
  have heq : ∫ u in (10:ℝ)..11, ((1:ℝ)/10) * exp (-u)
      = ((1:ℝ)/10) * (exp (-(10:ℝ)) - exp (-(11:ℝ))) := by
    rw [intervalIntegral.integral_const_mul, hval]
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (10:ℝ) ≤ 11) hi hg hP
  have h1 : exp (-(10:ℝ)) ≤ 0.0000454 := by
    have hq := exp_neg_le_pow 10 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(10:ℝ)) ≤ (0.3678794412)^10 := hq
      _ ≤ 0.0000454 := by norm_num
  have h2 : 0.0000167017 ≤ exp (-(11:ℝ)) := by
    have hq := pow_le_exp_neg 11 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.0000167017 ≤ (0.36787944116)^11 := by norm_num
      _ ≤ exp (-((11:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[11,12]`: the constant majorant `1/u ≤ 1/11` already suffices. -/
private lemma slice_le_11 : ∫ u in (11:ℝ)..12, exp (-u) / u ≤ 0.000000959781 := by
  have hP : ∀ u ∈ Set.Icc (11:ℝ) 12, exp (-u) / u ≤ ((1:ℝ)/11) * exp (-u) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    nlinarith [exp_pos (-u), hu.1]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 11 12 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have heg : IntervalIntegrable (fun u : ℝ => exp (-u)) volume 11 12 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg : IntervalIntegrable (fun u : ℝ => ((1:ℝ)/11) * exp (-u)) volume 11 12 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (11:ℝ) 12, HasDerivAt (fun u : ℝ => -exp (-u)) (exp (-u)) u := by
    intro u _; exact hasDerivAt_neg_exp u
  have hval : ∫ u in (11:ℝ)..12, exp (-u) = exp (-(11:ℝ)) - exp (-(12:ℝ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF heg]
    ring
  have heq : ∫ u in (11:ℝ)..12, ((1:ℝ)/11) * exp (-u)
      = ((1:ℝ)/11) * (exp (-(11:ℝ)) - exp (-(12:ℝ))) := by
    rw [intervalIntegral.integral_const_mul, hval]
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (11:ℝ) ≤ 12) hi hg hP
  have h1 : exp (-(11:ℝ)) ≤ 0.0000167018 := by
    have hq := exp_neg_le_pow 11 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(11:ℝ)) ≤ (0.3678794412)^11 := hq
      _ ≤ 0.0000167018 := by norm_num
  have h2 : 0.000006144212 ≤ exp (-(12:ℝ)) := by
    have hq := pow_le_exp_neg 12 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.000006144212 ≤ (0.36787944116)^12 := by norm_num
      _ ≤ exp (-((12:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- Slice `[12,13]`: the constant majorant `1/u ≤ 1/12` already suffices. -/
private lemma slice_le_12 : ∫ u in (12:ℝ)..13, exp (-u) / u ≤ 0.000000323665 := by
  have hP : ∀ u ∈ Set.Icc (12:ℝ) 13, exp (-u) / u ≤ ((1:ℝ)/12) * exp (-u) := by
    intro u hu
    have hu0 : (0:ℝ) < u := by linarith [hu.1]
    rw [div_le_iff₀ hu0]
    nlinarith [exp_pos (-u), hu.1]
  have hi : IntervalIntegrable (fun u : ℝ => exp (-u) / u) volume 12 13 :=
    intervalIntegrable_exp_div (by norm_num) (by norm_num)
  have heg : IntervalIntegrable (fun u : ℝ => exp (-u)) volume 12 13 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg : IntervalIntegrable (fun u : ℝ => ((1:ℝ)/12) * exp (-u)) volume 12 13 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hF : ∀ u ∈ Set.uIcc (12:ℝ) 13, HasDerivAt (fun u : ℝ => -exp (-u)) (exp (-u)) u := by
    intro u _; exact hasDerivAt_neg_exp u
  have hval : ∫ u in (12:ℝ)..13, exp (-u) = exp (-(12:ℝ)) - exp (-(13:ℝ)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF heg]
    ring
  have heq : ∫ u in (12:ℝ)..13, ((1:ℝ)/12) * exp (-u)
      = ((1:ℝ)/12) * (exp (-(12:ℝ)) - exp (-(13:ℝ))) := by
    rw [intervalIntegral.integral_const_mul, hval]
  have hmain := intervalIntegral.integral_mono_on (μ := volume)
    (by norm_num : (12:ℝ) ≤ 13) hi hg hP
  have h1 : exp (-(12:ℝ)) ≤ 0.0000061443 := by
    have hq := exp_neg_le_pow 12 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(12:ℝ)) ≤ (0.3678794412)^12 := hq
      _ ≤ 0.0000061443 := by norm_num
  have h2 : 0.000002260329 ≤ exp (-(13:ℝ)) := by
    have hq := pow_le_exp_neg 13 (x := 0.36787944116) (by norm_num)
      (by linarith [Real.exp_neg_one_gt_d9])
    calc 0.000002260329 ≤ (0.36787944116)^13 := by norm_num
      _ ≤ exp (-((13:ℕ):ℝ)) := hq
  linarith [hmain, heq, h1, h2]


/-- The tail from 13 on: 1/u is at most 1/13 and the integral of exp(-u) is exp(-13). -/
private lemma slice_le_tail : ∫ u in Set.Ioi (13:ℝ), exp (-u) / u ≤ 0.000000173877 := by
  have hpt : ∀ u ∈ Set.Ioi (13:ℝ), exp (-u) / u ≤ (1/13) * exp (-u) := by
    intro u hu
    have hu' : (13:ℝ) < u := hu
    have hu0 : (0:ℝ) < u := by linarith
    rw [div_le_iff₀ hu0]
    nlinarith [exp_pos (-u)]
  have hf : IntegrableOn (fun u : ℝ => exp (-u) / u) (Set.Ioi (13:ℝ)) :=
    integrableOn_exp_div 13 (by norm_num)
  have hg : IntegrableOn (fun u : ℝ => (1/13) * exp (-u)) (Set.Ioi (13:ℝ)) :=
    (integrableOn_exp_neg_Ioi 13).const_mul (1/13)
  have hmain : ∫ u in Set.Ioi (13:ℝ), exp (-u) / u
      ≤ ∫ u in Set.Ioi (13:ℝ), (1/13) * exp (-u) :=
    setIntegral_mono_on hf hg measurableSet_Ioi hpt
  have heq : ∫ u in Set.Ioi (13:ℝ), (1/13) * exp (-u) = (1/13) * exp (-(13:ℝ)) := by
    rw [integral_const_mul, integral_exp_neg_Ioi]
  have h1 : exp (-(13:ℝ)) ≤ 0.0000022604 := by
    have hq := exp_neg_le_pow 13 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
    calc exp (-(13:ℝ)) ≤ (0.3678794412)^13 := hq
      _ ≤ 0.0000022604 := by norm_num
  linarith [hmain, heq, h1]


/-- `hS u` is `3 exp(-u)/u` for `u ≥ 3`. -/
private lemma hS_eq_three (u : ℝ) (hu : 3 ≤ u) : hS u = 3 / u * exp (-u) := by
  unfold hS
  rcases eq_or_lt_of_le hu with h | h
  · rw [← h]; norm_num
  · rw [if_neg (by linarith), if_neg (by linarith)]

/-- `hS` is integrable above `1`, dominated by `3 exp(-u)`. -/
private lemma hS_integrableOn_one : IntegrableOn hS (Set.Ioi (1:ℝ)) := by
  have hmeas : Measurable hS := by
    unfold hS
    exact Measurable.ite measurableSet_Iic measurable_const
      (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))
  have hb : IntegrableOn (fun u : ℝ => 3 * exp (-u)) (Set.Ioi (1:ℝ)) :=
    (integrableOn_exp_neg_Ioi 1).const_mul 3
  refine hb.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : (1:ℝ) < u := hu
  have h0 : 0 ≤ hS u := (LeanLab.BS2022GRH.Envelope327.hS_pos (by linarith)).le
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  unfold hS
  split_ifs with h2 h3
  · have he : exp (-2) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    nlinarith [exp_pos (-u), he]
  · nlinarith [exp_pos (-u)]
  · have h1 : 3/u ≤ 3 := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < u)]
      linarith
    calc 3/u * exp (-u) ≤ 3 * exp (-u) :=
          mul_le_mul_of_nonneg_right h1 (exp_pos (-u)).le

/-- The integral of hS above 3 is at most 0.0391466, the sharp value being 0.0391451... -/
private lemma hS_Ioi_three_le : ∫ u in Set.Ioi (3:ℝ), hS u ≤ 0.0391466 := by
  have hpt : ∀ u ∈ Set.Ioi (3:ℝ), hS u = 3 * (exp (-u) / u) := by
    intro u hu
    have hu' : (3:ℝ) < u := hu
    rw [hS_eq_three u (le_of_lt hu')]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  have hi : IntegrableOn (fun u : ℝ => exp (-u) / u) (Set.Ioi (3:ℝ)) :=
    integrableOn_exp_div 3 (by norm_num)
  have e3 : ∫ u in Set.Ioi (3:ℝ), exp (-u)/u
      = (∫ u in (3:ℝ)..4, exp (-u)/u) + ∫ u in Set.Ioi (4:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 3))) (by norm_num : (3:ℝ) ≤ 4)
    linarith
  have e4 : ∫ u in Set.Ioi (4:ℝ), exp (-u)/u
      = (∫ u in (4:ℝ)..5, exp (-u)/u) + ∫ u in Set.Ioi (5:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 4))) (by norm_num : (4:ℝ) ≤ 5)
    linarith
  have e5 : ∫ u in Set.Ioi (5:ℝ), exp (-u)/u
      = (∫ u in (5:ℝ)..6, exp (-u)/u) + ∫ u in Set.Ioi (6:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 5))) (by norm_num : (5:ℝ) ≤ 6)
    linarith
  have e6 : ∫ u in Set.Ioi (6:ℝ), exp (-u)/u
      = (∫ u in (6:ℝ)..7, exp (-u)/u) + ∫ u in Set.Ioi (7:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 6))) (by norm_num : (6:ℝ) ≤ 7)
    linarith
  have e7 : ∫ u in Set.Ioi (7:ℝ), exp (-u)/u
      = (∫ u in (7:ℝ)..8, exp (-u)/u) + ∫ u in Set.Ioi (8:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 7))) (by norm_num : (7:ℝ) ≤ 8)
    linarith
  have e8 : ∫ u in Set.Ioi (8:ℝ), exp (-u)/u
      = (∫ u in (8:ℝ)..9, exp (-u)/u) + ∫ u in Set.Ioi (9:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 8))) (by norm_num : (8:ℝ) ≤ 9)
    linarith
  have e9 : ∫ u in Set.Ioi (9:ℝ), exp (-u)/u
      = (∫ u in (9:ℝ)..10, exp (-u)/u) + ∫ u in Set.Ioi (10:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 9))) (by norm_num : (9:ℝ) ≤ 10)
    linarith
  have e10 : ∫ u in Set.Ioi (10:ℝ), exp (-u)/u
      = (∫ u in (10:ℝ)..11, exp (-u)/u) + ∫ u in Set.Ioi (11:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 10))) (by norm_num : (10:ℝ) ≤ 11)
    linarith
  have e11 : ∫ u in Set.Ioi (11:ℝ), exp (-u)/u
      = (∫ u in (11:ℝ)..12, exp (-u)/u) + ∫ u in Set.Ioi (12:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 11))) (by norm_num : (11:ℝ) ≤ 12)
    linarith
  have e12 : ∫ u in Set.Ioi (12:ℝ), exp (-u)/u
      = (∫ u in (12:ℝ)..13, exp (-u)/u) + ∫ u in Set.Ioi (13:ℝ), exp (-u)/u := by
    have := intervalIntegral.integral_Ioi_sub_Ioi (hi.mono_set (Set.Ioi_subset_Ioi (by norm_num : (3:ℝ) ≤ 12))) (by norm_num : (12:ℝ) ≤ 13)
    linarith
  linarith [e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, slice_le_3, slice_le_4, slice_le_5, slice_le_6, slice_le_7, slice_le_8, slice_le_9, slice_le_10, slice_le_11, slice_le_12, slice_le_tail]


/-- A shift of the integration variable in an integral over `Ioi`. -/
private lemma integral_Ioi_sub_eq (f : ℝ → ℝ) (a c : ℝ) :
    ∫ x in Set.Ioi a, f (x - c) = ∫ x in Set.Ioi (a - c), f x := by
  have hkey : ∫ x, (Set.Ioi (a - c)).indicator f (x + (-c)) = ∫ x, (Set.Ioi (a - c)).indicator f x :=
    integral_add_right_eq_self _ _
  have h2 : ∫ x, (Set.Ioi (a - c)).indicator f (x + (-c)) = ∫ x in Set.Ioi a, f (x - c) := by
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : a < x
    · have h1 : x + (-c) ∈ Set.Ioi (a - c) := by
        simp only [Set.mem_Ioi]; linarith
      simp [Set.indicator, hx, h1, sub_eq_add_neg]
    · have h1 : ¬ (x + (-c) ∈ Set.Ioi (a - c)) := by
        simp only [Set.mem_Ioi]; linarith
      simp [Set.indicator, hx, h1, sub_eq_add_neg]
  rw [← h2, hkey, integral_indicator measurableSet_Ioi]

/-- `exp (-3)` and `exp (-2)` numerically. -/
private lemma exp_neg_two_le : exp (-(2:ℝ)) ≤ 0.1353352833 := by
  have hq := exp_neg_le_pow 2 (x := 0.3678794412) (by linarith [Real.exp_neg_one_lt_d9])
  calc exp (-(2:ℝ)) ≤ (0.3678794412)^2 := hq
    _ ≤ 0.1353352833 := by norm_num

private lemma exp_neg_two_ge : 0.135335283228 ≤ exp (-(2:ℝ)) := by
  have hq := pow_le_exp_neg 2 (x := 0.36787944116) (by norm_num)
    (by linarith [Real.exp_neg_one_gt_d9])
  calc 0.135335283228 ≤ (0.36787944116)^2 := by norm_num
    _ ≤ exp (-((2:ℕ):ℝ)) := hq

private lemma exp_neg_three_ge : 0.049787068363 ≤ exp (-(3:ℝ)) := by
  have hq := pow_le_exp_neg 3 (x := 0.36787944116) (by norm_num)
    (by linarith [Real.exp_neg_one_gt_d9])
  calc 0.049787068363 ≤ (0.36787944116)^3 := by norm_num
    _ ≤ exp (-((3:ℕ):ℝ)) := hq

/-- `∫ u in 2..3, hS u = exp (-2) - exp (-3)`. -/
private lemma hS_two_three : ∫ u in (2:ℝ)..3, hS u = exp (-2) - exp (-3) := by
  have hpt : ∀ u ∈ Set.uIcc (2:ℝ) 3, hS u = exp (-u) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (2:ℝ) ≤ 3)] at hu
    unfold hS
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]; norm_num
    · rw [if_neg (by linarith), if_pos hu.2]
  have hF : ∀ u ∈ Set.uIcc (2:ℝ) 3, HasDerivAt (fun u : ℝ => -exp (-u)) (exp (-u)) u := by
    intro u _; exact hasDerivAt_neg_exp u
  have hg : IntervalIntegrable (fun u : ℝ => exp (-u)) volume 2 3 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have key : ∫ u in (2:ℝ)..3, exp (-u) = exp (-2) - exp (-3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
    ring
  rw [← key]
  exact intervalIntegral.integral_congr hpt

/-- `∫ u in Ioi 2, hS u = exp (-2) - exp (-3) + ∫ u in Ioi 3, hS u`. -/
private lemma hS_Ioi_two_eq : ∫ u in Set.Ioi (2:ℝ), hS u
    = (exp (-2) - exp (-3)) + ∫ u in Set.Ioi (3:ℝ), hS u := by
  have h2 : IntegrableOn hS (Set.Ioi (2:ℝ)) :=
    hS_integrableOn_one.mono_set (Set.Ioi_subset_Ioi (by norm_num : (1:ℝ) ≤ 2))
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi h2 (by norm_num : (2:ℝ) ≤ 3)
  rw [hS_two_three] at hsplit
  linarith


/-- Phi is nondecreasing on the interval from 2 to 3. -/
private lemma Phi_mono : ∀ s ∈ Set.Icc (2:ℝ) 3,
    0.9607 * 2 * exp (-2) - exp (-2) * (4 - 2) + exp (-3)
      ≤ 0.9607 * s * exp (-s) - exp (-2) * (4 - s) + exp (-3) := by
  have hderiv : ∀ x ∈ interior (Set.Icc (2:ℝ) 3),
      0 ≤ deriv (fun s : ℝ => 0.9607 * s * exp (-s) - exp (-2) * (4 - s) + exp (-3)) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hΦ : HasDerivAt (fun s : ℝ => 0.9607 * s * exp (-s) - exp (-2) * (4 - s) + exp (-3))
        (0.9607 * (exp (-x) - x * exp (-x)) + exp (-2)) x := by
      have h1 : HasDerivAt (fun s : ℝ => s * exp (-s)) (exp (-x) - x * exp (-x)) x := by
        have hb : HasDerivAt (fun s : ℝ => s * exp (-s)) (1 * exp (-x) + x * (-exp (-x))) x :=
          (hasDerivAt_id x).mul (hasDerivAt_exp_neg x)
        convert hb using 1
        ring
      have h2 : HasDerivAt (fun s : ℝ => 0.9607 * (s * exp (-s)))
          (0.9607 * (exp (-x) - x * exp (-x))) x := h1.const_mul 0.9607
      have h3 : HasDerivAt (fun s : ℝ => exp (-2) * (4 - s)) (-(exp (-2))) x := by
        have hb : HasDerivAt (fun s : ℝ => (4:ℝ) - s) (-1) x := by
          simpa using (hasDerivAt_id x).const_sub 4
        have := hb.const_mul (exp (-2))
        convert this using 1
        ring
      have h4 : HasDerivAt (fun s : ℝ => 0.9607 * (s * exp (-s)) - exp (-2) * (4 - s))
          (0.9607 * (exp (-x) - x * exp (-x)) + exp (-2)) x := by
        have := h2.sub h3
        convert this using 1
        ring
      have h5 := h4.add_const (exp (-3))
      convert h5 using 1
      funext v
      ring
    rw [hΦ.deriv]
    have hxe : x - 1 ≤ exp (x - 2) := by
      have := Real.add_one_le_exp (x - 2)
      linarith
    have hmul := mul_le_mul_of_nonneg_right hxe (exp_pos (-x)).le
    have heq : exp (x - 2) * exp (-x) = exp (-2) := by
      rw [← exp_add]; ring_nf
    have hkey : (x - 1) * exp (-x) ≤ exp (-2) := by linarith [hmul, heq]
    have hstep : 0.9607 * (exp (-x) - x * exp (-x)) = -(0.9607 * ((x - 1) * exp (-x))) := by ring
    rw [hstep]
    nlinarith [exp_pos (-x), exp_pos (-2), hkey]
  have hcont : ContinuousOn
      (fun s : ℝ => 0.9607 * s * exp (-s) - exp (-2) * (4 - s) + exp (-3)) (Set.Icc (2:ℝ) 3) :=
    Continuous.continuousOn (by fun_prop)
  have hdiff : DifferentiableOn ℝ
      (fun s : ℝ => 0.9607 * s * exp (-s) - exp (-2) * (4 - s) + exp (-3))
      (interior (Set.Icc (2:ℝ) 3)) := by
    intro x _
    exact (by fun_prop : DifferentiableAt ℝ
      (fun s : ℝ => 0.9607 * s * exp (-s) - exp (-2) * (4 - s) + exp (-3)) x).differentiableWithinAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (2:ℝ) 3) hcont hdiff hderiv
  intro s hs
  exact hmono (by norm_num : (2:ℝ) ∈ Set.Icc 2 3) hs hs.1

/-- LEAF: BJS Lemma 10 display 25 at s0 equal to 2 with kappa_2 equal to 0.9607, where H of s
is the integral of h of t minus 1 over t above s, display 24, and h is display 7. Class HARD:
the paper reduces it to display 27 and a monotonicity claim plus the exponential integral
E1 of 3 to five digits; the maximum of H of s over s h of s is alpha equal to 0.96068 at s
equal to 2, so the margin is about 2e-5. Checked numerically in this session on s from 2 to 12. -/
theorem bjs_lemma10_H_le (s : ℝ) (hs : 2 ≤ s) :
    ∫ t in Ioi s, hS (t - 1) ≤ 0.9607 * s * hS s := by
  have hsub : ∫ t in Set.Ioi s, hS (t - 1) = ∫ u in Set.Ioi (s - 1), hS u := by
    rw [integral_Ioi_sub_eq hS s 1]
  rw [hsub]
  rcases le_or_gt s 3 with h3 | h3
  · -- `2 ≤ s ≤ 3`
    have hs1 : (1:ℝ) ≤ s - 1 := by linarith
    have e1 : ∫ u in Set.Ioi (s - 1), hS u
        = (∫ u in (s - 1)..2, hS u) + ∫ u in Set.Ioi (2:ℝ), hS u := by
      have h2 : IntegrableOn hS (Set.Ioi (s - 1)) :=
        hS_integrableOn_one.mono_set (Set.Ioi_subset_Ioi hs1)
      have hsplit := intervalIntegral.integral_Ioi_sub_Ioi h2 (by linarith : s - 1 ≤ 2)
      linarith
    have v1 : ∫ u in (s - 1)..2, hS u = exp (-2) * (3 - s) := by
      have hpt : ∀ u ∈ Set.uIcc (s - 1) 2, hS u = exp (-2) := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith : s - 1 ≤ 2)] at hu
        unfold hS
        rw [if_pos hu.2]
      rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const]
      ring
    have hs3 : hS s = exp (-s) := by
      unfold hS
      rcases eq_or_lt_of_le hs with h | h
      · rw [← h]; norm_num
      · rw [if_neg (by linarith), if_pos h3]
    have hPhi2 : (0.0391466:ℝ) ≤ 0.9607 * 2 * exp (-2) - exp (-2) * (4 - 2) + exp (-3) := by
      have h1 := exp_neg_three_ge
      have h2 := exp_neg_two_le
      nlinarith [h1, h2]
    have hPhi := Phi_mono s ⟨hs, h3⟩
    rw [hs3]
    have hD := hS_Ioi_three_le
    have e2 := hS_Ioi_two_eq
    linarith [e1, v1, e2, hD, hPhi, hPhi2]
  · rcases le_or_gt s 4 with h4 | h4
    · -- `3 < s ≤ 4`
      have hs2 : (2:ℝ) ≤ s - 1 := by linarith
      have e1 : ∫ u in Set.Ioi (s - 1), hS u
          = (∫ u in (s - 1)..3, hS u) + ∫ u in Set.Ioi (3:ℝ), hS u := by
        have h2 : IntegrableOn hS (Set.Ioi (s - 1)) :=
          hS_integrableOn_one.mono_set (Set.Ioi_subset_Ioi (by linarith : (1:ℝ) ≤ s - 1))
        have hsplit := intervalIntegral.integral_Ioi_sub_Ioi h2 (by linarith : s - 1 ≤ 3)
        linarith
      have v1 : ∫ u in (s - 1)..3, hS u = exp (-(s - 1)) - exp (-3) := by
        have hpt : ∀ u ∈ Set.uIcc (s - 1) 3, hS u = exp (-u) := by
          intro u hu
          rw [Set.uIcc_of_le (by linarith : s - 1 ≤ 3)] at hu
          unfold hS
          rcases eq_or_lt_of_le hu.1 with h | h
          · rw [← h]
            rw [if_neg (by linarith), if_pos (by linarith)]
          · rw [if_neg (by linarith), if_pos hu.2]
        have hF : ∀ u ∈ Set.uIcc (s - 1) 3, HasDerivAt (fun u : ℝ => -exp (-u)) (exp (-u)) u := by
          intro u _; exact hasDerivAt_neg_exp u
        have hg : IntervalIntegrable (fun u : ℝ => exp (-u)) volume (s - 1) 3 := by
          apply Continuous.intervalIntegrable
          fun_prop
        have key : ∫ u in (s - 1)..3, exp (-u) = exp (-(s - 1)) - exp (-3) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hg]
          ring
        rw [← key]
        exact intervalIntegral.integral_congr hpt
      have hs3 : hS s = 3 / s * exp (-s) := hS_eq_three s (le_of_lt h3)
      have hDcrude : ∫ u in Set.Ioi (3:ℝ), hS u ≤ exp (-3) := by
        have hpt : ∀ u ∈ Set.Ioi (3:ℝ), hS u ≤ exp (-u) := by
          intro u hu
          have hu' : (3:ℝ) < u := hu
          rw [hS_eq_three u (le_of_lt hu')]
          have hu1 : 3/u ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          calc 3/u * exp (-u) ≤ 1 * exp (-u) := by
                apply mul_le_mul_of_nonneg_right hu1 (exp_pos (-u)).le
            _ = exp (-u) := by ring
        have hf : IntegrableOn hS (Set.Ioi (3:ℝ)) :=
          hS_integrableOn_one.mono_set (Set.Ioi_subset_Ioi (by norm_num : (1:ℝ) ≤ 3))
        have hg : IntegrableOn (fun u : ℝ => exp (-u)) (Set.Ioi (3:ℝ)) :=
          integrableOn_exp_neg_Ioi 3
        have hmain := setIntegral_mono_on hf hg measurableSet_Ioi hpt
        rw [integral_exp_neg_Ioi] at hmain
        exact hmain
      have hrew : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
      have hcoef : 0.9607 * s * (3 / s * exp (-s)) = 2.8821 * exp (-s) := by
        have hs0 : (0:ℝ) < s := by linarith
        field_simp
        ring
      rw [hs3, hcoef]
      calc ∫ u in Set.Ioi (s - 1), hS u
          = (exp (-(s - 1)) - exp (-3)) + ∫ u in Set.Ioi (3:ℝ), hS u := by rw [e1, v1]
        _ ≤ (exp (-(s - 1)) - exp (-3)) + exp (-3) := by linarith [hDcrude]
        _ = exp (-(s - 1)) := by ring
        _ = exp 1 * exp (-s) := hrew
        _ ≤ 2.8821 * exp (-s) := by
            apply mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9] :
              exp 1 ≤ (2.8821:ℝ)) (exp_pos (-s)).le
    · -- `4 < s`
      have hs3 : hS s = 3 / s * exp (-s) := hS_eq_three s (by linarith)
      have hs1 : (1:ℝ) ≤ s - 1 := by linarith
      have hpt : ∀ u ∈ Set.Ioi (s - 1), hS u ≤ (3/(s - 1)) * exp (-u) := by
        intro u hu
        have hu' : s - 1 < u := hu
        have h3' : (3:ℝ) ≤ u := by linarith
        rw [hS_eq_three u h3']
        have hsp : (0:ℝ) < s - 1 := by linarith
        have hle : 3/u ≤ 3/(s - 1) := by
          apply div_le_div_of_nonneg_left (by norm_num) hsp (by linarith)
        nlinarith [exp_pos (-u)]
      have hf : IntegrableOn hS (Set.Ioi (s - 1)) :=
        hS_integrableOn_one.mono_set (Set.Ioi_subset_Ioi hs1)
      have hg : IntegrableOn (fun u : ℝ => (3/(s - 1)) * exp (-u)) (Set.Ioi (s - 1)) :=
        (integrableOn_exp_neg_Ioi (s - 1)).const_mul (3/(s - 1))
      have hmain : ∫ u in Set.Ioi (s - 1), hS u
          ≤ ∫ u in Set.Ioi (s - 1), (3/(s - 1)) * exp (-u) :=
        setIntegral_mono_on hf hg measurableSet_Ioi hpt
      rw [integral_const_mul, integral_exp_neg_Ioi] at hmain
      have hrew : exp (-(s - 1)) = exp 1 * exp (-s) := by rw [← exp_add]; ring_nf
      rw [hrew] at hmain
      have hs0 : (0:ℝ) < s := by linarith
      have hcoef : 0.9607 * s * (3 / s * exp (-s)) = 2.8821 * exp (-s) := by
        field_simp
        ring
      rw [hs3, hcoef]
      have hsp : (0:ℝ) < s - 1 := by linarith
      have hsp3 : (3:ℝ) ≤ s - 1 := by linarith
      have he : exp 1 ≤ 2.8821 := by linarith [Real.exp_one_lt_d9]
      have hkey : 3 * exp 1 ≤ 2.8821 * (s - 1) := by nlinarith [he, hsp3]
      have hkey2 : 3 * exp 1 / (s - 1) ≤ 2.8821 := by
        rw [div_le_iff₀ hsp]
        linarith [hkey]
      calc ∫ u in Set.Ioi (s - 1), hS u
          ≤ (3/(s - 1)) * (exp 1 * exp (-s)) := hmain
        _ = (3 * exp 1 / (s - 1)) * exp (-s) := by ring
        _ ≤ 2.8821 * exp (-s) := by
            apply mul_le_mul_of_nonneg_right hkey2 (exp_pos (-s)).le
/-- LEAF: BJS Lemma 10 display 26 with kappa tilde equal to 0.9214: H of 3 is at most
kappa tilde s h of s for s from 1 to 3. Class MEDIUM: the paper uses H of 3 equal to
H of 2 minus e^-2 and the decrease of s e^-s, with 2 alpha minus 1 at most 0.9214, which
again needs E1 of 3 to about four digits. Checked numerically in this session. -/
theorem bjs_lemma10_H3_le (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    ∫ t in Ioi (3 : ℝ), hS (t - 1) ≤ 0.9214 * s * hS s := by
  have hsub : ∫ t in Set.Ioi (3:ℝ), hS (t - 1) = ∫ u in Set.Ioi (2:ℝ), hS u := by
    rw [integral_Ioi_sub_eq hS 3 1]
    norm_num
  rw [hsub]
  have hmin : exp (-2) ≤ s * hS s := by
    rcases le_or_gt s 2 with h | h
    · have hseq : hS s = exp (-2) := by
        unfold hS
        rw [if_pos h]
      rw [hseq]
      nlinarith [exp_pos (-2), hs1]
    · have hseq : hS s = exp (-s) := by
        unfold hS
        rw [if_neg (not_le.mpr h), if_pos hs3]
      rw [hseq]
      have hlog : s - 2 ≤ log s := by
        have hs0 : (0:ℝ) < s := by linarith
        have h1 : log (3/s) ≤ 3/s - 1 := Real.log_le_sub_one_of_pos (by positivity)
        have h2 : log (3/s) = log 3 - log s := Real.log_div (by norm_num) (ne_of_gt hs0)
        have h3 : (1:ℝ) < log 3 := by linarith [Real.log_three_gt_d9]
        have h4 : s + 3/s ≤ 4 := by
          have key : 3/s ≤ 4 - s := by
            rw [div_le_iff₀ hs0]
            have h5 : (s - 1) * (s - 3) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
            nlinarith [h5]
          linarith
        linarith
      have hexp_le : exp (s - 2) ≤ s := by
        have h := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by linarith : (0:ℝ) < s)] at h
      have hkey : exp (-2) = exp (-s) * exp (s - 2) := by
        rw [← exp_add]; ring_nf
      have hmul := mul_le_mul_of_nonneg_left hexp_le (exp_pos (-s)).le
      rw [hkey]
      linarith [hmul]
  have e2 := hS_Ioi_two_eq
  have hD := hS_Ioi_three_le
  have h1 := exp_neg_two_le
  have h2 := exp_neg_two_ge
  have h3 := exp_neg_three_ge
  have hmin2 : (0.9214:ℝ) * exp (-2) ≤ 0.9214 * (s * hS s) := by
    apply mul_le_mul_of_nonneg_left hmin (by norm_num)
  linarith [e2, hD, h1, h2, h3, hmin2]
/-- Proved: h of u is at most e^-u for u at least 1, display 7. -/
theorem hS_le_exp_neg (u : ℝ) (hu : 1 ≤ u) : hS u ≤ exp (-u) := by
  unfold hS
  split_ifs with h2 h3
  · exact exp_le_exp.mpr (by linarith)
  · exact le_rfl
  · have hu0 : 0 < u := by linarith
    have : 3 / u ≤ 1 := by rw [div_le_one hu0]; linarith
    have he := (exp_pos (-u)).le
    nlinarith

/-- Proved: h of display 7 is measurable. -/
theorem hS_measurable : Measurable hS := by
  unfold hS
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop))

/-- Proved: t maps to h of t minus 1 is integrable above any L at least 2, so H of display 24
is a genuine integral. -/
theorem hS_shift_integrableOn (L : ℝ) (hL : 2 ≤ L) :
    IntegrableOn (fun t => hS (t - 1)) (Ioi L) := by
  have hb : IntegrableOn (fun t : ℝ => exp 1 * exp (-t)) (Ioi L) :=
    (integrableOn_exp_neg_Ioi L).const_mul _
  refine hb.mono' ((hS_measurable.comp (measurable_id.sub_const 1)).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : L < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (LeanLab.BS2022GRH.Envelope327.hS_pos (by linarith)).le]
  calc hS (t - 1) ≤ exp (-(t - 1)) := hS_le_exp_neg _ (by linarith)
    _ = exp 1 * exp (-t) := by rw [← exp_add]; ring_nf

/-- Proved: a nonnegative integrand bounded by C h of t minus 1 above L has integral at most
C H of L, the integral step of Nathanson's induction. -/
theorem shifted_integral_le (f : ℝ → ℝ) (C L : ℝ) (hL : 2 ≤ L)
    (h0 : ∀ t, L < t → 0 ≤ f (t - 1)) (hle : ∀ t, L < t → f (t - 1) ≤ C * hS (t - 1)) :
    ∫ t in Ioi L, f (t - 1) ≤ C * ∫ t in Ioi L, hS (t - 1) := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ ((hS_shift_integrableOn L hL).const_mul C) ?_
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => h0 t ht)
  · exact (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht => hle t ht)

/-- Display 18 with c_n equal to 0.9607 for every n at least 1, on the domain of display 18,
by Nathanson's induction. CONDITIONAL ON bjs_lemma10_H_le and bjs_lemma10_H3_le. -/
theorem bound18 (n : ℕ) (hn : 1 ≤ n) (s : ℝ) (hs : if n % 2 = 1 then 1 ≤ s else 2 ≤ s) :
    delayTerm n s ≤ 2 * exp 2 * (0.9607 : ℝ) ^ (n - 1) * hS s := by
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
  · have hs1 : 1 ≤ s := by simpa using hs
    have hs0 : 0 < s := by linarith
    simp only [delayTerm, Nat.sub_self, pow_zero, mul_one]
    rw [div_le_iff₀ hs0]
    have hm : max (3 - s) 0 = 0 ∨ (max (3 - s) 0 = 3 - s ∧ s ≤ 3) := by
      rcases le_total (3 - s) 0 with h | h
      · left; exact max_eq_right h
      · right; exact ⟨max_eq_left h, by linarith⟩
    unfold hS
    split_ifs with ha hb
    · have hk : 2 * exp 2 * exp (-2) = 2 := by rw [mul_assoc, ← exp_add]; simp
      rw [hk]; rcases hm with h | ⟨h, _⟩ <;> rw [h] <;> linarith
    · have hk : 2 * exp 2 * exp (-s) = 2 * exp (2 - s) := by
        rw [mul_assoc, ← exp_add]; ring_nf
      rw [hk]
      have ha' : 2 < s := not_le.mp ha
      have he : exp (-1) ≤ exp (2 - s) := exp_le_exp.mpr (by linarith)
      have he1 : (1 : ℝ) / 4 ≤ exp (-1) := by
        rw [exp_neg, one_div]
        apply inv_anti₀ (exp_pos 1)
        linarith [exp_one_lt_d9]
      rcases hm with h | ⟨h, _⟩ <;> rw [h] <;> nlinarith
    · have : max (3 - s) 0 = 0 := max_eq_right (by linarith)
      rw [this]; positivity
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have IH : ∀ u : ℝ, (if (m + 1) % 2 = 1 then 1 ≤ u else 2 ≤ u) →
        delayTerm (m + 1) u ≤ 2 * exp 2 * (0.9607 : ℝ) ^ m * hS u := by
      intro u hu
      have := ih (m + 1) (by omega) (by omega) u hu
      rwa [show m + 1 - 1 = m by omega] at this
    have hs0 : 0 < s := by
      split_ifs at hs <;> linarith
    have hC : 0 ≤ 2 * exp 2 * (0.9607 : ℝ) ^ m := by positivity
    rw [delayTerm, div_le_iff₀ hs0]
    by_cases ho : (m + 2) % 2 = 1
    · rw [if_pos ho] at hs ⊢
      have hm1 : ¬ (m + 1) % 2 = 1 := by omega
      have hL : 2 ≤ max s 3 := le_trans (by norm_num) (le_max_right s 3)
      have key := shifted_integral_le (delayTerm (m + 1)) (2 * exp 2 * (0.9607 : ℝ) ^ m)
        (max s 3) hL
        (fun t ht => delayTerm_nonneg (m + 1) (t - 1)
          (by rw [if_neg hm1]; linarith [le_max_right s 3]))
        (fun t ht => IH (t - 1) (by rw [if_neg hm1]; linarith [le_max_right s 3]))
      have hH : ∫ t in Ioi (max s 3), hS (t - 1) ≤ 0.9607 * s * hS s := by
        have hhs := (LeanLab.BS2022GRH.Envelope327.hS_pos hs).le
        rcases le_total s 3 with h3 | h3
        · rw [max_eq_right h3]
          have := bjs_lemma10_H3_le s hs h3
          nlinarith [mul_nonneg hs0.le hhs]
        · rw [max_eq_left h3]; exact bjs_lemma10_H_le s (by linarith)
      calc ∫ t in Ioi (max s 3), delayTerm (m + 1) (t - 1)
          ≤ 2 * exp 2 * (0.9607 : ℝ) ^ m * ∫ t in Ioi (max s 3), hS (t - 1) := key
        _ ≤ 2 * exp 2 * (0.9607 : ℝ) ^ m * (0.9607 * s * hS s) :=
            mul_le_mul_of_nonneg_left hH hC
        _ = 2 * exp 2 * (0.9607 : ℝ) ^ (m + 2 - 1) * hS s * s := by
            rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
    · rw [if_neg ho] at hs ⊢
      have hm1 : (m + 1) % 2 = 1 := by omega
      have key := shifted_integral_le (delayTerm (m + 1)) (2 * exp 2 * (0.9607 : ℝ) ^ m)
        s hs
        (fun t ht => delayTerm_nonneg (m + 1) (t - 1)
          (by rw [if_pos hm1]; linarith [show s < t from ht]))
        (fun t ht => IH (t - 1) (by rw [if_pos hm1]; linarith [show s < t from ht]))
      have hH := bjs_lemma10_H_le s hs
      calc ∫ t in Ioi s, delayTerm (m + 1) (t - 1)
          ≤ 2 * exp 2 * (0.9607 : ℝ) ^ m * ∫ t in Ioi s, hS (t - 1) := key
        _ ≤ 2 * exp 2 * (0.9607 : ℝ) ^ m * (0.9607 * s * hS s) :=
            mul_le_mul_of_nonneg_left hH hC
        _ = 2 * exp 2 * (0.9607 : ℝ) ^ (m + 2 - 1) * hS s * s := by
            rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring

/-- The leaf delay_odd_at_three_bound verbatim. CONDITIONAL ON the two Lemma 10 LEAFs. -/
theorem delay_odd_at_three_bound_split (n : ℕ) (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    delayTerm n 3 ≤ 2 * exp 2 * (0.9607 : ℝ) ^ (n - 1) * exp (-3) := by
  have h := bound18 n (by omega) 3 (by rw [if_pos hodd]; norm_num)
  have h3 : hS 3 = exp (-3) := by norm_num [hS]
  rwa [h3] at h

/-- The leaf delay_even_bound_two_three verbatim. CONDITIONAL ON the two Lemma 10 LEAFs. -/
theorem delay_even_bound_two_three_split (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) (s : ℝ)
    (hs2 : 2 ≤ s) (hs3 : s ≤ 3) :
    delayTerm n s ≤ 2 * exp 2 * (0.9607 : ℝ) ^ (n - 1) * exp (-s) := by
  have h := bound18 n (by omega) s (by rw [if_neg (by omega)]; exact hs2)
  have hh : hS s = exp (-s) := by
    unfold hS
    split_ifs <;> first | rfl | (rw [show s = 2 by linarith]) | (exfalso; linarith)
  rwa [hh] at h

/-- The leaf delay_even_bound_three_four verbatim. CONDITIONAL ON the two Lemma 10 LEAFs. -/
theorem delay_even_bound_three_four_split (n : ℕ) (hn : 2 ≤ n) (heven : n % 2 = 0) (s : ℝ)
    (hs3 : 3 ≤ s) (hs4 : s ≤ 4) :
    delayTerm n s ≤ 2 * exp 2 * (0.9607 : ℝ) ^ (n - 1) * (3 / s * exp (-s)) := by
  have h := bound18 n (by omega) s (by rw [if_neg (by omega)]; linarith)
  have hh : hS s = 3 / s * exp (-s) := by
    unfold hS
    split_ifs <;> first | rfl | (exfalso; linarith) | (rw [show s = 3 by linarith]; norm_num)
  rwa [hh] at h


end

end LeanLab.BS2022GRH.Decomp327a

#print axioms LeanLab.BS2022GRH.Decomp327a.bjs_lemma10_H_le
#print axioms LeanLab.BS2022GRH.Decomp327a.bjs_lemma10_H3_le
#print axioms LeanLab.BS2022GRH.Decomp327a.hS_le_exp_neg
#print axioms LeanLab.BS2022GRH.Decomp327a.hS_measurable
#print axioms LeanLab.BS2022GRH.Decomp327a.hS_shift_integrableOn
#print axioms LeanLab.BS2022GRH.Decomp327a.shifted_integral_le
#print axioms LeanLab.BS2022GRH.Decomp327a.bound18
#print axioms LeanLab.BS2022GRH.Decomp327a.delay_odd_at_three_bound_split
#print axioms LeanLab.BS2022GRH.Decomp327a.delay_even_bound_two_three_split
#print axioms LeanLab.BS2022GRH.Decomp327a.delay_even_bound_three_four_split
