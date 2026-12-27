import Mathlib
import LeanLab.HelfgottMajor.SPLIT_S1_hurwitzZeta_EM2_eq

/-!
# Upper grid finite certificate helpers for conductor 13, tag q3m8v

Helper lemmas and finite-arithmetic phase composition for
`SPLIT_critical_zero_height_grid_u13_q3m8v.lean`. All constants are checked by
`decide +kernel` on exact integer arithmetic in the importing module.
-/
namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set
open MeasureTheory Filter Topology HurwitzZeta

section TailF5996

open MeasureTheory Filter Topology HurwitzZeta

/-- The fractional part has right derivative `1` everywhere. -/
lemma hasDerivWithinAt_fract_q3m8v (x : ℝ) : HasDerivWithinAt Int.fract 1 (Ioi x) x := by
  have hlt : x < ⌊x⌋ + 1 := Int.lt_floor_add_one x
  have hev : Int.fract =ᶠ[𝓝[>] x] fun y => y - ⌊x⌋ := by
    filter_upwards [Ico_mem_nhdsGT hlt] with y hy
    have : ⌊y⌋ = ⌊x⌋ := by
      rw [Int.floor_eq_iff]
      exact ⟨(Int.floor_le x).trans hy.1, hy.2⟩
    rw [Int.fract, this]
  have h1 : HasDerivWithinAt (fun y : ℝ => y - ⌊x⌋) 1 (Ioi x) x :=
    ((hasDerivAt_id x).sub_const _).hasDerivWithinAt
  exact h1.congr_of_eventuallyEq hev (by rw [Int.fract])

/-- `B₂({x})` is continuous, since `B₂(0) = B₂(1)`. -/
lemma continuous_B2fract_q3m8v :
    Continuous fun x : ℝ => (Int.fract x) ^ 2 - Int.fract x + 1 / 6 :=
  ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 2 - y + 1 / 6) (by fun_prop) (by norm_num)

/-- A bounded measurable real weight times `x^a`, `Re a < -1`, is integrable on `(c, ∞)`. -/
lemma integrableOn_weight_cpow_q3m8v {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ x, |g x| ≤ C) {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : a.re < -1) :
    IntegrableOn (fun x : ℝ => ((g x : ℝ) : ℂ) * (x : ℂ) ^ a) (Ioi c) := by
  have hint : IntegrableOn (fun x : ℝ => C * x ^ a.re) (Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt ha hc).const_mul C
  refine hint.mono' ?_ ?_
  · exact ((Complex.measurable_ofReal.comp hg).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mem_Ioi] at hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.rpow_nonneg (by linarith) _)

/-- Integration by parts on `(c, ∞)`: for `P` continuous with right derivative `p`, both bounded,
and `Re a < -1`, `∫ p x x^a + a ∫ P x x^(a-1) = -P(c) c^a`. -/
lemma ibp_gen_q3m8v {P p : ℝ → ℝ} (hPc : Continuous P)
    (hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x) (hPm : Measurable P) (hpm : Measurable p)
    {C C' : ℝ} (hPb : ∀ x, |P x| ≤ C) (hpb : ∀ x, |p x| ≤ C')
    {c : ℝ} (hc : 0 < c) {a : ℂ} (ha : a.re < -1) :
    (∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ a) +
      a * ∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) =
      -((P c : ℝ) : ℂ) * (c : ℂ) ^ a := by
  set f1 : ℝ → ℂ := fun x => ((p x : ℝ) : ℂ) * (x : ℂ) ^ a with hf1
  set f2 : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ (a - 1) with hf2
  set G : ℝ → ℂ := fun x => ((P x : ℝ) : ℂ) * (x : ℂ) ^ a with hG
  have i1 : IntegrableOn f1 (Ioi c) := integrableOn_weight_cpow_q3m8v hpm hpb hc ha
  have i2 : IntegrableOn f2 (Ioi c) :=
    integrableOn_weight_cpow_q3m8v hPm hPb hc (by simp only [sub_re, one_re]; linarith)
  have i12 : IntegrableOn (fun x => f1 x + a * f2 x) (Ioi c) := i1.add (i2.const_mul _)
  have hr : a ≠ 0 := by intro h; rw [h] at ha; simp at ha; linarith
  have hderiv : ∀ x ∈ Ioi c, HasDerivWithinAt G (f1 x + a * f2 x) (Ioi x) x := by
    intro x hx
    rw [mem_Ioi] at hx
    have hp : HasDerivAt (fun y : ℝ => (y : ℂ) ^ a) (a * (x : ℂ) ^ (a - 1)) x :=
      hasDerivAt_ofReal_cpow_const (by linarith) hr
    have := (hPd x).ofReal_comp.mul hp.hasDerivWithinAt
    convert this using 1
    simp only [hf1, hf2]
    ring
  have hGcont : ∀ b : ℝ, ContinuousOn G (Icc c b) := by
    intro b
    refine ContinuousOn.mul (Complex.continuous_ofReal.comp hPc).continuousOn ?_
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hc hx.1
    exact (hasDerivAt_ofReal_cpow_const hx0.ne' hr).continuousAt.continuousWithinAt
  have hfin : ∀ n : ℕ, ∫ x in c..(c + n), (f1 x + a * f2 x) = G (c + n) - G c := by
    intro n
    have hn' : c ≤ c + (n : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) n]
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hn' (hGcont (c + n))
    · intro x hx
      exact hderiv x (by rw [mem_Ioi]; exact hx.1)
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hn').mpr
        (i12.mono_set Ioc_subset_Ioi_self)
  have his : Tendsto (fun n : ℕ => c + (n : ℝ)) atTop atTop := by
    simpa only [add_comm] using
      (tendsto_atTop_add_const_right atTop c tendsto_natCast_atTop_atTop)
  have hlim1 : Tendsto (fun n : ℕ => ∫ x in c..(c + n), (f1 x + a * f2 x)) atTop
      (𝓝 (∫ x in Ioi c, (f1 x + a * f2 x))) :=
    intervalIntegral_tendsto_integral_Ioi c i12 his
  have hbase : Tendsto (fun n : ℕ => (c + (n : ℝ)) ^ a.re) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := -a.re) (by linarith)).comp his
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, neg_neg]
  have hlim2 : Tendsto (fun n : ℕ => ∫ x in c..(c + n), (f1 x + a * f2 x)) atTop
      (𝓝 (0 - ((P c : ℝ) : ℂ) * (c : ℂ) ^ a)) := by
    have h0 : Tendsto (fun n : ℕ => G (c + n)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb : Tendsto (fun n : ℕ => C * (c + (n : ℝ)) ^ a.re) atTop (𝓝 0) := by
        simpa using hbase.const_mul C
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
        (fun n => norm_nonneg _) (fun n => ?_)
      rw [hG, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_right (hPb _) (Real.rpow_nonneg (by positivity) _)
    have hGt : Tendsto (fun n : ℕ => G (c + n) - G c) atTop
        (𝓝 (0 - ((P c : ℝ) : ℂ) * (c : ℂ) ^ a)) := by
      simpa only [hG] using h0.sub_const (G c)
    refine hGt.congr' (Eventually.of_forall fun n => ?_)
    exact (hfin n).symm
  have hval := tendsto_nhds_unique hlim1 hlim2
  rw [integral_add i1 (i2.const_mul _), integral_const_mul] at hval
  simpa only [zero_sub, neg_mul] using hval

/-- `|B₂({y})| ≤ 1/6`. -/
lemma abs_B2_le_q3m8v (y : ℝ) : |(Int.fract y) ^ 2 - Int.fract y + 1 / 6| ≤ 1 / 6 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [abs_le]; constructor <;> nlinarith

/-- `Φ(v) = v³/3 - v²/2 + v/6`, the periodic antiderivative of `B₂` that vanishes at integers. -/
lemma continuous_Phi_q3m8v (α : ℝ) :
    Continuous fun u : ℝ => ((Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
      (Int.fract (u - α)) / 6) := by
  have hbase : Continuous fun x : ℝ => (Int.fract x) ^ 3 / 3 - (Int.fract x) ^ 2 / 2 +
      (Int.fract x) / 6 :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
      (by fun_prop) (by norm_num)
  exact hbase.comp (continuous_id.sub continuous_const)

/-- `Φ({· - α})` has right derivative `B₂({x - α})` everywhere. -/
lemma hasDerivWithinAt_Phi_q3m8v (α x : ℝ) :
    HasDerivWithinAt (fun u : ℝ => ((Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
      (Int.fract (u - α)) / 6))
      ((Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) (Ioi x) x := by
  have hsub : HasDerivWithinAt (fun u : ℝ => u - α) (1 : ℝ) (Ioi x) x :=
    ((hasDerivAt_id x).sub_const α).hasDerivWithinAt
  have hψ : HasDerivWithinAt (fun u : ℝ => Int.fract (u - α)) (1 : ℝ) (Ioi x) x := by
    have h2 : HasDerivWithinAt Int.fract (1 : ℝ) (Ioi (x - α)) (x - α) :=
      hasDerivWithinAt_fract_q3m8v (x - α)
    have hc := h2.comp x hsub (by
      intro y hy
      simp only [Set.mem_Ioi] at hy ⊢
      linarith)
    simpa only [Function.comp_def, mul_one] using hc
  have hg : HasDerivAt (fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6)
      ((Int.fract (x - α)) ^ 2 - Int.fract (x - α) + 1 / 6) (Int.fract (x - α)) := by
    have a1 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) ((Int.fract (x - α)) ^ 2)
        (Int.fract (x - α)) := by
      have h := (hasDerivAt_pow 3 (Int.fract (x - α))).div_const 3
      convert h using 1
      ring
    have a2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (Int.fract (x - α))
        (Int.fract (x - α)) := by
      have h := (hasDerivAt_pow 2 (Int.fract (x - α))).div_const 2
      convert h using 1
      ring
    have a3 : HasDerivAt (fun y : ℝ => y / 6) (1 / 6) (Int.fract (x - α)) := by
      simpa using (hasDerivAt_id (Int.fract (x - α))).div_const 6
    have h := (a1.sub a2).add a3
    have hfun : ((fun y : ℝ => y ^ 3 / 3) - (fun y : ℝ => y ^ 2 / 2) + (fun y : ℝ => y / 6))
        = fun y : ℝ => y ^ 3 / 3 - y ^ 2 / 2 + y / 6 := by
      funext y
      simp only [Pi.sub_apply, Pi.add_apply]
    rw [hfun] at h
    convert h using 1
  have hc := hg.comp_hasDerivWithinAt x hψ
  simpa only [Function.comp_def, mul_one] using hc

/-- `|Φ(v)| ≤ 1/6` on `[0,1]`, through `Φ(v) = v (2v - 1) (v - 1) / 6`. -/
lemma abs_Phi_le_q3m8v (y : ℝ) :
    |((Int.fract y) ^ 3 / 3 - (Int.fract y) ^ 2 / 2 + (Int.fract y) / 6)| ≤ 1 / 6 := by
  have hfac : ∀ v : ℝ, v ^ 3 / 3 - v ^ 2 / 2 + v / 6 = v * (2 * v - 1) * (v - 1) / 6 := by
    intro v; ring
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [hfac, abs_div, abs_mul, abs_mul]
  have e1 : |(Int.fract y : ℝ)| ≤ 1 := by rw [abs_of_nonneg h0]; linarith
  have e2 : |2 * (Int.fract y : ℝ) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have e3 : |(Int.fract y : ℝ) - 1| ≤ 1 := by rw [abs_of_nonpos (by linarith)]; linarith
  have hb1 : |(Int.fract y : ℝ)| * |2 * (Int.fract y : ℝ) - 1| ≤ 1 := by
    simpa using mul_le_mul e1 e2 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have hb2 : |(Int.fract y : ℝ)| * |2 * (Int.fract y : ℝ) - 1| * |(Int.fract y : ℝ) - 1| ≤ 1 := by
    simpa using mul_le_mul hb1 e3 (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 6)]
  linarith

end TailF5996
/-- The `B₂` remainder integral against the periodic cubic antiderivative: one integration by
parts buys a factor `x⁻¹`, so the remainder is `O(c^(-5/2))` rather than `O(c^(-3/2))`. -/
lemma shift_int_le_q3m8v {α c : ℝ} (hc : 0 < c) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)‖ ≤
      (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by
  have hre : ((-s - 2 : ℂ)).re = -(5 / 2 : ℝ) := by
    have e : (-s - 2 : ℂ) = -(s + 2) := by ring
    rw [e, Complex.neg_re, Complex.add_re, hs]
    norm_num
  have hre2 : ((-s - 2 : ℂ)).re - 1 < -1 := by rw [hre]; norm_num
  have ha : (-s - 2 : ℂ).re < -1 := by rw [hre]; norm_num
  set P : ℝ → ℝ := fun u => (Int.fract (u - α)) ^ 3 / 3 - (Int.fract (u - α)) ^ 2 / 2 +
    (Int.fract (u - α)) / 6 with hP
  set p : ℝ → ℝ := fun u => (Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 with hp
  have hPc : Continuous P := continuous_Phi_q3m8v α
  have hPd : ∀ x, HasDerivWithinAt P (p x) (Ioi x) x := fun x => hasDerivWithinAt_Phi_q3m8v α x
  have hpm : Measurable p :=
    (continuous_B2fract_q3m8v.comp (continuous_id.sub continuous_const)).measurable
  have hPm : Measurable P := hPc.measurable
  have hpb : ∀ x, |p x| ≤ 1 / 6 := fun x => abs_B2_le_q3m8v (x - α)
  have hPb : ∀ x, |P x| ≤ 1 / 6 := fun x => abs_Phi_le_q3m8v (x - α)
  have hkey := ibp_gen_q3m8v hPc hPd hPm hpm hPb hpb hc ha
  have hI2 : ‖∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖ ≤
      (1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ) := by
    have hintP : IntegrableOn (fun x : ℝ => ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1))
        (Ioi c) := integrableOn_weight_cpow_q3m8v hPm hPb hc hre2
    have hdom : IntegrableOn (fun x : ℝ => (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1))
        (Ioi c) := (integrableOn_Ioi_rpow_of_lt hre2 hc).const_mul _
    have hmono : (∫ x in Ioi c, ‖((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖) ≤
        ∫ x in Ioi c, (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1) := by
      refine integral_mono_ae hintP.norm hdom ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [mem_Ioi] at hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact mul_le_mul_of_nonneg_right (hPb x) (Real.rpow_nonneg (by linarith) _)
    have hval : (∫ x in Ioi c, (1 / 6 : ℝ) * x ^ (((-s - 2 : ℂ)).re - 1)) =
        (1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ) := by
      rw [integral_const_mul, hre]
      rw [show (-(5 / 2 : ℝ) - 1) = -(7 / 2 : ℝ) by norm_num]
      rw [integral_Ioi_rpow_of_lt (by norm_num : (-(7 / 2) : ℝ) < -1) hc]
      rw [show (-(7 / 2 : ℝ) + 1) = -(5 / 2 : ℝ) by norm_num]
      field_simp
    calc ‖∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖
        ≤ ∫ x in Ioi c, ‖((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ _ := hmono
      _ = _ := hval
  have hnormc : ‖(c : ℂ) ^ (-s - 2)‖ = c ^ (-(5 / 2) : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc, hre]
  have hPcb : ‖((P c : ℝ) : ℂ)‖ ≤ 1 / 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hPb c
  have hPceq : ‖((P c : ℝ) : ℂ)‖ = |P c| := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  have hae : ‖(-s - 2 : ℂ)‖ = ‖s + 2‖ := by
    rw [show (-s - 2 : ℂ) = -(s + 2) by ring, norm_neg]
  have e1 : (∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)) =
      -((-s - 2) * ∫ x in Ioi c, ((P x : ℝ) : ℂ) * (x : ℂ) ^ ((-s - 2) - 1)) -
        ((P c : ℝ) : ℂ) * (c : ℂ) ^ (-s - 2) := by
    linear_combination hkey
  have hstep : ‖∫ x in Ioi c, ((p x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 2)‖ ≤
      ‖s + 2‖ * ((1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ)) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, norm_mul, hae, hnormc, hPceq]
    have hn : (0:ℝ) ≤ ‖s + 2‖ := norm_nonneg _
    have hc5 : (0:ℝ) ≤ c ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hc.le _
    have hp6 : |P c| ≤ 1 / 6 := hPb c
    nlinarith [mul_le_mul hn hI2 (norm_nonneg _) hn,
      mul_le_mul_of_nonneg_right hp6 hc5]
  calc ‖∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-s - 2)‖
      = ‖∫ u in Ioi c, ((p u : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)‖ := by rw [hp]
    _ ≤ ‖s + 2‖ * ((1 / 6) * (2 / 5) * c ^ (-(5 / 2) : ℝ)) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := hstep
    _ = (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := by ring
/-! ## Scaling the Euler-Maclaurin formula to base `13 (N + α)`

The block `(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2)` is the progression sum based at `13 (N + α)`; the identity
of the previous section is based at `N + α`.  The four lemmas below pull the factor `13^(-s)`
through, using `(13 x)^r = 13^r x^r` at real bases. -/

section ScaleF5996

/-- Pull a factor `13^(-s)` into the exponent. -/
lemma cpow_scale13_q3m8v {x : ℝ} (hx : 0 ≤ x) (s r : ℂ) :
    (13 : ℂ) ^ (-s) * ((x : ℝ) : ℂ) ^ r =
      (13 : ℂ) ^ (-s - r) * ((((13 : ℝ) * x : ℝ)) : ℂ) ^ r := by
  have h13 : (0 : ℝ) ≤ 13 := by norm_num
  have h13C : (13 : ℂ) ≠ 0 := by norm_num
  have hcast : ((((13 : ℝ) * x : ℝ)) : ℂ) = (13 : ℂ) * ((x : ℝ) : ℂ) := by
    push_cast; ring
  have hpat : ((13 : ℂ) * ((x : ℝ) : ℂ)) ^ r = (13 : ℂ) ^ r * ((x : ℝ) : ℂ) ^ r := by
    simpa using Complex.mul_cpow_ofReal_nonneg h13 hx r
  rw [hcast, hpat, ← mul_assoc, ← cpow_add _ _ h13C, show -s - r + r = -s by ring]

/-- The residue class sum, scaled. -/
lemma scaled_sum_gen_q3m8v (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (∑ n ∈ Finset.range N, ((n : ℂ) + (α : ℂ)) ^ (-s)) =
      ∑ n ∈ Finset.range N, ((((13 : ℝ) * ((n : ℝ) + α) : ℝ)) : ℂ) ^ (-s) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hx : (0 : ℝ) ≤ (n : ℝ) + α := by positivity
  have hcast : ((n : ℂ) + (α : ℂ)) = ((((n : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, cpow_scale13_q3m8v hx s (-s), show -s - (-s) = 0 by ring, cpow_zero, one_mul]

/-- The `y^(1-s)/(s-1)` term, scaled. -/
lemma scaled_A_gen_q3m8v (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} (h1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * (((N : ℂ) + (α : ℂ)) ^ (1 - s) / (s - 1)) =
      ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (1 - s) / (13 * (s - 1)) := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← mul_div_assoc, cpow_scale13_q3m8v hx s (1 - s),
    show -s - (1 - s) = -1 by ring, Complex.cpow_neg_one]
  have h13 : (13 : ℂ) ≠ 0 := by norm_num
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  field_simp

/-- The `y^(-s)/2` term, scaled. -/
lemma scaled_B_gen_q3m8v (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (((N : ℂ) + (α : ℂ)) ^ (-s) / 2) =
      ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (-s) / 2 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  rw [hcast, ← mul_div_assoc, cpow_scale13_q3m8v hx s (-s), show -s - (-s) = 0 by ring,
    cpow_zero, one_mul]

/-- The `s y^(-s-1)/12` term, scaled. -/
lemma scaled_C_gen_q3m8v (N : ℕ) {α : ℝ} (hα : 0 ≤ α) {s : ℂ} :
    (13 : ℂ) ^ (-s) * (s * ((N : ℂ) + (α : ℂ)) ^ (-s - 1) / 12) =
      13 * s * ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) ^ (-s - 1) / 12 := by
  have hx : (0 : ℝ) ≤ (N : ℝ) + α := by positivity
  have hcast : ((N : ℂ) + (α : ℂ)) = ((((N : ℝ) + α : ℝ)) : ℂ) := by push_cast; ring
  have hstep : (13 : ℂ) ^ (-s) * (s * (((((N : ℝ) + α : ℝ)) : ℂ) ^ (-s - 1)) / 12)
      = ((13 : ℂ) ^ (-s) * (((((N : ℝ) + α : ℝ)) : ℂ) ^ (-s - 1))) * s / 12 := by ring
  rw [hcast, hstep, cpow_scale13_q3m8v hx s (-s - 1), show -s - (-s - 1) = 1 by ring,
    cpow_one]
  ring

/-- The block's first three terms. -/
lemma block_eq_q3m8v (a : ℕ) (s : ℂ) :
    (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a s =
      (∑ n ∈ Finset.range 100, (((13 * n + a : ℕ) : ℂ)) ^ (-s)) +
        (((1300 + a : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) +
        (((1300 + a : ℕ) : ℂ)) ^ (-s) / 2 := by
  rfl

end ScaleF5996
lemma int_div_round_q3m8v (A : ℤ) {S : ℤ} (hS : 0 < S) : |((A / S : ℤ) : ℝ) - (A : ℝ) / (S : ℝ)| ≤ 1 := by
  have hdec : A = S * (A / S) + A % S := (Int.mul_ediv_add_emod A S).symm <;> have hrem0 : 0 ≤ A % S := Int.emod_nonneg A (ne_of_gt hS)
  have hrem1 : A % S < S := Int.emod_lt_of_pos A hS
  have hrem_abs : |((A % S : ℤ) : ℝ)| ≤ (S : ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast hrem0)] <;> exact le_of_lt (by exact_mod_cast hrem1)
  have hSne : (S : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hS)
  have hcast : (A : ℝ) = (S : ℝ) * ((A / S : ℤ) : ℝ) + ((A % S : ℤ) : ℝ) := by
    conv_lhs => rw [hdec]
    push_cast; ring
  have heq : ((A / S : ℤ) : ℝ) - (A : ℝ) / (S : ℝ) = -((A % S : ℤ) : ℝ) / (S : ℝ) := by
    field_simp <;> rw [hcast]; ring
  have hSpos : (0:ℝ) < (S : ℝ) := by exact_mod_cast hS
  rw [heq, abs_div, abs_neg, abs_of_pos hSpos] <;> exact (div_le_one hSpos).mpr hrem_abs
lemma cos_poly_q3m8v {r : ℝ} (hr : |r| ≤ 1/20) : |Real.cos r - (1 - r^2/2 + r^4/24 - r^6/720)| ≤ 1/10^12 ∧ |Real.sin r - (r - r^3/6 + r^5/120)| ≤ 1/10^12 := by
  let z : ℂ := (r:ℂ) * Complex.I
  have hz : ‖z‖ ≤ 1 := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] <;> linarith
  have h := Complex.exp_bound hz (by decide : 0 < 7)
  have hbound : ‖Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial‖ ≤ 1/10^12 := by
    have hzn : ‖z‖ = |r| := by simp [z]
    have hpow : ‖z‖ ^ 7 ≤ (1/20) ^ 7 := by
      rw [hzn]; exact pow_le_pow_left₀ (abs_nonneg r) hr 7
    have hcoef : (↑(Nat.succ 7) : ℝ) * ((↑(Nat.factorial 7) : ℝ) * (↑(7:ℕ) : ℝ))⁻¹ ≤ 1/4410 := by
      norm_num [Nat.factorial]
    have hh : ‖Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial‖ ≤ ‖z‖^7 * (1/4410) := by
      refine h.trans ?_ <;> exact mul_le_mul_of_nonneg_left hcoef (pow_nonneg (norm_nonneg z) 7)
    calc ‖Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial‖
        ≤ ‖z‖ ^ 7 * (1/4410) := hh
      _ ≤ (1/20)^7 * (1/4410) := by
          exact mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ ≤ 1/10^12 := by norm_num
  have hr0 := (Complex.abs_re_le_norm _).trans hbound <;> have hi0 := (Complex.abs_im_le_norm _).trans hbound
  have hcos : (Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial).re = Real.cos r - (1 - r^2/2 + r^4/24 - r^6/720) := by
    dsimp only [z] <;> rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_re, mul_re, mul_im, add_re, sub_re] <;> simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hsin : (Complex.exp z - ∑ m ∈ Finset.range 7, z^m / m.factorial).im = Real.sin r - (r - r^3/6 + r^5/120) := by
    dsimp only [z] <;> rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Finset.sum_range_succ, Nat.factorial, pow_succ, div_im, mul_re, mul_im, add_im, sub_im] <;> simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hcos] at hr0 <;> rw [hsin] at hi0
  exact ⟨hr0, hi0⟩
lemma rpow_neg_five_halves_le_q3m8v {x q : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (h : 1 ≤ q^2 * x^5) : x ^ (-(5/2) : ℝ) ≤ q := by
  have hx5 : x ^ (5/2 : ℝ) = x^2 * Real.sqrt x := by
    rw [show (5/2:ℝ)=2+1/2 by norm_num, Real.rpow_add hx, Real.rpow_two, ← Real.sqrt_eq_rpow]
  have hsq : 1 ≤ (q * x^2 * Real.sqrt x)^2 := by
    have hsx : (Real.sqrt x)^2 = x := Real.sq_sqrt hx.le
    calc (1:ℝ) ≤ q^2 * x^5 := h
      _ = (q * x^2 * Real.sqrt x)^2 := by
          rw [mul_pow, mul_pow, hsx]; ring
  have hnonneg : 0 ≤ q * x^2 * Real.sqrt x := by positivity
  have h1 : 1 ≤ q * x^2 * Real.sqrt x := by
    have := (sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) hnonneg).mp (by simpa using hsq) <;> simpa using this
  rw [Real.rpow_neg hx.le, hx5, inv_eq_one_div] <;> exact (div_le_iff₀ (by positivity : (0:ℝ) < x^2 * Real.sqrt x)).mpr (by simpa [mul_assoc] using h1)
lemma sqrt3_near_q3m8v : |(17320508075689 / 10000000000000 : ℝ) - Real.sqrt 3| ≤ 1 / 10000000000000 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hlo : (17320508075688 / 10000000000000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)] <;> norm_num
  have hhi : Real.sqrt 3 ≤ (17320508075689 / 10000000000000 : ℝ) := by
    have h := Real.sqrt_le_sqrt (show (3:ℝ) ≤ (17320508075689 / 10000000000000 : ℝ)^2 by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  rw [abs_le] <;> constructor <;> linarith
lemma pcos_diff_q3m8v {R c0 S : ℤ} (hS : 0 < S)
    (h : |720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5| * 10^11 ≤ 720*S^6) :
    |(1 - ((R:ℝ)/(S:ℝ))^2/2 + ((R:ℝ)/(S:ℝ))^4/24 - ((R:ℝ)/(S:ℝ))^6/720) - (c0:ℝ)/(S:ℝ)| ≤ 1/10^11 := by
  let Sr : ℝ := (S:ℝ); let Rr : ℝ := (R:ℝ)
  have hSpos : (0:ℝ) < Sr := by dsimp only [Sr]; exact_mod_cast hS
  have hRnum : |720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5| * 10^11 ≤ 720*Sr^6 := by
    have hc : ((720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5 : ℤ) : ℝ) = 720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5 := by
      dsimp only [Sr, Rr]; push_cast; ring
    have h2 : ((|720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5| : ℤ) : ℝ) * 10^11 ≤ (720*S^6 : ℤ) := by exact_mod_cast h
    rw [Int.cast_abs, hc] at h2
    have h3 : ((720*S^6 : ℤ) : ℝ) = 720*Sr^6 := by dsimp only [Sr]; push_cast; ring
    rw [h3] at h2 <;> simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_pow] using h2
  have hEq : (1 - (Rr/Sr)^2/2 + (Rr/Sr)^4/24 - (Rr/Sr)^6/720) - (c0:ℝ)/Sr = (720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5) / (720*Sr^6) := by
    have hSne : Sr ≠ 0 := ne_of_gt hSpos <;> field_simp
    ring
  rw [show (R:ℝ)/(S:ℝ) = Rr/Sr by rfl, show (c0:ℝ)/(S:ℝ) = (c0:ℝ)/Sr by rfl, hEq]
  have hden : (0:ℝ) < 720*Sr^6 := by positivity
  rw [abs_div, abs_of_pos hden]
  have hnum_bound : |720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5| ≤ (720*Sr^6) / 10^11 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^11)] <;> nlinarith [hRnum]
  rw [div_le_iff₀ hden]
  calc |720*Sr^6 - 360*Rr^2*Sr^4 + 30*Rr^4*Sr^2 - Rr^6 - 720*(c0:ℝ)*Sr^5|
      ≤ (720*Sr^6) / 10^11 := hnum_bound
    _ = (1/10^11) * (720*Sr^6) := by ring
lemma psin_diff_q3m8v {R s0 S : ℤ} (hS : 0 < S)
    (h : |120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4| * 10^11 ≤ 120*S^5) :
    |((R:ℝ)/(S:ℝ) - ((R:ℝ)/(S:ℝ))^3/6 + ((R:ℝ)/(S:ℝ))^5/120) - (s0:ℝ)/(S:ℝ)| ≤ 1/10^11 := by
  let Sr : ℝ := (S:ℝ); let Rr : ℝ := (R:ℝ)
  have hSpos : (0:ℝ) < Sr := by dsimp only [Sr]; exact_mod_cast hS
  have hRnum : |120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4| * 10^11 ≤ 120*Sr^5 := by
    have hc : ((120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4 : ℤ) : ℝ) = 120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4 := by
      dsimp only [Sr, Rr]; push_cast; ring
    have h2 : ((|120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4| : ℤ) : ℝ) * 10^11 ≤ (120*S^5 : ℤ) := by exact_mod_cast h
    rw [Int.cast_abs, hc] at h2
    have h3 : ((120*S^5 : ℤ) : ℝ) = 120*Sr^5 := by dsimp only [Sr]; push_cast; ring
    rw [h3] at h2 <;> simpa only [Nat.cast_ofNat, Int.cast_ofNat, Int.cast_pow] using h2
  have hEq : (Rr/Sr - (Rr/Sr)^3/6 + (Rr/Sr)^5/120) - (s0:ℝ)/Sr = (120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4) / (120*Sr^5) := by
    have hSne : Sr ≠ 0 := ne_of_gt hSpos <;> field_simp
    ring
  rw [show (R:ℝ)/(S:ℝ) = Rr/Sr by rfl, show (s0:ℝ)/(S:ℝ) = (s0:ℝ)/Sr by rfl, hEq]
  have hden : (0:ℝ) < 120*Sr^5 := by positivity
  rw [abs_div, abs_of_pos hden]
  have hnum_bound : |120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4| ≤ (120*Sr^5) / 10^11 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 10^11)] <;> nlinarith [hRnum]
  rw [div_le_iff₀ hden]
  calc |120*Rr*Sr^4 - 20*Rr^3*Sr^2 + Rr^5 - 120*(s0:ℝ)*Sr^4|
      ≤ (120*Sr^5) / 10^11 := hnum_bound
    _ = (1/10^11) * (120*Sr^5) := by ring
lemma base_cos_bound_q3m8v {R c0 S : ℤ} (hS : 0 < S) (hR20 : |R| * 20 ≤ S)
    (hpoly : |720*S^6 - 360*R^2*S^4 + 30*R^4*S^2 - R^6 - 720*c0*S^5| * 10^11 ≤ 720*S^6) :
    |Real.cos ((R:ℝ)/(S:ℝ)) - (c0:ℝ)/(S:ℝ)| ≤ 1/10^11 + 1/10^12 := by
  have hSpos : (0:ℝ) < (S:ℝ) := by exact_mod_cast hS
  have hr : |(R:ℝ)/(S:ℝ)| ≤ 1/20 := by
    rw [abs_div, abs_of_pos hSpos]
    have hcast : (|R|:ℝ) * 20 ≤ (S:ℝ) := by exact_mod_cast hR20
    rw [div_le_iff₀ hSpos] <;> linarith
  have hp := (cos_poly_q3m8v hr).1 <;> have hpd := pcos_diff_q3m8v hS hpoly
  have htri := abs_sub_le (Real.cos ((R:ℝ)/(S:ℝ)))
    (1 - ((R:ℝ)/(S:ℝ))^2/2 + ((R:ℝ)/(S:ℝ))^4/24 - ((R:ℝ)/(S:ℝ))^6/720)
    ((c0:ℝ)/(S:ℝ))
  linarith [hp, hpd, htri]
lemma base_sin_bound_q3m8v {R s0 S : ℤ} (hS : 0 < S) (hR20 : |R| * 20 ≤ S)
    (hpoly : |120*R*S^4 - 20*R^3*S^2 + R^5 - 120*s0*S^4| * 10^11 ≤ 120*S^5) :
    |Real.sin ((R:ℝ)/(S:ℝ)) - (s0:ℝ)/(S:ℝ)| ≤ 1/10^11 + 1/10^12 := by
  have hSpos : (0:ℝ) < (S:ℝ) := by exact_mod_cast hS
  have hr : |(R:ℝ)/(S:ℝ)| ≤ 1/20 := by
    rw [abs_div, abs_of_pos hSpos]
    have hcast : (|R|:ℝ) * 20 ≤ (S:ℝ) := by exact_mod_cast hR20
    rw [div_le_iff₀ hSpos] <;> linarith
  have hp := (cos_poly_q3m8v hr).2 <;> have hpd := psin_diff_q3m8v hS hpoly
  have htri := abs_sub_le (Real.sin ((R:ℝ)/(S:ℝ)))
    ((R:ℝ)/(S:ℝ) - ((R:ℝ)/(S:ℝ))^3/6 + ((R:ℝ)/(S:ℝ))^5/120)
    ((s0:ℝ)/(S:ℝ))
  linarith [hp, hpd, htri]
lemma W_bound_q3m8v {Y t : ℝ} (hY0 : 27 ≤ Y) (hY1 : Y ≤ 402) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : |(-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y))| + |(-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y))| ≤ 6 * Real.sqrt Y := by
  have hden : (1/4 : ℝ) ≤ 1/4 + t^2 := by nlinarith [sq_nonneg t]
  have hdenpos : (0:ℝ) < 1/4 + t^2 := by positivity
  have hYpos : (0:ℝ) < Y := by linarith
  have hr1 : |-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y)| ≤ 2/13 * Y + 1 := by
    have h1 : |(-Y/(26*(1/4+t^2)))| ≤ (2/13)*Y := by
      rw [show -Y/(26*(1/4+t^2)) = -(Y/(26*(1/4+t^2))) by ring, abs_neg, abs_of_pos (by positivity : (0:ℝ) < Y/(26*(1/4+t^2)))]
      have hle : 1/4 + t^2 ≥ 1/4 := hden
      have : Y/(26*(1/4+t^2)) ≤ Y/(26*(1/4)) := by
        apply div_le_div_of_nonneg_left hYpos.le (by positivity) (by nlinarith)
      have e : Y/(26*(1/4)) = (2/13)*Y := by field_simp; ring
      linarith
    have h2 : 1/2 + 13/(24*Y) ≤ 1 := by
      have : 13/(24*Y) ≤ 13/(24*27) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      norm_num at this ⊢ <;> linarith
    calc |-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y)|
        = |(-Y/(26*(1/4+t^2))) + (1/2 + 13/(24*Y))| := by ring_nf
      _ ≤ |(-Y/(26*(1/4+t^2)))| + |1/2 + 13/(24*Y)| := abs_add_le _ _
      _ = |(-Y/(26*(1/4+t^2)))| + (1/2 + 13/(24*Y)) := by
          rw [abs_of_pos (by positivity : (0:ℝ) < 1/2 + 13/(24*Y))]
      _ ≤ (2/13)*Y + 1 := by linarith
  have hr2 : |-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y)| ≤ Y/13 + 1 := by
    have htden : t/(1/4+t^2) ≤ 1 := by
      rw [div_le_one hdenpos] <;> nlinarith [sq_nonneg (t - 1/2)]
    have h1 : |-Y*t/(13*(1/4+t^2))| ≤ Y/13 := by
      have hpos : (0:ℝ) ≤ Y*t/(13*(1/4+t^2)) := by positivity
      rw [show -Y*t/(13*(1/4+t^2)) = -(Y*t/(13*(1/4+t^2))) by ring, abs_neg, abs_of_nonneg hpos]
      have e : Y*t/(13*(1/4+t^2)) = (Y/13)*(t/(1/4+t^2)) := by field_simp
      rw [e] <;> nlinarith [mul_le_mul_of_nonneg_left htden (by positivity : (0:ℝ) ≤ Y/13)]
    have h2 : 13*t/(12*Y) ≤ 1 := by
      have hle1 : 13*t/(12*Y) ≤ 13/(12*Y) := by
        apply div_le_div_of_nonneg_right ?_ (by positivity) <;> nlinarith [ht0, ht1]
      have hle2 : 13/(12*Y) ≤ 13/(12*27) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_ <;> nlinarith
      have hle3 : (13:ℝ)/(12*27) ≤ 1 := by norm_num
      exact hle1.trans (hle2.trans hle3)
    calc |-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y)|
        = |(-Y*t/(13*(1/4+t^2))) + 13*t/(12*Y)| := by ring_nf
      _ ≤ |(-Y*t/(13*(1/4+t^2)))| + |13*t/(12*Y)| := abs_add_le _ _
      _ = |(-Y*t/(13*(1/4+t^2)))| + (13*t/(12*Y)) := by
          rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 13*t/(12*Y))]
      _ ≤ Y/13 + 1 := by linarith
  have hsum : |(-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y))| + |(-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y))| ≤ (3/13)*Y + 2 := by linarith
  have hsq := Real.sq_sqrt hYpos.le
  have hsy0 : (5:ℝ) ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le; linarith
  have hsy1 : Real.sqrt Y ≤ 21 := by
    have h := Real.sqrt_le_sqrt hY1
    have h2 : Real.sqrt 402 ≤ 21 := by
      have h3 := Real.sqrt_le_sqrt (show (402:ℝ) ≤ 21^2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h3
    linarith
  have hprod : (Real.sqrt Y - 5) * (Real.sqrt Y - 21) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hquad : (Real.sqrt Y)^2 - 26*Real.sqrt Y + 105 ≤ 0 := by
    nlinarith [hprod]
  have hfin : (3/13)*Y + 2 ≤ 6 * Real.sqrt Y := by
    nlinarith [hquad, hsq]
  linarith
lemma complex_cos_sin_pow_q3m8v (θ : ℝ) (m : ℕ) : ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) ^ m).re = Real.cos ((m:ℝ)*θ) ∧ ((⟨Real.cos θ, Real.sin θ⟩ : ℂ) ^ m).im = Real.sin ((m:ℝ)*θ) := by
  have hbase : (⟨Real.cos θ, Real.sin θ⟩ : ℂ) = Complex.exp ((θ:ℂ)*Complex.I) := by
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re]
    · simp [Complex.exp_ofReal_mul_I_im]
  rw [hbase, ← Complex.exp_nat_mul]
  have harg : (m : ℂ) * ((θ:ℂ)*Complex.I) = ((((m:ℝ)*θ : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg] <;> constructor
  · rw [Complex.exp_ofReal_mul_I_re]
  · rw [Complex.exp_ofReal_mul_I_im]
lemma interior_diff_bound_q3m8v {z1 z2 ca sa C Sp : ℝ}
    (hz1nn : 0 ≤ z1) (hz1le : z1 ≤ 1)
    (hca1 : |ca| ≤ 1) (hsa1 : |sa| ≤ 1)
    (hca : |ca - C| ≤ 23/500000000) (hsa : |sa - Sp| ≤ 23/500000000)
    (hinv : |z1 - z2| ≤ 4 / 1099511627776) :
    ‖((z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))‖ ≤ 1/10000000 := by
  have hSz : (0:ℝ) < 1099511627776 := by norm_num
  have hz2 : |z2| ≤ 1 + 4/1099511627776 := by
    have h : |z2| = |z1 - (z1 - z2)| := by ring_nf
    rw [h] <;> have h2 : |z1 - (z1 - z2)| ≤ |z1| + |z1 - z2| := abs_sub _ _
    have h3 : |z1| = z1 := abs_of_nonneg hz1nn <;> linarith [h2, h3, hz1le, hinv]
  have hcomp : ∀ a A : ℝ, |a| ≤ 1 → |a - A| ≤ 23/500000000 → |z1 * a - z2 * A| ≤ 24/500000000 := by
    intro a A ha hA
    have htri : |z1 * a - z2 * A| = |(z1 - z2) * a + z2 * (a - A)| := by ring_nf
    rw [htri]
    have h1 : |(z1 - z2) * a| ≤ (4/1099511627776) * 1 := by
      rw [abs_mul]; exact mul_le_mul hinv ha (abs_nonneg _) (by norm_num)
    have h2 : |z2 * (a - A)| ≤ (1+4/1099511627776) * (23/500000000) := by
      rw [abs_mul]; exact mul_le_mul hz2 hA (abs_nonneg _) (by positivity)
    have habs := abs_add_le ((z1 - z2) * a) (z2 * (a - A)) <;> nlinarith [habs, h1, h2]
  have hre : (( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).re = z1*ca - z2*C := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  have him : (( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).im = -(z1*sa) + z2*Sp := by
    simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  have hr := hcomp ca C hca1 hca <;> have hi := hcomp sa Sp hsa1 hsa
  have hi' : |-(z1*sa) + z2*Sp| ≤ 24/500000000 := by
    have e : -(z1*sa) + z2*Sp = -(z1*sa - z2*Sp) := by ring
    rw [e, abs_neg]; exact hi
  calc ‖((z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))‖
      ≤ |(( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).re| + |(( (z1:ℂ) * (((ca:ℝ):ℂ) - ((sa:ℝ):ℂ)*I)) - ((((z2 * C : ℝ):ℂ) + (((-(z2 * Sp)) : ℝ):ℂ) * I))).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 24/500000000 + 24/500000000 := by rw [hre, him]; linarith [hr, hi']
    _ ≤ 1/10000000 := by norm_num
set_option maxHeartbeats 2000000 in
lemma boundary_diff_bound_q3m8v {Y z1 z2 ca sa C Sp Wre Wim WrI WiI : ℝ}
    (hY0 : 27 ≤ Y) (hY1 : Y ≤ 402)
    (hz1def : z1 = (Y:ℝ)^(-(1/2):ℝ))
    (hca1 : |ca| ≤ 1) (hsa1 : |sa| ≤ 1) (hcs : ca^2 + sa^2 = 1)
    (hca : |ca - C| ≤ 23/500000000) (hsa : |sa - Sp| ≤ 23/500000000)
    (hC2 : |C| ≤ 2) (hSp2 : |Sp| ≤ 2)
    (hinv : |z1 - z2| ≤ 4 / 1099511627776)
    (hWb : |Wre| + |Wim| ≤ 6 * Real.sqrt Y)
    (hWre : |WrI / 1099511627776 - Wre| ≤ 1/1099511627776)
    (hWim : |WiI / 1099511627776 - Wim| ≤ 1/1099511627776) :
    ‖(z1:ℂ) * (((ca:ℝ):ℂ) + (((-sa:ℝ):ℂ))*I) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) - (z2:ℂ) * (((C:ℝ):ℂ) + (((-Sp:ℝ):ℂ))*I) * ((((WrI / 1099511627776 : ℝ)):ℂ) + (((WiI / 1099511627776 : ℝ)):ℂ)*I)‖ ≤ 1/1000000 := by
  let S : ℝ := 1099511627776
  have hSpos : (0:ℝ) < S := by dsimp only [S]; norm_num
  have hYpos : (0:ℝ) < Y := by linarith
  have hz1eq : z1 = 1 / Real.sqrt Y := by
    rw [hz1def, Real.rpow_neg hYpos.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
  have hz1up : z1 ≤ 1/5 := by
    rw [hz1eq] <;> have h5 : (5:ℝ) ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by norm_num; linarith)
    exact one_div_le_one_div_of_le (by norm_num) h5
  have hz1nn : 0 ≤ z1 := by rw [hz1def]; exact Real.rpow_nonneg hYpos.le _
  have hYsqrt21 : Real.sqrt Y ≤ 21 := by
    have h := Real.sqrt_le_sqrt hY1
    have h2 : Real.sqrt 402 ≤ 21 := by
      have h3 := Real.sqrt_le_sqrt (show (402:ℝ) ≤ 21^2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num)] at h3
    linarith
  have hz2le : |z2| ≤ z1 + 4/S := by
    have h : |z2| = |z1 - (z1 - z2)| := by ring_nf
    rw [h]
    have h2 : |z1 - (z1 - z2)| ≤ z1 + |z1 - z2| := by
      have h3 := abs_sub z1 (z1 - z2) <;> rw [abs_of_nonneg hz1nn] at h3
      simpa [abs_sub_comm] using h3
    linarith [h2, hinv]
  have hz2le4 : |z2| ≤ 1/4 := by
    have hSge : (4:ℝ)/S ≤ 1/20 := by
      dsimp only [S]; norm_num
    linarith [hz2le, hz1up, hSge]
  let p1 : ℂ := ((ca:ℝ):ℂ) + (((-sa:ℝ):ℂ))*I; let p2 : ℂ := ((C:ℝ):ℂ) + (((-Sp:ℝ):ℂ))*I
  let Wc : ℂ := ((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I; let wc : ℂ := (((WrI/S:ℝ)):ℂ) + (((WiI/S:ℝ)):ℂ)*I
  have hp1norm : ‖p1‖ = 1 := by
    have hsq : ‖p1‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [p1, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_neg]
      nlinarith [hcs]
    nlinarith [norm_nonneg p1]
  have hp2norm : ‖p2‖ ≤ 4 := by
    calc ‖p2‖ ≤ |p2.re| + |p2.im| := Complex.norm_le_abs_re_add_abs_im p2
      _ = |C| + |-Sp| := by simp [p2]
      _ = |C| + |Sp| := by rw [abs_neg]
      _ ≤ 4 := by linarith [hC2, hSp2]
  have hWnorm : ‖Wc‖ ≤ 6 * Real.sqrt Y := by
    calc ‖Wc‖ ≤ |Wc.re| + |Wc.im| := Complex.norm_le_abs_re_add_abs_im Wc
      _ = |Wre| + |Wim| := by simp [Wc]
      _ ≤ 6 * Real.sqrt Y := hWb
  have hdiffW : ‖Wc - wc‖ ≤ 2/S := by
    have hre : (Wc - wc).re = Wre - WrI/S := by simp [Wc, wc]
    have him : (Wc - wc).im = Wim - WiI/S := by simp [Wc, wc]
    have hr : |Wre - WrI/S| ≤ 1/S := by
      rw [show Wre - WrI/S = -(WrI/S - Wre) by ring, abs_neg] <;> simpa only [S] using hWre
    have hi : |Wim - WiI/S| ≤ 1/S := by
      rw [show Wim - WiI/S = -(WiI/S - Wim) by ring, abs_neg] <;> simpa only [S] using hWim
    calc ‖Wc - wc‖ ≤ |(Wc - wc).re| + |(Wc - wc).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |Wre - WrI/S| + |Wim - WiI/S| := by rw [hre, him]
      _ ≤ 1/S + 1/S := by linarith
      _ = 2/S := by ring
  have hpdiff : ‖p1 - p2‖ ≤ 1/10000000 := by
    have hre : (p1 - p2).re = ca - C := by simp [p1, p2]
    have him : (p1 - p2).im = -sa - -Sp := by simp [p1, p2]
    have hr : |ca - C| ≤ 23/500000000 := hca
    have hi : |-sa - -Sp| ≤ 23/500000000 := by
      rw [show -sa - -Sp = -(sa - Sp) by ring, abs_neg]; exact hsa
    calc ‖p1 - p2‖ ≤ |(p1 - p2).re| + |(p1 - p2).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ = |ca - C| + |-sa - -Sp| := by rw [hre, him]
      _ ≤ 23/500000000 + 23/500000000 := by linarith
      _ ≤ 1/10000000 := by norm_num
  have hz2W : |z2| * ‖Wc‖ ≤ 7 := by
    have hWle : ‖Wc‖ ≤ 6 * Real.sqrt Y := hWnorm
    have hz2' : |z2| ≤ 1 / Real.sqrt Y + 4/S := by simpa only [hz1eq] using hz2le
    have hsqrtpos : 0 < Real.sqrt Y := Real.sqrt_pos.mpr hYpos
    have h1 : |z2| * ‖Wc‖ ≤ (1 / Real.sqrt Y + 4/S) * (6 * Real.sqrt Y) := by
      exact mul_le_mul hz2' hWle (norm_nonneg _) (by positivity)
    have h2 : (1 / Real.sqrt Y + 4/S) * (6 * Real.sqrt Y) = 6 + 24 * Real.sqrt Y / S := by
      field_simp <;> ring
    have h3 : 24 * Real.sqrt Y / S ≤ 1 := by
      rw [div_le_one hSpos]
      have : 24 * Real.sqrt Y ≤ 24 * 21 := by nlinarith [hYsqrt21]
      dsimp only [S]; norm_num at this ⊢; linarith
    linarith
  have hdecomp : (z1:ℂ) * p1 * Wc - (z2:ℂ) * p2 * wc = (z1:ℂ) * p1 * (Wc - wc) + (((z1:ℂ) - (z2:ℂ)) * p1 * wc) + (z2:ℂ) * (p1 - p2) * wc := by ring
  have hwnorm : ‖wc‖ ≤ 127 := by
    have h1 := norm_add_le (Wc) (wc - Wc)
    have h2 : wc = Wc + (wc - Wc) := by abel
    rw [h2]
    have h3 : ‖wc - Wc‖ ≤ 2/S := by
      rw [norm_sub_rev]; exact hdiffW
    have hWle : ‖Wc‖ ≤ 126 := by linarith [hWnorm, hYsqrt21]
    linarith
  have hmain : ‖(z1:ℂ) * p1 * Wc - (z2:ℂ) * p2 * wc‖ ≤ 2/S + 4/S * 127 + 8*(1/10000000) + 0/S := by
    rw [hdecomp]
    have hsplit1 := norm_add_le ((z1:ℂ) * p1 * (Wc - wc) + ((z1:ℂ)-(z2:ℂ))*p1*wc)
      ((z2:ℂ) * (p1 - p2) * wc)
    have hsplit2 := norm_add_le ((z1:ℂ) * p1 * (Wc - wc)) (((z1:ℂ)-(z2:ℂ))*p1*wc)
    have t1 : ‖(z1:ℂ) * p1 * (Wc - wc)‖ ≤ 2/S := by
      rw [norm_mul, norm_mul, hp1norm, mul_one]
      have hz1c : ‖(z1:ℂ)‖ = z1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz1nn]
      rw [hz1c]
      have hz1le1 : z1 ≤ 1 := by linarith [hz1up]
      have := mul_le_mul hz1le1 hdiffW (norm_nonneg _) (by norm_num) <;> nlinarith
    have t2 : ‖((z1:ℂ)-(z2:ℂ))*p1*wc‖ ≤ 4/S * 127 := by
      rw [norm_mul, norm_mul, hp1norm, mul_one]
      have hzc : ‖(z1:ℂ)-(z2:ℂ)‖ = |z1 - z2| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hzc] <;> exact mul_le_mul hinv hwnorm (norm_nonneg _) (by positivity)
    have t3 : ‖(z2:ℂ) * (p1 - p2) * wc‖ ≤ 8*(1/10000000) := by
      rw [norm_mul, norm_mul]
      have hzc : ‖(z2:ℂ)‖ = |z2| := by rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hzc]
      have hwc : ‖wc‖ ≤ ‖Wc‖ + 2/S := by
        have hd : ‖wc - Wc‖ ≤ 2/S := by rw [norm_sub_rev]; exact hdiffW
        calc ‖wc‖ = ‖Wc + (wc - Wc)‖ := by conv_lhs => rw [show wc = Wc + (wc - Wc) by abel]
          _ ≤ ‖Wc‖ + ‖wc - Wc‖ := norm_add_le _ _
          _ ≤ ‖Wc‖ + 2/S := by linarith
      have hzw : |z2| * ‖wc‖ ≤ 8 := by
        have h1 : |z2| * ‖wc‖ ≤ |z2| * (‖Wc‖ + 2/S) :=
          mul_le_mul_of_nonneg_left hwc (abs_nonneg z2)
        have h2 : |z2| * (‖Wc‖ + 2/S) = |z2| * ‖Wc‖ + |z2| * (2/S) := by ring
        have h3 : |z2| * (2/S) ≤ 1/4*(2/S) :=
          mul_le_mul hz2le4 (by norm_num) (by positivity) (by norm_num)
        have h4 : (1/4:ℝ)*(2/S) ≤ 1 := by dsimp only [S]; norm_num
        have hW : |z2| * ‖Wc‖ ≤ 7 := hz2W <;> nlinarith [h1, h2, h3, h4, hW]
      calc |z2| * ‖p1 - p2‖ * ‖wc‖ = (|z2| * ‖wc‖) * ‖p1 - p2‖ := by ring
        _ ≤ 8 * (1/10000000) :=
          mul_le_mul hzw hpdiff (norm_nonneg _) (by norm_num)
    calc ‖(z1:ℂ) * p1 * (Wc - wc) + ((z1:ℂ)-(z2:ℂ))*p1*wc + (z2:ℂ)*(p1-p2)*wc‖
        ≤ ‖(z1:ℂ) * p1 * (Wc - wc) + ((z1:ℂ)-(z2:ℂ))*p1*wc‖ + ‖(z2:ℂ)*(p1-p2)*wc‖ := norm_add_le _ _
      _ ≤ (‖(z1:ℂ) * p1 * (Wc - wc)‖ + ‖((z1:ℂ)-(z2:ℂ))*p1*wc‖) + ‖(z2:ℂ)*(p1-p2)*wc‖ := by linarith [hsplit2]
      _ ≤ 2/S + 4/S * 127 + 8*(1/10000000) := by linarith [t1, t2, t3]
      _ ≤ 2/S + 4/S * 127 + 8*(1/10000000) + 0/S := by linarith
  have hfin : 2/S + 4/S * 127 + 8*(1/10000000) + 0/S ≤ 1/1000000 := by
    dsimp only [S]; norm_num
  have hconvert : (z1:ℂ) * (((ca:ℝ):ℂ) + (((-sa:ℝ):ℂ))*I) * (((Wre:ℝ):ℂ) + ((Wim:ℝ):ℂ)*I) - (z2:ℂ) * (((C:ℝ):ℂ) + (((-Sp:ℝ):ℂ))*I) * ((((WrI / 1099511627776 : ℝ)):ℂ) + (((WiI / 1099511627776 : ℝ)):ℂ)*I) =
      (z1:ℂ) * p1 * Wc - (z2:ℂ) * p2 * wc := by
    dsimp only [p1, p2, Wc, wc, S]
  rw [hconvert] <;> exact hmain.trans hfin
lemma pow_fixed_sound_strong_q3m8v (f : ℕ → ℤ × ℤ) (a b : ℤ) (x y : ℝ)
    (f0 : f 0 = (1099511627776, 0))
    (fstep : ∀ n : ℕ, f (n+1) = (((f n).1 * a - (f n).2 * b) / 1099511627776, ((f n).1 * b + (f n).2 * a) / 1099511627776))
    (hxy : x^2 + y^2 = 1)
    (hxc : |x - (a:ℝ)/1099511627776| ≤ 1/10^10)
    (hyc : |y - (b:ℝ)/1099511627776| ≤ 1/10^10)
    (m : ℕ) (hm : m ≤ 200) :
    ‖(⟨((f m).1 : ℝ)/1099511627776, ((f m).2 : ℝ)/1099511627776⟩ : ℂ) - (⟨x, y⟩ : ℂ)^m‖ ≤ (m:ℝ) * (21/100000000000) := by
  have hround : ∀ A : ℤ, |((A / 1099511627776 : ℤ) : ℝ) - (A : ℝ) / (1099511627776 : ℝ)| ≤ 1 := by
    intro A
    have hS : (0:ℤ) < 1099511627776 := by norm_num
    have hdec : A = (1099511627776 : ℤ) * (A / 1099511627776) + A % 1099511627776 :=
      (Int.mul_ediv_add_emod A 1099511627776).symm
    have hrem0 : 0 ≤ A % 1099511627776 := Int.emod_nonneg A (ne_of_gt hS) <;> have hrem1 : A % 1099511627776 < 1099511627776 := Int.emod_lt_of_pos A hS
    have hrem_abs : |((A % 1099511627776 : ℤ) : ℝ)| ≤ (1099511627776 : ℝ) := by
      rw [abs_of_nonneg (by exact_mod_cast hrem0)] <;> exact le_of_lt (by exact_mod_cast hrem1)
    have hSpos : (0:ℝ) < (1099511627776 : ℝ) := by norm_num
    have hcast : (A : ℝ) = (1099511627776 : ℝ) * ((A / 1099511627776 : ℤ) : ℝ) + ((A % 1099511627776 : ℤ) : ℝ) := by
      conv_lhs => rw [hdec]
      push_cast; ring
    have heq : ((A / 1099511627776 : ℤ) : ℝ) - (A : ℝ) / (1099511627776 : ℝ) = -((A % 1099511627776 : ℤ) : ℝ) / (1099511627776 : ℝ) := by
      field_simp <;> rw [hcast]; ring
    rw [heq, abs_div, abs_neg, abs_of_pos hSpos] <;> exact (div_le_one hSpos).mpr hrem_abs
  let Sr : ℝ := 1099511627776; let z : ℂ := ⟨x, y⟩
  let q : ℂ := ⟨(a:ℝ)/Sr, (b:ℝ)/Sr⟩
  let st : ℕ → ℂ := fun n => ⟨((f n).1 : ℝ)/Sr, ((f n).2 : ℝ)/Sr⟩
  have hzsq : ‖z‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply] <;> simp only [z]
    nlinarith [hxy]
  have hz1 : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  have hzpow : ∀ n : ℕ, ‖z ^ n‖ = 1 := by
    intro n; rw [norm_pow, hz1, one_pow]
  have hqz : ‖q - z‖ ≤ 2/10^10 := by
    have hre : (q - z).re = (a:ℝ)/Sr - x := by simp [q, z]
    have him : (q - z).im = (b:ℝ)/Sr - y := by simp [q, z]
    calc ‖q - z‖ ≤ |(q - z).re| + |(q - z).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |x - (a:ℝ)/Sr| + |y - (b:ℝ)/Sr| := by
          rw [hre, him, abs_sub_comm ((a:ℝ)/Sr) x, abs_sub_comm ((b:ℝ)/Sr) y]
      _ ≤ 2/10^10 := by linarith [hxc, hyc]
  have hqnorm : ‖q‖ ≤ 1 + 2/10^10 := by
    calc ‖q‖ = ‖z + (q - z)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z‖ + ‖q - z‖ := norm_add_le _ _
      _ ≤ 1 + 2/10^10 := by linarith [hz1, hqz]
  have hstep0 : ∀ n : ℕ, ‖st (n+1) - st n * q‖ ≤ 2 / Sr := by
    intro n
    have hre : (st (n+1) - st n * q).re = (((((f n).1 * a - (f n).2 * b) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * a - (f n).2 * b : ℤ) : ℝ) / (Sr * Sr) := by
      simp only [st, q, Complex.sub_re, Complex.mul_re] <;> rw [fstep n]
      simp only
      have h1 : Sr ≠ 0 := by norm_num [Sr]
      field_simp <;> push_cast
      ring
    have him : (st (n+1) - st n * q).im = (((((f n).1 * b + (f n).2 * a) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * b + (f n).2 * a : ℤ) : ℝ) / (Sr * Sr) := by
      simp only [st, q, Complex.sub_im, Complex.mul_im] <;> rw [fstep n]
      simp only
      have h1 : Sr ≠ 0 := by norm_num [Sr]
      field_simp <;> push_cast
      ring
    have hSb : (Sr : ℝ) = 1099511627776 := rfl
    have hb1 : |(st (n+1) - st n * q).re| ≤ 1 / Sr := by
      rw [hre] <;> have h := hround ((f n).1 * a - (f n).2 * b)
      rw [show (((((f n).1 * a - (f n).2 * b) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * a - (f n).2 * b : ℤ) : ℝ) / (Sr * Sr) =
        (((((f n).1 * a - (f n).2 * b) / 1099511627776 : ℤ) : ℝ) - ((f n).1 * a - (f n).2 * b : ℝ)/(1099511627776:ℝ)) / Sr by
            rw [hSb]; field_simp; push_cast; ring]
      have hSrpos : (0:ℝ) < Sr := by norm_num [Sr]
      rw [abs_div, abs_of_pos hSrpos] <;> simpa [hSb] using div_le_div_of_nonneg_right h hSrpos.le
    have hb2 : |(st (n+1) - st n * q).im| ≤ 1 / Sr := by
      rw [him] <;> have h := hround ((f n).1 * b + (f n).2 * a)
      rw [show (((((f n).1 * b + (f n).2 * a) / 1099511627776 : ℤ) : ℝ) / Sr) - (((f n).1 * b + (f n).2 * a : ℤ) : ℝ) / (Sr * Sr) =
        (((((f n).1 * b + (f n).2 * a) / 1099511627776 : ℤ) : ℝ) - ((f n).1 * b + (f n).2 * a : ℝ)/(1099511627776:ℝ)) / Sr by
            rw [hSb]; field_simp; push_cast; ring]
      have hSrpos : (0:ℝ) < Sr := by norm_num [Sr]
      rw [abs_div, abs_of_pos hSrpos] <;> simpa [hSb] using div_le_div_of_nonneg_right h hSrpos.le
    calc ‖st (n+1) - st n * q‖
        ≤ |(st (n+1) - st n * q).re| + |(st (n+1) - st n * q).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1/Sr + 1/Sr := by linarith [hb1, hb2]
      _ = 2/Sr := by ring
  have hbase0 : ‖st 0 - z^0‖ ≤ (0:ℝ) * (21/100000000000) := by
    have hst0 : st 0 = 1 := by
      apply Complex.ext <;> simp [st, f0, Sr]
    rw [hst0, pow_zero] <;> simp
  have hmain : ∀ n ≤ 200, ‖st n - z^n‖ ≤ (n:ℝ) * (21/100000000000) := by
    intro n hn <;> induction n with
    | zero => simpa using hbase0
    | succ n ih =>
      have hn' : n ≤ 200 := Nat.le_of_succ_le hn <;> have ihn := ih hn'
      have hdecomp : st (n+1) - z^(n+1) = (st (n+1) - st n * q) + ((st n - z^n) * q + z^n * (q - z)) := by
        rw [pow_succ]; ring
      have h1 := norm_add_le ((st (n+1) - st n * q)) ((st n - z^n)*q + z^n*(q-z)) <;> have h2 := norm_add_le ((st n - z^n)*q) (z^n*(q-z))
      have h3 : ‖(st n - z^n)*q‖ ≤ ‖st n - z^n‖ * (1 + 2/10^10) := by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left hqnorm (norm_nonneg _)
      have h4 : ‖z^n*(q-z)‖ ≤ 1 * (2/10^10) := by
        rw [norm_mul, hzpow n] <;> exact mul_le_mul_of_nonneg_left hqz (by norm_num)
      have h3'' : ‖(st n - z^n)*q‖ ≤ (n:ℝ)*(21/100000000000)*(1+2/10^10) := by
        calc ‖(st n - z^n)*q‖ ≤ ‖st n - z^n‖ * (1+2/10^10) := h3
          _ ≤ ((n:ℝ)*(21/100000000000))*(1+2/10^10) :=
            mul_le_mul_of_nonneg_right ihn (by norm_num)
      have h5d : ‖(st (n+1) - st n * q) + ((st n - z^n) * q + z^n * (q - z))‖ ≤ 2/Sr + (n:ℝ)*(21/100000000000)*(1+2/10^10) + 2/10^10 := by
        calc ‖(st (n+1) - st n * q) + ((st n - z^n) * q + z^n * (q - z))‖
            ≤ ‖st (n+1) - st n * q‖ + ‖(st n - z^n)*q + z^n*(q-z)‖ := h1
          _ ≤ ‖st (n+1) - st n * q‖ + (‖(st n - z^n)*q‖ + ‖z^n*(q-z)‖) := by
              linarith [h2]
          _ ≤ 2/Sr + ((n:ℝ)*(21/100000000000)*(1+2/10^10) + 2/10^10) := by
              linarith [hstep0 n, h3'', h4]
          _ = _ := by ring
      have hfin : 2/Sr + (n:ℝ)*(21/100000000000)*(1+2/10^10) + 2/10^10 ≤ ((n:ℝ)+1)*(21/100000000000) := by
        have hnR : (n:ℝ) ≤ 200 := by exact_mod_cast hn'
        have hSrval : Sr = 1099511627776 := rfl <;> rw [hSrval]
        have e1 : (n:ℝ)*(21/100000000000)*(1+2/10^10) = (n:ℝ)*(21/100000000000) + (n:ℝ)*(21/100000000000)*(2/10^10) := by ring
        rw [e1]
        have e2 : (n:ℝ)*(21/100000000000)*(2/10^10) ≤ 200*(21/100000000000)*(2/10^10) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnR (by norm_num)) (by norm_num)
        have e3 : (2:ℝ)/1099511627776 ≤ 2/10^10 := by norm_num
        nlinarith [e2, e3]
      have hcast : ((n:ℝ)+1)*(21/100000000000) = ((n+1:ℕ):ℝ)*(21/100000000000) := by push_cast; ring
      have hgoal : ‖st (n+1) - z^(n+1)‖ ≤ ((n+1:ℕ):ℝ)*(21/100000000000) := by
        rw [hdecomp] <;> exact h5d.trans (hfin.trans (le_of_eq hcast))
      exact hgoal
  simpa only [st, z, Sr] using hmain m hm
lemma tay_eq_sum_q3m8v (x : ℝ) : x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6 + x^7/7 + x^8/8 + x^9/9 + x^10/10 + x^11/11 + x^12/12 =
      ∑ i ∈ Finset.range 12, x ^ (i + 1) / ((i : ℝ) + 1) := by
  norm_num [Finset.sum_range_succ]
lemma sqrt3_r_sq_q3m8v : (Real.sqrt 3 : ℝ)^2 = 3 := Real.sq_sqrt (by norm_num)
lemma sqrt3_r_pow3_q3m8v : (Real.sqrt 3 : ℝ)^3 = 3 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^3 = (Real.sqrt 3)^2 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_q3m8v]
lemma sqrt3_r_pow5_q3m8v : (Real.sqrt 3 : ℝ)^5 = 9 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^5 = ((Real.sqrt 3)^2)^2 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow7_q3m8v : (Real.sqrt 3 : ℝ)^7 = 27 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^7 = ((Real.sqrt 3)^2)^3 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow9_q3m8v : (Real.sqrt 3 : ℝ)^9 = 81 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^9 = ((Real.sqrt 3)^2)^4 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow11_q3m8v : (Real.sqrt 3 : ℝ)^11 = 243 * Real.sqrt 3 := by
  have h : (Real.sqrt 3 : ℝ)^11 = ((Real.sqrt 3)^2)^5 * Real.sqrt 3 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow4_q3m8v : (Real.sqrt 3 : ℝ)^4 = 9 := by
  have h : (Real.sqrt 3 : ℝ)^4 = ((Real.sqrt 3)^2)^2 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow6_q3m8v : (Real.sqrt 3 : ℝ)^6 = 27 := by
  have h : (Real.sqrt 3 : ℝ)^6 = ((Real.sqrt 3)^2)^3 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow8_q3m8v : (Real.sqrt 3 : ℝ)^8 = 81 := by
  have h : (Real.sqrt 3 : ℝ)^8 = ((Real.sqrt 3)^2)^4 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow10_q3m8v : (Real.sqrt 3 : ℝ)^10 = 243 := by
  have h : (Real.sqrt 3 : ℝ)^10 = ((Real.sqrt 3)^2)^5 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma sqrt3_r_pow12_q3m8v : (Real.sqrt 3 : ℝ)^12 = 729 := by
  have h : (Real.sqrt 3 : ℝ)^12 = ((Real.sqrt 3)^2)^6 := by ring
  rw [h, sqrt3_r_sq_q3m8v]; norm_num
lemma tay_frac_eq_q3m8v (Q m : ℤ) (hQ : (Q:ℝ) ≠ 0) : ((m:ℝ)/(Q:ℝ)) + ((m:ℝ)/(Q:ℝ))^2/2 + ((m:ℝ)/(Q:ℝ))^3/3 + ((m:ℝ)/(Q:ℝ))^4/4 + ((m:ℝ)/(Q:ℝ))^5/5 + ((m:ℝ)/(Q:ℝ))^6/6 + ((m:ℝ)/(Q:ℝ))^7/7 + ((m:ℝ)/(Q:ℝ))^8/8 + ((m:ℝ)/(Q:ℝ))^9/9 + ((m:ℝ)/(Q:ℝ))^10/10 + ((m:ℝ)/(Q:ℝ))^11/11 + ((m:ℝ)/(Q:ℝ))^12/12 =
    ((m*27720*Q^11 + m^2*13860*Q^10 + m^3*9240*Q^9 + m^4*6930*Q^8 + m^5*5544*Q^7 + m^6*4620*Q^6 + m^7*3960*Q^5 + m^8*3465*Q^4 + m^9*3080*Q^3 + m^10*2772*Q^2 + m^11*2520*Q + m^12*2310 : ℤ) : ℝ) / (27720 * (Q:ℝ)^12) := by
  push_cast <;> field_simp [hQ]
  ring
lemma log_smooth_sound2_q3m8v {n e2 e3 e5 : ℕ} {R : ℤ} {T : ℝ} {x : ℝ}
    (num den : ℕ) (hnum0 : 0 < num) (hden0 : 0 < den)
    (hn : 0 < n)
    (hxdef : x = (((2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5) - (n:ℝ)) / ((2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5))
    (hxsmall : |x| ≤ 1/8)
    (hT : T = x + x^2/2 + x^3/3 + x^4/4 + x^5/5 + x^6/6 + x^7/7 + x^8/8 + x^9/9 + x^10/10 + x^11/11 + x^12/12)
    (hlow : (R:ℝ)/1099511627776 - 2/10^11 ≤ ((num : ℝ)/(den : ℝ)) * ((e2:ℝ)*(6931471803/10^10) + (e3:ℝ)*(10986122885/10^10) + (e5:ℝ)*(16094379123/10^10) - T - 1/10^11))
    (hhigh : ((num : ℝ)/(den : ℝ)) * ((e2:ℝ)*(6931471808/10^10) + (e3:ℝ)*(10986122888/10^10) + (e5:ℝ)*(16094379126/10^10) - T + 1/10^11) ≤ (R:ℝ)/1099511627776 + 2/10^11) :
    |((num : ℝ)/(den : ℝ)) * Real.log n - (R:ℝ)/1099511627776| ≤ 2/10^11 := by
  let q : ℝ := (2:ℝ)^e2 * (3:ℝ)^e3 * (5:ℝ)^e5
  have hqpos : 0 < q := by positivity
  have hq0 : q ≠ 0 := ne_of_gt hqpos
  have hx : x = (q - (n:ℝ)) / q := by rw [hxdef]
  have hxabs : |x| ≤ 1/8 := hxsmall
  have hnq : (n:ℝ) = q * (1 - x) := by
    rw [hx]; field_simp; ring
  have h1x : 0 < 1 - x := by
    have := (abs_le.mp hxabs).2; linarith
  have hlogmul : Real.log n = Real.log q + Real.log (1 - x) := by
    rw [hnq, Real.log_mul hq0 (ne_of_gt h1x)]
  have hlogq : Real.log q = (e2:ℝ) * Real.log 2 + (e3:ℝ) * Real.log 3 + (e5:ℝ) * Real.log 5 := by
    dsimp only [q]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    rw [Real.log_pow, Real.log_pow, Real.log_pow]
  have hxlt : |x| < 1 := lt_of_le_of_lt hxabs (by norm_num) <;> have hTay := Real.abs_log_sub_add_sum_range_le hxlt 12
  have hTay' : |T + Real.log (1 - x)| ≤ |x| ^ 13 / (1 - |x|) := by
    have e : (∑ i ∈ Finset.range 12, x ^ (i + 1) / ((i:ℝ) + 1)) = T := by
      rw [hT] <;> exact (tay_eq_sum_q3m8v x).symm
    rw [e] at hTay <;> simpa using hTay
  have herr : |x| ^ 13 / (1 - |x|) ≤ 1/10^11 := by
    have h1 : 0 < 1 - |x| := by linarith [abs_nonneg x, hxabs]
    have hden : (7/8 : ℝ) ≤ 1 - |x| := by linarith [abs_nonneg x, hxabs]
    have hp : |x| ^ 13 ≤ (1/8 : ℝ)^13 :=
      pow_le_pow_left₀ (abs_nonneg x) hxabs 13
    have hnum : (1/8 : ℝ)^13 * (8/7) ≤ 1/10^11 := by norm_num
    calc |x| ^ 13 / (1 - |x|) ≤ |x| ^ 13 / (7/8) := by
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      _ = |x| ^ 13 * (8/7) := by rw [div_eq_mul_inv]; norm_num
      _ ≤ (1/8 : ℝ)^13 * (8/7) := by
          exact mul_le_mul_of_nonneg_right hp (by norm_num)
      _ ≤ 1/10^11 := hnum
  have hTay'' : -T - 1/10^11 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -T + 1/10^11 := by
    have h := abs_le.mp (le_trans hTay' herr) <;> constructor <;> linarith [h.1, h.2]
  have h2lo : (6931471803:ℝ)/10^10 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have h2hi : Real.log 2 ≤ (6931471808:ℝ)/10^10 := by
    have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h3lo : (10986122885:ℝ)/10^10 ≤ Real.log 3 := by
    have := Real.log_three_gt_d9; norm_num at this ⊢; linarith
  have h3hi : Real.log 3 ≤ (10986122888:ℝ)/10^10 := by
    have := Real.log_three_lt_d9; norm_num at this ⊢; linarith
  have h5lo : (16094379123:ℝ)/10^10 ≤ Real.log 5 := by
    have := Real.log_five_gt_d9; norm_num at this ⊢; linarith
  have h5hi : Real.log 5 ≤ (16094379126:ℝ)/10^10 := by
    have := Real.log_five_lt_d9; norm_num at this ⊢; linarith
  have hloglo : (e2:ℝ)*(6931471803/10^10:ℝ) + (e3:ℝ)*(10986122885/10^10:ℝ) + (e5:ℝ)*(16094379123/10^10:ℝ) - T - 1/10^11 ≤ Real.log n := by
    rw [hlogmul, hlogq] <;> have h1 : (0:ℝ) ≤ e2 := Nat.cast_nonneg e2
    have h2 : (0:ℝ) ≤ e3 := Nat.cast_nonneg e3 <;> have h3 : (0:ℝ) ≤ e5 := Nat.cast_nonneg e5
    have e1 := mul_le_mul_of_nonneg_left h2lo h1 <;> have e2' := mul_le_mul_of_nonneg_left h3lo h2
    have e3' := mul_le_mul_of_nonneg_left h5lo h3 <;> linarith [e1, e2', e3', hTay''.1]
  have hloghi : Real.log n ≤ (e2:ℝ)*(6931471808/10^10:ℝ) + (e3:ℝ)*(10986122888/10^10:ℝ) + (e5:ℝ)*(16094379126/10^10:ℝ) - T + 1/10^11 := by
    rw [hlogmul, hlogq] <;> have h1 : (0:ℝ) ≤ e2 := Nat.cast_nonneg e2
    have h2 : (0:ℝ) ≤ e3 := Nat.cast_nonneg e3 <;> have h3 : (0:ℝ) ≤ e5 := Nat.cast_nonneg e5
    have e1 := mul_le_mul_of_nonneg_left h2hi h1 <;> have e2' := mul_le_mul_of_nonneg_left h3hi h2
    have e3' := mul_le_mul_of_nonneg_left h5hi h3 <;> linarith [e1, e2', e3', hTay''.2]
  have hmulpos : (0:ℝ) < ((num : ℝ)/(den : ℝ)) := by
    have h1 : (0:ℝ) < (num : ℝ) := by exact_mod_cast hnum0
    have h2 : (0:ℝ) < (den : ℝ) := by exact_mod_cast hden0
    exact div_pos h1 h2
  have hlowR' := hlow <;> have hhighR' := hhigh
  have hmainlo : (R:ℝ)/1099511627776 - 2/10^11 ≤ ((num : ℝ)/(den : ℝ)) * Real.log n := by
    have := mul_le_mul_of_nonneg_left hloglo (le_of_lt hmulpos) <;> linarith
  have hmainhi : ((num : ℝ)/(den : ℝ)) * Real.log n ≤ (R:ℝ)/1099511627776 + 2/10^11 := by
    have := mul_le_mul_of_nonneg_left hloghi (le_of_lt hmulpos) <;> linarith
  rw [abs_le] <;> constructor <;> linarith
lemma invsqrt_bound_q3m8v {n : ℕ} {iv : ℤ}
    (hn : 0 < n) (hiv0 : 0 ≤ iv)
    (hl : (iv - 4)^2 * (n:ℤ) ≤ (1099511627776:ℤ)^2)
    (hh : (1099511627776:ℤ)^2 ≤ (iv + 4)^2 * (n:ℤ)) :
    |(n:ℝ)^(-(1/2):ℝ) - (iv:ℝ)/1099511627776| ≤ 4/1099511627776 := by
  let Sr : ℝ := 1099511627776; let y : ℝ := (n:ℝ)^(-(1/2):ℝ)
  let a : ℝ := ((iv:ℝ) - 4) / Sr; let b : ℝ := ((iv:ℝ) + 4) / Sr
  have hSrpos : 0 < Sr := by norm_num [Sr]
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hy_nonneg : 0 ≤ y := Real.rpow_nonneg hnpos.le _
  have hy2 : y^2 = 1/(n:ℝ) := by
    dsimp only [y] <;> rw [← Real.rpow_natCast]
    rw [← Real.rpow_mul hnpos.le] <;> norm_num
    rw [Real.rpow_neg_one]
  have hl' : ((iv:ℝ) - 4)^2 * (n:ℝ) ≤ Sr^2 := by
    have h := hl
    have hcast : (((iv - 4)^2 * (n:ℤ) : ℤ) : ℝ) ≤ (((1099511627776:ℤ)^2 : ℤ) : ℝ) := by exact_mod_cast h
    have hSr2 : (Sr:ℝ)^2 = ((1099511627776:ℤ)^2 : ℝ) := by
      simp [Sr]
    rw [hSr2]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat]
      using hcast
  have hh' : Sr^2 ≤ ((iv:ℝ) + 4)^2 * (n:ℝ) := by
    have h := hh
    have hcast : (((1099511627776:ℤ)^2 : ℤ) : ℝ) ≤ (((iv + 4)^2 * (n:ℤ) : ℤ) : ℝ) := by exact_mod_cast h
    have hSr2 : (Sr:ℝ)^2 = ((1099511627776:ℤ)^2 : ℝ) := by
      simp [Sr]
    rw [hSr2]
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_ofNat]
      using hcast
  have ha2n : a^2 * (n:ℝ) ≤ 1 := by
    have he : a^2 * (n:ℝ) = ((iv:ℝ)-4)^2 * (n:ℝ) / Sr^2 := by
      dsimp only [a]; field_simp
    rw [he] <;> exact (div_le_one (by positivity : (0:ℝ) < Sr^2)).mpr hl'
  have hb2n : 1 ≤ b^2 * (n:ℝ) := by
    have he : b^2 * (n:ℝ) = ((iv:ℝ)+4)^2 * (n:ℝ) / Sr^2 := by
      dsimp only [b]; field_simp
    rw [he] <;> exact (one_le_div (by positivity : (0:ℝ) < Sr^2)).mpr hh'
  have ha2 : a^2 ≤ y^2 := by
    rw [hy2] <;> exact (le_div_iff₀ hnpos).mpr ha2n
  have hb2 : y^2 ≤ b^2 := by
    rw [hy2] <;> exact (div_le_iff₀ hnpos).mpr (by simpa [mul_comm] using hb2n)
  have hale : a ≤ y := by
    by_cases ha : a ≤ 0
    · linarith
    · have hle : 0 ≤ a := le_of_lt (lt_of_not_ge ha)
      exact (sq_le_sq₀ hle hy_nonneg).mp ha2
  have hbnonneg : 0 ≤ b := by
    dsimp only [b]
    have hiv : (0:ℝ) ≤ iv := by exact_mod_cast hiv0
    positivity
  have hbge : y ≤ b := (sq_le_sq₀ hy_nonneg hbnonneg).mp hb2
  have hlow : (iv:ℝ)/Sr - 4/Sr ≤ y := by
    have e : a = (iv:ℝ)/Sr - 4/Sr := by dsimp only [a]; field_simp
    rw [← e]; exact hale
  have hhigh : y ≤ (iv:ℝ)/Sr + 4/Sr := by
    have e : b = (iv:ℝ)/Sr + 4/Sr := by dsimp only [b]; field_simp
    rw [← e]; exact hbge
  change |y - (iv:ℝ)/Sr| ≤ 4/Sr <;> rw [abs_le]
  constructor <;> linarith
set_option maxHeartbeats 2000000 in
lemma short4_boundary_decomp_q3m8v {Y t : ℝ} (hY : 0 < Y) : let s : ℂ := (1/2 : ℂ) + (t:ℂ)*I
    (Y:ℂ)^(1-s)/(13*(s-1)) + (Y:ℂ)^(-s)/2 + 13*s*(Y:ℂ)^(-s-1)/12 = (Y:ℂ)^(-s) * ((((-Y/(26*(1/4+t^2)) + 1/2 + 13/(24*Y)) : ℝ) : ℂ) + ((((-Y*t/(13*(1/4+t^2)) + 13*t/(12*Y)) : ℝ) : ℂ) * I)) := by
  intro s; let den : ℝ := 1/4 + t^2
  have hden : 0 < den := by dsimp only [den]; positivity
  have hdenC : (den:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hden)
  have hYne : (Y:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hY)
  have hs1 : s - 1 = ((-1/2 : ℂ) + (t:ℂ)*I) := by dsimp only [s]; ring
  have hprod : ((-1/2 : ℂ) + (t:ℂ)*I) * (((-1/2 : ℂ) - (t:ℂ)*I)/(den:ℂ)) = 1 := by
    rw [← mul_div_assoc]
    have hmul : ((-1/2 : ℂ) + (t:ℂ)*I) * ((-1/2 : ℂ) - (t:ℂ)*I) = (den:ℂ) := by
      dsimp only [den] <;> push_cast
      ring_nf <;> simp [Complex.I_sq]
    rw [hmul, div_self hdenC]
  have hinv : (s - 1)⁻¹ = ((-1/2 : ℂ) - (t:ℂ)*I) / (den:ℂ) := by
    rw [hs1] <;> exact (eq_inv_of_mul_eq_one_right hprod).symm
  have h1 : (Y:ℂ)^(1-s) = (Y:ℂ)^(-s) * (Y:ℂ) := by
    have h := Complex.cpow_add (x := (Y:ℂ)) (-s) 1 hYne <;> rw [show -s + 1 = 1 - s by ring, Complex.cpow_one] at h
    exact h
  have h2 : (Y:ℂ)^(-s-1) = (Y:ℂ)^(-s) * (Y:ℂ)⁻¹ := by
    have h := Complex.cpow_add (x := (Y:ℂ)) (-s) (-1) hYne <;> rw [show -s + (-1) = -s - 1 by ring, Complex.cpow_neg_one] at h
    exact h
  have hbracket : (Y:ℂ)/(13*(s-1)) + (1/2:ℂ) + 13*s/(12*(Y:ℂ)) = (((-Y/(26*den) + 1/2 + 13/(24*Y)) : ℝ) : ℂ) + ((((-Y*t/(13*den) + 13*t/(12*Y)) : ℝ) : ℂ) * I) := by
    have hsval : s = (1/2 : ℂ) + (t:ℂ)*I := rfl
    have hane : ((-1/2 : ℂ) + (t:ℂ)*I) ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hprod; exact zero_ne_one hprod
    have hsne : (13 * ((1/2:ℂ) + (t:ℂ)*I - 1)) ≠ 0 := by
      intro h
      have h2m : 13 * ((1/2:ℂ) + (t:ℂ)*I - 1) = 13 * ((-1/2:ℂ) + (t:ℂ)*I) := by ring
      rw [h2m] at h <;> exact hane ((mul_eq_zero.mp h).resolve_left (by norm_num))
    have hs1' : (1/2 : ℂ) + (t:ℂ)*I - 1 = (-1/2 : ℂ) + (t:ℂ)*I := by ring
    have hne2 : (-1 : ℂ) + (t:ℂ)*I*2 ≠ 0 := by
      intro h
      have e2 : ((-1 : ℂ) + (t:ℂ)*I*2) = 2 * ((-1/2 : ℂ) + (t:ℂ)*I) := by ring
      rw [e2] at h <;> exact hane ((mul_eq_zero.mp h).resolve_left (by norm_num))
    rw [hsval, hs1'] <;> dsimp only [den]
    push_cast
    have hden4 : (1 : ℂ) + (t:ℂ)^2 * 4 ≠ 0 := by
      have h : (0:ℝ) < 1 + t^2 * 4 := by positivity
      exact_mod_cast (ne_of_gt h)
    have hinvA : ((-1/2 : ℂ) + (t:ℂ)*I)⁻¹ = ((-1/2 : ℂ) - (t:ℂ)*I)/(den:ℂ) := (eq_inv_of_mul_eq_one_right hprod).symm
    have hinv2 : ((-1 : ℂ) + (t:ℂ)*I*2)⁻¹ = (((-1/2 : ℂ) - (t:ℂ)*I)/(den:ℂ)) * (1/2) := by
      have e2 : (-1 : ℂ) + (t:ℂ)*I*2 = 2 * ((-1/2 : ℂ) + (t:ℂ)*I) := by ring
      rw [e2, mul_inv, hinvA]; ring
    field_simp [hane, hdenC, hden4, hYne, hne2] <;> ring_nf
    rw [hinv2] <;> dsimp only [den]
    have hden' : (((1/4 + t^2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_gt (by positivity : (0:ℝ) < 1/4 + t^2))
    push_cast at hden' ⊢ <;> field_simp [hden'] <;> ring_nf
  calc
    (Y:ℂ)^(1-s)/(13*(s-1)) + (Y:ℂ)^(-s)/2 + 13*s*(Y:ℂ)^(-s-1)/12
        = (Y:ℂ) * (Y:ℂ)^(-s) / (13*(s-1)) + (Y:ℂ)^(-s)/2 + 13*s*((Y:ℂ)^(-s)*(Y:ℂ)⁻¹)/12 := by rw [h1, h2]; ring
    _ = (Y:ℂ)^(-s) * ((Y:ℂ)/(13*(s-1)) + (1/2:ℂ) + 13*s/(12*(Y:ℂ))) := by
          field_simp [hYne]
    _ = (Y:ℂ)^(-s) * ((((-Y/(26*den) + 1/2 + 13/(24*Y)) : ℝ) : ℂ) + ((((-Y*t/(13*den) + 13*t/(12*Y)) : ℝ) : ℂ) * I)) := by
          rw [hbracket]
lemma int_div_round_den_q3m8v (A D : ℤ) (hD : 0 < D) : |((A / D : ℤ) : ℝ) - (A : ℝ) / (D : ℝ)| ≤ 1 := by
  have hdec : A = D * (A / D) + A % D := (Int.mul_ediv_add_emod A D).symm <;> have hrem0 : 0 ≤ A % D := Int.emod_nonneg A (ne_of_gt hD)
  have hrem1 : A % D < D := Int.emod_lt_of_pos A hD
  have hrem_abs : |((A % D : ℤ) : ℝ)| ≤ (D : ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast hrem0)] <;> exact le_of_lt (by exact_mod_cast hrem1)
  have hDpos : (0:ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hcast : (A : ℝ) = (D : ℝ) * ((A / D : ℤ) : ℝ) + ((A % D : ℤ) : ℝ) := by
    conv_lhs => rw [hdec]
    push_cast; ring
  have heq : ((A / D : ℤ) : ℝ) - (A : ℝ) / (D : ℝ) = -((A % D : ℤ) : ℝ) / (D : ℝ) := by
    field_simp <;> rw [hcast]; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hDpos] <;> exact (div_le_one hDpos).mpr hrem_abs
lemma cpow_neg_line_q3m8v {x : ℝ} (hx : 0 < x) (t : ℝ) : (x : ℂ) ^ (-(1 / 2 + (t : ℂ) * I)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ)) * ((Real.cos (t * Real.log x) : ℝ) - (Real.sin (t * Real.log x) : ℝ) * I) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero hx0, ← Complex.ofReal_log hx.le, Real.rpow_def_of_pos hx]
  have e : (Real.log x : ℂ) * -(1 / 2 + (t : ℂ) * I) = ((Real.log x * -(1 / 2) : ℝ) : ℂ) + ((-(t * Real.log x) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, ← Complex.ofReal_exp]
  push_cast <;> ring
lemma short4_scaled_em2_q3m8v (a : ZMod 13) (ha : a.val ≠ 0)
    (N : ℕ) (α : ℝ) (hαdef : α = (a.val : ℝ) / 13) {s : ℂ}
    (hpos : 0 < s.re) (hs1 : s ≠ 1) :
    (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s = (∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * N + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * N + a.val : ℕ) : ℂ)) ^ (-s) / 2 + 13 * s * ((((13 * N + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12) - (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * ∫ u in Ioi ((N : ℝ) + α), (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)) := by
  have hapos : 0 < a.val := Nat.pos_of_ne_zero ha
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    have hlt : (a.val : ℝ) < 13 := by exact_mod_cast ZMod.val_lt a
    linarith
  have hpt : ((α : ℝ) : UnitAddCircle) = ZMod.toAddCircle a := by
    rw [hαdef] <;> simpa [div_eq_mul_inv] using (ZMod.toAddCircle_apply a).symm
  have hYcast : ((((13 : ℝ) * ((N : ℝ) + α) : ℝ)) : ℂ) = (((13 * N + a.val : ℕ) : ℂ)) := by
    rw [hαdef]; push_cast; field_simp
  have hsumval : (∑ m ∈ Finset.range N, ((((13 : ℝ) * ((m : ℝ) + α) : ℝ)) : ℂ) ^ (-s)) = ∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s) := by
    apply Finset.sum_congr rfl <;> intro m hm
    congr 1 <;> rw [hαdef]; push_cast; field_simp
  have hE := LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.LEAF_hurwitzZeta_EM2_eq_of hα0 hα1 hpos hs1 N <;> have h2s := scaled_A_gen_q3m8v N hα0.le (s := s) hs1
  have h3s := scaled_B_gen_q3m8v N hα0.le (s := s) <;> have h4s := scaled_C_gen_q3m8v N hα0.le (s := s)
  have hS := scaled_sum_gen_q3m8v N (α := α) hα0.le (s := s) <;> rw [← hpt, hE, mul_sub, mul_add, mul_add, mul_add, hS, h2s, h3s, h4s, hYcast, hsumval]; try ring
set_option maxHeartbeats 2000000 in
lemma block_short4_error_q3m8v (a : ZMod 13) (ha : a.val ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (hsre : s.re = 1 / 2)
    (ht0 : 0 ≤ s.im) (ht1 : s.im ≤ 1) (α : ℝ) (hαdef : α = (a.val : ℝ) / 13)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hqbound : (N + 1 / 13 : ℝ) ^ (-(5 / 2) : ℝ) ≤ q) :
    ‖(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s - ((∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * N + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * N + a.val : ℕ) : ℂ)) ^ (-s) / 2 + 13 * s * ((((13 * N + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12))‖ ≤ (487 / 5000 : ℝ) * (q + 1 / 10 ^ 5) + 13 / 500000 := by
  have hapos : 0 < a.val := Nat.pos_of_ne_zero ha
  have hα0 : 0 < α := by rw [hαdef]; positivity
  have hα1 : α ≤ 1 := by
    rw [hαdef]
    have hlt : (a.val : ℝ) < 13 := by exact_mod_cast ZMod.val_lt a
    linarith
  have hs0 : s ≠ 0 := by intro h; rw [h] at hsre; norm_num at hsre
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; rw [hsre] at this; norm_num at this
  have hpos : 0 < s.re := by rw [hsre]; norm_num
  let J : ℝ → ℂ := fun c => ∫ u in Ioi c, (((Int.fract (u - α)) ^ 2 - Int.fract (u - α) + 1 / 6 : ℝ) : ℂ) * (u : ℂ) ^ (-s - 2)
  let B100 : ℂ := (∑ m ∈ Finset.range 100, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * 100 + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * 100 + a.val : ℕ) : ℂ)) ^ (-s) / 2)
  let Short4 : ℂ := (∑ m ∈ Finset.range N, (((13 * m + a.val : ℕ) : ℂ)) ^ (-s)) + ((((13 * N + a.val : ℕ) : ℂ)) ^ (1 - s) / (13 * (s - 1)) + (((13 * N + a.val : ℕ) : ℂ)) ^ (-s) / 2 + 13 * s * ((((13 * N + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12)
  let C100 : ℂ := 13 * s * ((((13 * 100 + a.val : ℕ) : ℂ)) ^ (-s - 1)) / 12; let R100 : ℂ := (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J (((100:ℕ):ℝ) + α))
  let RN : ℂ := (13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J (N + α))
  have h100 : (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s = B100 + C100 - R100 := by
    have h := short4_scaled_em2_q3m8v a ha 100 α hαdef hpos (by simpa using hs1) <;> simpa only [B100, C100, R100, J, add_assoc, sub_eq_add_neg, neg_add] using h
  have hN' : (13 : ℂ) ^ (-s) * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) s = Short4 - RN := by
    have h := short4_scaled_em2_q3m8v a ha N α hαdef hpos (by simpa using hs1) <;> simpa only [Short4, RN, J] using h
  have hbl : (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s = B100 := by
    simpa only [B100, add_assoc] using block_eq_q3m8v a.val s
  have hsub : B100 + C100 - R100 = Short4 - RN := h100.symm.trans hN'
  have hShort : Short4 = B100 + C100 - R100 + RN := by linear_combination -hsub
  have hdiff : (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s - Short4 = -C100 + (R100 - RN) := by
    rw [hbl, hShort]; ring
  -- norm bounds on s
  have hs_eq : s = ⟨1/2, s.im⟩ := by apply Complex.ext <;> simp [hsre]
  have hsq1 : ‖s + 1‖ ^ 2 = (3 / 2) ^ 2 + s.im ^ 2 := by
    have hsp : s + 1 = ⟨3 / 2, s.im⟩ := by apply Complex.ext <;> simp [hsre] <;> norm_num
    rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsq2 : ‖s + 2‖ ^ 2 = (5 / 2) ^ 2 + s.im ^ 2 := by
    have hsp : s + 2 = ⟨5 / 2, s.im⟩ := by apply Complex.ext <;> simp [hsre] <;> norm_num
    rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hsqq : ‖s‖ ^ 2 = (1 / 2) ^ 2 + s.im ^ 2 := by
    rw [hs_eq, Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hAge : (1 / 2 : ℝ) ≤ ‖s‖ := by nlinarith [norm_nonneg s, sq_nonneg s.im, hsqq]
  have hAle : ‖s‖ ≤ 1.119 := by nlinarith [norm_nonneg s, sq_nonneg s.im, hsqq, ht0, ht1]
  have hA2le : ‖s + 1‖ ≤ 1.803 := by nlinarith [norm_nonneg (s + 1), sq_nonneg s.im, hsq1, ht0, ht1]
  have hA3le : ‖s + 2‖ ≤ 2.7 := by nlinarith [norm_nonneg (s + 2), sq_nonneg s.im, hsq2, ht0, ht1]
  have h13n : ‖(13 : ℂ) ^ (-s)‖ = 13 ^ (-(1 / 2) : ℝ) := by
    have hc : ((13 : ℝ) : ℂ) = (13 : ℂ) := by norm_num
    rw [← hc, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 13), show ((-s : ℂ)).re = -(1 / 2) from by rw [Complex.neg_re, hsre]]
  have h13half_sq : ((13 : ℝ) ^ (-(1 / 2) : ℝ)) ^ 2 = 1 / 13 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 13)] <;> norm_num
  have h13le : (13 : ℝ) ^ (-(1 / 2) : ℝ) ≤ 0.2774 := by
    have hnn : 0 ≤ (13 : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _ <;> rw [← sq_le_sq₀ hnn (by norm_num)]
    rw [h13half_sq]; norm_num
  have hss : ‖s * (s + 1) / 2‖ = ‖s‖ * ‖s + 1‖ / 2 := by rw [norm_div, norm_mul]; norm_num
  have hcoef : 13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) ≤ 487 / 5000 := by
    have hA2nn : (0:ℝ) ≤ ‖s + 1‖ := norm_nonneg _ <;> have hAnn : (0:ℝ) ≤ ‖s‖ := norm_nonneg _
    have hssle : ‖s‖ * ‖s + 1‖ / 2 ≤ 1.119 * 1.803 / 2 := by
      have h := mul_le_mul hAle hA2le hA2nn (by norm_num : (0:ℝ) ≤ 1.119) <;> linarith
    have hBle : (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) ≤ (1 / 6) * (1 + (2 / 5) * 2.7) := by
      nlinarith [hA3le]
    have h13nn : (0:ℝ) ≤ 13 ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hssnn : (0:ℝ) ≤ ‖s‖ * ‖s + 1‖ / 2 := by positivity
    have hBnn : (0:ℝ) ≤ (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) := by positivity
    have h1 := mul_le_mul h13le hssle hssnn (by norm_num : (0:ℝ) ≤ 0.2774) <;> have h2 := mul_le_mul h1 hBle hBnn (by norm_num : (0:ℝ) ≤ 0.2774 * (1.119 * 1.803 / 2))
    norm_num at h2 ⊢ <;> linarith
  have hJgen : ∀ c : ℝ, 0 < c → ‖J c‖ ≤ (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ) := by
    intro c hc <;> have hJ := shift_int_le_q3m8v (α := α) (c := c) hc (s := s) hsre
    calc ‖J c‖ ≤ (1 / 6) * (2 / 5) * ‖s + 2‖ * c ^ (-(5 / 2) : ℝ) + (1 / 6) * c ^ (-(5 / 2) : ℝ) := hJ
      _ = (1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ) := by ring
  have hRgen : ∀ c : ℝ, 0 < c → ‖(13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J c)‖ ≤ (487 / 5000 : ℝ) * c ^ (-(5 / 2) : ℝ) := by
    intro c hc <;> have hJ := hJgen c hc
    have hcnn : (0:ℝ) ≤ c ^ (-(5 / 2) : ℝ) := Real.rpow_nonneg hc.le _ <;> have hAnn : (0:ℝ) ≤ ‖s‖ := norm_nonneg s
    have hA2nn : (0:ℝ) ≤ ‖s + 1‖ := norm_nonneg (s + 1)
    have hcoefnn : (0:ℝ) ≤ 13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖)) := by positivity
    calc ‖(13 : ℂ) ^ (-s) * (s * (s + 1) / 2 * J c)‖
        = ‖(13 : ℂ) ^ (-s)‖ * ‖s * (s + 1) / 2‖ * ‖J c‖ := by simp only [norm_mul]; ring
      _ = (13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2)) * ‖J c‖ := by rw [h13n, hss]
      _ ≤ (13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2)) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖) * c ^ (-(5 / 2) : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = (13 ^ (-(1 / 2) : ℝ) * (‖s‖ * ‖s + 1‖ / 2) * ((1 / 6) * (1 + (2 / 5) * ‖s + 2‖))) * c ^ (-(5 / 2) : ℝ) := by ring
      _ ≤ (487 / 5000) * c ^ (-(5 / 2) : ℝ) := by
          exact mul_le_mul_of_nonneg_right hcoef hcnn
  have hc100pos : 0 < 100 + α := by linarith [hα0]
  have hcNpos : 0 < (N : ℝ) + α := by positivity
  have hc100pow : (100 + α) ^ (-(5 / 2) : ℝ) ≤ 1 / 10 ^ 5 := by
    exact rpow_neg_five_halves_le_q3m8v hc100pos (by norm_num) (by
      have h100le : (100 : ℝ) ≤ 100 + α := by linarith [hα0]
      have hpow : (100 : ℝ)^5 ≤ (100 + α)^5 := pow_le_pow_left₀ (by norm_num) h100le 5
      calc (1:ℝ) = (1 / 10 ^ 5 : ℝ)^2 * (100:ℝ)^5 := by norm_num
        _ ≤ (1 / 10 ^ 5 : ℝ)^2 * (100 + α)^5 := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity))
  have hcNpow : ((N : ℝ) + α) ^ (-(5 / 2) : ℝ) ≤ q := by
    have hαge : (1 / 13 : ℝ) ≤ α := by
      rw [hαdef]
      have h1a : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast hapos
      linarith
    have hle : (N + 1 / 13 : ℝ) ≤ (N : ℝ) + α := by linarith
    have hxpos : (0:ℝ) < N + 1 / 13 := by positivity
    have hmono : ((N : ℝ) + α) ^ (-(5 / 2) : ℝ) ≤ (N + 1 / 13 : ℝ) ^ (-(5 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hxpos hle (by norm_num)
    exact hmono.trans hqbound
  have hR100b : ‖R100‖ ≤ (487 / 5000 : ℝ) * (1 / 10 ^ 5) := by
    calc ‖R100‖ ≤ (487 / 5000 : ℝ) * (100 + α) ^ (-(5 / 2) : ℝ) := hRgen (100 + α) hc100pos
      _ ≤ (487 / 5000 : ℝ) * (1 / 10 ^ 5) := by
          exact mul_le_mul_of_nonneg_left hc100pow (by norm_num)
  have hRNb : ‖RN‖ ≤ (487 / 5000 : ℝ) * q := by
    calc ‖RN‖ ≤ (487 / 5000 : ℝ) * ((N : ℝ) + α) ^ (-(5 / 2) : ℝ) := hRgen ((N : ℝ) + α) hcNpos
      _ ≤ (487 / 5000 : ℝ) * q := by
          exact mul_le_mul_of_nonneg_left hcNpow (by norm_num)
  have hC100b : ‖C100‖ ≤ 13 / 500000 := by
    let X : ℝ := ((1300 + a.val : ℕ) : ℝ)
    have hXpos : 0 < X := by dsimp only [X]; positivity
    have hXge : (1300 : ℝ) ≤ X := by
      dsimp only [X]; push_cast <;> have h0 : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg a.val
      linarith
    have hXn : ‖(((1300 + a.val : ℕ) : ℂ)) ^ (-s - 1)‖ = X ^ (-(3 / 2) : ℝ) := by
      have hcX : ((X : ℝ) : ℂ) = (((1300 + a.val : ℕ) : ℂ)) := by dsimp only [X]; push_cast; ring
      rw [← hcX, Complex.norm_cpow_eq_rpow_re_of_pos hXpos] <;> congr 1
      have e : (-s - 1 : ℂ) = -(s + 1) := by ring
      rw [e, Complex.neg_re, Complex.add_re, hsre]; norm_num
    have hCeq : ‖C100‖ = 13 * ‖s‖ * X ^ (-(3 / 2) : ℝ) / 12 := by
      dsimp only [C100] <;> rw [norm_div, norm_mul, norm_mul, hXn]
      have h13 : ‖(13 : ℂ)‖ = 13 := by norm_num
      have h12 : ‖(12 : ℂ)‖ = 12 := by norm_num
      rw [h13, h12]
    have hsT : X ^ (-(3 / 2) : ℝ) = 1 / (X * Real.sqrt X) := by
      have h1 : X ^ (3 / 2 : ℝ) = X * Real.sqrt X := by
        rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hXpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
      rw [Real.rpow_neg (le_of_lt hXpos) (3 / 2), h1, inv_eq_one_div]
    have hsqrtX : (36 : ℝ) ≤ Real.sqrt X := by
      apply Real.le_sqrt_of_sq_le; linarith
    have hXprod : (1300 : ℝ) * 36 ≤ X * Real.sqrt X := by
      have h36nn : (0:ℝ) ≤ 36 := by norm_num
      exact mul_le_mul hXge hsqrtX h36nn (by positivity)
    have hXinv : 1 / (X * Real.sqrt X) ≤ 1 / 46800 := by
      apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 46800) <;> linarith
    rw [hCeq, hsT] <;> have hAle' := hAle
    have hpos' : (0:ℝ) ≤ 1 / (X * Real.sqrt X) := by positivity
    calc 13 * ‖s‖ * (1 / (X * Real.sqrt X)) / 12
        ≤ 13 * 1.119 * (1 / 46800) / 12 := by
          have h1 := mul_le_mul hAle' hXinv hpos' (by norm_num : (0:ℝ) ≤ 1.119) <;> have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 13)
          nlinarith
      _ ≤ 13 / 500000 := by norm_num
  calc ‖(fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s - Short4‖
      = ‖-C100 + (R100 - RN)‖ := by rw [hdiff]
    _ ≤ ‖C100‖ + ‖R100 - RN‖ := by simpa using norm_add_le (-C100) (R100 - RN)
    _ ≤ ‖C100‖ + (‖R100‖ + ‖RN‖) := by linarith [norm_sub_le R100 RN]
    _ ≤ 13 / 500000 + ((487 / 5000 : ℝ) * (1 / 10 ^ 5) + (487 / 5000 : ℝ) * q) := by
        linarith [hC100b, hR100b, hRNb]
    _ = (487 / 5000 : ℝ) * (q + 1 / 10 ^ 5) + 13 / 500000 := by ring
lemma thirteen_units_powers_q3m8v (a : ZMod 13) (ha : a ≠ 0) :
    ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by
  have h : ∀ a : ZMod 13, a ≠ 0 → ∃ j : Fin 12, a = (2 : ZMod 13) ^ (j : ℕ) := by decide
  exact h a ha

lemma thirteen_character_root_q3m8v (χ : DirichletCharacter ℂ 13) :
    χ 2 ^ 12 = 1 := by
  have h := map_pow χ (2 : ZMod 13) 12
  rw [show (2 : ZMod 13) ^ 12 = 1 by decide, map_one] at h
  exact h.symm

lemma thirteen_primitive_ne_one_q3m8v (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h
  have hc : χ.conductor = 1 := by rw [h, DirichletCharacter.conductor_one]
  have hp : χ.conductor = 13 := hχ
  omega

lemma thirteen_primitive_generator_ne_one_q3m8v (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) : χ 2 ≠ 1 := by
  have : Nontrivial (ZMod 13) := ⟨⟨0, 1, by decide⟩⟩
  intro h
  apply thirteen_primitive_ne_one_q3m8v χ hχ
  ext a
  obtain ⟨j, hj⟩ := thirteen_units_powers_q3m8v (a : ZMod 13) (Units.ne_zero a)
  rw [hj, map_pow, map_pow, h, MulChar.one_apply (show IsUnit (2 : ZMod 13) from
      ⟨⟨2, 7, by decide, by decide⟩, rfl⟩)]

lemma thirteen_primitive_generator_exp_q3m8v (χ : DirichletCharacter ℂ 13)
    (hχ : χ.IsPrimitive) :
    ∃ j : Fin 12, 0 < (j : ℕ) ∧ χ 2 = Complex.exp (2 * Real.pi * Complex.I / 12) ^ (j : ℕ) := by
  obtain ⟨j, hj, he⟩ := (Complex.isPrimitiveRoot_exp 12 (by decide)).eq_pow_of_pow_eq_one
    (thirteen_character_root_q3m8v χ)
  have hj0 : j ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at he
    exact thirteen_primitive_generator_ne_one_q3m8v χ hχ he.symm
  exact ⟨⟨j, hj⟩, Nat.pos_of_ne_zero hj0, he.symm⟩

lemma thirteen_generator_radical_q3m8v :
    Complex.exp (2 * Real.pi * Complex.I / 12) =
      (Real.sqrt 3 : ℂ) / 2 + Complex.I / 2 := by
  have he : (2 * Real.pi * Complex.I / 12 : ℂ) =
      ((Real.pi / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [he, Complex.exp_ofReal_mul_I, Real.cos_pi_div_six, Real.sin_pi_div_six]
  push_cast
  ring

lemma thirteenApprox_reindex_q3m8v (χ : DirichletCharacter ℂ 13) (s : ℂ) :
    (fun (χ : DirichletCharacter ℂ 13) (s : ℂ) => ∑ a : ZMod 13, χ a * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) a.val s) χ s =
      ∑ j : Fin 12, χ 2 ^ (j : ℕ) * (fun (a : ℕ) (s : ℂ) => (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) + ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) + ((1300 + a : ℕ) : ℂ) ^ (-s) / 2) ((2 : ZMod 13) ^ (j : ℕ)).val s := by
  classical
  dsimp only
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod 13))]
  rw [χ.map_zero' (by decide), zero_mul, add_zero]
  symm
  refine Finset.sum_bij (fun j _ => (2 : ZMod 13) ^ (j : ℕ)) ?_ ?_ ?_ ?_
  · intro j _
    have hn : ∀ j : Fin 12, (2 : ZMod 13) ^ (j : ℕ) ≠ 0 := by decide
    exact Finset.mem_erase.mpr ⟨hn j, Finset.mem_univ _⟩
  · intro i _ j _ hij
    have hinj : ∀ i j : Fin 12, (2 : ZMod 13) ^ (i : ℕ) = (2 : ZMod 13) ^ (j : ℕ) → i = j := by decide
    exact hinj i j hij
  · intro a ha
    obtain ⟨j, hj⟩ := thirteen_units_powers_q3m8v a (Finset.mem_erase.mp ha).1
    exact ⟨j, Finset.mem_univ _, hj.symm⟩
  · intro j _
    rw [map_pow]

lemma phase_combine_q3m8v (m1 : ℕ) (hm1 : m1 ≤ 200)
    (θ1 θ2 : ℝ)
    (p1x p1y c2x c2y px py : ℤ)
    (hpc1 : px = (p1x * c2x - p1y * c2y) / 1099511627776)
    (hpc2 : py = (p1x * c2y + p1y * c2x) / 1099511627776)
    (hpow : ‖(⟨(p1x:ℝ)/1099511627776, (p1y:ℝ)/1099511627776⟩ : ℂ) -
        (⟨Real.cos θ1, Real.sin θ1⟩ : ℂ)^m1‖ ≤ (m1:ℝ) * (21/100000000000))
    (hc2 : |Real.cos θ2 - (c2x:ℝ)/1099511627776| ≤ 1/10^10)
    (hs2 : |Real.sin θ2 - (c2y:ℝ)/1099511627776| ≤ 1/10^10) :
    |Real.cos ((m1:ℝ)*θ1 + θ2) - (px:ℝ)/1099511627776| ≤ 23/500000000 ∧
    |Real.sin ((m1:ℝ)*θ1 + θ2) - (py:ℝ)/1099511627776| ≤ 23/500000000 := by
  let Sr : ℝ := 1099511627776
  have hSrpos : (0:ℝ) < Sr := by norm_num [Sr]
  let w1 : ℂ := ⟨(p1x : ℝ)/Sr, (p1y : ℝ)/Sr⟩
  let z1 : ℂ := (⟨Real.cos θ1, Real.sin θ1⟩ : ℂ)^m1
  let w2 : ℂ := ⟨(c2x : ℝ)/Sr, (c2y : ℝ)/Sr⟩
  let z2 : ℂ := ⟨Real.cos θ2, Real.sin θ2⟩
  let pc : ℂ := ⟨(px : ℝ)/Sr, (py : ℝ)/Sr⟩
  let tgt : ℂ := ⟨Real.cos ((m1:ℝ)*θ1 + θ2), Real.sin ((m1:ℝ)*θ1 + θ2)⟩
  have hw1err : ‖w1 - z1‖ ≤ (m1:ℝ) * (21/100000000000) := by
    simpa only [w1, z1, Sr] using hpow
  have hw2err : ‖w2 - z2‖ ≤ 2/10^10 := by
    have hre : (w2 - z2).re = (c2x:ℝ)/Sr - Real.cos θ2 := by
      dsimp only [w2, z2]; simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
    have him : (w2 - z2).im = (c2y:ℝ)/Sr - Real.sin θ2 := by
      dsimp only [w2, z2]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im]
    calc ‖w2 - z2‖ ≤ |(w2 - z2).re| + |(w2 - z2).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.cos θ2 - (c2x:ℝ)/Sr| + |Real.sin θ2 - (c2y:ℝ)/Sr| := by
          rw [hre, him, abs_sub_comm ((c2x:ℝ)/Sr) (Real.cos θ2), abs_sub_comm ((c2y:ℝ)/Sr) (Real.sin θ2)]
      _ ≤ 1/10^10 + 1/10^10 := by
          have h1 : |Real.cos θ2 - (c2x:ℝ)/Sr| ≤ 1/10^10 := by simpa only [Sr] using hc2
          have h2 : |Real.sin θ2 - (c2y:ℝ)/Sr| ≤ 1/10^10 := by simpa only [Sr] using hs2
          linarith
      _ = 2/10^10 := by norm_num
  have hroundnorm : ∀ N : ℤ, |((N / 1099511627776 : ℤ):ℝ)/Sr - (N:ℝ)/(Sr*Sr)| ≤ 1/Sr := by
    intro N
    have hrnd := int_div_round_den_q3m8v N 1099511627776 (by decide)
    have he : (((N / 1099511627776 : ℤ):ℝ)/Sr) - (N:ℝ)/(Sr*Sr) =
        ((((N / 1099511627776 : ℤ):ℝ) - (N:ℝ)/(1099511627776:ℝ))/Sr) := by
      dsimp only [Sr]
      field_simp <;> ring
    rw [he, abs_div, abs_of_pos hSrpos]
    exact div_le_div_of_nonneg_right hrnd hSrpos.le
  have hpcround : ‖pc - w1 * w2‖ ≤ 2/Sr := by
    have hre : (pc - w1*w2).re = (((p1x * c2x - p1y * c2y) / 1099511627776 : ℤ):ℝ)/Sr -
        (((p1x:ℝ)*(c2x:ℝ) - (p1y:ℝ)*(c2y:ℝ))/(Sr*Sr)) := by
      dsimp only [pc, w1, w2]; rw [hpc1]
      simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
      field_simp [ne_of_gt hSrpos] <;> ring
    have him : (pc - w1*w2).im = (((p1x * c2y + p1y * c2x) / 1099511627776 : ℤ):ℝ)/Sr -
        (((p1x:ℝ)*(c2y:ℝ) + (p1y:ℝ)*(c2x:ℝ))/(Sr*Sr)) := by
      dsimp only [pc, w1, w2]; rw [hpc2]
      simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im]
      field_simp [ne_of_gt hSrpos] <;> ring
    have hb1 : |(pc - w1*w2).re| ≤ 1/Sr := by
      rw [hre]
      have h := hroundnorm (p1x * c2x - p1y * c2y)
      simpa only [Int.cast_sub, Int.cast_mul] using h
    have hb2 : |(pc - w1*w2).im| ≤ 1/Sr := by
      rw [him]
      have h := hroundnorm (p1x * c2y + p1y * c2x)
      simpa only [Int.cast_add, Int.cast_mul] using h
    calc ‖pc - w1*w2‖ ≤ |(pc - w1*w2).re| + |(pc - w1*w2).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 1/Sr + 1/Sr := by linarith [hb1, hb2]
      _ = 2/Sr := by ring
  have hz1norm : ‖z1‖ = 1 := by
    have hxy1 : Real.cos θ1 ^2 + Real.sin θ1 ^2 = 1 := by
      have := Real.sin_sq_add_cos_sq θ1; nlinarith
    have hbnorm : ‖(⟨Real.cos θ1, Real.sin θ1⟩ : ℂ)‖ = 1 := by
      have hsq : ‖(⟨Real.cos θ1, Real.sin θ1⟩ : ℂ)‖^2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [hxy1]
      nlinarith [norm_nonneg (⟨Real.cos θ1, Real.sin θ1⟩ : ℂ)]
    dsimp only [z1]; rw [norm_pow, hbnorm, one_pow]
  have hw2norm : ‖w2‖ ≤ 1 + 2/10^10 := by
    have hz2norm : ‖z2‖ = 1 := by
      have hsq : ‖z2‖^2 = 1 := by
        dsimp only [z2]; rw [Complex.sq_norm, Complex.normSq_apply]; simp
        have h := Real.sin_sq_add_cos_sq θ2; nlinarith
      nlinarith [norm_nonneg z2]
    calc ‖w2‖ = ‖z2 + (w2 - z2)‖ := by rw [add_sub_cancel]
      _ ≤ ‖z2‖ + ‖w2 - z2‖ := norm_add_le _ _
      _ ≤ 1 + 2/10^10 := by linarith
  have hprod : ‖w1*w2 - z1*z2‖ ≤ (m1:ℝ)*(21/100000000000)*(1+2/10^10) + 2/10^10 := by
    have hdecomp : w1*w2 - z1*z2 = (w1 - z1)*w2 + z1*(w2 - z2) := by ring
    rw [hdecomp]
    calc ‖(w1 - z1)*w2 + z1*(w2 - z2)‖
        ≤ ‖(w1 - z1)*w2‖ + ‖z1*(w2 - z2)‖ := norm_add_le _ _
      _ = ‖w1 - z1‖ * ‖w2‖ + ‖z1‖ * ‖w2 - z2‖ := by rw [norm_mul, norm_mul]
      _ ≤ ((m1:ℝ)*(21/100000000000))*(1+2/10^10) + 1*(2/10^10) := by
          exact add_le_add
            (mul_le_mul hw1err hw2norm (norm_nonneg _) (by positivity))
            (mul_le_mul hz1norm.le hw2err (norm_nonneg _) (by norm_num))
      _ = (m1:ℝ)*(21/100000000000)*(1+2/10^10) + 2/10^10 := by ring
  have hzt : z1*z2 = tgt := by
    dsimp only [z1, z2, tgt]
    have hcp := complex_cos_sin_pow_q3m8v θ1 m1
    have hz1eq : (⟨Real.cos θ1, Real.sin θ1⟩ : ℂ)^m1 =
        (⟨Real.cos ((m1:ℝ)*θ1), Real.sin ((m1:ℝ)*θ1)⟩ : ℂ) := by
      apply Complex.ext
      · exact hcp.1
      · exact hcp.2
    rw [hz1eq]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    · rw [Real.cos_add]
    · rw [Real.sin_add]; ring
  have hpcgoal : ‖pc - z1*z2‖ ≤ 23/500000000 := by
    have heq : pc - z1*z2 = (pc - w1*w2) + (w1*w2 - z1*z2) := by ring
    rw [heq]
    have hsum := norm_add_le (pc - w1*w2) (w1*w2 - z1*z2)
    have hbound : 2/Sr + ((m1:ℝ)*(21/100000000000)*(1+2/10^10) + 2/10^10) ≤ 23/500000000 := by
      have hm1R : (m1:ℝ) ≤ 200 := by exact_mod_cast hm1
      have h1 := mul_le_mul_of_nonneg_right hm1R (by norm_num : (0:ℝ) ≤ 21/100000000000)
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1+2/10^10)
      have hSr : (2:ℝ)/Sr = 2/1099511627776 := by norm_num [Sr]
      rw [hSr]; linarith
    linarith [hsum, hpcround, hprod]
  have hzt2 : ‖pc - tgt‖ ≤ 23/500000000 := by rwa [← hzt]
  constructor
  · have h := Complex.abs_re_le_norm (pc - tgt)
    have hre : (pc - tgt).re = (px : ℝ)/Sr - Real.cos ((m1:ℝ)*θ1 + θ2) := by
      dsimp only [pc, tgt]; simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re]
    rw [hre, abs_sub_comm] at h
    have h' : |Real.cos ((m1:ℝ)*θ1 + θ2) - (px:ℝ)/1099511627776| ≤ 23/500000000 := by
      simpa only [Sr] using h.trans hzt2
    exact h'
  · have h := Complex.abs_im_le_norm (pc - tgt)
    have him : (pc - tgt).im = (py : ℝ)/Sr - Real.sin ((m1:ℝ)*θ1 + θ2) := by
      dsimp only [pc, tgt]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im]
    rw [him, abs_sub_comm] at h
    have h' : |Real.sin ((m1:ℝ)*θ1 + θ2) - (py:ℝ)/1099511627776| ≤ 23/500000000 := by
      simpa only [Sr] using h.trans hzt2
    exact h'
end LeanLab.HelfgottMajor.B1129S3_czh
