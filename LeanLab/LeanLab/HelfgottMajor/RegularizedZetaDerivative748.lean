import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Tactic
import LeanLab.HelfgottMajor.SPLIT_zeta_em6_six_seven_half

/-! Estimates for the principal character from Edwards chapter 6.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Set MeasureTheory Filter Topology

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

/-- A bounded continuous weight on the unit tail gives a differentiable Mellin
integral. The circle with half the distance to the convergence line bounds its derivative. -/
theorem bounded_weight_mellin_derivative (w : ℝ → ℝ) (hw : Continuous w)
    {C : ℝ} (hC : ∀ x, |w x| ≤ C) (s : ℂ) (hs : -5 < s.re) :
    let J := fun z : ℂ => ∫ x in Ioi (1 : ℝ), ((w x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6)
    DifferentiableAt ℂ J s ∧ ‖J s‖ ≤ C / (s.re + 5) ∧
      ‖deriv J s‖ ≤ 4 * C / (s.re + 5)^2 := by
  let J := fun z : ℂ => ∫ x in Ioi (1 : ℝ), ((w x : ℝ) : ℂ) * (x : ℂ) ^ (-z - 6)
  let g := (Ioi (1 : ℝ)).indicator (fun x => (w x : ℂ))
  have hrep (z : ℂ) : J z = mellin g (-z - 5) := by
    calc
      _ = ∫ x in Ioi (0 : ℝ) ∩ Ioi 1, (x : ℂ) ^ (-z - 5 - 1) • (w x : ℂ) := by
        rw [Ioi_inter_Ioi, sup_eq_right.mpr zero_le_one]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x _
        simp only [smul_eq_mul, show -z - 5 - 1 = -z - 6 by ring, mul_comm]
      _ = ∫ x in Ioi (0 : ℝ), (Ioi (1 : ℝ)).indicator
          (fun x => (x : ℂ) ^ (-z - 5 - 1) • (w x : ℂ)) x :=
        (setIntegral_indicator measurableSet_Ioi).symm
      _ = _ := by
        unfold mellin
        congr 1
        ext x
        simp only [g, indicator]
        split_ifs <;> simp
  have hfc : LocallyIntegrableOn g (Ioi 0) :=
    (((Complex.continuous_ofReal.comp hw).locallyIntegrable).indicator measurableSet_Ioi).locallyIntegrableOn _
  have htop : g =O[atTop] (· ^ (-(0 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun x => ?_)
    simp only [neg_zero, Real.rpow_zero, norm_one, mul_one, g, indicator]
    split_ifs
    · simpa using hC x
    · simpa using (abs_nonneg (w x)).trans (hC x)
  have hd (z : ℂ) (hz : -5 < z.re) : DifferentiableAt ℂ J z := by
    have hbot : g =O[𝓝[>] 0] (· ^ (-((-z - 5).re - 1))) := by
      refine (Asymptotics.isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact (Set.indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from not_lt.mpr hx.2.le) _).symm
    have hm : DifferentiableAt ℂ (mellin g) (-z - 5) :=
      mellin_differentiableAt_of_isBigO_rpow hfc htop (by simp; linarith) hbot (by linarith)
    rw [show J = fun u => mellin g (-u - 5) from funext hrep]
    have hh : DifferentiableAt ℂ (fun v : ℂ => -v - 5) z := by fun_prop
    exact DifferentiableAt.comp (g := mellin g) (f := fun v : ℂ => -v - 5) z hm hh
  have hn (z : ℂ) (hz : -5 < z.re) : ‖J z‖ ≤ C / (z.re + 5) := by
    have h := Feed1122ZetaEM4.norm_weight_int_le hw.measurable hC
      (a := -z - 6) (by simp; linarith)
    rwa [show -(-z - 6).re - 1 = z.re + 5 by simp; ring] at h
  let r := (s.re + 5) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hstrip (z : ℂ) (hz : z ∈ Metric.closedBall s r) : r ≤ z.re + 5 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have ha := (abs_re_le_norm (z - s)).trans hz
    rw [sub_re, abs_le] at ha
    dsimp only [r] at *
    linarith [ha.1]
  have hD : DiffContOnCl ℂ J (Metric.ball s r) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    exact (hd z (by linarith [hstrip z (Metric.closure_ball_subset_closedBall hz)])).differentiableWithinAt
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hD (C := C / r)
    (fun z hz => by
      have h := hstrip z (Metric.sphere_subset_closedBall hz)
      exact (hn z (by linarith)).trans
        (div_le_div_of_nonneg_left ((abs_nonneg _).trans (hC 1)) hr h))
  refine ⟨hd s hs, hn s hs, hder.trans_eq ?_⟩
  dsimp only [r]
  field_simp [show s.re + 5 ≠ 0 by linarith]
  ring

/-- On the upper box the scaled derivative of the Euler Maclaurin polynomial,
the derivative of the remainder factor and that factor have explicit norm bounds. -/
theorem regularized_zeta_em6_polynomial_bounds (w : ℂ) (h1 : 1/2 ≤ w.re)
    (h2 : w.re ≤ 17/10) (h3 : 1 ≤ w.im) (h4 : w.im ≤ 2) :
    ‖6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660‖ ≤ 22400 ∧
    ‖7 * w ^ 6 + 84 * w ^ 5 + 350 * w ^ 4 + 560 * w ^ 3 + 147 * w ^ 2 - 308 * w - 120‖ ≤ 30400 ∧
    ‖w ^ 7 + 14 * w ^ 6 + 70 * w ^ 5 + 140 * w ^ 4 + 49 * w ^ 3 - 154 * w ^ 2 - 120 * w‖ ≤ 17000 := by
  let x := w.re
  let y := w.im
  have hx : x ∈ Set.Icc 0.5 1.7 := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hy : y ∈ Set.Icc 1 2 := ⟨h3, h4⟩
  refine ⟨?_, ?_, ?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : (6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660).re =
        x * (x * (x * (x * (6 * x + 45) - 60 * y ^ 2 - 68) - 270 * y ^ 2 - 207) + y ^ 2 * (30 * y ^ 2 + 204) + 5072) + y ^ 2 * (45 * y ^ 2 + 207) + 12660 := by
      dsimp only [x, y]
      simp [pow_succ, mul_re, mul_im, add_re, sub_re]
      ring
    have him : (6 * w ^ 5 + 45 * w ^ 4 - 68 * w ^ 3 - 207 * w ^ 2 + 5072 * w + 12660).im =
        x * (x * (x * (30 * x * y + 180 * y) + y * (-60 * y ^ 2 - 204)) + y * (-180 * y ^ 2 - 414)) + y * (y ^ 2 * (6 * y ^ 2 + 68) + 5072) := by
      dsimp only [x, y]
      simp [pow_succ, mul_re, mul_im, add_im, sub_im]
      ring
    rw [hre, him]
    dyadic_interval +kernel [binSplit := 4, prec := 10]
  · apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    let u := y ^ 2
    have hu : u ∈ Set.Icc 1 4 := by
      dsimp only [u]
      dyadic_interval +kernel
    -- Collect the squared norm by powers of the real part.
    let a0 : ℝ := u * (u * (u * (u * (u * (49 * u + 2156) + 30478) + 160636) + 282569) + 130144) + 14400
    let a1 : ℝ := u * (u * (u * (u * (1176 * u + 35280) + 296352) + 710640) + 312648) + 73920
    let a2 : ℝ := u * (u * (u * (u * (294 * u + 20580) + 293608) + 1071420) + 547218) + 59584
    let a3 : ℝ := u * (u * (u * (5880 * u + 172480) + 1074080) + 962080) - 224952
    let a4 : ℝ := u * (u * (u * (735 * u + 60760) + 714420) + 1327620) - 407351
    let a5 : ℝ := u * (u * (11760 * u + 305760) + 1190112) - 71120
    let a6 : ℝ := u * (u * (980 * u + 80360) + 669928) + 363076
    let a7 : ℝ := u * (11760 * u + 235200) + 412384
    let a8 : ℝ := u * (735 * u + 49980) + 218638
    let a9 : ℝ := 5880 * u + 66640
    let a10 : ℝ := 294 * u + 11956
    let a11 : ℝ := 1176
    let a12 : ℝ := 49
    have heq : ‖7*w^6 + 84*w^5 + 350*w^4 + 560*w^3 + 147*w^2 - 308*w - 120‖^2 =
        a0 * x ^ 0 + a1 * x ^ 1 + a2 * x ^ 2 + a3 * x ^ 3 + a4 * x ^ 4 + a5 * x ^ 5 + a6 * x ^ 6 + a7 * x ^ 7 + a8 * x ^ 8 + a9 * x ^ 9 + a10 * x ^ 10 + a11 * x ^ 11 + a12 * x ^ 12 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, u, x, y]
      simp [pow_succ, mul_re, mul_im, add_re, sub_re, add_im, sub_im]
      ring
    rw [heq]
    dsimp only [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
    dyadic_interval +kernel [prec := 18]
  · rw [show w^7 + 14*w^6 + 70*w^5 + 140*w^4 + 49*w^3 - 154*w^2 - 120*w =
        (w-1)*w*(w+1)*(w+2)*(w+3)*(w+4)*(w+5) by ring]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    simp only [norm_mul, mul_pow, Complex.sq_norm, Complex.normSq_apply, ← sq]
    norm_num [add_re, sub_re, add_im, sub_im]
    dsimp only [x, y] at hx hy
    dyadic_interval +kernel [prec := 18]

/-- On the upper box the derivative of the regularized zeta function has norm
at most one. The sixth Bernoulli remainder is differentiated as a Mellin transform. -/
theorem regularized_zeta_derivative_on_upper_box (s : ℂ) (h1 : 1/2 ≤ s.re)
    (h2 : s.re ≤ 17/10) (h3 : 1 ≤ s.im) (h4 : s.im ≤ 2) :
    ‖deriv (DirichletCharacter.LFunctionTrivChar₁ 1) s‖ ≤ 1 := by
  let b := fun x : ℝ => ((Int.fract x)^6 - 3*(Int.fract x)^5 + 5/2*(Int.fract x)^4 -
      1/2*(Int.fract x)^2 + 1/42) / 360
  have hb : Continuous b :=
    ContinuousOn.comp_fract'' (f := fun y : ℝ => (y^6 - 3*y^5 + 5/2*y^4 -
      1/2*y^2 + 1/42) / 360) (by fun_prop) (by norm_num)
  let J := fun z : ℂ => ∫ x in Ioi (1 : ℝ), (b x : ℂ) * (x : ℂ)^(-z - 6)
  obtain ⟨hJd, hJ, hJ'⟩ := bounded_weight_mellin_derivative b hb
    SplitZetaEM6.abs_B6_le s (by linarith)
  change DifferentiableAt ℂ J s at hJd
  change ‖J s‖ ≤ _ at hJ
  change ‖deriv J s‖ ≤ _ at hJ'
  let U := fun z : ℂ => (z - 1)*z*(z + 1)*(z + 2)
  let V := fun z : ℂ => U z*(z + 3)*(z + 4)
  let W := fun z : ℂ => V z*(z + 5)
  let A := fun z : ℂ => (z+2)*(z+3)/12 - U z/720 + V z/30240
  let D := 6*s^5 + 45*s^4 - 68*s^3 - 207*s^2 + 5072*s + 12660
  let E := 7*s^6 + 84*s^5 + 350*s^4 + 560*s^3 + 147*s^2 - 308*s - 120
  have heq : DirichletCharacter.LFunctionTrivChar₁ 1 =ᶠ[𝓝 s]
      fun z => A z - W z / 2 * J z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (0 : ℝ) < s.re by linarith), (isOpen_lt continuous_const continuous_im).mem_nhds
      (show (0 : ℝ) < s.im by linarith)] with z hz hi
    have hz1 : z ≠ 1 := by intro he; subst z; norm_num at hi
    simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1,
      DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
    rw [SplitZetaEM6.riemannZeta_eq_EM6 hz hz1]
    dsimp only [A, U, V, W, J, b]
    field_simp [sub_ne_zero.mpr hz1] <;> ring
  have h := hasDerivAt_id s
  have hU := (((h.sub_const 1).mul h).mul (h.add_const 1)).mul (h.add_const 2)
  have hV := (hU.mul (h.add_const 3)).mul (h.add_const 4)
  have hW : HasDerivAt W E s := by
    apply (hV.mul (h.add_const 5)).congr_deriv
    dsimp [E, Pi.mul_apply]
    ring
  have hA : HasDerivAt A (D / 30240) s := by
    apply (((((h.add_const 2).mul (h.add_const 3)).div_const 12).sub
      (hU.div_const 720)).add (hV.div_const 30240)).congr_deriv
    dsimp [D, Pi.mul_apply]
    ring
  have hd := (hA.sub ((hW.div_const 2).mul hJd.hasDerivAt)).congr_of_eventuallyEq heq
  rw [hd.deriv]
  obtain ⟨hD, hE, hWn⟩ := regularized_zeta_em6_polynomial_bounds s h1 h2 h3 h4
  change ‖D‖ ≤ 22400 at hD
  change ‖E‖ ≤ 30400 at hE
  have hWn' : ‖W s‖ ≤ 17000 := by
    convert hWn using 2
    dsimp [W,V,U]
    ring
  have hjn : ‖J s‖ ≤ 1/15120 / (11/2) := hJ.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
  have hjd : ‖deriv J s‖ ≤ 4*(1/15120)/(11/2)^2 := hJ'.trans
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      ((sq_le_sq₀ (by norm_num) (by linarith)).mpr (by linarith)))
  calc
    _ ≤ ‖D / 30240‖ + ‖(E / 2) * J s + W s / 2 * deriv J s‖ := norm_sub_le _ _
    _ ≤ ‖D / 30240‖ + (‖E / 2 * J s‖ + ‖W s / 2 * deriv J s‖) :=
      add_le_add_right (norm_add_le _ _) _
    _ ≤ 22400/30240 + (30400/2*(1/15120/(11/2)) + 17000/2*(4*(1/15120)/(11/2)^2)) := by
      simp only [norm_mul, norm_div, Complex.norm_ofNat]
      gcongr
    _ ≤ _ := by norm_num

end LeanLab.HelfgottMajor
