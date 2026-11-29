import LeanLab.HelfgottMajor.RiemannSiegelTheta715
import LeanLab.PNTPort.StrongPNT.ResidueCalcOnRectangles
import LeanLab.PNTPort.StrongPNT.ZetaConj
import Mathlib

/-! The folded path of Helfgott book page 73. AI wrote this Lean code. -/

namespace LeanLab.HelfgottMajor.Backlund715
open Complex Real MeasureTheory intervalIntegral
open scoped Interval ComplexConjugate

/-- Reflection across the critical line folds the upper rectangle onto its right hand path. -/
theorem rectangle_fold {F : ℂ → ℂ} (T : ℝ)
    (href : ∀ z, F (1 - conj z) = -conj (F z))
    (hreal : ∀ x : ℝ, conj (F x) = F x)
    (htop : Continuous (fun x : ℝ => F (x + (T : ℂ) * I))) :
    (RectangleIntegral F (⟨-1, 0⟩ : ℂ) (⟨2, T⟩ : ℂ)).im =
      2 * ((∫ y in (0 : ℝ)..T, F (2 + (y : ℂ) * I) * I) -
        ∫ x in (1 / 2 : ℝ)..2, F (x + (T : ℂ) * I)).im := by
  let A := ∫ x in (1 / 2 : ℝ)..2, F (x + (T : ℂ) * I)
  let B := ∫ y in (0 : ℝ)..T, F (2 + (y : ℂ) * I)
  have href' (x y : ℝ) : F (((1 - x : ℝ) : ℂ) + y * I) = -conj (F (x + y * I)) := by
    convert href ((x : ℂ) + y * I) using 2
    push_cast
    simp
    ring
  have hl : (∫ x in (-1 : ℝ)..(1/2 : ℝ), F (x + (T : ℂ) * I)) = -conj A := by
    have h := intervalIntegral.integral_comp_sub_left (a := (1/2 : ℝ)) (b := 2)
      (fun x : ℝ => F (x + (T : ℂ) * I)) 1
    rw [show (1:ℝ)-2 = -1 by norm_num, show (1:ℝ)-1/2 = 1/2 by norm_num] at h
    rw [← h]
    simp_rw [href', intervalIntegral.integral_neg, intervalIntegral_conj]
    rfl
  have ht : HIntegral F (-1) 2 T = -conj A + A := by
    unfold HIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (htop.intervalIntegrable (-1) (1/2)) (htop.intervalIntegrable (1/2) 2), hl]
  have hv : (∫ y in (0 : ℝ)..T, F (-1 + (y : ℂ) * I)) = -conj B := by
    have h (y : ℝ) : F (-1 + (y : ℂ) * I) = -conj (F (2 + (y : ℂ) * I)) := by
      convert href' 2 y using 2
      norm_num
    simp_rw [h, intervalIntegral.integral_neg, intervalIntegral_conj]
    rfl
  have hb : (HIntegral F (-1) 2 0).im = 0 := by
    have h : conj (HIntegral F (-1) 2 0) = HIntegral F (-1) 2 0 := by
      simp only [HIntegral, ofReal_zero, zero_mul, add_zero, ← intervalIntegral_conj]
      simp_rw [hreal]
    have := congrArg im h
    simp only [conj_im] at this
    linarith
  change (HIntegral F (-1) 2 0 - HIntegral F (-1) 2 T + VIntegral F 2 0 T -
    VIntegral F (-1) 0 T).im = _
  rw [ht]
  simp only [VIntegral, ofReal_neg, ofReal_one, ofReal_ofNat, smul_eq_mul, hv,
    intervalIntegral.integral_mul_const, show (∫ y in (0 : ℝ)..T, F (2 + (y : ℂ) * I)) = B from rfl,
    sub_im, add_im, mul_im, I_re, I_im, conj_im, conj_re, neg_im, neg_re]
  dsimp [A, B] at *
  simp only [hb, zero_mul, mul_zero, one_mul, mul_one]
  ring
/-- Change of argument along the path from two to the critical line. -/
noncomputable def pathIm (F : ℂ → ℂ) (T : ℝ) : ℝ :=
  ((∫ y in (0 : ℝ)..T, F (2 + (y : ℂ) * I) * I) -
    ∫ x in (1 / 2 : ℝ)..2, F (x + (T : ℂ) * I)).im

/-- A primitive on both segments gives the change from its initial to its final value. -/
theorem pathIm_of_primitive (F G : ℂ → ℂ) (T : ℝ)
    (hv : ∀ y : ℝ, HasDerivAt G (F (2 + (y : ℂ) * I)) (2 + (y : ℂ) * I))
    (hh : ∀ x : ℝ, HasDerivAt G (F (x + (T : ℂ) * I)) (x + (T : ℂ) * I))
    (cv : Continuous (fun y : ℝ => F (2 + (y : ℂ) * I)))
    (ch : Continuous (fun x : ℝ => F (x + (T : ℂ) * I))) :
    pathIm F T = (G ((1 / 2 : ℂ) + T * I) - G 2).im := by
  have hvc (y : ℝ) : HasDerivAt (fun u : ℝ => G (2 + (u : ℂ) * I))
      (F (2 + (y : ℂ) * I) * I) y := by
    have h := ((hasDerivAt_id (y : ℂ)).mul_const I).const_add (2 : ℂ)
    simpa using ((hv y).comp (y : ℂ) h).comp_ofReal
  have hhc (x : ℝ) : HasDerivAt (fun u : ℝ => G (u + (T : ℂ) * I))
      (F (x + (T : ℂ) * I)) x := by
    simpa using ((hh x).comp (x : ℂ) ((hasDerivAt_id _).add_const ((T : ℂ) * I))).comp_ofReal
  unfold pathIm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hvc x) ?_,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hhc x) ?_]
  · simp
  · exact ch.intervalIntegrable _ _
  · exact (cv.mul continuous_const).intervalIntegrable _ _

/-- The factor s times s minus one changes its argument by pi on the two segments. -/
theorem pathIm_poles {T : ℝ} (hT : 0 < T) :
    pathIm (fun z => z⁻¹ + (z - 1)⁻¹) T = Real.pi := by
  let G (z : ℂ) := Complex.log z + Complex.log (z - 1)
  have hd (z : ℂ) (h1 : z ∈ slitPlane) (h2 : z - 1 ∈ slitPlane) :
      HasDerivAt G (z⁻¹ + (z - 1)⁻¹) z := by
    simpa [G, Function.comp_def, Pi.add_def] using (hasDerivAt_log h1).add ((hasDerivAt_log h2).comp z ((hasDerivAt_id z).sub_const 1))
  have hv (y : ℝ) : (2 + (y : ℂ) * I) ∈ slitPlane ∧ (2 + (y : ℂ) * I) - 1 ∈ slitPlane := by
    constructor <;> apply Or.inl <;> simp
  have hh (x : ℝ) : ((x : ℂ) + T * I) ∈ slitPlane ∧ ((x : ℂ) + T * I) - 1 ∈ slitPlane := by
    constructor <;> apply Or.inr <;> simpa using hT.ne'
  have hc {g : ℝ → ℂ} (hg : Continuous g)
      (h : ∀ x, g x ∈ slitPlane ∧ g x - 1 ∈ slitPlane) :
      Continuous (fun x => (g x)⁻¹ + (g x - 1)⁻¹) :=
    (hg.inv₀ fun x => slitPlane_ne_zero (h x).1).add
      ((hg.sub continuous_const).inv₀ fun x => slitPlane_ne_zero (h x).2)
  rw [pathIm_of_primitive _ G T (fun y => hd _ (hv y).1 (hv y).2)
    (fun x => hd _ (hh x).1 (hh x).2) (hc (by fun_prop) hv) (hc (by fun_prop) hh)]
  let z := (1/2 : ℂ) + T * I
  have hsub : z - 1 = -conj z := by apply Complex.ext <;> norm_num [z]
  have him : (conj z).im < 0 := by simpa [z] using hT
  have harg : z.arg ≠ Real.pi := by
    intro he
    have hx := (arg_eq_pi_iff.mp he).1
    norm_num [z] at hx
  have hbase : (G 2).im = 0 := by
    simp [G, Complex.log_im, show (2:ℂ)-1 = 1 by norm_num]
  change (G z - G 2).im = _
  rw [sub_im, hbase, sub_zero]
  simp only [G, add_im, Complex.log_im, hsub, arg_neg_eq_arg_add_pi_of_im_neg him,
    arg_conj, if_neg harg]
  ring

private theorem pathIm_eq_left {F : ℂ → ℂ} (T : ℝ)
    (hr : RectangleIntegral F (⟨1/2,0⟩ : ℂ) (⟨2,T⟩ : ℂ) = 0)
    (hb : ∀ x : ℝ, conj (F x) = F x) :
    pathIm F T = (I * ∫ y in (0:ℝ)..T, F ((1/2 : ℂ) + y * I)).im := by
  have hb0 : (HIntegral F (1/2) 2 0).im = 0 := by
    have h : conj (HIntegral F (1/2) 2 0) = HIntegral F (1/2) 2 0 := by
      simp only [HIntegral, ofReal_zero, zero_mul, add_zero, ← intervalIntegral_conj]
      simp_rw [hb]
    have h' := congrArg im h
    simp only [conj_im] at h'
    linarith
  change HIntegral F (1/2) 2 0 - HIntegral F (1/2) 2 T + VIntegral F 2 0 T -
    VIntegral F (1/2) 0 T = 0 at hr
  have h := congrArg im hr
  simp only [sub_im, add_im, hb0, zero_im, HIntegral, VIntegral, smul_eq_mul,
    ofReal_ofNat, ofReal_div, ofReal_one] at h
  unfold HIntegral at hb0
  unfold pathIm
  rw [intervalIntegral.integral_mul_const, mul_comm _ I, sub_im]
  linarith

/-- The gamma and pi factors on the right hand path give the integral definition of theta. -/
theorem pathIm_gamma (T : ℝ) :
    pathIm (fun z => logDeriv Complex.Gamma (z / 2) / 2 - (Real.log Real.pi : ℂ) / 2) T =
      BookZeroS1127b.rsTheta T := by
  let F (z : ℂ) := logDeriv Complex.Gamma (z / 2) / 2 - (Real.log Real.pi : ℂ) / 2
  have hG {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gamma z := by
    exact DifferentiableOn.analyticAt (s := {w : ℂ | 0 < w.re})
      (fun w hw => (hasDerivAt_Gamma_of_re_pos hw).differentiableAt.differentiableWithinAt)
      ((isOpen_re_gt 0).mem_nhds hz)
  have hF {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ F z := by
    have hh : 0 < (z/2).re := by simpa using half_pos hz
    have h := hG hh
    have hd : DifferentiableAt ℂ (logDeriv Complex.Gamma) (z/2) :=
      h.deriv.differentiableAt.div h.differentiableAt (Gamma_ne_zero_of_re_pos hh)
    exact ((hd.comp z (by fun_prop)).div_const 2).sub_const _
  have hc (z : ℂ) : logDeriv Complex.Gamma (conj z) = conj (logDeriv Complex.Gamma z) := by
    have he : Complex.Gamma = (fun w => conj (Complex.Gamma (conj w))) := by funext w; simp [Gamma_conj]
    have hd : deriv Complex.Gamma (conj z) = conj (deriv Complex.Gamma z) := by
      conv_lhs => rw [he]
      exact deriv_conj_conj' Complex.Gamma z
    simp [logDeriv_apply, hd, Gamma_conj]
  change pathIm F T = _
  rw [pathIm_eq_left]
  · have hcont : Continuous (fun y : ℝ => F ((1/2:ℂ) + y * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro y
      apply ContinuousAt.comp (g := F) (f := fun y : ℝ => (1/2:ℂ) + y*I)
      · exact (hF (by norm_num)).continuousAt
      · fun_prop
    rw [mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
    change RCLike.re (∫ y in (0:ℝ)..T, F ((1/2 : ℂ) + y * I)) = _
    rw [← intervalIntegral_re (hcont.intervalIntegrable 0 T)]
    have harg (y : ℝ) : ((1/2 : ℂ) + y*I)/2 = 1/4 + ((y/2 : ℝ) : ℂ)*I := by push_cast; ring
    have hval (y : ℝ) : RCLike.re (F ((1/2 : ℂ) + y*I)) =
        (logDeriv Complex.Gamma (1/4 + ((y/2 : ℝ) : ℂ)*I)).re/2 - Real.log Real.pi/2 := by
      change (F _).re = _
      dsimp only [F]
      rw [harg]
      simp
    simp_rw [hval]
    unfold BookZeroS1127b.rsTheta
    rw [intervalIntegral.integral_sub _ intervalIntegrable_const, intervalIntegral.integral_const]
    · simp; ring
    · have hi := ((continuous_re.comp hcont).add (continuous_const (y := Real.log Real.pi/2))).intervalIntegrable (μ := volume) 0 T
      convert hi using 1
      funext y
      have hv := hval y
      change (F _).re = _ at hv
      dsimp
      linarith
  · apply HolomorphicOn.vanishesOnRectangle (U := {z : ℂ | 0 < z.re})
      (fun z hz => (hF hz).differentiableWithinAt)
    intro z hz
    have hx : z.re ∈ Set.uIcc (1/2 : ℝ) 2 := hz.1
    rw [Set.uIcc_of_le (by norm_num)] at hx
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hx.1
  · intro x
    simp only [F, map_sub, map_div₀, map_ofNat, conj_ofReal, ← hc]

end LeanLab.HelfgottMajor.Backlund715
