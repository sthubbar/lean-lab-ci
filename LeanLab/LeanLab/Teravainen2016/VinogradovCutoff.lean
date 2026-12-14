/-
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import LeanLab.Teravainen2016.DyadicApproxSplit
open MeasureTheory FourierTransform Set
open scoped FourierTransform Convolution
namespace LeanLab.Teravainen2016

/-- The continuous seed for the Section 11 cutoff has mean exactly half
the width and leaves room inside the support for convolution. Page 44. -/
theorem cutoff_seed {η : ℝ} (hη : 0 < η) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, 3*η/8 < |x| → f x = 0) ∧ (∫ x, f x) = η/2 := by
  let φ : ContDiffBump (0:ℝ) := ⟨η/4,3*η/8,by positivity,by linarith⟩
  have hvol : volume.real (Metric.closedBall (0:ℝ) φ.rIn) = η/2 := by
    rw [Real.closedBall_eq_Icc,Real.volume_real_Icc]
    dsimp [φ]
    rw [max_eq_left (by linarith)]
    ring
  refine ⟨fun x => (η/2)*φ.normed volume x,?_,?_,?_,?_⟩
  · exact continuous_const.mul (φ.continuous_normed)
  · intro x
    refine ⟨mul_nonneg (by positivity) (φ.nonneg_normed x),?_⟩
    have h := φ.normed_le_div_measure_closedBall_rIn volume x
    rw [hvol] at h
    calc _ ≤ (η/2)*(1/(η/2)) := mul_le_mul_of_nonneg_left h (by positivity)
         _ = 1 := by field_simp
  · intro x hx
    have h : x ∉ Function.support (φ.normed volume) := by
      rw [φ.support_normed_eq,Metric.mem_ball,Real.dist_eq,sub_zero]
      exact not_lt.mpr hx.le
    simp [Function.notMem_support.mp h]
  · rw [integral_const_mul,φ.integral_normed,mul_one]

/-- A unit mass interval average of radius a has Fourier multiplier at most
one and at most the reciprocal of a times the absolute frequency. This is
the elementary box estimate used in the cutoff on page 44. -/
theorem cutoff_box_multiplier {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℝ, Integrable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x, a < |x| → g x = 0) ∧ (∫ x, g x) = 1 ∧
      ∀ u : ℝ, u ≠ 0 →
        ‖𝓕 (fun x => (g x:ℂ)) u‖ ≤ min 1 (1/(a*|u|)) := by
  let S := Set.Ioc (-a) a
  let g := S.indicator (fun _ : ℝ => (2*a)⁻¹)
  have hv : volume.real S = 2*a := by
    rw [Real.volume_real_Ioc,max_eq_left (by linarith)]
    ring
  have hmass : (∫ x, g x) = 1 := by
    rw [show g = S.indicator (fun _ : ℝ => (2*a)⁻¹) from rfl,integral_indicator_const _ measurableSet_Ioc,hv,smul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hg (x : ℝ) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ => by positivity) _
  refine ⟨g,integrable_indicator_iff measurableSet_Ioc |>.mpr (integrableOn_const (measure_Ioc_lt_top).ne),hg,?_,hmass,?_⟩
  · intro x hx
    apply Set.indicator_of_notMem
    intro h
    exact (not_le.mpr hx) (abs_le.mpr ⟨h.1.le,h.2⟩)
  · intro u hu
    refine le_min ?_ ?_
    · apply (Real.norm_fourier_le_integral_norm _ _).trans
      simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hg _)] using hmass.le
    let c := ((-2*Real.pi*u:ℝ):ℂ)*Complex.I
    have hc : c ≠ 0 := by dsimp [c];exact mul_ne_zero (by exact_mod_cast mul_ne_zero (by positivity : -2*Real.pi ≠ 0) hu) Complex.I_ne_zero
    have hform : 𝓕 (fun x => (g x:ℂ)) u =
        (((2*a)⁻¹:ℝ):ℂ)*((Complex.exp (c*a)-Complex.exp (c*((-a:ℝ):ℂ)))/c) := by
      rw [Real.fourier_real_eq_integral_exp_smul,← integral_exp_mul_complex hc,
        intervalIntegral.integral_of_le (by linarith : -a ≤ a),← integral_const_mul,
        ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ S
      · change x ∈ Set.Ioc (-a) a at hx
        simp only [g,S,Set.indicator_of_mem hx,smul_eq_mul]
        rw [mul_comm]
        congr 2
        dsimp [c]
        push_cast
        ring
      · change x ∉ Set.Ioc (-a) a at hx
        simp [g,S,hx]
    have hnorm (x:ℝ) : ‖Complex.exp (c*x)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [c,Complex.mul_re,Complex.mul_im]
    have hcnorm : ‖c‖ = 2*Real.pi*|u| := by
      simp [c,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    rw [hform,norm_mul,norm_div,hcnorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    calc _ ≤ (2*a)⁻¹*(2/(2*Real.pi*|u|)) := by
            gcongr
            exact (norm_sub_le _ _).trans (by rw [hnorm,hnorm];norm_num)
         _ ≤ _ := by
           have hu' := abs_pos.mpr hu
           field_simp
           nlinarith [Real.pi_gt_three]

/-- Iterated averaging by boxes preserves the integral and the bounds zero
and one. Each averaging adds its radius to the support and one multiplier
to the Fourier transform. Teräväinen, page 44, the Vinogradov cutoff. -/
theorem cutoff_iterated_boxes {η a : ℝ} (hη : 0 < η) (ha : 0 < a) (k : ℕ) :
    ∃ f : ℝ → ℝ, Continuous f ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, 3*η/8+k*a < |x| → f x = 0) ∧ (∫ x, f x) = η/2 ∧
      ∀ u : ℝ, u ≠ 0 → ‖𝓕 (fun x => (f x:ℂ)) u‖ ≤
        (η/2)*(min 1 (1/(a*|u|)))^k := by
  obtain ⟨g,hgi,hg,hgs,hgm,hgF⟩ := cutoff_box_multiplier ha
  induction k with
  | zero =>
    obtain ⟨f,hfc,hf,hfs,hfm⟩ := cutoff_seed hη
    refine ⟨f,hfc,hf,by simpa using hfs,hfm,?_⟩
    intro u _
    apply (Real.norm_fourier_le_integral_norm _ _).trans
    simpa only [pow_zero,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hf _).1] using hfm.le
  | succ k ih =>
    obtain ⟨f,hfc,hf,hfs,hfm,hF⟩ := ih
    let s := 3*η/8+k*a
    have hcp : HasCompactSupport f := by
      apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s:=Set.Icc (-s) s)
      apply closure_minimal _ isClosed_Icc
      intro x hx
      exact abs_le.mp (le_of_not_gt (fun h => hx (hfs x h)))
    have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hcp
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
    let f' := g ⋆ f
    have hcont : Continuous f' := hcp.continuous_convolution_right L hgi.locallyIntegrable hfc
    have hex := hcp.convolutionExists_right L hgi.locallyIntegrable hfc
    refine ⟨f',hcont,?_,?_,?_,?_⟩
    · intro x
      change 0 ≤ ∫ t, g t*f (x-t) ∧ (∫ t, g t*f (x-t)) ≤ 1
      refine ⟨integral_nonneg (fun t => mul_nonneg (hg t) (hf _).1),?_⟩
      rw [← hgm]
      exact integral_mono (hex x) hgi (fun t => mul_le_of_le_one_right (hg t) (hf _).2)
    · intro x hx
      change (∫ t, g t*f (x-t)) = 0
      apply integral_eq_zero_of_ae
      filter_upwards [] with t
      by_cases ht : a < |t|
      · simp [hgs t ht]
      · have he : s < |x-t| := by
          have h := abs_add_le (x-t) t
          rw [sub_add_cancel] at h
          push_cast at hx
          dsimp [s]
          nlinarith
        simp [hfs _ he]
    · simpa [f',L,hgm,hfm] using integral_convolution (μ:=volume) (ContinuousLinearMap.lsmul ℝ ℝ) hgi hfi
    · intro u hu
      have hfun : (fun x => (f' x:ℂ)) =
          (fun x => (g x:ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (f x:ℂ)) := by
        funext x
        change (↑(∫ t, g t*f (x-t)):ℂ) = ∫ t, (g t:ℂ)*(f (x-t):ℂ)
        simpa only [Complex.ofReal_mul] using (integral_complex_ofReal (f:=fun t => g t*f (x-t))).symm
      rw [hfun,Real.fourier_mul_convolution_eq (f₁:=fun x => (g x:ℂ)) (f₂:=fun x => (f x:ℂ)) hgi.ofReal hfi.ofReal u,norm_mul,pow_succ]
      calc
        _ ≤ min 1 (1/(a*|u|))*((η/2)*(min 1 (1/(a*|u|)))^k) :=
          mul_le_mul (hgF u hu) (hF u hu) (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- A continuous real cutoff supported in an arc shorter than one can be
periodized without overlap. Poisson summation gives its pointwise Fourier
expansion with the prescribed constant term. Teräväinen, page 44. -/
theorem cutoff_periodization {η : ℝ} (hη : η < 1) {f : ℝ → ℝ} (hc : Continuous f)
    (hs : ∀ x, η/2 < |x| → f x = 0) (hm : (∫ x, f x) = η/2)
    (hF : Summable fun n : ℤ => ‖𝓕 (fun x => (f x:ℂ)) (n:ℝ)‖) (t : ℝ) :
    (f (t-round t):ℂ) = ((η/2:ℝ):ℂ) +
      ∑' n : ℤ, (if n=0 then 0 else 𝓕 (fun x => (f x:ℂ)) (n:ℝ)) *
        Complex.exp (2*Real.pi*Complex.I*n*t) := by
  classical
  let g := fun x : ℝ => (f x:ℂ)
  have hcp : HasCompactSupport g := by
    apply isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s:=Set.Icc (-(η/2)) (η/2))
    apply closure_minimal _ isClosed_Icc
    intro x hx
    exact abs_le.mp (le_of_not_gt (fun h => hx (by simp [g,hs x h])))
  have hdec : Asymptotics.IsBigO (Filter.cocompact ℝ) g (fun x : ℝ => |x|^(-(2:ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 0
    rw [← Filter.coclosedCompact_eq_cocompact]
    filter_upwards [hasCompactSupport_iff_eventuallyEq.mp hcp] with x hx
    simp [hx]
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (Complex.continuous_ofReal.comp hc) (by norm_num : (1:ℝ)<2) hdec hF.of_norm t
  have hleft : ∑' n : ℤ, g (t+n) = g (t-round t) := by
    rw [tsum_eq_single (-round t)]
    · simp [sub_eq_add_neg]
    · intro n hn
      have hn' : n+round t ≠ 0 := fun h => hn (by omega)
      have hnabs : (1:ℝ) ≤ |(n:ℝ)+(round t:ℝ)| := by exact_mod_cast (show (1:ℤ) ≤ |n+round t| from (Int.add_one_le_iff).mpr (abs_pos.mpr hn'))
      have hh := abs_sub (t+n) (t-(round t:ℝ))
      rw [show t+n-(t-round t)=(n:ℝ)+round t by ring] at hh
      have ht := abs_sub_round t
      simp [g,hs (t+n) (by linarith)]
  have h0 : 𝓕 g (0:ℝ) = ((η/2:ℝ):ℂ) := by
    simp [Real.fourier_real_eq_integral_exp_smul,g]
    rw [integral_complex_ofReal,hm];push_cast;rfl
  change (∑' n : ℤ, g (t+n)) = _ at hp
  rw [hleft] at hp
  have hsum : Summable (fun n : ℤ => 𝓕 g (n:ℝ)*fourier n (t:UnitAddCircle)) := by
    apply Summable.of_norm
    simpa only [norm_mul,_root_.fourier_apply,Circle.norm_coe,mul_one] using hF
  change g (t-round t) = _
  rw [hp]
  change (∑' n : ℤ, 𝓕 g (n:ℝ)*_root_.fourier n (t:UnitAddCircle)) = _
  rw [hsum.tsum_eq_add_tsum_ite 0]
  simp only [Int.cast_zero,h0,_root_.fourier_zero,mul_one]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn]
  · simp [hn,g]

/-- A variable number of interval averages gives the logarithmic tail
threshold of the Vinogradov cutoff on page 44 of Teräväinen. -/
theorem cutoff_smoothing_order {C : ℝ} (hC : 2 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ x : ℝ, 0 < x → ∃ k : ℕ,
      (8*((k:ℝ)+2))^2 * Real.exp (2*x) * x^C *
        (min 1 (8*((k:ℝ)+2)/x^C))^k ≤ K := by
  obtain ⟨U,hU⟩ := Filter.eventually_atTop.mp
    ((tendsto_exp_mul_div_rpow_atTop (C+2) 2 (by norm_num)).eventually_ge_atTop (88^2:ℝ))
  let T := max 200 U
  have hT : (0:ℝ) < T := (by norm_num : (0:ℝ)<200).trans_le (le_max_left _ _)
  refine ⟨max 1 (256*Real.exp (2*T)*T^C),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx
  by_cases h : x < T
  · refine ⟨0,le_trans ?_ (le_max_right _ _)⟩
    norm_num
    gcongr
  · have hxT : T ≤ x := le_of_not_gt h
    have hx200 := (le_max_left 200 U).trans hxT
    have hx1 : 1 ≤ x := by linarith
    let k := ⌈8*x⌉₊
    have hk : 8*x ≤ (k:ℝ) := Nat.le_ceil _
    have hk' : (k:ℝ) < 8*x+1 := Nat.ceil_lt_add_one (by positivity)
    have hk8 : 8*((k:ℝ)+2) ≤ 88*x := by linarith
    have hxC : x^2 ≤ x^C := by
      simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hx1 hC
    have hxCp := Real.rpow_pos_of_pos hx C
    have hsmall : min 1 (8*((k:ℝ)+2)/x^C) ≤ 1/2 :=
      (min_le_right _ _).trans ((div_le_iff₀ hxCp).mpr (by nlinarith [mul_nonneg hx.le (show 0 ≤ x-200 by linarith)]))
    have hpow := pow_le_pow_left₀ (by positivity) hsmall k
    have he : (1/2:ℝ)^k ≤ Real.exp (-4*x) := by
      rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<1/2),Real.exp_le_exp]
      rw [Real.log_div one_ne_zero (by norm_num),Real.log_one,zero_sub]
      have hl : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg k)]
    have hpoly := (le_div_iff₀ (Real.rpow_pos_of_pos hx (C+2))).mp (hU x ((le_max_right _ _).trans hxT))
    rw [Real.rpow_add hx,Real.rpow_two] at hpoly
    refine ⟨k,le_trans ?_ (le_max_left _ _)⟩
    calc
      _ ≤ (88*x)^2 * Real.exp (2*x) * x^C * Real.exp (-4*x) := by
        gcongr
        exact hpow.trans he
      _ = (88^2*x^C*x^2)*Real.exp (-(2*x)) := by
        rw [show 88^2*x^C*x^2*Real.exp (-(2*x)) =
          (88*x)^2*x^C*(Real.exp (2*x)*Real.exp (-4*x)) by
            rw [← Real.exp_add];ring_nf]
        ring
      _ ≤ Real.exp (2*x)*Real.exp (-(2*x)) :=
        mul_le_mul_of_nonneg_right (by linarith : 88^2*x^C*x^2 ≤ Real.exp (2*x)) (by positivity)
      _ = 1 := by rw [← Real.exp_add];simp

/-- Two box factors give absolute summability. The remaining factors give
a uniform bound on the sum over integer frequencies above R. Page 44. -/
theorem cutoff_frequency_tail {a R M : ℝ} (ha : 0 < a) (hR : 0 < R) (hM : 0 ≤ M)
    (k : ℕ) {c : ℤ → ℂ} (h0 : c 0 = 0) (hc : ∀ n : ℤ, n ≠ 0 →
      ‖c n‖ ≤ M*(min 1 (1/(a*|(n:ℝ)|)))^(k+2)) :
    Summable (fun n => ‖c n‖) ∧
      (∑' n : ℤ, if R < |(n:ℝ)| then ‖c n‖ else 0) ≤
        M*(1/a)^2*(min 1 (1/(a*R)))^k * ∑' n : ℤ, 1/(n:ℝ)^2 := by
  let S := fun n : ℤ => 1/(n:ℝ)^2
  have hS : Summable S := Real.summable_one_div_int_pow.mpr (by decide)
  have hpos (n:ℤ) : 0 ≤ S n := by dsimp [S];positivity
  let D := M*(1/a)^2
  let U := min 1 (1/(a*R))
  have hU : 0 ≤ U := le_min zero_le_one (by positivity)
  have hpoint (n:ℤ) (hn:n≠0) : ‖c n‖ ≤
      (min 1 (1/(a*|(n:ℝ)|)))^k * (D*S n) := by
    let A := min 1 (1/(a*|(n:ℝ)|))
    have hA : 0 ≤ A := le_min zero_le_one (by positivity)
    have habs : 0 < |(n:ℝ)| := abs_pos.mpr (by exact_mod_cast hn)
    calc
      _ ≤ M*A^(k+2) := hc n hn
      _ = A^k*(M*A^2) := by rw [pow_add];ring
      _ ≤ A^k*(M*(1/(a*|(n:ℝ)|))^2) := by gcongr;exact min_le_right _ _
      _ = _ := by simp only [D,S,A,div_pow,one_pow,mul_pow,sq_abs];ring
  have hall (n:ℤ) : ‖c n‖ ≤ D*S n := by
    by_cases hn : n=0
    · subst n;simp [h0,S,D]
    exact (hpoint n hn).trans (mul_le_of_le_one_left
      (mul_nonneg (mul_nonneg hM (sq_nonneg _)) (hpos n))
      (pow_le_one₀ (le_min zero_le_one (by positivity)) (min_le_left _ _)))
  have hsum := Summable.of_nonneg_of_le (fun n => norm_nonneg (c n)) hall (hS.mul_left D)
  have htail (n : ℤ) : (if R < |(n:ℝ)| then ‖c n‖ else 0) ≤ (D*U^k)*S n := by
    split_ifs with h
    · have hn : n ≠ 0 := by rintro rfl;norm_num at h;linarith
      calc
        _ ≤ _ := hpoint n hn
        _ ≤ U^k*(D*S n) := by
          gcongr
          exact min_le_min_left _ (one_div_le_one_div_of_le (mul_pos ha hR) (mul_le_mul_of_nonneg_left h.le ha.le))
        _ = _ := by ring
    · exact mul_nonneg (mul_nonneg (mul_nonneg hM (sq_nonneg _)) (pow_nonneg hU _)) (hpos n)
  refine ⟨hsum,?_⟩
  have hfiltered : Summable fun n : ℤ => if R < |(n:ℝ)| then ‖c n‖ else 0 :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) htail (hS.mul_left _)
  simpa [D,U,S,tsum_mul_left] using hfiltered.tsum_le_tsum htail (hS.mul_left _)

/-- The compactly supported periodic cutoff in Section 11 of Teräväinen,
page 44. Its Fourier tail is uniform at the stated logarithmic threshold. -/
theorem vinogradov_cutoff_proved : type_of% @leaf_vinogradov_cutoff_S11 := by
  classical
  intro C hC
  obtain ⟨K,hK,HK⟩ := cutoff_smoothing_order hC
  let S := ∑' n : ℤ, 1/(n:ℝ)^2
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  let A := max 1 (K*S)
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A,zero_lt_one.trans_le hA,?_⟩
  intro η hη hη1
  let x := Real.log η⁻¹
  have hx : 0 < x := Real.log_pos ((one_lt_inv₀ hη).mpr hη1)
  have hxC := Real.rpow_pos_of_pos hx C
  have hex : Real.exp x = η⁻¹ := Real.exp_log (inv_pos.mpr hη)
  obtain ⟨k,hk⟩ := HK x hx
  let m := 8*((k:ℝ)+2)
  have hm : 0 < m := by dsimp [m];positivity
  let a := η/m
  let R := η⁻¹*x^C
  have ha : 0 < a := div_pos hη hm
  have hR : 0 < R := mul_pos (inv_pos.mpr hη) hxC
  obtain ⟨f,hcont,hf,hsupp,hmean,hfreq⟩ := cutoff_iterated_boxes hη ha (k+2)
  have hrad : 3*η/8+((k+2:ℕ):ℝ)*a = η/2 := by
    dsimp [a,m];push_cast;field_simp;ring
  rw [hrad] at hsupp
  let c := fun n : ℤ => if n=0 then 0 else 𝓕 (fun x => (f x:ℂ)) (n:ℝ)
  have hc0 : c 0 = 0 := by simp [c]
  have hc (n:ℤ) (hn:n≠0) : ‖c n‖ ≤ (η/2)*(min 1 (1/(a*|(n:ℝ)|)))^(k+2) := by
    simpa [c,hn] using hfreq n (by exact_mod_cast hn)
  obtain ⟨habs,htail⟩ := cutoff_frequency_tail ha hR (by positivity : 0 ≤ η/2) k hc0 hc
  have habs' : Summable fun n : ℤ => ‖𝓕 (fun x => (f x:ℂ)) (n:ℝ)‖ := by
    apply habs.congr_cofinite
    filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
    simp [c,hn]
  refine ⟨fun t => f (t-round t),c,fun t => hf _,fun t ht => hsupp _ ht,hc0,habs,
    fun t => cutoff_periodization hη1 hcont hsupp hmean habs' t,?_,?_⟩
  · intro n
    by_cases hn : n=0
    · subst n;rw [hc0,norm_zero];positivity
    calc
      _ ≤ _ := hc n hn
      _ ≤ η/2 := mul_le_of_le_one_right (by positivity) (pow_le_one₀
        (le_min zero_le_one (by positivity)) (min_le_left _ _))
      _ ≤ A*η := by nlinarith [mul_le_mul_of_nonneg_right hA hη.le]
  · apply htail.trans
    change (η/2)*(1/a)^2*(min 1 (1/(a*R)))^k*S ≤ A/R
    apply (le_div_iff₀ hR).mpr
    have hratio : 1/(a*R) = m/x^C := by dsimp [a,R];field_simp
    have hcost : (η/2)*(1/a)^2*R = m^2*Real.exp (2*x)*x^C/2 := by
      rw [show 2*x=x+x by ring,Real.exp_add,hex]
      dsimp [a,R]
      field_simp
    rw [hratio]
    calc
      _ = ((η/2)*(1/a)^2*R)*(min 1 (m/x^C))^k*S := by ring
      _ = (m^2*Real.exp (2*x)*x^C*(min 1 (m/x^C))^k)*S/2 := by rw [hcost];ring
      _ ≤ (K*S)/2 := by gcongr
      _ ≤ A := (by nlinarith [mul_nonneg hK.le hS] : K*S/2 ≤ K*S).trans (le_max_right _ _)

/-- The hybrid lower bound in display 11.1 implies the dyadic approximation
with its polynomially shrinking width on page 44 of Teräväinen. -/
theorem dyadic_approximation_from_hybrid (H : type_of% @leaf_lower_bound_11_1) :
    type_of% @paper_dyadic_approximation_input := by
  classical
  intro ξ hξ hξ0 κ θ hθ0 hθ1 X
  obtain ⟨C, hC, hB⟩ := H ξ hξ hξ0 κ θ hθ0 hθ1
  obtain ⟨A₀, hA₀, hA⟩ := vinogradov_cutoff_proved C hC
  obtain ⟨δ₀, hδ₀, hN⟩ := hB A₀ hA₀
  obtain ⟨N, hXN, hsum⟩ := hN X
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hXN
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hη0 : 0 < (N : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by linarith) _
  have hη1 : (N : ℝ) ^ (-θ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by linarith)
  obtain ⟨χ₀, c, h01, hsupp, hc0, hsum_c, hexp, hcη, htail⟩ := hA _ hη0 hη1
  have hlow := hsum χ₀ c h01 hsupp hc0 hsum_c hexp hcη htail
  have hpos : 0 < δ₀ * (N : ℝ) ^ (-θ) * N / Real.log N ^ ((3 : ℝ) / 2) := by
    have hlog : 0 < Real.log N := Real.log_pos hN1
    have : 0 < Real.log N ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hlog _
    positivity
  have hne : ∃ p ∈ (Finset.Ioc N (2 * N)).filter InP, χ₀ (ξ * p + κ) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hlow
    linarith
  obtain ⟨p, hp, hχ⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨N, p, le_trans (max_le_max (by norm_num) le_rfl) hXN, hp.1.1.le, hp.1.2, hp.2, ?_⟩
  by_contra hd
  exact hχ (hsupp _ (lt_of_not_ge hd))

/-- Teräväinen, Theorem 1.4 on page 2. The Section 11 hybrid sieve estimate
is sufficient for the original prime approximation rate. -/
theorem theorem14_from_hybrid (H : type_of% @leaf_lower_bound_11_1) : Theorem14 :=
  theorem14_of_dyadic_input (dyadic_approximation_from_hybrid H)

/-- The example on page 45 of Teräväinen uses six to the fourth power.
The affine form is amenable and the common divisor in Hypothesis 6.4 is
four. Reading the superscript as the second digit fails Definition 3.1. -/
theorem section11_affine_modulus :
    Amenable ((6:ℤ)^4) 5 ∧ Int.gcd (5-1) ((6:ℤ)^4) = 4 ∧ ¬ Amenable 64 5 := by
  refine ⟨⟨by norm_num,by norm_num,⟨-259,1,by norm_num⟩,?_,2,0,0,by norm_num,by norm_num,by norm_num⟩,
    by decide,?_⟩
  · intro p hp h4 hp3 _ hd
    have h : p ∣ 4 := by exact_mod_cast (show (p:ℤ) ∣ 4 by simpa using hd)
    have hle := Nat.le_of_dvd (by decide : 0 < 4) h
    omega
  · exact fun h => (by norm_num : ¬ (6:ℤ)^3 ∣ 64) h.2.1

end LeanLab.Teravainen2016

namespace LeanLab.Teravainen2016.Vinogradov

/-- Name used by the task782 twins for the Section 11 cutoff, page 44. -/
theorem vinogradov_cutoff : type_of% @leaf_vinogradov_cutoff_S11 :=
  vinogradov_cutoff_proved

end LeanLab.Teravainen2016.Vinogradov
