import Mathlib
import LeanLab.Teravainen2016.Definitions

open MeasureTheory Set Filter Finset
open scoped FourierTransform Convolution Topology
namespace LeanLab.Teravainen2016.Vinogradov

private noncomputable def box (h t : ℝ) : ℝ := (Ioc (-h) h).indicator (fun _ => 1) t
private noncomputable def wave (f : ℝ → ℝ) : ℝ → ℂ := 𝓕 (fun x : ℝ => (f x : ℂ))
private noncomputable def blur (h : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2*h)⁻¹ * ∫ t in (x-h)..(x+h), f t

private theorem box_integrable (h : ℝ) : Integrable (box h) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact integrableOn_const (hs := measure_Ioc_lt_top.ne)

private theorem box_wave (h ξ : ℝ) (hh : 0 ≤ h) :
    wave (box h) ξ = ∫ t in (-h)..h, Complex.exp ((-2 * (Real.pi:ℂ)*ξ*Complex.I)*t) := by
  unfold wave
  rw [Real.fourier_real_eq_integral_exp_smul, intervalIntegral.integral_of_le (by linarith)]
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioc (-h) h
  · simp [box, ht]
    congr 1
    push_cast
    ring
  · simp [box, ht]

private theorem box_wave_zero {h : ℝ} (hh : 0 ≤ h) : wave (box h) 0 = 2*h := by
  rw [box_wave h 0 hh]
  simp; push_cast; ring

private theorem box_wave_length {h : ℝ} (hh : 0 ≤ h) (ξ : ℝ) : ‖wave (box h) ξ‖ ≤ 2*h := by
  rw [box_wave h ξ hh]
  have hf (t : ℝ) : ‖Complex.exp ((-2*(Real.pi:ℂ)*ξ*Complex.I)*t)‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
  calc _ ≤ ∫ t in (-h)..h, ‖Complex.exp ((-2*(Real.pi:ℂ)*ξ*Complex.I)*t)‖ :=
             intervalIntegral.norm_integral_le_integral_norm (by linarith)
       _ = _ := by simp only [hf,intervalIntegral.integral_const,smul_eq_mul]; ring

private theorem box_wave_decay {h ξ : ℝ} (hh : 0 ≤ h) (hξ : ξ ≠ 0) :
    ‖wave (box h) ξ‖ ≤ 1/|ξ| := by
  let c : ℂ := -2*(Real.pi:ℂ)*ξ*Complex.I
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast hξ)) Complex.I_ne_zero
  have hc' : ‖c‖ = 2*Real.pi*|ξ| := by simp [c,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have he (t : ℝ) : ‖Complex.exp (c*t)‖ = 1 := by
    rw [Complex.norm_exp]; simp [c,Complex.mul_re,Complex.mul_im]
  rw [box_wave h ξ hh]
  change ‖∫ t in (-h)..h, Complex.exp (c*t)‖ ≤ _
  rw [integral_exp_mul_complex hc,norm_div,hc']
  apply (div_le_div_iff₀ (by positivity) (abs_pos.mpr hξ)).mpr
  have hz : ‖Complex.exp (c*(h:ℂ))-Complex.exp (c*((-h:ℝ):ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [he,he]; norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hz (abs_nonneg ξ),
    mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three]) (abs_nonneg ξ)]

private theorem blur_wave {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Integrable f) (ξ : ℝ) :
    wave (blur h f) ξ = ((2*h : ℝ) : ℂ)⁻¹ * wave (box h) ξ * wave f ξ := by
  let B (t : ℝ) : ℂ := box h t
  let F (t : ℝ) : ℂ := f t
  have hc (x : ℝ) : (B ⋆[ContinuousLinearMap.mul ℂ ℂ] F) x = (∫ t in (x-h)..(x+h), f t : ℝ) := by
    unfold MeasureTheory.convolution
    rw [show x+h = x- -h by ring, ← intervalIntegral.integral_comp_sub_left (f := f) (a := -h) (b := h) x]
    rw [← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Ioc (-h) h <;> simp [B,F,box,ht]
  have heq : (fun x => (blur h f x : ℂ)) = (((2*h:ℝ):ℂ)⁻¹) • (B ⋆[ContinuousLinearMap.mul ℂ ℂ] F) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul,hc,blur,Complex.ofReal_mul, Complex.ofReal_inv]
  unfold wave
  rw [heq]
  have hsc (v : ℂ) (g : ℝ → ℂ) : 𝓕 (v • g) ξ = v * 𝓕 g ξ := by
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [hsc, Real.fourier_mul_convolution_eq (f₁:=B) (f₂:=F) (box_integrable h).ofReal hf.ofReal]
  dsimp [B,F]
  ring

private theorem blur_regular {h b : ℝ} (hh : 0 < h) {f : ℝ → ℝ} (hf : Integrable f)
    (hr : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hs : ∀ x, b < |x| → f x = 0) :
    Continuous (blur h f) ∧ Integrable (blur h f) ∧ (∀ x, 0 ≤ blur h f x ∧ blur h f x ≤ 1) ∧
    ∀ x, b+h < |x| → blur h f x = 0 := by
  have hcont : Continuous (blur h f) := by
    have hc := intervalIntegral.continuous_primitive (fun a b => hf.intervalIntegrable (a:=a) (b:=b)) 0
    have he (x : ℝ) : (∫ t in (x-h)..(x+h), f t) = (∫ t in 0..(x+h), f t) - ∫ t in 0..(x-h), f t := by
      linarith [intervalIntegral.integral_add_adjacent_intervals (a:=0) (b:=x-h) (c:=x+h) hf.intervalIntegrable hf.intervalIntegrable]
    unfold blur
    simp_rw [he]
    exact continuous_const.mul ((hc.comp (continuous_id.add continuous_const)).sub (hc.comp (continuous_id.sub continuous_const)))
  have hsupport (x : ℝ) (hx : b+h < |x|) : blur h f x = 0 := by
    unfold blur
    have hz : (∫ t in (x-h)..(x+h), f t) = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      apply hs
      rcases ht with ⟨h1,h2⟩
      rcases lt_abs.mp hx with hx|hx
      · exact lt_abs.mpr (Or.inl (by linarith))
      · exact lt_abs.mpr (Or.inr (by linarith))
    rw [hz, mul_zero]
  refine ⟨hcont, hcont.integrable_of_hasCompactSupport ?_, ?_, hsupport⟩
  · apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro t ht
    change t ∈ Icc (-(b+h)) (b+h)
    exact abs_le.mp (le_of_not_gt (fun hb => ht (hsupport t hb)))
  · intro x
    have hl : x-h ≤ x+h := by linarith
    constructor
    · exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hl (fun t _ => (hr t).1))
    · unfold blur
      rw [inv_mul_le_iff₀ (by positivity)]
      have h := intervalIntegral.integral_mono_on hl hf.intervalIntegrable (intervalIntegrable_const) (fun t _ => (hr t).2)
      simp at h
      linarith


/-- A positive frequency tail of order two costs at most twice the reciprocal cutoff. -/
private theorem positive_tail (u : ℕ → ℝ) (hu : Summable u) (hu0 : ∀ n, 0 ≤ u n)
    {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (hzero : ∀ n : ℕ, (n:ℝ) ≤ R → u n = 0)
    (hbound : ∀ n : ℕ, R < n → u n ≤ A/(n:ℝ)^2) : ∑' n, u n ≤ 2*A/R := by
  let L := ⌊R⌋₊+1
  have hL : R < (L:ℝ) := by simpa [L] using Nat.lt_floor_add_one R
  have hL0 : 0 < (L:ℝ) := hR.trans hL
  have hsplit := hu.sum_add_tsum_nat_add L
  have hfirst : ∑ i ∈ range L, u i = 0 := sum_eq_zero fun i hi =>
    hzero i ((show (i:ℝ) ≤ ⌊R⌋₊ by exact_mod_cast (show i ≤ ⌊R⌋₊ by have := mem_range.mp hi; dsimp [L] at this; omega)).trans (Nat.floor_le hR.le))
  rw [hfirst,zero_add] at hsplit
  rw [← hsplit]
  have hpartial (k : ℕ) : ∑ i ∈ range k, u (i+L) ≤ 2*A/(L:ℝ)-2*A/(k+L:ℕ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hkl : R < ((k+L:ℕ):ℝ) := hL.trans_le (by exact_mod_cast (show L ≤ k+L by omega))
      have hk1 : (1:ℝ) ≤ (k+L:ℕ) := by exact_mod_cast (by dsimp [L]; omega : 1 ≤ k+L)
      have hb := hbound (k+L) hkl
      have htel : A/((k+L:ℕ):ℝ)^2 ≤ 2*A/(k+L:ℕ) - 2*A/(k+1+L:ℕ) := by
        push_cast at hk1 ⊢
        field_simp
        nlinarith [mul_nonneg hA (sub_nonneg.mpr hk1), mul_nonneg (show 0 ≤ (k:ℝ)+L by positivity) (mul_nonneg hA (sub_nonneg.mpr hk1))]
      linarith
  have ht := ((summable_nat_add_iff L).mpr hu).hasSum.tendsto_sum_nat
  apply le_trans (le_of_tendsto ht (Eventually.of_forall fun k => (hpartial k).trans (sub_le_self _ (by positivity))))
  exact div_le_div_of_nonneg_left (by positivity) hR hL.le

private theorem integer_tail {c : ℤ → ℂ} (hc : Summable fun n => ‖c n‖)
    {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A) (h : ∀ r : ℤ, R < |(r:ℝ)| → ‖c r‖ ≤ A/|(r:ℝ)|^2) :
    ∑' r : ℤ, (if R < |(r:ℝ)| then ‖c r‖ else 0) ≤ 4*A/R := by
  let f (r : ℤ) := if R < |(r:ℝ)| then ‖c r‖ else 0
  have hf₀ (r : ℤ) : 0 ≤ f r := by dsimp [f]; split_ifs <;> positivity
  have hf : Summable f := Summable.of_nonneg_of_le hf₀ (fun i => by dsimp [f]; split_ifs <;> simp) hc
  have hnat := summable_int_iff_summable_nat_and_neg.mp hf
  have hpos (σ : ℤ) (hσ : |σ| = 1) (hu : Summable fun n : ℕ => f (σ*n)) :
      ∑' n : ℕ, f (σ*n) ≤ 2*A/R := by
    apply positive_tail _ hu (fun n => hf₀ _) hR hA
    · intro n hn
      have hb : |((σ*n:ℤ):ℝ)| = n := by rw [Int.cast_mul,abs_mul, ← Int.cast_abs, hσ]; simp
      simp only [f,hb,if_neg hn.not_gt]
    · intro n hn
      have hb : |((σ*n:ℤ):ℝ)| = n := by rw [Int.cast_mul,abs_mul, ← Int.cast_abs, hσ]; simp
      have hr : R < |((σ*n:ℤ):ℝ)| := hb ▸ hn
      dsimp only [f]
      rw [if_pos hr, ← hb]
      exact h _ hr
  have H₁ := hpos 1 (by decide) (by simpa using hnat.1)
  have H₂ := hpos (-1) (by decide) (by simpa using hnat.2)
  have hsum := hf.hasSum.nat_add_neg
  have hz : f 0 = 0 := by simp [f,hR.not_gt,hR.le]
  simp [hz] at hsum
  change ∑' r, f r ≤ _
  rw [← hsum.tsum_eq, hnat.1.tsum_add hnat.2]
  simp at H₁ H₂
  exact (add_le_add H₁ H₂).trans_eq (by ring)



private theorem spline (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (n : ℕ) :
    ∃ f : ℝ → ℝ, Integrable f ∧ (0 < n → Continuous f) ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      (∀ x, a+n*h < |x| → f x = 0) ∧
      ∀ ξ, wave f ξ = wave (box a) ξ * ((2*h:ℝ)⁻¹ * wave (box h) ξ)^n := by
  induction n with
  | zero =>
    refine ⟨box a,box_integrable _,by omega,?_,?_,by simp⟩
    · intro x
      by_cases hx : x ∈ Ioc (-a) a <;> simp [box,hx]
    · intro x hx
      have hn : x ∉ Ioc (-a) a := fun ht => by
        have h := abs_le.mpr ⟨ht.1.le,ht.2⟩
        simp at hx
        linarith
      simp [box,hn]
  | succ n ih =>
    obtain ⟨f,hf,_,hr,hs,hw⟩ := ih
    obtain ⟨hg,hgi,hgr,hgs⟩ := blur_regular hh hf hr hs
    refine ⟨blur h f,hgi,fun _ => hg,hgr,?_,?_⟩
    · intro x hx
      apply hgs
      push_cast at hx
      linarith
    · intro ξ
      rw [blur_wave hh hf,hw,pow_succ]
      push_cast
      ring

private theorem periodize {f : ℝ → ℝ} (hc : Continuous f) {η : ℝ} (hη : η < 1)
    (hs : ∀ x, η/2 < |x| → f x = 0)
    (hF : Summable fun n : ℤ => ‖wave f n‖) (t : ℝ) :
    (f (t - round t) : ℂ) =
      ∑' n : ℤ, wave f n * Complex.exp (2*Real.pi*Complex.I*n*t) := by
  let F (x : ℝ) : ℂ := f x
  have hcompact : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    intro x hx
    change x ∈ Icc (-(η/2)) (η/2)
    apply abs_le.mp
    exact le_of_not_gt (fun h => hx (by dsimp [F]; rw [hs _ h]; simp))
  have hz := hasCompactSupport_iff_eventuallyEq.mp hcompact
  rw [coclosedCompact_eq_cocompact] at hz
  have hO : F =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [hz] with x hx
    rw [hx]; simp
  have H := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (f:=F) (Complex.continuous_ofReal.comp hc) (by norm_num : (1:ℝ)<2) hO hF.of_norm t
  have hun (n : ℤ) (hne : n ≠ -round t) : F (t+n) = 0 := by
    have hdist := abs_sub_round t
    have hn : 1 ≤ |((n+round t:ℤ):ℝ)| := by
      exact_mod_cast (show 1 ≤ |n+round t| by apply Int.one_le_abs; omega)
    have hle : |((n+round t:ℤ):ℝ)| ≤ |t+n| + |t-round t| := by
      rw [Int.cast_add, show (n:ℝ)+round t = (t+n)-(t-round t) by ring]
      exact abs_sub _ _
    dsimp [F]
    rw [hs _ (by linarith)]
    simp
  rw [tsum_eq_single (-round t) hun] at H
  simpa [F,wave,fourier_coe_apply,sub_eq_add_neg] using H

private theorem coeff_summable {f : ℝ → ℝ} {A : ℝ}
    (h : ∀ n : ℤ, n ≠ 0 → ‖wave f n‖ ≤ A/|(n:ℝ)|^2) :
    Summable fun n : ℤ => ‖wave f n‖ := by
  have hs := (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2)).mul_left A
  apply Summable.of_norm_bounded_eventually hs
  filter_upwards [eventually_cofinite_ne (0:ℤ)] with n hn
  simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),Real.rpow_neg (abs_nonneg _),
    Real.rpow_two,div_eq_mul_inv] using h n hn


private theorem blur_parameter (η C : ℝ) (hη : 0 < η) (hη1 : η < 1) (hC : 2 ≤ C) :
    ∃ n : ℕ, let h := η/(4*(n+2:ℕ))
      ∀ x : ℝ, η⁻¹*Real.log η⁻¹^C < x →
        (n = 0 ∧ η/h^2 ≤ 64 * Real.exp 128) ∨
        (2 ≤ h*x ∧ η/h^2*((1/2:ℝ)^n) ≤ 3200) := by
  let L := Real.log η⁻¹
  have hI : 0 < η⁻¹ := inv_pos.mpr hη
  have hL : 0 < L := Real.log_pos ((one_lt_inv₀ hη).mpr hη1)
  have hExp : Real.exp L = η⁻¹ := Real.exp_log hI
  by_cases hlow : L ≤ 128
  · refine ⟨0, fun x _ => Or.inl ⟨rfl,?_⟩⟩
    have hbound := Real.exp_le_exp.mpr hlow
    rw [hExp] at hbound
    norm_num
    calc η / (η / 8)^2 = 64*η⁻¹ := by field_simp; ring
         _ ≤ _ := by gcongr
  · let n := ⌈8*L⌉₊
    refine ⟨n,?_⟩
    dsimp only
    intro x hx
    right
    let h := η/(4*(n+2:ℕ))
    change 2 ≤ h*x ∧ η/h^2*(1/2:ℝ)^n ≤ 3200
    have hLo : 8*L ≤ (n:ℝ) := Nat.le_ceil _
    have hHi : (n:ℝ) ≤ 8*L+1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hbig : 128 < L := lt_of_not_ge hlow
    have hLC : L^2 ≤ L^C := by rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) hC
    have hlen : 8*((n:ℝ)+2) ≤ L^2 := by nlinarith [mul_nonneg (show 0 ≤ L-128 by linarith) hL.le]
    constructor
    · dsimp [h]
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      push_cast
      change η⁻¹ * L^C < x at hx
      have h := mul_le_mul_of_nonneg_left hx.le hη.le
      rw [← mul_assoc,mul_inv_cancel₀ hη.ne',one_mul] at h
      linarith
    · have hn2 : ((n:ℝ)+2)^2 ≤ 100*L^2 := by
        have hn' : (n:ℝ)+2 ≤ 10*L := by linarith
        nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)+2) hn' 2]
      have hpoly := Real.pow_div_factorial_le_exp L hL.le 2
      norm_num at hpoly
      have hden : Real.exp (2*L) ≤ (2:ℝ)^n := by
        rw [← Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num),Real.exp_le_exp]
        have hl2 := Real.log_two_gt_d9
        nlinarith [mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ Real.log 2 by linarith) (Nat.cast_nonneg n)]
      rw [show 2*L = L+L by ring,Real.exp_add,hExp] at hden
      have hηpow : (1/2:ℝ)^n ≤ η^2 := by
        rw [one_div,inv_pow]
        rw [← inv_inv (η^2), inv_le_inv₀ (by positivity) (by positivity),← inv_pow]
        nlinarith only [hden]
      have hsize : ((n:ℝ)+2)^2*η ≤ 200 := by
        rw [hExp] at hpoly
        have hraw : ((n:ℝ)+2)^2 ≤ 200*η⁻¹ := by linarith
        calc _ ≤ (200*η⁻¹)*η := mul_le_mul_of_nonneg_right hraw hη.le
             _ = _ := by field_simp
      have hfac : η/h^2 * η^2 = 16*(((n:ℝ)+2)^2*η) := by
        dsimp [h]
        push_cast
        field_simp
        ring
      exact (mul_le_mul_of_nonneg_left hηpow (by positivity)).trans (by rw [hfac]; linarith)


/-- The compact periodic cutoff used at the start of Section 11, pages 44 to 45.
Repeated box averages preserve its mean and give the stated absolute Fourier tail. -/
theorem vinogradov_cutoff (C : ℝ) (hC : 2 ≤ C) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ η : ℝ, 0 < η → η < 1 →
      ∃ (χ₀ : ℝ → ℝ) (c : ℤ → ℂ),
        (∀ t, 0 ≤ χ₀ t ∧ χ₀ t ≤ 1) ∧
        (∀ t, η / 2 < distInt t → χ₀ t = 0) ∧
        c 0 = 0 ∧ Summable (fun r => ‖c r‖) ∧
        (∀ t, (χ₀ t : ℂ) = ((η / 2 : ℝ) : ℂ) + ∑' r : ℤ, c r * Complex.exp (2 * Real.pi * Complex.I * r * t)) ∧
        (∀ r, ‖c r‖ ≤ A₀ * η) ∧
        (∑' r : ℤ, (if η⁻¹ * Real.log η⁻¹ ^ C < |(r : ℝ)| then ‖c r‖ else 0)) ≤
          A₀ / (η⁻¹ * Real.log η⁻¹ ^ C) := by
  let A := 3200 + 64*Real.exp 128
  have hA : 3200 ≤ A := by dsimp [A]; linarith [Real.exp_pos 128]
  refine ⟨4*A, by positivity, ?_⟩
  intro η hη hη1
  let R := η⁻¹ * Real.log η⁻¹ ^ C
  have hR : 0 < R := mul_pos (inv_pos.mpr hη) (Real.rpow_pos_of_pos (Real.log_pos ((one_lt_inv₀ hη).mpr hη1)) _)
  obtain ⟨n,H⟩ := blur_parameter η C hη hη1 hC
  let h := η/(4*(n+2:ℕ))
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨f,_,hfc,hr,hs,hw⟩ := spline (η/4) h (by positivity) hh (n+2)
  have hs' (t : ℝ) (ht : η/2 < |t|) : f t = 0 := by
    apply hs
    have he : η/4+((n+2:ℕ):ℝ)*h = η/2 := by dsimp [h]; field_simp; ring
    rwa [he]
  let b (x : ℝ) := ‖((2*h:ℝ)⁻¹ : ℂ)*wave (box h) x‖
  have hb (x : ℝ) : b x ≤ 1 := by
    dsimp only [b]
    rw [norm_mul, norm_inv,Complex.norm_real,Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_le_iff₀ (by positivity)]
    simpa using box_wave_length hh.le x
  have hbdec {x : ℝ} (hx : x ≠ 0) : b x ≤ 1/(h*|x|) := by
    dsimp only [b]
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    have hd := box_wave_decay hh.le hx
    calc _ ≤ (2*h)⁻¹*(1/|x|) := mul_le_mul_of_nonneg_left hd (by positivity)
         _ ≤ _ := by rw [inv_mul_eq_div,div_div]; apply one_div_le_one_div_of_le (by positivity); nlinarith [mul_pos hh (abs_pos.mpr hx)]
  have hn (x : ℝ) : ‖wave f x‖ ≤ η * b x^(n+2) := by
    rw [hw,norm_mul,norm_pow]
    simp only [Complex.ofReal_inv]
    change ‖wave (box (η/4)) x‖ * b x^(n+2) ≤ _
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
    exact (box_wave_length (show 0 ≤ η/4 by positivity) x).trans (by linarith)
  have hd {x : ℝ} (hx : x ≠ 0) : ‖wave f x‖ ≤ η/h^2 * (b x)^n / |x|^2 := by
    apply (hn x).trans
    rw [pow_add]
    have hq := pow_le_pow_left₀ (norm_nonneg _) (hbdec hx) 2
    calc _ ≤ η*(b x^n*(1/(h*|x|))^2) := by gcongr
         _ = _ := by ring
  have hf0 : wave f 0 = (η/2:ℝ) := by
    rw [hw,box_wave_zero (by positivity),box_wave_zero hh.le]
    have he : (((2*h:ℝ)⁻¹:ℝ):ℂ)*(2*(h:ℂ)) = 1 := by
      push_cast
      field_simp [hh.ne']
    rw [he,one_pow,mul_one]
    push_cast
    ring
  have hsumm : Summable fun r : ℤ => ‖wave f r‖ := by
    apply coeff_summable (A:=η/h^2)
    intro r hr
    have hx : (r:ℝ) ≠ 0 := by exact_mod_cast hr
    apply (hd hx).trans
    have hbpow : (b r)^n ≤ 1 := pow_le_one₀ (norm_nonneg _) (hb r)
    gcongr
    exact mul_le_of_le_one_right (by positivity) hbpow
  let c (r : ℤ) := if r = 0 then 0 else wave f r
  have hc_le r : ‖c r‖ ≤ ‖wave f r‖ := by simp [c]; split_ifs <;> simp
  have hsc := Summable.of_nonneg_of_le (fun r => norm_nonneg (c r)) hc_le hsumm
  refine ⟨fun t => f (t-round t), c, fun t => hr _, fun t ht => hs' _ ht, by simp [c], hsc, ?_, ?_, ?_⟩
  · intro t
    let e (r : ℤ) := Complex.exp (2*Real.pi*Complex.I*r*t)
    have he (r : ℤ) : ‖e r‖ = 1 := by dsimp only [e]; rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
    have hsc' : Summable (fun r => c r * e r) := by
      apply Summable.of_norm
      simpa only [norm_mul,he,mul_one] using hsc
    have heq (r : ℤ) : wave f r * e r = (if r=0 then ((η/2:ℝ):ℂ) else 0) + c r*e r := by
      by_cases h : r=0
      · subst r; simp [e,c,hf0]
      · simp [c,h]
    have hper := periodize (hfc (by omega)) hη1 hs' hsumm t
    change _ = ∑' r : ℤ, wave f r * e r at hper
    rw [hper]
    simp_rw [heq]
    rw [Summable.tsum_add _ hsc']
    · simp [e]
    · exact (hasSum_ite_eq _ _).summable
  · intro r
    apply (hc_le r).trans ((hn r).trans ?_)
    have hh₁ : (b r)^(n+2) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hb r)
    nlinarith [mul_le_mul_of_nonneg_left hh₁ hη.le, mul_le_mul_of_nonneg_right (show 1 ≤ 4*A by linarith) hη.le]
  · apply integer_tail hsc hR (by positivity)
    intro r hcut
    have hx : (r:ℝ) ≠ 0 := abs_pos.mp (hR.trans hcut)
    apply (hc_le r).trans ((hd hx).trans ?_)
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rcases H |(r:ℝ)| hcut with ⟨hz,hsmall⟩|⟨hlarge,hsize⟩
    · rw [hz,pow_zero,mul_one]
      exact hsmall.trans (by dsimp [A]; linarith)
    · have hb' : b r ≤ 1/2 := (hbdec hx).trans (one_div_le_one_div_of_le (by norm_num) hlarge)
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb' n) (by positivity)).trans (hsize.trans hA)

#print axioms vinogradov_cutoff
end LeanLab.Teravainen2016.Vinogradov
