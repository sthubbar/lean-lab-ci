import Mathlib
import LeanLab.HelfgottMajor.ZetaLineEMN1129

/-! Low zeta zeros from the finite Euler Maclaurin expansion.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor
open Complex Set HurwitzZeta
open scoped ComplexConjugate

set_option maxHeartbeats 1200000

/-- The sine combination in the imaginary part of the five term Euler
Maclaurin expression is negative on the last half unit before height fourteen. -/
theorem zeta_five_sine_bound (t a b c : ℝ) (hl : 13.5 ≤ t) (hu : t ≤ 14)
    (ha : a ∈ Icc 0.7070 0.7072) (hb : b ∈ Icc 0.5773 0.5774)
    (hc : c ∈ Icc 0.22 0.23) :
    -a*Real.sin (t*Real.log 2) - b*Real.sin (t*Real.log 3) -
      0.5*Real.sin (t*Real.log 4) - c*Real.sin (t*Real.log 5) ≤ -0.119 := by
  let l₂ := Real.log 2
  let l₃ := Real.log 3
  let l₄ := Real.log 4
  let l₅ := Real.log 5
  have hl₂ : l₂ ∈ Icc 0.69314 0.69315 :=
    ⟨by dsimp [l₂]; linarith [Real.log_two_gt_d9], by dsimp [l₂]; linarith [Real.log_two_lt_d9]⟩
  have hl₃ : l₃ ∈ Icc 1.09861 1.09862 :=
    ⟨by dsimp [l₃]; linarith [Real.log_three_gt_d9], by dsimp [l₃]; linarith [Real.log_three_lt_d9]⟩
  have hl₄ : l₄ ∈ Icc 1.38628 1.38630 := by
    have h : l₄ = 2*l₂ := by dsimp [l₄,l₂]; rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]; norm_num
    rw [h]; constructor <;> linarith [hl₂.1,hl₂.2]
  have hl₅ : l₅ ∈ Icc 1.60943 1.60944 :=
    ⟨by dsimp [l₅]; linarith [Real.log_five_gt_d9], by dsimp [l₅]; linarith [Real.log_five_lt_d9]⟩
  have hpi : Real.pi ∈ Icc 3.141592 3.141593 := ⟨Real.pi_gt_d6.le, Real.pi_lt_d6.le⟩
  let y := 14-t
  have hy : y ∈ Icc 0 0.5 := ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  let d₂ := 14*l₂-3*Real.pi
  have hd₂ : d₂ ∈ Icc (0.279) (0.2795) := by
    dsimp only [d₂]
    clear_value l₂
    dyadic_interval +kernel [prec := 20]
  have hd₂t : d₂-l₂*y = t*Real.log 2-3*Real.pi := by dsimp [d₂,l₂,y]; ring
  let d₃ := 14*l₃-5*Real.pi
  have hd₃ : d₃ ∈ Icc (-0.3276) (-0.3271) := by
    dsimp only [d₃]
    clear_value l₃
    dyadic_interval +kernel [prec := 20]
  have hd₃t : d₃-l₃*y = t*Real.log 3-5*Real.pi := by dsimp [d₃,l₃,y]; ring
  let d₄ := 14*l₄-6*Real.pi
  have hd₄ : d₄ ∈ Icc (0.5583) (0.5588) := by
    dsimp only [d₄]
    clear_value l₄
    dyadic_interval +kernel [prec := 20]
  have hd₄t : d₄-l₄*y = t*Real.log 4-6*Real.pi := by dsimp [d₄,l₄,y]; ring
  let d₅ := 14*l₅-7*Real.pi
  have hd₅ : d₅ ∈ Icc (0.5407) (0.5412) := by
    dsimp only [d₅]
    clear_value l₅
    dyadic_interval +kernel [prec := 20]
  have hd₅t : d₅-l₅*y = t*Real.log 5-7*Real.pi := by dsimp [d₅,l₅,y]; ring
  let p := fun z : ℝ => 6*z - z^3
  have hpoly :
      a*(p (d₂-l₂*y)) + b*(p (d₃-l₃*y)) + (-0.5)*(p (d₄-l₄*y)) + c*(p (d₅-l₅*y)) ≤ -0.806 := by
    let C0 := a*(p d₂) + b*(p d₃) + (-0.5)*(p d₄) + c*(p d₅)
    let C1 := a*((3*d₂^2-6)*l₂) + b*((3*d₃^2-6)*l₃) + (-0.5)*((3*d₄^2-6)*l₄) + c*((3*d₅^2-6)*l₅)
    let C2 := a*(-3*d₂*l₂^2) + b*(-3*d₃*l₃^2) + (-0.5)*(-3*d₄*l₄^2) + c*(-3*d₅*l₅^2)
    let C3 := a*(l₂^3) + b*(l₃^3) + (-0.5)*(l₄^3) + c*(l₅^3)
    have he : a*(p (d₂-l₂*y)) + b*(p (d₃-l₃*y)) + (-0.5)*(p (d₄-l₄*y)) + c*(p (d₅-l₅*y)) =
        C0 + y*(C1 + y*(C2+y*C3)) := by dsimp [C0,C1,C2,C3,p]; ring
    rw [he]
    have hC0 : C0 ≤ (-0.806) := by
      dsimp only [C0,p]
      clear_value d₂ d₃ d₄ d₅ l₂ l₃ l₄ l₅
      dyadic_interval +kernel [prec := 18]
    have hC1 : C1 ≤ (-4.5) := by
      dsimp only [C1,p]
      clear_value d₂ d₃ d₄ d₅ l₂ l₃ l₄ l₅
      dyadic_interval +kernel [prec := 18]
    have hC2 : C2 ≤ (2.5) := by
      dsimp only [C2,p]
      clear_value d₂ d₃ d₄ d₅ l₂ l₃ l₄ l₅
      dyadic_interval +kernel [prec := 18]
    have hC3 : C3 ≤ (2.0) := by
      dsimp only [C3,p]
      clear_value d₂ d₃ d₄ d₅ l₂ l₃ l₄ l₅
      dyadic_interval +kernel [prec := 18]
    have h3 : y*C3 ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hC3 hy.1
      linarith [hy.2]
    have h2 : y*(C2+y*C3) ≤ 1.75 := by
      have h := mul_le_mul_of_nonneg_left (show C2+y*C3 ≤ 3.5 by linarith) hy.1
      linarith [hy.2]
    have h1 := mul_nonpos_of_nonneg_of_nonpos hy.1 (show C1+y*(C2+y*C3) ≤ 0 by linarith)
    linarith
  have hsin (z : ℝ) (hz : |z| ≤ 0.89) : |6*Real.sin z - p z| ≤ 0.034 := by
    have h := Real.sin_bound (show |z| ≤ 1 by linarith)
    have he : 6*Real.sin z - p z = 6*(Real.sin z - (z-z^3/6)) := by dsimp [p]; ring
    rw [he,abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
    have hu' := pow_le_pow_left₀ (abs_nonneg z) hz 5
    linarith
  have hs2 := hsin (d₂-l₂*y) (by
    clear_value d₂ l₂ y
    dyadic_interval +kernel [prec := 16])
  have hangle2 : Real.sin (d₂-l₂*y) = -Real.sin (t*Real.log 2) := by
    rw [hd₂t]
    have h := Real.sin_sub_nat_mul_pi (t*Real.log 2) 3
    norm_num at h
    exact h
  rw [hangle2,abs_le] at hs2
  have hs3 := hsin (d₃-l₃*y) (by
    clear_value d₃ l₃ y
    dyadic_interval +kernel [prec := 16])
  have hangle3 : Real.sin (d₃-l₃*y) = -Real.sin (t*Real.log 3) := by
    rw [hd₃t]
    have h := Real.sin_sub_nat_mul_pi (t*Real.log 3) 5
    norm_num at h
    exact h
  rw [hangle3,abs_le] at hs3
  have hs4 := hsin (d₄-l₄*y) (by
    clear_value d₄ l₄ y
    dyadic_interval +kernel [prec := 16])
  have hangle4 : Real.sin (d₄-l₄*y) = Real.sin (t*Real.log 4) := by
    rw [hd₄t]
    have h := Real.sin_sub_nat_mul_pi (t*Real.log 4) 6
    norm_num at h
    exact h
  rw [hangle4,abs_le] at hs4
  have hs5 := hsin (d₅-l₅*y) (by
    clear_value d₅ l₅ y
    dyadic_interval +kernel [prec := 16])
  have hangle5 : Real.sin (d₅-l₅*y) = -Real.sin (t*Real.log 5) := by
    rw [hd₅t]
    have h := Real.sin_sub_nat_mul_pi (t*Real.log 5) 7
    norm_num at h
    exact h
  rw [hangle5,abs_le] at hs5
  have e2 := mul_le_mul_of_nonneg_left hs2.2 (show 0 ≤ a by linarith [ha.1])
  have e3 := mul_le_mul_of_nonneg_left hs3.2 (show 0 ≤ b by linarith [hb.1])
  have e5 := mul_le_mul_of_nonneg_left hs5.2 (show 0 ≤ c by linarith [hc.1])
  linarith [hs4.1, ha.2, hb.2, hc.2]

/-- The imaginary part of the five term Euler Maclaurin main expression stays
below minus six hundredths on the critical line from height 13.5 to 14. -/
theorem zeta_five_main_im_upper (t : ℝ) (hl : 13.5 ≤ t) (hu : t ≤ 14) :
    let s : ℂ := 1/2 + (t:ℂ)*I
    let F := 5/(s-1) + 1/2 + s/60 - s*(s+1)*(s+2)/90000
    (1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s)*F).im ≤ -0.064 := by
  let s : ℂ := 1/2 + (t:ℂ)*I
  let F := 5/(s-1) + 1/2 + s/60 - s*(s+1)*(s+2)/90000
  change (1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s)*F).im ≤ _
  let a := fun n : ℝ => n^(-(1/2 : ℝ))
  have ha (n : ℝ) (hn : 0 < n) : 0 < a n ∧ (a n)^2 * n = 1 := by
    have h := Real.sq_sqrt hn.le
    dsimp [a]
    rw [Real.rpow_neg hn.le, ← Real.sqrt_eq_rpow]
    refine ⟨by positivity, ?_⟩
    field_simp
    linarith
  have hamp (n L H : ℝ) (hn : 0 < n) (hL : 0 ≤ L) (hH : 0 ≤ H)
      (h1 : L^2*n ≤ 1) (h2 : 1 ≤ H^2*n) : a n ∈ Icc L H := by
    obtain ⟨hp, he⟩ := ha n hn
    constructor
    · apply (sq_le_sq₀ hL hp.le).mp
      exact (mul_le_mul_iff_left₀ hn).mp (h1.trans he.ge)
    · apply (sq_le_sq₀ hp.le hH).mp
      exact (mul_le_mul_iff_left₀ hn).mp (he.le.trans h2)
  have a2 := hamp 2 0.7070 0.7072 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a3 := hamp 3 0.5773 0.5774 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a5 := hamp 5 0.4472 0.4473 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a4 : a 4 = 0.5 := (hamp 4 0.5 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.antisymm
    (hamp 4 0.5 0.5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
  let D := t^2+0.25
  have hD : 0 < D := by dsimp [D]; positivity
  have hre : F.re = (-2.5)/D + 0.5 + 0.5/60 - (1.875-4.5*t^2)/90000 := by
    dsimp [F, s, D]
    norm_num [div_re, mul_re, mul_im, sub_re, add_re, sub_im, add_im, Complex.normSq_apply]
    ring
  have him : F.im = (-5*t)/D + t/60 - (5.75*t-t^3)/90000 := by
    dsimp [F,s,D]
    norm_num [div_im, mul_re, mul_im, sub_re, add_re, sub_im, add_im, Complex.normSq_apply]
    ring
  have hFr : F.re ∈ Icc 0.5 0.51 := by
    rw [hre]
    constructor <;> apply (le_of_sub_nonneg ?_)
    all_goals
      apply (mul_nonneg_iff_of_pos_right hD).mp
      field_simp [hD.ne']
      dsimp only [D]
      generalize ht : t - 13.5 = y
      have ht' : t = y+13.5 := by linarith
      have hy : y ∈ Icc 0 0.5 := ⟨by linarith, by linarith⟩
      rw [ht']
      ring_nf
      apply (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 2)).mp
      ring_nf
      dyadic_interval +kernel [prec := 16]
  have hFi : |F.im| ≤ 0.12 := by
    rw [him,abs_le]
    constructor <;> apply (le_of_sub_nonneg ?_)
    all_goals
      apply (mul_nonneg_iff_of_pos_right hD).mp
      field_simp [hD.ne']
      dsimp only [D]
      generalize ht : t - 13.5 = y
      have ht' : t = y+13.5 := by linarith
      have hy : y ∈ Icc 0 0.5 := ⟨by linarith, by linarith⟩
      rw [ht']
      ring_nf
      apply (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 2)).mp
      ring_nf
      dyadic_interval +kernel [prec := 16]
  have hc : a 5*F.re ∈ Icc 0.22 0.23 := by
    constructor
    · linarith [mul_le_mul a5.1 hFr.1 (by norm_num) (ha 5 (by norm_num)).1.le]
    · linarith [mul_le_mul a5.2 hFr.2 (by linarith [hFr.1]) (by norm_num)]
  have he := zeta_five_sine_bound t (a 2) (a 3) (a 5*F.re) hl hu a2 a3 hc
  have cl : |a 5 * Real.cos (t*Real.log 5) * F.im| ≤ 0.054 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (ha 5 (by norm_num)).1.le]
    have hcos := Real.abs_cos_le_one (t*Real.log 5)
    have hh : a 5 * |Real.cos (t*Real.log 5)| ≤ 0.4473 * 1 :=
      mul_le_mul a5.2 hcos (abs_nonneg _) (by norm_num)
    exact (mul_le_mul hh hFi (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hval (n : ℕ) (hn : 0 < n) :
      (((n:ℂ)^(-s)).re = a n * Real.cos (t*Real.log n)) ∧
      (((n:ℂ)^(-s)).im = -a n * Real.sin (t*Real.log n)) := by
    have h := ZetaLineEMN1129.cpow_neg_line (x := n) (by exact_mod_cast hn) t
    rw [Complex.ofReal_natCast] at h
    change _ ∧ _
    rw [show (n:ℂ)^(-s) = _ from h]
    simp only [a, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, mul_one, sub_zero, zero_sub, add_zero, zero_add, mul_neg, neg_mul, neg_zero, and_true]
  have h₂ := hval 2 (by norm_num)
  have h₃ := hval 3 (by norm_num)
  have h₄ := hval 4 (by norm_num)
  have h₅ := hval 5 (by norm_num)
  norm_num only [Nat.cast_ofNat] at h₂ h₃ h₄ h₅
  rw [add_im, add_im, add_im, add_im, one_im, mul_im,
    h₂.2, h₃.2, h₄.2, h₅.1, h₅.2]
  linarith [le_of_abs_le cl]

/-- Zeta has no critical line zero on the closed interval from height 13.5
to height fourteen. The five term remainder is below 0.064. -/
theorem zeta_critical_line_nonzero_thirteen_half_fourteen {t : ℝ} (hl : 13.5 ≤ t) (hu : t ≤ 14) :
    riemannZeta (1/2 + (t:ℂ)*I) ≠ 0 := by
  let s : ℂ := 1/2 + (t:ℂ)*I
  have hx : s.re = 1/2 := by simp [s]
  have ht : s.im = t := by simp [s]
  have hs0 : s ≠ 0 := by intro h; rw [h,zero_re] at hx; norm_num at hx
  have hs1 : s ≠ 1 := by intro h; rw [h,one_re] at hx; norm_num at hx
  apply ZetaLineEMN1129.riemannZeta_ne_zero_of_EM4N_main_gt (N := 5) (by decide) s (by linarith) hs1
  have hnorm (k : ℕ) (hk : k ≤ 3) : ‖s+k‖ ≤ 14.5 := by
    have hkr : (k:ℝ) ∈ Icc 0 3 := ⟨Nat.cast_nonneg _, by exact_mod_cast hk⟩
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, add_im, natCast_re, natCast_im, add_zero, hx, ht]
    have hb (u:ℝ) (hh : u ∈ Icc 0 3) : (0.5+u)^2+t^2 ≤ 14.5^2 := by
      dyadic_interval +kernel [prec := 8]
    have hh := hb k hkr
    linarith only [hh]
  have h0 : ‖s‖ ≤ 14.5 := by simpa using hnorm 0 (by decide)
  have h1 : ‖s+1‖ ≤ 14.5 := by simpa using hnorm 1 (by decide)
  have h2 : ‖s+2‖ ≤ 14.5 := by simpa using hnorm 2 (by decide)
  have h3 : ‖s+3‖ ≤ 14.5 := by simpa using hnorm 3 (by decide)
  have hr : (5:ℝ)^(-s.re-3) ≤ 0.0036 := by
    rw [hx, Real.rpow_sub (by norm_num), Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
    norm_num
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
    have hpos : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hk : (Real.sqrt 5)⁻¹ ≤ 0.45 := by
      apply (inv_le_comm₀ hpos (by norm_num)).2
      nlinarith
    linarith
  have hrem : ‖s‖ * ‖s+1‖ * ‖s+2‖ * ‖s+3‖ * (5:ℝ)^(-s.re-3)/(720*(s.re+3)) < 0.064 := by
    have hN : ‖s‖ * ‖s+1‖ * ‖s+2‖ * ‖s+3‖ * (5:ℝ)^(-s.re-3) ≤
        14.5*14.5*14.5*14.5*0.0036 := by gcongr
    apply (div_lt_iff₀ (by linarith)).mpr
    rw [hx] at hN ⊢
    linarith only [hN]
  let F := 5/(s-1) + 1/2 + s/60 - s*(s+1)*(s+2)/90000
  let M := 1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s)*F
  have hm : 0.064 ≤ ‖M‖ := by
    have h := zeta_five_main_im_upper t hl hu
    change M.im ≤ -0.064 at h
    linarith [(neg_le_abs M.im).trans (Complex.abs_im_le_norm M)]
  refine hrem.trans_le (hm.trans_eq ?_)
  congr 1
  have hs : (∑ n ∈ Finset.range (5+1), 1/(n:ℂ)^s) =
      1 + (2:ℂ)^(-s) + (3:ℂ)^(-s) + (4:ℂ)^(-s) + (5:ℂ)^(-s) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
      Nat.cast_ofNat, Complex.zero_cpow hs0, Complex.one_cpow, Complex.cpow_neg, one_div,
      zero_add, inv_zero, inv_one]
  rw [hs]
  norm_num only [Nat.cast_ofNat]
  rw [show (5:ℂ)^(1-s) = 5*(5:ℂ)^(-s) by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), Complex.cpow_one],
    Complex.cpow_sub _ 1 (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_one,
    Complex.cpow_sub _ 3 (by norm_num : (5:ℂ) ≠ 0), Complex.cpow_ofNat]
  dsimp only [M,F]
  ring

end LeanLab.HelfgottMajor
