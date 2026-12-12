import LeanLab.PNTPort.DirichletZF.ZeroFree
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Knapowski 1962, pages 171 to 172, the kernel and prime power weights.
https://doi.org/10.5486/PMD.1962.9.1-2.18
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.KnapowskiKernel798

open MeasureTheory Set Function Complex ContinuousLinearMap
open scoped Convolution Pointwise FourierTransform

/-- A single interval density in the kernel used by Knapowski on page 172. -/
private noncomputable def intervalDensity (B : ℝ) : ℝ → ℝ :=
  (Ioc (-B) B).indicator (fun _ => (2 * B)⁻¹)

private theorem intervalDensity_integrable (B : ℝ) : Integrable (intervalDensity B) := by
  unfold intervalDensity
  exact (integrableOn_const (ne_of_lt measure_Ioc_lt_top)).integrable_indicator measurableSet_Ioc

private theorem intervalDensity_mass (B : ℝ) (hB : 0 < B) :
    (∫ x : ℝ, intervalDensity B x) = 1 := by
  rw [intervalDensity, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc]
  rw [show B - -B = 2 * B by ring, max_eq_left (by positivity)]
  simpa only [smul_eq_mul] using mul_inv_cancel₀ (show 2 * B ≠ 0 by positivity)

private theorem intervalDensity_transform (B : ℝ) (hB : 0 < B) (s : ℂ) (hs : s ≠ 0) :
    (∫ x : ℝ, (intervalDensity B x : ℂ) * Complex.exp (s * x)) =
      (Complex.exp (B * s) - Complex.exp (-(B * s))) / (2 * B * s) := by
  have h (x : ℝ) : (intervalDensity B x : ℂ) * Complex.exp (s * x) =
      (Ioc (-B) B).indicator (fun x : ℝ => ((2 * B)⁻¹ : ℝ) * Complex.exp (s * x)) x := by
    by_cases hx : x ∈ Ioc (-B) B <;> simp [intervalDensity, hx]
  simp_rw [h]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul, integral_exp_mul_complex hs]
  push_cast
  rw [show s * (B : ℂ) = B * s by ring,
    show s * (- (B : ℂ)) = -(B * s) by ring]
  field_simp

private theorem weighted_integrable {f : ℝ → ℝ} (hf : Integrable f)
    (hcompact : HasCompactSupport f) (s : ℂ) :
    Integrable (fun x : ℝ => (f x : ℂ) * Complex.exp (s * x)) := by
  have hcast : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  refine (integrableOn_iff_integrable_of_support_subset (s := tsupport f) ?_).mp
    (hcast.integrableOn.mul_continuousOn (by fun_prop) hcompact)
  intro x hx
  apply subset_tsupport f
  intro hz
  apply hx
  simp [hz]

private theorem convolution_transform {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g)
    (hf' : HasCompactSupport f) (hg' : HasCompactSupport g) (s : ℂ) :
    (∫ x : ℝ, ((f ⋆ g) x : ℂ) * Complex.exp (s * x)) =
      (∫ x : ℝ, (f x : ℂ) * Complex.exp (s * x)) *
        ∫ x : ℝ, (g x : ℂ) * Complex.exp (s * x) := by
  have h := integral_convolution (μ := volume) (ν := volume) (mul ℂ ℂ)
    (weighted_integrable hf hf' s) (weighted_integrable hg hg' s)
  rw [mul_apply'] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  have hcast : Complex.ofReal (∫ t : ℝ, f t * g (x - t)) =
      ∫ t : ℝ, ((f t * g (x - t) : ℝ) : ℂ) :=
    (_root_.integral_ofReal (𝕜 := ℂ) (μ := volume) (f := fun t : ℝ => f t * g (x - t))).symm
  rw [convolution_lsmul]
  simp only [smul_eq_mul]
  rw [hcast, ← integral_mul_const, convolution_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [ofReal_mul, ofReal_sub, show s * (x : ℂ) = s * t + s * (x - t) by ring,
    Complex.exp_add]
  ring

private theorem intervalDensity_support (B : ℝ) : support (intervalDensity B) ⊆ Icc (-B) B := by
  intro x hx
  exact Ioc_subset_Icc_self (support_indicator_subset hx)

private theorem intervalDensity_convolution_continuous (B : ℝ) (hB : 0 < B) {f : ℝ → ℝ}
    (hf : Integrable f) : Continuous (intervalDensity B ⋆ f) := by
  let F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hF : Continuous F := hf.continuous_primitive 0
  have hEq : (intervalDensity B ⋆ f) = fun x =>
      (2 * B)⁻¹ * (F (x + B) - F (x - B)) := by
    funext x
    rw [convolution_lsmul]
    have h (t : ℝ) : intervalDensity B t • f (x - t) =
        (Ioc (-B) B).indicator (fun t => (2 * B)⁻¹ * f (x - t)) t := by
      by_cases ht : t ∈ Ioc (-B) B <;> simp [intervalDensity, ht]
    simp_rw [h]
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left]
    simp only [sub_neg_eq_add, F]
    rw [intervalIntegral.integral_interval_sub_left hf.intervalIntegrable hf.intervalIntegrable]
  rw [hEq]
  fun_prop

private theorem intervalDensity_power (B : ℝ) (hB : 0 < B) (r : ℕ) :
    ∃ f : ℝ → ℝ, Integrable f ∧ (0 < r → Continuous f) ∧
      support f ⊆ Icc (-(r + 1 : ℝ) * B) ((r + 1 : ℝ) * B) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (2 * B)⁻¹) ∧
      (∫ x : ℝ, f x) = 1 ∧
      ∀ s : ℂ, s ≠ 0 →
        (∫ x : ℝ, (f x : ℂ) * Complex.exp (s * x)) =
          ((Complex.exp (B * s) - Complex.exp (-(B * s))) / (2 * B * s)) ^ (r + 1) := by
  have hbase0 (x : ℝ) : 0 ≤ intervalDensity B x := by
    by_cases hx : x ∈ Ioc (-B) B <;> simp [intervalDensity, hx, hB.le]
  induction r with
  | zero =>
    refine ⟨intervalDensity B, intervalDensity_integrable B, by simp, ?_, ?_,
      intervalDensity_mass B hB, ?_⟩
    · simpa using intervalDensity_support B
    · intro x
      refine ⟨hbase0 x, ?_⟩
      by_cases hx : x ∈ Ioc (-B) B <;> simp [intervalDensity, hx, hB.le]
    · intro s hs
      simpa using intervalDensity_transform B hB s hs
  | succ r ih =>
    obtain ⟨f, hf, _, hsup, hbound, hmass, htrans⟩ := ih
    let g := intervalDensity B ⋆ f
    have hbase := intervalDensity_integrable B
    have hbaseComp : HasCompactSupport (intervalDensity B) :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
        (intervalDensity_support B) isClosed_Icc)
    have hfComp : HasCompactSupport f :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hsup isClosed_Icc)
    refine ⟨g, hbase.integrable_convolution _ hf,
      fun _ => intervalDensity_convolution_continuous B hB hf, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ :=
        Set.mem_add.mp (support_convolution_subset _ hx)
      have hu' := intervalDensity_support B hu
      have hv' := hsup hv
      push_cast
      exact ⟨by linarith [hu'.1, hv'.1], by linarith [hu'.2, hv'.2]⟩
    · intro x
      refine ⟨integral_nonneg (fun t => mul_nonneg (hbase0 _) (hbound _).1), ?_⟩
      have hconst : ConvolutionExistsAt (intervalDensity B) (fun _ => (2 * B)⁻¹)
          x (lsmul ℝ ℝ) volume := hbase.mul_const _
      calc
        _ ≤ (intervalDensity B ⋆ fun _ => (2 * B)⁻¹) x :=
          convolution_mono_right_of_nonneg hconst hbase0 (fun t => (hbound t).2)
            (fun _ => by positivity)
        _ = _ := by
          rw [convolution_lsmul]
          simp only [smul_eq_mul, integral_mul_const, intervalDensity_mass B hB, one_mul]
    · change (∫ x : ℝ, (intervalDensity B ⋆ f) x) = 1
      rw [integral_convolution _ hbase hf, intervalDensity_mass B hB, hmass,
        lsmul_apply, smul_eq_mul, mul_one]
    · intro s hs
      change (∫ x : ℝ, ((intervalDensity B ⋆ f) x : ℂ) * cexp (s * x)) = _
      rw [convolution_transform hbase hf hbaseComp hfComp, intervalDensity_transform B hB s hs,
        htrans s hs]
      exact (pow_succ' _ _).symm

/-- LEAF. Class MEDIUM. Knapowski 1962 page 172, the kernel before display 3.3.
The power of the interval factor is the transform of a continuous density.
Its mass is one, it is supported in the r-fold interval, and its value is
between zero and the height of the original interval density. -/
theorem interval_power_density (B : ℝ) (hB : 0 < B) (r : ℕ) (hr : 2 ≤ r) :
    ∃ f : ℝ → ℝ, Integrable f ∧ Continuous f ∧
      support f ⊆ Icc (-(r : ℝ) * B) ((r : ℝ) * B) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (2 * B)⁻¹) ∧
      (∫ x : ℝ, f x) = 1 ∧
      ∀ s : ℂ, s ≠ 0 →
        (∫ x : ℝ, (f x : ℂ) * Complex.exp (s * x)) =
          ((Complex.exp (B * s) - Complex.exp (-(B * s))) / (2 * B * s)) ^ r := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨f, hf, hcont, hs, hb, hm, h⟩ := intervalDensity_power B hB k
  refine ⟨f, hf, hcont (by omega), ?_, hb, hm, h⟩
  simpa only [Nat.cast_succ] using hs

/-- LEAF. Class MEDIUM. Knapowski 1962 page 172, displays 3.3 to 3.5.
On the line of real part two, the inverse integral vanishes off the r-fold
interval. Its norm is at most the height of the original interval density. -/
theorem interval_power_contour (B : ℝ) (hB : 0 < B) (r : ℕ) (hr : 2 ≤ r) (u : ℝ) :
    let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
    let K : ℂ → ℂ := fun z =>
      (Complex.exp (B * z) - Complex.exp (-(B * z))) / (2 * B * z)
    let J := ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      ∫ t : ℝ, Complex.exp (-(u : ℂ) * w t) * K (w t) ^ r
    Integrable (fun t => K (w t) ^ r) ∧
      ‖J‖ ≤ (2 * B)⁻¹ ∧ (|u| > (r : ℝ) * B → J = 0) := by
  dsimp only
  obtain ⟨f, hf, hfc, hfs, hfb, _, htf⟩ := interval_power_density B hB r hr
  let q : ℝ := 2 * Real.pi
  let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
  let K : ℂ → ℂ := fun z =>
    (Complex.exp (B * z) - Complex.exp (-(B * z))) / (2 * B * z)
  let g : ℝ → ℂ := fun x => (f x : ℂ) * Complex.exp (2 * x)
  have hq : 1 ≤ q := by dsimp [q]; linarith [Real.pi_gt_d2]
  have hq0 : 0 < q := by linarith
  have hfc' : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hfs isClosed_Icc)
  have hg : Integrable g := weighted_integrable hf hfc' 2
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hwre (t : ℝ) : (w t).re = 2 := by simp [w, Complex.mul_re]
  have hwne (t : ℝ) : w t ≠ 0 := by
    intro h
    have hh := hwre t
    rw [h, Complex.zero_re] at hh
    norm_num at hh
  have hF (t : ℝ) : 𝓕 g t = K (w (-q * t)) ^ r := by
    change 𝓕 g t =
      ((Complex.exp (B * w (-q * t)) - Complex.exp (-(B * w (-q * t)))) /
        (2 * B * w (-q * t))) ^ r
    rw [← htf _ (hwne _), Real.fourier_real_eq_integral_exp_smul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [g, w, q]
    calc
      _ = (f x : ℂ) * (Complex.exp ((↑(-2 * Real.pi * x * t) : ℂ) * Complex.I) *
          Complex.exp (2 * x)) := by ring
      _ = _ := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
  have hnormsq (t : ℝ) : 1 + t ^ 2 ≤ ‖w (-q * t)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num [w, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    have hq' : (1 : ℝ) ≤ q ^ 2 := one_le_pow₀ hq
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq') (sq_nonneg t)]
  let C : ℝ := (Real.exp (2 * B) + Real.exp (-(2 * B))) / (2 * B)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK (t : ℝ) : ‖K (w t)‖ ≤ C / ‖w t‖ := by
    have h' := norm_sub_le (Complex.exp ((B : ℂ) * w t)) (Complex.exp (-((B : ℂ) * w t)))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re, Complex.mul_re, hwre t,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_comm B] at h'
    dsimp [K, C]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hB.le,
      show ‖(2 : ℂ)‖ = 2 by norm_num, div_div]
    exact div_le_div_of_nonneg_right h' (by positivity)
  have hFi : Integrable (𝓕 g) := by
    apply (integrable_inv_one_add_sq.const_mul (C ^ r)).mono'
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg).aestronglyMeasurable
    filter_upwards with t
    have hn : 1 ≤ ‖w (-q * t)‖ := (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
      (by linarith [hnormsq t, sq_nonneg t])
    have hp : 1 + t ^ 2 ≤ ‖w (-q * t)‖ ^ r :=
      (hnormsq t).trans (pow_le_pow_right₀ hn hr)
    change ‖𝓕 g t‖ ≤ _
    rw [hF, norm_pow]
    calc
      _ ≤ (C / ‖w (-q * t)‖) ^ r := pow_le_pow_left₀ (norm_nonneg _) (hK _) _
      _ ≤ C ^ r * (1 + t ^ 2)⁻¹ := by
        rw [div_pow, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hp) (pow_nonneg hC _)
  have hKint : Integrable (fun t => K (w t) ^ r) := by
    refine (hFi.comp_mul_left' (R := -q⁻¹) (by exact neg_ne_zero.mpr (inv_ne_zero hq0.ne'))).congr ?_
    filter_upwards with t
    rw [hF, show -q * (-q⁻¹ * t) = t by field_simp]
  refine ⟨hKint, ?_⟩
  let H : ℝ → ℂ := fun t => Complex.exp (-(u : ℂ) * w t) * K (w t) ^ r
  have hInv := congrFun (hgc.fourierInv_fourier_eq hg hFi) u
  rw [Real.fourierInv_eq'] at hInv
  have hEq : (∫ t : ℝ, H (-q * t)) =
      Complex.exp (-(2 * u : ℂ)) * g u := by
    rw [← hInv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [hF, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    dsimp [H, w, q]
    congr 2
    simp only [starRingEnd_apply, star_trivial]
    push_cast
    ring
  rw [Measure.integral_comp_mul_left, inv_neg, abs_neg, abs_of_pos (inv_pos.mpr hq0),
    Complex.real_smul, show g u = (f u : ℂ) * Complex.exp (2 * u) from rfl] at hEq
  rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at hEq
  change ‖(q⁻¹ : ℂ) * ∫ t : ℝ, H t‖ ≤ (2 * B)⁻¹ ∧
    (|u| > (r : ℝ) * B → (q⁻¹ : ℂ) * ∫ t : ℝ, H t = 0)
  rw [← Complex.ofReal_inv, hEq, Complex.norm_real, Real.norm_of_nonneg (hfb u).1]
  refine ⟨(hfb u).2, ?_⟩
  intro hu
  have hfu : f u = 0 := by
    by_contra h
    have hs := hfs h
    exact (not_le_of_gt hu) (abs_le.mpr ⟨by simpa only [neg_mul] using hs.1, hs.2⟩)
  simp [hfu]

/-- LEAF. Class MEDIUM. Knapowski 1962 page 172, displays 3.3 and 3.4.
For an absolutely summable Dirichlet series on the line of real part two,
integration against the interval power kernel restricts the resulting sum
to the two printed exponential endpoints. -/
theorem interval_power_dirichlet_sum (A B : ℝ) (hB : 0 < B) (r : ℕ) (hr : 2 ≤ r)
    (c : ℕ → ℂ) (hc₀ : c 0 = 0) (hc : Summable (fun n : ℕ => ‖c n‖ * (n : ℝ) ^ (-2 : ℝ))) :
    let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
    let K : ℂ → ℂ := fun z =>
      (Complex.exp (B * z) - Complex.exp (-(B * z))) / (2 * B * z)
    let Q : ℂ := ((2 * Real.pi : ℝ)⁻¹ : ℂ)
    let T : ℕ → ℝ := fun n => (r : ℝ) * A - Real.log n
    let R : ℕ → ℂ := fun n => Q * ∫ t : ℝ, Complex.exp ((T n : ℂ) * w t) * K (w t) ^ r
    let S := Finset.Icc ⌈Real.exp ((A - B) * r)⌉₊ ⌊Real.exp ((A + B) * r)⌋₊
    Q * (∫ t : ℝ, (∑' n : ℕ, c n * Complex.exp ((T n : ℂ) * w t)) * K (w t) ^ r) =
      ∑ n ∈ S, c n * R n := by
  dsimp only
  let w : ℝ → ℂ := fun t => 2 + (t : ℂ) * Complex.I
  let K : ℂ → ℂ := fun z =>
    (Complex.exp (B * z) - Complex.exp (-(B * z))) / (2 * B * z)
  let Q : ℂ := ((2 * Real.pi : ℝ)⁻¹ : ℂ)
  let T : ℕ → ℝ := fun n => (r : ℝ) * A - Real.log n
  let R : ℕ → ℂ := fun n => Q * ∫ t : ℝ, Complex.exp ((T n : ℂ) * w t) * K (w t) ^ r
  let S := Finset.Icc ⌈Real.exp ((A - B) * r)⌉₊ ⌊Real.exp ((A + B) * r)⌋₊
  let P : ℕ → ℝ → ℂ := fun n t => c n * Complex.exp ((T n : ℂ) * w t) * K (w t) ^ r
  let M : ℕ → ℝ := fun n => ‖c n‖ * (n : ℝ) ^ (-2 : ℝ) * Real.exp (2 * r * A)
  have hK : Integrable (fun t => K (w t) ^ r) := (interval_power_contour B hB r hr 0).1
  have hn (n : ℕ) (t : ℝ) : ‖P n t‖ = M n * ‖K (w t) ^ r‖ := by
    by_cases hn : n = 0
    · subst n
      simp [P, M, hc₀]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have he : ‖Complex.exp ((T n : ℂ) * w t)‖ = (n : ℝ) ^ (-2 : ℝ) *
        Real.exp (2 * r * A) := by
      rw [Complex.norm_exp, Complex.mul_re]
      have hwre : (w t).re = 2 := by simp [w, Complex.mul_re]
      rw [Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_re, hwre,
        Real.rpow_def_of_pos hn', ← Real.exp_add]
      congr 1
      dsimp [T]
      ring
    simp only [P, M, norm_mul, he]
    ring
  have hP (n : ℕ) : Integrable (P n) := by
    apply (hK.norm.const_mul (M n)).mono'
    · have hne (t : ℝ) : 2 * (B : ℂ) * w t ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hB.ne')) ?_
        intro h
        have hre : (w t).re = 2 := by simp [w, Complex.mul_re]
        rw [h, Complex.zero_re] at hre
        norm_num at hre
      have hW : Continuous w := by dsimp [w]; fun_prop
      have hKc : Continuous (fun t => K (w t)) := by
        unfold K
        exact Continuous.div (by fun_prop) (by fun_prop) hne
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul hW)) |>.mul (hKc.pow r)).aestronglyMeasurable
    · filter_upwards with t
      exact (hn n t).le
  have hS : Summable (fun n : ℕ => ∫ t : ℝ, ‖P n t‖) := by
    simp_rw [hn, integral_const_mul]
    exact (hc.mul_right _).mul_right _
  have hSwap := (integral_tsum_of_summable_integral_norm hP hS).symm
  have hOut (n : ℕ) (hns : n ∉ S) : c n * R n = 0 := by
    by_cases hn : n = 0
    · subst n
      simp [hc₀]
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have houtside : (r : ℝ) * B < |-T n| := by
      by_contra h
      have hb := abs_le.mp (le_of_not_gt h)
      apply hns
      apply Finset.mem_Icc.mpr
      constructor
      · apply Nat.ceil_le.mpr
        apply (Real.le_log_iff_exp_le hn').mp
        dsimp [T] at hb
        nlinarith only [hb.1]
      · apply Nat.le_floor
        apply (Real.log_le_iff_le_exp hn').mp
        dsimp [T] at hb
        nlinarith only [hb.2]
    have hR : R n = 0 := by
      simpa only [R, w, K, Q, Complex.ofReal_neg, neg_neg] using (interval_power_contour B hB r hr (-T n)).2.2 houtside
    rw [hR, mul_zero]
  have hFactor (n : ℕ) : Q * (∫ t : ℝ, P n t) = c n * R n := by
    dsimp [P, R]
    simp_rw [mul_assoc (c n)]
    rw [integral_const_mul]
    ring
  change Q * (∫ t : ℝ, (∑' n : ℕ, c n * cexp ((T n : ℂ) * w t)) * K (w t) ^ r) =
    ∑ n ∈ S, c n * R n
  simp_rw [← tsum_mul_right]
  change Q * (∫ t : ℝ, ∑' n : ℕ, P n t) = _
  rw [hSwap, ← tsum_mul_left]
  simp_rw [hFactor]
  exact tsum_eq_sum hOut

open ArithmeticFunction LeanLab.PNTPort.DirichletZF
open scoped LSeries.notation

/-- LEAF. Class MEDIUM. Knapowski 1962 page 171, the unnumbered series after display 3.2.
The logarithmic derivative of the product has the printed prime power
coefficients on the half plane of absolute convergence. -/
theorem shifted_logDeriv_series {m : ℕ} [NeZero m] (χ₁ χ : DirichletCharacter ℂ m)
    (d : ℝ) (hd : 0 ≤ d) (z : ℂ) (hz : 1 < z.re) :
    -logDeriv (fun s => χ.LFunction s * (χ * χ₁).LFunction (s + (d : ℂ))) z =
      ∑' n : ℕ, (χ (n : ZMod m) * (1 + χ₁ (n : ZMod m) * (n : ℂ) ^ (-(d : ℂ)))) *
        (vonMangoldt n : ℂ) * Complex.exp (-(Real.log n : ℂ) * z) := by
  have hz' : 1 < (z + (d : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hz1 (u : ℂ) (hu : 1 < u.re) : u ≠ 1 := by
    rintro rfl
    norm_num at hu
  have hd₁ := χ.differentiableAt_LFunction z (Or.inl (hz1 z hz))
  have hd₂ := (χ * χ₁).differentiableAt_LFunction (z + (d : ℂ)) (Or.inl (hz1 _ hz'))
  have hne₁ := χ.LFunction_ne_zero_of_one_le_re (Or.inr (hz1 z hz)) hz.le
  have hne₂ := (χ * χ₁).LFunction_ne_zero_of_one_le_re (Or.inr (hz1 _ hz')) hz'.le
  let g : ℂ → ℂ := fun s => s + (d : ℂ)
  have hg : HasDerivAt g 1 z := (hasDerivAt_id z).add_const (d : ℂ)
  change -logDeriv (χ.LFunction * ((χ * χ₁).LFunction ∘ g)) z = _
  rw [logDeriv_mul (f := χ.LFunction) (g := ((χ * χ₁).LFunction ∘ g))
    z hne₁ hne₂ hd₁ (hd₂.comp z hg.differentiableAt),
    logDeriv_comp (f := (χ * χ₁).LFunction) (g := g) hd₂ hg.differentiableAt]
  simp only [hg.deriv, mul_one, g]
  rw [neg_add, logDeriv_apply, logDeriv_apply, ← neg_div, ← neg_div,
    neg_logDeriv_eq_LSeries χ hz, neg_logDeriv_eq_LSeries (χ * χ₁) hz']
  unfold LSeries
  rw [← (χ.LSeriesSummable_twist_vonMangoldt hz).tsum_add
    ((χ * χ₁).LSeriesSummable_twist_vonMangoldt hz')]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp [LSeries.term]
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpow (v : ℂ) : ((n : ℂ) ^ v)⁻¹ = Complex.exp (-(Real.log n : ℂ) * v) := by
    rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
    congr 1
    ring
  simp only [Pi.mul_apply, MulChar.mul_apply]
  rw [div_eq_mul_inv, div_eq_mul_inv, hpow, hpow,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  have hh : -(Real.log n : ℂ) * (z + (d : ℂ)) =
      (Real.log n : ℂ) * -(d : ℂ) + -(Real.log n : ℂ) * z := by ring
  rw [hh, Complex.exp_add]
  ring

/-- For a real character, its contribution to the coefficient of the product
is a nonnegative real number when the shift is nonnegative. -/
theorem quadratic_coefficient_norm {m : ℕ} (χ₁ : DirichletCharacter ℂ m)
    (hχ₁ : χ₁ * χ₁ = 1) (d : ℝ) (hd : 0 ≤ d) (n : ℕ) (hn : 1 ≤ n) :
    ‖1 + χ₁ (n : ZMod m) * (n : ℂ) ^ (-(d : ℂ))‖ =
      1 + (χ₁ (n : ZMod m)).re * (n : ℝ) ^ (-d) := by
  have hquad := MulChar.isQuadratic_iff_sq_eq_one.mpr
    (by simpa only [pow_two] using hχ₁)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hpow : (n : ℂ) ^ (-(d : ℂ)) = ((n : ℝ) ^ (-d) : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn0]
  have hbound : (n : ℝ) ^ (-d) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by linarith)
  rw [hpow]
  rcases hquad (n : ZMod m) with h | h | h
  · simp [h]
  · rw [h, one_mul, Complex.one_re, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rw [h, neg_one_mul, Complex.neg_re, Complex.one_re, neg_one_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]

/-- LEAF. Class EASY. Knapowski 1962 page 172, display 3.6.
A prime power in the upper interval has the required logarithmic and
exponential weight after taking out its reciprocal. -/
theorem display36_term_bound (X η α c n W : ℝ)
    (hX : 1 ≤ X) (hη : 0 < η) (hα : 0 < α) (hc : 0 < c)
    (hn : 1 ≤ n) (hnX : n ≤ X ^ (3 * α * c)) (hW : 0 ≤ W) :
    η / α * n ^ (-(1 - η)) * Real.log n * W ≤
      3 * c * Real.exp ((3 * α * c + 1) * (η * Real.log X)) * (W / n) := by
  have hn0 : 0 < n := by linarith
  have hX0 : 0 < X := by linarith
  have hlog := Real.log_le_log hn0 hnX
  rw [Real.log_rpow hX0] at hlog
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn
  have hlam : 0 ≤ η * Real.log X := mul_nonneg hη.le (Real.log_nonneg hX)
  have hA : η / α * Real.log n ≤ 3 * c * (η * Real.log X) := by
    calc
      _ ≤ η / α * (3 * α * c * Real.log X) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by field_simp
  have hB : n ^ η ≤ Real.exp (3 * α * c * (η * Real.log X)) := by
    rw [Real.rpow_def_of_pos hn0, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right hlog hη.le]
  have hEq : n ^ (-(1 - η)) = n ^ η / n := by
    rw [show -(1 - η) = η - 1 by ring, Real.rpow_sub hn0, Real.rpow_one]
  rw [hEq]
  calc
    _ = (η / α * Real.log n) * n ^ η * (W / n) := by ring
    _ ≤ (3 * c * (η * Real.log X)) *
          Real.exp (3 * α * c * (η * Real.log X)) * (W / n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hA hB (by positivity) (by positivity)) (by positivity)
    _ ≤ (3 * c * Real.exp (η * Real.log X)) *
          Real.exp (3 * α * c * (η * Real.log X)) * (W / n) := by
      have h := Real.add_one_le_exp (η * Real.log X)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith : η * Real.log X ≤
            Real.exp (η * Real.log X)) (by positivity : 0 ≤ 3 * c))
          (by positivity)) (by positivity)
    _ = _ := by rw [mul_assoc (3 * c), ← Real.exp_add]; ring_nf

/-- LEAF. Class EASY. Knapowski 1962 page 171, the reciprocal bound
after display 2.6. Each zero in the square contributes at least
one divided by ten times the half width to the real part of the sum. -/
private theorem square_reciprocal_lower (t₀ ω : ℝ) (hω : 0 < ω) (z : ℂ)
    (hre₀ : 1 - 2 * ω ≤ z.re) (hre₁ : z.re ≤ 1) (him : |z.im - t₀| ≤ ω) :
    1 / (10 * ω) ≤ ((((1 + ω : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I - z)⁻¹).re := by
  let w : ℂ := ((1 + ω : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I - z
  have hre : w.re = 1 + ω - z.re := by simp [w, Complex.mul_re]
  have him' : w.im = t₀ - z.im := by simp [w, Complex.mul_im]
  have ha : ω ≤ w.re := by rw [hre]; linarith
  have hb : w.re ≤ 3 * ω := by rw [hre]; linarith
  have ha₀ : 0 < w.re := hω.trans_le ha
  have hIm : |w.im| ≤ ω := by rwa [him', abs_sub_comm]
  have hsq : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hNorm : Complex.normSq w ≤ 10 * ω ^ 2 := by
    rw [hsq]
    calc
      _ ≤ (3 * ω) ^ 2 + ω ^ 2 :=
        add_le_add (pow_le_pow_left₀ ha₀.le hb 2)
          (by simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hω.le).mpr hIm)
      _ = _ := by ring
  have hNorm₀ : 0 < Complex.normSq w := by rw [hsq]; positivity
  change _ ≤ w⁻¹.re
  rw [Complex.inv_re]
  apply (div_le_div_iff₀ (by positivity) hNorm₀).mpr
  have h := mul_le_mul_of_nonneg_right ha (show 0 ≤ 10 * ω by positivity)
  nlinarith only [hNorm, h]

/-- LEAF. Class EASY. Knapowski 1962 page 171, the reciprocal lower bound
for the full square after display 2.6. A bound for the real reciprocal
sum controls the total multiplicity of the zeros inside the square. -/
theorem square_multiplicity_of_reciprocal_bound (t₀ ω U : ℝ) (hω : 0 < ω)
    (S : Finset ℂ) (a : ℂ → ℝ) (ha : ∀ z ∈ S, 0 ≤ a z)
    (hS : ∀ z ∈ S, 1 - 2 * ω ≤ z.re ∧ z.re ≤ 1 ∧ |z.im - t₀| ≤ ω)
    (hU : ∑ z ∈ S, a z * ((((1 + ω : ℝ) : ℂ) + (t₀ : ℂ) * Complex.I - z)⁻¹).re ≤ U) :
    ∑ z ∈ S, a z ≤ 10 * ω * U := by
  have h : (∑ z ∈ S, a z) / (10 * ω) ≤ U := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine (Finset.sum_le_sum (fun z hz => mul_le_mul_of_nonneg_left ?_ (ha z hz))).trans hU
    rw [← one_div]
    exact square_reciprocal_lower t₀ ω hω z (hS z hz).1 (hS z hz).2.1 (hS z hz).2.2
  exact ((div_le_iff₀ (show 0 < 10 * ω by positivity)).mp h).trans_eq (mul_comm _ _)

/-- Knapowski 1962 page 171, lemma iii for the widths of display 2.6.
The reciprocal approximation cited to Prachar page 350 remains a named
hypothesis. Above the cutoff the approximation and the two printed
sign inequalities bound the multiplicity in the square. -/
theorem near_count_of_reciprocal_approximation (t ω X c M E : ℝ)
    (hω : 0 < ω) (hc : 0 < c) (hM : 0 ≤ M) (hscale : c ≤ ω * Real.log X)
    (S T : Finset ℂ) (hST : S ⊆ T) (a : ℂ → ℝ) (ha : ∀ z ∈ T, 0 ≤ a z)
    (hre : ∀ z ∈ T, z.re ≤ 1)
    (hS : ∀ z ∈ S, 1 - 2 * ω ≤ z.re ∧ |z.im - t| ≤ ω) (F : ℂ)
    (hF : F.re ≤ M / ω)
    (happrox : ‖F - ∑ z ∈ T, (a z : ℂ) *
      ((((1 + ω : ℝ) : ℂ) + (t : ℂ) * Complex.I - z)⁻¹)‖ ≤ E * Real.log X) :
    ∑ z ∈ S, a z ≤ 10 * (M / c + E) * (ω * Real.log X) := by
  let s₀ : ℂ := ((1 + ω : ℝ) : ℂ) + (t : ℂ) * Complex.I
  let G : ℂ := ∑ z ∈ T, (a z : ℂ) * (s₀ - z)⁻¹
  have hs₀ : s₀.re = 1 + ω := by simp [s₀, Complex.mul_re]
  have hG : G.re = ∑ z ∈ T, a z * ((s₀ - z)⁻¹).re := by
    dsimp [G]
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsub : ∑ z ∈ S, a z * ((s₀ - z)⁻¹).re ≤ G.re := by
    rw [hG]
    exact Finset.sum_le_sum_of_subset_of_nonneg hST (fun z hz _ => by
      have hzre : 0 ≤ (s₀ - z).re := by
        rw [Complex.sub_re, hs₀]
        linarith [hre z hz]
      exact mul_nonneg (ha z hz) (by rw [Complex.inv_re]; exact div_nonneg hzre (Complex.normSq_nonneg _)))
  have hRe : (G - F).re ≤ E * Real.log X := by
    apply (Complex.re_le_norm _).trans
    rw [norm_sub_rev]
    exact happrox
  have hDiv : M / ω ≤ (M / c) * Real.log X := by
    have hd : c / ω ≤ Real.log X := (div_le_iff₀ hω).mpr (by simpa only [mul_comm] using hscale)
    have h := mul_le_mul_of_nonneg_left hd (div_nonneg hM hc.le)
    calc
      _ = (M / c) * (c / ω) := by field_simp
      _ ≤ _ := h
  refine (square_multiplicity_of_reciprocal_bound t ω
    ((M / c + E) * Real.log X) hω S a (fun z hz => ha z (hST hz))
    (fun z hz => ⟨(hS z hz).1, hre z (hST hz), (hS z hz).2⟩) ?_).trans_eq (by ring)
  change ∑ z ∈ S, a z * ((s₀ - z)⁻¹).re ≤ _
  rw [Complex.sub_re] at hRe
  exact hsub.trans (by nlinarith only [hRe, hF, hDiv])

end LeanLab.ExceptionalSet.KnapowskiKernel798
