import LeanLab.HelfgottMajor.SPLIT_tail_neg_digamma_stirling_five_half
import LeanLab.HelfgottMajor.SPLIT_principal_log_weight_tail_neg_digamma_envelope

/-!
The real kernel estimate for the Binet digamma remainder.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BinetKernel735

open Set Complex MeasureTheory

private theorem nonneg_of_nonneg_deriv {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hzero : f 0 = 0) (hderiv : ∀ t > 0, 0 ≤ f' t) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ f y := by
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    · exact (show Differentiable ℝ f from fun t => (hf t).differentiableAt).differentiableOn
    · intro t ht
      rw [(hf t).deriv]
      exact hderiv t (by simpa only [interior_Ici, mem_Ioi] using ht)
  simpa only [hzero] using hmono (by simp : (0 : ℝ) ∈ Ici 0) (show y ∈ Ici 0 from hy) hy

/-- The first Bernoulli remainder bound for the Binet kernel in DLMF 5.9.13.
The kernel occurs in the digamma formula cited by Helfgott on arXiv page 34. -/
theorem binet_kernel_abs_le (x : ℝ) (hx : 0 < x) :
    |1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12| ≤ x ^ 3 / 720 := by
  have hA (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ y * Real.cosh y - Real.sinh y := by
    refine nonneg_of_nonneg_deriv (f := fun t => t * Real.cosh t - Real.sinh t)
      (f' := fun t => t * Real.sinh t) ?_ (by simp) ?_ hy
    · intro t
      convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
        (Real.hasDerivAt_sinh t) using 1
      · rfl
      · simp [id]
    · intro t ht
      exact mul_nonneg ht.le (Real.sinh_nonneg_iff.mpr ht.le)
  have hU (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ (3 + y ^ 2) * Real.sinh y - 3 * y * Real.cosh y := by
    refine nonneg_of_nonneg_deriv
      (f := fun t => (3 + t ^ 2) * Real.sinh t - 3 * t * Real.cosh t)
      (f' := fun t => t * (t * Real.cosh t - Real.sinh t)) ?_ (by simp) ?_ hy
    · intro t
      have hp := (hasDerivAt_const t (3 : ℝ)).add ((hasDerivAt_id t).pow 2)
      have hq := (hasDerivAt_id t).const_mul (3 : ℝ)
      convert (hp.mul (Real.hasDerivAt_sinh t)).sub
        (hq.mul (Real.hasDerivAt_cosh t)) using 1
      · rfl
      · simp [id]
        ring
    · intro t ht
      exact mul_nonneg ht.le (hA t ht.le)
  have hF (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ (y ^ 3 - 15 * y) * Real.cosh y + (15 + 4 * y ^ 2) * Real.sinh y := by
    refine nonneg_of_nonneg_deriv
      (f := fun t => (t ^ 3 - 15 * t) * Real.cosh t + (15 + 4 * t ^ 2) * Real.sinh t)
      (f' := fun t => t * (7 * (t * Real.cosh t - Real.sinh t) + t ^ 2 * Real.sinh t)) ?_ (by simp) ?_ hy
    · intro t
      have hp := ((hasDerivAt_id t).pow 3).sub ((hasDerivAt_id t).const_mul (15 : ℝ))
      have hq := (hasDerivAt_const t (15 : ℝ)).add (((hasDerivAt_id t).pow 2).const_mul (4 : ℝ))
      convert (hp.mul (Real.hasDerivAt_cosh t)).add
        (hq.mul (Real.hasDerivAt_sinh t)) using 1
      · rfl
      · simp [id]
        ring
    · intro t ht
      exact mul_nonneg ht.le (add_nonneg (by linarith [hA t ht.le])
        (mul_nonneg (sq_nonneg t) (Real.sinh_nonneg_iff.mpr ht.le)))
  have hL (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ 45 * y * Real.cosh y - (45 + 15 * y ^ 2 - y ^ 4) * Real.sinh y := by
    refine nonneg_of_nonneg_deriv
      (f := fun t => 45 * t * Real.cosh t - (45 + 15 * t ^ 2 - t ^ 4) * Real.sinh t)
      (f' := fun t => t * ((t ^ 3 - 15 * t) * Real.cosh t + (15 + 4 * t ^ 2) * Real.sinh t)) ?_ (by simp) ?_ hy
    · intro t
      have hp := (hasDerivAt_id t).const_mul (45 : ℝ)
      have hq := ((hasDerivAt_const t (45 : ℝ)).add
        (((hasDerivAt_id t).pow 2).const_mul (15 : ℝ))).sub ((hasDerivAt_id t).pow 4)
      convert (hp.mul (Real.hasDerivAt_cosh t)).sub
        (hq.mul (Real.hasDerivAt_sinh t)) using 1
      · rfl
      · simp [id]
        ring
    · intro t ht
      exact mul_nonneg ht.le (hF t ht.le)
  let y := x / 2
  have hy : 0 < y := by dsimp [y]; linarith
  have hs : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have he : 0 < Real.exp x - 1 := by linarith [Real.exp_lt_exp.mpr hx, Real.exp_zero]
  have hex : Real.exp x = Real.exp y ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    dsimp [y]
    ring
  have hcoth : Real.cosh y / (2 * Real.sinh y) = 1 / (Real.exp x - 1) + 1 / 2 := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, hex]
    have hes : Real.exp y ^ 2 - 1 ≠ 0 := hex ▸ he.ne'
    have hden : Real.exp y - (Real.exp y)⁻¹ ≠ 0 := by
      intro h
      apply hs.ne'
      rw [Real.sinh_eq, Real.exp_neg, h, zero_div]
    field_simp [(Real.exp_pos y).ne', hes, hden]
    ring
  have hrel : 1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12 =
      (3 * y * Real.cosh y - (3 + y ^ 2) * Real.sinh y) / (6 * y * Real.sinh y) := by
    have h := hcoth
    rw [show x = 2 * y by dsimp [y]; ring] at h ⊢
    rw [show 1 / (Real.exp (2 * y) - 1) - 1 / (2 * y) + 1 / 2 - 2 * y / 12 =
      (1 / (Real.exp (2 * y) - 1) + 1 / 2) - 1 / (2 * y) - 2 * y / 12 by ring, ← h]
    field_simp [hy.ne', hs.ne']
    ring
  rw [hrel, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith only [hU y hy.le]) (by positivity))]
  rw [← neg_div, div_le_iff₀ (by positivity)]
  rw [show x = 2 * y by dsimp [y]; ring]
  nlinarith only [hL y hy.le]

/-- The Binet remainder budget on the line of real part five halves.
Helfgott arXiv page 34, display 4.10. -/
theorem tail_neg_digamma_stirling_five_half (t : ℝ) :
    ‖Complex.digamma ((5 / 2 : ℂ) + t * I) -
        (Complex.log ((5 / 2 : ℂ) + t * I) - 1 / (2 * ((5 / 2 : ℂ) + t * I)) -
          1 / (12 * ((5 / 2 : ℂ) + t * I) ^ 2))‖ ≤ 2 / 9375 := by
  set w : ℂ := (5 / 2 : ℂ) + t * I with hwdef
  have hwre : w.re = 5 / 2 := by simp [hwdef]
  rw [Decomp457b.binet_digamma_second_correction w (by rw [hwre]; norm_num)]
  rw [sub_sub_cancel_left, norm_neg, ← Decomp457b.laplace_cube_five_half]
  refine norm_integral_le_of_norm_le Decomp457b.laplace_cube_five_half_integrable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-(w * (x : ℂ))).re = -(5 / 2 * x) := by simp [hwdef]
  rw [hre]
  exact mul_le_mul_of_nonneg_right (binet_kernel_abs_le x hx) (Real.exp_pos _).le

/-- The digamma envelope on the line of real part minus one half.
Derived from the Binet formula cited by Helfgott on arXiv page 34 in display 4.10. -/
theorem principal_log_weight_tail_neg_digamma_envelope (t : ℝ) (ht : 2 ≤ |t|) :
    ‖Complex.digamma ((-1 / 2 : ℂ) + t * I)‖ ≤ Real.log |t| + 3 / 2 := by
  have hrec := Decomp457b.tail_neg_digamma_recurrence t
  have hS := tail_neg_digamma_stirling_five_half t
  have hM := Decomp457b.tail_neg_digamma_main_term_envelope t ht
  set w : ℂ := (5 / 2 : ℂ) + t * I
  set M : ℂ := Complex.log w - 1 / (2 * w) - 1 / (12 * w ^ 2)
  set S : ℂ := ((-1 / 2 : ℂ) + t * I)⁻¹ + ((1 / 2 : ℂ) + t * I)⁻¹ + ((3 / 2 : ℂ) + t * I)⁻¹
  have hd : Complex.digamma ((-1 / 2 : ℂ) + t * I) =
      (Complex.digamma w - M) + (M - S) := by
    rw [hrec]
    ring
  rw [hd]
  calc
    ‖(Complex.digamma w - M) + (M - S)‖
        ≤ ‖Complex.digamma w - M‖ + ‖M - S‖ := norm_add_le _ _
    _ ≤ 2 / 9375 + ‖M - S‖ := add_le_add hS le_rfl
    _ ≤ Real.log |t| + 3 / 2 := by linarith

end LeanLab.HelfgottMajor.BinetKernel735
