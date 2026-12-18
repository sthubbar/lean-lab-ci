import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Jutila 1977 page 53, averaging the contour calculation on the cutoff
intervals of displays 3.4 and 3.5.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open MeasureTheory intervalIntegral

/-- A uniform bound for a difference on the cutoff rectangle also bounds
the difference of its two normalized averages. -/
theorem jutila_average_pair_error869 {a b u v C : ℝ} (hab : a < b) (huv : u < v)
    (E : ℝ → ℂ) (hEa : IntervalIntegrable E volume a b) (hEu : IntervalIntegrable E volume u v)
    (hE : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo u v, ‖E y - E x‖ ≤ C) :
    ‖(∫ y : ℝ in u..v, E y) / (↑(v - u) : ℂ) -
      (∫ x : ℝ in a..b, E x) / (↑(b - a) : ℂ)‖ ≤ C := by
  let F := (∫ y : ℝ in u..v, E y) / (↑(v - u) : ℂ)
  have hmean {l r : ℝ} (hlr : l < r) (f : ℝ → ℂ) (hf : IntervalIntegrable f volume l r)
      (hb : ∀ t ∈ Set.Ioo l r, ‖f t‖ ≤ C) :
      ‖(∫ t : ℝ in l..r, f t) / (↑(r - l) : ℂ)‖ ≤ C := by
    have hlen := sub_pos.mpr hlr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hlen.le, div_le_iff₀ hlen]
    calc
      _ ≤ ∫ t : ℝ in l..r, ‖f t‖ := intervalIntegral.norm_integral_le_integral_norm hlr.le
      _ ≤ ∫ _t : ℝ in l..r, C :=
        integral_mono_on_of_le_Ioo hlr.le hf.norm intervalIntegrable_const hb
      _ = C * (r - l) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hnorm (x : ℝ) (hx : x ∈ Set.Ioo a b) : ‖F - E x‖ ≤ C := by
    have h := hmean huv (fun y => E y - E x) (hEu.sub intervalIntegrable_const) (hE x hx)
    rw [intervalIntegral.integral_sub hEu intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul] at h
    have hc : (↑(v - u) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr huv.ne')
    simpa only [sub_div, mul_comm (↑(v - u) : ℂ), mul_div_cancel_right₀ _ hc, F] using h
  have h := hmean hab (fun x => F - E x) (intervalIntegrable_const.sub hEa) hnorm
  rw [intervalIntegral.integral_sub intervalIntegrable_const hEa,
    intervalIntegral.integral_const, Complex.real_smul] at h
  have hc : (↑(b - a) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  simpa only [sub_div, mul_comm (↑(b - a) : ℂ), mul_div_cancel_right₀ _ hc, F] using h

/-- A real lower bound on the covariance difference over the rectangle
passes to its two normalized complex averages. -/
theorem jutila_average_pair_lower869 {a b u v L : ℝ} (hab : a < b) (huv : u < v)
    (E : ℝ → ℂ) (hEa : IntervalIntegrable E volume a b) (hEu : IntervalIntegrable E volume u v)
    (hE : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo u v, L ≤ (E y - E x).re) :
    L ≤ ((∫ y : ℝ in u..v, E y) / (↑(v - u) : ℂ) -
      (∫ x : ℝ in a..b, E x) / (↑(b - a) : ℂ)).re := by
  have hre {l r : ℝ} (hlr : l < r) (hint : IntervalIntegrable E volume l r) :
      IntervalIntegrable (fun x => (E x).re) volume l r ∧
        ((∫ x : ℝ in l..r, E x) / (↑(r - l) : ℂ)).re =
          (∫ x : ℝ in l..r, (E x).re) / (r - l) := by
    refine ⟨⟨hint.1.re, hint.2.re⟩, ?_⟩
    rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
    rw [intervalIntegral.integral_of_le hlr.le, intervalIntegral.integral_of_le hlr.le]
    exact congrArg (fun z : ℝ => z / (r - l)) (integral_re hint.1).symm
  rw [Complex.sub_re, (hre huv hEu).2, (hre hab hEa).2, le_sub_iff_add_le]
  let U := (∫ y : ℝ in u..v, (E y).re) / (v - u)
  have hx (x : ℝ) (h : x ∈ Set.Ioo a b) : (E x).re ≤ U - L := by
    have hh := integral_mono_on_of_le_Ioo huv.le intervalIntegrable_const (hre huv hEu).1
      (fun y hy => by simpa only [Complex.sub_re, le_sub_iff_add_le] using hE x h y hy)
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hh
    have := (le_div_iff₀ (sub_pos.mpr huv)).mpr hh
    dsimp [U]
    linarith
  have h := integral_mono_on_of_le_Ioo hab.le (hre hab hEa).1 intervalIntegrable_const hx
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  have := (div_le_iff₀ (sub_pos.mpr hab)).mpr h
  dsimp [U] at this
  linarith

/-- An exponentially smoothed series with bounded coefficients commutes
with integration over a bounded interval of logarithmic cutoffs. -/
theorem jutila_smooth_integral_tsum869 {a b K : ℝ} (hab : a ≤ b) (hK : 0 ≤ K)
    (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ K) :
    IntervalIntegrable
      (fun y : ℝ => ∑' n : ℕ, f n * ((Real.exp (-((n : ℝ) / Real.exp y)) : ℝ) : ℂ)) volume a b ∧
    (∫ y : ℝ in a..b, ∑' n : ℕ, f n * ((Real.exp (-((n : ℝ) / Real.exp y)) : ℝ) : ℂ)) =
      ∑' n : ℕ, f n * ((∫ y : ℝ in a..b, Real.exp (-((n : ℝ) / Real.exp y))) : ℂ) := by
  let g (n : ℕ) (y : ℝ) := f n * ((Real.exp (-((n : ℝ) / Real.exp y)) : ℝ) : ℂ)
  let d := Real.exp (-(1 / Real.exp b))
  have hd : 0 < d := Real.exp_pos _
  have hd₁ : d < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (one_div_pos.mpr (Real.exp_pos _)))
  have hcont (n : ℕ) : Continuous (g n) := by
    dsimp [g]
    apply continuous_const.mul
    apply Complex.continuous_ofReal.comp
    apply Real.continuous_exp.comp
    exact ((continuous_const.div Real.continuous_exp Real.exp_ne_zero).neg)
  have hdom (n : ℕ) (y : ℝ) (hy : y ≤ b) : ‖g n y‖ ≤ K * d ^ n := by
    dsimp only [g]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul (hf n) ?_ (Real.exp_pos _).le hK
    dsimp only [d]
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    rw [show (n : ℝ) * - (1 / Real.exp b) = -(n / Real.exp b) by ring]
    exact neg_le_neg (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _)
      (Real.exp_le_exp.mpr hy))
  have hseries : Summable fun n => K * d ^ n :=
    (summable_geometric_of_lt_one hd.le hd₁).mul_left K
  have hsc : ContinuousOn (fun y => ∑' n, g n y) (Set.Icc a b) :=
    continuousOn_tsum (fun n => (hcont n).continuousOn) hseries (fun n y hy => hdom n y hy.2)
  refine ⟨hsc.intervalIntegrable_of_Icc hab, ?_⟩
  rw [intervalIntegral.integral_of_le hab]
  have hgi (n : ℕ) : IntegrableOn (g n) (Set.Ioc a b) :=
    (hcont n).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hgintegral (n : ℕ) : (∫ y in Set.Ioc a b, ‖g n y‖) ≤ (b - a) * K * d ^ n := by
    rw [← intervalIntegral.integral_of_le hab]
    calc
      _ ≤ ∫ _y in a..b, K * d ^ n :=
        integral_mono_on_of_le_Ioo hab ((hcont n).norm.intervalIntegrable a b)
          intervalIntegrable_const (fun y hy => hdom n y hy.2.le)
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hsum : Summable fun n => ∫ y in Set.Ioc a b, ‖g n y‖ := by
    refine ((summable_geometric_of_lt_one hd.le hd₁).mul_left ((b - a) * K)).of_nonneg_of_le
      (fun n => integral_nonneg fun y => norm_nonneg _) hgintegral
  change (∫ y in Set.Ioc a b, ∑' n, g n y) = _
  rw [← integral_tsum_of_summable_integral_norm hgi hsum]
  apply tsum_congr
  intro n
  rw [← intervalIntegral.integral_of_le hab]
  unfold g
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_average_pair_error869
#print axioms LeanLab.LPZ2007.jutila_average_pair_lower869
#print axioms LeanLab.LPZ2007.jutila_smooth_integral_tsum869
