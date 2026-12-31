/-
Fourth derivative bounds for the two smooth Fourier pieces of the a2 grid certificate.
AI wrote the Lean code for the a2 grid restatement.
-/
import LeanLab.HelfgottArcs.A2GridSimpsonBound

namespace LeanLab.HelfgottArcs.Decomp119bLeavesA2
open MeasureTheory Set Real Filter

open scoped FourierTransform

private lemma norm_fourier_coeff (t : ℝ) :
    ‖-2 * (π : ℂ) * Complex.I * (t : ℂ)‖ = 2 * π * |t| := by
  have h : (-2 * (π : ℂ) * Complex.I * (t : ℂ)) =
      ((-(2 * π * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma norm_iteratedDeriv_e_neg_mul (t x : ℝ) (k : ℕ) :
    ‖iteratedDeriv k (fun s : ℝ => e (-(s * t))) x‖ =
      (2 * π * |t|) ^ k := by
  rw [a2_iteratedDeriv_e_neg_mul t k]
  rw [norm_mul, norm_pow, norm_e, mul_one, norm_fourier_coeff]

private lemma norm_iteratedDeriv_const_div_sq_le
    (A : ℂ) (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    ‖iteratedDeriv k (fun y : ℝ => A / (y : ℂ) ^ 2) x‖ ≤
      ‖A‖ * (Nat.factorial (k + 1) : ℝ) / |x| ^ (k + 2) := by
  rw [a2_iteratedDeriv_const_div_sq A k hx]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
  simp only [norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact le_rfl

private lemma ofReal_div_sq_eq (A x : ℝ) :
    (((A / x ^ 2 : ℝ)) : ℂ) = ((A : ℂ) / (x : ℂ) ^ 2) := by
  have h : A / x ^ 2 = A * (x ^ 2)⁻¹ := by ring
  rw [h]
  push_cast
  ring

private lemma iteratedDeriv_four_exp_div_sq_bound
    (A : ℂ) (t x : ℝ) (hx : x ≠ 0) :
    ‖iteratedDeriv 4
        (fun y : ℝ => e (-(y * t)) * (A / (y : ℂ) ^ 2)) x‖ ≤
      ∑ i ∈ Finset.range 5,
        (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
          (‖A‖ * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i)) := by
  let F : ℝ → ℂ := fun y => e (-(y * t))
  let G : ℝ → ℂ := fun y => A / (y : ℂ) ^ 2
  change ‖iteratedDeriv 4 (F * G) x‖ ≤ _
  have hCF : ContDiffAt ℝ 4 F x := (a2_contDiff_e_neg_mul t).contDiffAt
  have hCG : ContDiffAt ℝ 4 G x := a2_contDiffAt_const_div_sq A hx
  rw [iteratedDeriv_mul hCF hCG]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i hi => ?_
  have hi4 : i ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hnormF : ‖iteratedDeriv i F x‖ = (2 * π * |t|) ^ i :=
    norm_iteratedDeriv_e_neg_mul t x i
  have hnormG : ‖iteratedDeriv (4 - i) G x‖ ≤
      ‖A‖ * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i) := by
    have := norm_iteratedDeriv_const_div_sq_le A x hx (4 - i)
    have h1 : 4 - i + 1 = 5 - i := by omega
    have h2 : 4 - i + 2 = 6 - i := by omega
    simpa only [h1, h2] using this
  have hchoose : (0 : ℝ) ≤ (Nat.choose 4 i : ℝ) := by positivity
  have hnormchoose : ‖(Nat.choose 4 i : ℂ)‖ = (Nat.choose 4 i : ℝ) := by
    rw [Complex.norm_natCast]
  calc ‖(Nat.choose 4 i : ℂ) * iteratedDeriv i F x * iteratedDeriv (4 - i) G x‖
      = (Nat.choose 4 i : ℝ) * ‖iteratedDeriv i F x‖ * ‖iteratedDeriv (4 - i) G x‖ := by
        rw [norm_mul, norm_mul, hnormchoose]
    _ = (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
          ‖iteratedDeriv (4 - i) G x‖ := by rw [hnormF]
    _ ≤ (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
          (‖A‖ * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i)) := by
        exact mul_le_mul_of_nonneg_left hnormG
          (mul_nonneg hchoose (pow_nonneg (by positivity : 0 ≤ 2 * π * |t|) i))

private lemma numeric_bound_left
    (t : ℝ) (m : ℕ) (hm : 1 ≤ m) (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ) + 1)
    {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    (∑ i ∈ Finset.range 5,
      (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
        (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i))) ≤
      20000000 * (m : ℝ) ^ 4 := by
  have hxpos : 0 < x := by linarith
  have hxabs : |x| = x := abs_of_pos hxpos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht2m : t ≤ 2 * (m : ℝ) := by linarith [htm, hm1]
  have hpi : 2 * π ≤ 6.5 := by linarith [Real.pi_lt_d2]
  have htabs : |t| = t := abs_of_nonneg ht0
  have hlam : 2 * π * |t| ≤ 13 * (m : ℝ) := by
    rw [htabs]
    have h1 : 2 * π * t ≤ 6.5 * t := mul_le_mul_of_nonneg_right hpi ht0
    have h2 : 6.5 * t ≤ 6.5 * (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left ht2m (by norm_num)
    nlinarith
  have hinv : ∀ k : ℕ, (1 : ℝ) / |x| ^ k ≤ (4 : ℝ) ^ k := by
    intro k
    rw [hxabs, one_div, inv_le_iff_one_le_mul₀' (pow_pos hxpos k)]
    have hxpow : (1 / 4 : ℝ) ^ k ≤ x ^ k :=
      pow_le_pow_left₀ (by norm_num) hx k
    have hmul : 4 ^ k * (1 / 4 : ℝ) ^ k ≤ 4 ^ k * x ^ k :=
      mul_le_mul_of_nonneg_left hxpow (by positivity)
    have hone : 4 ^ k * (1 / 4 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have hterm : ∀ i ∈ Finset.range 5,
      (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
        (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i))
      ≤ (Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
          (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i) * (m : ℝ) ^ 4 := by
    intro i hi
    have hi4 : i ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlam_nonneg : 0 ≤ 2 * π * |t| := by positivity
    have hlam_pow : (2 * π * |t|) ^ i ≤ (13 * (m : ℝ)) ^ i :=
      pow_le_pow_left₀ hlam_nonneg hlam i
    have hm_pow : (m : ℝ) ^ i ≤ (m : ℝ) ^ 4 :=
      pow_le_pow_right₀ hm1 hi4
    have hinvk := hinv (6 - i)
    have hdiv : 4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i) ≤
        4 * (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i) := by
      have h := mul_le_mul_of_nonneg_left hinvk
        (by positivity : (0 : ℝ) ≤ 4 * (Nat.factorial (5 - i) : ℝ))
      simpa [div_eq_mul_inv, mul_assoc] using h
    have h1 : (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
        (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i)) ≤
        (Nat.choose 4 i : ℝ) * (13 * (m : ℝ)) ^ i *
          (4 * (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i)) := by
      gcongr
    calc (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
          (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i))
        ≤ (Nat.choose 4 i : ℝ) * (13 * (m : ℝ)) ^ i *
            (4 * (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i)) := h1
      _ = ((Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
            (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i)) * (m : ℝ) ^ i := by
          rw [mul_pow]; ring
      _ ≤ ((Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
            (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i)) * (m : ℝ) ^ 4 := by
          exact mul_le_mul_of_nonneg_left hm_pow (by positivity)
      _ = (Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
            (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i) * (m : ℝ) ^ 4 := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum_const :
      (∑ i ∈ Finset.range 5,
        (Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
          (Nat.factorial (5 - i) : ℝ) * 4 ^ (6 - i)) ≤ 20000000 := by
    norm_num [Finset.sum_range_succ, Nat.choose]
  exact mul_le_mul_of_nonneg_right hsum_const (by positivity)

private lemma numeric_bound_right
    (t : ℝ) (m : ℕ) (hm : 1 ≤ m) (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ) + 1)
    {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    (∑ i ∈ Finset.range 5,
      (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
        (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i))) ≤
      1600000 * (m : ℝ) ^ 4 := by
  have hxpos : 0 < x := by linarith
  have hxabs : |x| = x := abs_of_pos hxpos
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht2m : t ≤ 2 * (m : ℝ) := by linarith [htm, hm1]
  have hpi : 2 * π ≤ 6.5 := by linarith [Real.pi_lt_d2]
  have htabs : |t| = t := abs_of_nonneg ht0
  have hlam : 2 * π * |t| ≤ 13 * (m : ℝ) := by
    rw [htabs]
    have h1 : 2 * π * t ≤ 6.5 * t := mul_le_mul_of_nonneg_right hpi ht0
    have h2 : 6.5 * t ≤ 6.5 * (2 * (m : ℝ)) :=
      mul_le_mul_of_nonneg_left ht2m (by norm_num)
    nlinarith
  have hinv : ∀ k : ℕ, (1 : ℝ) / |x| ^ k ≤ (2 : ℝ) ^ k := by
    intro k
    rw [hxabs, one_div, inv_le_iff_one_le_mul₀' (pow_pos hxpos k)]
    have hxpow : (1 / 2 : ℝ) ^ k ≤ x ^ k :=
      pow_le_pow_left₀ (by norm_num) hx k
    have hmul : 2 ^ k * (1 / 2 : ℝ) ^ k ≤ 2 ^ k * x ^ k :=
      mul_le_mul_of_nonneg_left hxpow (by positivity)
    have hone : 2 ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    linarith
  have hterm : ∀ i ∈ Finset.range 5,
      (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
        (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i))
      ≤ (Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
          (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i) * (m : ℝ) ^ 4 := by
    intro i hi
    have hi4 : i ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlam_nonneg : 0 ≤ 2 * π * |t| := by positivity
    have hlam_pow : (2 * π * |t|) ^ i ≤ (13 * (m : ℝ)) ^ i :=
      pow_le_pow_left₀ hlam_nonneg hlam i
    have hm_pow : (m : ℝ) ^ i ≤ (m : ℝ) ^ 4 :=
      pow_le_pow_right₀ hm1 hi4
    have hinvk := hinv (6 - i)
    have hdiv : 4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i) ≤
        4 * (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i) := by
      have h := mul_le_mul_of_nonneg_left hinvk
        (by positivity : (0 : ℝ) ≤ 4 * (Nat.factorial (5 - i) : ℝ))
      simpa [div_eq_mul_inv, mul_assoc] using h
    have h1 : (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
        (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i)) ≤
        (Nat.choose 4 i : ℝ) * (13 * (m : ℝ)) ^ i *
          (4 * (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i)) := by
      gcongr
    calc (Nat.choose 4 i : ℝ) * (2 * π * |t|) ^ i *
          (4 * (Nat.factorial (5 - i) : ℝ) / |x| ^ (6 - i))
        ≤ (Nat.choose 4 i : ℝ) * (13 * (m : ℝ)) ^ i *
            (4 * (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i)) := h1
      _ = ((Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
            (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i)) * (m : ℝ) ^ i := by
          rw [mul_pow]; ring
      _ ≤ ((Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
            (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i)) * (m : ℝ) ^ 4 := by
          exact mul_le_mul_of_nonneg_left hm_pow (by positivity)
      _ = (Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
            (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i) * (m : ℝ) ^ 4 := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hsum_const :
      (∑ i ∈ Finset.range 5,
        (Nat.choose 4 i : ℝ) * 13 ^ i * 4 *
          (Nat.factorial (5 - i) : ℝ) * 2 ^ (6 - i)) ≤ 1600000 := by
    norm_num [Finset.sum_range_succ, Nat.choose]
  exact mul_le_mul_of_nonneg_right hsum_const (by positivity)

theorem a2_iteratedDeriv_four_left_bound
    (t : ℝ) (m : ℕ) (hm : 1 ≤ m) (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ) + 1)
    {x : ℝ} (hx : (1 / 4 : ℝ) ≤ x) :
    ‖iteratedDeriv 4
      (fun y : ℝ => e (-(y * t)) * (((-4 / y ^ 2 : ℝ)) : ℂ)) x‖ ≤
      20000000 * (m : ℝ) ^ 4 := by
  have hxpos : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hfun : (fun y : ℝ => e (-(y * t)) * (((-4 / y ^ 2 : ℝ)) : ℂ)) =
      fun y : ℝ => e (-(y * t)) * ((-4 : ℂ) / (y : ℂ) ^ 2) := by
    funext y
    rw [ofReal_div_sq_eq (-4) y]
    norm_num
  rw [hfun]
  refine (iteratedDeriv_four_exp_div_sq_bound (-4) t x hxne).trans ?_
  have hnormA : ‖(-4 : ℂ)‖ = 4 := by norm_num
  rw [hnormA]
  exact numeric_bound_left t m hm ht0 htm hx

theorem a2_iteratedDeriv_four_right_bound
    (t : ℝ) (m : ℕ) (hm : 1 ≤ m) (ht0 : 0 ≤ t) (htm : t ≤ (m : ℝ) + 1)
    {x : ℝ} (hx : (1 / 2 : ℝ) ≤ x) :
    ‖iteratedDeriv 4
      (fun y : ℝ => e (-(y * t)) * (((4 / y ^ 2 : ℝ)) : ℂ)) x‖ ≤
      1600000 * (m : ℝ) ^ 4 := by
  have hxpos : 0 < x := by linarith
  have hxne : x ≠ 0 := ne_of_gt hxpos
  have hfun : (fun y : ℝ => e (-(y * t)) * (((4 / y ^ 2 : ℝ)) : ℂ)) =
      fun y : ℝ => e (-(y * t)) * ((4 : ℂ) / (y : ℂ) ^ 2) := by
    funext y
    rw [ofReal_div_sq_eq 4 y]
    norm_num
  rw [hfun]
  refine (iteratedDeriv_four_exp_div_sq_bound (4) t x hxne).trans ?_
  have hnormA : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hnormA]
  exact numeric_bound_right t m hm ht0 htm hx
