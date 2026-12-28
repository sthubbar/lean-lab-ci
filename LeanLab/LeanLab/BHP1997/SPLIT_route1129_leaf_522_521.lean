/-
Split of the open leaf `route1129_leaf_522_521` of SPLIT_route1129_leaf_522_bound.lean into
smaller leaf statements along the steps of the second-difference estimate for the contour
window `W(y, z)` minus `z` times the Perron term `H(y)` of the upper family
`(v / D) b1`.

The leaves are the difference identity `W(y, z') - z' H(y) = (2pi)^{-1} int G(t) y^s k(t, z') dt`
with `k(t, z) = ((1 + z)^s - 1) / s - z` and `s = 1/2 + t I`, the quadratic bound for the
second-difference kernel, the AM-GM integral step `2 |g| <= lam + |g|^2 / lam`, the contour
bound for a generic integrand with mean square `int_{-T}^T |g|^2 <= M`, and the mean square of
the upper family on the critical line. The assembly `route1129_leaf_522_521_split` has the
exact statement of the open leaf and is proved from these leaves with no sorry.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_route1129_leaf_522_bound

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open scoped BigOperators
open MeasureTheory

private theorem route1129_s_ne_zero_r8p3x (t : ℝ) :
    (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

private theorem route1129_cont_cpow_r8p3x {b : ℝ} (hb : 0 < b) :
    Continuous fun t : ℝ => (b : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
  Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hb.ne'))

private theorem route1129_coeff_bound_r8p3x
    {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m) {x : ℝ}
    (hY2 : 2 ≤ x ^ (11 / 20 + ε)) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    ‖((upperNormCoeff ε (fun x m => v / D x m) x m : ℝ) : ℂ)‖ ≤
      |v| / c * (1 + 18 + 18 ^ 2 + 18 ^ 3) := by
  have hm1 : 1 ≤ m := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hmY : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    have h2 := (Finset.mem_Ioc.mp hm).2
    have h3 : (m : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast h2
    have h4 : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
      Nat.floor_le (by linarith)
    linarith
  have hraw := upper_raw_abs_le hε8 hY2 (by omega) hmY
  have hD0 : (0 : ℝ) < D x m := lt_of_lt_of_le hc (hDc x m)
  have hlam : |v / D x m| ≤ |v| / c := by
    rw [abs_div, abs_of_pos hD0]
    exact div_le_div_of_nonneg_left (abs_nonneg v) hc (hDc x m)
  have hdef : upperNormCoeff ε (fun x m => v / D x m) x m =
      (v / D x m) * upperRawWeight ε (x ^ (11 / 20 + ε)) m := by
    unfold upperNormCoeff
    rw [if_pos ⟨hY2, hm⟩]
  rw [hdef, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hlam hraw (abs_nonneg _) (by positivity)

private theorem route1129_dirichlet_mvt_weak_r8p3x :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ) (T : ℝ), 0 ≤ T →
      (∀ n ∈ S, 1 ≤ n) →
      ∫ t in (-T)..T, ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 ≤
        C * ∑ n ∈ S, (T + n) * ‖a n‖ ^ 2 := by
  obtain ⟨Cmv, hCmv⟩ := SPLITLeaf521MVT.leaf521_dirichlet_mvt_of_leaves
  refine ⟨2 + |Cmv|, by positivity, fun S a T hT hS => ?_⟩
  calc
    ∫ t in (-T)..T, ‖∑ n ∈ S, a n * (n : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 ≤
        ∑ n ∈ S, (2 * T + Cmv * n) * ‖a n‖ ^ 2 := hCmv S a T hT hS
    _ ≤ ∑ n ∈ S, (2 + |Cmv|) * (T + n) * ‖a n‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n hn
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hC0 : (0 : ℝ) ≤ |Cmv| := abs_nonneg _
      have hle : Cmv * (n : ℝ) ≤ |Cmv| * n :=
        mul_le_mul_of_nonneg_right (le_abs_self Cmv) hn0
      nlinarith [mul_nonneg hC0 hT, mul_nonneg hC0 hn0]
    _ = (2 + |Cmv|) * ∑ n ∈ S, (T + n) * ‖a n‖ ^ 2 := by
      simp only [Finset.mul_sum, mul_assoc]

private theorem route1129_upper_sq_sum_r8p3x
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c0 : ℝ} (hc : 0 < c0) (hDc : ∀ x m, c0 ≤ D x m) :
    ∃ c C : ℝ, ∀ x : ℝ, C ≤ x →
      ∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ c := by
  let B : ℝ := |v| / c0 * (1 + 18 + 18 ^ 2 + 18 ^ 3)
  refine ⟨0, max 4 (2 * B ^ 2), fun x hx => ?_⟩
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_max_left _ _) hx
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := upper_Y_ge_two hε hx4
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY0 : (0 : ℝ) < Y := by linarith
  have hcoef : ∀ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 ≤ B ^ 2 := by
    intro m hm
    have h := route1129_coeff_bound_r8p3x hε8 v hc hDc hY2 hm
    rw [Complex.norm_real, Real.norm_eq_abs] at h
    have hp : |upperNormCoeff ε (fun x m => v / D x m) x m| ^ 2 ≤ B ^ 2 := by
      apply pow_le_pow_left₀ (abs_nonneg _) _ 2
      simpa only [B] using h
    simpa only [sq_abs] using hp
  have hcard : (rightInterval ε x).card ≤ ⌊2 * Y⌋₊ := by
    unfold rightInterval
    rw [← hY, Nat.card_Ioc]
    omega
  have hcardR : ((rightInterval ε x).card : ℝ) ≤ 2 * Y := by
    have h2 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
    have h3 : ((rightInterval ε x).card : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast hcard
    linarith
  rw [Real.rpow_zero, mul_one]
  calc
    ∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2
        ≤ ∑ _m ∈ rightInterval ε x, B ^ 2 := Finset.sum_le_sum hcoef
    _ = ((rightInterval ε x).card : ℝ) * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Y) * B ^ 2 := mul_le_mul_of_nonneg_right hcardR (sq_nonneg B)
    _ = (2 * B ^ 2) * Y := by ring
    _ ≤ max 4 (2 * B ^ 2) * Y :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hY0.le

private theorem route1129_upperG_mean_square_r8p3x
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c0 : ℝ} (hc : 0 < c0) (hDc : ∀ x m, c0 ≤ D x m) :
    ∃ c C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q, ∀ T : ℝ, 0 ≤ T →
      T ≤ x ^ (11 / 20 + ε) →
      ∫ t in (-T)..T, ‖∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ c := by
  obtain ⟨K, hK0, hK⟩ := route1129_dirichlet_mvt_weak_r8p3x
  obtain ⟨c, C1, hC1⟩ := route1129_upper_sq_sum_r8p3x hε hε8 v hc hDc
  refine ⟨c, max (max C1 1) ((2 * K) * C1), fun x hx q χ T hT0 hTY => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxC : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  set Y : ℝ := x ^ (11 / 20 + ε) with hY
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by linarith) _
  have hJ : ∀ m ∈ rightInterval ε x, Y < (m : ℝ) ∧ 1 ≤ m := by
    intro m hm
    unfold rightInterval at hm
    rw [Finset.mem_Ioc] at hm
    have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h2 : ((⌊Y⌋₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm.1
    push_cast at h2
    exact ⟨by linarith, by omega⟩
  set a : ℕ → ℂ := fun m => (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) /
    (m : ℂ) ^ (1 / 2 : ℂ) with ha
  have hrw : ∀ t : ℝ, (∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ m ∈ rightInterval ε x, a m * (m : ℂ) ^ (-((t : ℂ) * I)) := by
    intro t
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : (m : ℂ) ≠ 0 := by
      have := (hJ m hm).2
      exact_mod_cast (show m ≠ 0 by omega)
    rw [ha, Complex.cpow_add _ _ hm0, Complex.cpow_neg]
    have h1 : (m : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hm0)
    have h2 : (m : ℂ) ^ ((t : ℂ) * I) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hm0)
    field_simp
  have hint : ∫ t in (-T)..T, ‖∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * χ (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 =
      ∫ t in (-T)..T, ‖∑ m ∈ rightInterval ε x, a m * (m : ℂ) ^ (-((t : ℂ) * I))‖ ^ 2 := by
    congr 1
    funext t
    rw [hrw t]
  rw [hint]
  have hmv := hK (rightInterval ε x) a T hT0 (fun m hm => (hJ m hm).2)
  have hterm : ∀ m ∈ rightInterval ε x, (T + m) * ‖a m‖ ^ 2 ≤
      2 * (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 := by
    intro m hm
    obtain ⟨hYm, hm1⟩ := hJ m hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hnorm : ‖a m‖ ^ 2 ≤ (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 / m := by
      have hc : ‖(m : ℂ) ^ (1 / 2 : ℂ)‖ = (m : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_cpow_eq_rpow_re_of_pos hmpos]
        norm_num
      have hcpos : 0 < (m : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hmpos _
      have hsq : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]; norm_num
      have hχ : ‖χ (m : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      rw [ha]
      simp only
      rw [norm_div, norm_mul, hc, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow, hsq]
      apply div_le_div_of_nonneg_right _ hmpos.le
      rw [← sq_abs (upperNormCoeff ε (fun x m => v / D x m) x m)]
      have : ‖χ (m : ZMod q)‖ ^ 2 ≤ 1 := by
        have h0 := norm_nonneg (χ (m : ZMod q))
        nlinarith
      nlinarith [sq_nonneg (|upperNormCoeff ε (fun x m => v / D x m) x m|)]
    have hlin : T + m ≤ 2 * m := by linarith
    have ha0 : 0 ≤ ‖a m‖ ^ 2 := sq_nonneg _
    calc (T + m) * ‖a m‖ ^ 2 ≤ (2 * m) * ‖a m‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hlin ha0
      _ ≤ (2 * m) * ((upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 / m) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = 2 * (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 := by field_simp
  have hL : 0 ≤ Y * Real.log x ^ c :=
    mul_nonneg hY0 (Real.rpow_nonneg (Real.log_nonneg hx1) _)
  calc _ ≤ K * ∑ m ∈ rightInterval ε x, (T + m) * ‖a m‖ ^ 2 := hmv
    _ ≤ K * ∑ m ∈ rightInterval ε x, 2 * (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hK0
    _ = (2 * K) * ∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m) ^ 2 := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (2 * K) * (C1 * Y * Real.log x ^ c) :=
        mul_le_mul_of_nonneg_left (hC1 x hxC) (by positivity)
    _ = ((2 * K) * C1) * (Y * Real.log x ^ c) := by ring
    _ ≤ max (max C1 1) ((2 * K) * C1) * (Y * Real.log x ^ c) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hL
    _ = max (max C1 1) ((2 * K) * C1) * Y * Real.log x ^ c := by ring


/-- LEAF: the difference `W(y, z) - z H(y)` is one contour integral of `g * y^s * k(s)`
with `k(t, z) = ((1 + z)^s - 1) / s - z` and `s = 1/2 + t I`: for a continuous `g`, a positive
`y` and `0 ≤ z`, splitting `(y + y * z)^s = y^s * (1 + z)^s` for positive reals and using
linearity of the interval integral. One identity. -/
theorem route1129_leaf_522_521_identity (g : ℝ → ℂ) (hg : Continuous g) (y z T : ℝ)
    (hy : 0 < y) (hz : 0 ≤ z) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T, g t *
        ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
          (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) -
      (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ)) := by
  have hyz : 0 < y + y * z := by positivity
  have hs : Continuous fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I := by fun_prop
  have hA : Continuous fun t : ℝ => g t *
      ((((y + y * z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    (hg.mul ((route1129_cont_cpow_r8p3x hyz).sub (route1129_cont_cpow_r8p3x hy))).div hs route1129_s_ne_zero_r8p3x
  have hB : Continuous fun t : ℝ => g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    hg.mul (route1129_cont_cpow_r8p3x hy)
  have e1 : (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
        (z : ℂ) * (g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
    rw [intervalIntegral.integral_const_mul]; ring
  have hB' : Continuous fun t : ℝ => (z : ℂ) * (g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
    continuous_const.mul hB
  rw [e1, ← mul_sub, ← intervalIntegral.integral_sub (hA.intervalIntegrable (-T) T)
      (hB'.intervalIntegrable (-T) T)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hsplit : (((y + y * z : ℝ)) : ℂ) = (y : ℂ) * (((1 + z : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hsplit, Complex.mul_cpow_ofReal_nonneg hy.le (by linarith)]
  have := route1129_s_ne_zero_r8p3x t
  field_simp

/-- LEAF: the second-difference kernel is quadratic near `z = 0`: for `0 ≤ z`, a nonzero
complex number `s` with `‖s‖ * z ≤ 1`, the quantity `((1 + z)^s - 1) / s - z` has norm at most
`(‖s‖ + 1) * z ^ 2`. One inequality; the exponential series behind the power function. -/
theorem route1129_leaf_522_521_kernel (z : ℝ) (hz : 0 ≤ z) (s : ℂ) (hs : s ≠ 0)
    (hsz : ‖s‖ * z ≤ 1) :
    ‖((((1 + z : ℝ)) : ℂ) ^ s - 1) / s - (z : ℂ)‖ ≤ (‖s‖ + 1) * z ^ 2 := by
  have h1z : (0 : ℝ) < 1 + z := by linarith
  set ℓ : ℝ := Real.log (1 + z) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hℓz : ℓ ≤ z := by
    have := Real.log_le_sub_one_of_pos h1z; linarith
  have hzℓ : z - ℓ ≤ z ^ 2 := by
    have h := Real.one_sub_inv_le_log_of_pos h1z
    have : 1 - (1 + z)⁻¹ = z / (1 + z) := by field_simp; ring
    rw [this] at h
    have h2 : z - z / (1 + z) = z ^ 2 / (1 + z) := by field_simp; ring
    have h3 : z ^ 2 / (1 + z) ≤ z ^ 2 := div_le_self (by positivity) (by linarith)
    linarith
  have hcp : (((1 + z : ℝ)) : ℂ) ^ s = cexp ((ℓ : ℂ) * s) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast h1z.ne'), hℓ, ofReal_log h1z.le]
  set w : ℂ := (ℓ : ℂ) * s with hw
  have hsn : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hwn : ‖w‖ = ℓ * ‖s‖ := by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hℓ0]
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hwn]; nlinarith
  have hE := norm_exp_sub_one_sub_id_le hw1
  have hsplit : (cexp w - 1) / s - (z : ℂ) = (cexp w - 1 - w) / s + ((ℓ : ℂ) - z) := by
    rw [hw]; field_simp; ring
  rw [hcp, hsplit]
  calc ‖(cexp w - 1 - w) / s + ((ℓ : ℂ) - z)‖
      ≤ ‖(cexp w - 1 - w) / s‖ + ‖((ℓ : ℂ) - z)‖ := norm_add_le _ _
    _ ≤ ‖s‖ * z ^ 2 + z ^ 2 := by
        gcongr
        · rw [norm_div]
          rw [div_le_iff₀ hsn]
          calc ‖cexp w - 1 - w‖ ≤ ‖w‖ ^ 2 := hE
            _ = ℓ ^ 2 * ‖s‖ ^ 2 := by rw [hwn]; ring
            _ ≤ z ^ 2 * ‖s‖ ^ 2 := by gcongr
            _ = ‖s‖ * z ^ 2 * ‖s‖ := by ring
        · rw [← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
          linarith
    _ = (‖s‖ + 1) * z ^ 2 := by ring

/-- LEAF: the AM-GM integral step: if `g` and `F` are continuous on `[-T, T]`, `0 ≤ T`,
`0 < lam`, `0 ≤ K`, `‖F t‖ ≤ K * ‖g t‖` on the interval and `∫_{-T}^T ‖g‖^2 ≤ M`, then
`‖∫_{-T}^T F‖ ≤ K * (T * lam + M / (2 * lam))`, from `2‖g‖ ≤ lam + ‖g‖^2 / lam`.
One inequality. -/
theorem route1129_leaf_522_521_amgm_integral (g F : ℝ → ℂ) (hg : Continuous g) (hF : Continuous F)
    (T lam M K : ℝ) (hT : 0 ≤ T) (hlam : 0 < lam) (hK : 0 ≤ K)
    (hKF : ∀ t ∈ Set.Icc (-T) T, ‖F t‖ ≤ K * ‖g t‖)
    (hM : ∫ t in (-T)..T, ‖g t‖ ^ 2 ≤ M) :
    ‖∫ t in (-T)..T, F t‖ ≤ K * (T * lam + M / (2 * lam)) := by
  have hTT : -T ≤ T := by linarith
  have hgi : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume (-T) T :=
    ((hg.norm).pow 2).intervalIntegrable _ _
  have h1 : ‖∫ t in (-T)..T, F t‖ ≤ ∫ t in (-T)..T, ‖F t‖ :=
    intervalIntegral.norm_integral_le_integral_norm hTT
  have h2 : ∫ t in (-T)..T, ‖F t‖ ≤
      ∫ t in (-T)..T, (K * (lam / 2) + (K / (2 * lam)) * ‖g t‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on hTT (hF.norm.intervalIntegrable _ _)
    · exact (continuous_const.add (continuous_const.mul ((hg.norm).pow 2))).intervalIntegrable _ _
    intro t ht
    have hpt := hKF t ht
    have hsq : ‖g t‖ ≤ lam / 2 + ‖g t‖ ^ 2 / (2 * lam) := by
      rw [div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (‖g t‖ - lam)]
    calc ‖F t‖ ≤ K * ‖g t‖ := hpt
      _ ≤ K * (lam / 2 + ‖g t‖ ^ 2 / (2 * lam)) := mul_le_mul_of_nonneg_left hsq hK
      _ = K * (lam / 2) + (K / (2 * lam)) * ‖g t‖ ^ 2 := by ring
  have h3 : ∫ t in (-T)..T, (K * (lam / 2) + (K / (2 * lam)) * ‖g t‖ ^ 2) =
      (T - -T) * (K * (lam / 2)) + (K / (2 * lam)) * ∫ t in (-T)..T, ‖g t‖ ^ 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const (hgi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have h4 : (K / (2 * lam)) * ∫ t in (-T)..T, ‖g t‖ ^ 2 ≤ (K / (2 * lam)) * M :=
    mul_le_mul_of_nonneg_left hM (by positivity)
  calc ‖∫ t in (-T)..T, F t‖ ≤ _ := h1.trans (h2.trans_eq h3)
    _ ≤ (T - -T) * (K * (lam / 2)) + (K / (2 * lam)) * M := by linarith
    _ = K * (T * lam + M / (2 * lam)) := by field_simp; ring

/-- LEAF: the contour bound for a generic integrand: if `g` is continuous, `0 < y`, `0 ≤ z`,
`2 ≤ T`, `z ≤ 1 / T ^ 2` and `∫_{-T}^T ‖g t‖^2 ≤ M`, then, with `s = 1/2 + t I`,
`‖(2π)⁻¹ ∫_{-T}^T g t * y^s * (((1 + z)^s - 1) / s - z) dt‖ ≤ 2 * z * (y + M / 2) / sqrt T`.
One estimate; the kernel quadratic bound and the AM-GM integral step. -/
theorem route1129_leaf_522_521_contour_bound (g : ℝ → ℂ) (hg : Continuous g) (y z T M : ℝ)
    (hy : 0 < y) (hz : 0 ≤ z) (hT : 2 ≤ T) (hzT : z ≤ 1 / T ^ 2)
    (hM : ∫ t in (-T)..T, ‖g t‖ ^ 2 ≤ M) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
        (((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ))‖ ≤ 2 * z * (y + M / 2) / Real.sqrt T := by
  have hT0 : 0 < T := by linarith
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have hsT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT0
  have hyy : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy.le
  have hTT : Real.sqrt T ^ 2 = T := Real.sq_sqrt hT0.le
  have hzT2 : z * T ^ 2 ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hzT; linarith
  set K : ℝ := Real.sqrt y * (T + 2) * z ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ t ∈ Set.Icc (-T) T, ‖g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
        ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ))‖ ≤ K * ‖g t‖ := by
    intro t ht
    have hts : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    have hsn : ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ T + 1 := by
      calc ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 2 + |t| := by simp
        _ ≤ T + 1 := by linarith
    have hsz : ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * z ≤ 1 := by
      calc ‖(1 / 2 : ℂ) + (t : ℂ) * I‖ * z ≤ (T + 1) * z := mul_le_mul_of_nonneg_right hsn hz
        _ ≤ 1 := by nlinarith
    have hk := route1129_leaf_522_521_kernel z hz _ (route1129_s_ne_zero_r8p3x t) hsz
    have hy2 : ‖(y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ = Real.sqrt y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy, Real.sqrt_eq_rpow]; simp
    rw [norm_mul, norm_mul, hy2]
    calc ‖g t‖ * Real.sqrt y * ‖(((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
          ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ))‖
        ≤ ‖g t‖ * Real.sqrt y * ((‖(1 / 2 : ℂ) + (t : ℂ) * I‖ + 1) * z ^ 2) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ ‖g t‖ * Real.sqrt y * ((T + 2) * z ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = K * ‖g t‖ := by rw [hK]; ring
  have hc : Continuous fun t : ℝ => g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
        ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ)) := by
    have h1z : (0 : ℝ) < 1 + z := by linarith
    exact (hg.mul (route1129_cont_cpow_r8p3x hy)).mul ((((route1129_cont_cpow_r8p3x h1z).sub continuous_const).div
      (by fun_prop) route1129_s_ne_zero_r8p3x).sub continuous_const)
  have hlam : 0 < Real.sqrt y / Real.sqrt T := div_pos hsy hsT
  have hA := route1129_leaf_522_521_amgm_integral g _ hg hc T (Real.sqrt y / Real.sqrt T) M K hT0.le hlam hK0 hpt hM
  have hcn : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply inv_le_one_of_one_le₀
    nlinarith [Real.pi_gt_three]
  rw [norm_mul]
  have hI0 : 0 ≤ ‖∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
        ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ))‖ := norm_nonneg _
  have hM0 : 0 ≤ M := le_trans (intervalIntegral.integral_nonneg (by linarith)
    (fun t _ => by positivity)) hM
  have heq : K * (T * (Real.sqrt y / Real.sqrt T) + M / (2 * (Real.sqrt y / Real.sqrt T))) =
      (T + 2) * z ^ 2 * Real.sqrt T * (y + M / 2) := by
    have halg : ∀ a b : ℝ, 0 < a → 0 < b → a * (b ^ 2 + 2) * z ^ 2 *
        (b ^ 2 * (a / b) + M / (2 * (a / b))) = (b ^ 2 + 2) * z ^ 2 * b * (a ^ 2 + M / 2) := by
      intro a b ha hb
      field_simp
    have := halg (Real.sqrt y) (Real.sqrt T) hsy hsT
    rw [hTT, hyy] at this
    rw [hK]; exact this
  have hfin : (T + 2) * z ^ 2 * Real.sqrt T * (y + M / 2) ≤ 2 * z * (y + M / 2) / Real.sqrt T := by
    rw [le_div_iff₀ hsT]
    have hA0 : 0 ≤ y + M / 2 := by positivity
    have : (T + 2) * z ^ 2 * Real.sqrt T * Real.sqrt T ≤ 2 * z := by
      rw [mul_assoc _ (Real.sqrt T), ← sq, hTT]
      have h1 : (T + 2) * z ^ 2 * T ≤ (2 * T) * z ^ 2 * T := by
        apply mul_le_mul_of_nonneg_right _ hT0.le
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg z)
        linarith
      have h2 : (2 * T) * z ^ 2 * T = 2 * z * (z * T ^ 2) := by ring
      have h3 : 2 * z * (z * T ^ 2) ≤ 2 * z * 1 := mul_le_mul_of_nonneg_left hzT2 (by linarith)
      linarith
    nlinarith
  calc _ ≤ 1 * ‖∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
      (((((1 + z : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
        ((1 / 2 : ℂ) + (t : ℂ) * I) - (z : ℂ))‖ := mul_le_mul_of_nonneg_right hcn hI0
    _ ≤ _ := by rw [one_mul]; exact hA.trans (heq ▸ hfin)

/-- LEAF: the mean square of the upper family on the critical line: there is `cG` and `CG`
so that for every `x ≥ CG`, every `q ≥ 1` and every `0 ≤ T ≤ x^(11/20 + ε)`, the integral of
the squared norm of the upper Dirichlet polynomial with the trivial character over `[-T, T]`
is at most `CG * x^(11/20 + ε) * (log x)^{cG}`. One estimate; the coefficient bound
`|upperNormCoeff ε (v / D ·) x m| ≤ |v| / c * (1 + 18 + 18^2 + 18^3)` on the short interval
and the mean value theorem for Dirichlet polynomials. -/
theorem route1129_leaf_522_521_mean_square {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ)
    {D : ℝ → ℕ → ℝ} {c0 : ℝ} (hc : 0 < c0) (hDc : ∀ x m, c0 ≤ D x m) :
    ∃ cG CG : ℝ, ∀ x : ℝ, CG ≤ x → ∀ q : ℕ, 1 ≤ q → ∀ T : ℝ, 0 ≤ T →
      T ≤ x ^ (11 / 20 + ε) →
      ∫ t in (-T)..T, ‖∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
            (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        CG * x ^ (11 / 20 + ε) * Real.log x ^ cG := by
  obtain ⟨cG, CG, hG⟩ := route1129_upperG_mean_square_r8p3x hε hε8 v hc hDc
  exact ⟨cG, CG, fun x hx q hq T hT0 hTY => hG x hx q 1 T hT0 hTY⟩

/-! ### Helpers for the assembly, all proved -/

/-- The critical-line exponent `s = 1/2 + t * I` never vanishes. -/
private theorem route1129_split_522_521_s_ne_zero (t : ℝ) :
    (1 / 2 : ℂ) + (t : ℂ) * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- Continuity of the critical-line exponent. -/
private theorem route1129_split_522_521_s_continuous :
    Continuous (fun t : ℝ => (1 / 2 : ℂ) + (t : ℂ) * I) := by
  fun_prop

/-- Continuity of `t ↦ y ^ (1/2 + t I)` for a positive real `y`. -/
private theorem route1129_split_522_521_y_cpow {y : ℝ} (hy : 0 < y) :
    Continuous fun t : ℝ => (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
  Continuous.const_cpow route1129_split_522_521_s_continuous
    (Or.inl (by exact_mod_cast hy.ne'))

/-- Continuity of the upper Dirichlet polynomial on the critical line. -/
private theorem route1129_split_522_521_G_continuous (ε : ℝ) (v : ℝ) (D : ℝ → ℕ → ℝ)
    (x : ℝ) (q : ℕ) (hY2 : 2 ≤ x ^ (11 / 20 + ε)) :
    Continuous fun t : ℝ => ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
        (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  refine continuous_finsetSum _ (fun m hm => ?_)
  have hm1 : 1 ≤ m := by
    unfold rightInterval at hm
    rw [Finset.mem_Ioc] at hm
    have hfloor : (2 : ℕ) ≤ ⌊x ^ (11 / 20 + ε)⌋₊ := Nat.le_floor (by exact_mod_cast hY2)
    omega
  have hm0 : (m : ℂ) ≠ 0 := by
    have h : m ≠ 0 := by omega
    exact_mod_cast h
  exact continuous_const.div
    (Continuous.const_cpow route1129_split_522_521_s_continuous (Or.inl hm0))
    (fun t => by
      rw [Complex.cpow_ne_zero_iff]
      exact Or.inl hm0)

/-- The sieve bound `sieveQ ε x ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ)`. -/
private theorem route1129_split_522_521_sieveQ_bound {ε x : ℝ} (hY : 1 ≤ x ^ (11 / 20 + ε)) :
    (sieveQ ε x : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) := by
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := le_trans zero_le_one hY
  unfold sieveQ
  calc
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 :=
      Nat.floor_le (by positivity)
    _ ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) :=
      div_le_self (by positivity) (by norm_num)
    _ = (x ^ (11 / 20 + ε)) ^ ((1 / 16 : ℝ) - 1 / 10 ^ 5) := by
      rw [← Real.rpow_mul hY0]
      congr 1
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)

/-- `log w ≤ 2 * sqrt w` for `w ≥ 1`. -/
private theorem route1129_split_522_521_log_le_two_sqrt {w : ℝ} (hw : 1 ≤ w) :
    Real.log w ≤ 2 * Real.sqrt w := by
  have h1 : 0 < w := by linarith
  have h3 : Real.log w = 2 * Real.log (Real.sqrt w) := by
    conv_lhs => rw [← Real.sq_sqrt h1.le]
    rw [Real.log_pow]
    norm_num
  rw [h3]
  have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h1)
  have h5 : Real.sqrt w ≤ Real.sqrt w := le_refl _
  linarith

/-- For any fixed `B ≥ 0`, eventually `log x ^ B ≤ sqrt (exp (log x ^ (1 / 3 : ℝ)))`. -/
private theorem route1129_split_522_521_eventually_log_power {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ B ≤ Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp ((12 * (B + 1)) ^ 6))] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : (12 * (B + 1)) ^ 6 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have h12 : (1 : ℝ) ≤ 12 * (B + 1) := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have h1 : (1 : ℝ) ≤ (12 * (B + 1)) ^ 6 := by
      calc (1 : ℝ) = 1 ^ 6 := by norm_num
        _ ≤ (12 * (B + 1)) ^ 6 := pow_le_pow_left₀ (by norm_num) h12 6
    linarith
  have hL0 : 0 ≤ Real.log x := by linarith
  have hLLL : Real.log (Real.log x) ≤ 6 * Real.log x ^ (1 / 6 : ℝ) := by
    have h13 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have hsqrt : Real.sqrt (Real.log x ^ (1 / 3 : ℝ)) = Real.log x ^ (1 / 6 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL0]
      norm_num
    have h2 := route1129_split_522_521_log_le_two_sqrt h13
    have hLp : 0 < Real.log x := by linarith
    rw [Real.log_rpow hLp, hsqrt] at h2
    linarith
  have hL16 : (12 * (B + 1)) ≤ Real.log x ^ (1 / 6 : ℝ) := by
    have h4 : ((12 * (B + 1)) ^ 6) ^ (1 / 6 : ℝ) = 12 * (B + 1) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h4]
    exact Real.rpow_le_rpow (by positivity) hL (by norm_num)
  have hfin : B * Real.log (Real.log x) ≤ Real.log x ^ (1 / 3 : ℝ) / 2 := by
    have h1 : B * Real.log (Real.log x) ≤ B * (6 * Real.log x ^ (1 / 6 : ℝ)) :=
      mul_le_mul_of_nonneg_left hLLL hB
    have h2 : B * (6 * Real.log x ^ (1 / 6 : ℝ)) = 6 * B * Real.log x ^ (1 / 6 : ℝ) := by ring
    have hLp0 : 0 < Real.log x := by linarith
    have h3 : Real.log x ^ (1 / 3 : ℝ) = Real.log x ^ (1 / 6 : ℝ) * Real.log x ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hLp0]
      norm_num
    have h16 : 0 ≤ Real.log x ^ (1 / 6 : ℝ) := Real.rpow_nonneg hL0 _
    have h12' : 12 * B ≤ Real.log x ^ (1 / 6 : ℝ) := by linarith
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_right h12' h16]
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < Real.log x)]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
  have hfin' : B * Real.log (Real.log x) ≤ Real.log x ^ (1 / 3 : ℝ) / 2 := hfin
  exact Real.exp_le_exp.mpr (by linarith [hfin'])

/-- The combined eventual window for the assembly. -/
private theorem route1129_split_522_521_eventually_bundle (c0 A CG : ℝ) (hA : 0 < A)
    (hc0 : 0 ≤ c0) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 10 : ℝ) ∧ 6 ≤ x ^ (1 / 10 : ℝ)) ∧
      Real.log x ^ (c0 + A) ≤ Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ∧
      Real.exp 100 ≤ x ∧ CG ≤ x := by
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 100),
    route1129_split_522_521_eventually_log_power (B := c0 + A) (by linarith),
    Filter.eventually_ge_atTop CG] with x h100 hLD hCG
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) h100
  have hL : (100 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr h100
  have hL1 : 1 ≤ Real.log x := by linarith
  have hL0 : 0 ≤ Real.log x := by linarith
  have h1 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have h2 : Real.log x ^ (1 / 2 : ℝ) ≤ Real.log x / 10 := by
    rw [← Real.sqrt_eq_rpow]
    have h10 : (10 : ℝ) ≤ Real.sqrt (Real.log x) := by
      have h4 : Real.sqrt 100 ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hL
      have h5 : Real.sqrt 100 = 10 := by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hsq : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
      Real.mul_self_sqrt hL0
    have h7 := Real.sqrt_nonneg (Real.log x)
    nlinarith
  have h4 : Real.log x ^ (1 / 3 : ℝ) ≤ Real.log x / 10 := le_trans h1 h2
  have h5 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (Real.log x / 10) :=
    Real.exp_le_exp.mpr h4
  have h6 : Real.exp (Real.log x / 10) = x ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    ring
  have hT10 : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (1 / 10 : ℝ) := h6 ▸ h5
  have h10' : (10 : ℝ) ≤ Real.log x / 10 := by linarith
  have h7 : Real.exp 10 ≤ Real.exp (Real.log x / 10) := Real.exp_le_exp.mpr h10'
  have h8 : (6 : ℝ) ≤ Real.exp 10 := by
    have h := Real.add_one_le_exp (10 : ℝ)
    linarith
  have h610 : (6 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
    rw [← h6]
    linarith
  exact ⟨⟨hT10, h610⟩, hLD, h100, hCG⟩


/-! ### The assembly -/

/-- The assembly: the exact statement of `route1129_leaf_522_521`, proved from the five
new leaves with no sorry. -/
theorem route1129_leaf_522_521_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (v : ℝ) {D : ℝ → ℕ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z' : ℝ, (((q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z' ∧
          z' ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) ∨ z' = (1 / (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ^ 2 : ℝ)) →
        ∀ y ∈ Set.Icc (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε)),
          ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * ((((y + y * z' : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) / ((1 / 2 : ℂ) + (t : ℂ) * I)) - (z' : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))), (∑ m ∈ rightInterval ε x, (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ (((1 / 2 : ℂ) + (t : ℂ) * I))) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤
            C * z' * y * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨cG, CG, hG⟩ := route1129_leaf_522_521_mean_square hε hε8 v hc hDc
  set c0 : ℝ := max cG 0 with hc0def
  have hc0 : 0 ≤ c0 := le_max_right _ _
  have ev := route1129_split_522_521_eventually_bundle c0 A CG hA hc0
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp ev
  refine ⟨max X (2 * (1 + |CG|)), fun x hx q hq hqQ z' hz' y hy => ?_⟩
  obtain ⟨⟨hT10, h610⟩, hLD, h100, hxCG⟩ := hX x (le_trans (le_max_left _ _) hx)
  have hxe : Real.exp 1 ≤ x :=
    le_trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 100)) h100
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ), hxe]
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact hxe
  have hL100 : (100 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr h100
  have hL0 : 0 ≤ Real.log x := by linarith
  have hY2 : 2 ≤ x ^ (11 / 20 + ε) := by
    have he : x ^ (11 / 20 + ε) = Real.exp ((11 / 20 + ε) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx0]
      congr 1
      ring
    rw [he]
    have h55 : (50 : ℝ) ≤ (11 / 20 + ε) * Real.log x := by nlinarith [hε]
    have h2 : Real.exp 50 ≤ Real.exp ((11 / 20 + ε) * Real.log x) := Real.exp_le_exp.mpr h55
    have h3 : (2 : ℝ) ≤ Real.exp 50 := by
      have h4 := Real.add_one_le_exp (50 : ℝ)
      linarith
    linarith
  have hy0 : 0 < y := by have h := hy.1; linarith
  have hYy : x ^ (11 / 20 + ε) ≤ 2 * y := by have h := hy.1; linarith
  -- the scale `z'` is small: it is at most `1 / T ^ 2`
  have hzT : 0 ≤ z' ∧ z' ≤ 1 / Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by
    rcases hz' with ⟨hlo, hhi⟩ | rfl
    · have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx1 (by linarith)
      have hQ := route1129_split_522_521_sieveQ_bound (ε := ε) (x := x) hY1
      have hqQ' : (q : ℝ) ≤ sieveQ ε x := by exact_mod_cast hqQ
      have hQ0 : (0 : ℝ) ≤ (sieveQ ε x : ℝ) := Nat.cast_nonneg _
      have hY16 : 0 ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hqQY : (q : ℝ) * sieveQ ε x ≤ (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) *
          (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) :=
        mul_le_mul (hqQ'.trans hQ) hQ hQ0 hY16
      have hYY : (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) * (x ^ (11 / 20 + ε)) ^ (1 / 16 : ℝ) =
          x ^ ((11 / 20 + ε) / 8) := by
        rw [← Real.rpow_add (Real.rpow_pos_of_pos hx0 _), ← Real.rpow_mul hx0.le]
        congr 1
        ring
      have hT0' : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
      have hT2' : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 ≤ x ^ (2 / 10 : ℝ) := by
        calc Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2
            ≤ (x ^ (1 / 10 : ℝ)) ^ 2 := pow_le_pow_left₀ hT0'.le hT10 2
          _ = x ^ (2 / 10 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            norm_num
      have hsum : x ^ ((11 / 20 + ε) / 8) * x ^ (2 / 10 : ℝ) * x ^ (1 / 10 : ℝ) ≤
          x ^ (11 / 20 + ε) := by
        rw [← Real.rpow_add (by linarith : (0 : ℝ) < x),
          ← Real.rpow_add (by linarith : (0 : ℝ) < x)]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hQT : 6 * (q : ℝ) * (sieveQ ε x : ℝ) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 ≤
          x ^ (11 / 20 + ε) := by
        have hx10 : 0 ≤ x ^ (1 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
        have hxa : 0 ≤ x ^ ((11 / 20 + ε) / 8) := Real.rpow_nonneg (by linarith) _
        have hxb : 0 ≤ x ^ (2 / 10 : ℝ) := Real.rpow_nonneg (by linarith) _
        calc 6 * (q : ℝ) * (sieveQ ε x : ℝ) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2
            = 6 * ((q : ℝ) * sieveQ ε x) * Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by ring
          _ ≤ x ^ (1 / 10 : ℝ) * x ^ ((11 / 20 + ε) / 8) * x ^ (2 / 10 : ℝ) := by
              apply mul_le_mul _ hT2' (by positivity) (by positivity)
              exact mul_le_mul h610 (hqQY.trans_eq hYY) (by positivity) hx10
          _ ≤ x ^ (11 / 20 + ε) := by
              have hcomm : x ^ (1 / 10 : ℝ) * x ^ ((11 / 20 + ε) / 8) * x ^ (2 / 10 : ℝ) =
                  x ^ ((11 / 20 + ε) / 8) * x ^ (2 / 10 : ℝ) * x ^ (1 / 10 : ℝ) := by ring
              rw [hcomm]
              exact hsum
      have hdiv : 6 * (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤
          1 / Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < x ^ (11 / 20 + ε))
          (by positivity : (0 : ℝ) < Real.exp (Real.log x ^ (1 / 3 : ℝ)) ^ 2)]
        have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
        nlinarith [hQT]
      exact ⟨le_trans (by positivity) hlo, hhi.trans hdiv⟩
    · exact ⟨by positivity, le_of_eq rfl⟩
  obtain ⟨hz0, hzT2⟩ := hzT
  have hT0' : 0 < Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_pos _
  have hT2 : 2 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := by
    have h1 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    have h2 : Real.exp 1 ≤ Real.exp (Real.log x ^ (1 / 3 : ℝ)) := Real.exp_le_exp.mpr h1
    have h3 := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hTY : Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ x ^ (11 / 20 + ε) :=
    le_trans hT10 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  -- continuity of the upper Dirichlet polynomial on the contour
  have hgc : Continuous fun t : ℝ => ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) :=
    route1129_split_522_521_G_continuous ε v D x q hY2
  -- the mean square of the upper Dirichlet polynomial
  have hM : ∫ t in (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
      ‖∑ m ∈ rightInterval ε x,
        (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      CG * x ^ (11 / 20 + ε) * Real.log x ^ cG :=
    hG x hxCG q hq (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (Real.exp_pos _).le hTY
  -- the difference is one contour integral
  have hid := route1129_leaf_522_521_identity
    (fun t : ℝ => ∑ m ∈ rightInterval ε x,
      (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
    hgc y z' (Real.exp (Real.log x ^ (1 / 3 : ℝ))) hy0 hz0
  rw [hid]
  -- the contour bound, then the arithmetic
  have hB : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in
        (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        (fun t : ℝ => ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) t *
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
            (((((1 + z' : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
              ((1 / 2 : ℂ) + (t : ℂ) * I) - (z' : ℂ))‖ ≤
      2 * z' * (y + CG * x ^ (11 / 20 + ε) * Real.log x ^ cG / 2) /
        Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) :=
    route1129_leaf_522_521_contour_bound _ hgc y z' _ _ hy0 hz0 hT2 hzT2 hM
  have hLc : Real.log x ^ cG ≤ Real.log x ^ c0 :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
  have hLc1 : 1 ≤ Real.log x ^ c0 := Real.one_le_rpow hL1 (le_max_right _ _)
  have hLcpos : 0 ≤ Real.log x ^ cG := Real.rpow_nonneg hL0 _
  have hMy : CG * x ^ (11 / 20 + ε) * Real.log x ^ cG / 2 ≤ |CG| * y * Real.log x ^ c0 := by
    have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
    have h1 : CG * x ^ (11 / 20 + ε) * Real.log x ^ cG ≤
        |CG| * x ^ (11 / 20 + ε) * Real.log x ^ cG :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hY0) hLcpos
    have h2 : |CG| * x ^ (11 / 20 + ε) * Real.log x ^ cG ≤
        |CG| * (2 * y) * Real.log x ^ c0 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hYy (abs_nonneg _)) hLc hLcpos (by positivity)
    linarith
  have hyM : y + CG * x ^ (11 / 20 + ε) * Real.log x ^ cG / 2 ≤
      (1 + |CG|) * y * Real.log x ^ c0 := by
    have h1 : y ≤ y * Real.log x ^ c0 := by
      have h := mul_le_mul_of_nonneg_left hLc1 hy0.le
      nlinarith [h]
    have h2 := hMy
    nlinarith [abs_nonneg CG]
  have hLp : 0 < Real.log x := by linarith
  have hsplit : Real.log x ^ c0 = Real.log x ^ (c0 + A) * Real.log x ^ (-A) := by
    rw [← Real.rpow_add hLp]
    congr 1
    ring
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hsT : 0 < Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) := Real.sqrt_pos.mpr (Real.exp_pos _)
  have hTD : Real.log x ^ (c0 + A) ≤ Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) := hLD
  have hkey : Real.log x ^ c0 / Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) ≤
      Real.log x ^ (-A) := by
    rw [div_le_iff₀ hsT, hsplit]
    calc Real.log x ^ (c0 + A) * Real.log x ^ (-A) ≤
          Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_right hTD hLA
      _ = Real.log x ^ (-A) * Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) := by ring
  have hCbig : 2 * (1 + |CG|) ≤ max X (2 * (1 + |CG|)) := le_max_right _ _
  calc ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in
        (-Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(Real.exp (Real.log x ^ (1 / 3 : ℝ))),
        (fun t : ℝ => ∑ m ∈ rightInterval ε x,
          (upperNormCoeff ε (fun x m => v / D x m) x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) t *
            (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) *
            (((((1 + z' : ℝ)) : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) - 1) /
              ((1 / 2 : ℂ) + (t : ℂ) * I) - (z' : ℂ))‖
      ≤ 2 * z' * (y + CG * x ^ (11 / 20 + ε) * Real.log x ^ cG / 2) /
        Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) := hB
    _ ≤ 2 * z' * ((1 + |CG|) * y * Real.log x ^ c0) /
        Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ))) := by
        apply div_le_div_of_nonneg_right _ hsT.le
        exact mul_le_mul_of_nonneg_left hyM (by positivity)
    _ = 2 * (1 + |CG|) * z' * y *
        (Real.log x ^ c0 / Real.sqrt (Real.exp (Real.log x ^ (1 / 3 : ℝ)))) := by ring
    _ ≤ 2 * (1 + |CG|) * z' * y * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ max X (2 * (1 + |CG|)) * z' * y * Real.log x ^ (-A) := by
        apply mul_le_mul_of_nonneg_right _ hLA
        apply mul_le_mul_of_nonneg_right _ hy0.le
        exact mul_le_mul_of_nonneg_right hCbig hz0

end LeanLab.BHP1997.DecompC165d
