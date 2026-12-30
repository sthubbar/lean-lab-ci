/-
Split of Kaniecki1995.Decomp95.selberg_bound into four steps: the pole term
estimate, the trivial-zero series estimate, the zero-sum identity with a
bounded complex coefficient, and nonnegativity of the zero mass. The assembly
proves the exact target statement with no remaining sorry.
-/
import LeanLab.Kaniecki1995.Decomp95

namespace LeanLab.Kaniecki1995.Decomp95

open Real Complex Finset
open scoped ArithmeticFunction.vonMangoldt

/-- Helper: `x ^ (1 - sigma x c) = x ^ (1/2) * exp (-c)`. -/
private lemma rpow_one_sub_sigma_k7q2 {x c : ℝ} (hx : 1 < x) :
    x ^ (1 - sigma x c) = x ^ (1 / 2 : ℝ) * Real.exp (-c) := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hsplit : (1 : ℝ) - sigma x c = 1 / 2 + (-c) / Real.log x := by
    unfold sigma
    ring
  have h2 : x ^ ((-c) / Real.log x) = Real.exp (-c) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    field_simp [hlog]
  rw [hsplit, Real.rpow_add hx0, h2]

/-- Helper: `x ^ (a * (1 - sigma x c)) = x ^ (a/2) * exp (-(a c))`. -/
private lemma rpow_mul_one_sub_sigma_k7q2 {x a c : ℝ} (hx : 1 < x) :
    x ^ (a * (1 - sigma x c)) = x ^ (a / 2) * Real.exp (-(a * c)) := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hsplit : a * (1 - sigma x c) = a / 2 + (-(a * c)) / Real.log x := by
    unfold sigma
    field_simp [hlog]
    ring
  have h2 : x ^ ((-(a * c)) / Real.log x) = Real.exp (-(a * c)) := by
    rw [Real.rpow_def_of_pos hx0]
    congr 1
    field_simp [hlog]
  rw [hsplit, Real.rpow_add hx0, h2]

/-- LEAF: bounds the pole term of the Selberg explicit formula by the two
exponential terms divided by `t ^ 2`. -/
theorem leaf_selberg_pole_bound (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ‖((x : ℂ) ^ ((a : ℂ) * (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) -
      (x : ℂ) ^ (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) /
        (1 - ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2‖ ≤
      1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have ht0 : 0 < t := by linarith
  let s : ℂ := (sigma x c : ℂ) + (t : ℂ) * I
  have hnum : ‖(x : ℂ) ^ ((a : ℂ) * (1 - s)) - (x : ℂ) ^ (1 - s)‖ ≤
      Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ) := by
    calc
      ‖(x : ℂ) ^ ((a : ℂ) * (1 - s)) - (x : ℂ) ^ (1 - s)‖
          ≤ ‖(x : ℂ) ^ ((a : ℂ) * (1 - s))‖ + ‖(x : ℂ) ^ (1 - s)‖ := norm_sub_le _ _
      _ = x ^ (a * (1 - sigma x c)) + x ^ (1 - sigma x c) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,
              Complex.norm_cpow_eq_rpow_re_of_pos hx0]
            congr 1
            · congr 1
              simp [s, Complex.mul_re, Complex.add_re, Complex.sub_re]
            · congr 1
              simp [s, Complex.add_re, Complex.sub_re]
      _ = Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ) := by
            rw [rpow_mul_one_sub_sigma_k7q2 hx, rpow_one_sub_sigma_k7q2 hx]
            ring
  have hsq : ‖1 - s‖ ^ 2 = (1 - sigma x c) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [s, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
    ring
  have hden : t ^ 2 ≤ ‖(1 - s) ^ 2‖ := by
    rw [norm_pow, hsq]
    nlinarith [sq_nonneg (1 - sigma x c)]
  have ht2 : 0 < t ^ 2 := by positivity
  have hdenpos : 0 < ‖(1 - s) ^ 2‖ := lt_of_lt_of_le ht2 hden
  rw [norm_div]
  calc
    ‖(x : ℂ) ^ ((a : ℂ) * (1 - s)) - (x : ℂ) ^ (1 - s)‖ / ‖(1 - s) ^ 2‖
        ≤ ‖(x : ℂ) ^ ((a : ℂ) * (1 - s)) - (x : ℂ) ^ (1 - s)‖ / t ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) ht2 hden
    _ ≤ (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) / t ^ 2 :=
          div_le_div_of_nonneg_right hnum ht2.le
    _ = 1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
          Real.exp (-c) * x ^ (1 / 2 : ℝ)) := by ring

private lemma re_neg_two_shift_add_s_k7q2 (q : ℕ) (σ t : ℝ) :
    (-(2 * ((q : ℂ) + 1) + ((σ : ℂ) + (t : ℂ) * I))).re =
      -(2 * ((q : ℝ) + 1) + σ) := by
  simp [Complex.add_re, Complex.mul_re, Complex.neg_re]

private lemma re_neg_mul_a_two_shift_add_s_k7q2 (q : ℕ) (a σ t : ℝ) :
    (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((σ : ℂ) + (t : ℂ) * I)))).re =
      -(a * (2 * ((q : ℝ) + 1) + σ)) := by
  simp [Complex.mul_re, Complex.add_re, Complex.neg_re]

private lemma rpow_neg_two_shift_k7q2 {x : ℝ} (hx : 1 < x) (q : ℕ) (σ : ℝ) :
    x ^ (-(2 * ((q : ℝ) + 1) + σ)) =
      x ^ (-σ) * (x ^ (-2 : ℝ)) ^ (q + 1) := by
  have hx0 : 0 < x := by linarith
  have harg : -(2 * ((q : ℝ) + 1) + σ) = (-σ) + (-2) * ((q + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg, Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le (-2) (q + 1)]

private lemma rpow_neg_a_shift_k7q2 {x a : ℝ} (hx : 1 < x) (q : ℕ) (σ : ℝ) :
    x ^ (-(a * (2 * ((q : ℝ) + 1) + σ))) =
      x ^ (-(a * σ)) * (x ^ (-(2 * a)) : ℝ) ^ (q + 1) := by
  have hx0 : 0 < x := by linarith
  have harg : -(a * (2 * ((q : ℝ) + 1) + σ)) =
      (-(a * σ)) + (-(2 * a)) * ((q + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [harg, Real.rpow_add hx0, Real.rpow_mul_natCast hx0.le (-(2 * a)) (q + 1)]

private lemma hasSum_pow_shift_k7q2 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun q : ℕ => r ^ (q + 1)) (r / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
  simpa [div_eq_mul_inv, pow_succ'] using h

private lemma rpow_neg_two_div_k7q2 {x : ℝ} (hx : 1 < x) :
    x ^ (-2 : ℝ) / (1 - x ^ (-2 : ℝ)) = 1 / (x ^ 2 - 1) := by
  have hx0 : 0 < x := by linarith
  have hx2 : 1 < x ^ 2 := by nlinarith
  have hpow : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.rpow_two]
  rw [hpow]
  field_simp

private lemma rpow_neg_two_a_div_k7q2 {x a : ℝ} (hx : 1 < x) (ha : 1 < a) :
    x ^ (-(2 * a) : ℝ) / (1 - x ^ (-(2 * a) : ℝ)) = 1 / (x ^ (2 * a) - 1) := by
  have hx0 : 0 < x := by linarith
  have hgt : 1 < x ^ (2 * a) := Real.one_lt_rpow hx (by linarith)
  have hpow : x ^ (-(2 * a) : ℝ) = (x ^ (2 * a))⁻¹ :=
    Real.rpow_neg hx0.le (2 * a)
  rw [hpow]
  field_simp

/-- LEAF: bounds the series over the trivial zeros by the two reciprocal
power terms appearing in the elementary remainder. -/
theorem leaf_selberg_trivial_sum_bound (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ‖(∑' q : ℕ,
      (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))) -
        (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))))) /
       (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2))‖ ≤
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  let s : ℂ := (sigma x c : ℂ) + (t : ℂ) * I
  let f : ℕ → ℂ := fun q : ℕ =>
    (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + s)) -
      (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + s)))) /
      (2 * ((q : ℂ) + 1) + s) ^ 2)
  let A : ℝ := x ^ (-(sigma x c))
  let B : ℝ := x ^ (-(a * sigma x c))
  let r1 : ℝ := x ^ (-2 : ℝ)
  let r2 : ℝ := x ^ (-(2 * a))
  change ‖∑' q : ℕ, f q‖ ≤
    1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
      1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))
  have hterm : ∀ q : ℕ, ‖f q‖ ≤
      (1 / t ^ 2) * (A * r1 ^ (q + 1) + B * r2 ^ (q + 1)) := by
    intro q
    let e1 : ℂ := -(2 * ((q : ℂ) + 1) + s)
    let e2 : ℂ := -((a : ℂ) * (2 * ((q : ℂ) + 1) + s))
    let den : ℂ := 2 * ((q : ℂ) + 1) + s
    have hfq : f q = ((x : ℂ) ^ e1 - (x : ℂ) ^ e2) / den ^ 2 := rfl
    have he1re : e1.re = -(2 * ((q : ℝ) + 1) + sigma x c) := by
      dsimp [e1, s]
      exact re_neg_two_shift_add_s_k7q2 q (sigma x c) t
    have he2re : e2.re = -(a * (2 * ((q : ℝ) + 1) + sigma x c)) := by
      dsimp [e2, s]
      exact re_neg_mul_a_two_shift_add_s_k7q2 q a (sigma x c) t
    have hnum : ‖(x : ℂ) ^ e1 - (x : ℂ) ^ e2‖ ≤
        x ^ (-(2 * ((q : ℝ) + 1) + sigma x c)) +
          x ^ (-(a * (2 * ((q : ℝ) + 1) + sigma x c))) := by
      calc
        ‖(x : ℂ) ^ e1 - (x : ℂ) ^ e2‖
            ≤ ‖(x : ℂ) ^ e1‖ + ‖(x : ℂ) ^ e2‖ := norm_sub_le _ _
        _ = x ^ e1.re + x ^ e2.re := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0,
                Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        _ = x ^ (-(2 * ((q : ℝ) + 1) + sigma x c)) +
              x ^ (-(a * (2 * ((q : ℝ) + 1) + sigma x c))) := by
              rw [he1re, he2re]
    have hsq : ‖den‖ ^ 2 = (2 * ((q : ℝ) + 1) + sigma x c) ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [den, s, Complex.add_re, Complex.add_im, Complex.sub_re]
      ring
    have hden : t ^ 2 ≤ ‖den ^ 2‖ := by
      rw [norm_pow, hsq]
      nlinarith [sq_nonneg (2 * ((q : ℝ) + 1) + sigma x c)]
    have ht2 : 0 < t ^ 2 := by positivity
    have hf_norm : ‖f q‖ ≤
        (x ^ (-(2 * ((q : ℝ) + 1) + sigma x c)) +
          x ^ (-(a * (2 * ((q : ℝ) + 1) + sigma x c)))) / t ^ 2 := by
      rw [hfq, norm_div]
      calc
        ‖(x : ℂ) ^ e1 - (x : ℂ) ^ e2‖ / ‖den ^ 2‖
            ≤ ‖(x : ℂ) ^ e1 - (x : ℂ) ^ e2‖ / t ^ 2 :=
              div_le_div_of_nonneg_left (norm_nonneg _) ht2 hden
        _ ≤ (x ^ (-(2 * ((q : ℝ) + 1) + sigma x c)) +
              x ^ (-(a * (2 * ((q : ℝ) + 1) + sigma x c)))) / t ^ 2 :=
              div_le_div_of_nonneg_right hnum ht2.le
    have hrw1 : x ^ (-(2 * ((q : ℝ) + 1) + sigma x c)) = A * r1 ^ (q + 1) := by
      simpa [A, r1] using rpow_neg_two_shift_k7q2 hx q (sigma x c)
    have hrw2 : x ^ (-(a * (2 * ((q : ℝ) + 1) + sigma x c))) = B * r2 ^ (q + 1) := by
      simpa [B, r2] using rpow_neg_a_shift_k7q2 hx q (sigma x c)
    calc
      ‖f q‖ ≤ (x ^ (-(2 * ((q : ℝ) + 1) + sigma x c)) +
            x ^ (-(a * (2 * ((q : ℝ) + 1) + sigma x c)))) / t ^ 2 := hf_norm
      _ = (A * r1 ^ (q + 1) + B * r2 ^ (q + 1)) / t ^ 2 := by rw [hrw1, hrw2]
      _ = (1 / t ^ 2) * (A * r1 ^ (q + 1) + B * r2 ^ (q + 1)) := by ring
  have hr1_0 : 0 ≤ r1 := by
    dsimp [r1]
    exact Real.rpow_nonneg hx0.le _
  have hr1_lt : r1 < 1 := by
    dsimp [r1]
    exact Real.rpow_lt_one_of_one_lt_of_neg hx (by norm_num)
  have hr2_0 : 0 ≤ r2 := by
    dsimp [r2]
    exact Real.rpow_nonneg hx0.le _
  have hr2_lt : r2 < 1 := by
    dsimp [r2]
    exact Real.rpow_lt_one_of_one_lt_of_neg hx (by linarith)
  have hs1 : HasSum (fun q : ℕ => A * r1 ^ (q + 1)) (A * (1 / (x ^ 2 - 1))) := by
    have h := (hasSum_pow_shift_k7q2 hr1_0 hr1_lt).mul_left A
    have htar : r1 / (1 - r1) = 1 / (x ^ 2 - 1) := by
      dsimp [r1]
      exact rpow_neg_two_div_k7q2 hx
    rw [htar] at h
    exact h
  have hs2 : HasSum (fun q : ℕ => B * r2 ^ (q + 1))
      (B * (1 / (x ^ (2 * a) - 1))) := by
    have h := (hasSum_pow_shift_k7q2 hr2_0 hr2_lt).mul_left B
    have htar : r2 / (1 - r2) = 1 / (x ^ (2 * a) - 1) := by
      dsimp [r2]
      exact rpow_neg_two_a_div_k7q2 hx ha
    rw [htar] at h
    exact h
  have hgcomb := hs1.add hs2
  have hg := hgcomb.mul_left (1 / t ^ 2)
  have hgtarget : (1 / t ^ 2) * (A * (1 / (x ^ 2 - 1)) +
        B * (1 / (x ^ (2 * a) - 1))) =
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
    congr 1
    have hA_eq : A = (x ^ sigma x c)⁻¹ := by
      dsimp [A]
      rw [Real.rpow_neg hx0.le]
    have hB_eq : B = (x ^ (a * sigma x c))⁻¹ := by
      dsimp [B]
      rw [Real.rpow_neg hx0.le]
    rw [hA_eq, hB_eq]
    have hx2 : x ^ 2 - 1 ≠ 0 := by
      have : 1 < x ^ 2 := by nlinarith
      linarith
    have h2a : x ^ (2 * a) - 1 ≠ 0 := by
      have : 1 < x ^ (2 * a) := Real.one_lt_rpow hx (by linarith)
      linarith
    have hs1ne : x ^ sigma x c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx0 _)
    have hs2ne : x ^ (a * sigma x c) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx0 _)
    field_simp [hx2, h2a, hs1ne, hs2ne]

  have hb := tsum_of_norm_bounded hg hterm
  rw [hgtarget] at hb
  exact hb

private lemma zero_sum_identity_of_residual_k7q2 (x a c t : ℝ) (z : ℂ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (hσ : sigma x c ≤ 3 / 4)
    (hdec : logDerivZeta ((sigma x c : ℂ) + (t : ℂ) * I) + polynomial x a c t =
      ((1 / ((a - 1) * Real.log x) : ℝ) : ℂ) *
        ((((x : ℂ) ^ ((a : ℂ) * (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) -
            (x : ℂ) ^ (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) /
            (1 - ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2) +
          (∑' q : ℕ,
            (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))) -
              (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))))) /
             (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2)) +
          z))
    (hz : ‖z‖ ≤ (Real.exp (-c) + Real.exp (-(a * c))) * zeroMass x c t)
    (hzm : 0 ≤ zeroMass x c t) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧
      logDerivZeta ((sigma x c : ℂ) + (t : ℂ) * I) + polynomial x a c t =
        ((1 / ((a - 1) * Real.log x) : ℝ) : ℂ) *
          ((((x : ℂ) ^ ((a : ℂ) * (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) -
              (x : ℂ) ^ (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) /
              (1 - ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2) +
            (∑' q : ℕ,
              (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))) -
                (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))))) /
               (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2)) +
            v * ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
              (zeroMass x c t : ℂ)) := by
  have hEp : 0 < Real.exp (-c) + Real.exp (-(a * c)) := by positivity
  by_cases hD : (Real.exp (-c) + Real.exp (-(a * c))) * zeroMass x c t = 0
  · have hzm0 : zeroMass x c t = 0 := by
      rcases mul_eq_zero.mp hD with h | h
      · exfalso
        linarith
      · exact h
    have hz0 : z = 0 := by
      have hle0 : ‖z‖ ≤ 0 := by
        rw [hzm0, mul_zero] at hz
        exact hz
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg z))
    refine ⟨0, by norm_num, ?_⟩
    simpa [hz0] using hdec
  · have hzmpos : 0 < zeroMass x c t := by
      rcases eq_or_lt_of_le hzm with h | h
      · exfalso
        apply hD
        rw [← h, mul_zero]
      · exact h
    let D : ℂ := ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
      (zeroMass x c t : ℂ)
    have hDne : D ≠ 0 := by
      dsimp [D]
      have hEne : ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hEp.ne'
      have hzmne : (zeroMass x c t : ℂ) ≠ 0 := by
        exact_mod_cast hzmpos.ne'
      exact mul_ne_zero hEne hzmne
    refine ⟨z / D, ?_, ?_⟩
    · have hDnorm : ‖D‖ = (Real.exp (-c) + Real.exp (-(a * c))) * zeroMass x c t := by
        dsimp [D]
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hEp.le, Real.norm_of_nonneg hzm]
      rw [norm_div, hDnorm]
      rw [div_le_one (mul_pos hEp hzmpos)]
      exact hz
    · have hzD : z = (z / D) * ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
          (zeroMass x c t : ℂ) := by
        symm
        calc
          (z / D) * ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
              (zeroMass x c t : ℂ)
              = (z / D) * (((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
                  (zeroMass x c t : ℂ)) := by ring
          _ = (z / D) * D := rfl
          _ = z := div_mul_cancel₀ z hDne
      rw [hdec]
      conv_lhs => rw [hzD]

private lemma zeroMass_nonneg_of_real_identity_k7q2 {x c t S : ℝ}
    (hx : 1 < x) (hc : 0 < c)
    (hS : (logDerivZeta ((sigma x c : ℂ) + (t : ℂ) * I)).re =
      (1 - sigma x c) / ((1 - sigma x c) ^ 2 + t ^ 2) +
        kOne + Real.log (2 * π) - 1 - trivialCorrection (sigma x c) t + S)
    (hS0 : 0 ≤ S) :
    0 ≤ zeroMass x c t := by
  have hlog : 0 < Real.log x := Real.log_pos hx
  unfold zeroMass
  apply mul_nonneg (div_nonneg hlog.le hc.le)
  rw [hS]
  have h : (1 - sigma x c) / ((1 - sigma x c) ^ 2 + t ^ 2) +
      kOne + Real.log (2 * π) - 1 - trivialCorrection (sigma x c) t + S -
      (1 - sigma x c) / ((1 - sigma x c) ^ 2 + t ^ 2) -
      kOne - Real.log (2 * π) + 1 + trivialCorrection (sigma x c) t = S := by ring
  rw [h]
  exact hS0

/-- LEAF: rewrites the Selberg explicit formula as the finite polynomial plus
the explicit pole and trivial-zero terms and a zero sum absorbed into the zero
mass with a complex coefficient of norm at most one. -/
theorem leaf_selberg_zero_sum_identity (hRH : RiemannHypothesis) (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧
      logDerivZeta ((sigma x c : ℂ) + (t : ℂ) * I) + polynomial x a c t =
        ((1 / ((a - 1) * Real.log x) : ℝ) : ℂ) *
          ((((x : ℂ) ^ ((a : ℂ) * (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) -
              (x : ℂ) ^ (1 - ((sigma x c : ℂ) + (t : ℂ) * I))) /
              (1 - ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2) +
            (∑' q : ℕ,
              (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))) -
                (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I))))) /
               (2 * ((q : ℂ) + 1) + ((sigma x c : ℂ) + (t : ℂ) * I)) ^ 2)) +
            v * ((Real.exp (-c) + Real.exp (-(a * c)) : ℝ) : ℂ) *
              (zeroMass x c t : ℂ)) := by
  sorry

/-- LEAF: the Hadamard real-part identity together with RH makes the zero
mass nonnegative. -/
theorem leaf_zeroMass_nonneg (hRH : RiemannHypothesis) (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    0 ≤ zeroMass x c t := by
  sorry

/-- The split theorem: the exact target statement assembled from the four
leaves with no remaining sorry. -/
theorem selberg_bound_split (hRH : RiemannHypothesis) (x a c t : ℝ)
    (hx : 1 < x) (ha : 1 < a) (hc : 0 < c) (ht : 14 ≤ t)
    (hσ : sigma x c ≤ 3 / 4) :
    ‖logDerivZeta ((sigma x c : ℂ) + t * I)‖ ≤
      ‖polynomial x a c t‖ + remainder x a c t +
        (Real.exp (-c) + Real.exp (-(a * c))) /
          ((a - 1) * Real.log x) * zeroMass x c t := by
  obtain ⟨v, hvnorm, hident⟩ :=
    leaf_selberg_zero_sum_identity hRH x a c t hx ha hc ht hσ
  have hpole := leaf_selberg_pole_bound x a c t hx ha hc ht hσ
  have htriv := leaf_selberg_trivial_sum_bound x a c t hx ha hc ht hσ
  have hzm := leaf_zeroMass_nonneg hRH x a c t hx ha hc ht hσ
  let s : ℂ := (sigma x c : ℂ) + (t : ℂ) * I
  let coef : ℝ := 1 / ((a - 1) * Real.log x)
  let pole : ℂ := ((x : ℂ) ^ ((a : ℂ) * (1 - s)) - (x : ℂ) ^ (1 - s)) / (1 - s) ^ 2
  let triv : ℂ := ∑' q : ℕ,
    (((x : ℂ) ^ (-(2 * ((q : ℂ) + 1) + s)) -
      (x : ℂ) ^ (-((a : ℂ) * (2 * ((q : ℂ) + 1) + s)))) /
     (2 * ((q : ℂ) + 1) + s) ^ 2)
  let E : ℝ := Real.exp (-c) + Real.exp (-(a * c))
  have hident' : logDerivZeta s + polynomial x a c t =
      (coef : ℂ) * (pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)) := by
    simpa [s, coef, pole, triv, E] using hident
  have hpole' : ‖pole‖ ≤
      1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) := by
    simpa [s, pole] using hpole
  have htriv' : ‖triv‖ ≤
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
    simpa [s, triv] using htriv
  have hcoef_nonneg : 0 ≤ coef := by
    unfold coef
    have hlog : 0 < Real.log x := Real.log_pos hx
    positivity
  have hE_nonneg : 0 ≤ E := by
    unfold E
    positivity
  have hnorm_pole : ‖pole + triv‖ ≤
      1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) + Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
      1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
        1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1))) := by
    calc
      ‖pole + triv‖ ≤ ‖pole‖ + ‖triv‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hpole' htriv'
  have hnorm_v : ‖v * (E : ℂ) * (zeroMass x c t : ℂ)‖ ≤ E * zeroMass x c t := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hE_nonneg, Real.norm_eq_abs, abs_of_nonneg hzm]
    have hm := mul_le_mul_of_nonneg_right hvnorm hE_nonneg
    have hm' := mul_le_mul_of_nonneg_right hm hzm
    simpa using hm'
  have hinner : ‖pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)‖ ≤
      ‖pole + triv‖ + E * zeroMass x c t := by
    calc
      ‖pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)‖
          ≤ ‖pole + triv‖ + ‖v * (E : ℂ) * (zeroMass x c t : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖pole + triv‖ + E * zeroMass x c t := add_le_add_right hnorm_v _
  have hzp : ‖logDerivZeta s + polynomial x a c t‖ ≤
      remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t := by
    have hrem : coef * (1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
        Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
        1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
          1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) = remainder x a c t := by
      unfold coef remainder
      field_simp
      ring
    have hcoefE : coef * E = E / ((a - 1) * Real.log x) := by
      unfold coef
      field_simp
    calc
      ‖logDerivZeta s + polynomial x a c t‖
          = ‖(coef : ℂ) * (pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ))‖ := by
            rw [hident']
      _ = coef * ‖pole + triv + v * (E : ℂ) * (zeroMass x c t : ℂ)‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nonneg]
      _ ≤ coef * (‖pole + triv‖ + E * zeroMass x c t) :=
            mul_le_mul_of_nonneg_left hinner hcoef_nonneg
      _ ≤ coef * ((1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
            Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
            1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
              1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) +
            E * zeroMass x c t) := by
            apply mul_le_mul_of_nonneg_left _ hcoef_nonneg
            linarith
      _ = remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t := by
            calc coef * ((1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
                  Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
                  1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
                    1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) +
                  E * zeroMass x c t)
                = coef * (1 / t ^ 2 * (Real.exp (-(a * c)) * x ^ (a / 2) +
                    Real.exp (-c) * x ^ (1 / 2 : ℝ)) +
                    1 / t ^ 2 * (1 / (x ^ sigma x c * (x ^ 2 - 1)) +
                      1 / (x ^ (a * sigma x c) * (x ^ (2 * a) - 1)))) +
                    coef * (E * zeroMass x c t) := by ring
              _ = remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t := by
                    rw [hrem, ← mul_assoc, hcoefE]
  have hmain : ‖logDerivZeta s‖ ≤ ‖polynomial x a c t‖ + remainder x a c t +
      E / ((a - 1) * Real.log x) * zeroMass x c t := by
    calc
      ‖logDerivZeta s‖ = ‖(logDerivZeta s + polynomial x a c t) - polynomial x a c t‖ := by
        congr 1
        ring
      _ ≤ ‖logDerivZeta s + polynomial x a c t‖ + ‖polynomial x a c t‖ := norm_sub_le _ _
      _ ≤ (remainder x a c t + E / ((a - 1) * Real.log x) * zeroMass x c t) +
            ‖polynomial x a c t‖ := by linarith [hzp]
      _ = ‖polynomial x a c t‖ + remainder x a c t +
            E / ((a - 1) * Real.log x) * zeroMass x c t := by ring
  simpa [s, E] using hmain

end LeanLab.Kaniecki1995.Decomp95
