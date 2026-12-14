/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.21 and page 9 display 2.58,
Table 2 on page 13. ROUTE BURST S3 burst-20261207, unit S3-01-p3. Per row SPLIT of the HARD leaf
envelope_F_low_S3 of SPLIT_envelope_sigma2_low.lean: one LEAF per row of log index at most 57,
each stating that the normalized weighted L1 mass higherFactor m delta of the m-th derivative of
the weight (4 t (1 - t))^m in display 2.21, at the m and delta of that row, is at most the
rounded up mpmath value envelopeFLowS3. The proved assembly envelope_F_low_split_P3 derives the
exact leaf statement by cases over Table 2. AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_sigma2_low
import LeanLab.KadiriLumley2014.EnvelopeRows811

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64 Task259 Envelope811

/-- Private helper: derivative of an explicit polynomial of degree at most ten. -/
private lemma kl_poly_hasDerivAt (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 t : ℝ) :
    HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 +
        c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 + c9 * x ^ 9 + c10 * x ^ 10)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 + 5 * c5 * t ^ 4 + 6 * c6 * t ^ 5 +
        7 * c7 * t ^ 6 + 8 * c8 * t ^ 7 + 9 * c9 * t ^ 8 + 10 * c10 * t ^ 9) t := by
  have h := ((((((((((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
    ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)).add
    ((hasDerivAt_pow 4 t).const_mul c4)).add ((hasDerivAt_pow 5 t).const_mul c5)).add
    ((hasDerivAt_pow 6 t).const_mul c6)).add ((hasDerivAt_pow 7 t).const_mul c7)).add
    ((hasDerivAt_pow 8 t).const_mul c8)).add ((hasDerivAt_pow 9 t).const_mul c9)).add
    ((hasDerivAt_pow 10 t).const_mul c10)
  convert h using 1
  · funext x
    simp
  · simp
    ring

private lemma kl_w0 : iteratedDeriv 0 (weight 5) = fun t : ℝ =>
    0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 1024 * t ^ 5 + (-5120) * t ^ 6 +
      10240 * t ^ 7 + (-10240) * t ^ 8 + 5120 * t ^ 9 + (-1024) * t ^ 10 := by
  funext t
  simp only [iteratedDeriv_zero, weight]
  ring

private lemma kl_w1 : iteratedDeriv 1 (weight 5) = fun t : ℝ =>
    0 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 5120 * t ^ 4 + (-30720) * t ^ 5 + 71680 * t ^ 6 +
      (-81920) * t ^ 7 + 46080 * t ^ 8 + (-10240) * t ^ 9 + 0 * t ^ 10 := by
  rw [iteratedDeriv_succ, kl_w0]
  funext t
  refine HasDerivAt.deriv ?_
  convert kl_poly_hasDerivAt _ _ _ _ _ _ _ _ _ _ _ t using 1
  ring

private lemma kl_w2 : iteratedDeriv 2 (weight 5) = fun t : ℝ =>
    0 + 0 * t + 0 * t ^ 2 + 20480 * t ^ 3 + (-153600) * t ^ 4 + 430080 * t ^ 5 +
      (-573440) * t ^ 6 + 368640 * t ^ 7 + (-92160) * t ^ 8 + 0 * t ^ 9 + 0 * t ^ 10 := by
  rw [iteratedDeriv_succ, kl_w1]
  funext t
  refine HasDerivAt.deriv ?_
  convert kl_poly_hasDerivAt _ _ _ _ _ _ _ _ _ _ _ t using 1
  ring

private lemma kl_w3 : iteratedDeriv 3 (weight 5) = fun t : ℝ =>
    0 + 0 * t + 61440 * t ^ 2 + (-614400) * t ^ 3 + 2150400 * t ^ 4 + (-3440640) * t ^ 5 +
      2580480 * t ^ 6 + (-737280) * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 + 0 * t ^ 10 := by
  rw [iteratedDeriv_succ, kl_w2]
  funext t
  refine HasDerivAt.deriv ?_
  convert kl_poly_hasDerivAt _ _ _ _ _ _ _ _ _ _ _ t using 1
  ring

private lemma kl_w4 : iteratedDeriv 4 (weight 5) = fun t : ℝ =>
    0 + 122880 * t + (-1843200) * t ^ 2 + 8601600 * t ^ 3 + (-17203200) * t ^ 4 +
      15482880 * t ^ 5 + (-5160960) * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 +
      0 * t ^ 10 := by
  rw [iteratedDeriv_succ, kl_w3]
  funext t
  refine HasDerivAt.deriv ?_
  convert kl_poly_hasDerivAt _ _ _ _ _ _ _ _ _ _ _ t using 1
  ring

private lemma kl_w5 : iteratedDeriv 5 (weight 5) = fun t : ℝ =>
    122880 + (-3686400) * t + 25804800 * t ^ 2 + (-68812800) * t ^ 3 + 77414400 * t ^ 4 +
      (-30965760) * t ^ 5 + 0 * t ^ 6 + 0 * t ^ 7 + 0 * t ^ 8 + 0 * t ^ 9 + 0 * t ^ 10 := by
  rw [iteratedDeriv_succ, kl_w4]
  funext t
  refine HasDerivAt.deriv ?_
  convert kl_poly_hasDerivAt _ _ _ _ _ _ _ _ _ _ _ t using 1
  ring

/-- The fifth derivative of the weight at m = 5 as the shifted Legendre polynomial. -/
private lemma kl_deriv5 (t : ℝ) :
    iteratedDeriv 5 (weight 5) t
      = 122880 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5) := by
  rw [kl_w5]
  ring

/-- The mass of the weight at m = 5. -/
private lemma kl_mass : (∫ t in (0 : ℝ)..1, weight 5 t) = 256 / 693 := by
  rw [weight_mass]
  norm_num [Nat.factorial]

/-- Display 2.21 at m = 5 is a constant times an absolute integral. -/
private lemma kl_higherFactor (δ : ℝ) :
    higherFactor 5 δ = 332640 * ∫ t in (0 : ℝ)..1,
      (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5| := by
  have h : (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (5 + 1) *
        |iteratedDeriv 5 (weight 5) t|)
      = 122880 * ∫ t in (0 : ℝ)..1,
        (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5| := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [kl_deriv5, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 122880)]
    ring
  unfold higherFactor
  rw [kl_mass, h]
  norm_num
  ring


/-- Square of the square root of seventy. -/
private lemma kl_w_sq : Real.sqrt 70 ^ 2 = 70 := by
  rw [Real.sq_sqrt] <;> norm_num

private lemma kl_w_pos : 0 < Real.sqrt 70 := Real.sqrt_pos.mpr (by norm_num)

private lemma kl_two_sqrt_lt : 2 * Real.sqrt 70 < 35 := by
  nlinarith [kl_w_sq, kl_w_pos]

private lemma kl_vo_arg_pos : 0 < (35 + 2 * Real.sqrt 70) / 63 := by positivity

private lemma kl_vi_arg_pos : 0 < (35 - 2 * Real.sqrt 70) / 63 := by
  apply div_pos _ (by norm_num); linarith [kl_two_sqrt_lt]

private lemma kl_vo_sq : Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) ^ 2 = (35 + 2 * Real.sqrt 70) / 63 :=
  Real.sq_sqrt kl_vo_arg_pos.le

private lemma kl_vi_sq : Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) ^ 2 = (35 - 2 * Real.sqrt 70) / 63 :=
  Real.sq_sqrt kl_vi_arg_pos.le

private lemma kl_vo_pos : 0 < Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) := Real.sqrt_pos.mpr kl_vo_arg_pos

private lemma kl_vi_pos : 0 < Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) := Real.sqrt_pos.mpr kl_vi_arg_pos

private lemma kl_w_lt_fourteen : Real.sqrt 70 < 14 := by
  nlinarith [kl_w_sq, kl_w_pos]

private lemma kl_vi_lt_vo : Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) <
    Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) := by
  by_contra h
  have hle : Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) ≤
      Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) := not_lt.mp h
  have h2 : Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) ^ 2 ≤
      Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) ^ 2 := by
    nlinarith [hle, kl_vo_pos, kl_vi_pos]
  rw [kl_vo_sq, kl_vi_sq] at h2
  linarith [kl_w_pos]

private lemma kl_vo_lt_one : Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) < 1 := by
  by_contra h
  have hle : (1 : ℝ) ≤ Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) := not_lt.mp h
  have h2 : (1 : ℝ) ≤ Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) ^ 2 := by
    nlinarith [hle, kl_vo_pos]
  rw [kl_vo_sq] at h2
  linarith [kl_w_lt_fourteen]

/-- Private helper: derivative of an explicit polynomial of degree at most twelve. -/
private lemma kl_poly12_hasDerivAt (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 t : ℝ) :
    HasDerivAt (fun x : ℝ => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4 + c5 * x ^ 5 +
        c6 * x ^ 6 + c7 * x ^ 7 + c8 * x ^ 8 + c9 * x ^ 9 + c10 * x ^ 10 + c11 * x ^ 11 +
        c12 * x ^ 12)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 + 5 * c5 * t ^ 4 + 6 * c6 * t ^ 5 +
        7 * c7 * t ^ 6 + 8 * c8 * t ^ 7 + 9 * c9 * t ^ 8 + 10 * c10 * t ^ 9 +
        11 * c11 * t ^ 10 + 12 * c12 * t ^ 11) t := by
  have h := (((((((((((((hasDerivAt_const t c0).add ((hasDerivAt_id t).const_mul c1)).add
    ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)).add
    ((hasDerivAt_pow 4 t).const_mul c4)).add ((hasDerivAt_pow 5 t).const_mul c5)).add
    ((hasDerivAt_pow 6 t).const_mul c6)).add ((hasDerivAt_pow 7 t).const_mul c7)).add
    ((hasDerivAt_pow 8 t).const_mul c8)).add ((hasDerivAt_pow 9 t).const_mul c9)).add
    ((hasDerivAt_pow 10 t).const_mul c10)).add ((hasDerivAt_pow 11 t).const_mul c11)).add
    ((hasDerivAt_pow 12 t).const_mul c12))
  convert h using 1
  · funext x
    simp
  · simp
    ring

/-- The explicit antiderivative of the weighted fifth derivative at degree five. -/
private lemma kl_F_hasDerivAt (δ t : ℝ) :
    HasDerivAt (fun s : ℝ => 0 + 1 * s + (3 * δ - 15) * s ^ 2 + (5 * δ ^ 2 - 60 * δ + 70) * s ^ 3 + (5 * δ ^ 3 - 225 * δ ^ 2 / 2 + 315 * δ - 140) * s ^ 4 + (3 * δ ^ 4 - 120 * δ ^ 3 + 630 * δ ^ 2 - 672 * δ + 126) * s ^ 5 + (δ ^ 5 - 75 * δ ^ 4 + 700 * δ ^ 3 - 1400 * δ ^ 2 + 630 * δ - 42) * s ^ 6 + (δ ^ 6 / 7 - 180 * δ ^ 5 / 7 + 450 * δ ^ 4 - 1600 * δ ^ 3 + 1350 * δ ^ 2 - 216 * δ) * s ^ 7 + (-15 * δ ^ 6 / 4 + 315 * δ ^ 5 / 2 - 1050 * δ ^ 4 + 1575 * δ ^ 3 - 945 * δ ^ 2 / 2) * s ^ 8 + (70 * δ ^ 6 / 3 - 1120 * δ ^ 5 / 3 + 1050 * δ ^ 4 - 560 * δ ^ 3) * s ^ 9 + (-56 * δ ^ 6 + 378 * δ ^ 5 - 378 * δ ^ 4) * s ^ 10 + (630 * δ ^ 6 / 11 - 1512 * δ ^ 5 / 11) * s ^ 11 + (-21 * δ ^ 6) * s ^ 12)
      ((1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) t := by
  have h := kl_poly12_hasDerivAt 0 1 (3 * δ - 15) (5 * δ ^ 2 - 60 * δ + 70)
    (5 * δ ^ 3 - 225 * δ ^ 2 / 2 + 315 * δ - 140)
    (3 * δ ^ 4 - 120 * δ ^ 3 + 630 * δ ^ 2 - 672 * δ + 126)
    (δ ^ 5 - 75 * δ ^ 4 + 700 * δ ^ 3 - 1400 * δ ^ 2 + 630 * δ - 42)
    (δ ^ 6 / 7 - 180 * δ ^ 5 / 7 + 450 * δ ^ 4 - 1600 * δ ^ 3 + 1350 * δ ^ 2 - 216 * δ)
    (-15 * δ ^ 6 / 4 + 315 * δ ^ 5 / 2 - 1050 * δ ^ 4 + 1575 * δ ^ 3 - 945 * δ ^ 2 / 2)
    (70 * δ ^ 6 / 3 - 1120 * δ ^ 5 / 3 + 1050 * δ ^ 4 - 560 * δ ^ 3)
    (-56 * δ ^ 6 + 378 * δ ^ 5 - 378 * δ ^ 4) (630 * δ ^ 6 / 11 - 1512 * δ ^ 5 / 11)
    (-21 * δ ^ 6) t
  convert h using 1
  ring

/-- The polynomial part of the weighted integral is an increment of the antiderivative. -/
private lemma kl_piece_poly (δ : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F ((1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) t) (a b : ℝ) :
    (∫ t in a..b, (1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) = F b - F a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x) ?_
  exact (by fun_prop : Continuous fun t : ℝ => (1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)).intervalIntegrable a b

/-- Replace the absolute value on a piece where the shifted Legendre factor is positive. -/
private lemma kl_abs_eq_pos (δ a b : ℝ)
    (h : ∀ t ∈ Set.uIoo a b, 0 < (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) :
    (∫ t in a..b, (1 + δ * t) ^ 6 * |(1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)|)
      = ∫ t in a..b, (1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5) := by
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  simp only
  rw [abs_of_pos (h t ht)]

/-- Replace the absolute value on a piece where the shifted Legendre factor is negative. -/
private lemma kl_abs_eq_neg (δ a b : ℝ)
    (h : ∀ t ∈ Set.uIoo a b, (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5) < 0) :
    (∫ t in a..b, (1 + δ * t) ^ 6 * |(1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)|)
      = -(∫ t in a..b, (1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) := by
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_uIoo
  intro t ht
  simp only
  rw [abs_of_neg (h t ht)]
  ring

/-- Sign of the quadratic form of the shifted Legendre polynomial above its larger root. -/
private lemma kl_quad_pos_hi (y : ℝ) (hy : (35 + 2 * Real.sqrt 70) / 63 < y) :
    0 < 63 * y ^ 2 - 70 * y + 15 := by
  have e : 63 * y ^ 2 - 70 * y + 15
      = (y - (35 + 2 * Real.sqrt 70) / 63) * (63 * (y + (35 + 2 * Real.sqrt 70) / 63) - 70) := by
    nlinarith [kl_w_sq]
  rw [e]
  have h1 : 0 < y - (35 + 2 * Real.sqrt 70) / 63 := by linarith
  have h2 : 0 < 63 * (y + (35 + 2 * Real.sqrt 70) / 63) - 70 := by nlinarith [kl_w_pos]
  exact mul_pos h1 h2

/-- Sign of the quadratic form of the shifted Legendre polynomial below its smaller root. -/
private lemma kl_quad_pos_lo (y : ℝ) (hy : y < (35 - 2 * Real.sqrt 70) / 63) :
    0 < 63 * y ^ 2 - 70 * y + 15 := by
  have e : 63 * y ^ 2 - 70 * y + 15
      = (y - (35 - 2 * Real.sqrt 70) / 63) * (63 * (y + (35 - 2 * Real.sqrt 70) / 63) - 70) := by
    nlinarith [kl_w_sq]
  rw [e]
  have h1 : y - (35 - 2 * Real.sqrt 70) / 63 < 0 := by linarith
  have h2 : 63 * (y + (35 - 2 * Real.sqrt 70) / 63) - 70 < 0 := by nlinarith [kl_w_pos]
  nlinarith [h1, h2]

/-- Sign of the quadratic form of the shifted Legendre polynomial between its roots. -/
private lemma kl_quad_neg_mid (y : ℝ) (h1 : (35 - 2 * Real.sqrt 70) / 63 < y)
    (h2 : y < (35 + 2 * Real.sqrt 70) / 63) : 63 * y ^ 2 - 70 * y + 15 < 0 := by
  have e : 63 * y ^ 2 - 70 * y + 15
      = (y - (35 - 2 * Real.sqrt 70) / 63) * (63 * (y + (35 - 2 * Real.sqrt 70) / 63) - 70) := by
    nlinarith [kl_w_sq]
  rw [e]
  have h3 : 0 < y - (35 - 2 * Real.sqrt 70) / 63 := by linarith
  have h4 : 63 * (y + (35 - 2 * Real.sqrt 70) / 63) - 70 < 0 := by nlinarith [kl_w_pos]
  nlinarith [h3, h4]

/-- The shifted Legendre factor of degree five in terms of the quadratic form. -/
private lemma kl_R_eq (t : ℝ) :
    (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5) = (1 - 2 * t) * (63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15) / 8 := by
  ring
/-- Sign of the shifted Legendre factor on the first piece. -/
private lemma kl_sign1 (t : ℝ) (h1 : 0 < t) (h2 : t < (1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) : 0 < 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 := by
  rw [kl_R_eq]
  have hx : 0 < 1 - 2 * t := by linarith [kl_vo_lt_one, kl_vo_pos]
  have hx2 : Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) < 1 - 2 * t := by linarith
  have hy : (35 + 2 * Real.sqrt 70) / 63 < (1 - 2 * t) ^ 2 := by
    nlinarith [kl_vo_sq, kl_vo_pos, hx, hx2]
  have hq := kl_quad_pos_hi ((1 - 2 * t) ^ 2) hy
  have hq' : 0 < 63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15 := by
    convert hq using 2
    ring
  positivity

/-- Sign of the shifted Legendre factor on the second piece. -/
private lemma kl_sign2 (t : ℝ) (h1 : (1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2 < t) (h2 : t < (1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) : 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 < 0 := by
  rw [kl_R_eq]
  have hx : 0 < 1 - 2 * t := by linarith [kl_vi_pos]
  have hxa : Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) < 1 - 2 * t := by linarith
  have hxb : 1 - 2 * t < Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) := by linarith
  have hy1 : (35 - 2 * Real.sqrt 70) / 63 < (1 - 2 * t) ^ 2 := by
    nlinarith [kl_vi_sq, kl_vi_pos, hx, hxa]
  have hy2 : (1 - 2 * t) ^ 2 < (35 + 2 * Real.sqrt 70) / 63 := by
    nlinarith [kl_vo_sq, kl_vo_pos, hx, hxb]
  have hq := kl_quad_neg_mid ((1 - 2 * t) ^ 2) hy1 hy2
  have hq' : 63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15 < 0 := by
    convert hq using 2
    ring
  nlinarith [hx, hq']

/-- Sign of the shifted Legendre factor on the third piece. -/
private lemma kl_sign3 (t : ℝ) (h1 : (1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2 < t) (h2 : t < 1 / 2) : 0 < 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 := by
  rw [kl_R_eq]
  have hx : 0 < 1 - 2 * t := by linarith
  have hxb : 1 - 2 * t < Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) := by linarith
  have hy : (1 - 2 * t) ^ 2 < (35 - 2 * Real.sqrt 70) / 63 := by
    nlinarith [kl_vi_sq, hx, hxb]
  have hq := kl_quad_pos_lo ((1 - 2 * t) ^ 2) hy
  have hq' : 0 < 63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15 := by
    convert hq using 2
    ring
  positivity

/-- Sign of the shifted Legendre factor on the fourth piece. -/
private lemma kl_sign4 (t : ℝ) (h1 : 1 / 2 < t) (h2 : t < (1 + Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) : 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 < 0 := by
  rw [kl_R_eq]
  have hx : 1 - 2 * t < 0 := by linarith
  have hxa : -Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) < 1 - 2 * t := by linarith
  have hy : (1 - 2 * t) ^ 2 < (35 - 2 * Real.sqrt 70) / 63 := by
    nlinarith [kl_vi_sq, kl_vi_pos, hx, hxa]
  have hq := kl_quad_pos_lo ((1 - 2 * t) ^ 2) hy
  have hq' : 0 < 63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15 := by
    convert hq using 2
    ring
  nlinarith [hx, hq']

/-- Sign of the shifted Legendre factor on the fifth piece. -/
private lemma kl_sign5 (t : ℝ) (h1 : (1 + Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2 < t) (h2 : t < (1 + Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) : 0 < 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 := by
  rw [kl_R_eq]
  have hx : 1 - 2 * t < 0 := by linarith [kl_vi_pos]
  have hxa : -Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) < 1 - 2 * t := by linarith
  have hxb : 1 - 2 * t < -Real.sqrt ((35 - 2 * Real.sqrt 70) / 63) := by linarith
  have hy1 : (35 - 2 * Real.sqrt 70) / 63 < (1 - 2 * t) ^ 2 := by
    nlinarith [kl_vi_sq, kl_vi_pos, hx, hxb]
  have hy2 : (1 - 2 * t) ^ 2 < (35 + 2 * Real.sqrt 70) / 63 := by
    nlinarith [kl_vo_sq, kl_vo_pos, hx, hxa]
  have hq := kl_quad_neg_mid ((1 - 2 * t) ^ 2) hy1 hy2
  have hq' : 63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15 < 0 := by
    convert hq using 2
    ring
  nlinarith [hx, hq']

/-- Sign of the shifted Legendre factor on the sixth piece. -/
private lemma kl_sign6 (t : ℝ) (h1 : (1 + Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2 < t) (h2 : t < 1) : 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 < 0 := by
  rw [kl_R_eq]
  have hx : 1 - 2 * t < 0 := by linarith [kl_vo_pos]
  have hxb : 1 - 2 * t < -Real.sqrt ((35 + 2 * Real.sqrt 70) / 63) := by linarith
  have hy : (35 + 2 * Real.sqrt 70) / 63 < (1 - 2 * t) ^ 2 := by
    nlinarith [kl_vo_sq, kl_vo_pos, hx, hxb]
  have hq := kl_quad_pos_hi ((1 - 2 * t) ^ 2) hy
  have hq' : 0 < 63 * (1 - 2 * t) ^ 4 - 70 * (1 - 2 * t) ^ 2 + 15 := by
    convert hq using 2
    ring
  nlinarith [hx, hq']
/-- The weighted absolute integral splits into the six intervals between the
simple roots of the shifted Legendre factor, with alternating signs. -/
private theorem kl_abs_integral_abstract (δ : ℝ) (F : ℝ → ℝ) (t1 t2 t4 t5 : ℝ)
    (hF : ∀ t, HasDerivAt F ((1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) t)
    (hF0 : F 0 = 0)
    (h1 : 0 < t1) (h12 : t1 < t2) (h2 : t2 < 1 / 2) (h24 : (1 : ℝ) / 2 < t4)
    (h45 : t4 < t5) (h5 : t5 < 1)
    (hs0 : ∀ t ∈ Set.Ioo (0 : ℝ) t1, 0 < 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)
    (hs1 : ∀ t ∈ Set.Ioo t1 t2, 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 < 0)
    (hs2 : ∀ t ∈ Set.Ioo t2 (1 / 2), 0 < 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)
    (hs3 : ∀ t ∈ Set.Ioo (1 / 2) t4, 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 < 0)
    (hs4 : ∀ t ∈ Set.Ioo t4 t5, 0 < 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)
    (hs5 : ∀ t ∈ Set.Ioo t5 1, 1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5 < 0) :
    (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|)
      = 2 * (F t1 + F t5) - 2 * (F t2 + F t4) + 2 * F (1 / 2) - F 1 := by
  have hcont : Continuous fun t : ℝ => (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5| := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|)
      volume a b := fun a b => hcont.intervalIntegrable a b
  have p0 : (∫ t in (0 : ℝ)..t1, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|) = F t1 - F 0 := by
    rw [kl_abs_eq_pos δ 0 t1 (by
      intro t ht
      rw [Set.uIoo_of_le h1.le] at ht
      exact hs0 t ht)]
    exact kl_piece_poly δ F hF 0 t1
  have p1 : (∫ t in t1..t2, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|) = -(F t2 - F t1) := by
    rw [kl_abs_eq_neg δ t1 t2 (by
      intro t ht
      rw [Set.uIoo_of_le h12.le] at ht
      exact hs1 t ht)]
    rw [kl_piece_poly δ F hF t1 t2]
  have p2 : (∫ t in t2..(1 / 2), (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|) = F (1 / 2) - F t2 := by
    rw [kl_abs_eq_pos δ t2 (1 / 2) (by
      intro t ht
      rw [Set.uIoo_of_le h2.le] at ht
      exact hs2 t ht)]
    exact kl_piece_poly δ F hF t2 (1 / 2)
  have p3 : (∫ t in (1 / 2)..t4, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|) = -(F t4 - F (1 / 2)) := by
    rw [kl_abs_eq_neg δ (1 / 2) t4 (by
      intro t ht
      rw [Set.uIoo_of_le h24.le] at ht
      exact hs3 t ht)]
    rw [kl_piece_poly δ F hF (1 / 2) t4]
  have p4 : (∫ t in t4..t5, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|) = F t5 - F t4 := by
    rw [kl_abs_eq_pos δ t4 t5 (by
      intro t ht
      rw [Set.uIoo_of_le h45.le] at ht
      exact hs4 t ht)]
    exact kl_piece_poly δ F hF t4 t5
  have p5 : (∫ t in t5..1, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|) = -(F 1 - F t5) := by
    rw [kl_abs_eq_neg δ t5 1 (by
      intro t ht
      rw [Set.uIoo_of_le h5.le] at ht
      exact hs5 t ht)]
    rw [kl_piece_poly δ F hF t5 1]
  have hA := intervalIntegral.integral_add_adjacent_intervals (hi (0 : ℝ) t1) (hi t1 1)
  have hB := intervalIntegral.integral_add_adjacent_intervals (hi t1 t2) (hi t2 1)
  have hC := intervalIntegral.integral_add_adjacent_intervals (hi t2 (1 / 2)) (hi (1 / 2) 1)
  have hD := intervalIntegral.integral_add_adjacent_intervals (hi (1 / 2) t4) (hi t4 1)
  have hE := intervalIntegral.integral_add_adjacent_intervals (hi t4 t5) (hi t5 1)
  rw [← hA, ← hB, ← hC, ← hD, ← hE]
  rw [p0, p1, p2, p3, p4, p5, hF0]
  ring

/-- The antiderivative is even about one half after pairing. -/
private lemma kl_pair (δ t : ℝ) :
    (fun s : ℝ => 0 + 1 * s + (3 * δ - 15) * s ^ 2 + (5 * δ ^ 2 - 60 * δ + 70) * s ^ 3 + (5 * δ ^ 3 - 225 * δ ^ 2 / 2 + 315 * δ - 140) * s ^ 4 + (3 * δ ^ 4 - 120 * δ ^ 3 + 630 * δ ^ 2 - 672 * δ + 126) * s ^ 5 + (δ ^ 5 - 75 * δ ^ 4 + 700 * δ ^ 3 - 1400 * δ ^ 2 + 630 * δ - 42) * s ^ 6 + (δ ^ 6 / 7 - 180 * δ ^ 5 / 7 + 450 * δ ^ 4 - 1600 * δ ^ 3 + 1350 * δ ^ 2 - 216 * δ) * s ^ 7 + (-15 * δ ^ 6 / 4 + 315 * δ ^ 5 / 2 - 1050 * δ ^ 4 + 1575 * δ ^ 3 - 945 * δ ^ 2 / 2) * s ^ 8 + (70 * δ ^ 6 / 3 - 1120 * δ ^ 5 / 3 + 1050 * δ ^ 4 - 560 * δ ^ 3) * s ^ 9 + (-56 * δ ^ 6 + 378 * δ ^ 5 - 378 * δ ^ 4) * s ^ 10 + (630 * δ ^ 6 / 11 - 1512 * δ ^ 5 / 11) * s ^ 11 + (-21 * δ ^ 6) * s ^ 12) t + (fun s : ℝ => 0 + 1 * s + (3 * δ - 15) * s ^ 2 + (5 * δ ^ 2 - 60 * δ + 70) * s ^ 3 + (5 * δ ^ 3 - 225 * δ ^ 2 / 2 + 315 * δ - 140) * s ^ 4 + (3 * δ ^ 4 - 120 * δ ^ 3 + 630 * δ ^ 2 - 672 * δ + 126) * s ^ 5 + (δ ^ 5 - 75 * δ ^ 4 + 700 * δ ^ 3 - 1400 * δ ^ 2 + 630 * δ - 42) * s ^ 6 + (δ ^ 6 / 7 - 180 * δ ^ 5 / 7 + 450 * δ ^ 4 - 1600 * δ ^ 3 + 1350 * δ ^ 2 - 216 * δ) * s ^ 7 + (-15 * δ ^ 6 / 4 + 315 * δ ^ 5 / 2 - 1050 * δ ^ 4 + 1575 * δ ^ 3 - 945 * δ ^ 2 / 2) * s ^ 8 + (70 * δ ^ 6 / 3 - 1120 * δ ^ 5 / 3 + 1050 * δ ^ 4 - 560 * δ ^ 3) * s ^ 9 + (-56 * δ ^ 6 + 378 * δ ^ 5 - 378 * δ ^ 4) * s ^ 10 + (630 * δ ^ 6 / 11 - 1512 * δ ^ 5 / 11) * s ^ 11 + (-21 * δ ^ 6) * s ^ 12) (1 - t)
      = 1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((t - 1 / 2) ^ 2) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((t - 1 / 2) ^ 2) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((t - 1 / 2) ^ 2) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((t - 1 / 2) ^ 2) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((t - 1 / 2) ^ 2) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((t - 1 / 2) ^ 2) ^ 1 := by
  ring

/-- The paired antiderivative values at the roots reduce to a rational plus a
multiple of the square root of seventy. -/
private lemma kl_arith (δ w : ℝ) (hw : w ^ 2 = 70) :
    2 * (1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((35 + 2 * w) / 252) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((35 + 2 * w) / 252) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((35 + 2 * w) / 252) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((35 + 2 * w) / 252) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((35 + 2 * w) / 252) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((35 + 2 * w) / 252) ^ 1) - 2 * (1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((35 - 2 * w) / 252) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((35 - 2 * w) / 252) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((35 - 2 * w) / 252) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((35 - 2 * w) / 252) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((35 - 2 * w) / 252) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((35 - 2 * w) / 252) ^ 1)
        + 2 * (181 * δ ^ 6 / 946176 + 167 * δ ^ 5 / 59136 + 9 * δ ^ 4 / 512 + 15 * δ ^ 3 / 256 + 55 * δ ^ 2 / 512 + 3 * δ / 32 + 1 / 32) - (-δ ^ 6 / 924 - δ ^ 5 / 462)
      = (1 / 16 + 3 * δ / 16 + 55 * δ ^ 2 / 256 + 15 * δ ^ 3 / 128 + 9 * δ ^ 4 / 256 + δ ^ 5 / 128 + 3 * δ ^ 6 / 2048) + (40 / 1701 + 40 * δ / 567 + 100 * δ ^ 2 / 729 + 800 * δ ^ 3 / 5103 + 11000 * δ ^ 4 / 107163 + 3860 * δ ^ 5 / 107163 + 45830 * δ ^ 6 / 8680203) * w := by
  have key : ∀ w : ℝ,
      2 * (1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((35 + 2 * w) / 252) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((35 + 2 * w) / 252) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((35 + 2 * w) / 252) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((35 + 2 * w) / 252) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((35 + 2 * w) / 252) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((35 + 2 * w) / 252) ^ 1) - 2 * (1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((35 - 2 * w) / 252) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((35 - 2 * w) / 252) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((35 - 2 * w) / 252) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((35 - 2 * w) / 252) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((35 - 2 * w) / 252) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((35 - 2 * w) / 252) ^ 1)
        + 2 * (181 * δ ^ 6 / 946176 + 167 * δ ^ 5 / 59136 + 9 * δ ^ 4 / 512 + 15 * δ ^ 3 / 256 + 55 * δ ^ 2 / 512 + 3 * δ / 32 + 1 / 32) - (-δ ^ 6 / 924 - δ ^ 5 / 462) - ((1 / 16 + 3 * δ / 16 + 55 * δ ^ 2 / 256 + 15 * δ ^ 3 / 128 + 9 * δ ^ 4 / 256 + δ ^ 5 / 128 + 3 * δ ^ 6 / 2048) + (40 / 1701 + 40 * δ / 567 + 100 * δ ^ 2 / 729 + 800 * δ ^ 3 / 5103 + 11000 * δ ^ 4 / 107163 + 3860 * δ ^ 5 / 107163 + 45830 * δ ^ 6 / 8680203) * w)
      = (w ^ 2 - 70) * (-2 * w / 11907 - 2 * δ * w / 3969 - 5 * δ ^ 2 * w / 5103 - 40 * δ ^ 3 * w / 35721 - 545 * δ ^ 4 * w / 750141 - 188 * δ ^ 5 * w / 750141 - 2179 * δ ^ 6 * w / 60761421 - δ ^ 4 * w ^ 3 / 10501974 - δ ^ 5 * w ^ 3 / 10501974 - 5 * δ ^ 6 * w ^ 3 / 189035532) := by
    intro w
    ring
  have h := key w
  rw [hw] at h
  simp only [sub_self, zero_mul, sub_eq_zero] at h
  exact h

/-- Exact value of the normalized weighted absolute fifth derivative mass, in terms
of an antiderivative of the weighted fifth derivative. -/
private theorem kl_value_abstract (δ : ℝ) (F : ℝ → ℝ)
    (hF : ∀ t, HasDerivAt F ((1 + δ * t) ^ 6 * (1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5)) t)
    (hF0 : F 0 = 0)
    (hFh : F (1 / 2) = (181 * δ ^ 6 / 946176 + 167 * δ ^ 5 / 59136 + 9 * δ ^ 4 / 512 + 15 * δ ^ 3 / 256 + 55 * δ ^ 2 / 512 + 3 * δ / 32 + 1 / 32))
    (hF1 : F 1 = (-δ ^ 6 / 924 - δ ^ 5 / 462))
    (hpair : ∀ t, F t + F (1 - t) = 1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((t - 1 / 2) ^ 2) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((t - 1 / 2) ^ 2) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((t - 1 / 2) ^ 2) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((t - 1 / 2) ^ 2) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((t - 1 / 2) ^ 2) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((t - 1 / 2) ^ 2) ^ 1) :
    (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|)
      = (1 / 16 + 3 * δ / 16 + 55 * δ ^ 2 / 256 + 15 * δ ^ 3 / 128 + 9 * δ ^ 4 / 256 + δ ^ 5 / 128 + 3 * δ ^ 6 / 2048) + (40 / 1701 + 40 * δ / 567 + 100 * δ ^ 2 / 729 + 800 * δ ^ 3 / 5103 + 11000 * δ ^ 4 / 107163 + 3860 * δ ^ 5 / 107163 + 45830 * δ ^ 6 / 8680203) * Real.sqrt 70 := by
  have hmain := kl_abs_integral_abstract δ F ((1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) ((1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) ((1 + Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) ((1 + Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) hF hF0
    (by linarith [kl_vo_lt_one])
    (by linarith [kl_vi_lt_vo])
    (by linarith [kl_vi_pos])
    (by linarith [kl_vi_pos])
    (by linarith [kl_vi_lt_vo])
    (by linarith [kl_vo_lt_one])
    (by intro t ht; exact kl_sign1 t ht.1 ht.2)
    (by intro t ht; exact kl_sign2 t ht.1 ht.2)
    (by intro t ht; exact kl_sign3 t ht.1 ht.2)
    (by intro t ht; exact kl_sign4 t ht.1 ht.2)
    (by intro t ht; exact kl_sign5 t ht.1 ht.2)
    (by intro t ht; exact kl_sign6 t ht.1 ht.2)
  rw [hmain]
  have hU1 : (((1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) - 1 / 2) ^ 2 = (35 + 2 * Real.sqrt 70) / 252 := by
    nlinarith [kl_vo_sq]
  have hU2 : (((1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) - 1 / 2) ^ 2 = (35 - 2 * Real.sqrt 70) / 252 := by
    nlinarith [kl_vi_sq]
  have e1 : F ((1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) + F ((1 + Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2) = 1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((35 + 2 * Real.sqrt 70) / 252) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((35 + 2 * Real.sqrt 70) / 252) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((35 + 2 * Real.sqrt 70) / 252) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((35 + 2 * Real.sqrt 70) / 252) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((35 + 2 * Real.sqrt 70) / 252) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((35 + 2 * Real.sqrt 70) / 252) ^ 1 := by
    have h := hpair ((1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2)
    have hT : (1 : ℝ) - (1 - Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2 = (1 + Real.sqrt ((35 + 2 * Real.sqrt 70) / 63)) / 2 := by ring
    rw [hT, hU1] at h
    exact h
  have e2 : F ((1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) + F ((1 + Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2) = 1 / 16 + 181 * δ ^ 6 / 473088 + 167 * δ ^ 5 / 29568 + 9 * δ ^ 4 / 256 + 15 * δ ^ 3 / 128 + 55 * δ ^ 2 / 256 + 3 * δ / 16 + (-42 * δ ^ 6) * ((35 - 2 * Real.sqrt 70) / 252) ^ 6 + (-756 * δ ^ 4 - 756 * δ ^ 5 - 175 * δ ^ 6) * ((35 - 2 * Real.sqrt 70) / 252) ^ 5 + (-945 * δ ^ 2 - 1890 * δ ^ 3 - 1155 * δ ^ 4 - 210 * δ ^ 5 + 45 * δ ^ 6 / 8) * ((35 - 2 * Real.sqrt 70) / 252) ^ 4 + (-84 - 252 * δ + 35 * δ ^ 2 + 490 * δ ^ 3 + 855 * δ ^ 4 / 2 + 281 * δ ^ 5 / 2 + 127 * δ ^ 6 / 8) * ((35 - 2 * Real.sqrt 70) / 252) ^ 3 + (35 + 105 * δ + 825 * δ ^ 2 / 8 + 125 * δ ^ 3 / 4 - 75 * δ ^ 4 / 8 - 15 * δ ^ 5 / 2 - 155 * δ ^ 6 / 128) * ((35 - 2 * Real.sqrt 70) / 252) ^ 2 + (-15 / 4 - 45 * δ / 4 - 225 * δ ^ 2 / 16 - 75 * δ ^ 3 / 8 - 225 * δ ^ 4 / 64 - 45 * δ ^ 5 / 64 - 15 * δ ^ 6 / 256) * ((35 - 2 * Real.sqrt 70) / 252) ^ 1 := by
    have h := hpair ((1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2)
    have hT : (1 : ℝ) - (1 - Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2 = (1 + Real.sqrt ((35 - 2 * Real.sqrt 70) / 63)) / 2 := by ring
    rw [hT, hU2] at h
    exact h
  rw [e1, e2, hFh, hF1]
  exact kl_arith δ (Real.sqrt 70) kl_w_sq

/-- Exact value of the normalized weighted absolute fifth derivative mass at m = 5. -/
private theorem kl_value (δ : ℝ) :
    (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ 6 * |1 - 30 * t + 210 * t ^ 2 - 560 * t ^ 3 + 630 * t ^ 4 - 252 * t ^ 5|)
      = (1 / 16 + 3 * δ / 16 + 55 * δ ^ 2 / 256 + 15 * δ ^ 3 / 128 + 9 * δ ^ 4 / 256 + δ ^ 5 / 128 + 3 * δ ^ 6 / 2048) + (40 / 1701 + 40 * δ / 567 + 100 * δ ^ 2 / 729 + 800 * δ ^ 3 / 5103 + 11000 * δ ^ 4 / 107163 + 3860 * δ ^ 5 / 107163 + 45830 * δ ^ 6 / 8680203) * Real.sqrt 70 :=
  kl_value_abstract δ (fun s : ℝ => 0 + 1 * s + (3 * δ - 15) * s ^ 2 + (5 * δ ^ 2 - 60 * δ + 70) * s ^ 3 + (5 * δ ^ 3 - 225 * δ ^ 2 / 2 + 315 * δ - 140) * s ^ 4 + (3 * δ ^ 4 - 120 * δ ^ 3 + 630 * δ ^ 2 - 672 * δ + 126) * s ^ 5 + (δ ^ 5 - 75 * δ ^ 4 + 700 * δ ^ 3 - 1400 * δ ^ 2 + 630 * δ - 42) * s ^ 6 + (δ ^ 6 / 7 - 180 * δ ^ 5 / 7 + 450 * δ ^ 4 - 1600 * δ ^ 3 + 1350 * δ ^ 2 - 216 * δ) * s ^ 7 + (-15 * δ ^ 6 / 4 + 315 * δ ^ 5 / 2 - 1050 * δ ^ 4 + 1575 * δ ^ 3 - 945 * δ ^ 2 / 2) * s ^ 8 + (70 * δ ^ 6 / 3 - 1120 * δ ^ 5 / 3 + 1050 * δ ^ 4 - 560 * δ ^ 3) * s ^ 9 + (-56 * δ ^ 6 + 378 * δ ^ 5 - 378 * δ ^ 4) * s ^ 10 + (630 * δ ^ 6 / 11 - 1512 * δ ^ 5 / 11) * s ^ 11 + (-21 * δ ^ 6) * s ^ 12) (kl_F_hasDerivAt δ)
    (by beta_reduce; ring)
    (by beta_reduce; ring)
    (by beta_reduce; ring)
    (fun t => kl_pair δ t)


/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 0, m = 5,
delta = 35800 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 0, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row0_P3 :
    higherFactor 5 (((⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 0 := by
  have hδd : (((⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ : PrintedRow).deltaQ : ℚ) : ℝ)
      = 35800 / 10 ^ 12 := by
    norm_num [PrintedRow.deltaQ]
  rw [hδd, kl_higherFactor, kl_value]
  have henv : envelopeFLowS3 0 = (862354157817 / 10 ^ 7 : ℝ) := by
    norm_num [envelopeFLowS3]
  rw [henv]
  have hw : Real.sqrt 70 ≤ (83666002653408 / 10 ^ 13 : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hα : 1 / 16 + 3 * (35800 / 10 ^ 12) / 16 + 55 * (35800 / 10 ^ 12) ^ 2 / 256 + 15 * (35800 / 10 ^ 12) ^ 3 / 128 + 9 * (35800 / 10 ^ 12) ^ 4 / 256 + (35800 / 10 ^ 12) ^ 5 / 128 + 3 * (35800 / 10 ^ 12) ^ 6 / 2048 ≤ (62500006712502 / 10 ^ 15 : ℝ) := by norm_num
  have hβ0 : (0 : ℝ) ≤ 40 / 1701 + 40 * (35800 / 10 ^ 12) / 567 + 100 * (35800 / 10 ^ 12) ^ 2 / 729 + 800 * (35800 / 10 ^ 12) ^ 3 / 5103 + 11000 * (35800 / 10 ^ 12) ^ 4 / 107163 + 3860 * (35800 / 10 ^ 12) ^ 5 / 107163 + 45830 * (35800 / 10 ^ 12) ^ 6 / 8680203 := by norm_num
  have hβ : 40 / 1701 + 40 * (35800 / 10 ^ 12) / 567 + 100 * (35800 / 10 ^ 12) ^ 2 / 729 + 800 * (35800 / 10 ^ 12) ^ 3 / 5103 + 11000 * (35800 / 10 ^ 12) ^ 4 / 107163 + 3860 * (35800 / 10 ^ 12) ^ 5 / 107163 + 45830 * (35800 / 10 ^ 12) ^ 6 / 8680203 ≤ (23515581596709 / 10 ^ 15 : ℝ) := by norm_num
  have hstep : (40 / 1701 + 40 * (35800 / 10 ^ 12) / 567 + 100 * (35800 / 10 ^ 12) ^ 2 / 729 + 800 * (35800 / 10 ^ 12) ^ 3 / 5103 + 11000 * (35800 / 10 ^ 12) ^ 4 / 107163 + 3860 * (35800 / 10 ^ 12) ^ 5 / 107163 + 45830 * (35800 / 10 ^ 12) ^ 6 / 8680203) * Real.sqrt 70 ≤ (40 / 1701 + 40 * (35800 / 10 ^ 12) / 567 + 100 * (35800 / 10 ^ 12) ^ 2 / 729 + 800 * (35800 / 10 ^ 12) ^ 3 / 5103 + 11000 * (35800 / 10 ^ 12) ^ 4 / 107163 + 3860 * (35800 / 10 ^ 12) ^ 5 / 107163 + 45830 * (35800 / 10 ^ 12) ^ 6 / 8680203) * (83666002653408 / 10 ^ 13 : ℝ) := mul_le_mul_of_nonneg_left hw hβ0
  have hβw : (40 / 1701 + 40 * (35800 / 10 ^ 12) / 567 + 100 * (35800 / 10 ^ 12) ^ 2 / 729 + 800 * (35800 / 10 ^ 12) ^ 3 / 5103 + 11000 * (35800 / 10 ^ 12) ^ 4 / 107163 + 3860 * (35800 / 10 ^ 12) ^ 5 / 107163 + 45830 * (35800 / 10 ^ 12) ^ 6 / 8680203) * (83666002653408 / 10 ^ 13 : ℝ) ≤ (23515581596709 / 10 ^ 15 : ℝ) * (83666002653408 / 10 ^ 13 : ℝ) := by nlinarith [hβ]
  have h2 : 332640 * ((62500006712502 / 10 ^ 15 : ℝ) + (23515581596709 / 10 ^ 15 : ℝ) * (83666002653408 / 10 ^ 13 : ℝ)) ≤ (862354157817 / 10 ^ 7 : ℝ) := by norm_num
  nlinarith [hα, hstep, hβw, h2]

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 43, m = 5,
delta = 33490 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 43, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row43_P3 :
    higherFactor 5 (((⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 43 := by
  have hδd : (((⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ : PrintedRow).deltaQ : ℚ) : ℝ)
      = 33490 / 10 ^ 12 := by
    norm_num [PrintedRow.deltaQ]
  rw [hδd, kl_higherFactor, kl_value]
  have henv : envelopeFLowS3 43 = (862354151841 / 10 ^ 7 : ℝ) := by
    norm_num [envelopeFLowS3]
  rw [henv]
  have hw : Real.sqrt 70 ≤ (83666002653408 / 10 ^ 13 : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num⟩
  have hα : 1 / 16 + 3 * (33490 / 10 ^ 12) / 16 + 55 * (33490 / 10 ^ 12) ^ 2 / 256 + 15 * (33490 / 10 ^ 12) ^ 3 / 128 + 9 * (33490 / 10 ^ 12) ^ 4 / 256 + (33490 / 10 ^ 12) ^ 5 / 128 + 3 * (33490 / 10 ^ 12) ^ 6 / 2048 ≤ (62500006279377 / 10 ^ 15 : ℝ) := by norm_num
  have hβ0 : (0 : ℝ) ≤ 40 / 1701 + 40 * (33490 / 10 ^ 12) / 567 + 100 * (33490 / 10 ^ 12) ^ 2 / 729 + 800 * (33490 / 10 ^ 12) ^ 3 / 5103 + 11000 * (33490 / 10 ^ 12) ^ 4 / 107163 + 3860 * (33490 / 10 ^ 12) ^ 5 / 107163 + 45830 * (33490 / 10 ^ 12) ^ 6 / 8680203 := by norm_num
  have hβ : 40 / 1701 + 40 * (33490 / 10 ^ 12) / 567 + 100 * (33490 / 10 ^ 12) ^ 2 / 729 + 800 * (33490 / 10 ^ 12) ^ 3 / 5103 + 11000 * (33490 / 10 ^ 12) ^ 4 / 107163 + 3860 * (33490 / 10 ^ 12) ^ 5 / 107163 + 45830 * (33490 / 10 ^ 12) ^ 6 / 8680203 ≤ (23515581433747 / 10 ^ 15 : ℝ) := by norm_num
  have hstep : (40 / 1701 + 40 * (33490 / 10 ^ 12) / 567 + 100 * (33490 / 10 ^ 12) ^ 2 / 729 + 800 * (33490 / 10 ^ 12) ^ 3 / 5103 + 11000 * (33490 / 10 ^ 12) ^ 4 / 107163 + 3860 * (33490 / 10 ^ 12) ^ 5 / 107163 + 45830 * (33490 / 10 ^ 12) ^ 6 / 8680203) * Real.sqrt 70 ≤ (40 / 1701 + 40 * (33490 / 10 ^ 12) / 567 + 100 * (33490 / 10 ^ 12) ^ 2 / 729 + 800 * (33490 / 10 ^ 12) ^ 3 / 5103 + 11000 * (33490 / 10 ^ 12) ^ 4 / 107163 + 3860 * (33490 / 10 ^ 12) ^ 5 / 107163 + 45830 * (33490 / 10 ^ 12) ^ 6 / 8680203) * (83666002653408 / 10 ^ 13 : ℝ) := mul_le_mul_of_nonneg_left hw hβ0
  have hβw : (40 / 1701 + 40 * (33490 / 10 ^ 12) / 567 + 100 * (33490 / 10 ^ 12) ^ 2 / 729 + 800 * (33490 / 10 ^ 12) ^ 3 / 5103 + 11000 * (33490 / 10 ^ 12) ^ 4 / 107163 + 3860 * (33490 / 10 ^ 12) ^ 5 / 107163 + 45830 * (33490 / 10 ^ 12) ^ 6 / 8680203) * (83666002653408 / 10 ^ 13 : ℝ) ≤ (23515581433747 / 10 ^ 15 : ℝ) * (83666002653408 / 10 ^ 13 : ℝ) := by nlinarith [hβ]
  have h2 : 332640 * ((62500006279377 / 10 ^ 15 : ℝ) + (23515581433747 / 10 ^ 15 : ℝ) * (83666002653408 / 10 ^ 13 : ℝ)) ≤ (862354151841 / 10 ^ 7 : ℝ) := by norm_num
  nlinarith [hα, hstep, hβw, h2]

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 44, m = 6,
delta = 23300 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 44, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row44_P3 :
    higherFactor 6 (((⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 44 := by
  let r : PrintedRow := ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩
  have hrow : derivativeRowCheck r = true := by
    have h₁ : r ∈ tableTwo := by decide
    have h₂ : r.logIndex ≤ 49 := by norm_num [r]
    exact checked_first_derivative_rows r h₁ h₂
  have hmain : higherFactor r.m (r.deltaQ : ℝ) ≤ lowDerivativeCap r.logIndex := by
    apply higherFactor_of_row_check
    exact hrow
  have hstep : higherFactor 6 (((r : PrintedRow).deltaQ : ℚ) : ℝ) ≤ envelopeFLowS3 44 := by
    calc
      higherFactor 6 (((r : PrintedRow).deltaQ : ℚ) : ℝ) = higherFactor r.m (r.deltaQ : ℝ) := by
        dsimp [r, PrintedRow.deltaQ] <;> norm_num
      _ ≤ lowDerivativeCap r.logIndex := hmain
      _ = envelopeFLowS3 r.logIndex := by
        dsimp [r]
        norm_num [envelopeFLowS3, lowDerivativeCap]
      _ = envelopeFLowS3 44 := by
        dsimp [r]
        norm_num
  exact hstep

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 45, m = 7,
delta = 16280 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 45, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row45_P3 :
    higherFactor 7 (((⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 45 := by
  let r : PrintedRow := ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩
  have hrow : derivativeRowCheck r = true := by
    have h₁ : r ∈ tableTwo := by decide
    have h₂ : r.logIndex ≤ 49 := by norm_num [r]
    exact checked_first_derivative_rows r h₁ h₂
  have hmain : higherFactor r.m (r.deltaQ : ℝ) ≤ lowDerivativeCap r.logIndex := by
    apply higherFactor_of_row_check
    exact hrow
  have hstep : higherFactor 7 (((r : PrintedRow).deltaQ : ℚ) : ℝ) ≤ envelopeFLowS3 45 := by
    calc
      higherFactor 7 (((r : PrintedRow).deltaQ : ℚ) : ℝ) = higherFactor r.m (r.deltaQ : ℝ) := by
        dsimp [r, PrintedRow.deltaQ] <;> norm_num
      _ ≤ lowDerivativeCap r.logIndex := hmain
      _ = envelopeFLowS3 r.logIndex := by
        dsimp [r]
        norm_num [envelopeFLowS3, lowDerivativeCap]
      _ = envelopeFLowS3 45 := by
        dsimp [r]
        norm_num
  exact hstep

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 46, m = 8,
delta = 11340 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 46, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row46_P3 :
    higherFactor 8 (((⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 46 := by
  let r : PrintedRow := ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩
  have hrow : derivativeRowCheck r = true := by
    have h₁ : r ∈ tableTwo := by decide
    have h₂ : r.logIndex ≤ 49 := by norm_num [r]
    exact checked_first_derivative_rows r h₁ h₂
  have hmain : higherFactor r.m (r.deltaQ : ℝ) ≤ lowDerivativeCap r.logIndex := by
    apply higherFactor_of_row_check
    exact hrow
  have hstep : higherFactor 8 (((r : PrintedRow).deltaQ : ℚ) : ℝ) ≤ envelopeFLowS3 46 := by
    calc
      higherFactor 8 (((r : PrintedRow).deltaQ : ℚ) : ℝ) = higherFactor r.m (r.deltaQ : ℝ) := by
        dsimp [r, PrintedRow.deltaQ] <;> norm_num
      _ ≤ lowDerivativeCap r.logIndex := hmain
      _ = envelopeFLowS3 r.logIndex := by
        dsimp [r]
        norm_num [envelopeFLowS3, lowDerivativeCap]
      _ = envelopeFLowS3 46 := by
        dsimp [r]
        norm_num
  exact hstep

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 47, m = 9,
delta = 8080 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 47, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row47_P3 :
    higherFactor 9 (((⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 47 := by
  let r : PrintedRow := ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩
  have hrow : derivativeRowCheck r = true := by
    have h₁ : r ∈ tableTwo := by decide
    have h₂ : r.logIndex ≤ 49 := by norm_num [r]
    exact checked_first_derivative_rows r h₁ h₂
  have hmain : higherFactor r.m (r.deltaQ : ℝ) ≤ lowDerivativeCap r.logIndex := by
    apply higherFactor_of_row_check
    exact hrow
  have hstep : higherFactor 9 (((r : PrintedRow).deltaQ : ℚ) : ℝ) ≤ envelopeFLowS3 47 := by
    calc
      higherFactor 9 (((r : PrintedRow).deltaQ : ℚ) : ℝ) = higherFactor r.m (r.deltaQ : ℝ) := by
        dsimp [r, PrintedRow.deltaQ] <;> norm_num
      _ ≤ lowDerivativeCap r.logIndex := hmain
      _ = envelopeFLowS3 r.logIndex := by
        dsimp [r]
        norm_num [envelopeFLowS3, lowDerivativeCap]
      _ = envelopeFLowS3 47 := by
        dsimp [r]
        norm_num
  exact hstep

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 48, m = 11,
delta = 6000 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 48, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row48_P3 :
    higherFactor 11 (((⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 48 := by
  let r : PrintedRow := ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩
  have hrow : derivativeRowCheck r = true := by
    have h₁ : r ∈ tableTwo := by decide
    have h₂ : r.logIndex ≤ 49 := by norm_num [r]
    exact checked_first_derivative_rows r h₁ h₂
  have hmain : higherFactor r.m (r.deltaQ : ℝ) ≤ lowDerivativeCap r.logIndex := by
    apply higherFactor_of_row_check
    exact hrow
  have hstep : higherFactor 11 (((r : PrintedRow).deltaQ : ℚ) : ℝ) ≤ envelopeFLowS3 48 := by
    calc
      higherFactor 11 (((r : PrintedRow).deltaQ : ℚ) : ℝ) = higherFactor r.m (r.deltaQ : ℝ) := by
        dsimp [r, PrintedRow.deltaQ] <;> norm_num
      _ ≤ lowDerivativeCap r.logIndex := hmain
      _ = envelopeFLowS3 r.logIndex := by
        dsimp [r]
        norm_num [envelopeFLowS3, lowDerivativeCap]
      _ = envelopeFLowS3 48 := by
        dsimp [r]
        norm_num
  exact hstep

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 49, m = 15,
delta = 4682 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 49, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row49_P3 :
    higherFactor 15 (((⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 49 := by
  let r : PrintedRow := ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩
  have hrow : derivativeRowCheck r = true := by
    have h₁ : r ∈ tableTwo := by decide
    have h₂ : r.logIndex ≤ 49 := by norm_num [r]
    exact checked_first_derivative_rows r h₁ h₂
  have hmain : higherFactor r.m (r.deltaQ : ℝ) ≤ lowDerivativeCap r.logIndex := by
    apply higherFactor_of_row_check
    exact hrow
  have hstep : higherFactor 15 (((r : PrintedRow).deltaQ : ℚ) : ℝ) ≤ envelopeFLowS3 49 := by
    calc
      higherFactor 15 (((r : PrintedRow).deltaQ : ℚ) : ℝ) = higherFactor r.m (r.deltaQ : ℝ) := by
        dsimp [r, PrintedRow.deltaQ] <;> norm_num
      _ ≤ lowDerivativeCap r.logIndex := hmain
      _ = envelopeFLowS3 r.logIndex := by
        dsimp [r]
        norm_num [envelopeFLowS3, lowDerivativeCap]
      _ = envelopeFLowS3 49 := by
        dsimp [r]
        norm_num
  exact hstep

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 50, m = 20,
delta = 3889 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 50, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row50_P3 :
    higherFactor 20 (((⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 50 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 51, m = 28,
delta = 3625 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 51, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row51_P3 :
    higherFactor 28 (((⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 51 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 52, m = 39,
delta = 3803 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 52, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row52_P3 :
    higherFactor 39 (((⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 52 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 53, m = 48,
delta = 4088 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 53, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row53_P3 :
    higherFactor 48 (((⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 53 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 54, m = 54,
delta = 4311 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 54, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row54_P3 :
    higherFactor 54 (((⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 54 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 55, m = 56,
delta = 4386 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 55, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row55_P3 :
    higherFactor 56 (((⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 55 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 56, m = 59,
delta = 4508 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 56, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row56_P3 :
    higherFactor 59 (((⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 56 := by
  sorry

/-- LEAF: page 5 display 2.21 and page 9 display 2.58 at Table 2 row of log index 57, m = 59,
delta = 4506 10^-12: the normalized weighted L1 mass higherFactor m delta of the m-th derivative
of the weight is at most envelopeFLowS3 57, the mpmath quadrature value rounded up. Needs the
true integral, for example by the sign pattern of the m-th derivative between its m simple
roots. Class HARD. -/
theorem envelope_F_row57_P3 :
    higherFactor 59 (((⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ : PrintedRow).deltaQ : ℚ) : ℝ) ≤
      envelopeFLowS3 57 := by
  sorry

/-- Assembly: the exact statement of the LEAF envelope_F_low_S3 of SPLIT_envelope_sigma2_low.lean
from the sixteen per row leaves, by cases over Table 2 on page 13. -/
theorem envelope_F_low_split_P3 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact envelope_F_row0_P3
  · exact envelope_F_row43_P3
  · exact envelope_F_row44_P3
  · exact envelope_F_row45_P3
  · exact envelope_F_row46_P3
  · exact envelope_F_row47_P3
  · exact envelope_F_row48_P3
  · exact envelope_F_row49_P3
  · exact envelope_F_row50_P3
  · exact envelope_F_row51_P3
  · exact envelope_F_row52_P3
  · exact envelope_F_row53_P3
  · exact envelope_F_row54_P3
  · exact envelope_F_row55_P3
  · exact envelope_F_row56_P3
  · exact envelope_F_row57_P3
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow

end LeanLab.KadiriLumley2014.Task92
