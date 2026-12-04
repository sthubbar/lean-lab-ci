import LeanLab.ChirreHagen2025.Decomp391a
import LeanLab.ChirreHagen2025.IntegralRepair391c

/-!
Alternative supply for Decomp358d.mangoldt_large_range.
Use Ramare page 119 up to the unevaluated auxiliary integral and the
proved conservative scalar bound instead of the audited page 120 step.
JRT page 4 Lemma 10 retains its exact 0.67 conclusion.
https://doi.org/10.4064/aa159-2-2
https://arxiv.org/abs/2303.13785
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp391b
open ArithmeticFunction MeasureTheory Set

/-- Ramare page 119, retain the auxiliary integral before the audited comparison. -/
noncomputable def correctedTail (x : ℝ) : ℝ :=
  if Real.log x < 2 * 5.69693 * Real.log (2.44 * 10 ^ 12) ^ 2 then 1.75 / 10 ^ 12
  else ∫ u in Ioi (Real.log (2.44 * 10 ^ 12 : ℝ)),
    u * Real.exp (-(Real.log x / 5.69693) / u - u) / (2 * Real.pi)

/-- Ramare pages 118 and 119, the transition parameter covers the scalar repair. -/
theorem transition_parameter (x : ℝ)
    (hx : 2 * 5.69693 * Real.log (2.44 * 10 ^ 12) ^ 2 ≤ Real.log x) :
    1568 ≤ Real.log x / 5.69693 := by
  have hl : 28 ≤ Real.log (2.44 * 10 ^ 12 : ℝ) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    calc
      Real.exp 28 = Real.exp 1 ^ (28 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (2.72 : ℝ) ^ 28 := by gcongr; linarith [Real.exp_one_lt_d9]
      _ ≤ 2.44 * 10 ^ 12 := by norm_num
  have hs := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 28) hl 2
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 5.69693)).mpr
  nlinarith

/-- JRT page 4 scalar budget, valid for the retained auxiliary integral. -/
theorem corrected_tail_scaled (x : ℝ) (hx : 100000 ≤ x) :
    correctedTail x * Real.log x ^ 2 ≤ 1 / 1000 := by
  unfold correctedTail
  split_ifs with hsmall
  · have hh := Decomp429e.zero_tail_scaled_bound x hx
    simpa only [Decomp429e.zeroTailError, if_pos hsmall] using hh
  · have ht : 0 < Real.log (2.44 * 10 ^ 12 : ℝ) := Real.log_pos (by norm_num)
    have hh := IntegralRepair391c.auxiliary_integral_scaled
      (Real.log x / 5.69693) _ (transition_parameter x (le_of_not_gt hsmall)) ht
    have heq : (5.69693 : ℝ) * (Real.log x / 5.69693) = Real.log x := by ring
    simpa only [heq] using hh

/-- JRT page 4 budget generalized to any error with the proved scaled allowance. -/
theorem transfer_budget_of_scaled_error (x E : ℝ) (hx : 100000 ≤ x)
    (hE : E * Real.log x ^ 2 ≤ 1 / 1000) :
    (if x ≤ 10 ^ 19 then 0.94 / Real.sqrt x else 0.64673 / Real.log x ^ 2) +
      0.047 / Real.sqrt x + (Real.log (2 * Real.pi) + 0.0001) / x +
        E ≤ 0.67 / Real.log x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs : 300 ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
  have hr := Decomp429e.log_square_sqrt_bounds x hx
  have hself : Real.log x ^ 2 / x ≤ 1 / 600 := by
    have heq : Real.log x ^ 2 / x = (Real.log x ^ 2 / Real.sqrt x) / Real.sqrt x := by
      rw [div_div, ← pow_two, Real.sq_sqrt hx0.le]
    rw [heq]
    apply (div_le_iff₀ hs0).mpr
    nlinarith [hr.1]
  have hlogpi : Real.log (2 * Real.pi) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have he : (8 : ℝ) ≤ Real.exp 3 := by
      calc
        (8 : ℝ) ≤ (2.7 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr; linarith [Real.exp_one_gt_d9]
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [Real.pi_lt_four]
  have hc : ((Real.log (2 * Real.pi) + 0.0001) / x) * Real.log x ^ 2 ≤
      3.0001 / 600 := by
    calc
      _ = (Real.log (2 * Real.pi) + 0.0001) * (Real.log x ^ 2 / x) := by ring
      _ ≤ 3.0001 * (Real.log x ^ 2 / x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by nlinarith [hself]
  have ht (C : ℝ) (hC : Real.log x ^ 2 / Real.sqrt x ≤ C) :
      (0.047 / Real.sqrt x) * Real.log x ^ 2 ≤ 0.047 * C := by
    calc
      _ = 0.047 * (Real.log x ^ 2 / Real.sqrt x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by norm_num)
  have he := hE
  apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
  by_cases hsmall : x ≤ (10 ^ 19 : ℝ)
  · rw [if_pos hsmall]
    have hm : (0.94 / Real.sqrt x) * Real.log x ^ 2 ≤ 0.47 := by
      calc
        _ = 0.94 * (Real.log x ^ 2 / Real.sqrt x) := by ring
        _ ≤ 0.94 * (1 / 2) := mul_le_mul_of_nonneg_left hr.1 (by norm_num)
        _ = _ := by norm_num
    have hh := ht (1 / 2) hr.1
    nlinarith
  · rw [if_neg hsmall]
    have hh := ht (1 / 100) (hr.2 (lt_of_not_ge hsmall).le)
    have hm : (0.64673 / Real.log x ^ 2) * Real.log x ^ 2 = 0.64673 := by field_simp
    nlinarith


/-! ### Ramare page 120, the printed scalar form lies below the retained integral

`Audit391b.not_printed_auxiliary_integral_bound` shows that the closed form
`(1 + 2 sqrt a) / (2 pi) * exp (-2 sqrt a)` printed on page 120 is not an upper
bound for the auxiliary integral. Since `correctedTail` retains the integral, the
repair needs the opposite comparison: the printed closed form has to be dominated
by the integral. That is what the private result below proves, so what is left of
the leaf is exactly the zero estimate.

The comparison is a saddle-point lower bound. With `a = log x / 5.69693` and
`s = sqrt a`, the exponent satisfies `a / u + u = 2 s + (u - s) ^ 2 / u`
exactly, so on `[s, s + sqrt (s / 2)]` the integrand is at least
`s * exp (-2 s) * exp (-(u - s) ^ 2 / s)`, and `exp (-t) >= 1 - t` there turns
the lower bound into the quadratic `1 - (u - s) ^ 2 / s`, whose integral is
`(1 / 2) * sqrt (s / 2)`. The transition hypothesis gives `s >= 39`. -/

/-- The transition logarithm is at least 28. -/
private theorem log_transition_lower : 28 ≤ Real.log (2.44 * 10 ^ 12 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  calc
    Real.exp 28 = Real.exp 1 ^ (28 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 28 := by gcongr; linarith [Real.exp_one_lt_d9]
    _ ≤ 2.44 * 10 ^ 12 := by norm_num

/-- The transition logarithm is at most 30. -/
private theorem log_transition_upper : Real.log (2.44 * 10 ^ 12 : ℝ) ≤ 30 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  calc
    (2.44 * 10 ^ 12 : ℝ) ≤ (2.7 : ℝ) ^ 30 := by norm_num
    _ ≤ Real.exp 1 ^ 30 := by gcongr; linarith [Real.exp_one_gt_d9]
    _ = Real.exp 30 := by rw [← Real.exp_nat_mul]; norm_num

/-- Ramare page 120, the printed scalar form lies below the retained integral. -/
private theorem zero_tail_le_auxiliary_integral (x : ℝ) (hx : 100000 ≤ x)
    (hsmall : ¬ (Real.log x < 2 * 5.69693 * Real.log (2.44 * 10 ^ 12) ^ 2)) :
    Decomp429e.zeroTailError x ≤
      ∫ u in Ioi (Real.log (2.44 * 10 ^ 12 : ℝ)),
        u * Real.exp (-(Real.log x / 5.69693) / u - u) / (2 * Real.pi) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hL0 : 0 < Real.log (2.44 * 10 ^ 12 : ℝ) := by linarith [log_transition_lower]
  set L : ℝ := Real.log (2.44 * 10 ^ 12 : ℝ) with hL
  set a : ℝ := Real.log x / 5.69693 with ha
  set s : ℝ := Real.sqrt a with hs
  have ha0 : 0 < a := by rw [ha]; positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg a
  have hspos : 0 < s := Real.sqrt_pos.mpr ha0
  have hs2 : s ^ 2 = a := Real.sq_sqrt ha0.le
  have hge : 2 * 5.69693 * L ^ 2 ≤ Real.log x := le_of_not_gt hsmall
  have h2 : 2 * L ^ 2 ≤ a := by
    rw [ha, le_div_iff₀ (by norm_num : (0 : ℝ) < 5.69693)]
    nlinarith
  have ha_ge : 1568 ≤ a := by
    have hLsq : (784 : ℝ) ≤ L ^ 2 := by nlinarith [log_transition_lower, hL]
    nlinarith
  have hs39 : 39 ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  set d : ℝ := Real.sqrt (s / 2) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd44 : 4.4 ≤ d := by
    rw [hd]
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hd2 : d ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
  set g : ℝ → ℝ := fun u => u * Real.exp (-a / u - u) / (2 * Real.pi) with hgdef
  have hspos2 : 0 < 2 * Real.pi := by positivity
  have hgnonneg : ∀ u ∈ Ioi L, 0 ≤ g u := by
    intro u hu
    have hu0 : 0 < u := lt_trans hL0 hu
    rw [hgdef]
    have he : 0 < Real.exp (-a / u - u) := Real.exp_pos _
    positivity
  have hgint : IntegrableOn g (Ioi L) := by
    have h := (IntegralRepair391c.auxiliary_integral_bound a L ha0.le hL0).1
    simpa only [hgdef] using h
  have hsub : Icc s (s + d) ⊆ Ioi L := by
    intro u hu
    have hL30 : L ≤ 30 := by rw [hL]; exact log_transition_upper
    have : L < s := by linarith
    exact lt_of_lt_of_le this hu.1
  have hstep1 : ∫ u in Icc s (s + d), g u ≤ ∫ u in Ioi L, g u := by
    refine setIntegral_mono_set hgint ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact hgnonneg u hu
    · filter_upwards [] with u hu
      exact hsub hu
  have hpt : ∀ u ∈ Icc s (s + d),
      (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) ≤ g u := by
    intro u hu
    obtain ⟨hus, hud⟩ := hu
    have hu0 : 0 < u := lt_of_lt_of_le hspos hus
    have hkey : a / u + u - 2 * s = (u - s) ^ 2 / u := by
      rw [← hs2]
      field_simp
      ring
    have hle : (u - s) ^ 2 / u ≤ (u - s) ^ 2 / s :=
      div_le_div_of_nonneg_left (sq_nonneg _) hspos hus
    have harg : -2 * s + -((u - s) ^ 2 / s) ≤ -a / u - u := by
      have h1 : a / u + u ≤ 2 * s + (u - s) ^ 2 / s := by linarith
      rw [neg_div]
      linarith
    have hexp : Real.exp (-2 * s) * Real.exp (-((u - s) ^ 2 / s)) ≤
        Real.exp (-a / u - u) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr harg
    have htle : (u - s) ^ 2 / s ≤ 1 / 2 := by
      have h1 : (u - s) ^ 2 ≤ d ^ 2 := by nlinarith
      rw [hd2] at h1
      rw [div_le_iff₀ hspos]
      linarith
    have hlin : 1 / 2 ≤ Real.exp (-((u - s) ^ 2 / s)) := by
      have h2 : 1 - (u - s) ^ 2 / s ≤ Real.exp (-((u - s) ^ 2 / s)) := by
        have := Real.add_one_le_exp (-((u - s) ^ 2 / s))
        linarith
      linarith
    have hB : (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) ≤
        (s / (2 * Real.pi)) * Real.exp (-a / u - u) := by
      calc
        (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2)
            = (s / (2 * Real.pi)) * (Real.exp (-2 * s) * (1 / 2)) := by ring
        _ ≤ (s / (2 * Real.pi)) *
              (Real.exp (-2 * s) * Real.exp (-((u - s) ^ 2 / s))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
        _ ≤ (s / (2 * Real.pi)) * Real.exp (-a / u - u) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
    have hsu : s / (2 * Real.pi) ≤ u / (2 * Real.pi) :=
      div_le_div_of_nonneg_right hus (by positivity)
    have he0 : 0 ≤ Real.exp (-a / u - u) := (Real.exp_pos _).le
    have hC : (s / (2 * Real.pi)) * Real.exp (-a / u - u) ≤
        u * Real.exp (-a / u - u) / (2 * Real.pi) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hus he0) (by positivity)
    rw [hgdef]
    exact hB.trans hC
  have hminor_int : ∫ u in Icc s (s + d),
      (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) =
      (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) * d := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hminor_intble : IntegrableOn
      (fun _ : ℝ => (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2))
      (Icc s (s + d)) :=
    (by fun_prop : Continuous fun _ : ℝ =>
      (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2)).integrableOn_Icc
  have hgintIcc : IntegrableOn g (Icc s (s + d)) := hgint.mono_set hsub
  have hnum : (1 + 2 * s) / (2 * Real.pi) * Real.exp (-2 * s) ≤
      (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) * d := by
    have hcoef : 2 + 1 / 39 ≤ (1 / 2) * d := by nlinarith
    have hmul : (1 + 2 * s) ≤ s * ((1 / 2) * d) := by
      have h1 : (1 : ℝ) ≤ s / 39 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right hcoef hs0
      nlinarith
    have hstep : (1 + 2 * s) / (2 * Real.pi) * Real.exp (-2 * s) ≤
        (s * ((1 / 2) * d)) / (2 * Real.pi) * Real.exp (-2 * s) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact div_le_div_of_nonneg_right hmul hspos2.le
    refine hstep.trans_eq ?_
    field_simp
  have hchain : (1 + 2 * s) / (2 * Real.pi) * Real.exp (-2 * s) ≤ ∫ u in Ioi L, g u := by
    calc
      (1 + 2 * s) / (2 * Real.pi) * Real.exp (-2 * s)
          ≤ (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) * d := hnum
      _ = ∫ u in Icc s (s + d),
            (s / (2 * Real.pi)) * Real.exp (-2 * s) * (1 / 2) := hminor_int.symm
      _ ≤ ∫ u in Icc s (s + d), g u :=
          setIntegral_mono_on hminor_intble hgintIcc measurableSet_Icc hpt
      _ ≤ ∫ u in Ioi L, g u := hstep1
  unfold Decomp429e.zeroTailError
  rw [if_neg hsmall]
  simpa only [ha, hs, hgdef, hL] using hchain

/-- LEAF. Ramare page 118 equation 5.1 and page 119 last upper bound on J.
This isolates the zero input before the audited scalar integration on page 120.
It contains neither a Mangoldt sum nor a psi estimate. -/
theorem zero_sum_reduction (x : ℝ) (hx : 100000 ≤ x) :
    ‖∑' ρ, Decomp391a.zeroTerm x ρ‖ ≤ 0.047 / Real.sqrt x + correctedTail x := by
  have hz := Decomp391a.zero_sum_bound x hx
  unfold correctedTail
  split_ifs with hsmall
  · have he : Decomp429e.zeroTailError x = 1.75 / 10 ^ 12 := by
      simp only [Decomp429e.zeroTailError, if_pos hsmall]
    rw [he] at hz
    simpa only [if_pos hsmall] using hz
  · have he : Decomp429e.zeroTailError x ≤
        ∫ u in Ioi (Real.log (2.44 * 10 ^ 12 : ℝ)),
          u * Real.exp (-(Real.log x / 5.69693) / u - u) / (2 * Real.pi) := by
      exact zero_tail_le_auxiliary_integral x hx hsmall
    rw [show Decomp429e.zeroTailError x =
        (1 + 2 * Real.sqrt (Real.log x / 5.69693)) / (2 * Real.pi) *
          Real.exp (-2 * Real.sqrt (Real.log x / 5.69693)) by
        simp only [Decomp429e.zeroTailError, if_neg hsmall]] at hz
    simp only [Decomp429e.zeroTailError, if_neg hsmall] at he
    linarith [he]

/-- JRT page 3 Lemma 9, using the corrected scalar route.
CONDITIONAL ON the explicit formula and the zero sum reduction. -/
theorem mangoldt_psi_transfer (x : ℝ) (hx : 100000 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n / (n : ℝ)) - Real.log x +
        Real.eulerMascheroniConstant ≤
      |Chebyshev.psi x - x| / x + 0.047 / Real.sqrt x +
        (Real.log (2 * Real.pi) + 0.0001) / x + correctedTail x := by
  have hx0 : 0 < x := by linarith
  have hpsi := div_le_div_of_nonneg_right (le_abs_self (Chebyshev.psi x - x)) hx0.le
  have hz := Complex.re_le_norm (-(∑' ρ, Decomp391a.zeroTerm x ρ))
  simp only [Complex.neg_re, norm_neg] at hz
  have hb := zero_sum_reduction x hx
  have hi := Decomp391a.remainder_integral_le x (by linarith)
  rw [(Decomp391a.weighted_explicit_formula x hx).2]
  have hc : Real.log (2 * Real.pi) / x ≤ (Real.log (2 * Real.pi) + 0.0001) / x := by
    apply div_le_div_of_nonneg_right _ hx0.le
    linarith
  linarith

/-- Exact sealed Decomp358d large-range statement through the conservative repair.
CONDITIONAL ON the explicit formula, zero reduction and two existing psi leaves. -/
theorem mangoldt_large_range (m : ℕ) (hm : 100000 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, vonMangoldt n / (n : ℝ)) ≤
      Real.log (m : ℝ) - Real.eulerMascheroniConstant +
        0.67 / Real.log (m : ℝ) ^ 2 := by
  have hm' : (100000 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hpsi : |Chebyshev.psi m - (m : ℝ)| / (m : ℝ) ≤
      if (m : ℝ) ≤ 10 ^ 19 then 0.94 / Real.sqrt m else 0.64673 / Real.log (m : ℝ) ^ 2 := by
    split_ifs with hsmall
    · have hp := Decomp429e.psi_finite_range m hm' hsmall
      have hs : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
      calc
        _ ≤ (0.94 * Real.sqrt m) / (m : ℝ) :=
          div_le_div_of_nonneg_right hp hm0.le
        _ = _ := by
          field_simp
          nlinarith [Real.sq_sqrt hm0.le]
    · have hp := Decomp429e.psi_logarithmic_error m hm'
      have hh := div_le_div_of_nonneg_right hp hm0.le
      convert hh using 1 <;> field_simp
  have htransfer := mangoldt_psi_transfer m hm'
  simp only [Nat.floor_natCast] at htransfer
  have hbudget := transfer_budget_of_scaled_error m (correctedTail m) hm' (corrected_tail_scaled m hm')
  linarith

end LeanLab.ChirreHagen2025.Decomp391b
