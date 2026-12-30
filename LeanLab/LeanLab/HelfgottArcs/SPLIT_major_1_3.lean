/-
Split of HelfgottArcs.major_1_3.
The target major arc bound for the convolution weight obtained from etaT2 and two
copies of eta1 is proved from five leaves: the finite-height zero input, the
analytic major arc estimate, the exponential tail bound at height 10^8 / q, the
threshold comparison and the final numerical error budget. No new definitions
are introduced.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.HelfgottArcs.Statements

namespace LeanLab.HelfgottArcs
open LeanLab.GRHComputations
open scoped ArithmeticFunction

/-- LEAF: the GRH input supplies the zero-location hypothesis up to height
10^8 / q for every primitive character of modulus q <= 300000. -/
theorem leaf_zeros_of_input (hG : HelfgottInput) (q : ℕ) [NeZero q] (hq : q ≤ 300000)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 10 ^ 8 / (q : ℝ) → s.re = 1 / 2 := by
  intro s hs h0 h1 him
  by_cases hq_even : Even q
  · refine hG q χ hχ s hs h0 h1 (Or.inr ⟨hq_even, ?_, ?_⟩)
    · exact le_trans hq (by norm_num)
    · exact him.trans (le_max_left _ _)
  · exact hG q χ hχ s hs h0 h1 (Or.inl ⟨hq_even, hq, him⟩)

/-- LEAF: the analytic major arc estimate for the convolution weight
mconv etaT2 (mconv eta1 eta1) with an explicit smooth-error bound at a height
T0 above max(4 pi^2 |delta|) 100, assuming no zeros of the character
L-function off the critical line up to T0. -/
theorem leaf_analytic_major_bound (x : ℝ) (hx : 1 ≤ x) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ T0 : ℝ)
    (hT0 : max (4 * Real.pi ^ 2 * |δ|) 100 ≤ T0)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T0 → s.re = 1 / 2) :
    MajorShape (mconv etaT2 (mconv eta1 eta1)) χ δ x
      (T0 * Real.log ((q : ℝ) * T0 / (2 * Real.pi)) *
          (3.5 * Real.exp (-0.1598 * T0) +
            0.64 * (if δ = 0 then (0 : ℝ) else
              Real.exp (-0.1065 * (T0 / (Real.pi * |δ|)) ^ 2))) +
        (1.675 * Real.sqrt T0 * Real.log ((q : ℝ) * T0) + 5.056 * 1.37259 * Real.sqrt T0 +
          1.954 * Real.log (q : ℝ) + 51.047) / Real.sqrt x +
        (6 + 22 * |δ|) / x + (Real.log (q : ℝ) + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x)) := by
  sorry

private lemma exp_one_lower_k7q2 :
    (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) < Real.exp 1 := by
  have h := (abs_le.mp Real.exp_one_near_20).1
  linarith

private lemma exp_799_div_15_lower_k7q2 :
    (13596 * 10 ^ 19 : ℝ) < Real.exp (799 / 15) := by
  have he1 := exp_one_lower_k7q2
  have he1_nonneg : 0 ≤ (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) := by norm_num
  have h53 : (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 53 <
      (Real.exp 1) ^ 53 :=
    pow_lt_pow_left₀ he1 he1_nonneg (by norm_num)
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 4 / 15 by norm_num) 6
  have hprod : (13596 * 10 ^ 19 : ℝ) <
      (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 53 *
        (∑ i ∈ Finset.range 6, ((4 / 15 : ℝ) ^ i / (i.factorial : ℝ))) := by
    norm_num [Finset.sum_range_succ]
  have h_a := mul_le_mul_of_nonneg_left hsum (pow_nonneg he1_nonneg 53)
  have h_b := mul_le_mul_of_nonneg_right h53.le (le_of_lt (Real.exp_pos (4 / 15)))
  have h_exp : (Real.exp 1) ^ 53 * Real.exp (4 / 15) = Real.exp (799 / 15) := by
    rw [Real.exp_one_pow 53, ← Real.exp_add]
    congr 1
    norm_num
  linarith

private lemma log_one_e8_le_k7q2 : Real.log (1e8 : ℝ) ≤ 18.421 := by
  have hlog10 : Real.log 10 < 2.3025851 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h1e8 : (1e8 : ℝ) = 10 ^ 8 := by norm_num
  rw [h1e8, Real.log_pow]
  push_cast
  nlinarith

private lemma log_one_e8_div_two_pi_le_k7q2 :
    Real.log (1e8 / (2 * Real.pi)) ≤ 16.583 := by
  have hxpos : (0 : ℝ) < 1e8 / (2 * Real.pi) := by positivity
  rw [Real.log_le_iff_le_exp hxpos]
  have he1 := exp_one_lower_k7q2
  have he1_nonneg : 0 ≤ (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) := by norm_num
  have hpow : (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 ≤
      (Real.exp 1) ^ 16 :=
    pow_le_pow_left₀ he1_nonneg he1.le 16
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 583 / 1000 by norm_num) 12
  let S : ℝ := ∑ i ∈ Finset.range 12, ((583 / 1000 : ℝ) ^ i / (i.factorial : ℝ))
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg (fun i _ => by positivity)
  have h_a := mul_le_mul_of_nonneg_left hsum (pow_nonneg he1_nonneg 16)
  have h_b := mul_le_mul_of_nonneg_right hpow hS_nonneg
  have hS_def : S = ∑ i ∈ Finset.range 12, ((583 / 1000 : ℝ) ^ i / (i.factorial : ℝ)) := rfl
  have h_exp : (Real.exp 1) ^ 16 * Real.exp (583 / 1000) = Real.exp (16583 / 1000) := by
    rw [Real.exp_one_pow 16, ← Real.exp_add]
    congr 1
    norm_num
  have hrat : (1e8 : ℝ) ≤
      2 * 3.141592 *
        ((363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * S) := by
    rw [hS_def]
    norm_num [Finset.sum_range_succ]
  have hrebuild : (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * S ≤
      Real.exp (16583 / 1000) := by
    calc
      (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * S
          ≤ (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * Real.exp (583 / 1000) :=
            mul_le_mul_of_nonneg_left hsum (pow_nonneg he1_nonneg 16)
      _ ≤ (Real.exp 1) ^ 16 * Real.exp (583 / 1000) := by
            exact mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos _))
      _ = Real.exp (16583 / 1000) := h_exp
  have hπpos : (0 : ℝ) < 3.141592 := by norm_num
  have hπmul : 2 * 3.141592 *
        ((363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * S) ≤
      2 * Real.pi * Real.exp (16583 / 1000) := by
    have h1 : 2 * 3.141592 ≤ 2 * Real.pi := by linarith [Real.pi_gt_d6]
    have h2 : (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * S ≤
        Real.exp (16583 / 1000) := hrebuild
    have h1nonneg : (0 : ℝ) ≤ 2 * 3.141592 := by norm_num
    have h2nonneg : 0 ≤ (363916618873 / 133877442384 - 2 / 10 ^ 20 : ℝ) ^ 16 * S :=
      mul_nonneg (pow_nonneg he1_nonneg 16) hS_nonneg
    have hbnonneg : 0 ≤ 2 * Real.pi := by positivity
    have hprod := mul_le_mul h1 h2 h2nonneg hbnonneg
    nlinarith [hprod]
  have hfinal : (1e8 : ℝ) ≤ 2 * Real.pi * Real.exp (16583 / 1000) :=
    le_trans hrat hπmul
  have hdec : (16.583 : ℝ) = 16583 / 1000 := by norm_num
  rw [hdec]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
  nlinarith [hfinal]

private lemma log_le_300000_k7q2 {q : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000) :
    Real.log q ≤ 12.612 := by
  have hqpos : 0 < q := by linarith
  have hle : Real.log q ≤ Real.log 300000 := Real.log_le_log hqpos hq
  have hlog10 : Real.log 10 < 2.3025851 := by
    rw [Real.log_ten_eq]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog300 : Real.log (300000 : ℝ) < 12.612 := by
    have h300 : (300000 : ℝ) = 3 * 10 ^ 5 := by norm_num
    rw [h300, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast
    linarith [Real.log_three_lt_d9, hlog10]
  linarith

/-- LEAF: the exponential tail in the analytic error bound at T0 = 10^8 / q
is at most 4.269e-14 / q for 1 <= q <= 300000 and |delta| <= 1.2e6 / q. -/
theorem leaf_tail_le {q δ : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    1e8 / q * Real.log (q * (1e8 / q) / (2 * Real.pi)) *
        (3.5 * Real.exp (-0.1598 * (1e8 / q)) +
          0.64 * (if δ = 0 then (0 : ℝ) else
            Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2))) ≤
      4.269e-14 / q := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : q ≠ 0 := hqpos.ne'
  have hT : (1000 / 3 : ℝ) ≤ 1e8 / q := by
    rw [le_div_iff₀ hqpos]
    nlinarith
  have hlog_arg : q * (1e8 / q) / (2 * Real.pi) = 1e8 / (2 * Real.pi) := by
    field_simp [hqne]
  rw [hlog_arg]
  have hLle : Real.log (1e8 / (2 * Real.pi)) ≤ 16.583 :=
    log_one_e8_div_two_pi_le_k7q2
  have hLpos : 0 ≤ Real.log (1e8 / (2 * Real.pi)) := by
    apply Real.log_nonneg
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hpos : (0 : ℝ) < Real.pi := Real.pi_pos
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith
  -- bound the first exponential term
  have hexp_lower : (13596 * 10 ^ 19 : ℝ) <
      Real.exp (0.1598 * (1e8 / q)) := by
    have harg : (799 / 15 : ℝ) ≤ 0.1598 * (1e8 / q) := by
      nlinarith [hT]
    have h1 := exp_799_div_15_lower_k7q2
    have h2 : Real.exp (799 / 15) ≤ Real.exp (0.1598 * (1e8 / q)) :=
      Real.exp_le_exp.mpr harg
    linarith
  have hexp1_le : Real.exp (-0.1598 * (1e8 / q)) ≤
      (13596 * 10 ^ 19 : ℝ)⁻¹ := by
    have hneg : -0.1598 * (1e8 / q) = -(0.1598 * (1e8 / q)) := by ring
    rw [hneg, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos (0.1598 * (1e8 / q)))
      (by norm_num : (0 : ℝ) < 13596 * 10 ^ 19)).mpr hexp_lower.le
  have hfirst : 3.5 * Real.exp (-0.1598 * (1e8 / q)) ≤
      3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ := by
    exact mul_le_mul_of_nonneg_left hexp1_le (by norm_num)
  -- bound the second exponential term
  have hsecond : 0.64 * (if δ = 0 then (0 : ℝ) else
      Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2)) ≤
      0.64 * ((10 : ℝ) ^ 29)⁻¹ := by
    by_cases hδ0 : δ = 0
    · rw [if_pos hδ0]
      have : (0 : ℝ) ≤ 0.64 * ((10 : ℝ) ^ 29)⁻¹ := by positivity
      simpa using this
    · rw [if_neg hδ0]
      have hδabs_pos : 0 < |δ| := abs_pos.mpr hδ0
      have hqδ : q * |δ| ≤ 1200000 := by
        have hmul := mul_le_mul_of_nonneg_left hδ hqpos.le
        have hrhs : q * (4 * 300000 / q) = 1200000 := by
          field_simp [hqne]
          norm_num
        linarith
      have hpi32 : Real.pi < 3.2 := by linarith [Real.pi_lt_d2]
      have hden_pos : 0 < Real.pi * (q * |δ|) :=
        mul_pos Real.pi_pos (mul_pos hqpos hδabs_pos)
      have hden_lt : Real.pi * (q * |δ|) < 3840000 := by
        have h1 : Real.pi * (q * |δ|) ≤ 3.2 * (q * |δ|) :=
          mul_le_mul_of_nonneg_right hpi32.le (mul_pos hqpos hδabs_pos).le
        have h2 : 3.2 * (q * |δ|) ≤ 3.2 * 1200000 :=
          mul_le_mul_of_nonneg_left hqδ (by norm_num)
        nlinarith
      have hratio_eq : (1e8 / q) / (Real.pi * |δ|) =
          1e8 / (Real.pi * (q * |δ|)) := by
        field_simp [hqne, hδabs_pos.ne', Real.pi_pos.ne']
      have hratio : (26 : ℝ) ≤ (1e8 / q) / (Real.pi * |δ|) := by
        rw [hratio_eq, le_div_iff₀ hden_pos]
        nlinarith
      have hsq : (26 : ℝ) ^ 2 ≤ ((1e8 / q) / (Real.pi * |δ|)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hratio 2
      have hexp_arg : -0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2 ≤ -70 := by
        nlinarith
      have hexp_le : Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2) ≤
          Real.exp (-70) := Real.exp_le_exp.mpr hexp_arg
      have h70 : (10 : ℝ) ^ 29 ≤ Real.exp 70 := by
        have hbase : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow2 : (27 / 10 : ℝ) ^ 70 ≤ Real.exp 70 := by
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 27 / 10) hbase 70
          rwa [Real.exp_one_pow] at hpow
        have hrat : (10 : ℝ) ^ 29 ≤ (27 / 10 : ℝ) ^ 70 := by norm_num
        exact le_trans hrat hpow2
      have hexp70 : Real.exp (-70) ≤ ((10 : ℝ) ^ 29)⁻¹ := by
        rw [Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos 70) (by positivity : (0 : ℝ) < (10 : ℝ) ^ 29)).mpr h70
      have hstep : Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2) ≤
          ((10 : ℝ) ^ 29)⁻¹ := le_trans hexp_le hexp70
      exact mul_le_mul_of_nonneg_left hstep (by norm_num)
  -- assemble
  have hbracket_nonneg : 0 ≤
      3.5 * Real.exp (-0.1598 * (1e8 / q)) +
        0.64 * (if δ = 0 then (0 : ℝ) else
          Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2)) := by
    have h1 : 0 ≤ 3.5 * Real.exp (-0.1598 * (1e8 / q)) := by positivity
    have h2 : 0 ≤ 0.64 * (if δ = 0 then (0 : ℝ) else
        Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2)) := by
      split_ifs <;> positivity
    linarith
  have hbracket : 3.5 * Real.exp (-0.1598 * (1e8 / q)) +
        0.64 * (if δ = 0 then (0 : ℝ) else
          Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2)) ≤
      3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ + 0.64 * ((10 : ℝ) ^ 29)⁻¹ := by
    linarith [hfirst, hsecond]
  have hmul1 : Real.log (1e8 / (2 * Real.pi)) *
      (3.5 * Real.exp (-0.1598 * (1e8 / q)) +
        0.64 * (if δ = 0 then (0 : ℝ) else
          Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2))) ≤
      16.583 * (3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ + 0.64 * ((10 : ℝ) ^ 29)⁻¹) := by
    have h1 := mul_le_mul_of_nonneg_right hLle hbracket_nonneg
    have h2 := mul_le_mul_of_nonneg_left hbracket (by norm_num : (0:ℝ) ≤ 16.583)
    linarith
  have hnum : (1e8 : ℝ) * 16.583 *
      (3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ + 0.64 * ((10 : ℝ) ^ 29)⁻¹) ≤ 4.269e-14 := by
    norm_num
  have hscaled : (1e8 / q) *
      (Real.log (1e8 / (2 * Real.pi)) *
        (3.5 * Real.exp (-0.1598 * (1e8 / q)) +
          0.64 * (if δ = 0 then (0 : ℝ) else
            Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2)))) ≤
      (1e8 / q) * 16.583 *
        (3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ + 0.64 * ((10 : ℝ) ^ 29)⁻¹) := by
    have := mul_le_mul_of_nonneg_left hmul1 (by positivity : (0 : ℝ) ≤ 1e8 / q)
    nlinarith
  have hfinal : (1e8 / q) * 16.583 *
      (3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ + 0.64 * ((10 : ℝ) ^ 29)⁻¹) ≤ 4.269e-14 / q := by
    have hqinv : (0 : ℝ) ≤ 1 / q := by positivity
    have := mul_le_mul_of_nonneg_left hnum hqinv
    field_simp [hqne] at this ⊢
    nlinarith
  have hscaled' : (1e8 / q) * Real.log (1e8 / (2 * Real.pi)) *
      (3.5 * Real.exp (-0.1598 * (1e8 / q)) +
        0.64 * (if δ = 0 then (0 : ℝ) else
          Real.exp (-0.1065 * ((1e8 / q) / (Real.pi * |δ|)) ^ 2))) ≤
      (1e8 / q) * 16.583 *
        (3.5 * (13596 * 10 ^ 19 : ℝ)⁻¹ + 0.64 * ((10 : ℝ) ^ 29)⁻¹) := by
    simpa [mul_assoc] using hscaled
  exact le_trans hscaled' hfinal

/-- LEAF: the height T0 = 10^8 / q satisfies the lower threshold
max(4 pi^2 |delta|) 100 <= T0 for 1 <= q <= 300000 and |delta| <= 1.2e6 / q. -/
theorem leaf_threshold_le {q δ : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (hδ : |δ| ≤ 4 * 300000 / q) :
    max (4 * Real.pi ^ 2 * |δ|) 100 ≤ 1e8 / q := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpipi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
  have hfirst : 4 * Real.pi ^ 2 * |δ| ≤ 1e8 / q := by
    have hcoef : 0 ≤ 4 * Real.pi ^ 2 := by positivity
    have hδmul : 4 * Real.pi ^ 2 * |δ| ≤ 4 * Real.pi ^ 2 * (4 * 300000 / q) :=
      mul_le_mul_of_nonneg_left hδ hcoef
    have hnum : 4 * Real.pi ^ 2 * (4 * 300000) ≤ 1e8 := by
      nlinarith [hpipi]
    have hcalc : 4 * Real.pi ^ 2 * (4 * 300000 / q) = (4 * Real.pi ^ 2 * (4 * 300000)) / q := by
      ring
    have hstep : 4 * Real.pi ^ 2 * (4 * 300000 / q) ≤ 1e8 / q := by
      rw [hcalc]
      exact div_le_div_of_nonneg_right hnum hqpos.le
    exact le_trans hδmul hstep
  have hsecond : (100 : ℝ) ≤ 1e8 / q := by
    rw [le_div_iff₀ hqpos]
    nlinarith
  exact max_le hfirst hsecond

/-- LEAF: the final numerical comparison showing the explicit intermediate
error bound is at most 4.269e-14 / q + (380600 / sqrt q + 76) / sqrt x. -/
theorem leaf_error_budget_le {q x δ : ℝ} (hq1 : 1 ≤ q) (hq : q ≤ 300000)
    (hx : 10 ^ 8 ≤ x) (hδ : |δ| ≤ 4 * 300000 / q) :
    4.269e-14 / q +
      (1.675 * Real.sqrt (1e8 / q) * Real.log (q * (1e8 / q)) +
          (5.056 * 1.37259) * Real.sqrt (1e8 / q) + 1.954 * Real.log q + 51.047) / Real.sqrt x +
      (6 + 22 * |δ|) / x + (Real.log q + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x) ≤
      4.269e-14 / q + 1 / Real.sqrt x * (380600 / Real.sqrt q + 76) := by
  have hqpos : (0 : ℝ) < q := by linarith
  have hxpos : (0 : ℝ) < x := by norm_num at hx ⊢; linarith
  have hsx_pos : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hsq_pos : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hqpos
  have hx' : (1e8 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hsqrtx_ge : (10000 : ℝ) ≤ Real.sqrt x := by
    have h1 : Real.sqrt (10 ^ 8 : ℝ) ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    have h2 : Real.sqrt (10 ^ 8 : ℝ) = 10000 := by
      have : (10 ^ 8 : ℝ) = 10000 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)]
    linarith
  have hD : |δ| ≤ 1200000 / q := by
    have hδ' := hδ
    norm_num at hδ'
    exact hδ'
  have hsqrt_div : Real.sqrt (1e8 / q) = 10000 / Real.sqrt q := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1e8) q]
    have h2 : Real.sqrt (1e8 : ℝ) = 10000 := by
      have : (1e8 : ℝ) = 10000 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10000)]
    rw [h2]
  have hlog_arg : q * (1e8 / q) = (1e8 : ℝ) := by
    field_simp [hqpos.ne']
  have hLle : Real.log (1e8 : ℝ) ≤ 18.421 := log_one_e8_le_k7q2
  have hlogq_bound : Real.log q ≤ 12.612 := log_le_300000_k7q2 hq1 hq
  have hlogq_nonneg : 0 ≤ Real.log q := Real.log_nonneg hq1
  set A : ℝ := 1.675 * Real.sqrt (1e8 / q) * Real.log (q * (1e8 / q)) +
      (5.056 * 1.37259) * Real.sqrt (1e8 / q) + 1.954 * Real.log q + 51.047 with hAdef
  set B : ℝ := 6 + 22 * |δ| with hBdef
  set C : ℝ := (Real.log q + 6) * (3 + 17 * |δ|) with hCdef
  have hA_le : A ≤ 377949.9004 / Real.sqrt q + 75.690848 := by
    rw [hAdef]
    have hnum_le : 1.675 * (10000 : ℝ) * Real.log (1e8) +
        (5.056 * 1.37259) * 10000 ≤ 377949.9004 := by
      nlinarith [hLle]
    have hdiv := div_le_div_of_nonneg_right hnum_le hsq_pos.le
    have hlogterm : 1.954 * Real.log q + 51.047 ≤ 75.690848 := by
      nlinarith [hlogq_bound]
    rw [hsqrt_div, hlog_arg]
    have heq : 1.675 * (10000 / Real.sqrt q) * Real.log (1e8) +
          (5.056 * 1.37259) * (10000 / Real.sqrt q) =
        (1.675 * (10000 : ℝ) * Real.log (1e8) +
          (5.056 * 1.37259) * 10000) / Real.sqrt q := by
      field_simp [hsq_pos.ne']
    rw [heq]
    linarith [hdiv, hlogterm]
  have hB_le : B / Real.sqrt x ≤ 6 / 10000 + 2640 / q := by
    have hBbound : B ≤ 6 + 26400000 / q := by
      rw [hBdef]
      have hmul : 22 * |δ| ≤ 22 * (1200000 / q) :=
        mul_le_mul_of_nonneg_left hD (by norm_num)
      have hrhs : 22 * (1200000 / q) = 26400000 / q := by ring
      linarith
    have hBnonneg : 0 ≤ B := by rw [hBdef]; positivity
    have hnumpos : 0 ≤ 6 + 26400000 / q := by positivity
    calc
      B / Real.sqrt x ≤ (6 + 26400000 / q) / Real.sqrt x :=
        div_le_div_of_nonneg_right hBbound hsx_pos.le
      _ ≤ (6 + 26400000 / q) / 10000 :=
        div_le_div_of_nonneg_left hnumpos (by norm_num : (0 : ℝ) < 10000) hsqrtx_ge
      _ = 6 / 10000 + 2640 / q := by
        field_simp [hqpos.ne']
        ring
  have hC_le : C / x ≤ 3.796848 / q + 6e-7 := by
    have hlog6_nonneg : 0 ≤ Real.log q + 6 := by linarith
    have hCbound1 : C ≤ (Real.log q + 6) * (3 + 20400000 / q) := by
      rw [hCdef]
      have h3 : 3 + 17 * |δ| ≤ 3 + 20400000 / q := by
        have hmul : 17 * |δ| ≤ 17 * (1200000 / q) :=
          mul_le_mul_of_nonneg_left hD (by norm_num)
        have hrhs : 17 * (1200000 / q) = 20400000 / q := by ring
        linarith
      exact mul_le_mul_of_nonneg_left h3 hlog6_nonneg
    have hlog6_le : Real.log q + 6 ≤ 18.612 := by linarith
    have hCnonneg : 0 ≤ C := by
      rw [hCdef]
      positivity
    have hub_nonneg : 0 ≤ (Real.log q + 6) * (3 + 20400000 / q) := by positivity
    calc
      C / x ≤ ((Real.log q + 6) * (3 + 20400000 / q)) / x :=
        div_le_div_of_nonneg_right hCbound1 hxpos.le
      _ ≤ ((Real.log q + 6) * (3 + 20400000 / q)) / 1e8 :=
        div_le_div_of_nonneg_left hub_nonneg (by norm_num : (0 : ℝ) < 1e8) hx'
      _ ≤ (18.612 * (3 + 20400000 / q)) / 1e8 := by
        apply div_le_div_of_nonneg_right ?_ (by norm_num : (0 : ℝ) ≤ 1e8)
        have hpos3 : 0 ≤ 3 + 20400000 / q := by positivity
        exact mul_le_mul_of_nonneg_right hlog6_le hpos3
      _ ≤ 3.796848 / q + 6e-7 := by
        have hrew : (18.612 * (3 + 20400000 / q)) / 1e8 =
            (18.612 * 3) / 1e8 + (18.612 * 20400000) / 1e8 / q := by
          field_simp [hqpos.ne']
        rw [hrew]
        have h1 : (18.612 * 3) / 1e8 ≤ (6e-7 : ℝ) := by norm_num
        have h2 : (18.612 * 20400000) / 1e8 / q ≤ 3.796848 / q := by
          apply div_le_div_of_nonneg_right _ hqpos.le
          norm_num
        linarith [h1, h2]
  have hrewrite : A / Real.sqrt x + B / x + C / (x * Real.sqrt x) =
      (A + B / Real.sqrt x + C / x) / Real.sqrt x := by
    set y : ℝ := Real.sqrt x with hy
    have hypos : 0 < y := by simpa [hy] using hsx_pos
    have hy2 : x = y * y := by
      rw [hy]
      exact (Real.mul_self_sqrt hxpos.le).symm
    rw [hy2]
    field_simp [hypos.ne']
  have hnum_le : A + B / Real.sqrt x + C / x ≤ 380600 / Real.sqrt q + 76 := by
    have hinv_le : (1 : ℝ) / q ≤ 1 / Real.sqrt q := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt q := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hq1
      have hqeq : q = Real.sqrt q * Real.sqrt q := (Real.mul_self_sqrt hqpos.le).symm
      calc
        (1 : ℝ) / q = (1 / Real.sqrt q) / Real.sqrt q := by
          conv_lhs => rw [hqeq]
          field_simp [hsq_pos.ne']
        _ ≤ (1 / Real.sqrt q) / 1 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1) hsq1
        _ = 1 / Real.sqrt q := by ring
    have hdivq : 2643.796848 / q ≤ 2643.796848 / Real.sqrt q := by
      have hm := mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 2643.796848)
      rw [mul_one_div, mul_one_div] at hm
      exact hm
    have hsum2 : A + B / Real.sqrt x + C / x ≤
        (377949.9004 / Real.sqrt q + 75.690848) +
          ((6 / 10000 + 2640 / q) + (3.796848 / q + 6e-7)) := by
      linarith [hA_le, hB_le, hC_le]
    have hcoef : 2640 / q + 3.796848 / q ≤ 2643.796848 / q := by
      rw [← add_div]
      norm_num
    have hcoef2 : (377949.9004 : ℝ) / Real.sqrt q + 2643.796848 / Real.sqrt q =
        380593.697248 / Real.sqrt q := by
      rw [← add_div]
      norm_num
    have hlecoef : 380593.697248 / Real.sqrt q ≤ 380600 / Real.sqrt q := by
      apply div_le_div_of_nonneg_right _ hsq_pos.le
      norm_num
    have hconst : (75.690848 : ℝ) + (6 / 10000 + 6e-7) ≤ 76 := by norm_num
    linarith [hdivq, hcoef, hcoef2, hlecoef, hconst]
  have hgoal : 4.269e-14 / q + A / Real.sqrt x + B / x + C / (x * Real.sqrt x) ≤
      4.269e-14 / q + 1 / Real.sqrt x * (380600 / Real.sqrt q + 76) := by
    have hff : A / Real.sqrt x + B / x + C / (x * Real.sqrt x) ≤
        1 / Real.sqrt x * (380600 / Real.sqrt q + 76) := by
      rw [hrewrite]
      have hright : 1 / Real.sqrt x * (380600 / Real.sqrt q + 76) =
          (380600 / Real.sqrt q + 76) / Real.sqrt x := by ring
      rw [hright]
      exact div_le_div_of_nonneg_right hnum_le hsx_pos.le
    linarith [hff]
  have hgoal' := hgoal
  rw [hAdef, hBdef, hCdef] at hgoal'
  exact hgoal'

/-- The split theorem: the exact target statement assembled from the five
leaves with no remaining sorry. -/
theorem major_1_3_split (hG : HelfgottInput) (x : ℝ) (hx : 10 ^ 8 ≤ x) (q : ℕ) [NeZero q] (hq : q ≤ 300000) (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℝ) (hδ : |δ| ≤ 4 * 300000 / q) : MajorShape (mconv etaT2 (mconv eta1 eta1)) χ δ x (4.269e-14 / q + 1 / Real.sqrt x * (380600 / Real.sqrt q + 76)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqr : (q : ℝ) ≤ 300000 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hx0 : (0 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hx1 : (1 : ℝ) ≤ x := by norm_num at hx ⊢; linarith
  have hT0 : max (4 * Real.pi ^ 2 * |δ|) 100 ≤ 1e8 / (q : ℝ) :=
    leaf_threshold_le hq1 hqr hδ
  have hzeros := leaf_zeros_of_input hG q hq χ hχ
  have hana := leaf_analytic_major_bound x hx1 q χ hχ δ (1e8 / (q : ℝ)) hT0
    (fun s hs h0 h1 him => hzeros s hs h0 h1 (by norm_num at him ⊢; exact him))
  have htail := leaf_tail_le hq1 hqr hδ
  have hA : MajorShape (mconv etaT2 (mconv eta1 eta1)) χ δ x
      (4.269e-14 / (q : ℝ) +
        (1.675 * Real.sqrt (1e8 / (q : ℝ)) * Real.log ((q : ℝ) * (1e8 / (q : ℝ))) +
          (5.056 * 1.37259) * Real.sqrt (1e8 / (q : ℝ)) +
          1.954 * Real.log (q : ℝ) + 51.047) / Real.sqrt x +
        (6 + 22 * |δ|) / x + (Real.log (q : ℝ) + 6) * (3 + 17 * |δ|) / (x * Real.sqrt x)) := by
    unfold MajorShape at hana ⊢
    refine hana.trans ?_
    apply mul_le_mul_of_nonneg_right ?_ hx0
    linarith [htail]
  have hbudget := leaf_error_budget_le hq1 hqr hx hδ
  exact hA.trans (mul_le_mul_of_nonneg_right hbudget hx0)

end LeanLab.HelfgottArcs
