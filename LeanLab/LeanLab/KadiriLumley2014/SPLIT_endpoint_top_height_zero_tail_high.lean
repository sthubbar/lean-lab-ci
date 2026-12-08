/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.28, page 7 display 2.47 and
page 9 displays 2.59 and 2.60, with Table 2 on page 13. SPLIT of
endpoint_top_height_zero_tail_high_S10 from SPLIT_table_endpoint_budget_high.lean,
ROUTE BURST S10 burst-20261124, step tablehighb.
Every zero above H2 = 3e12 is bounded by display 2.28, proved in GIterated92 as
smoothingG_norm_higher_im, with e^(u beta) + 1 at most e^u + 1 and X^(beta - 1) at most 1, and
with the conjugate zeros handled by smoothingG_norm_conj of Conjugation301. This is display 2.59
with sigma0 = 1. The pointwise step is PROVED here. What is left is the reciprocal power sum over
zeros above 3e12, display 2.47 at H = 3e12, and a numeric check.
Uncertified mpmath: twice S3 of display 2.47 at 3e12 times 3e12^m is about 0.14 for m = 61 and 64,
below the leaf budget 1; the final product is about 1e-123 on rows 58 to 60 and 1e-129 on row
150, against the budget 1e-5.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_high
import LeanLab.KadiriLumley2014.GIterated92
import LeanLab.KadiriLumley2014.Conjugation301
import LeanLab.KadiriLumley2014.SPLIT_endpoint_top_height_zero_tail_high_numeric
import LeanLab.KadiriLumley2014.PROOF_power_tail_generic_task4515

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory
open scoped ComplexConjugate
open Task64

/-- The higher factor F of page 5 display 2.24 is nonnegative. -/
theorem higherFactor_nonneg_S10 (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ higherFactor m δ := by
  unfold higherFactor
  refine div_nonneg ?_ (weight_mass_pos m).le
  refine intervalIntegral.integral_nonneg (by norm_num) (fun t ht => ?_)
  have h1 : 0 ≤ 1 + δ * t := by nlinarith [ht.1]
  exact mul_nonneg (pow_nonneg h1 _) (abs_nonneg _)

/-- Page 5 display 2.28 with the trivial factor X^(beta - 1) at most 1, the summand of display
2.59 with sigma0 = 1, for a zero of either sign of ordinate. PROVED. -/
theorem zeroSummand_le_top_S10 (m : ℕ) {δ u X : ℝ} (hδ : 0 < δ) (hu : 0 < u) (hX : 1 ≤ X)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (hγ : 0 < |ρ.1.im|) :
    zeroSummand m δ u X ρ ≤
      higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (m + 1)) := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hF := higherFactor_nonneg_S10 m hδ.le
  have key : ∀ s : ℂ, 0 < s.re → s.re < 1 → 0 < s.im →
      ‖smoothingG m δ u s‖ ≤ higherFactor m δ * (Real.exp u + 1) /
        ((Real.exp u - 1) * δ ^ m * s.im ^ (m + 1)) := by
    intro s h1 h2 h3
    refine (smoothingG_norm_higher_im m hδ hu h1 h2.le h3).trans ?_
    have hus : u * s.re ≤ u := by nlinarith
    have hnum : higherFactor m δ * (Real.exp (u * s.re) + 1) ≤
        higherFactor m δ * (Real.exp u + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr hus]) hF
    have hD : 0 ≤ (Real.exp u - 1) * δ ^ m * s.im ^ (m + 1) := by positivity
    exact div_le_div_of_nonneg_right hnum hD
  have hG : ‖smoothingG m δ u ρ‖ ≤ higherFactor m δ * (Real.exp u + 1) /
      ((Real.exp u - 1) * δ ^ m * |ρ.1.im| ^ (m + 1)) := by
    rcases lt_or_gt_of_ne (abs_pos.mp hγ) with hneg | hpos
    · have h := key (conj (ρ : ℂ)) (by simpa using ρ.2.2.1) (by simpa using ρ.2.2.2)
        (by simpa using hneg)
      rw [Task301.smoothingG_norm_conj m hδ.le u] at h
      rw [abs_of_neg hneg]
      simpa using h
    · rw [abs_of_pos hpos]
      exact key ρ ρ.2.2.1 ρ.2.2.2 hpos
  have hXp : X ^ ((ρ : ℂ).re - 1) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith [ρ.2.2.2])
  have hmult : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  unfold zeroSummand
  calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u ρ‖ *
        X ^ ((ρ : ℂ).re - 1)
      ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u ρ‖ * 1 :=
        mul_le_mul_of_nonneg_left hXp (mul_nonneg hmult (norm_nonneg _))
    _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (higherFactor m δ * (Real.exp u + 1) /
        ((Real.exp u - 1) * δ ^ m * |ρ.1.im| ^ (m + 1))) * 1 := by
        gcongr
    _ = _ := by
        have ha : |ρ.1.im| ^ (m + 1) ≠ 0 := by positivity
        have hd : δ ^ m ≠ 0 := by positivity
        rw [mul_one]
        field_simp

/-- The m of the four rows of log index at least 58 of Table 2 lies between 60 and 65. -/
private theorem row_m_bounds_top_S10 : ∀ r ∈ tableTwo, 58 ≤ r.logIndex → 60 ≤ r.m ∧ r.m ≤ 65 := by
  decide +kernel

/-- Numeric core of display 2.47 at the verified height 3e12 for m between 60 and 65: for any
height U in [3e12 - 1, 3e12] the Rosser window bound at U, evaluated at the endpoint height
3e12, is below the half budget 1 / (2 * 3e12^m), so that the two signs of the ordinate together
stay below 1 / 3e12^m. Uses log U below 29, countQ U at most 5 / U and countRemainder U at most
18, in the same shape as window_numeric_S1k for the sixteen low rows. -/
private theorem window_numeric_top_S10 {m : ℕ} {U : ℝ} (hm60 : 60 ≤ m) (hm65 : m ≤ 65)
    (hU0 : 0 < U) (hUlo : (3000000000000 : ℝ) - 1 ≤ U) (hUhi : U ≤ 3000000000000) :
    (1 / (2 * π) + Task259.countQ U) *
        ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m)) +
      2 * Task259.countRemainder U * (1 / U ^ (m + 1)) ≤
      1 / (2 * 3000000000000 ^ m) := by
  have hUbig : (1000000000000 : ℝ) ≤ U := by linarith
  have h2pi : 0 < 2 * π := by positivity
  have hexp : (3000000000000 : ℝ) < Real.exp 29 := by
    have h1 : (2.7182818283 : ℝ) ^ 29 ≤ Real.exp 1 ^ 29 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 29
    rw [Real.exp_one_pow] at h1
    have h2 : (3000000000000 : ℝ) < (2.7182818283 : ℝ) ^ 29 := by norm_num
    linarith
  have hlogU : Real.log U < 29 := by
    rw [Real.log_lt_iff_lt_exp hU0]
    linarith
  have hlogU1 : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le hU0]
    nlinarith [Real.exp_one_lt_d9, hUlo]
  have hl1 : 1 ≤ Real.log (U / (2 * π)) := by
    have hq : 0 < U / (2 * π) := by positivity
    rw [Real.le_log_iff_exp_le hq, le_div_iff₀ h2pi]
    nlinarith [Real.exp_one_lt_d9, Real.pi_lt_four, hUlo]
  have hl29 : Real.log (U / (2 * π)) ≤ 29 := by
    have hd : U / (2 * π) ≤ U := div_le_self hU0.le (by nlinarith [Real.pi_gt_d2])
    have := Real.log_le_log (by positivity) hd
    linarith
  have hQ : Task259.countQ U ≤ 5 / U := by
    unfold Task259.countQ
    rw [div_le_div_iff₀ (by positivity) hU0]
    have h1 : 0.137 * Real.log U + 0.443 ≤ 5 := by linarith
    have h2 : U ≤ U * Real.log U * Real.log (U / (2 * π)) := by
      have h3 : 1 ≤ Real.log U * Real.log (U / (2 * π)) := by nlinarith
      nlinarith
    have h4 : 0 ≤ 0.137 * Real.log U + 0.443 := by linarith
    nlinarith
  have hloglog : Real.log (Real.log U) ≤ 28 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Real.log U)
    linarith
  have hloglog0 : 0 ≤ Real.log (Real.log U) := Real.log_nonneg hlogU1
  have hR : Task259.countRemainder U ≤ 18 := by
    unfold Task259.countRemainder
    nlinarith
  have hinvpi : 1 / (2 * π) ≤ 15916 / 100000 := by
    rw [div_le_div_iff₀ h2pi (by norm_num)]
    have := Real.pi_gt_d4
    nlinarith
  have hmR : (60 : ℝ) ≤ m := by exact_mod_cast hm60
  have hm65R : (m : ℝ) ≤ 65 := by exact_mod_cast hm65
  have hprod : ((m : ℝ) - 60) * ((m : ℝ) - 65) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hfac : (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2) ≤ 1888 / 3600 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hP0 : (0 : ℝ) < U ^ m := by positivity
  have hHU : 3000000000000 ^ m * (93 / 100) ≤ U ^ m := by
    have h1 : ((3000000000000 : ℝ) / U) ^ m ≤ ((3000000000000 : ℝ) / U) ^ 65 :=
      pow_le_pow_right₀ (by rw [le_div_iff₀ hU0]; linarith) hm65
    have h2 : ((3000000000000 : ℝ) / U) ^ 65 ≤
        ((3000000000000 : ℝ) / (3000000000000 - 1)) ^ 65 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [div_le_div_iff₀ hU0 (by norm_num)]
      linarith
    have h3 : ((3000000000000 : ℝ) / (3000000000000 - 1)) ^ 65 ≤ 101 / 100 := by
      norm_num
    have h4 : ((3000000000000 : ℝ) / U) ^ m = 3000000000000 ^ m / U ^ m := div_pow ..
    rw [h4, div_le_iff₀ hP0] at h1
    have h5 : (3000000000000 : ℝ) ^ m ≤ (101 / 100) * U ^ m := by
      have h6 : ((3000000000000 : ℝ) / U) ^ 65 * U ^ m ≤ (101 / 100) * U ^ m :=
        mul_le_mul_of_nonneg_right (h2.trans h3) hP0.le
      linarith
    nlinarith
  have hA : (1 / (2 * π) + Task259.countQ U) *
      ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m))
      ≤ (15916 / 100000 + 5 / U) * (1888 / 3600) / U ^ m := by
    rw [show (1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2 * U ^ m) =
      ((1 + (m : ℝ) * Real.log (U / (2 * π))) / ((m : ℝ) ^ 2)) / U ^ m by field_simp]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hP0.le
    apply mul_le_mul (by linarith) hfac _ (by positivity)
    apply div_nonneg _ (by positivity)
    nlinarith
  have hB : 2 * Task259.countRemainder U * (1 / U ^ (m + 1)) ≤ 36 / U / U ^ m := by
    rw [pow_succ]
    rw [show 2 * Task259.countRemainder U * (1 / (U ^ m * U)) = 2 * Task259.countRemainder U / U / U ^ m by
      field_simp]
    apply div_le_div_of_nonneg_right _ hP0.le
    apply div_le_div_of_nonneg_right _ hU0.le
    linarith
  have hsmall : (15916 / 100000 + 5 / U) * (1888 / 3600) + 36 / U ≤ 93 / 200 := by
    have h1 : 5 / U ≤ 5 / (3000000000000 - 1 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hUlo
    have h2 : 36 / U ≤ 36 / (3000000000000 - 1 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hUlo
    norm_num at h1 h2 ⊢
    linarith
  have hfin : (15916 / 100000 + 5 / U) * (1888 / 3600) / U ^ m + 36 / U / U ^ m ≤
      1 / (2 * 3000000000000 ^ m) := by
    have hHm : (0 : ℝ) < 3000000000000 ^ m := by positivity
    have hsum : (15916 / 100000 + 5 / U) * (1888 / 3600) / U ^ m + 36 / U / U ^ m =
        ((15916 / 100000 + 5 / U) * (1888 / 3600) + 36 / U) / U ^ m := by field_simp
    rw [hsum, div_le_div_iff₀ hP0 (by positivity)]
    nlinarith
  linarith

/-- LEAF: page 7 display 2.47 at the verified height H = 3e12 of Platt and Trudgian 2021, for
both signs of the ordinate, from the Riemann von Mangoldt count with Rosser's error, input b of
Theorem 2.4 on page 6, for the parameter m of rows 58, 59, 60 and 150 of Table 2 on page 13,
where m is 61 or 64. Twice S3 at 3e12 is about 0.14 / 3e12^m by uncertified mpmath, below the
stated 1 / 3e12^m. Class HARD. -/
theorem endpoint_top_power_tail_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / (3000000000000 : ℝ) ^ r.m := by
  obtain ⟨hm60, hm65⟩ := row_m_bounds_top_S10 r hr hhigh
  have hm0 : 0 < r.m := by omega
  have hwin : ∀ V : ℝ, (3000000000000 : ℝ) ≤ V →
      Task259.positiveZeroSum (fun z : ℂ => if (3000000000000 : ℝ) ≤ z.im ∧
          z.im < V then 1 / z.im ^ (r.m + 1) else 0) ≤
        1 / (2 * 3000000000000 ^ r.m) := by
    intro V hV
    exact power_window_generic_S1k (m := r.m) hm0 (Or.inr rfl) hV
      (window_numeric_top_S10 hm60 hm65 (by norm_num) (le_refl _) (by norm_num))
  have hone : ∀ t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      ∑ ρ ∈ t.filter (fun ρ => (3000000000000 : ℝ) < ρ.1.im),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
        1 / (2 * 3000000000000 ^ r.m) := by
    intro t
    exact power_tail_pos_generic_S1k (Or.inr rfl) hwin t
  have h := power_tail_both_generic_S1k (m := r.m) (C := 1 / (2 * 3000000000000 ^ r.m))
    (Or.inr rfl) hone s
  have e : 2 * (1 / (2 * 3000000000000 ^ r.m)) = 1 / (3000000000000 : ℝ) ^ r.m := by
    have : ((3000000000000 : ℝ) ^ r.m) ≠ 0 := by positivity
    field_simp
  rw [e] at h
  exact h

/-- LEAF: page 9 display 2.60 with sigma = 1 at H = 3e12, the numeric size of the top range for
rows 58, 59, 60 and 150 of Table 2 on page 13: F_{m,m,delta} of display 2.24 times
(e^u + 1) / ((e^u - 1) delta^m) times 3e12^-m is at most 1e-5. Uncertified mpmath: F is about
1.86e120 on rows 58 to 60 and 2.97e127 on row 150, delta times 3e12 is about 13800, and the
product is about 1e-123 and 1e-129. Class MEDIUM. -/
theorem endpoint_top_numeric_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) / ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (3000000000000 : ℝ) ^ r.m) ≤ 1 / 100000 := by
  exact endpoint_top_numeric_S10_helper hr hhigh

/-- Assembly: the exact statement of endpoint_top_height_zero_tail_high_S10 from the proved
pointwise bound and the two leaves. -/
theorem endpoint_top_height_zero_tail_high_split_S10 {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hδ1 : (r.deltaQ : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.1
    have h2 : ((0.0001 : ℚ) : ℝ) ≤ 1 := by norm_num
    linarith
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  have hu1 : (r.uQ : ℝ) ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.2
    have h2 : ((0.0001 : ℚ) : ℝ) ≤ 1 := by norm_num
    linarith
  have hX : 1 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    have hne : r.logIndex ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    have hexpu : Real.exp (r.uQ : ℝ) ≤ 3 := by
      have := Real.exp_le_exp.mpr hu1
      have h3 := Real.exp_one_lt_d9
      linarith
    have hden : 0 < Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ)) := by positivity
    have hthr : (59 : ℝ) ≤ Real.exp (r.logIndex : ℝ) := by
      have h1 := Real.add_one_le_exp (r.logIndex : ℝ)
      have h2 : (58 : ℝ) ≤ r.logIndex := by exact_mod_cast hhigh
      linarith
    rw [le_div_iff₀ hden]
    nlinarith
  have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hC : 0 ≤ higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) :=
    div_nonneg (mul_nonneg (higherFactor_nonneg_S10 r.m hδ.le) (by positivity))
      (mul_pos he (pow_pos hδ _)).le
  calc ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
      ≤ ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
          higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
            ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) := by
        refine Finset.sum_le_sum (fun ρ hρ => ?_)
        have hρ' := (Finset.mem_filter.mp hρ).2
        exact zeroSummand_le_top_S10 r.m hδ hu hX ρ (by linarith)
    _ = higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
          ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
          ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (3000000000000 : ℝ) ^ r.m) :=
        mul_le_mul_of_nonneg_left (endpoint_top_power_tail_S10 hr hhigh s) hC
    _ ≤ 1 / 100000 := endpoint_top_numeric_S10 hr hhigh

#print axioms zeroSummand_le_top_S10
#print axioms endpoint_top_power_tail_S10
#print axioms endpoint_top_height_zero_tail_high_split_S10

end LeanLab.KadiriLumley2014.Task92
