/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 5 display 2.21, page 6 display 2.41,
page 9 Lemma 2.6 displays 2.56 to 2.58 and Table 2 on page 13. SPLIT of the HARD leaf
envelope_sigma2_low_S1k of SPLIT_envelope_low_pieces.lean, ROUTE BURST S3 burst-20261207, unit
S3-01. The leaf bounds Sigma2, the zeros with T1 < |gamma| <= H = 3.061e10, by
B2 X^(-1/2) on the sixteen rows of log index at most 57.
The analytic part of display 2.58 is proved here: on the critical line display 2.21 at
sigma = 1/2 gives |G(rho)| <= F / ((e^(u/2) - 1) delta^m gamma^(m+1)), and the zeros of
ordinate in (T1, H] carry at most S2 of display 2.41 by the Rosser count through
Task399.power_interval_S1k. The proof of sigma2_smoothing_sum_le_lowEnv is repeated with its
hypothesis VerifiedHeight 30610000000 replaced by the cited leaf verified_height_three_e12_S10
already on the chain, so no new cited input enters. What stays open is the value of F, the
normalized weighted L1 mass higherFactor m delta of display 2.21, which the in-tree
Cauchy-Schwarz bound lambdaHigher overstates by the factor about 1/0.860, and the
arithmetic of display 2.58 at the row data.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_low_pieces

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open scoped ComplexConjugate
open Task64 Task259

/-- Upper values for F = higherFactor m delta, the normalized weighted L1 mass of the m-th
derivative of the weight in page 5 display 2.21, used in B2 of page 9 display 2.58, at the m and
delta of the sixteen rows of log index at most 57 of Table 2 on page 13. Data only: mpmath
quadrature between the interior roots of the m-th derivative, rounded up; rows 0 to 52 at 150
digits from the expanded polynomial, rows 53 to 57 at 40 digits from the shifted Legendre form of
the Rodrigues identity. -/
noncomputable def envelopeFLowS3 : ℕ → ℝ
  | 0 => 86235.4157817 | 43 => 86235.4151841 | 44 => 2062644.0897507
  | 45 => 57611888.1223261 | 46 => 1840130367.9381 | 47 => 66147205743.9286
  | 48 => 116166861825001 | 49 => 9716627845082823 * 10 ^ 5
  | 50 => 18477138264631862 * 10 ^ 14 | 51 => 15150560372225919 * 10 ^ 30
  | 52 => 42464906511134575 * 10 ^ 53 | 53 => 67709761179284917 * 10 ^ 73
  | 54 => 51558825223724400 * 10 ^ 87 | 55 => 25406220827315102 * 10 ^ 92
  | 56 => 31712366314170182 * 10 ^ 99 | 57 => 31712366312267440 * 10 ^ 99
  | _ => 0

/-- Display 2.58 analytic part, the proof of sigma2_smoothing_sum_le_lowEnv repeated with the
verified height taken from verified_height_three_e12_S10. CONDITIONAL ON that cited leaf and
the Rosser count hypothesis. -/
theorem sigma2_smoothing_sum_le_S3 {m : ℕ} {δ u X T : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hT : 1132491 ≤ T) (hTH : T ≤ 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => T < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand m δ u X ρ ≤
      2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) * zeroS2 m T *
        X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) * X ^ (-(1 / 2) : ℝ)
  have he : 0 < Real.exp (u / 2) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hc : 0 ≤ c := by
    dsimp [c]
    exact mul_nonneg (div_nonneg (higherFactor_nonneg_S10 m hδ.le) (by positivity)) (by positivity)
  have hcount (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ T < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 30610000000) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * zeroS2 m T := by
    let g : ℂ → ℝ := fun z => if T < z.im ∧ z.im ≤ 30610000000 then 1 / z.im ^ (m + 1) else 0
    let F := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := summable_bounded_positive_zero_family 30610000000 g (by
      intro ρ hρ
      simp [g, not_le_of_gt hρ])
    have hsum : ∑ ρ ∈ w, F ρ ≤ zeroS2 m T :=
      (hF.sum_le_tsum w (fun ρ _ => by
        by_cases hp : 0 < (ρ : ℂ).im
        · dsimp [F, g]
          split_ifs <;> positivity
        · simp [F, hp])).trans (Task399.power_interval_S1k hm hT hTH hCount)
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hpos, hlo, hhi⟩ := hw ρ hρ
        have hre : (ρ : ℂ).re = 1 / 2 := verified_height_three_e12_S10 ρ (by
          rw [abs_of_pos hpos]
          linarith)
        have hG := smoothingG_norm_higher_im m hδ hu ρ.2.2.1 ρ.2.2.2.le hpos
        rw [hre, show u * (1 / 2) = u / 2 by ring] at hG
        have hprod : Real.exp u - 1 = (Real.exp (u / 2) - 1) * (Real.exp (u / 2) + 1) := by
          have hsq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
            rw [← Real.exp_add, show u / 2 + u / 2 = u by ring]
          nlinarith only [hsq]
        have hG' : ‖smoothingG m δ u ρ‖ ≤ higherFactor m δ /
            ((Real.exp (u / 2) - 1) * δ ^ m) * (1 / ρ.1.im ^ (m + 1)) := by
          refine hG.trans_eq ?_
          rw [hprod]
          field_simp [he.ne', hδ.ne', hpos.ne']
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, F, g, hpos, hlo, hhi, hre, true_and, ite_true, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) *
                (1 / ρ.1.im ^ (m + 1))) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ c * zeroS2 m T := mul_le_mul_of_nonneg_left hsum hc
  calc
    _ ≤ 2 * (c * zeroS2 m T) := sum_abs_ordinate_le_lowEnv (fun y => T < y ∧ y ≤ 30610000000) s _
      (zeroSummand_conj_lowEnv hδ.le) hcount
    _ = _ := by dsimp only [c]; ring

/-! ### Numeric machinery for the Sigma2 budget leaf

Nothing here changes a statement: these are private helpers for the proof of
`envelope_B2_numeric_low_S3`. They bound `log (2 * pi)`, `exp (-1/2)`, `1 / (2 * pi)`
and the row logarithms by explicit rationals, then combine the closed form `zeroS2`
of display 2.41 with the endpoint factor `X ^ (-1/2)`. -/

private theorem log_two_pi_bounds :
    (1.8378770 : ℝ) ≤ Real.log (2 * π) ∧ Real.log (2 * π) ≤ (1.8378771 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have h3 := Real.log_three_gt_d9
  have h3' := Real.log_three_lt_d9
  have hpi_lo : (3.1415926 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi_hi : π < (3.1415927 : ℝ) := by linarith [Real.pi_lt_d20]
  have hpi : (0:ℝ) < π := Real.pi_pos
  have hsplit : Real.log (2 * π) = Real.log 2 + Real.log 3 + Real.log (π / 3) := by
    have h1 : (2:ℝ) * π = 2 * 3 * (π / 3) := by ring
    rw [h1, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hx1 : |1 - (3.1415927:ℝ)/3| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hx2 : |1 - (3.1415926:ℝ)/3| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs1 := Real.abs_log_sub_add_sum_range_le hx1 16
  have hs2 := Real.abs_log_sub_add_sum_range_le hx2 16
  have heps1 : |1 - (3.1415927:ℝ)/3| ^ (16 + 1) / (1 - |1 - (3.1415927:ℝ)/3|) ≤
      (1/1000000000 : ℝ) := by norm_num
  have heps2 : |1 - (3.1415926:ℝ)/3| ^ (16 + 1) / (1 - |1 - (3.1415926:ℝ)/3|) ≤
      (1/1000000000 : ℝ) := by norm_num
  have hup : Real.log (π / 3) ≤ -(∑ i ∈ range 16, (1 - (3.1415927:ℝ)/3) ^ (i + 1) / (↑i + 1)) +
      (1/1000000000 : ℝ) := by
    have hmono : Real.log (π/3) ≤ Real.log ((3.1415927:ℝ)/3) := by
      apply Real.log_le_log (by positivity)
      nlinarith [hpi_hi]
    have harg : (1:ℝ) - (1 - (3.1415927:ℝ)/3) = (3.1415927:ℝ)/3 := by ring
    have hb := (abs_le.1 hs1).2
    rw [harg] at hb
    linarith [hmono, hb, heps1]
  have hlo : -(∑ i ∈ range 16, (1 - (3.1415926:ℝ)/3) ^ (i + 1) / (↑i + 1)) - (1/1000000000 : ℝ) ≤
      Real.log (π / 3) := by
    have hmono : Real.log ((3.1415926:ℝ)/3) ≤ Real.log (π/3) := by
      apply Real.log_le_log (by positivity)
      nlinarith [hpi_lo]
    have harg : (1:ℝ) - (1 - (3.1415926:ℝ)/3) = (3.1415926:ℝ)/3 := by ring
    have hb := (abs_le.1 hs2).1
    rw [harg] at hb
    linarith [hmono, hb, heps2]
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 16, (1 - (3.1415926:ℝ)/3) ^ (i + 1) / (↑i + 1)) ≤ (-0.0461175 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith
  · rw [hsplit]
    have hsum : (-0.0461177 : ℝ) ≤ (∑ i ∈ range 16, (1 - (3.1415927:ℝ)/3) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith

private theorem exp_neg_half_upper : Real.exp (-(1/2)) ≤ (0.606530660 : ℝ) := by
  have h1 : Real.exp (-1) ≤ (0.3678794413 : ℝ) := by
    rw [show (-1:ℝ) = -(1:ℝ) by norm_num, Real.exp_neg]
    have h2 : (Real.exp 1)⁻¹ ≤ ((2.7182818283:ℝ))⁻¹ := by
      rw [inv_le_inv₀ (Real.exp_pos 1) (by norm_num)]
      exact Real.exp_one_gt_d9.le
    have h3 : ((2.7182818283:ℝ))⁻¹ ≤ (0.3678794413 : ℝ) := by norm_num
    exact h2.trans h3
  have hsq : Real.exp (-(1/2)) ^ 2 = Real.exp (-1) := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : (0:ℝ) < Real.exp (-(1/2)) := Real.exp_pos _
  have h2 : Real.exp (-(1/2)) ^ 2 ≤ (0.606530660 : ℝ)^2 := by
    rw [hsq]; nlinarith
  nlinarith

private theorem inv_two_pi_le : 1 / (2 * π) ≤ (0.1591549431 : ℝ) := by
  have hpi_lo : (3.14159265358979 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have hpi : (0:ℝ) < π := Real.pi_pos
  rw [div_le_iff₀ (by positivity)]
  have h1 : (0:ℝ) < 0.1591549431 := by norm_num
  have := mul_lt_mul_of_pos_left hpi_lo h1
  nlinarith [this]

private theorem countQ_le {T lTl lTh LTl : ℝ} (hT : 0 < T) (hlT : 0 < lTl) (hLT : 0 < LTl)
    (h1 : lTl ≤ Real.log T) (h2 : Real.log T ≤ lTh) (h3 : LTl ≤ Real.log (T / (2 * π))) :
    countQ T ≤ (0.137 * lTh + 0.443) / (T * lTl * LTl) := by
  have hlogT : 0 < Real.log T := lt_of_lt_of_le hlT h1
  have hlogTL : 0 < Real.log (T / (2 * π)) := lt_of_lt_of_le hLT h3
  have hden2 : 0 < T * lTl * LTl := by positivity
  have hden3 : T * lTl * LTl ≤ T * Real.log T * Real.log (T / (2 * π)) := by
    have hA : T * lTl ≤ T * Real.log T := mul_le_mul_of_nonneg_left h1 hT.le
    exact mul_le_mul hA h3 hLT.le (by positivity)
  unfold countQ
  have hnum : 0.137 * Real.log T + 0.443 ≤ 0.137 * lTh + 0.443 := by linarith
  have hpos : 0 ≤ 0.137 * lTh + 0.443 := by linarith
  have hstep1 : (0.137 * Real.log T + 0.443) / (T * Real.log T * Real.log (T / (2 * π)))
      ≤ (0.137 * lTh + 0.443) / (T * Real.log T * Real.log (T / (2 * π))) := by
    gcongr
  have hstep2 : (0.137 * lTh + 0.443) / (T * Real.log T * Real.log (T / (2 * π)))
      ≤ (0.137 * lTh + 0.443) / (T * lTl * LTl) := by
    gcongr
  exact hstep1.trans hstep2

private theorem countRem_le {T lTh : ℝ} (hT : 1 < T) (h2 : Real.log T ≤ lTh) :
    countRemainder T ≤ 0.137 * lTh + 0.443 * (lTh - 1) + 1.588 := by
  have hlog1 : 0 < Real.log T := Real.log_pos hT
  have h := Real.log_le_sub_one_of_pos (x := Real.log T) hlog1
  unfold countRemainder
  linarith

private theorem zeroS2_le {m : ℕ} {T C qT R LTh : ℝ} (hm : 1 ≤ m) (hT : 0 < T)
    (hlogT : 0 < Real.log T) (hlogTL : 0 < Real.log (T / (2 * π)))
    (hC : 1 / (2 * π) ≤ C) (hq : countQ T ≤ qT) (hR : countRemainder T ≤ R)
    (hLTh : Real.log (T / (2 * π)) ≤ LTh) (hLTh0 : 0 ≤ LTh) :
    zeroS2 m T ≤ (C + qT) * ((1 + (m : ℝ) * LTh) / ((m : ℝ) ^ 2 * T ^ m)) + 2 * R / T ^ (m + 1) := by
  have hm1 : (1:ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm0 : (0:ℝ) < (m : ℝ) := by linarith
  have hq0 : 0 ≤ countQ T := by
    unfold countQ
    apply div_nonneg
    · have : 0 ≤ 0.137 * Real.log T := by linarith
      linarith
    · positivity
  have hA0 : 0 ≤ 1 / (2 * π) + countQ T := by
    have : 0 < 1 / (2 * π) := by positivity
    linarith
  have hA : 1 / (2 * π) + countQ T ≤ C + qT := by linarith
  have hH : 0 < Real.log (30610000000 / (2 * π)) := by
    apply Real.log_pos
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hB2 : 0 ≤ (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) /
      ((m : ℝ) ^ 2 * 30610000000 ^ m) := by
    apply div_nonneg
    · have : 0 ≤ (m:ℝ) * Real.log (30610000000 / (2 * π)) := by positivity
      linarith
    · positivity
  have hB1 : (1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) ≤
      (1 + (m : ℝ) * LTh) / ((m : ℝ) ^ 2 * T ^ m) := by
    gcongr
  have hB10 : 0 ≤ (1 + (m : ℝ) * LTh) / ((m : ℝ) ^ 2 * T ^ m) := by
    apply div_nonneg
    · nlinarith [hLTh0, hm0]
    · positivity
  have hstep1 : (1 / (2 * π) + countQ T) *
      ((1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) -
        (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) / ((m : ℝ) ^ 2 * 30610000000 ^ m)) ≤
      (1 / (2 * π) + countQ T) * ((1 + (m : ℝ) * LTh) / ((m : ℝ) ^ 2 * T ^ m)) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    linarith
  have hstep2 : (1 / (2 * π) + countQ T) * ((1 + (m : ℝ) * LTh) / ((m : ℝ) ^ 2 * T ^ m)) ≤
      (C + qT) * ((1 + (m : ℝ) * LTh) / ((m : ℝ) ^ 2 * T ^ m)) := by
    apply mul_le_mul_of_nonneg_right hA hB10
  have hstep3 : 2 * countRemainder T / T ^ (m + 1) ≤ 2 * R / T ^ (m + 1) := by
    gcongr
  unfold zeroS2
  linarith

private theorem rpow_neg_half_le {X s : ℝ} (hs : 0 < s) (hsX : s ^ 2 ≤ X) :
    X ^ (-(1/2) : ℝ) ≤ 1 / s := by
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hsX
  rw [Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow]
  simp only [one_div]
  rw [inv_le_inv₀ (Real.sqrt_pos.2 hX) hs]
  exact Real.le_sqrt_of_sq_le hsX

private theorem exp_half_le {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp (u / 2) ≤ 1 + u := by
  have h2 : Real.exp (u / 2) ≤ 1 / (1 - u / 2) :=
    Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)
  have h3 : 1 / (1 - u / 2) ≤ 1 + u := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  exact h2.trans h3

private theorem exp_self_le_sq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : Real.exp u ≤ (1 + u) ^ 2 := by
  have h := exp_half_le h0 h1
  have hsq : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  rw [hsq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h 2

private theorem inv_sqrt_exp_le {li : ℕ} :
    1 / Real.sqrt (Real.exp (li : ℝ)) ≤ (0.606530660 : ℝ) ^ li := by
  have hθ : (0:ℝ) < Real.exp (li : ℝ) := Real.exp_pos _
  have h1 : Real.sqrt (Real.exp (li : ℝ)) = Real.exp ((li : ℝ) / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq hθ.le (Real.exp_pos _).le]
    rw [sq, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [h1]
  simp only [one_div]
  rw [← Real.exp_neg, show -((li:ℝ)/2) = (li:ℝ) * (-(1/2)) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_upper li

private theorem rpow_endpoint_le {θ u δ : ℝ} (hθ : 0 < θ) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hδ : 0 ≤ δ) :
    (θ / (Real.exp u * (1 + δ))) ^ (-(1/2) : ℝ) ≤ (1 + u) * (1 + δ) * (1 / Real.sqrt θ) := by
  have hexp : Real.exp u ≤ (1 + u) ^ 2 := exp_self_le_sq hu hu1
  have hδ1 : (0:ℝ) < 1 + δ := by linarith
  have hsX : (Real.sqrt θ / ((1 + u) * (1 + δ))) ^ 2 ≤ θ / (Real.exp u * (1 + δ)) := by
    rw [div_pow, Real.sq_sqrt hθ.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmain : Real.exp u * (1 + δ) ≤ (1 + u) ^ 2 * (1 + δ) ^ 2 := by
      have h1 : Real.exp u * (1 + δ) ≤ (1 + u) ^ 2 * (1 + δ) :=
        mul_le_mul_of_nonneg_right hexp hδ1.le
      have h2 : (1 + u) ^ 2 * (1 + δ) ≤ (1 + u) ^ 2 * (1 + δ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      linarith
    nlinarith [hmain, hθ]
  have h := rpow_neg_half_le (show 0 < Real.sqrt θ / ((1 + u) * (1 + δ)) by positivity) hsX
  have h2 : 1 / (Real.sqrt θ / ((1 + u) * (1 + δ))) = (1 + u) * (1 + δ) * (1 / Real.sqrt θ) := by
    field_simp
  rwa [h2] at h

/-- `log` of the height of Table 2 row 0. -/
private theorem log_height_0 :
    (19.423221 : ℝ) ≤ Real.log 272519712 ∧ Real.log 272519712 ≤ (19.423222 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (272519712:ℝ) / 2^28 := by norm_num
  have hsplit : Real.log (272519712:ℝ) = 28 * Real.log 2 + Real.log ((272519712:ℝ) / 2^28) := by
    have h1 : (272519712:ℝ) = 2^28 * ((272519712:ℝ) / 2^28) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (272519712:ℝ)/2^28| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (272519712:ℝ)/2^28| ^ (20 + 1) / (1 - |1 - (272519712:ℝ)/2^28|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (272519712:ℝ)/2^28) = (272519712:ℝ)/2^28 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (272519712:ℝ)/2^28) ^ (i + 1) / (↑i + 1)) ≤ (-0.01510045 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.01510046 : ℝ) ≤ (∑ i ∈ range 20, (1 - (272519712:ℝ)/2^28) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 43. -/
private theorem log_height_43 :
    (19.489922 : ℝ) ≤ Real.log 291316980 ∧ Real.log 291316980 ≤ (19.489923 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (291316980:ℝ) / 2^28 := by norm_num
  have hsplit : Real.log (291316980:ℝ) = 28 * Real.log 2 + Real.log ((291316980:ℝ) / 2^28) := by
    have h1 : (291316980:ℝ) = 2^28 * ((291316980:ℝ) / 2^28) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (291316980:ℝ)/2^28| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (291316980:ℝ)/2^28| ^ (20 + 1) / (1 - |1 - (291316980:ℝ)/2^28|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (291316980:ℝ)/2^28) = (291316980:ℝ)/2^28 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (291316980:ℝ)/2^28) ^ (i + 1) / (↑i + 1)) ≤ (-0.08180145 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.08180146 : ℝ) ≤ (∑ i ∈ range 20, (1 - (291316980:ℝ)/2^28) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 44. -/
private theorem log_height_44 :
    (20.00687 : ℝ) ≤ Real.log 488509984 ∧ Real.log 488509984 ≤ (20.006871 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (488509984:ℝ) / 2^29 := by norm_num
  have hsplit : Real.log (488509984:ℝ) = 29 * Real.log 2 + Real.log ((488509984:ℝ) / 2^29) := by
    have h1 : (488509984:ℝ) = 2^29 * ((488509984:ℝ) / 2^29) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (488509984:ℝ)/2^29| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (488509984:ℝ)/2^29| ^ (20 + 1) / (1 - |1 - (488509984:ℝ)/2^29|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (488509984:ℝ)/2^29) = (488509984:ℝ)/2^29 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (488509984:ℝ)/2^29) ^ (i + 1) / (↑i + 1)) ≤ (0.09439777 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.09439776 : ℝ) ≤ (∑ i ∈ range 20, (1 - (488509984:ℝ)/2^29) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 45. -/
private theorem log_height_45 :
    (20.496865 : ℝ) ≤ Real.log 797398875 ∧ Real.log 797398875 ≤ (20.496866 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (797398875:ℝ) / 2^30 := by norm_num
  have hsplit : Real.log (797398875:ℝ) = 30 * Real.log 2 + Real.log ((797398875:ℝ) / 2^30) := by
    have h1 : (797398875:ℝ) = 2^30 * ((797398875:ℝ) / 2^30) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (797398875:ℝ)/2^30| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (797398875:ℝ)/2^30| ^ (20 + 1) / (1 - |1 - (797398875:ℝ)/2^30|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (797398875:ℝ)/2^30) = (797398875:ℝ)/2^30 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (797398875:ℝ)/2^30) ^ (i + 1) / (↑i + 1)) ≤ (0.29754984 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.29754983 : ℝ) ≤ (∑ i ∈ range 20, (1 - (797398875:ℝ)/2^30) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 46. -/
private theorem log_height_46 :
    (20.973339 : ℝ) ≤ Real.log 1284120197 ∧ Real.log 1284120197 ≤ (20.97334 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (1284120197:ℝ) / 2^30 := by norm_num
  have hsplit : Real.log (1284120197:ℝ) = 30 * Real.log 2 + Real.log ((1284120197:ℝ) / 2^30) := by
    have h1 : (1284120197:ℝ) = 2^30 * ((1284120197:ℝ) / 2^30) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (1284120197:ℝ)/2^30| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (1284120197:ℝ)/2^30| ^ (20 + 1) / (1 - |1 - (1284120197:ℝ)/2^30|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (1284120197:ℝ)/2^30) = (1284120197:ℝ)/2^30 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (1284120197:ℝ)/2^30) ^ (i + 1) / (↑i + 1)) ≤ (-0.17892423 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.17892424 : ℝ) ≤ (∑ i ∈ range 20, (1 - (1284120197:ℝ)/2^30) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 47. -/
private theorem log_height_47 :
    (21.414425 : ℝ) ≤ Real.log 1996029891 ∧ Real.log 1996029891 ≤ (21.414427 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (1996029891:ℝ) / 2^31 := by norm_num
  have hsplit : Real.log (1996029891:ℝ) = 31 * Real.log 2 + Real.log ((1996029891:ℝ) / 2^31) := by
    have h1 : (1996029891:ℝ) = 2^31 * ((1996029891:ℝ) / 2^31) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (1996029891:ℝ)/2^31| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (1996029891:ℝ)/2^31| ^ (20 + 1) / (1 - |1 - (1996029891:ℝ)/2^31|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (1996029891:ℝ)/2^31) = (1996029891:ℝ)/2^31 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (1996029891:ℝ)/2^31) ^ (i + 1) / (↑i + 1)) ≤ (0.07313661 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.0731366 : ℝ) ≤ (∑ i ∈ range 20, (1 - (1996029891:ℝ)/2^31) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 48. -/
private theorem log_height_48 :
    (21.88793 : ℝ) ≤ Real.log 3204848430 ∧ Real.log 3204848430 ≤ (21.887931 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (3204848430:ℝ) / 2^32 := by norm_num
  have hsplit : Real.log (3204848430:ℝ) = 32 * Real.log 2 + Real.log ((3204848430:ℝ) / 2^32) := by
    have h1 : (3204848430:ℝ) = 2^32 * ((3204848430:ℝ) / 2^32) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (3204848430:ℝ)/2^32| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (3204848430:ℝ)/2^32| ^ (20 + 1) / (1 - |1 - (3204848430:ℝ)/2^32|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (3204848430:ℝ)/2^32) = (3204848430:ℝ)/2^32 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (3204848430:ℝ)/2^32) ^ (i + 1) / (↑i + 1)) ≤ (0.29277915 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.29277914 : ℝ) ≤ (∑ i ∈ range 20, (1 - (3204848430:ℝ)/2^32) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 49. -/
private theorem log_height_49 :
    (22.412461 : ℝ) ≤ Real.log 5415123831 ∧ Real.log 5415123831 ≤ (22.412462 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (5415123831:ℝ) / 2^33 := by norm_num
  have hsplit : Real.log (5415123831:ℝ) = 33 * Real.log 2 + Real.log ((5415123831:ℝ) / 2^33) := by
    have h1 : (5415123831:ℝ) = 2^33 * ((5415123831:ℝ) / 2^33) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (5415123831:ℝ)/2^33| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (5415123831:ℝ)/2^33| ^ (20 + 1) / (1 - |1 - (5415123831:ℝ)/2^33|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (5415123831:ℝ)/2^33) = (5415123831:ℝ)/2^33 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (5415123831:ℝ)/2^33) ^ (i + 1) / (↑i + 1)) ≤ (0.46139538 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.46139537 : ℝ) ≤ (∑ i ∈ range 20, (1 - (5415123831:ℝ)/2^33) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 50. -/
private theorem log_height_50 :
    (22.859417 : ℝ) ≤ Real.log 8466793105 ∧ Real.log 8466793105 ≤ (22.859418 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (8466793105:ℝ) / 2^33 := by norm_num
  have hsplit : Real.log (8466793105:ℝ) = 33 * Real.log 2 + Real.log ((8466793105:ℝ) / 2^33) := by
    have h1 : (8466793105:ℝ) = 2^33 * ((8466793105:ℝ) / 2^33) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (8466793105:ℝ)/2^33| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (8466793105:ℝ)/2^33| ^ (20 + 1) / (1 - |1 - (8466793105:ℝ)/2^33|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (8466793105:ℝ)/2^33) = (8466793105:ℝ)/2^33 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (8466793105:ℝ)/2^33) ^ (i + 1) / (↑i + 1)) ≤ (0.01443931 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.0144393 : ℝ) ≤ (∑ i ∈ range 20, (1 - (8466793105:ℝ)/2^33) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 51. -/
private theorem log_height_51 :
    (23.240919 : ℝ) ≤ Real.log 12399463961 ∧ Real.log 12399463961 ≤ (23.24092 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (12399463961:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (12399463961:ℝ) = 34 * Real.log 2 + Real.log ((12399463961:ℝ) / 2^34) := by
    have h1 : (12399463961:ℝ) = 2^34 * ((12399463961:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (12399463961:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (12399463961:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (12399463961:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (12399463961:ℝ)/2^34) = (12399463961:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (12399463961:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (0.32608506 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.32608505 : ℝ) ≤ (∑ i ∈ range 20, (1 - (12399463961:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 52. -/
private theorem log_height_52 :
    (23.504504 : ℝ) ≤ Real.log 16139006408 ∧ Real.log 16139006408 ≤ (23.504505 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (16139006408:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (16139006408:ℝ) = 34 * Real.log 2 + Real.log ((16139006408:ℝ) / 2^34) := by
    have h1 : (16139006408:ℝ) = 2^34 * ((16139006408:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (16139006408:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (16139006408:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (16139006408:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (16139006408:ℝ)/2^34) = (16139006408:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (16139006408:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (0.06249921 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (0.0624992 : ℝ) ≤ (∑ i ∈ range 20, (1 - (16139006408:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 53. -/
private theorem log_height_53 :
    (23.629639 : ℝ) ≤ Real.log 18290358817 ∧ Real.log 18290358817 ≤ (23.62964 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (18290358817:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (18290358817:ℝ) = 34 * Real.log 2 + Real.log ((18290358817:ℝ) / 2^34) := by
    have h1 : (18290358817:ℝ) = 2^34 * ((18290358817:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (18290358817:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (18290358817:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (18290358817:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (18290358817:ℝ)/2^34) = (18290358817:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (18290358817:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (-0.06263577 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.06263578 : ℝ) ≤ (∑ i ∈ range 20, (1 - (18290358817:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 54. -/
private theorem log_height_54 :
    (23.68916 : ℝ) ≤ Real.log 19412056863 ∧ Real.log 19412056863 ≤ (23.689161 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (19412056863:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (19412056863:ℝ) = 34 * Real.log 2 + Real.log ((19412056863:ℝ) / 2^34) := by
    have h1 : (19412056863:ℝ) = 2^34 * ((19412056863:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (19412056863:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (19412056863:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (19412056863:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (19412056863:ℝ)/2^34) = (19412056863:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (19412056863:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (-0.12215605 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.12215606 : ℝ) ≤ (∑ i ∈ range 20, (1 - (19412056863:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 55. -/
private theorem log_height_55 :
    (23.706779 : ℝ) ≤ Real.log 19757119193 ∧ Real.log 19757119193 ≤ (23.70678 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (19757119193:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (19757119193:ℝ) = 34 * Real.log 2 + Real.log ((19757119193:ℝ) / 2^34) := by
    have h1 : (19757119193:ℝ) = 2^34 * ((19757119193:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (19757119193:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (19757119193:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (19757119193:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (19757119193:ℝ)/2^34) = (19757119193:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (19757119193:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (-0.13977558 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.13977559 : ℝ) ≤ (∑ i ∈ range 20, (1 - (19757119193:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 56. -/
private theorem log_height_56 :
    (23.729447 : ℝ) ≤ Real.log 20210075547 ∧ Real.log 20210075547 ≤ (23.729448 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (20210075547:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (20210075547:ℝ) = 34 * Real.log 2 + Real.log ((20210075547:ℝ) / 2^34) := by
    have h1 : (20210075547:ℝ) = 2^34 * ((20210075547:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (20210075547:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (20210075547:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (20210075547:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (20210075547:ℝ)/2^34) = (20210075547:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (20210075547:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (-0.16244296 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.16244297 : ℝ) ≤ (∑ i ∈ range 20, (1 - (20210075547:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- `log` of the height of Table 2 row 57. -/
private theorem log_height_57 :
    (23.72989 : ℝ) ≤ Real.log 20219045843 ∧ Real.log 20219045843 ≤ (23.729891 : ℝ) := by
  have h2 := Real.log_two_gt_d9
  have h2' := Real.log_two_lt_d9
  have hr : (0:ℝ) < (20219045843:ℝ) / 2^34 := by norm_num
  have hsplit : Real.log (20219045843:ℝ) = 34 * Real.log 2 + Real.log ((20219045843:ℝ) / 2^34) := by
    have h1 : (20219045843:ℝ) = 2^34 * ((20219045843:ℝ) / 2^34) := by norm_num
    rw [h1, Real.log_mul (by norm_num) (ne_of_gt hr), Real.log_pow]
    push_cast
    ring
  have hx : |1 - (20219045843:ℝ)/2^34| < 1 := by rw [abs_lt]; constructor <;> norm_num
  have hs := Real.abs_log_sub_add_sum_range_le hx 20
  have hb := abs_le.1 hs
  have heps : |1 - (20219045843:ℝ)/2^34| ^ (20 + 1) / (1 - |1 - (20219045843:ℝ)/2^34|) ≤
      (1/100000000 : ℝ) := by norm_num
  have harg : (1:ℝ) - (1 - (20219045843:ℝ)/2^34) = (20219045843:ℝ)/2^34 := by ring
  rw [harg] at hb
  constructor
  · rw [hsplit]
    have hsum : (∑ i ∈ range 20, (1 - (20219045843:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) ≤ (-0.16288672 : ℝ) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.1]
  · rw [hsplit]
    have hsum : (-0.16288673 : ℝ) ≤ (∑ i ∈ range 20, (1 - (20219045843:ℝ)/2^34) ^ (i + 1) / (↑i + 1)) := by
      norm_num [Finset.sum_range_succ]
    linarith [hb.2]

/-- Display 2.58 at Table 2 row 0: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_0 (r : PrintedRow)
    (hr : r = ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (35800 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (35800 / (5 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = ((4 * 10 ^ 18 : ℕ) : ℝ) := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 86235.4157817 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.154281 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_0
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((272519712:ℝ) / (2 * π)) = Real.log 272519712 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (17.585343 : ℝ) ≤ Real.log ((272519712:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((272519712:ℝ)/(2*π)) ≤ (17.585345 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (272519712:ℝ) ≤ (0.000000000034 : ℝ) := by
    have h := countQ_le (T := (272519712:ℝ)) (lTl := (19.423221:ℝ)) (lTh := (19.423222:ℝ))
      (LTl := (17.585343:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (272519712:ℝ) ≤ (12.410469 : ℝ) := by
    have h := countRem_le (T := (272519712:ℝ)) (lTh := (19.423222:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 5 (272519712:ℝ) ≤ ((0.1591549431 + 0.000000000034) * ((1 + (5:ℝ) * (17.585345:ℝ)) / ((5:ℝ)^2 * (272519712:ℝ)^5)) + 2 * (12.410469:ℝ) / (272519712:ℝ)^(5+1)) :=
    zeroS2_le (m := 5) (C := 0.1591549431) (qT := 0.000000000034) (R := 12.410469)
      (LTh := 17.585345) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 35800 / (5 * 10 ^ 12)) * (1 + 35800 / 10 ^ 12) * (1 / (2 * 10 ^ 9))) := by
    have h := rpow_endpoint_le (θ := ((4 * 10 ^ 18 : ℕ) : ℝ)) (u := (35800 / (5 * 10 ^ 12))) (δ := (35800 / 10 ^ 12)) (by positivity) (by norm_num)
      (by norm_num) (by norm_num)
    have hs : Real.sqrt ((4 * 10 ^ 18 : ℕ) : ℝ) = 2 * 10 ^ 9 := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
      push_cast
      norm_num
    rw [hs] at h
    simpa using h
  have hE1 : 2 * (86235.4157817:ℝ) / ((Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1) * (35800 / 10 ^ 12)^5) ≤ 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) := by
    have h1 : ((35800 / (5 * 10 ^ 12)) / 2) ≤ Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((35800 / (5 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((35800 / (5 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (35800 / 10 ^ 12) ^ 5 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (86235.4157817:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (35800 / 10 ^ 12) ^ 5 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000034) * ((1 + (5:ℝ) * (17.585345:ℝ)) / ((5:ℝ)^2 * (272519712:ℝ)^5)) + 2 * (12.410469:ℝ) / (272519712:ℝ)^(5+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 35800 / (5 * 10 ^ 12)) * (1 + 35800 / 10 ^ 12) * (1 / (2 * 10 ^ 9))) := by positivity
  have hX0 : (0:ℝ) ≤ (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000034) * ((1 + (5:ℝ) * (17.585345:ℝ)) / ((5:ℝ)^2 * (272519712:ℝ)^5)) + 2 * (12.410469:ℝ) / (272519712:ℝ)^(5+1)) * ((1 + 35800 / (5 * 10 ^ 12)) * (1 + 35800 / 10 ^ 12) * (1 / (2 * 10 ^ 9))) ≤ 0.154281 := by norm_num
  rcases le_or_gt 0 (zeroS2 5 (272519712:ℝ)) with hz0 | hz0
  · have s1 : 2 * (86235.4157817:ℝ) / ((Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1) * (35800 / 10 ^ 12)^5) * zeroS2 5 (272519712:ℝ) * (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) * zeroS2 5 (272519712:ℝ) * (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) * zeroS2 5 (272519712:ℝ) * (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000034) * ((1 + (5:ℝ) * (17.585345:ℝ)) / ((5:ℝ)^2 * (272519712:ℝ)^5)) + 2 * (12.410469:ℝ) / (272519712:ℝ)^(5+1)) * (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000034) * ((1 + (5:ℝ) * (17.585345:ℝ)) / ((5:ℝ)^2 * (272519712:ℝ)^5)) + 2 * (12.410469:ℝ) / (272519712:ℝ)^(5+1)) * (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (86235.4157817:ℝ) / ((35800 / (5 * 10 ^ 12)) / 2 * (35800 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000034) * ((1 + (5:ℝ) * (17.585345:ℝ)) / ((5:ℝ)^2 * (272519712:ℝ)^5)) + 2 * (12.410469:ℝ) / (272519712:ℝ)^(5+1)) * ((1 + 35800 / (5 * 10 ^ 12)) * (1 + 35800 / 10 ^ 12) * (1 / (2 * 10 ^ 9))) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (86235.4157817:ℝ) / ((Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1) * (35800 / 10 ^ 12)^5) * zeroS2 5 (272519712:ℝ) * (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((35800 / (5 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (86235.4157817:ℝ) / ((Real.exp ((35800 / (5 * 10 ^ 12)) / 2) - 1) * (35800 / 10 ^ 12)^5) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (((4 * 10 ^ 18 : ℕ) : ℝ) / (Real.exp (35800 / (5 * 10 ^ 12)) * (1 + (35800 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 43: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_43 (r : PrintedRow)
    (hr : r = ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (33490 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (33490 / (5 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 43 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 86235.4151841 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.152266 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_43
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((291316980:ℝ) / (2 * π)) = Real.log 291316980 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (17.652044 : ℝ) ≤ Real.log ((291316980:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((291316980:ℝ)/(2*π)) ≤ (17.652046 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (291316980:ℝ) ≤ (0.000000000032 : ℝ) := by
    have h := countQ_le (T := (291316980:ℝ)) (lTl := (19.489922:ℝ)) (lTh := (19.489923:ℝ))
      (LTl := (17.652044:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (291316980:ℝ) ≤ (12.449156 : ℝ) := by
    have h := countRem_le (T := (291316980:ℝ)) (lTh := (19.489923:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 5 (291316980:ℝ) ≤ ((0.1591549431 + 0.000000000032) * ((1 + (5:ℝ) * (17.652046:ℝ)) / ((5:ℝ)^2 * (291316980:ℝ)^5)) + 2 * (12.449156:ℝ) / (291316980:ℝ)^(5+1)) :=
    zeroS2_le (m := 5) (C := 0.1591549431) (qT := 0.000000000032) (R := 12.449156)
      (LTh := 17.652046) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 33490 / (5 * 10 ^ 12)) * (1 + 33490 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 43)) :=
    (rpow_endpoint_le (θ := Real.exp 43) (u := (33490 / (5 * 10 ^ 12))) (δ := (33490 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 43)) (by positivity))
  have hE1 : 2 * (86235.4151841:ℝ) / ((Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1) * (33490 / 10 ^ 12)^5) ≤ 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) := by
    have h1 : ((33490 / (5 * 10 ^ 12)) / 2) ≤ Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((33490 / (5 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((33490 / (5 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (33490 / 10 ^ 12) ^ 5 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (86235.4151841:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (33490 / 10 ^ 12) ^ 5 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000032) * ((1 + (5:ℝ) * (17.652046:ℝ)) / ((5:ℝ)^2 * (291316980:ℝ)^5)) + 2 * (12.449156:ℝ) / (291316980:ℝ)^(5+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 33490 / (5 * 10 ^ 12)) * (1 + 33490 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 43)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000032) * ((1 + (5:ℝ) * (17.652046:ℝ)) / ((5:ℝ)^2 * (291316980:ℝ)^5)) + 2 * (12.449156:ℝ) / (291316980:ℝ)^(5+1)) * ((1 + 33490 / (5 * 10 ^ 12)) * (1 + 33490 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 43)) ≤ 0.152266 := by norm_num
  rcases le_or_gt 0 (zeroS2 5 (291316980:ℝ)) with hz0 | hz0
  · have s1 : 2 * (86235.4151841:ℝ) / ((Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1) * (33490 / 10 ^ 12)^5) * zeroS2 5 (291316980:ℝ) * (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) * zeroS2 5 (291316980:ℝ) * (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) * zeroS2 5 (291316980:ℝ) * (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000032) * ((1 + (5:ℝ) * (17.652046:ℝ)) / ((5:ℝ)^2 * (291316980:ℝ)^5)) + 2 * (12.449156:ℝ) / (291316980:ℝ)^(5+1)) * (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000032) * ((1 + (5:ℝ) * (17.652046:ℝ)) / ((5:ℝ)^2 * (291316980:ℝ)^5)) + 2 * (12.449156:ℝ) / (291316980:ℝ)^(5+1)) * (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (86235.4151841:ℝ) / ((33490 / (5 * 10 ^ 12)) / 2 * (33490 / 10 ^ 12)^5) * ((0.1591549431 + 0.000000000032) * ((1 + (5:ℝ) * (17.652046:ℝ)) / ((5:ℝ)^2 * (291316980:ℝ)^5)) + 2 * (12.449156:ℝ) / (291316980:ℝ)^(5+1)) * ((1 + 33490 / (5 * 10 ^ 12)) * (1 + 33490 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 43)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (86235.4151841:ℝ) / ((Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1) * (33490 / 10 ^ 12)^5) * zeroS2 5 (291316980:ℝ) * (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((33490 / (5 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (86235.4151841:ℝ) / ((Real.exp ((33490 / (5 * 10 ^ 12)) / 2) - 1) * (33490 / 10 ^ 12)^5) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 43 / (Real.exp (33490 / (5 * 10 ^ 12)) * (1 + (33490 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 44: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_44 (r : PrintedRow)
    (hr : r = ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (23300 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (23300 / (6 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 44 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 2062644.0897507 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.132554 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_44
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((488509984:ℝ) / (2 * π)) = Real.log 488509984 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (18.168992 : ℝ) ≤ Real.log ((488509984:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((488509984:ℝ)/(2*π)) ≤ (18.168994 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (488509984:ℝ) ≤ (0.000000000018 : ℝ) := by
    have h := countQ_le (T := (488509984:ℝ)) (lTl := (20.00687:ℝ)) (lTh := (20.006871:ℝ))
      (LTl := (18.168992:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (488509984:ℝ) ≤ (12.748986 : ℝ) := by
    have h := countRem_le (T := (488509984:ℝ)) (lTh := (20.006871:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 6 (488509984:ℝ) ≤ ((0.1591549431 + 0.000000000018) * ((1 + (6:ℝ) * (18.168994:ℝ)) / ((6:ℝ)^2 * (488509984:ℝ)^6)) + 2 * (12.748986:ℝ) / (488509984:ℝ)^(6+1)) :=
    zeroS2_le (m := 6) (C := 0.1591549431) (qT := 0.000000000018) (R := 12.748986)
      (LTh := 18.168994) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 23300 / (6 * 10 ^ 12)) * (1 + 23300 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 44)) :=
    (rpow_endpoint_le (θ := Real.exp 44) (u := (23300 / (6 * 10 ^ 12))) (δ := (23300 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 44)) (by positivity))
  have hE1 : 2 * (2062644.0897507:ℝ) / ((Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1) * (23300 / 10 ^ 12)^6) ≤ 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) := by
    have h1 : ((23300 / (6 * 10 ^ 12)) / 2) ≤ Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((23300 / (6 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((23300 / (6 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (23300 / 10 ^ 12) ^ 6 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (2062644.0897507:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (23300 / 10 ^ 12) ^ 6 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000018) * ((1 + (6:ℝ) * (18.168994:ℝ)) / ((6:ℝ)^2 * (488509984:ℝ)^6)) + 2 * (12.748986:ℝ) / (488509984:ℝ)^(6+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 23300 / (6 * 10 ^ 12)) * (1 + 23300 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 44)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) * ((0.1591549431 + 0.000000000018) * ((1 + (6:ℝ) * (18.168994:ℝ)) / ((6:ℝ)^2 * (488509984:ℝ)^6)) + 2 * (12.748986:ℝ) / (488509984:ℝ)^(6+1)) * ((1 + 23300 / (6 * 10 ^ 12)) * (1 + 23300 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 44)) ≤ 0.132554 := by norm_num
  rcases le_or_gt 0 (zeroS2 6 (488509984:ℝ)) with hz0 | hz0
  · have s1 : 2 * (2062644.0897507:ℝ) / ((Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1) * (23300 / 10 ^ 12)^6) * zeroS2 6 (488509984:ℝ) * (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) * zeroS2 6 (488509984:ℝ) * (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) * zeroS2 6 (488509984:ℝ) * (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) * ((0.1591549431 + 0.000000000018) * ((1 + (6:ℝ) * (18.168994:ℝ)) / ((6:ℝ)^2 * (488509984:ℝ)^6)) + 2 * (12.748986:ℝ) / (488509984:ℝ)^(6+1)) * (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) * ((0.1591549431 + 0.000000000018) * ((1 + (6:ℝ) * (18.168994:ℝ)) / ((6:ℝ)^2 * (488509984:ℝ)^6)) + 2 * (12.748986:ℝ) / (488509984:ℝ)^(6+1)) * (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (2062644.0897507:ℝ) / ((23300 / (6 * 10 ^ 12)) / 2 * (23300 / 10 ^ 12)^6) * ((0.1591549431 + 0.000000000018) * ((1 + (6:ℝ) * (18.168994:ℝ)) / ((6:ℝ)^2 * (488509984:ℝ)^6)) + 2 * (12.748986:ℝ) / (488509984:ℝ)^(6+1)) * ((1 + 23300 / (6 * 10 ^ 12)) * (1 + 23300 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 44)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (2062644.0897507:ℝ) / ((Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1) * (23300 / 10 ^ 12)^6) * zeroS2 6 (488509984:ℝ) * (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((23300 / (6 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (2062644.0897507:ℝ) / ((Real.exp ((23300 / (6 * 10 ^ 12)) / 2) - 1) * (23300 / 10 ^ 12)^6) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 44 / (Real.exp (23300 / (6 * 10 ^ 12)) * (1 + (23300 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 45: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_45 (r : PrintedRow)
    (hr : r = ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (16280 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (16280 / (7 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 45 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 57611888.1223261 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.115346 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_45
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((797398875:ℝ) / (2 * π)) = Real.log 797398875 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (18.658987 : ℝ) ≤ Real.log ((797398875:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((797398875:ℝ)/(2*π)) ≤ (18.658989 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (797398875:ℝ) ≤ (0.000000000011 : ℝ) := by
    have h := countQ_le (T := (797398875:ℝ)) (lTl := (20.496865:ℝ)) (lTh := (20.496866:ℝ))
      (LTl := (18.658987:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (797398875:ℝ) ≤ (13.033183 : ℝ) := by
    have h := countRem_le (T := (797398875:ℝ)) (lTh := (20.496866:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 7 (797398875:ℝ) ≤ ((0.1591549431 + 0.000000000011) * ((1 + (7:ℝ) * (18.658989:ℝ)) / ((7:ℝ)^2 * (797398875:ℝ)^7)) + 2 * (13.033183:ℝ) / (797398875:ℝ)^(7+1)) :=
    zeroS2_le (m := 7) (C := 0.1591549431) (qT := 0.000000000011) (R := 13.033183)
      (LTh := 18.658989) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 16280 / (7 * 10 ^ 12)) * (1 + 16280 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 45)) :=
    (rpow_endpoint_le (θ := Real.exp 45) (u := (16280 / (7 * 10 ^ 12))) (δ := (16280 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 45)) (by positivity))
  have hE1 : 2 * (57611888.1223261:ℝ) / ((Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1) * (16280 / 10 ^ 12)^7) ≤ 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) := by
    have h1 : ((16280 / (7 * 10 ^ 12)) / 2) ≤ Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((16280 / (7 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((16280 / (7 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (16280 / 10 ^ 12) ^ 7 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (57611888.1223261:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (16280 / 10 ^ 12) ^ 7 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000011) * ((1 + (7:ℝ) * (18.658989:ℝ)) / ((7:ℝ)^2 * (797398875:ℝ)^7)) + 2 * (13.033183:ℝ) / (797398875:ℝ)^(7+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 16280 / (7 * 10 ^ 12)) * (1 + 16280 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 45)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) * ((0.1591549431 + 0.000000000011) * ((1 + (7:ℝ) * (18.658989:ℝ)) / ((7:ℝ)^2 * (797398875:ℝ)^7)) + 2 * (13.033183:ℝ) / (797398875:ℝ)^(7+1)) * ((1 + 16280 / (7 * 10 ^ 12)) * (1 + 16280 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 45)) ≤ 0.115346 := by norm_num
  rcases le_or_gt 0 (zeroS2 7 (797398875:ℝ)) with hz0 | hz0
  · have s1 : 2 * (57611888.1223261:ℝ) / ((Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1) * (16280 / 10 ^ 12)^7) * zeroS2 7 (797398875:ℝ) * (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) * zeroS2 7 (797398875:ℝ) * (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) * zeroS2 7 (797398875:ℝ) * (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) * ((0.1591549431 + 0.000000000011) * ((1 + (7:ℝ) * (18.658989:ℝ)) / ((7:ℝ)^2 * (797398875:ℝ)^7)) + 2 * (13.033183:ℝ) / (797398875:ℝ)^(7+1)) * (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) * ((0.1591549431 + 0.000000000011) * ((1 + (7:ℝ) * (18.658989:ℝ)) / ((7:ℝ)^2 * (797398875:ℝ)^7)) + 2 * (13.033183:ℝ) / (797398875:ℝ)^(7+1)) * (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (57611888.1223261:ℝ) / ((16280 / (7 * 10 ^ 12)) / 2 * (16280 / 10 ^ 12)^7) * ((0.1591549431 + 0.000000000011) * ((1 + (7:ℝ) * (18.658989:ℝ)) / ((7:ℝ)^2 * (797398875:ℝ)^7)) + 2 * (13.033183:ℝ) / (797398875:ℝ)^(7+1)) * ((1 + 16280 / (7 * 10 ^ 12)) * (1 + 16280 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 45)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (57611888.1223261:ℝ) / ((Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1) * (16280 / 10 ^ 12)^7) * zeroS2 7 (797398875:ℝ) * (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((16280 / (7 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (57611888.1223261:ℝ) / ((Real.exp ((16280 / (7 * 10 ^ 12)) / 2) - 1) * (16280 / 10 ^ 12)^7) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 45 / (Real.exp (16280 / (7 * 10 ^ 12)) * (1 + (16280 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 46: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_46 (r : PrintedRow)
    (hr : r = ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (11340 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (11340 / (8 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 46 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 1840130367.9381 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.100986 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_46
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((1284120197:ℝ) / (2 * π)) = Real.log 1284120197 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (19.135461 : ℝ) ≤ Real.log ((1284120197:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((1284120197:ℝ)/(2*π)) ≤ (19.135463 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (1284120197:ℝ) ≤ (0.000000000007 : ℝ) := by
    have h := countQ_le (T := (1284120197:ℝ)) (lTl := (20.973339:ℝ)) (lTh := (20.97334:ℝ))
      (LTl := (19.135461:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (1284120197:ℝ) ≤ (13.309538 : ℝ) := by
    have h := countRem_le (T := (1284120197:ℝ)) (lTh := (20.97334:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 8 (1284120197:ℝ) ≤ ((0.1591549431 + 0.000000000007) * ((1 + (8:ℝ) * (19.135463:ℝ)) / ((8:ℝ)^2 * (1284120197:ℝ)^8)) + 2 * (13.309538:ℝ) / (1284120197:ℝ)^(8+1)) :=
    zeroS2_le (m := 8) (C := 0.1591549431) (qT := 0.000000000007) (R := 13.309538)
      (LTh := 19.135463) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 11340 / (8 * 10 ^ 12)) * (1 + 11340 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 46)) :=
    (rpow_endpoint_le (θ := Real.exp 46) (u := (11340 / (8 * 10 ^ 12))) (δ := (11340 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 46)) (by positivity))
  have hE1 : 2 * (1840130367.9381:ℝ) / ((Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1) * (11340 / 10 ^ 12)^8) ≤ 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) := by
    have h1 : ((11340 / (8 * 10 ^ 12)) / 2) ≤ Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((11340 / (8 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((11340 / (8 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (11340 / 10 ^ 12) ^ 8 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (1840130367.9381:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (11340 / 10 ^ 12) ^ 8 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000007) * ((1 + (8:ℝ) * (19.135463:ℝ)) / ((8:ℝ)^2 * (1284120197:ℝ)^8)) + 2 * (13.309538:ℝ) / (1284120197:ℝ)^(8+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 11340 / (8 * 10 ^ 12)) * (1 + 11340 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 46)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) * ((0.1591549431 + 0.000000000007) * ((1 + (8:ℝ) * (19.135463:ℝ)) / ((8:ℝ)^2 * (1284120197:ℝ)^8)) + 2 * (13.309538:ℝ) / (1284120197:ℝ)^(8+1)) * ((1 + 11340 / (8 * 10 ^ 12)) * (1 + 11340 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 46)) ≤ 0.100986 := by norm_num
  rcases le_or_gt 0 (zeroS2 8 (1284120197:ℝ)) with hz0 | hz0
  · have s1 : 2 * (1840130367.9381:ℝ) / ((Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1) * (11340 / 10 ^ 12)^8) * zeroS2 8 (1284120197:ℝ) * (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) * zeroS2 8 (1284120197:ℝ) * (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) * zeroS2 8 (1284120197:ℝ) * (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) * ((0.1591549431 + 0.000000000007) * ((1 + (8:ℝ) * (19.135463:ℝ)) / ((8:ℝ)^2 * (1284120197:ℝ)^8)) + 2 * (13.309538:ℝ) / (1284120197:ℝ)^(8+1)) * (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) * ((0.1591549431 + 0.000000000007) * ((1 + (8:ℝ) * (19.135463:ℝ)) / ((8:ℝ)^2 * (1284120197:ℝ)^8)) + 2 * (13.309538:ℝ) / (1284120197:ℝ)^(8+1)) * (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (1840130367.9381:ℝ) / ((11340 / (8 * 10 ^ 12)) / 2 * (11340 / 10 ^ 12)^8) * ((0.1591549431 + 0.000000000007) * ((1 + (8:ℝ) * (19.135463:ℝ)) / ((8:ℝ)^2 * (1284120197:ℝ)^8)) + 2 * (13.309538:ℝ) / (1284120197:ℝ)^(8+1)) * ((1 + 11340 / (8 * 10 ^ 12)) * (1 + 11340 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 46)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (1840130367.9381:ℝ) / ((Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1) * (11340 / 10 ^ 12)^8) * zeroS2 8 (1284120197:ℝ) * (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((11340 / (8 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (1840130367.9381:ℝ) / ((Real.exp ((11340 / (8 * 10 ^ 12)) / 2) - 1) * (11340 / 10 ^ 12)^8) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 46 / (Real.exp (11340 / (8 * 10 ^ 12)) * (1 + (11340 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 47: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_47 (r : PrintedRow)
    (hr : r = ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (8080 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (8080 / (9 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 47 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 66147205743.9286 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.086507 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_47
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((1996029891:ℝ) / (2 * π)) = Real.log 1996029891 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (19.576547 : ℝ) ≤ Real.log ((1996029891:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((1996029891:ℝ)/(2*π)) ≤ (19.57655 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (1996029891:ℝ) ≤ (0.000000000005 : ℝ) := by
    have h := countQ_le (T := (1996029891:ℝ)) (lTl := (21.414425:ℝ)) (lTh := (21.414427:ℝ))
      (LTl := (19.576547:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (1996029891:ℝ) ≤ (13.565368 : ℝ) := by
    have h := countRem_le (T := (1996029891:ℝ)) (lTh := (21.414427:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 9 (1996029891:ℝ) ≤ ((0.1591549431 + 0.000000000005) * ((1 + (9:ℝ) * (19.57655:ℝ)) / ((9:ℝ)^2 * (1996029891:ℝ)^9)) + 2 * (13.565368:ℝ) / (1996029891:ℝ)^(9+1)) :=
    zeroS2_le (m := 9) (C := 0.1591549431) (qT := 0.000000000005) (R := 13.565368)
      (LTh := 19.57655) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 8080 / (9 * 10 ^ 12)) * (1 + 8080 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 47)) :=
    (rpow_endpoint_le (θ := Real.exp 47) (u := (8080 / (9 * 10 ^ 12))) (δ := (8080 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 47)) (by positivity))
  have hE1 : 2 * (66147205743.9286:ℝ) / ((Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1) * (8080 / 10 ^ 12)^9) ≤ 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) := by
    have h1 : ((8080 / (9 * 10 ^ 12)) / 2) ≤ Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((8080 / (9 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((8080 / (9 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (8080 / 10 ^ 12) ^ 9 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (66147205743.9286:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (8080 / 10 ^ 12) ^ 9 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000005) * ((1 + (9:ℝ) * (19.57655:ℝ)) / ((9:ℝ)^2 * (1996029891:ℝ)^9)) + 2 * (13.565368:ℝ) / (1996029891:ℝ)^(9+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 8080 / (9 * 10 ^ 12)) * (1 + 8080 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 47)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) * ((0.1591549431 + 0.000000000005) * ((1 + (9:ℝ) * (19.57655:ℝ)) / ((9:ℝ)^2 * (1996029891:ℝ)^9)) + 2 * (13.565368:ℝ) / (1996029891:ℝ)^(9+1)) * ((1 + 8080 / (9 * 10 ^ 12)) * (1 + 8080 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 47)) ≤ 0.086507 := by norm_num
  rcases le_or_gt 0 (zeroS2 9 (1996029891:ℝ)) with hz0 | hz0
  · have s1 : 2 * (66147205743.9286:ℝ) / ((Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1) * (8080 / 10 ^ 12)^9) * zeroS2 9 (1996029891:ℝ) * (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) * zeroS2 9 (1996029891:ℝ) * (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) * zeroS2 9 (1996029891:ℝ) * (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) * ((0.1591549431 + 0.000000000005) * ((1 + (9:ℝ) * (19.57655:ℝ)) / ((9:ℝ)^2 * (1996029891:ℝ)^9)) + 2 * (13.565368:ℝ) / (1996029891:ℝ)^(9+1)) * (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) * ((0.1591549431 + 0.000000000005) * ((1 + (9:ℝ) * (19.57655:ℝ)) / ((9:ℝ)^2 * (1996029891:ℝ)^9)) + 2 * (13.565368:ℝ) / (1996029891:ℝ)^(9+1)) * (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (66147205743.9286:ℝ) / ((8080 / (9 * 10 ^ 12)) / 2 * (8080 / 10 ^ 12)^9) * ((0.1591549431 + 0.000000000005) * ((1 + (9:ℝ) * (19.57655:ℝ)) / ((9:ℝ)^2 * (1996029891:ℝ)^9)) + 2 * (13.565368:ℝ) / (1996029891:ℝ)^(9+1)) * ((1 + 8080 / (9 * 10 ^ 12)) * (1 + 8080 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 47)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (66147205743.9286:ℝ) / ((Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1) * (8080 / 10 ^ 12)^9) * zeroS2 9 (1996029891:ℝ) * (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((8080 / (9 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (66147205743.9286:ℝ) / ((Real.exp ((8080 / (9 * 10 ^ 12)) / 2) - 1) * (8080 / 10 ^ 12)^9) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 47 / (Real.exp (8080 / (9 * 10 ^ 12)) * (1 + (8080 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 48: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_48 (r : PrintedRow)
    (hr : r = ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (6000 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (6000 / (11 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 48 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 116166861825001 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.070515 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_48
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((3204848430:ℝ) / (2 * π)) = Real.log 3204848430 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (20.050052 : ℝ) ≤ Real.log ((3204848430:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((3204848430:ℝ)/(2*π)) ≤ (20.050054 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (3204848430:ℝ) ≤ (0.000000000003 : ℝ) := by
    have h := countQ_le (T := (3204848430:ℝ)) (lTl := (21.88793:ℝ)) (lTh := (21.887931:ℝ))
      (LTl := (20.050052:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (3204848430:ℝ) ≤ (13.84 : ℝ) := by
    have h := countRem_le (T := (3204848430:ℝ)) (lTh := (21.887931:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 11 (3204848430:ℝ) ≤ ((0.1591549431 + 0.000000000003) * ((1 + (11:ℝ) * (20.050054:ℝ)) / ((11:ℝ)^2 * (3204848430:ℝ)^11)) + 2 * (13.84:ℝ) / (3204848430:ℝ)^(11+1)) :=
    zeroS2_le (m := 11) (C := 0.1591549431) (qT := 0.000000000003) (R := 13.84)
      (LTh := 20.050054) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 6000 / (11 * 10 ^ 12)) * (1 + 6000 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 48)) :=
    (rpow_endpoint_le (θ := Real.exp 48) (u := (6000 / (11 * 10 ^ 12))) (δ := (6000 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 48)) (by positivity))
  have hE1 : 2 * (116166861825001:ℝ) / ((Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1) * (6000 / 10 ^ 12)^11) ≤ 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) := by
    have h1 : ((6000 / (11 * 10 ^ 12)) / 2) ≤ Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((6000 / (11 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((6000 / (11 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (6000 / 10 ^ 12) ^ 11 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (116166861825001:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (6000 / 10 ^ 12) ^ 11 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000003) * ((1 + (11:ℝ) * (20.050054:ℝ)) / ((11:ℝ)^2 * (3204848430:ℝ)^11)) + 2 * (13.84:ℝ) / (3204848430:ℝ)^(11+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 6000 / (11 * 10 ^ 12)) * (1 + 6000 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 48)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) * ((0.1591549431 + 0.000000000003) * ((1 + (11:ℝ) * (20.050054:ℝ)) / ((11:ℝ)^2 * (3204848430:ℝ)^11)) + 2 * (13.84:ℝ) / (3204848430:ℝ)^(11+1)) * ((1 + 6000 / (11 * 10 ^ 12)) * (1 + 6000 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 48)) ≤ 0.070515 := by norm_num
  rcases le_or_gt 0 (zeroS2 11 (3204848430:ℝ)) with hz0 | hz0
  · have s1 : 2 * (116166861825001:ℝ) / ((Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1) * (6000 / 10 ^ 12)^11) * zeroS2 11 (3204848430:ℝ) * (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) * zeroS2 11 (3204848430:ℝ) * (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) * zeroS2 11 (3204848430:ℝ) * (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) * ((0.1591549431 + 0.000000000003) * ((1 + (11:ℝ) * (20.050054:ℝ)) / ((11:ℝ)^2 * (3204848430:ℝ)^11)) + 2 * (13.84:ℝ) / (3204848430:ℝ)^(11+1)) * (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) * ((0.1591549431 + 0.000000000003) * ((1 + (11:ℝ) * (20.050054:ℝ)) / ((11:ℝ)^2 * (3204848430:ℝ)^11)) + 2 * (13.84:ℝ) / (3204848430:ℝ)^(11+1)) * (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (116166861825001:ℝ) / ((6000 / (11 * 10 ^ 12)) / 2 * (6000 / 10 ^ 12)^11) * ((0.1591549431 + 0.000000000003) * ((1 + (11:ℝ) * (20.050054:ℝ)) / ((11:ℝ)^2 * (3204848430:ℝ)^11)) + 2 * (13.84:ℝ) / (3204848430:ℝ)^(11+1)) * ((1 + 6000 / (11 * 10 ^ 12)) * (1 + 6000 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 48)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (116166861825001:ℝ) / ((Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1) * (6000 / 10 ^ 12)^11) * zeroS2 11 (3204848430:ℝ) * (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((6000 / (11 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (116166861825001:ℝ) / ((Real.exp ((6000 / (11 * 10 ^ 12)) / 2) - 1) * (6000 / 10 ^ 12)^11) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 48 / (Real.exp (6000 / (11 * 10 ^ 12)) * (1 + (6000 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 49: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_49 (r : PrintedRow)
    (hr : r = ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (4682 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (4682 / (15 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 49 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 9716627845082823 * 10 ^ 5 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.054312 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_49
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((5415123831:ℝ) / (2 * π)) = Real.log 5415123831 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (20.574583 : ℝ) ≤ Real.log ((5415123831:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((5415123831:ℝ)/(2*π)) ≤ (20.574585 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (5415123831:ℝ) ≤ (0.000000000002 : ℝ) := by
    have h := countQ_le (T := (5415123831:ℝ)) (lTl := (22.412461:ℝ)) (lTh := (22.412462:ℝ))
      (LTl := (20.574583:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (5415123831:ℝ) ≤ (14.144228 : ℝ) := by
    have h := countRem_le (T := (5415123831:ℝ)) (lTh := (22.412462:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 15 (5415123831:ℝ) ≤ ((0.1591549431 + 0.000000000002) * ((1 + (15:ℝ) * (20.574585:ℝ)) / ((15:ℝ)^2 * (5415123831:ℝ)^15)) + 2 * (14.144228:ℝ) / (5415123831:ℝ)^(15+1)) :=
    zeroS2_le (m := 15) (C := 0.1591549431) (qT := 0.000000000002) (R := 14.144228)
      (LTh := 20.574585) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 4682 / (15 * 10 ^ 12)) * (1 + 4682 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 49)) :=
    (rpow_endpoint_le (θ := Real.exp 49) (u := (4682 / (15 * 10 ^ 12))) (δ := (4682 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 49)) (by positivity))
  have hE1 : 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1) * (4682 / 10 ^ 12)^15) ≤ 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) := by
    have h1 : ((4682 / (15 * 10 ^ 12)) / 2) ≤ Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4682 / (15 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4682 / (15 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (4682 / 10 ^ 12) ^ 15 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (9716627845082823 * 10 ^ 5:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (4682 / 10 ^ 12) ^ 15 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000002) * ((1 + (15:ℝ) * (20.574585:ℝ)) / ((15:ℝ)^2 * (5415123831:ℝ)^15)) + 2 * (14.144228:ℝ) / (5415123831:ℝ)^(15+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 4682 / (15 * 10 ^ 12)) * (1 + 4682 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 49)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) * ((0.1591549431 + 0.000000000002) * ((1 + (15:ℝ) * (20.574585:ℝ)) / ((15:ℝ)^2 * (5415123831:ℝ)^15)) + 2 * (14.144228:ℝ) / (5415123831:ℝ)^(15+1)) * ((1 + 4682 / (15 * 10 ^ 12)) * (1 + 4682 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 49)) ≤ 0.054312 := by norm_num
  rcases le_or_gt 0 (zeroS2 15 (5415123831:ℝ)) with hz0 | hz0
  · have s1 : 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1) * (4682 / 10 ^ 12)^15) * zeroS2 15 (5415123831:ℝ) * (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) * zeroS2 15 (5415123831:ℝ) * (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) * zeroS2 15 (5415123831:ℝ) * (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) * ((0.1591549431 + 0.000000000002) * ((1 + (15:ℝ) * (20.574585:ℝ)) / ((15:ℝ)^2 * (5415123831:ℝ)^15)) + 2 * (14.144228:ℝ) / (5415123831:ℝ)^(15+1)) * (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) * ((0.1591549431 + 0.000000000002) * ((1 + (15:ℝ) * (20.574585:ℝ)) / ((15:ℝ)^2 * (5415123831:ℝ)^15)) + 2 * (14.144228:ℝ) / (5415123831:ℝ)^(15+1)) * (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((4682 / (15 * 10 ^ 12)) / 2 * (4682 / 10 ^ 12)^15) * ((0.1591549431 + 0.000000000002) * ((1 + (15:ℝ) * (20.574585:ℝ)) / ((15:ℝ)^2 * (5415123831:ℝ)^15)) + 2 * (14.144228:ℝ) / (5415123831:ℝ)^(15+1)) * ((1 + 4682 / (15 * 10 ^ 12)) * (1 + 4682 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 49)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1) * (4682 / 10 ^ 12)^15) * zeroS2 15 (5415123831:ℝ) * (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((4682 / (15 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (9716627845082823 * 10 ^ 5:ℝ) / ((Real.exp ((4682 / (15 * 10 ^ 12)) / 2) - 1) * (4682 / 10 ^ 12)^15) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 49 / (Real.exp (4682 / (15 * 10 ^ 12)) * (1 + (4682 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 50: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_50 (r : PrintedRow)
    (hr : r = ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (3889 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (3889 / (20 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 50 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 18477138264631862 * 10 ^ 14 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.039435 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_50
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((8466793105:ℝ) / (2 * π)) = Real.log 8466793105 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.021539 : ℝ) ≤ Real.log ((8466793105:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((8466793105:ℝ)/(2*π)) ≤ (21.021541 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (8466793105:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (8466793105:ℝ)) (lTl := (22.859417:ℝ)) (lTh := (22.859418:ℝ))
      (LTl := (21.021539:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (8466793105:ℝ) ≤ (14.403463 : ℝ) := by
    have h := countRem_le (T := (8466793105:ℝ)) (lTh := (22.859418:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 20 (8466793105:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (20:ℝ) * (21.021541:ℝ)) / ((20:ℝ)^2 * (8466793105:ℝ)^20)) + 2 * (14.403463:ℝ) / (8466793105:ℝ)^(20+1)) :=
    zeroS2_le (m := 20) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.403463)
      (LTh := 21.021541) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 3889 / (20 * 10 ^ 12)) * (1 + 3889 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 50)) :=
    (rpow_endpoint_le (θ := Real.exp 50) (u := (3889 / (20 * 10 ^ 12))) (δ := (3889 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 50)) (by positivity))
  have hE1 : 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1) * (3889 / 10 ^ 12)^20) ≤ 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) := by
    have h1 : ((3889 / (20 * 10 ^ 12)) / 2) ≤ Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((3889 / (20 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((3889 / (20 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (3889 / 10 ^ 12) ^ 20 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (18477138264631862 * 10 ^ 14:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (3889 / 10 ^ 12) ^ 20 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (20:ℝ) * (21.021541:ℝ)) / ((20:ℝ)^2 * (8466793105:ℝ)^20)) + 2 * (14.403463:ℝ) / (8466793105:ℝ)^(20+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 3889 / (20 * 10 ^ 12)) * (1 + 3889 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 50)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) * ((0.1591549431 + 0.000000000001) * ((1 + (20:ℝ) * (21.021541:ℝ)) / ((20:ℝ)^2 * (8466793105:ℝ)^20)) + 2 * (14.403463:ℝ) / (8466793105:ℝ)^(20+1)) * ((1 + 3889 / (20 * 10 ^ 12)) * (1 + 3889 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 50)) ≤ 0.039435 := by norm_num
  rcases le_or_gt 0 (zeroS2 20 (8466793105:ℝ)) with hz0 | hz0
  · have s1 : 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1) * (3889 / 10 ^ 12)^20) * zeroS2 20 (8466793105:ℝ) * (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) * zeroS2 20 (8466793105:ℝ) * (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) * zeroS2 20 (8466793105:ℝ) * (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) * ((0.1591549431 + 0.000000000001) * ((1 + (20:ℝ) * (21.021541:ℝ)) / ((20:ℝ)^2 * (8466793105:ℝ)^20)) + 2 * (14.403463:ℝ) / (8466793105:ℝ)^(20+1)) * (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) * ((0.1591549431 + 0.000000000001) * ((1 + (20:ℝ) * (21.021541:ℝ)) / ((20:ℝ)^2 * (8466793105:ℝ)^20)) + 2 * (14.403463:ℝ) / (8466793105:ℝ)^(20+1)) * (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((3889 / (20 * 10 ^ 12)) / 2 * (3889 / 10 ^ 12)^20) * ((0.1591549431 + 0.000000000001) * ((1 + (20:ℝ) * (21.021541:ℝ)) / ((20:ℝ)^2 * (8466793105:ℝ)^20)) + 2 * (14.403463:ℝ) / (8466793105:ℝ)^(20+1)) * ((1 + 3889 / (20 * 10 ^ 12)) * (1 + 3889 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 50)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1) * (3889 / 10 ^ 12)^20) * zeroS2 20 (8466793105:ℝ) * (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((3889 / (20 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (18477138264631862 * 10 ^ 14:ℝ) / ((Real.exp ((3889 / (20 * 10 ^ 12)) / 2) - 1) * (3889 / 10 ^ 12)^20) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 50 / (Real.exp (3889 / (20 * 10 ^ 12)) * (1 + (3889 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 51: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_51 (r : PrintedRow)
    (hr : r = ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (3625 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (3625 / (28 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 51 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 15150560372225919 * 10 ^ 30 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.025456 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_51
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((12399463961:ℝ) / (2 * π)) = Real.log 12399463961 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.403041 : ℝ) ≤ Real.log ((12399463961:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((12399463961:ℝ)/(2*π)) ≤ (21.403043 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (12399463961:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (12399463961:ℝ)) (lTl := (23.240919:ℝ)) (lTh := (23.24092:ℝ))
      (LTl := (21.403041:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (12399463961:ℝ) ≤ (14.624734 : ℝ) := by
    have h := countRem_le (T := (12399463961:ℝ)) (lTh := (23.24092:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 28 (12399463961:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (28:ℝ) * (21.403043:ℝ)) / ((28:ℝ)^2 * (12399463961:ℝ)^28)) + 2 * (14.624734:ℝ) / (12399463961:ℝ)^(28+1)) :=
    zeroS2_le (m := 28) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.624734)
      (LTh := 21.403043) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 3625 / (28 * 10 ^ 12)) * (1 + 3625 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 51)) :=
    (rpow_endpoint_le (θ := Real.exp 51) (u := (3625 / (28 * 10 ^ 12))) (δ := (3625 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 51)) (by positivity))
  have hE1 : 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1) * (3625 / 10 ^ 12)^28) ≤ 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) := by
    have h1 : ((3625 / (28 * 10 ^ 12)) / 2) ≤ Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((3625 / (28 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((3625 / (28 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (3625 / 10 ^ 12) ^ 28 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (15150560372225919 * 10 ^ 30:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (3625 / 10 ^ 12) ^ 28 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (28:ℝ) * (21.403043:ℝ)) / ((28:ℝ)^2 * (12399463961:ℝ)^28)) + 2 * (14.624734:ℝ) / (12399463961:ℝ)^(28+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 3625 / (28 * 10 ^ 12)) * (1 + 3625 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 51)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) * ((0.1591549431 + 0.000000000001) * ((1 + (28:ℝ) * (21.403043:ℝ)) / ((28:ℝ)^2 * (12399463961:ℝ)^28)) + 2 * (14.624734:ℝ) / (12399463961:ℝ)^(28+1)) * ((1 + 3625 / (28 * 10 ^ 12)) * (1 + 3625 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 51)) ≤ 0.025456 := by norm_num
  rcases le_or_gt 0 (zeroS2 28 (12399463961:ℝ)) with hz0 | hz0
  · have s1 : 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1) * (3625 / 10 ^ 12)^28) * zeroS2 28 (12399463961:ℝ) * (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) * zeroS2 28 (12399463961:ℝ) * (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) * zeroS2 28 (12399463961:ℝ) * (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) * ((0.1591549431 + 0.000000000001) * ((1 + (28:ℝ) * (21.403043:ℝ)) / ((28:ℝ)^2 * (12399463961:ℝ)^28)) + 2 * (14.624734:ℝ) / (12399463961:ℝ)^(28+1)) * (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) * ((0.1591549431 + 0.000000000001) * ((1 + (28:ℝ) * (21.403043:ℝ)) / ((28:ℝ)^2 * (12399463961:ℝ)^28)) + 2 * (14.624734:ℝ) / (12399463961:ℝ)^(28+1)) * (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((3625 / (28 * 10 ^ 12)) / 2 * (3625 / 10 ^ 12)^28) * ((0.1591549431 + 0.000000000001) * ((1 + (28:ℝ) * (21.403043:ℝ)) / ((28:ℝ)^2 * (12399463961:ℝ)^28)) + 2 * (14.624734:ℝ) / (12399463961:ℝ)^(28+1)) * ((1 + 3625 / (28 * 10 ^ 12)) * (1 + 3625 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 51)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1) * (3625 / 10 ^ 12)^28) * zeroS2 28 (12399463961:ℝ) * (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((3625 / (28 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (15150560372225919 * 10 ^ 30:ℝ) / ((Real.exp ((3625 / (28 * 10 ^ 12)) / 2) - 1) * (3625 / 10 ^ 12)^28) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 51 / (Real.exp (3625 / (28 * 10 ^ 12)) * (1 + (3625 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 52: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_52 (r : PrintedRow)
    (hr : r = ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (3803 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (3803 / (39 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 52 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 42464906511134575 * 10 ^ 53 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.014599 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_52
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((16139006408:ℝ) / (2 * π)) = Real.log 16139006408 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.666626 : ℝ) ≤ Real.log ((16139006408:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((16139006408:ℝ)/(2*π)) ≤ (21.666628 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (16139006408:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (16139006408:ℝ)) (lTl := (23.504504:ℝ)) (lTh := (23.504505:ℝ))
      (LTl := (21.666626:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (16139006408:ℝ) ≤ (14.777613 : ℝ) := by
    have h := countRem_le (T := (16139006408:ℝ)) (lTh := (23.504505:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 39 (16139006408:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (39:ℝ) * (21.666628:ℝ)) / ((39:ℝ)^2 * (16139006408:ℝ)^39)) + 2 * (14.777613:ℝ) / (16139006408:ℝ)^(39+1)) :=
    zeroS2_le (m := 39) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.777613)
      (LTh := 21.666628) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 3803 / (39 * 10 ^ 12)) * (1 + 3803 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 52)) :=
    (rpow_endpoint_le (θ := Real.exp 52) (u := (3803 / (39 * 10 ^ 12))) (δ := (3803 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 52)) (by positivity))
  have hE1 : 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1) * (3803 / 10 ^ 12)^39) ≤ 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) := by
    have h1 : ((3803 / (39 * 10 ^ 12)) / 2) ≤ Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((3803 / (39 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((3803 / (39 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (3803 / 10 ^ 12) ^ 39 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (42464906511134575 * 10 ^ 53:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (3803 / 10 ^ 12) ^ 39 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (39:ℝ) * (21.666628:ℝ)) / ((39:ℝ)^2 * (16139006408:ℝ)^39)) + 2 * (14.777613:ℝ) / (16139006408:ℝ)^(39+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 3803 / (39 * 10 ^ 12)) * (1 + 3803 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 52)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) * ((0.1591549431 + 0.000000000001) * ((1 + (39:ℝ) * (21.666628:ℝ)) / ((39:ℝ)^2 * (16139006408:ℝ)^39)) + 2 * (14.777613:ℝ) / (16139006408:ℝ)^(39+1)) * ((1 + 3803 / (39 * 10 ^ 12)) * (1 + 3803 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 52)) ≤ 0.014599 := by norm_num
  rcases le_or_gt 0 (zeroS2 39 (16139006408:ℝ)) with hz0 | hz0
  · have s1 : 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1) * (3803 / 10 ^ 12)^39) * zeroS2 39 (16139006408:ℝ) * (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) * zeroS2 39 (16139006408:ℝ) * (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) * zeroS2 39 (16139006408:ℝ) * (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) * ((0.1591549431 + 0.000000000001) * ((1 + (39:ℝ) * (21.666628:ℝ)) / ((39:ℝ)^2 * (16139006408:ℝ)^39)) + 2 * (14.777613:ℝ) / (16139006408:ℝ)^(39+1)) * (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) * ((0.1591549431 + 0.000000000001) * ((1 + (39:ℝ) * (21.666628:ℝ)) / ((39:ℝ)^2 * (16139006408:ℝ)^39)) + 2 * (14.777613:ℝ) / (16139006408:ℝ)^(39+1)) * (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((3803 / (39 * 10 ^ 12)) / 2 * (3803 / 10 ^ 12)^39) * ((0.1591549431 + 0.000000000001) * ((1 + (39:ℝ) * (21.666628:ℝ)) / ((39:ℝ)^2 * (16139006408:ℝ)^39)) + 2 * (14.777613:ℝ) / (16139006408:ℝ)^(39+1)) * ((1 + 3803 / (39 * 10 ^ 12)) * (1 + 3803 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 52)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1) * (3803 / 10 ^ 12)^39) * zeroS2 39 (16139006408:ℝ) * (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((3803 / (39 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (42464906511134575 * 10 ^ 53:ℝ) / ((Real.exp ((3803 / (39 * 10 ^ 12)) / 2) - 1) * (3803 / 10 ^ 12)^39) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 52 / (Real.exp (3803 / (39 * 10 ^ 12)) * (1 + (3803 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 53: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_53 (r : PrintedRow)
    (hr : r = ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (4088 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (4088 / (48 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 53 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 67709761179284917 * 10 ^ 73 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.008199 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_53
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((18290358817:ℝ) / (2 * π)) = Real.log 18290358817 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.791761 : ℝ) ≤ Real.log ((18290358817:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((18290358817:ℝ)/(2*π)) ≤ (21.791763 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (18290358817:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (18290358817:ℝ)) (lTl := (23.629639:ℝ)) (lTh := (23.62964:ℝ))
      (LTl := (21.791761:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (18290358817:ℝ) ≤ (14.850192 : ℝ) := by
    have h := countRem_le (T := (18290358817:ℝ)) (lTh := (23.62964:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 48 (18290358817:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (48:ℝ) * (21.791763:ℝ)) / ((48:ℝ)^2 * (18290358817:ℝ)^48)) + 2 * (14.850192:ℝ) / (18290358817:ℝ)^(48+1)) :=
    zeroS2_le (m := 48) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.850192)
      (LTh := 21.791763) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 4088 / (48 * 10 ^ 12)) * (1 + 4088 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 53)) :=
    (rpow_endpoint_le (θ := Real.exp 53) (u := (4088 / (48 * 10 ^ 12))) (δ := (4088 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 53)) (by positivity))
  have hE1 : 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1) * (4088 / 10 ^ 12)^48) ≤ 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) := by
    have h1 : ((4088 / (48 * 10 ^ 12)) / 2) ≤ Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4088 / (48 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4088 / (48 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (4088 / 10 ^ 12) ^ 48 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (67709761179284917 * 10 ^ 73:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (4088 / 10 ^ 12) ^ 48 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (48:ℝ) * (21.791763:ℝ)) / ((48:ℝ)^2 * (18290358817:ℝ)^48)) + 2 * (14.850192:ℝ) / (18290358817:ℝ)^(48+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 4088 / (48 * 10 ^ 12)) * (1 + 4088 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 53)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) * ((0.1591549431 + 0.000000000001) * ((1 + (48:ℝ) * (21.791763:ℝ)) / ((48:ℝ)^2 * (18290358817:ℝ)^48)) + 2 * (14.850192:ℝ) / (18290358817:ℝ)^(48+1)) * ((1 + 4088 / (48 * 10 ^ 12)) * (1 + 4088 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 53)) ≤ 0.008199 := by norm_num
  rcases le_or_gt 0 (zeroS2 48 (18290358817:ℝ)) with hz0 | hz0
  · have s1 : 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1) * (4088 / 10 ^ 12)^48) * zeroS2 48 (18290358817:ℝ) * (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) * zeroS2 48 (18290358817:ℝ) * (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) * zeroS2 48 (18290358817:ℝ) * (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) * ((0.1591549431 + 0.000000000001) * ((1 + (48:ℝ) * (21.791763:ℝ)) / ((48:ℝ)^2 * (18290358817:ℝ)^48)) + 2 * (14.850192:ℝ) / (18290358817:ℝ)^(48+1)) * (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) * ((0.1591549431 + 0.000000000001) * ((1 + (48:ℝ) * (21.791763:ℝ)) / ((48:ℝ)^2 * (18290358817:ℝ)^48)) + 2 * (14.850192:ℝ) / (18290358817:ℝ)^(48+1)) * (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((4088 / (48 * 10 ^ 12)) / 2 * (4088 / 10 ^ 12)^48) * ((0.1591549431 + 0.000000000001) * ((1 + (48:ℝ) * (21.791763:ℝ)) / ((48:ℝ)^2 * (18290358817:ℝ)^48)) + 2 * (14.850192:ℝ) / (18290358817:ℝ)^(48+1)) * ((1 + 4088 / (48 * 10 ^ 12)) * (1 + 4088 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 53)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1) * (4088 / 10 ^ 12)^48) * zeroS2 48 (18290358817:ℝ) * (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((4088 / (48 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (67709761179284917 * 10 ^ 73:ℝ) / ((Real.exp ((4088 / (48 * 10 ^ 12)) / 2) - 1) * (4088 / 10 ^ 12)^48) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 53 / (Real.exp (4088 / (48 * 10 ^ 12)) * (1 + (4088 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 54: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_54 (r : PrintedRow)
    (hr : r = ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (4311 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (4311 / (54 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 54 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 51558825223724400 * 10 ^ 87 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.004704 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_54
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((19412056863:ℝ) / (2 * π)) = Real.log 19412056863 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.851282 : ℝ) ≤ Real.log ((19412056863:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((19412056863:ℝ)/(2*π)) ≤ (21.851284 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (19412056863:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (19412056863:ℝ)) (lTl := (23.68916:ℝ)) (lTh := (23.689161:ℝ))
      (LTl := (21.851282:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (19412056863:ℝ) ≤ (14.884714 : ℝ) := by
    have h := countRem_le (T := (19412056863:ℝ)) (lTh := (23.689161:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 54 (19412056863:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (54:ℝ) * (21.851284:ℝ)) / ((54:ℝ)^2 * (19412056863:ℝ)^54)) + 2 * (14.884714:ℝ) / (19412056863:ℝ)^(54+1)) :=
    zeroS2_le (m := 54) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.884714)
      (LTh := 21.851284) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 4311 / (54 * 10 ^ 12)) * (1 + 4311 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 54)) :=
    (rpow_endpoint_le (θ := Real.exp 54) (u := (4311 / (54 * 10 ^ 12))) (δ := (4311 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 54)) (by positivity))
  have hE1 : 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1) * (4311 / 10 ^ 12)^54) ≤ 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) := by
    have h1 : ((4311 / (54 * 10 ^ 12)) / 2) ≤ Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4311 / (54 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4311 / (54 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (4311 / 10 ^ 12) ^ 54 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (51558825223724400 * 10 ^ 87:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (4311 / 10 ^ 12) ^ 54 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (54:ℝ) * (21.851284:ℝ)) / ((54:ℝ)^2 * (19412056863:ℝ)^54)) + 2 * (14.884714:ℝ) / (19412056863:ℝ)^(54+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 4311 / (54 * 10 ^ 12)) * (1 + 4311 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 54)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) * ((0.1591549431 + 0.000000000001) * ((1 + (54:ℝ) * (21.851284:ℝ)) / ((54:ℝ)^2 * (19412056863:ℝ)^54)) + 2 * (14.884714:ℝ) / (19412056863:ℝ)^(54+1)) * ((1 + 4311 / (54 * 10 ^ 12)) * (1 + 4311 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 54)) ≤ 0.004704 := by norm_num
  rcases le_or_gt 0 (zeroS2 54 (19412056863:ℝ)) with hz0 | hz0
  · have s1 : 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1) * (4311 / 10 ^ 12)^54) * zeroS2 54 (19412056863:ℝ) * (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) * zeroS2 54 (19412056863:ℝ) * (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) * zeroS2 54 (19412056863:ℝ) * (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) * ((0.1591549431 + 0.000000000001) * ((1 + (54:ℝ) * (21.851284:ℝ)) / ((54:ℝ)^2 * (19412056863:ℝ)^54)) + 2 * (14.884714:ℝ) / (19412056863:ℝ)^(54+1)) * (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) * ((0.1591549431 + 0.000000000001) * ((1 + (54:ℝ) * (21.851284:ℝ)) / ((54:ℝ)^2 * (19412056863:ℝ)^54)) + 2 * (14.884714:ℝ) / (19412056863:ℝ)^(54+1)) * (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((4311 / (54 * 10 ^ 12)) / 2 * (4311 / 10 ^ 12)^54) * ((0.1591549431 + 0.000000000001) * ((1 + (54:ℝ) * (21.851284:ℝ)) / ((54:ℝ)^2 * (19412056863:ℝ)^54)) + 2 * (14.884714:ℝ) / (19412056863:ℝ)^(54+1)) * ((1 + 4311 / (54 * 10 ^ 12)) * (1 + 4311 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 54)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1) * (4311 / 10 ^ 12)^54) * zeroS2 54 (19412056863:ℝ) * (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((4311 / (54 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (51558825223724400 * 10 ^ 87:ℝ) / ((Real.exp ((4311 / (54 * 10 ^ 12)) / 2) - 1) * (4311 / 10 ^ 12)^54) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 54 / (Real.exp (4311 / (54 * 10 ^ 12)) * (1 + (4311 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 55: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_55 (r : PrintedRow)
    (hr : r = ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (4386 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (4386 / (56 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 55 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 25406220827315102 * 10 ^ 92 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.002803 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_55
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((19757119193:ℝ) / (2 * π)) = Real.log 19757119193 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.868901 : ℝ) ≤ Real.log ((19757119193:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((19757119193:ℝ)/(2*π)) ≤ (21.868903 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (19757119193:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (19757119193:ℝ)) (lTl := (23.706779:ℝ)) (lTh := (23.70678:ℝ))
      (LTl := (21.868901:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (19757119193:ℝ) ≤ (14.894933 : ℝ) := by
    have h := countRem_le (T := (19757119193:ℝ)) (lTh := (23.70678:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 56 (19757119193:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (56:ℝ) * (21.868903:ℝ)) / ((56:ℝ)^2 * (19757119193:ℝ)^56)) + 2 * (14.894933:ℝ) / (19757119193:ℝ)^(56+1)) :=
    zeroS2_le (m := 56) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.894933)
      (LTh := 21.868903) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 4386 / (56 * 10 ^ 12)) * (1 + 4386 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 55)) :=
    (rpow_endpoint_le (θ := Real.exp 55) (u := (4386 / (56 * 10 ^ 12))) (δ := (4386 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 55)) (by positivity))
  have hE1 : 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1) * (4386 / 10 ^ 12)^56) ≤ 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) := by
    have h1 : ((4386 / (56 * 10 ^ 12)) / 2) ≤ Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4386 / (56 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4386 / (56 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (4386 / 10 ^ 12) ^ 56 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (25406220827315102 * 10 ^ 92:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (4386 / 10 ^ 12) ^ 56 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (56:ℝ) * (21.868903:ℝ)) / ((56:ℝ)^2 * (19757119193:ℝ)^56)) + 2 * (14.894933:ℝ) / (19757119193:ℝ)^(56+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 4386 / (56 * 10 ^ 12)) * (1 + 4386 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 55)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) * ((0.1591549431 + 0.000000000001) * ((1 + (56:ℝ) * (21.868903:ℝ)) / ((56:ℝ)^2 * (19757119193:ℝ)^56)) + 2 * (14.894933:ℝ) / (19757119193:ℝ)^(56+1)) * ((1 + 4386 / (56 * 10 ^ 12)) * (1 + 4386 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 55)) ≤ 0.002803 := by norm_num
  rcases le_or_gt 0 (zeroS2 56 (19757119193:ℝ)) with hz0 | hz0
  · have s1 : 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1) * (4386 / 10 ^ 12)^56) * zeroS2 56 (19757119193:ℝ) * (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) * zeroS2 56 (19757119193:ℝ) * (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) * zeroS2 56 (19757119193:ℝ) * (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) * ((0.1591549431 + 0.000000000001) * ((1 + (56:ℝ) * (21.868903:ℝ)) / ((56:ℝ)^2 * (19757119193:ℝ)^56)) + 2 * (14.894933:ℝ) / (19757119193:ℝ)^(56+1)) * (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) * ((0.1591549431 + 0.000000000001) * ((1 + (56:ℝ) * (21.868903:ℝ)) / ((56:ℝ)^2 * (19757119193:ℝ)^56)) + 2 * (14.894933:ℝ) / (19757119193:ℝ)^(56+1)) * (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((4386 / (56 * 10 ^ 12)) / 2 * (4386 / 10 ^ 12)^56) * ((0.1591549431 + 0.000000000001) * ((1 + (56:ℝ) * (21.868903:ℝ)) / ((56:ℝ)^2 * (19757119193:ℝ)^56)) + 2 * (14.894933:ℝ) / (19757119193:ℝ)^(56+1)) * ((1 + 4386 / (56 * 10 ^ 12)) * (1 + 4386 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 55)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1) * (4386 / 10 ^ 12)^56) * zeroS2 56 (19757119193:ℝ) * (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((4386 / (56 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (25406220827315102 * 10 ^ 92:ℝ) / ((Real.exp ((4386 / (56 * 10 ^ 12)) / 2) - 1) * (4386 / 10 ^ 12)^56) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 55 / (Real.exp (4386 / (56 * 10 ^ 12)) * (1 + (4386 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 56: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_56 (r : PrintedRow)
    (hr : r = ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (4508 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (4508 / (59 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 56 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 31712366314170182 * 10 ^ 99 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.001652 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_56
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((20210075547:ℝ) / (2 * π)) = Real.log 20210075547 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.891569 : ℝ) ≤ Real.log ((20210075547:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((20210075547:ℝ)/(2*π)) ≤ (21.891571 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (20210075547:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (20210075547:ℝ)) (lTl := (23.729447:ℝ)) (lTh := (23.729448:ℝ))
      (LTl := (21.891569:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (20210075547:ℝ) ≤ (14.90808 : ℝ) := by
    have h := countRem_le (T := (20210075547:ℝ)) (lTh := (23.729448:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 59 (20210075547:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.891571:ℝ)) / ((59:ℝ)^2 * (20210075547:ℝ)^59)) + 2 * (14.90808:ℝ) / (20210075547:ℝ)^(59+1)) :=
    zeroS2_le (m := 59) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.90808)
      (LTh := 21.891571) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 4508 / (59 * 10 ^ 12)) * (1 + 4508 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 56)) :=
    (rpow_endpoint_le (θ := Real.exp 56) (u := (4508 / (59 * 10 ^ 12))) (δ := (4508 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 56)) (by positivity))
  have hE1 : 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1) * (4508 / 10 ^ 12)^59) ≤ 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) := by
    have h1 : ((4508 / (59 * 10 ^ 12)) / 2) ≤ Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4508 / (59 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4508 / (59 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (4508 / 10 ^ 12) ^ 59 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (31712366314170182 * 10 ^ 99:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (4508 / 10 ^ 12) ^ 59 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.891571:ℝ)) / ((59:ℝ)^2 * (20210075547:ℝ)^59)) + 2 * (14.90808:ℝ) / (20210075547:ℝ)^(59+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 4508 / (59 * 10 ^ 12)) * (1 + 4508 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 56)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.891571:ℝ)) / ((59:ℝ)^2 * (20210075547:ℝ)^59)) + 2 * (14.90808:ℝ) / (20210075547:ℝ)^(59+1)) * ((1 + 4508 / (59 * 10 ^ 12)) * (1 + 4508 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 56)) ≤ 0.001652 := by norm_num
  rcases le_or_gt 0 (zeroS2 59 (20210075547:ℝ)) with hz0 | hz0
  · have s1 : 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1) * (4508 / 10 ^ 12)^59) * zeroS2 59 (20210075547:ℝ) * (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) * zeroS2 59 (20210075547:ℝ) * (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) * zeroS2 59 (20210075547:ℝ) * (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.891571:ℝ)) / ((59:ℝ)^2 * (20210075547:ℝ)^59)) + 2 * (14.90808:ℝ) / (20210075547:ℝ)^(59+1)) * (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.891571:ℝ)) / ((59:ℝ)^2 * (20210075547:ℝ)^59)) + 2 * (14.90808:ℝ) / (20210075547:ℝ)^(59+1)) * (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((4508 / (59 * 10 ^ 12)) / 2 * (4508 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.891571:ℝ)) / ((59:ℝ)^2 * (20210075547:ℝ)^59)) + 2 * (14.90808:ℝ) / (20210075547:ℝ)^(59+1)) * ((1 + 4508 / (59 * 10 ^ 12)) * (1 + 4508 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 56)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1) * (4508 / 10 ^ 12)^59) * zeroS2 59 (20210075547:ℝ) * (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((4508 / (59 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (31712366314170182 * 10 ^ 99:ℝ) / ((Real.exp ((4508 / (59 * 10 ^ 12)) / 2) - 1) * (4508 / 10 ^ 12)^59) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 56 / (Real.exp (4508 / (59 * 10 ^ 12)) * (1 + (4508 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]

/-- Display 2.58 at Table 2 row 57: the Sigma2 budget with the true derivative mass. -/
private theorem b2_row_57 (r : PrintedRow)
    (hr : r = ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  have hδ : (r.deltaQ : ℝ) = (4506 / 10 ^ 12) := by
    rw [hr]
    simp only [PrintedRow.deltaQ]
    push_cast
    norm_num
  have hu : (r.uQ : ℝ) = (4506 / (59 * 10 ^ 12)) := by
    rw [hr]
    simp only [PrintedRow.uQ, PrintedRow.deltaQ]
    push_cast
    norm_num
  have hth : r.threshold = Real.exp 57 := by
    rw [hr]
    simp only [PrintedRow.threshold, evenBase]
    norm_num
  have hXv : rowEndpointX r = (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) := by
    rw [rowEndpointX, hth, hu, hδ]
  have hFl : envelopeFLowS3 r.logIndex = 31712366312267440 * 10 ^ 99 := by
    rw [hr]
    simp only [envelopeFLowS3]
  have hBu : envelopeB2BudgetS1k r.logIndex = 0.001003 := by
    rw [hr]
    simp only [envelopeB2BudgetS1k]
  rw [hXv, hu, hδ, hFl, hBu, hr]
  obtain ⟨hlogl, hlogh⟩ := log_height_57
  obtain ⟨hp2l, hp2h⟩ := log_two_pi_bounds
  have hlogdiv : Real.log ((20219045843:ℝ) / (2 * π)) = Real.log 20219045843 - Real.log (2*π) := by
    rw [Real.log_div (by norm_num) (by positivity)]
  have hLTl : (21.892012 : ℝ) ≤ Real.log ((20219045843:ℝ)/(2*π)) := by rw [hlogdiv]; linarith
  have hLTh : Real.log ((20219045843:ℝ)/(2*π)) ≤ (21.892014 : ℝ) := by rw [hlogdiv]; linarith
  have hq : countQ (20219045843:ℝ) ≤ (0.000000000001 : ℝ) := by
    have h := countQ_le (T := (20219045843:ℝ)) (lTl := (23.72989:ℝ)) (lTh := (23.729891:ℝ))
      (LTl := (21.892012:ℝ)) (by norm_num) (by norm_num) (by norm_num)
      (by linarith) (by linarith) (by linarith)
    exact h.trans (by norm_num)
  have hR : countRemainder (20219045843:ℝ) ≤ (14.908337 : ℝ) := by
    have h := countRem_le (T := (20219045843:ℝ)) (lTh := (23.729891:ℝ)) (by norm_num) (by linarith)
    exact h.trans (by norm_num)
  have hzs : zeroS2 59 (20219045843:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.892014:ℝ)) / ((59:ℝ)^2 * (20219045843:ℝ)^59)) + 2 * (14.908337:ℝ) / (20219045843:ℝ)^(59+1)) :=
    zeroS2_le (m := 59) (C := 0.1591549431) (qT := 0.000000000001) (R := 14.908337)
      (LTh := 21.892014) (by norm_num) (by norm_num) (by linarith) (by linarith)
      inv_two_pi_le hq hR (by linarith) (by norm_num)
  have hrpow : (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ ((1 + 4506 / (59 * 10 ^ 12)) * (1 + 4506 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 57)) :=
    (rpow_endpoint_le (θ := Real.exp 57) (u := (4506 / (59 * 10 ^ 12))) (δ := (4506 / 10 ^ 12)) (by positivity) (by norm_num) (by norm_num)
      (by norm_num)).trans
      (mul_le_mul_of_nonneg_left (inv_sqrt_exp_le (li := 57)) (by positivity))
  have hE1 : 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1) * (4506 / 10 ^ 12)^59) ≤ 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) := by
    have h1 : ((4506 / (59 * 10 ^ 12)) / 2) ≤ Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4506 / (59 * 10 ^ 12)) / 2)]
    have hd1 : (0:ℝ) < Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1 := by
      linarith [Real.add_one_le_exp ((4506 / (59 * 10 ^ 12)) / 2)]
    have hd2 : (0:ℝ) < (4506 / 10 ^ 12) ^ 59 := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he : (0:ℝ) ≤ (31712366312267440 * 10 ^ 99:ℝ) := by norm_num
    have hd0 : (0:ℝ) ≤ (4506 / 10 ^ 12) ^ 59 := hd2.le
    nlinarith [h1, hd0, he]
  have hK0 : (0:ℝ) ≤ 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) := by positivity
  have hSb0 : (0:ℝ) ≤ ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.892014:ℝ)) / ((59:ℝ)^2 * (20219045843:ℝ)^59)) + 2 * (14.908337:ℝ) / (20219045843:ℝ)^(59+1)) := by positivity
  have hs0 : (0:ℝ) ≤ ((1 + 4506 / (59 * 10 ^ 12)) * (1 + 4506 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 57)) := by positivity
  have hX0 : (0:ℝ) ≤ (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_nonneg (by positivity) _
  have hfin : 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.892014:ℝ)) / ((59:ℝ)^2 * (20219045843:ℝ)^59)) + 2 * (14.908337:ℝ) / (20219045843:ℝ)^(59+1)) * ((1 + 4506 / (59 * 10 ^ 12)) * (1 + 4506 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 57)) ≤ 0.001003 := by norm_num
  rcases le_or_gt 0 (zeroS2 59 (20219045843:ℝ)) with hz0 | hz0
  · have s1 : 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1) * (4506 / 10 ^ 12)^59) * zeroS2 59 (20219045843:ℝ) * (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤
        2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) * zeroS2 59 (20219045843:ℝ) * (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_right hE1 hz0
    have s2 : 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) * zeroS2 59 (20219045843:ℝ) * (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.892014:ℝ)) / ((59:ℝ)^2 * (20219045843:ℝ)^59)) + 2 * (14.908337:ℝ) / (20219045843:ℝ)^(59+1)) * (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      exact mul_le_mul_of_nonneg_left hzs hK0
    have s3 : 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.892014:ℝ)) / ((59:ℝ)^2 * (20219045843:ℝ)^59)) + 2 * (14.908337:ℝ) / (20219045843:ℝ)^(59+1)) * (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) ≤ 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((4506 / (59 * 10 ^ 12)) / 2 * (4506 / 10 ^ 12)^59) * ((0.1591549431 + 0.000000000001) * ((1 + (59:ℝ) * (21.892014:ℝ)) / ((59:ℝ)^2 * (20219045843:ℝ)^59)) + 2 * (14.908337:ℝ) / (20219045843:ℝ)^(59+1)) * ((1 + 4506 / (59 * 10 ^ 12)) * (1 + 4506 / 10 ^ 12) * ((0.606530660 : ℝ) ^ 57)) :=
      mul_le_mul_of_nonneg_left hrpow (mul_nonneg hK0 hSb0)
    linarith [s1, s2, s3, hfin]
  · have hneg : 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1) * (4506 / 10 ^ 12)^59) * zeroS2 59 (20219045843:ℝ) * (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) < 0 := by
      have hd1 : (0:ℝ) < Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1 := by
        linarith [Real.add_one_le_exp ((4506 / (59 * 10 ^ 12)) / 2)]
      have h1 : (0:ℝ) < 2 * (31712366312267440 * 10 ^ 99:ℝ) / ((Real.exp ((4506 / (59 * 10 ^ 12)) / 2) - 1) * (4506 / 10 ^ 12)^59) := by
        apply div_pos (by norm_num)
        exact mul_pos hd1 (by positivity)
      have h2 : (0:ℝ) < (Real.exp 57 / (Real.exp (4506 / (59 * 10 ^ 12)) * (1 + (4506 / 10 ^ 12)))) ^ (-(1/2) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hz0) h2
    linarith [hneg, hfin, hK0, hSb0, hs0]


/-- LEAF: page 5 display 2.21 and page 9 display 2.58, the factor F of B2: the normalized
weighted L1 mass higherFactor m delta of the m-th derivative of the weight (4 t (1 - t))^m is at
most the mpmath value envelopeFLowS3 at the m and delta of each of the sixteen rows of log index
at most 57 of Table 2 on page 13. The in-tree bound higher_factor_bound by Cauchy-Schwarz,
lambdaHigher, is too large by the factor about 1/0.860, so this needs the true integral, for
example by the sign pattern of the m-th derivative between its m simple roots. Class HARD. -/
theorem envelope_F_low_S3 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex := by
  sorry

/-- LEAF: page 6 display 2.41 and page 9 display 2.58 at the row data: with F replaced by
envelopeFLowS3, B2 X^(-1/2) = 2 F / ((e^(u/2) - 1) delta^m) S2(T1) X^(-1/2) at the row endpoint X
is at most the Sigma2 budget, on the sixteen rows of log index at most 57 of Table 2 on page 13.
Uncertified mpmath relative margins 4.2e-7 on row 45 to 7.2e-4 on row 57. Class MEDIUM. -/
theorem envelope_B2_numeric_low_S3 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    2 * envelopeFLowS3 r.logIndex / ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) *
        zeroS2 r.m (r.height : ℝ) * rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      envelopeB2BudgetS1k r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b2_row_0 _ rfl
  · exact b2_row_43 _ rfl
  · exact b2_row_44 _ rfl
  · exact b2_row_45 _ rfl
  · exact b2_row_46 _ rfl
  · exact b2_row_47 _ rfl
  · exact b2_row_48 _ rfl
  · exact b2_row_49 _ rfl
  · exact b2_row_50 _ rfl
  · exact b2_row_51 _ rfl
  · exact b2_row_52 _ rfl
  · exact b2_row_53 _ rfl
  · exact b2_row_54 _ rfl
  · exact b2_row_55 _ rfl
  · exact b2_row_56 _ rfl
  · exact b2_row_57 _ rfl
  all_goals (exfalso; norm_num at hlow)


/-- Assembly: the exact statement of envelope_sigma2_low_S1k from the proved analytic part
sigma2_smoothing_sum_le_S3, the leaves envelope_F_low_S3 and envelope_B2_numeric_low_S3, and the
cited leaves verified_height_three_e12_S10 and published_zero_count already on the chain. -/
theorem envelope_sigma2_low_split_S3 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  classical
  obtain ⟨hm, -, -, -, -, -, hT0, hTH, -⟩ := tableTwo_parameters r hr
  obtain ⟨hδ, hu, -⟩ := row_reals_S10f hr
  have hX : 0 < rowEndpointX r := by
    have hth : 0 < r.threshold := by
      unfold PrintedRow.threshold
      split_ifs
      · norm_num [evenBase]
      · exact Real.exp_pos _
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hT0' : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hT0.le
  have hTH' : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hTH.le
  have hfil : s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) =
      s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000) :=
    Finset.filter_congr (fun ρ _ => by rw [not_le])
  rw [hfil]
  have h1 := sigma2_smoothing_sum_le_S3 hm hδ hu hX.le hT0' hTH' published_zero_count s
  have hS2 : 0 ≤ zeroS2 r.m (r.height : ℝ) := by
    refine le_trans ?_ (Task399.power_interval_S1k hm hT0' hTH' published_zero_count)
    unfold positiveZeroSum
    refine tsum_nonneg (fun ρ => ?_)
    by_cases hp : 0 < (ρ : ℂ).im
    · rw [if_pos hp]
      refine mul_nonneg (by positivity) ?_
      dsimp only
      split_ifs
      · exact div_nonneg zero_le_one (pow_pos hp _).le
      · exact le_refl 0
    · rw [if_neg hp]
  have he : 0 < Real.exp ((r.uQ : ℝ) / 2) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hD : 0 < (Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m :=
    mul_pos he (pow_pos hδ _)
  have hXh : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX.le _
  have hF := envelope_F_low_S3 hr hlow
  refine h1.trans (le_trans ?_ (envelope_B2_numeric_low_S3 hr hlow))
  have hstep : 2 * higherFactor r.m (r.deltaQ : ℝ) /
      ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) ≤
      2 * envelopeFLowS3 r.logIndex /
      ((Real.exp ((r.uQ : ℝ) / 2) - 1) * (r.deltaQ : ℝ) ^ r.m) :=
    div_le_div_of_nonneg_right (by linarith) hD.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep hS2) hXh

end LeanLab.KadiriLumley2014.Task92
