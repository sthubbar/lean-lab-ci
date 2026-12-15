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


private theorem unitWeight_rodrigues_S3 (m : ℕ) (t : ℝ) :
    (Polynomial.derivative^[m] (unitWeightPoly m)).eval t =
      (m.factorial : ℝ) *
        ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t := by
  have h := congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom ℝ)).eval t)
    (Polynomial.factorial_mul_shiftedLegendre_eq m)
  rw [← Polynomial.iterate_derivative_map] at h
  simpa [unitWeightPoly] using h.symm

private theorem weight_rodrigues_S3 (m : ℕ) (t : ℝ) :
    iteratedDeriv m (weight m) t =
      (4 : ℝ) ^ m * m.factorial *
        ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t := by
  have heq : weight m = fun t : ℝ => (4 : ℝ) ^ m * (unitWeightPoly m).eval t := by
    funext t
    simp only [weight, unitWeightPoly, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one, mul_pow]
    ring
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_eval]
  change (4 : ℝ) ^ m * (Polynomial.derivative^[m] (unitWeightPoly m)).eval t = _
  rw [unitWeight_rodrigues_S3]
  ring

private theorem higherFactor_eq_shiftedLegendre_integral_S3 (m : ℕ) (δ : ℝ) :
    higherFactor m δ = (4 : ℝ) ^ m * m.factorial *
      (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) *
        |((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t|) /
      (∫ t in (0 : ℝ)..1, weight m t) := by
  have hfactor : (0 : ℝ) ≤ (4 : ℝ) ^ m * m.factorial := by positivity
  have heq : (fun t : ℝ => (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t|) =
      fun t => ((4 : ℝ) ^ m * m.factorial) *
        ((1 + δ * t) ^ (m + 1) *
          |((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t|) := by
    funext t
    rw [weight_rodrigues_S3, abs_mul, abs_of_nonneg hfactor]
    ring
  unfold higherFactor
  rw [heq, intervalIntegral.integral_const_mul]

private theorem legendre_coefficient_sum_S3 (m : ℕ) (t : ℝ) :
    ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t =
      ∑ k ∈ Finset.range (m + 1),
        (((-1 : ℚ)^k * m.choose k * (m + k).choose m : ℚ) : ℝ) * t^k := by
  simp [Polynomial.shiftedLegendre, Polynomial.map_sum, Polynomial.eval_finsetSum]

private theorem eval_mulRoot_S3 (r : ℚ) (cs : List ℚ) (t : ℝ) :
    (let cs' : List ℚ := List.ofFn fun i : Fin (cs.length + 1) =>
        r * cs.getD i.val 0 - if i.val = 0 then 0 else cs.getD (i.val - 1) 0
     ∑ i ∈ Finset.range cs'.length, (cs'.getD i 0 : ℝ) * t ^ i) =
      ((r : ℝ) - t) * (∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) * t ^ i) := by
  dsimp only
  have hlen : (List.ofFn (fun i : Fin (cs.length + 1) =>
      r * cs.getD i.val 0 - if i.val = 0 then 0 else cs.getD (i.val - 1) 0)).length =
      cs.length + 1 := by simp
  rw [hlen]
  have hget (i : ℕ) (hi : i < cs.length + 1) :
      (List.ofFn (fun k : Fin (cs.length + 1) =>
        r * cs.getD k.val 0 - if k.val = 0 then 0 else cs.getD (k.val - 1) 0)).getD i 0 =
        r * cs.getD i 0 - (if i = 0 then 0 else cs.getD (i - 1) 0) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hi, Option.getD_some]
  calc
    (∑ i ∈ Finset.range (cs.length + 1),
        ((List.ofFn (fun k : Fin (cs.length + 1) =>
          r * cs.getD k.val 0 - if k.val = 0 then 0 else cs.getD (k.val - 1) 0)).getD i 0 : ℝ) * t ^ i)
        = ∑ i ∈ Finset.range (cs.length + 1),
          ((r : ℝ) * (cs.getD i 0 : ℝ) * t ^ i -
            (if i = 0 then 0 else (cs.getD (i - 1) 0 : ℝ)) * t ^ i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hget i (Finset.mem_range.mp hi)]
      push_cast
      split_ifs <;> push_cast <;> ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.add_one_sub_one, Nat.succ_ne_zero, ite_false, ite_true, zero_mul, add_zero]
      have hz : cs.getD cs.length 0 = 0 := by simp [List.getD_eq_getElem?_getD]
      rw [hz]
      push_cast
      simp only [mul_zero, zero_mul, add_zero, pow_succ]
      simp_rw [mul_assoc (r : ℝ), ← mul_assoc (cs.getD _ 0 : ℝ)]
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      ring

private theorem rootCoefficients_spec_S3 (a : ℕ → ℚ) (scale : ℚ) (m : ℕ) :
    (let cs : List ℚ := (List.range m).foldl
      (fun cs j => List.ofFn fun i : Fin (cs.length + 1) =>
        a (j + 1) * cs.getD i.val 0 - if i.val = 0 then 0 else cs.getD (i.val - 1) 0)
      [scale]
     cs.length = m + 1 ∧
     ∀ t : ℝ, (∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * t ^ k) =
       (scale : ℝ) * ∏ j ∈ Finset.range m, ((a (j + 1) : ℝ) - t)) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only at ih ⊢
    constructor
    · simp only [List.length_ofFn]
      exact congrArg (fun n => n + 1) ih.1 |> fun h => by omega
    · intro t
      rw [eval_mulRoot_S3, ih.2 t, Finset.prod_range_succ]
      ring

private theorem signed_piece_bound_S3 {p w F : ℝ → ℝ} {a b ε s : ℝ} (hab : a ≤ b)
    (hp : Continuous p) (hw : Continuous w) (hε : 0 ≤ ε) (hs : s = 1 ∨ s = -1)
    (hw2 : ∀ t ∈ Icc a b, 0 ≤ w t ∧ w t ≤ 2)
    (hsg : ∀ t ∈ Icc a b, -ε ≤ s * p t)
    (hF : ∀ t, HasDerivAt F (w t * p t) t) :
    (∫ t in a..b, w t * |p t|) ≤ s * (F b - F a) + 4 * ε * (b - a) := by
  have hc : Continuous (fun t => w t * p t) := hw.mul hp
  have hsc : Continuous (fun t => s * (w t * p t)) := continuous_const.mul hc
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun t _ => hF t) (hc.intervalIntegrable _ _)
  calc
    _ ≤ ∫ t in a..b, s * (w t * p t) + 4 * ε := by
      apply intervalIntegral.integral_mono_on hab ((hw.mul hp.abs).intervalIntegrable _ _)
        (((continuous_const.mul hc).add continuous_const).intervalIntegrable _ _)
      intro t ht
      obtain ⟨hw0, hw'⟩ := hw2 t ht
      have h := hsg t ht
      have ha : |p t| ≤ s * p t + 2 * ε := by
        rw [abs_le]
        rcases hs with rfl | rfl <;> constructor <;> linarith
      change w t * |p t| ≤ s * (w t * p t) + 4 * ε
      nlinarith only [mul_le_mul_of_nonneg_left ha hw0, mul_le_mul_of_nonneg_right hw' hε]
    _ = _ := by
      rw [intervalIntegral.integral_add (hsc.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul, hInt,
        intervalIntegral.integral_const]
      simp [smul_eq_mul, mul_comm]

private theorem weightedPrimitive_hasDerivAt_S3 (m : ℕ) (δ t : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (((-1 : ℚ)^i * m.choose i * (m + i).choose m : ℚ) : ℝ) *
        (m + 1).choose j * δ ^ j / ((i + j + 1 : ℕ) : ℝ) * x ^ (i + j + 1))
      ((1 + δ * t) ^ (m + 1) *
        ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t) t := by
  let C (i j : ℕ) := (((-1 : ℚ)^i * m.choose i * (m + i).choose m : ℚ) : ℝ) *
    (m + 1).choose j * δ ^ j
  have h (i j : ℕ) : HasDerivAt (fun x : ℝ => C i j / ((i + j + 1 : ℕ) : ℝ) * x ^ (i + j + 1))
      (C i j * t ^ (i + j)) t := by
    convert (hasDerivAt_pow (i + j + 1) t).const_mul (C i j / ((i + j + 1 : ℕ) : ℝ)) using 1
    simp only [Nat.add_one_sub_one]
    field_simp
  have hs := HasDerivAt.fun_sum (u := Finset.range (m + 1)) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.range (m + 2)) (fun j _ => h i j))
  convert hs using 1 <;> try rfl
  rw [legendre_coefficient_sum_S3, add_comm 1 _, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [one_pow, mul_one, mul_pow, pow_add, C]
  ring

private theorem legendre_approximation_S3 {m : ℕ} {a : ℕ → ℚ} {scale ε : ℚ} {cs : List ℚ}
    (hlencs : cs.length = m + 1)
    (hevalcs : ∀ t : ℝ, (∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * t ^ k) =
      (scale : ℝ) * ∏ k ∈ Finset.range m, ((a (k + 1) : ℝ) - t))
    (he : ∑ k ∈ Finset.range (m + 1),
      |(-1 : ℚ)^k * m.choose k * (m + k).choose m - cs.getD k 0| ≤ ε)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t -
      (scale : ℝ) * ∏ k ∈ Finset.range m, ((a (k + 1) : ℝ) - t)| ≤ (ε : ℝ) := by
  let C : ℕ → ℝ := fun k => (-1 : ℝ)^k * (m.choose k : ℝ) * ((m + k).choose m : ℝ)
  have hCS : ∑ k ∈ Finset.range (m + 1),
      (((-1 : ℚ)^k * m.choose k * (m + k).choose m : ℚ) : ℝ) * t ^ k =
      ∑ k ∈ Finset.range (m + 1), C k * t ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    dsimp [C]
    push_cast
    ring
  rw [legendre_coefficient_sum_S3, hCS, ← hevalcs t, hlencs]
  have hreal := (Rat.cast_le (K := ℝ)).mpr he
  push_cast at hreal
  calc |(∑ k ∈ Finset.range (m + 1), C k * t ^ k) -
      (∑ k ∈ Finset.range (m + 1), (cs.getD k 0 : ℝ) * t ^ k)|
      = |∑ k ∈ Finset.range (m + 1),
          (C k - (cs.getD k 0 : ℝ)) * t ^ k| := by
        congr 1
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          |C k - (cs.getD k 0 : ℝ)| * |t ^ k| := by
        simpa only [abs_mul] using
          Finset.abs_sum_le_sum_abs (fun k => (C k - (cs.getD k 0 : ℝ)) * t ^ k) (Finset.range (m + 1))
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          |C k - (cs.getD k 0 : ℝ)| := by
        apply Finset.sum_le_sum
        intro k _
        have htabs : |t ^ k| ≤ 1 := by
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg t) (by rw [abs_of_nonneg ht.1]; exact ht.2)
        exact mul_le_of_le_one_right (abs_nonneg _) htabs
    _ ≤ (ε : ℝ) := by
        simpa only [C] using hreal

private theorem product_sign_on_piece_S3 {m i : ℕ} (hi : i ≤ m) {a : ℕ → ℚ} (ha : Monotone a)
    {t : ℝ} (ht : (a i : ℝ) ≤ t ∧ t ≤ (a (i + 1) : ℝ)) :
    0 ≤ (-1 : ℝ)^i * ∏ j ∈ Finset.range m, ((a (j + 1) : ℝ) - t) := by
  let f (j : ℕ) := (a (j + 1) : ℝ) - t
  have he : (∏ j ∈ Finset.range m, f j) =
      (∏ j ∈ Finset.range i, f j) * ∏ j ∈ Finset.range (m-i), f (i + j) := by
    simpa [Nat.add_sub_of_le hi] using Finset.prod_range_add f i (m-i)
  change 0 ≤ (-1 : ℝ)^i * ∏ j ∈ Finset.range m, f j
  rw [he, ← mul_assoc]
  apply mul_nonneg
  · rw [show (-1 : ℝ)^i = ∏ _j ∈ Finset.range i, (-1 : ℝ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_nonneg
    intro j hj
    have hj' : j + 1 ≤ i := by simpa using Finset.mem_range.mp hj
    have hle : (a (j + 1) : ℝ) ≤ a i := by exact_mod_cast ha hj'
    dsimp [f]
    linarith [ht.1]
  · apply Finset.prod_nonneg
    intro j _
    have hle : (a (i + 1) : ℝ) ≤ a (i + j + 1) := by exact_mod_cast ha (by omega : i + 1 ≤ i + j + 1)
    exact sub_nonneg.mpr (ht.2.trans hle)

private theorem higherFactor_of_rational_cuts_S3
    (m : ℕ) (δ scale ε cap : ℚ) (a : ℕ → ℚ) (cs : List ℚ)
    (WQ : ℚ → ℚ) (WR : ℝ → ℝ)
    (hm : Monotone a) (h0 : a 0 = 0) (h1 : a (m + 1) = 1)
    (hδ : 0 ≤ δ) (hs : 0 ≤ scale) (hε : 0 ≤ ε) (hw2 : (1 + δ) ^ (m + 1) ≤ 2)
    (hlencs : cs.length = m + 1)
    (hevalcs : ∀ t : ℝ, (∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * t ^ k) =
      (scale : ℝ) * ∏ k ∈ Finset.range m, ((a (k + 1) : ℝ) - t))
    (herr : ∑ k ∈ Finset.range (m + 1),
      |(-1 : ℚ)^k * m.choose k * (m + k).choose m - cs.getD k 0| ≤ ε)
    (hWderiv : ∀ t : ℝ, HasDerivAt WR
      ((1 + (δ : ℝ) * t) ^ (m + 1) *
        ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t) t)
    (hWQ : ∀ q : ℚ, WR (q : ℝ) = (WQ q : ℝ))
    (hbudget : ((2 * m + 1).factorial : ℚ) / m.factorial *
      ∑ i ∈ Finset.range (m + 1), ((-1 : ℚ)^i *
        (WQ (a (i + 1)) - WQ (a i)) +
        4 * ε * (a (i + 1) - a i)) ≤ cap) :
    higherFactor m (δ : ℝ) ≤ (cap : ℝ) := by
  let P : ℝ → ℝ := fun t => ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t
  let w (t : ℝ) := (1 + (δ : ℝ)*t)^(m+1)
  let A (i : ℕ) : ℝ := a i
  have hA : Monotone A := fun i j h => by dsimp [A]; exact_mod_cast hm h
  have hA0 : A 0 = 0 := by simp [A, h0]
  have hA1 : A (m+1) = 1 := by simp [A, h1]
  have hd : (0 : ℝ) ≤ δ := by exact_mod_cast hδ
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hp : Continuous P := Polynomial.continuous _
  have hi (i : ℕ) (him : i ≤ m) :
      (∫ t in A i..A (i+1), w t * |P t|) ≤
        (-1 : ℝ)^i * (WR (A (i+1)) - WR (A i)) + 4 * (ε : ℝ) * (A (i+1) - A i) := by
    have hsign := neg_one_pow_eq_or ℝ i
    apply signed_piece_bound_S3 (hA (by omega)) hp hw (by exact_mod_cast hε) hsign _ _ hWderiv
    · intro t ht
      have ht0 : 0 ≤ t := hA0 ▸ (hA (Nat.zero_le i)).trans ht.1
      have ht1 : t ≤ 1 := hA1 ▸ ht.2.trans (hA (by omega : i+1 ≤ m+1))
      have hn : 0 ≤ 1 + (δ : ℝ)*t := by positivity
      refine ⟨pow_nonneg hn _, (pow_le_pow_left₀ hn (b := 1 + (δ : ℝ)) ?_ _).trans (by exact_mod_cast hw2)⟩
      linarith [mul_le_of_le_one_right hd ht1]
    · intro t ht
      have ht0 : 0 ≤ t := hA0 ▸ (hA (Nat.zero_le i)).trans ht.1
      have ht1 : t ≤ 1 := hA1 ▸ ht.2.trans (hA (by omega : i+1 ≤ m+1))
      have he := abs_le.mp (legendre_approximation_S3 hlencs hevalcs herr ⟨ht0, ht1⟩)
      have hprod := product_sign_on_piece_S3 him hm ht
      have hmul := mul_nonneg (by exact_mod_cast hs : (0 : ℝ) ≤ scale) hprod
      rcases hsign with h | h <;> rw [h] at hmul ⊢ <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.range (m+1))
    (fun i hi' => hi i (by simpa using Finset.mem_range.mp hi'))
  have hc : Continuous (fun t => w t * |P t|) := hw.mul hp.abs
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ =>
    hc.intervalIntegrable (A i) (A (i+1))), hA0, hA1] at hsum
  have hnorm : higherFactor m (δ : ℝ) = ((2*m+1).factorial : ℝ)/m.factorial *
      (∫ t in (0 : ℝ)..1, w t * |P t|) := by
    rw [higherFactor_eq_shiftedLegendre_integral_S3, weight_mass]
    rw [show (4 : ℝ)^m = 2^(2*m) by rw [pow_mul]; norm_num]
    dsimp only [w, P]
    field_simp
  have hcastQ : ((∑ i ∈ Finset.range (m + 1), ((-1 : ℚ)^i *
        (WQ (a (i + 1)) - WQ (a i)) + 4 * ε * (a (i + 1) - a i)) : ℚ) : ℝ) =
      ∑ i ∈ Finset.range (m + 1), ((-1 : ℝ)^i *
        (WR (A (i + 1)) - WR (A i)) + 4 * (ε : ℝ) * (A (i + 1) - A i)) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    have hW1 : WR (A (i+1)) = (WQ (a (i+1)) : ℝ) := by dsimp [A]; exact hWQ (a (i+1))
    have hW0 : WR (A i) = (WQ (a i) : ℝ) := by dsimp [A]; exact hWQ (a i)
    rw [hW1, hW0]
  have hb := (Rat.cast_le (K := ℝ)).mpr hbudget
  rw [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, hcastQ] at hb
  rw [hnorm]
  calc ((2*m+1).factorial : ℝ)/m.factorial * (∫ t in (0:ℝ)..1, w t * |P t|)
      ≤ ((2*m+1).factorial : ℝ)/m.factorial *
          (∑ i ∈ Finset.range (m + 1), ((-1 : ℝ)^i * (WR (A (i + 1)) - WR (A i)) + 4 * (ε : ℝ) * (A (i + 1) - A i))) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (cap : ℝ) := hb

private theorem weightedPrimitive_scaled_S3 (m d S n D : ℕ) (hS : 0 < S) (hD : 0 < D) :
    let WPQ : ℚ → ℚ := fun x => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      ((-1 : ℚ)^i * m.choose i * (m + i).choose m * (m + 1).choose j * (d / S : ℚ)^j /
        ((i + j + 1 : ℕ) : ℚ)) * x ^ (i + j + 1)
    let PN : ℤ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * m.choose i * (m + i).choose m * (m + 1).choose j *
        d ^ j * S ^ (m + 1 - j) * n ^ (i + j + 1) * D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ)
    let PD : ℕ := S ^ (m + 1) * D ^ (2 * m + 2) * (2 * m + 2).factorial
    WPQ ((n : ℚ) / D) = (PN : ℚ) / (PD : ℚ) := by
  dsimp only
  have hs : (S : ℚ) ≠ 0 := by exact_mod_cast hS.ne'
  have hd : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hden : ((S ^ (m + 1) * D ^ (2 * m + 2) * (2 * m + 2).factorial : ℕ) : ℚ) ≠ 0 := by
    positivity
  rw [eq_div_iff hden]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg, Int.cast_one]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ m+1 := by have := Finset.mem_range.mp hj; omega
  have hij : i+j+1 ≤ 2*m+2 := by have := Finset.mem_range.mp hi; omega
  have hjd := Nat.dvd_factorial (by omega : 0 < i+j+1) hij
  have hsj : (S : ℚ)^(m+1) = S^j * S^(m+1-j) := by
    rw [← pow_add, Nat.add_sub_of_le hj']
  have hdij : (D : ℚ)^(2*m+2) = D^(i+j+1) * D^(2*m+2-(i+j+1)) := by
    rw [← pow_add, Nat.add_sub_of_le hij]
  simp only [Nat.cast_mul, Nat.cast_pow, Rat.cast_id]
  rw [Nat.cast_div hjd (by positivity : ((i+j+1 : ℕ) : ℚ) ≠ 0), div_pow, div_pow, hsj, hdij]
  field_simp

private theorem signed_budget_scaled_S3 (m d S D : ℕ) (v : ℕ → ℕ) (ε : ℚ)
    (hs : 0 < S) (hd : 0 < D) (hv0 : v 0 = 0) (hv1 : v (m + 1) = D) :
    let WPQ : ℚ → ℚ := fun x => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      ((-1 : ℚ)^i * m.choose i * (m + i).choose m * (m + 1).choose j * (d / S : ℚ)^j /
        ((i + j + 1 : ℕ) : ℚ)) * x ^ (i + j + 1)
    let PN : ℕ → ℤ := fun n => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * m.choose i * (m + i).choose m * (m + 1).choose j *
        d ^ j * S ^ (m + 1 - j) * n ^ (i + j + 1) * D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ)
    let PD : ℕ := S ^ (m + 1) * D ^ (2 * m + 2) * (2 * m + 2).factorial
    let SN : ℤ := ∑ i ∈ Finset.range (m + 1), (-1 : ℤ)^i * (PN (v (i + 1)) - PN (v i))
    ∑ i ∈ Finset.range (m + 1), ((-1 : ℚ)^i *
      (WPQ ((v (i + 1) : ℚ) / D) - WPQ ((v i : ℚ) / D)) +
        4 * ε * (((v (i + 1) : ℚ) / D) - ((v i : ℚ) / D))) =
      (SN : ℚ) / (PD : ℚ) + 4 * ε := by
  dsimp only
  have hscaled : ∀ n : ℕ,
      (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
        ((-1 : ℚ)^i * m.choose i * (m + i).choose m * (m + 1).choose j * (d / S : ℚ)^j /
          ((i + j + 1 : ℕ) : ℚ)) * ((n : ℚ) / D) ^ (i + j + 1)) =
      ((∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
        (-1 : ℤ)^i * m.choose i * (m + i).choose m * (m + 1).choose j *
          d ^ j * S ^ (m + 1 - j) * n ^ (i + j + 1) * D ^ (2 * m + 2 - (i + j + 1)) *
          (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ) : ℤ) : ℚ) /
        ((S ^ (m + 1) * D ^ (2 * m + 2) * (2 * m + 2).factorial : ℕ) : ℚ) := by
    intro n
    exact weightedPrimitive_scaled_S3 m d S n D hs hd
  simp_rw [hscaled]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun i => (v i : ℚ) / D), hv0, hv1]
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Nat.cast_zero, zero_div, sub_zero, div_self hD, mul_one]
  congr 1
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem signedNumerator_eq_moments_S3 (m d S D : ℕ) (v : ℕ → ℕ) :
    let PN : ℕ → ℤ := fun n => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * m.choose i * (m + i).choose m * (m + 1).choose j *
        d ^ j * S ^ (m + 1 - j) * n ^ (i + j + 1) * D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ)
    let SN : ℤ := ∑ i ∈ Finset.range (m + 1), (-1 : ℤ)^i * (PN (v (i + 1)) - PN (v i))
    let MN : ℤ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
        Nat.fast_choose (m + 1) j * d ^ j * S ^ (m + 1 - j) *
        D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ) *
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
          ((v (q + 1) : ℤ) ^ (i + j + 1) - (v q : ℤ) ^ (i + j + 1)))
    SN = MN := by
  dsimp only
  rw [← Nat.choose_eq_fast_choose]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro q _
  ring

private theorem momentNumerator_eq_grouped_S3 (m d S D : ℕ) (v : ℕ → ℕ) :
    let MN : ℤ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
        Nat.fast_choose (m + 1) j * d ^ j * S ^ (m + 1 - j) *
        D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ) *
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
          ((v (q + 1) : ℤ) ^ (i + j + 1) - (v q : ℤ) ^ (i + j + 1)))
    let GN : ℤ := ∑ k ∈ Finset.range (2 * m + 2),
      (∑ i ∈ Finset.range (m + 1),
        if i ≤ k ∧ k ≤ i + m + 1 then
          (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
            Nat.fast_choose (m + 1) (k - i) * d ^ (k - i) * S ^ (m + 1 - (k - i))
        else 0) *
      (D ^ (2 * m + 2 - (k + 1)) * (((2 * m + 2).factorial / (k + 1) : ℕ) : ℤ) *
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
          ((v (q + 1) : ℤ) ^ (k + 1) - (v q : ℤ) ^ (k + 1))))
    MN = GN := by
  dsimp only
  let C (i j : ℕ) : ℤ := (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
    Nat.fast_choose (m + 1) j * d ^ j * S ^ (m + 1 - j)
  let G (k : ℕ) : ℤ := D ^ (2 * m + 2 - (k + 1)) *
    (((2 * m + 2).factorial / (k + 1) : ℕ) : ℤ) *
    (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
      ((v (q + 1) : ℤ) ^ (k + 1) - (v q : ℤ) ^ (k + 1)))
  have shift (i : ℕ) (hi : i ≤ m) :
      ∑ j ∈ Finset.range (m + 2), C i j * G (i + j) =
      ∑ k ∈ Finset.range (2 * m + 2),
        (if i ≤ k ∧ k ≤ i + m + 1 then C i (k - i) else 0) * G k := by
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun j _ => i + j) (fun k _ => k - i) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at *
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at *
      omega
    · intro j _
      omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      omega
    · intro j _
      simp
  calc
    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
        Nat.fast_choose (m + 1) j * d ^ j * S ^ (m + 1 - j) *
        D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ) *
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
          ((v (q + 1) : ℤ) ^ (i + j + 1) - (v q : ℤ) ^ (i + j + 1))))
        = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2), C i j * G (i + j) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [C, G]
      ring
    _ = ∑ i ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (2 * m + 2),
        (if i ≤ k ∧ k ≤ i + m + 1 then C i (k - i) else 0) * G k :=
      Finset.sum_congr rfl (fun i hi => shift i (by simpa using Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]

private lemma monotone_cut_of_adjacent_S3 (m : ℕ) (ns : List ℕ) (D : ℕ)
    (h0 : ns.getD 0 0 = 0) (hD : ns.getD (m + 1) 0 = D)
    (hadj : ∀ i : Fin (m + 1), ns.getD i.val 0 ≤ ns.getD (i.val + 1) 0) :
    Monotone (fun i : ℕ => ns.getD (min i (m + 1)) 0) := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i < m + 1
  · have h := hadj ⟨i, hi⟩
    simpa [min_eq_left (Nat.le_of_lt hi), min_eq_left (by omega : i + 1 ≤ m + 1)] using h
  · have h1 : min i (m + 1) = m + 1 := min_eq_right (by omega)
    have h2 : min (i + 1) (m + 1) = m + 1 := min_eq_right (by omega)
    simp [h1, h2]

private theorem higherFactor_from_grouped_certificate_S3
    (m d S D scale : ℕ) (ε cap : ℚ) (ns : List ℕ) (cs : List ℚ)
    (hS : 0 < S) (hD : 0 < D)
    (hv0 : ns.getD 0 0 = 0) (hv1 : ns.getD (m + 1) 0 = D)
    (hadj : ∀ i : Fin (m + 1), ns.getD i.val 0 ≤ ns.getD (i.val + 1) 0)
    (hε : 0 ≤ ε)
    (hlencs : cs.length = m + 1)
    (hevalcs : ∀ t : ℝ, (∑ k ∈ Finset.range cs.length, (cs.getD k 0 : ℝ) * t ^ k) =
      (scale : ℝ) * ∏ j ∈ Finset.range m,
        (((((ns.getD (min (j + 1) (m + 1)) 0 : ℕ) : ℚ) / D : ℚ) : ℝ) - t))
    (herr : ∑ k ∈ Finset.range (m + 1),
      |(-1 : ℚ)^k * m.choose k * (m + k).choose m - cs.getD k 0| ≤ ε)
    (hw2 : (1 + (d / S : ℚ)) ^ (m + 1) ≤ 2)
    (hmoment :
      let PD : ℕ := S ^ (m + 1) * D ^ (2 * m + 2) * (2 * m + 2).factorial
      let GN : ℤ := ∑ k ∈ Finset.range (2 * m + 2),
        (∑ i ∈ Finset.range (m + 1),
          if i ≤ k ∧ k ≤ i + m + 1 then
            (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
              Nat.fast_choose (m + 1) (k - i) * d ^ (k - i) * S ^ (m + 1 - (k - i))
          else 0) *
        (D ^ (2 * m + 2 - (k + 1)) * (((2 * m + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
            ((ns.getD (min (q + 1) (m + 1)) 0 : ℤ) ^ (k + 1) -
              (ns.getD (min q (m + 1)) 0 : ℤ) ^ (k + 1))))
      ((2 * m + 1).factorial : ℚ) / m.factorial * ((GN : ℚ) / (PD : ℚ) + 4 * ε) ≤ cap) :
    higherFactor m ((d / S : ℚ) : ℝ) ≤ (cap : ℝ) := by
  classical
  let v : ℕ → ℕ := fun i => ns.getD (min i (m + 1)) 0
  let WPQ : ℚ → ℚ := fun x => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
    ((-1 : ℚ)^i * m.choose i * (m + i).choose m * (m + 1).choose j * (d / S : ℚ)^j /
      ((i + j + 1 : ℕ) : ℚ)) * x ^ (i + j + 1)
  let WR : ℝ → ℝ := fun x => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
    (((-1 : ℚ)^i * m.choose i * (m + i).choose m : ℚ) : ℝ) * (m + 1).choose j *
      ((d / S : ℚ) : ℝ) ^ j / ((i + j + 1 : ℕ) : ℝ) * x ^ (i + j + 1)
  let a : ℕ → ℚ := fun i => (v i : ℚ) / D
  let PD : ℕ := S ^ (m + 1) * D ^ (2 * m + 2) * (2 * m + 2).factorial
  let PN : ℕ → ℤ := fun n => ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * m.choose i * (m + i).choose m * (m + 1).choose j *
        d ^ j * S ^ (m + 1 - j) * n ^ (i + j + 1) * D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ)
  let SN : ℤ := ∑ i ∈ Finset.range (m + 1), (-1 : ℤ)^i * (PN (v (i + 1)) - PN (v i))
  let MN : ℤ := ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 2),
      (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
        Nat.fast_choose (m + 1) j * d ^ j * S ^ (m + 1 - j) *
        D ^ (2 * m + 2 - (i + j + 1)) *
        (((2 * m + 2).factorial / (i + j + 1) : ℕ) : ℤ) *
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
          ((v (q + 1) : ℤ) ^ (i + j + 1) - (v q : ℤ) ^ (i + j + 1)))
  let GN : ℤ := ∑ k ∈ Finset.range (2 * m + 2),
      (∑ i ∈ Finset.range (m + 1),
        if i ≤ k ∧ k ≤ i + m + 1 then
          (-1 : ℤ)^i * Nat.fast_choose m i * Nat.fast_choose (m + i) m *
            Nat.fast_choose (m + 1) (k - i) * d ^ (k - i) * S ^ (m + 1 - (k - i))
        else 0) *
      (D ^ (2 * m + 2 - (k + 1)) * (((2 * m + 2).factorial / (k + 1) : ℕ) : ℤ) *
        (∑ q ∈ Finset.range (m + 1), (-1 : ℤ)^q *
          ((v (q + 1) : ℤ) ^ (k + 1) - (v q : ℤ) ^ (k + 1))))
  have hvmono : Monotone v := monotone_cut_of_adjacent_S3 m ns D hv0 hv1 hadj
  have ha : Monotone a := fun i j h =>
    div_le_div_of_nonneg_right (by exact_mod_cast hvmono h) (by positivity)
  have ha0 : a 0 = 0 := by
    dsimp [a, v]
    rw [min_eq_left (Nat.zero_le _), hv0]
    simp
  have ha1 : a (m + 1) = 1 := by
    dsimp [a, v]
    rw [min_self, hv1]
    exact div_self (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0)
  have hscaled : ∀ n : ℕ, WPQ ((n : ℚ) / D) = (PN n : ℚ) / (PD : ℚ) := by
    intro n
    exact weightedPrimitive_scaled_S3 m d S n D hS hD
  have hSB : ∑ i ∈ Finset.range (m + 1), ((-1 : ℚ)^i *
      (WPQ (a (i + 1)) - WPQ (a i)) + 4 * ε * (a (i + 1) - a i)) =
      (SN : ℚ) / (PD : ℚ) + 4 * ε := by
    dsimp only [a, v]
    exact signed_budget_scaled_S3 m d S D (fun i => ns.getD (min i (m + 1)) 0) ε
      hS hD (by simpa using hv0) (by simpa using hv1)
  have hSM : SN = MN := signedNumerator_eq_moments_S3 m d S D v
  have hMG : MN = GN := momentNumerator_eq_grouped_S3 m d S D v
  have hbudget : ((2 * m + 1).factorial : ℚ) / m.factorial *
      ∑ i ∈ Finset.range (m + 1), ((-1 : ℚ)^i *
        (WPQ (a (i + 1)) - WPQ (a i)) +
        4 * ε * (a (i + 1) - a i)) ≤ cap := by
    rw [hSB]
    dsimp only at hmoment
    rw [show SN = GN by rw [hSM, hMG]]
    exact hmoment
  have hWderiv : ∀ t : ℝ, HasDerivAt WR
      ((1 + ((d / S : ℚ) : ℝ) * t) ^ (m + 1) *
        ((Polynomial.shiftedLegendre m).map (Int.castRingHom ℝ)).eval t) t := by
    intro t
    exact weightedPrimitive_hasDerivAt_S3 m ((d / S : ℚ) : ℝ) t
  have hWQ : ∀ q : ℚ, WR (q : ℝ) = (WPQ q : ℝ) := by
    intro q
    dsimp only [WR, WPQ]
    push_cast
    rfl
  have hcut := higherFactor_of_rational_cuts_S3 m (d / S : ℚ) (scale : ℚ) ε cap a cs
    WPQ WR ha ha0 ha1 (by positivity) (by positivity) hε hw2 hlencs hevalcs herr hWderiv hWQ hbudget
  exact hcut

private lemma foldl_len_int_S3 (m : ℕ) (v : ℕ → ℕ) (D scale : ℕ) :
    ((List.range m).foldl
      (fun (cs : List ℤ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (v (j + 1) : ℤ) * cs.getD i.val 0 -
          if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).length = m + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_ofFn, ih]

private theorem rootCoefficient_scaled_S3 (m D scale : ℕ) (v : ℕ → ℕ) (hD : 0 < D) (k : ℕ) :
    let csI : List ℤ := (List.range m).foldl
      (fun cs j => List.ofFn fun i : Fin (cs.length + 1) =>
        (v (j + 1) : ℤ) * cs.getD i.val 0 -
          if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]
    let csQ : List ℚ := (List.range m).foldl
      (fun cs j => List.ofFn fun i : Fin (cs.length + 1) =>
        ((v (j + 1) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [scale]
    ((csI.getD k 0 : ℤ) : ℚ) = csQ.getD k 0 * ((D ^ m : ℕ) : ℚ) := by
  dsimp only
  induction m generalizing k with
  | zero =>
    cases k <;> simp
  | succ m ih =>
    have hlenQ : ((List.range m).foldl
        (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
          ((v (j + 1) : ℚ) / D) * cs.getD i.val 0 -
            if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [scale]).length = m + 1 := by
      exact (rootCoefficients_spec_S3 (fun i => (v i : ℚ) / D) (scale : ℚ) m).1
    have hlenI := foldl_len_int_S3 m v D scale
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set csIprev : List ℤ := (List.range m).foldl
      (fun (cs : List ℤ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (v (j + 1) : ℤ) * cs.getD i.val 0 -
          if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale] with hcsI
    set csQprev : List ℚ := (List.range m).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        ((v (j + 1) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [scale] with hcsQ
    have hlenI' : csIprev.length = m + 1 := by rw [hcsI]; exact hlenI
    have hlenQ' : csQprev.length = m + 1 := by rw [hcsQ]; exact hlenQ
    simp only [Nat.cast_pow] at ih
    have hk_or : k < m + 2 ∨ ¬ k < m + 2 := by omega
    rcases hk_or with hk | hk
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      simp only [List.getElem?_ofFn, hlenI', hlenQ', dite_eq_left hk, Option.getD_some, Fin.val_cast, Fin.val_mk]
      split_ifs <;> push_cast <;> rw [ih] <;> try rw [ih]
      all_goals simp only [pow_succ]
      all_goals field_simp
      all_goals try rfl
      all_goals ring
    · have h0 : (List.getD (List.ofFn (fun i : Fin (csIprev.length + 1) =>
          (v (m + 1) : ℤ) * csIprev.getD i.val 0 -
            if i.val = 0 then 0 else (D : ℤ) * csIprev.getD (i.val - 1) 0)) k 0 : ℤ) = 0 := by
        simp [List.getD_eq_getElem?_getD, hlenI', hk]
      have h1 : List.getD (List.ofFn (fun i : Fin (csQprev.length + 1) =>
          ((v (m + 1) : ℚ) / D) * csQprev.getD i.val 0 -
            if i.val = 0 then 0 else csQprev.getD (i.val - 1) 0)) k 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, hlenQ', hk]
      rw [h0, h1]
      simp

private theorem coefficient_error_bound_S3 (m D scale : ℕ) (v : ℕ → ℕ) (ε : ℚ) (hD : 0 < D)
    (hres : ((∑ k ∈ Finset.range (m + 1),
      |(-1 : ℤ)^k * Nat.fast_choose m k * Nat.fast_choose (m + k) m * ((D ^ m : ℕ) : ℤ) -
        ((List.range m).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (v (j + 1) : ℤ) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        ε * ((D ^ m : ℕ) : ℚ)) :
    ∑ k ∈ Finset.range (m + 1),
      |(-1 : ℚ)^k * m.choose k * (m + k).choose m -
        ((List.range m).foldl (fun (cs : List ℚ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            ((v (j + 1) : ℚ) / D) * cs.getD i.val 0 -
              if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [scale]).getD k 0| ≤ ε := by
  apply (le_of_mul_le_mul_right _ (by positivity : 0 < ((D ^ m : ℕ) : ℚ)))
  refine le_trans ?_ hres
  rw [Finset.sum_mul]
  push_cast
  rw [← Nat.cast_pow]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  rw [← abs_of_nonneg (by positivity : 0 ≤ ((D ^ m : ℕ) : ℚ)), ← abs_mul,
    rootCoefficient_scaled_S3 m D scale v hD i, ← Nat.choose_eq_fast_choose]
  congr 1
  rw [abs_of_nonneg (by positivity : (0 : ℚ) ≤ ((D ^ m : ℕ) : ℚ))]
  ring
set_option maxHeartbeats 20000000 in
private theorem envRow0_S3 :
    higherFactor 5 ((⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 0 := by
  let D : ℕ := 10 ^ (27 + 5)
  let scale : ℕ := Nat.fast_choose (2 * 5) 5
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((862354157817 : ℚ) / (10 : ℚ) ^ 7)
  let ns : List ℕ := [0,
    4691007703066800360118656085030, 23076534494715845448184278964990,
    50000000000000000000000000000000, 76923465505284154551815721035010,
    95308992296933199639881343914970,
    10^32]
  let cs : List ℚ := (List.range 5).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (5 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (5 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 5
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (5 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 5 k * Nat.fast_choose (5 + k) 5 * ((D ^ 5 : ℕ) : ℤ) -
        ((List.range 5).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (5 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 5 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 5 D scale
    (fun i => ns.getD (min i (5 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (5 + 1) * D ^ (2 * 5 + 2) * Nat.factorial (2 * 5 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 5 + 2),
        (∑ i ∈ Finset.range (5 + 1),
          if i ≤ k ∧ k ≤ i + 5 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 5 i * Nat.fast_choose (5 + i) 5 *
              Nat.fast_choose (5 + 1) (k - i) * (35800 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (5 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 5 + 2 - (k + 1)) * (((2 * 5 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (5 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (5 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (5 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 5 + 1).factorial : ℚ) / (Nat.factorial 5 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 5 35800 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 0 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((35800 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow43_S3 :
    higherFactor 5 ((⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 43 := by
  let D : ℕ := 10 ^ (27 + 5)
  let scale : ℕ := Nat.fast_choose (2 * 5) 5
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((862354151841 : ℚ) / (10 : ℚ) ^ 7)
  let ns : List ℕ := [0,
    4691007703066800360118656085030, 23076534494715845448184278964990,
    50000000000000000000000000000000, 76923465505284154551815721035010,
    95308992296933199639881343914970,
    10^32]
  let cs : List ℚ := (List.range 5).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (5 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (5 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 5
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (5 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 5 k * Nat.fast_choose (5 + k) 5 * ((D ^ 5 : ℕ) : ℤ) -
        ((List.range 5).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (5 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 5 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 5 D scale
    (fun i => ns.getD (min i (5 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (5 + 1) * D ^ (2 * 5 + 2) * Nat.factorial (2 * 5 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 5 + 2),
        (∑ i ∈ Finset.range (5 + 1),
          if i ≤ k ∧ k ≤ i + 5 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 5 i * Nat.fast_choose (5 + i) 5 *
              Nat.fast_choose (5 + 1) (k - i) * (33490 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (5 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 5 + 2 - (k + 1)) * (((2 * 5 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (5 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (5 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (5 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 5 + 1).factorial : ℚ) / (Nat.factorial 5 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 5 33490 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 43 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((33490 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow44_S3 :
    higherFactor 6 ((⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 44 := by
  let D : ℕ := 10 ^ (27 + 6)
  let scale : ℕ := Nat.fast_choose (2 * 6) 6
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((20626440897507 : ℚ) / (10 : ℚ) ^ 7)
  let ns : List ℕ := [0,
    33765242898423986093849222753003, 169395306766867743169300202490047,
    380690406958401545684749139159644, 619309593041598454315250860840356,
    830604693233132256830699797509953, 966234757101576013906150777246997,
    10^33]
  let cs : List ℚ := (List.range 6).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (6 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (6 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 6
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (6 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 6 k * Nat.fast_choose (6 + k) 6 * ((D ^ 6 : ℕ) : ℤ) -
        ((List.range 6).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (6 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 6 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 6 D scale
    (fun i => ns.getD (min i (6 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (6 + 1) * D ^ (2 * 6 + 2) * Nat.factorial (2 * 6 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 6 + 2),
        (∑ i ∈ Finset.range (6 + 1),
          if i ≤ k ∧ k ≤ i + 6 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 6 i * Nat.fast_choose (6 + i) 6 *
              Nat.fast_choose (6 + 1) (k - i) * (23300 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (6 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 6 + 2 - (k + 1)) * (((2 * 6 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (6 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (6 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (6 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 6 + 1).factorial : ℚ) / (Nat.factorial 6 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 6 23300 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 44 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((23300 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow45_S3 :
    higherFactor 7 ((⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 45 := by
  let D : ℕ := 10 ^ (27 + 7)
  let scale : ℕ := Nat.fast_choose (2 * 7) 7
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((576118881223261 : ℚ) / (10 : ℚ) ^ 7)
  let ns : List ℕ := [0,
    254460438286207377369051579760744, 1292344072003027800680676133596058,
    2970774243113014165466967939615193, 5000000000000000000000000000000000,
    7029225756886985834533032060384807, 8707655927996972199319323866403942,
    9745539561713792622630948420239256,
    10^34]
  let cs : List ℚ := (List.range 7).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (7 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (7 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 7
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (7 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 7 k * Nat.fast_choose (7 + k) 7 * ((D ^ 7 : ℕ) : ℤ) -
        ((List.range 7).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (7 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 7 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 7 D scale
    (fun i => ns.getD (min i (7 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (7 + 1) * D ^ (2 * 7 + 2) * Nat.factorial (2 * 7 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 7 + 2),
        (∑ i ∈ Finset.range (7 + 1),
          if i ≤ k ∧ k ≤ i + 7 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 7 i * Nat.fast_choose (7 + i) 7 *
              Nat.fast_choose (7 + 1) (k - i) * (16280 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (7 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 7 + 2 - (k + 1)) * (((2 * 7 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (7 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (7 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (7 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 7 + 1).factorial : ℚ) / (Nat.factorial 7 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 7 16280 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 45 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((16280 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow46_S3 :
    higherFactor 8 ((⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 46 := by
  let D : ℕ := 10 ^ (27 + 8)
  let scale : ℕ := Nat.fast_choose (2 * 8) 8
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((18401303679381 : ℚ) / (10 : ℚ) ^ 4)
  let ns : List ℕ := [0,
    1985507175123188415821956571526350, 10166676129318663020422303176208478,
    23723379504183550709113047540537683, 40828267875217509753026192881990801,
    59171732124782490246973807118009199, 76276620495816449290886952459462317,
    89833323870681336979577696823791522, 98014492824876811584178043428473650,
    10^35]
  let cs : List ℚ := (List.range 8).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (8 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (8 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 8
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (8 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 8 k * Nat.fast_choose (8 + k) 8 * ((D ^ 8 : ℕ) : ℤ) -
        ((List.range 8).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (8 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 8 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 8 D scale
    (fun i => ns.getD (min i (8 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (8 + 1) * D ^ (2 * 8 + 2) * Nat.factorial (2 * 8 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 8 + 2),
        (∑ i ∈ Finset.range (8 + 1),
          if i ≤ k ∧ k ≤ i + 8 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 8 i * Nat.fast_choose (8 + i) 8 *
              Nat.fast_choose (8 + 1) (k - i) * (11340 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (8 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 8 + 2 - (k + 1)) * (((2 * 8 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (8 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (8 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (8 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 8 + 1).factorial : ℚ) / (Nat.factorial 8 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 8 11340 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 46 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((11340 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow47_S3 :
    higherFactor 9 ((⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 47 := by
  let D : ℕ := 10 ^ (27 + 9)
  let scale : ℕ := Nat.fast_choose (2 * 9) 9
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((661472057439286 : ℚ) / (10 : ℚ) ^ 4)
  let ns : List ℕ := [0,
    15919880246186955082211898548163565, 81984446336682102850285105965132562,
    193314283649704801345648980329262908, 337873288298095535480730992678331696,
    500000000000000000000000000000000000, 662126711701904464519269007321668304,
    806685716350295198654351019670737092, 918015553663317897149714894034867438,
    984080119753813044917788101451836435,
    10^36]
  let cs : List ℚ := (List.range 9).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (9 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (9 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 9
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (9 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 9 k * Nat.fast_choose (9 + k) 9 * ((D ^ 9 : ℕ) : ℤ) -
        ((List.range 9).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (9 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 9 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 9 D scale
    (fun i => ns.getD (min i (9 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (9 + 1) * D ^ (2 * 9 + 2) * Nat.factorial (2 * 9 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 9 + 2),
        (∑ i ∈ Finset.range (9 + 1),
          if i ≤ k ∧ k ≤ i + 9 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 9 i * Nat.fast_choose (9 + i) 9 *
              Nat.fast_choose (9 + 1) (k - i) * (8080 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (9 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 9 + 2 - (k + 1)) * (((2 * 9 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (9 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (9 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (9 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 9 + 1).factorial : ℚ) / (Nat.factorial 9 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 9 8080 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 47 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((8080 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow48_S3 :
    higherFactor 11 ((⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 48 := by
  let D : ℕ := 10 ^ (27 + 11)
  let scale : ℕ := Nat.fast_choose (2 * 11) 11
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := (116166861825001 : ℚ)
  let ns : List ℕ := [0,
    1088567092697150359803099943857130461, 5646870011595235046242111534803636668,
    13492399721297533795329187398442327098, 24045193539659409203713716527069522276,
    36522842202382751383423400729956923766, 50000000000000000000000000000000000000,
    63477157797617248616576599270043076234, 75954806460340590796286283472930477724,
    86507600278702466204670812601557672902, 94353129988404764953757888465196363332,
    98911432907302849640196900056142869539,
    10^38]
  let cs : List ℚ := (List.range 11).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (11 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (11 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 11
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (11 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 11 k * Nat.fast_choose (11 + k) 11 * ((D ^ 11 : ℕ) : ℤ) -
        ((List.range 11).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (11 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 11 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 11 D scale
    (fun i => ns.getD (min i (11 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (11 + 1) * D ^ (2 * 11 + 2) * Nat.factorial (2 * 11 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 11 + 2),
        (∑ i ∈ Finset.range (11 + 1),
          if i ≤ k ∧ k ≤ i + 11 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 11 i * Nat.fast_choose (11 + i) 11 *
              Nat.fast_choose (11 + 1) (k - i) * (6000 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (11 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 11 + 2 - (k + 1)) * (((2 * 11 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (11 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (11 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (11 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 11 + 1).factorial : ℚ) / (Nat.factorial 11 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 11 6000 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 48 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((6000 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow49_S3 :
    higherFactor 15 ((⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 49 := by
  let D : ℕ := 10 ^ (27 + 15)
  let scale : ℕ := Nat.fast_choose (2 * 15) 15
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((9716627845082823 : ℚ) * (10 : ℚ) ^ 5)
  let ns : List ℕ := [0,
    6003740989757285755217140706693709426514, 31363303799647047846120526144895264378002,
    75896708294786391899675839612891574316872, 137791134319914976291906972693030995184550,
    214513913695730576231386631373044679380807, 302924326461218315051396314509477265818624,
    399402953001282738849685848302701896093582, 500000000000000000000000000000000000000000,
    600597046998717261150314151697298103906418, 697075673538781684948603685490522734181376,
    785486086304269423768613368626955320619193, 862208865680085023708093027306969004815450,
    924103291705213608100324160387108425683128, 968636696200352952153879473855104735621998,
    993996259010242714244782859293306290573486,
    10^42]
  let cs : List ℚ := (List.range 15).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (15 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (15 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 15
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (15 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 15 k * Nat.fast_choose (15 + k) 15 * ((D ^ 15 : ℕ) : ℤ) -
        ((List.range 15).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (15 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 15 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 15 D scale
    (fun i => ns.getD (min i (15 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (15 + 1) * D ^ (2 * 15 + 2) * Nat.factorial (2 * 15 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 15 + 2),
        (∑ i ∈ Finset.range (15 + 1),
          if i ≤ k ∧ k ≤ i + 15 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 15 i * Nat.fast_choose (15 + i) 15 *
              Nat.fast_choose (15 + 1) (k - i) * (4682 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (15 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 15 + 2 - (k + 1)) * (((2 * 15 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (15 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (15 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (15 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 15 + 1).factorial : ℚ) / (Nat.factorial 15 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 15 4682 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 49 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((4682 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow50_S3 :
    higherFactor 20 ((⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 50 := by
  let D : ℕ := 10 ^ (27 + 20)
  let scale : ℕ := Nat.fast_choose (2 * 20) 20
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((18477138264631862 : ℚ) * (10 : ℚ) ^ 14)
  let ns : List ℕ := [0,
    343570040745253760693880576433986088867643455,
    1801403636104310436616693440136138904396983610,
    4388278587433704706612377939835094347540760129,
    8044151408889058830273546914923965733518531747,
    12683404676992460369284746482217920484463466022,
    18197315963674248727358165188685703162830544160,
    24456649902458645099781797452237450078725433540,
    31314695564229021966372591148753638130212683915,
    38610707442917746095975190231571268762845553116,
    46173673943325133312267979530058089449760186659,
    53826326056674866687732020469941910550239813341,
    61389292557082253904024809768428731237154446884,
    68685304435770978033627408851246361869787316085,
    75543350097541354900218202547762549921274566460,
    81802684036325751272641834811314296837169455840,
    87316595323007539630715253517782079515536533978,
    91955848591110941169726453085076034266481468253,
    95611721412566295293387622060164905652459239871,
    98198596363895689563383306559863861095603016390,
    99656429959254746239306119423566013911132356545,
    10^47]
  let cs : List ℚ := (List.range 20).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (20 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (20 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 20
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (20 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 20 k * Nat.fast_choose (20 + k) 20 * ((D ^ 20 : ℕ) : ℤ) -
        ((List.range 20).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (20 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 20 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 20 D scale
    (fun i => ns.getD (min i (20 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (20 + 1) * D ^ (2 * 20 + 2) * Nat.factorial (2 * 20 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 20 + 2),
        (∑ i ∈ Finset.range (20 + 1),
          if i ≤ k ∧ k ≤ i + 20 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 20 i * Nat.fast_choose (20 + i) 20 *
              Nat.fast_choose (20 + 1) (k - i) * (3889 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (20 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 20 + 2 - (k + 1)) * (((2 * 20 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (20 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (20 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (20 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 20 + 1).factorial : ℚ) / (Nat.factorial 20 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 20 3889 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 50 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((3889 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow51_S3 :
    higherFactor 28 ((⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 51 := by
  let D : ℕ := 10 ^ (27 + 28)
  let scale : ℕ := Nat.fast_choose (2 * 28) 28
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((15150560372225919 : ℚ) * (10 : ℚ) ^ 30)
  let ns : List ℕ := [0,
    17787512130227750247818047583445041249347839517870477,
    93484173145636231527200270960848617779225233734308452,
    228703596855309013729490801473922054982980629560241623,
    421834868039339630651552883350364268237516023954392457,
    670537387128024755288727163101565978290685846078868315,
    971793145414104142760570222873611706641492925958441659,
    1321945609931841139859277448537328159919694900034790534,
    1716744529805675193900509117466285892151991548750350191,
    2151397640942991403459983583217845334376436571716763861,
    2620628875224408694827940761662829786863919273106720243,
    3118742419554606448893213952219565085641530114783885448,
    3639691861824109611615868219371151325876193516532385238,
    4177153589333096143592641110544172714271372921994159118,
    4724603550579828647867417363290600110746020044695831581,
    5275396449420171352132582636709399889253979955304168419,
    5822846410666903856407358889455827285728627078005840882,
    6360308138175890388384131780628848674123806483467614762,
    6881257580445393551106786047780434914358469885216114552,
    7379371124775591305172059238337170213136080726893279757,
    7848602359057008596540016416782154665623563428283236139,
    8283255470194324806099490882533714107848008451249649809,
    8678054390068158860140722551462671840080305099965209466,
    9028206854585895857239429777126388293358507074041558341,
    9329462612871975244711272836898434021709314153921131685,
    9578165131960660369348447116649635731762483976045607543,
    9771296403144690986270509198526077945017019370439758377,
    9906515826854363768472799729039151382220774766265691548,
    9982212487869772249752181952416554958750652160482129523,
    10^55]
  let cs : List ℚ := (List.range 28).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (28 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (28 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 28
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (28 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 28 k * Nat.fast_choose (28 + k) 28 * ((D ^ 28 : ℕ) : ℤ) -
        ((List.range 28).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (28 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 28 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 28 D scale
    (fun i => ns.getD (min i (28 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (28 + 1) * D ^ (2 * 28 + 2) * Nat.factorial (2 * 28 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 28 + 2),
        (∑ i ∈ Finset.range (28 + 1),
          if i ≤ k ∧ k ≤ i + 28 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 28 i * Nat.fast_choose (28 + i) 28 *
              Nat.fast_choose (28 + 1) (k - i) * (3625 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (28 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 28 + 2 - (k + 1)) * (((2 * 28 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (28 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (28 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (28 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 28 + 1).factorial : ℚ) / (Nat.factorial 28 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 28 3625 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 51 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((3625 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow52_S3 :
    higherFactor 39 ((⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 52 := by
  let D : ℕ := 10 ^ (27 + 39)
  let scale : ℕ := Nat.fast_choose (2 * 39) 39
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((42464906511134575 : ℚ) * (10 : ℚ) ^ 53)
  let ns : List ℕ := [0,
    926308466783546997263848574089779083995129975167894119391041017,
    4874231572657008180112441376460897645153089479904101870585290208,
    11950645333264473077574840055240752854626293659949148611198130684,
    22112393837673861444554051404458898499114104680561932084720747701,
    35295425756630885151091517821132719077948595246148236555863558629,
    51416440353503556075854454569593174467153961012188498750874285608,
    70373531000046923043101280436978814732457777340088969736922879734,
    92046851284928447823383660795185086136092969739538071320477828135,
    116299378534468250083863797885828527263582943270494669126174416972,
    142977782052732660433066481924084605167827359053150892401162276116,
    171913393283994544632787032511871907559946194211514784729097226611,
    202923272521361005653554962690446965917204227660936732314586764422,
    235811365669781263051828182095888747329641173257287612007354685820,
    270369743845431975668376683445213818530625423151991381061955030576,
    306379918014219272073059017181518651993711913641586692059926247402,
    343614220375907038732001544107185630199047195011230324867591187679,
    381837243769082116331996836333674775967140387602971202034825339935,
    420807330001081100038649469319300307766586881567428429766823620140,
    460278097695622261209041458403679676557498417446629033372385304163,
    500000000000000000000000000000000000000000000000000000000000000000,
    539721902304377738790958541596320323442501582553370966627614695837,
    579192669998918899961350530680699692233413118432571570233176379860,
    618162756230917883668003163666325224032859612397028797965174660065,
    656385779624092961267998455892814369800952804988769675132408812321,
    693620081985780727926940982818481348006288086358413307940073752598,
    729630256154568024331623316554786181469374576848008618938044969424,
    764188634330218736948171817904111252670358826742712387992645314180,
    797076727478638994346445037309553034082795772339063267685413235578,
    828086606716005455367212967488128092440053805788485215270902773389,
    857022217947267339566933518075915394832172640946849107598837723884,
    883700621465531749916136202114171472736417056729505330873825583028,
    907953148715071552176616339204814913863907030260461928679522171865,
    929626468999953076956898719563021185267542222659911030263077120266,
    948583559646496443924145545430406825532846038987811501249125714392,
    964704574243369114848908482178867280922051404753851763444136441371,
    977887606162326138555445948595541101500885895319438067915279252299,
    988049354666735526922425159944759247145373706340050851388801869316,
    995125768427342991819887558623539102354846910520095898129414709792,
    999073691533216453002736151425910220916004870024832105880608958983,
    10^66]
  let cs : List ℚ := (List.range 39).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (39 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (39 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 39
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (39 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 39 k * Nat.fast_choose (39 + k) 39 * ((D ^ 39 : ℕ) : ℤ) -
        ((List.range 39).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (39 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 39 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 39 D scale
    (fun i => ns.getD (min i (39 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (39 + 1) * D ^ (2 * 39 + 2) * Nat.factorial (2 * 39 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 39 + 2),
        (∑ i ∈ Finset.range (39 + 1),
          if i ≤ k ∧ k ≤ i + 39 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 39 i * Nat.fast_choose (39 + i) 39 *
              Nat.fast_choose (39 + 1) (k - i) * (3803 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (39 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 39 + 2 - (k + 1)) * (((2 * 39 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (39 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (39 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (39 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 39 + 1).factorial : ℚ) / (Nat.factorial 39 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 39 3803 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 52 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((3803 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow53_S3 :
    higherFactor 48 ((⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 53 := by
  let D : ℕ := 10 ^ (27 + 48)
  let scale : ℕ := Nat.fast_choose (2 * 48) 48
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((67709761179284917 : ℚ) * (10 : ℚ) ^ 73)
  let ns : List ℕ := [0,
    614496373786940699729254218443179955531174861639480693529759312270578196,
    3234913866824621226035624575462940821692625202664035191424080950622690897,
    7937708138586571127708199986700584705380388291307635021174916007235111000,
    14704203726876374769294008099669971348783044184558146985813823917338345436,
    23506148419784569638519666987140828395729334088040631568026198253027064707,
    34306654646722833442912809949199366140001457190524785064697567873463478891,
    47060431642215163588962582164494105843868900086294577323757287264491588440,
    61713989862876057047153222597451622719175733135019003626062124062663644930,
    78205869187803234644455077740171975064556494131223799242543400050579472655,
    96466897985278686458723478487730777013493485269792306712068529093908922998,
    116420483742129830373072281238515473188678834575896313882435705667974581596,
    137982934538092672662758883253167376707453593859638818635316848713324269690,
    161063810183668047394074359662045470575022660486975693464479678512252676560,
    185566301611743188002417533465002673987545500104919114509133502740234043011,
    211387636958013648091095380729760613573001356929902235973801300286131501833,
    238419512638883483160887065431245736855406189094057946209885226390292772626,
    266548547624520797727535569174600745381593947870741527909065402432602803279,
    295656759004641635041887252092683356770038578502555967614424508337189730758,
    325622056853919630920091031364796041932845175015803711983938516109359202966,
    356318756322272211632056769341601156074220847099480110545749983915500077866,
    387618104802655469387567279912653861280719097979172596917628679477409029051,
    419388821965554140971781304608251152612812810129052441148378681221741828950,
    451497650395268650534973022073187739923631885349531506784709617027597981869,
    483809914518565318983338878423932778977018598819240953787498389991311090398,
    516190085481434681016661121576067221022981401180759046212501610008688909602,
    548502349604731349465026977926812260076368114650468493215290382972402018131,
    580611178034445859028218695391748847387187189870947558851621318778258171050,
    612381895197344530612432720087346138719280902020827403082371320522590970949,
    643681243677727788367943230658398843925779152900519889454250016084499922134,
    674377943146080369079908968635203958067154824984196288016061483890640797034,
    704343240995358364958112747907316643229961421497444032385575491662810269242,
    733451452375479202272464430825399254618406052129258472090934597567397196721,
    761580487361116516839112934568754263144593810905942053790114773609707227374,
    788612363041986351908904619270239386426998643070097764026198699713868498167,
    814433698388256811997582466534997326012454499895080885490866497259765956989,
    838936189816331952605925640337954529424977339513024306535520321487747323440,
    862017065461907327337241116746832623292546406140361181364683151286675730310,
    883579516257870169626927718761484526811321165424103686117564294332025418404,
    903533102014721313541276521512269222986506514730207693287931470906091077002,
    921794130812196765355544922259828024935443505868776200757456599949420527345,
    938286010137123942952846777402548377280824266864980996373937875937336355070,
    952939568357784836411037417835505894156131099913705422676242712735508411560,
    965693345353277166557087190050800633859998542809475214935302432126536521109,
    976493851580215430361480333012859171604270665911959368431973801746972935293,
    985295796273123625230705991900330028651216955815441853014186176082661654564,
    992062291861413428872291800013299415294619611708692364978825083992764889000,
    996765086133175378773964375424537059178307374797335964808575919049377309103,
    999385503626213059300270745781556820044468825138360519306470240687729421804,
    10^75]
  let cs : List ℚ := (List.range 48).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (48 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (48 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 48
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (48 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 48 k * Nat.fast_choose (48 + k) 48 * ((D ^ 48 : ℕ) : ℤ) -
        ((List.range 48).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (48 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 48 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 48 D scale
    (fun i => ns.getD (min i (48 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (48 + 1) * D ^ (2 * 48 + 2) * Nat.factorial (2 * 48 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 48 + 2),
        (∑ i ∈ Finset.range (48 + 1),
          if i ≤ k ∧ k ≤ i + 48 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 48 i * Nat.fast_choose (48 + i) 48 *
              Nat.fast_choose (48 + 1) (k - i) * (4088 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (48 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 48 + 2 - (k + 1)) * (((2 * 48 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (48 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (48 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (48 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 48 + 1).factorial : ℚ) / (Nat.factorial 48 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 48 4088 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 53 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((4088 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow54_S3 :
    higherFactor 54 ((⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 54 := by
  let D : ℕ := 10 ^ (27 + 54)
  let scale : ℕ := Nat.fast_choose (2 * 54) 54
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((51558825223724400 : ℚ) * (10 : ℚ) ^ 87)
  let ns : List ℕ := [0,
    486666566329508074464446508020753400978607101519834159174892622954681297104083,
    2562441490830557540555002025648670257936620556500085691921659074927600276127346,
    6289681301328220723927139798226869232981854580380706124429480916434562929405118,
    11656835571048381399994964005846571266097013379998293987813985338421095107863807,
    18646177107038208371503036547305028231540912648981214818726772621370865437396881,
    27234512417502073118081488546909793718281705749506796618891270548933671804507538,
    37393320066674256871861969760104306572207903216582877965964495534615149508529771,
    49088856857649209621266384305786017818035797605540762859981981743321963188733057,
    62282272967215530291045332138694588756726257596491913979816544589864532160101339,
    76929742014613525287056244563578749801683809892929171302399325800621005461791650,
    92982607043216082265180847962400527586204908383193012253122345599914329854886538,
    110387542326872989232025692579733672125555452585474870445816002213362983065151708,
    129086730595407841857116865623210999530135427508592198479630986009470661188446935,
    149018055140413540307214511515164699365594444755160280460532810911568358316303139,
    170115306184008437653855088571889762605520875702512475666277136130920308496727763,
    192308400834436314635031089919135849702013652935250688904745175030113728108420919,
    215523615902395285134187582911423028613079281412894190664713657020221440884802413,
    239683832807033463336491430625117940560316572374560389773476861250318909674992802,
    264708793759308858158393931836128698784276680092789978042135986962307520531794890,
    290515368372397735981948651268744997399604908287476208634505421221495364449483630,
    317017829813904409007833945917256296938981305148179200191717934056870277666045304,
    344128139582765885558724804923938114303525751444908991490413410761996541077356807,
    371756239965001349961294392773495848636539063454612923756028738412000481249313089,
    399810353196893215110698768585350984772928406954224540623216620557770301620547012,
    428197286341871923026455118550605419352647491869966129382737369941178246681309587,
    456822740868375892357278411115625181815299231256468206025985003876063046379922186,
    485591625900329111171882076249886473505272728911046075814252380493517381729629732,
    514408374099670888828117923750113526494727271088953924185747619506482618270370268,
    543177259131624107642721588884374818184700768743531793974014996123936953620077814,
    571802713658128076973544881449394580647352508130033870617262630058821753318690413,
    600189646803106784889301231414649015227071593045775459376783379442229698379452988,
    628243760034998650038705607226504151363460936545387076243971261587999518750686911,
    655871860417234114441275195076061885696474248555091008509586589238003458922643193,
    682982170186095590992166054082743703061018694851820799808282065943129722333954696,
    709484631627602264018051348731255002600395091712523791365494578778504635550516370,
    735291206240691141841606068163871301215723319907210021957864013037692479468205110,
    760316167192966536663508569374882059439683427625439610226523138749681090325007198,
    784476384097604714865812417088576971386920718587105809335286342979778559115197587,
    807691599165563685364968910080864150297986347064749311095254824969886271891579081,
    829884693815991562346144911428110237394479124297487524333722863869079691503272237,
    850981944859586459692785488484835300634405555244839719539467189088431641683696861,
    870913269404592158142883134376789000469864572491407801520369013990529338811553065,
    889612457673127010767974307420266327874444547414525129554183997786637016934848292,
    907017392956783917734819152037599472413795091616806987746877654400085670145113462,
    923070257985386474712943755436421250198316190107070828697600674199378994538208350,
    937717727032784469708954667861305411243273742403508086020183455410135467839898661,
    950911143142350790378733615694213982181964202394459237140018018256678036811266943,
    962606679933325743128138030239895693427792096783417122034035504465384850491470229,
    972765487582497926881918511453090206281718294250493203381108729451066328195492462,
    981353822892961791628496963452694971768459087351018785181273227378629134562603119,
    988343164428951618600005035994153428733902986620001706012186014661578904892136193,
    993710318698671779276072860201773130767018145419619293875570519083565437070594882,
    997437558509169442459444997974351329742063379443499914308078340925072399723872654,
    999513333433670491925535553491979246599021392898480165840825107377045318702895917,
    10^81]
  let cs : List ℚ := (List.range 54).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (54 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (54 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 54
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (54 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 54 k * Nat.fast_choose (54 + k) 54 * ((D ^ 54 : ℕ) : ℤ) -
        ((List.range 54).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (54 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 54 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 54 D scale
    (fun i => ns.getD (min i (54 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (54 + 1) * D ^ (2 * 54 + 2) * Nat.factorial (2 * 54 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 54 + 2),
        (∑ i ∈ Finset.range (54 + 1),
          if i ≤ k ∧ k ≤ i + 54 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 54 i * Nat.fast_choose (54 + i) 54 *
              Nat.fast_choose (54 + 1) (k - i) * (4311 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (54 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 54 + 2 - (k + 1)) * (((2 * 54 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (54 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (54 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (54 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 54 + 1).factorial : ℚ) / (Nat.factorial 54 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 54 4311 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 54 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((4311 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow55_S3 :
    higherFactor 56 ((⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 55 := by
  let D : ℕ := 10 ^ (27 + 56)
  let scale : ℕ := Nat.fast_choose (2 * 56) 56
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((25406220827315102 : ℚ) * (10 : ℚ) ^ 92)
  let ns : List ℕ := [0,
    45282809926720782342308745454786891199051077012181511392137076272202363397160742,
    238438695946512639184561995052952722573077238300481273307288363726641548525402724,
    585314222991924445503741823825689161772942838769191752128450438281703619004178075,
    1084914542987180831150472423090593438649305112488578807976181517890318187695627940,
    1735704904725490818690251197245215089122439067116828594433367372878063910521128383,
    2535676021901868217663119860253596655521823870592773892656492286193197044983146339,
    3482355987625184972636363835419957348659284700155248662969915118298857748929916272,
    4572818978967225457694635502137911023389446559520654213407692615878848159503680387,
    5803694583608622960549385709535663624700929488395537404623974672292544685168609103,
    7171178311862568229850430661656469796316291264506785966882415158941635984269058578,
    8671043392855917416393651277157483832847891201806995680139639756908982437960753680,
    10298653855306675098499584575699976117139834915837897725611536072057407115824911986,
    12048978864743554889879335277705306631758137536317526533485791670662209098423413732,
    13916608277490595823870310647622327132797574035713087282222735898052553780210408733,
    15895769365276477224921926101508183344744531626939490289363957180376829705082752689,
    17980344659649655286603070196859346053809671352609708459150145648673511608576299921,
    20163890861466833994793239143079580838974956537902781763337057343514253568730181934,
    22439658757223269062281824271184169873716871082375487830588380515268264965897128548,
    24800614080780914290238779939068093114534702532299124877936216299423843749769597404,
    27239459256077021052558420933769522004638654724804606009901842149154058819285134196,
    29748655953645436094056651869853855267231430881585463712849697345381979131762163389,
    32320448391252273951514633648338379718266060280941401176579009221086764850738288685,
    34946887306638966547345288343738282803746407693780826465158221695375877774153156038,
    37619854528283139801351672251473651356016837842861649695490488386011297526185888224,
    40331088068236237087990763849365791909191630361809937048192086375179975996406824069,
    43072207659481187899355670978075470232425474576873572425831577060530335396400078893,
    45834740658878231277985632227966877590800629290548472705445571289981003615647034635,
    48610148235636228145296940161253973905581169842661275611937542206666393531703468439,
    51389851764363771854703059838746026094418830157338724388062457793333606468296531561,
    54165259341121768722014367772033122409199370709451527294554428710018996384352965365,
    56927792340518812100644329021924529767574525423126427574168422939469664603599921107,
    59668911931763762912009236150634208090808369638190062951807913624820024003593175931,
    62380145471716860198648327748526348643983162157138350304509511613988702473814111776,
    65053112693361033452654711656261717196253592306219173534841778304624122225846843962,
    67679551608747726048485366351661620281733939719058598823420990778913235149261711315,
    70251344046354563905943348130146144732768569118414536287150302654618020868237836611,
    72760540743922978947441579066230477995361345275195393990098157850845941180714865804,
    75199385919219085709761220060931906885465297467700875122063783700576156250230402596,
    77560341242776730937718175728815830126283128917624512169411619484731735034102871452,
    79836109138533166005206760856920419161025043462097218236662942656485746431269818066,
    82019655340350344713396929803140653946190328647390291540849854351326488391423700079,
    84104230634723522775078073898491816655255468373060509710636042819623170294917247311,
    86083391722509404176129689352377672867202425964286912717777264101947446219789591267,
    87951021135256445110120664722294693368241862463682473466514208329337790901576586268,
    89701346144693324901500415424300023882860165084162102274388463927942592884175088014,
    91328956607144082583606348722842516167152108798193004319860360243091017562039246320,
    92828821688137431770149569338343530203683708735493214033117584841058364015730941422,
    94196305416391377039450614290464336375299070511604462595376025327707455314831390897,
    95427181021032774542305364497862088976610553440479345786592307384121151840496319613,
    96517644012374815027363636164580042651340715299844751337030084881701142251070083728,
    97464323978098131782336880139746403344478176129407226107343507713806802955016853661,
    98264295095274509181309748802754784910877560932883171405566632627121936089478871617,
    98915085457012819168849527576909406561350694887511421192023818482109681812304372060,
    99414685777008075554496258176174310838227057161230808247871549561718296380995821925,
    99761561304053487360815438004947047277426922761699518726692711636273358451474597276,
    99954717190073279217657691254545213108800948922987818488607862923727797636602839258,
    10^83]
  let cs : List ℚ := (List.range 56).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (56 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (56 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 56
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (56 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 56 k * Nat.fast_choose (56 + k) 56 * ((D ^ 56 : ℕ) : ℤ) -
        ((List.range 56).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (56 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 56 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 56 D scale
    (fun i => ns.getD (min i (56 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (56 + 1) * D ^ (2 * 56 + 2) * Nat.factorial (2 * 56 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 56 + 2),
        (∑ i ∈ Finset.range (56 + 1),
          if i ≤ k ∧ k ≤ i + 56 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 56 i * Nat.fast_choose (56 + i) 56 *
              Nat.fast_choose (56 + 1) (k - i) * (4386 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (56 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 56 + 2 - (k + 1)) * (((2 * 56 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (56 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (56 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (56 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 56 + 1).factorial : ℚ) / (Nat.factorial 56 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 56 4386 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 55 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((4386 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow56_S3 :
    higherFactor 59 ((⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 56 := by
  let D : ℕ := 10 ^ (27 + 59)
  let scale : ℕ := Nat.fast_choose (2 * 59) 59
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((31712366314170182 : ℚ) * (10 : ℚ) ^ 99)
  let ns : List ℕ := [0,
    40832304535265812178799024766090751288701483498864572446384936417240488461281402346,
    215017980837701765639908828327584616907211154570438649600790000705257610552761155604,
    527881743313453410890803248864710326337235998835032871527995431839058967138651582361,
    978621302164215577519600929836611226872107443014849470207723363201388187226065641398,
    1565988915910923432318333016371897116755527833509075718284385408486304207151449852314,
    2288349531152447206838344390717503146304593086272643718438422167491817233349799910689,
    3143690482327307029743076447835505754469893676442647003665388786057389636138365709002,
    4129628060592235932372925739237708656342825499809800326080315942853014029771493763863,
    5243414412826395731785158526877036248523143029500036171623031978650585784181118303074,
    6481945285355886951828688344792739935790652630190617114244144789964671638398999430518,
    7841768709156389926482452301388168076488701959138390371135054238096419534951659661353,
    9319094635589421428245511308939977629464796745517627314828804160845649252733120289592,
    10909805506881954718366059361625868598516652152480278466504487088201297734963307079097,
    12609467736067988405537121049339380603955253300724275449352762734078075716572155894677,
    14413344066140113420204213901704532304461877359884388297704173164322657476795684877128,
    16316406774753138648798639362237315779246786244222705677120903431543711976868890979847,
    18313351688057495124370953491249604372405081178051886854998648098540970026790972961835,
    20398612964798492776791192012173283009787591515965316204172333505994710833998981164600,
    22566378609580180781387184980649707127966334083799534917768438294674787880724617801266,
    24810606672114101061595635977134555392450967555106207056801053801365157182678800993645,
    27125042087336665488689236978251924591178711204383289104870665142257778719313078677287,
    29503234109479051663858815312206043949263926866088329139294789204166173514805345345356,
    31938554291510259500384377383297552102329301991258029789201472382203786727631188479708,
    34424214959849314984081992544712512493717038119850982903671748302426203373883210978187,
    36953288132859414419469186629286080999822775828343481917799277246579119988509614180117,
    39518724830398172753831660468425445183397476284275341268442848042028236428579247080263,
    42113374720607101594239107186422284793791268789864840581552384890633024153735371343446,
    44730006049182792808154280611906535647303729453158885414826901409646277960355078568546,
    47361325795584499802415983569833073108764961524541094734298878699757688744296302666576,
    50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    52638674204415500197584016430166926891235038475458905265701121300242311255703697333424,
    55269993950817207191845719388093464352696270546841114585173098590353722039644921431454,
    57886625279392898405760892813577715206208731210135159418447615109366975846264628656554,
    60481275169601827246168339531574554816602523715724658731557151957971763571420752919737,
    63046711867140585580530813370713919000177224171656518082200722753420880011490385819883,
    65575785040150685015918007455287487506282961880149017096328251697573796626116789021813,
    68061445708489740499615622616702447897670698008741970210798527617796213272368811520292,
    70496765890520948336141184687793956050736073133911670860705210795833826485194654654644,
    72874957912663334511310763021748075408821288795616710895129334857742221280686921322713,
    75189393327885898938404364022865444607549032444893792943198946198634842817321199006355,
    77433621390419819218612815019350292872033665916200465082231561705325212119275382198734,
    79601387035201507223208807987826716990212408484034683795827666494005289166001018835400,
    81686648311942504875629046508750395627594918821948113145001351901459029973209027038165,
    83683593225246861351201360637762684220753213755777294322879096568456288023131109020153,
    85586655933859886579795786098295467695538122640115611702295826835677342523204315122872,
    87390532263932011594462878950660619396044746699275724550647237265921924283427844105323,
    89090194493118045281633940638374131401483347847519721533495512911798702265036692920903,
    90680905364410578571754488691060022370535203254482372685171195839154350747266879710408,
    92158231290843610073517547698611831923511298040861609628864945761903580465048340338647,
    93518054714644113048171311655207260064209347369809382885755855210035328361601000569482,
    94756585587173604268214841473122963751476856970499963828376968021349414215818881696926,
    95870371939407764067627074260762291343657174500190199673919684057146985970228506236137,
    96856309517672692970256923552164494245530106323557352996334611213942610363861634290998,
    97711650468847552793161655609282496853695406913727356281561577832508182766650200089311,
    98434011084089076567681666983628102883244472166490924281715614591513695792848550147686,
    99021378697835784422480399070163388773127892556985150529792276636798611812773934358602,
    99472118256686546589109196751135289673662764001164967128472004568160941032861348417639,
    99784982019162298234360091171672415383092788845429561350399209999294742389447238844396,
    99959167695464734187821200975233909248711298516501135427553615063582759511538718597654,
    10^86]
  let cs : List ℚ := (List.range 59).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (59 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (59 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 59
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (59 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 59 k * Nat.fast_choose (59 + k) 59 * ((D ^ 59 : ℕ) : ℤ) -
        ((List.range 59).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (59 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 59 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 59 D scale
    (fun i => ns.getD (min i (59 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (59 + 1) * D ^ (2 * 59 + 2) * Nat.factorial (2 * 59 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 59 + 2),
        (∑ i ∈ Finset.range (59 + 1),
          if i ≤ k ∧ k ≤ i + 59 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 59 i * Nat.fast_choose (59 + i) 59 *
              Nat.fast_choose (59 + 1) (k - i) * (4508 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (59 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 59 + 2 - (k + 1)) * (((2 * 59 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (59 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (59 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (59 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 59 + 1).factorial : ℚ) / (Nat.factorial 59 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 59 4508 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 56 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((4508 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert


set_option maxHeartbeats 20000000 in
private theorem envRow57_S3 :
    higherFactor 59 ((⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ : PrintedRow).deltaQ : ℝ) ≤ envelopeFLowS3 57 := by
  let D : ℕ := 10 ^ (27 + 59)
  let scale : ℕ := Nat.fast_choose (2 * 59) 59
  let eps : ℚ := 1 / 10 ^ 22
  let cap : ℚ := ((31712366312267440 : ℚ) * (10 : ℚ) ^ 99)
  let ns : List ℕ := [0,
    40832304535265812178799024766090751288701483498864572446384936417240488461281402346,
    215017980837701765639908828327584616907211154570438649600790000705257610552761155604,
    527881743313453410890803248864710326337235998835032871527995431839058967138651582361,
    978621302164215577519600929836611226872107443014849470207723363201388187226065641398,
    1565988915910923432318333016371897116755527833509075718284385408486304207151449852314,
    2288349531152447206838344390717503146304593086272643718438422167491817233349799910689,
    3143690482327307029743076447835505754469893676442647003665388786057389636138365709002,
    4129628060592235932372925739237708656342825499809800326080315942853014029771493763863,
    5243414412826395731785158526877036248523143029500036171623031978650585784181118303074,
    6481945285355886951828688344792739935790652630190617114244144789964671638398999430518,
    7841768709156389926482452301388168076488701959138390371135054238096419534951659661353,
    9319094635589421428245511308939977629464796745517627314828804160845649252733120289592,
    10909805506881954718366059361625868598516652152480278466504487088201297734963307079097,
    12609467736067988405537121049339380603955253300724275449352762734078075716572155894677,
    14413344066140113420204213901704532304461877359884388297704173164322657476795684877128,
    16316406774753138648798639362237315779246786244222705677120903431543711976868890979847,
    18313351688057495124370953491249604372405081178051886854998648098540970026790972961835,
    20398612964798492776791192012173283009787591515965316204172333505994710833998981164600,
    22566378609580180781387184980649707127966334083799534917768438294674787880724617801266,
    24810606672114101061595635977134555392450967555106207056801053801365157182678800993645,
    27125042087336665488689236978251924591178711204383289104870665142257778719313078677287,
    29503234109479051663858815312206043949263926866088329139294789204166173514805345345356,
    31938554291510259500384377383297552102329301991258029789201472382203786727631188479708,
    34424214959849314984081992544712512493717038119850982903671748302426203373883210978187,
    36953288132859414419469186629286080999822775828343481917799277246579119988509614180117,
    39518724830398172753831660468425445183397476284275341268442848042028236428579247080263,
    42113374720607101594239107186422284793791268789864840581552384890633024153735371343446,
    44730006049182792808154280611906535647303729453158885414826901409646277960355078568546,
    47361325795584499802415983569833073108764961524541094734298878699757688744296302666576,
    50000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
    52638674204415500197584016430166926891235038475458905265701121300242311255703697333424,
    55269993950817207191845719388093464352696270546841114585173098590353722039644921431454,
    57886625279392898405760892813577715206208731210135159418447615109366975846264628656554,
    60481275169601827246168339531574554816602523715724658731557151957971763571420752919737,
    63046711867140585580530813370713919000177224171656518082200722753420880011490385819883,
    65575785040150685015918007455287487506282961880149017096328251697573796626116789021813,
    68061445708489740499615622616702447897670698008741970210798527617796213272368811520292,
    70496765890520948336141184687793956050736073133911670860705210795833826485194654654644,
    72874957912663334511310763021748075408821288795616710895129334857742221280686921322713,
    75189393327885898938404364022865444607549032444893792943198946198634842817321199006355,
    77433621390419819218612815019350292872033665916200465082231561705325212119275382198734,
    79601387035201507223208807987826716990212408484034683795827666494005289166001018835400,
    81686648311942504875629046508750395627594918821948113145001351901459029973209027038165,
    83683593225246861351201360637762684220753213755777294322879096568456288023131109020153,
    85586655933859886579795786098295467695538122640115611702295826835677342523204315122872,
    87390532263932011594462878950660619396044746699275724550647237265921924283427844105323,
    89090194493118045281633940638374131401483347847519721533495512911798702265036692920903,
    90680905364410578571754488691060022370535203254482372685171195839154350747266879710408,
    92158231290843610073517547698611831923511298040861609628864945761903580465048340338647,
    93518054714644113048171311655207260064209347369809382885755855210035328361601000569482,
    94756585587173604268214841473122963751476856970499963828376968021349414215818881696926,
    95870371939407764067627074260762291343657174500190199673919684057146985970228506236137,
    96856309517672692970256923552164494245530106323557352996334611213942610363861634290998,
    97711650468847552793161655609282496853695406913727356281561577832508182766650200089311,
    98434011084089076567681666983628102883244472166490924281715614591513695792848550147686,
    99021378697835784422480399070163388773127892556985150529792276636798611812773934358602,
    99472118256686546589109196751135289673662764001164967128472004568160941032861348417639,
    99784982019162298234360091171672415383092788845429561350399209999294742389447238844396,
    99959167695464734187821200975233909248711298516501135427553615063582759511538718597654,
    10^86]
  let cs : List ℚ := (List.range 59).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (59 + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (59 + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) 59
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have hres : ((∑ k ∈ Finset.range (59 + 1),
      |(-1 : ℤ)^k * Nat.fast_choose 59 k * Nat.fast_choose (59 + k) 59 * ((D ^ 59 : ℕ) : ℤ) -
        ((List.range 59).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            (((ns.getD (min (j + 1) (59 + 1)) 0 : ℕ) : ℤ)) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ 59 : ℕ) : ℚ) := by
    decide +kernel
  have herr := coefficient_error_bound_S3 59 D scale
    (fun i => ns.getD (min i (59 + 1)) 0) eps (by positivity) hres
  have hmoment :
      let PD : ℕ := (10 ^ 12 : ℕ) ^ (59 + 1) * D ^ (2 * 59 + 2) * Nat.factorial (2 * 59 + 2)
      let GN : ℤ := ∑ k ∈ Finset.range (2 * 59 + 2),
        (∑ i ∈ Finset.range (59 + 1),
          if i ≤ k ∧ k ≤ i + 59 + 1 then
            (-1 : ℤ)^i * Nat.fast_choose 59 i * Nat.fast_choose (59 + i) 59 *
              Nat.fast_choose (59 + 1) (k - i) * (4506 : ℤ) ^ (k - i) *
              ((10 ^ 12 : ℕ) : ℤ) ^ (59 + 1 - (k - i))
          else 0) *
        ((D : ℤ) ^ (2 * 59 + 2 - (k + 1)) * (((2 * 59 + 2).factorial / (k + 1) : ℕ) : ℤ) *
          (∑ q ∈ Finset.range (59 + 1), (-1 : ℤ)^q *
            (((ns.getD (min (q + 1) (59 + 1)) 0 : ℕ) : ℤ) ^ (k + 1) -
              ((ns.getD (min q (59 + 1)) 0 : ℕ) : ℤ) ^ (k + 1))))
      ((2 * 59 + 1).factorial : ℚ) / (Nat.factorial 59 : ℚ) * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap := by
    decide +kernel
  have hcert := higherFactor_from_grouped_certificate_S3 59 4506 (10 ^ 12) D scale eps cap ns cs
    (by norm_num) (by positivity) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num) hlencs hevalcs herr (by decide +kernel) hmoment
  have hcap : (cap : ℝ) = envelopeFLowS3 57 := by norm_num [cap, envelopeFLowS3]
  have hdelta : (((4506 : ℕ) / (10 ^ 12 : ℕ) : ℚ) : ℝ) = ((⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ : PrintedRow).deltaQ : ℝ) := by
    norm_num [PrintedRow.deltaQ]
  rw [← hdelta, ← hcap]
  exact hcert

/-- LEAF: page 5 display 2.21 and page 9 display 2.58, the factor F of B2: the normalized
weighted L1 mass higherFactor m delta of the m-th derivative of the weight (4 t (1 - t))^m is at
most the mpmath value envelopeFLowS3 at the m and delta of each of the sixteen rows of log index
at most 57 of Table 2 on page 13. The in-tree bound higher_factor_bound by Cauchy-Schwarz,
lambdaHigher, is too large by the factor about 1/0.860, so this needs the true integral, for
example by the sign pattern of the m-th derivative between its m simple roots. Class HARD. -/
theorem envelope_F_low_S3 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    higherFactor r.m (r.deltaQ : ℝ) ≤ envelopeFLowS3 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact envRow0_S3
  · exact envRow43_S3
  · exact envRow44_S3
  · exact envRow45_S3
  · exact envRow46_S3
  · exact envRow47_S3
  · exact envRow48_S3
  · exact envRow49_S3
  · exact envRow50_S3
  · exact envRow51_S3
  · exact envRow52_S3
  · exact envRow53_S3
  · exact envRow54_S3
  · exact envRow55_S3
  · exact envRow56_S3
  · exact envRow57_S3
  · exfalso; norm_num at hlow
  · exfalso; norm_num at hlow
  · exfalso; norm_num at hlow
  · exfalso; norm_num at hlow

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
