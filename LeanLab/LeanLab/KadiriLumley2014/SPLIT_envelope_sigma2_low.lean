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
  sorry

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
