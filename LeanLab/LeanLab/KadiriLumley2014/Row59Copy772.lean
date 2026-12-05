/-
P0059 Kadiri and Lumley 2014, arXiv 1407.7902v1, page 8 Lemma 2.6 and page 9 display 2.64.
Moved out of Row59Budget.lean on 2026-12-05: a verbatim namespaced copy of EndpointLowZeros772 and
EndpointPhase772, made while those files did not build on main. Main builds them again since
commit 1dc2f09e28, so Row59Budget now imports the originals and nothing imports this file.
Kept only because its declarations are sealed; candidate for old/.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_high_pieces
import LeanLab.KadiriLumley2014.Decomp399a
import LeanLab.HelfgottMajor.ZetaRealSegment1123
import LeanLab.KadiriLumley2014.EndpointTail772
import LeanLab.KadiriLumley2014.RosserCountTransfer772
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


/-! Verbatim copy of EndpointLowZeros772.lean and EndpointPhase772.lean, CODEX task772 of
2026-12-02, in the namespace LeanLab.KadiriLumley2014.Task92.Row59Copy. On main since commit 32316420b2 of 2026-12-04,
SPLIT_table_endpoint_budget_low_env.lean declares nine of the same full names, so
EndpointLowZeros772 and EndpointPhase772 no longer build. The copies here are unchanged apart
from the namespace, which makes every internal reference resolve to the copy first. Retire this
block once main builds EndpointPhase772 again. AI wrote this note. -/

namespace LeanLab.KadiriLumley2014.Task92.Row59Copy

open Finset Real Task64 Task259
open scoped ComplexConjugate

/-- The strip zeros in the ordinate decomposition of Lemma 2.6 have nonzero ordinate. -/
theorem stripZero_im_ne_zero
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : (ρ : ℂ).im ≠ 0 := by
  intro h
  have hz : ((ρ : ℂ).re : ℂ) = ρ := Complex.ext (by simp) (by simpa using h.symm)
  exact LeanLab.HelfgottMajor.ZetaRealSegment1123.zeta_ne_zero_of_real ρ.2.2.1 ρ.2.2.2
    (by rw [hz]; exact ρ.2.1)

/-- Pairing the signs in the finite ordinate decomposition of Lemma 2.6. -/
theorem sum_abs_ordinate_le (p : ℝ → Prop) [DecidablePred p]
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (f : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ)
    (hconj : ∀ ρ, f (stripZeroConjS1k ρ) = f ρ) {B : ℝ}
    (hbound : ∀ w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ p (ρ : ℂ).im) → ∑ ρ ∈ w, f ρ ≤ B) :
    ∑ ρ ∈ s.filter (fun ρ => p |ρ.1.im|), f ρ ≤ 2 * B := by
  classical
  let t := s.filter (fun ρ => p |ρ.1.im|)
  change ∑ ρ ∈ t, f ρ ≤ 2 * B
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ => 0 < ρ.1.im)]
  have hpos : ∑ ρ ∈ t.filter (fun ρ => 0 < ρ.1.im), f ρ ≤ B := by
    apply hbound
    intro ρ hρ
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hρ
    exact ⟨hp, by simpa only [abs_of_pos hp] using (Finset.mem_filter.mp ht).2⟩
  have hneg : ∑ ρ ∈ t.filter (fun ρ => ¬ 0 < ρ.1.im), f ρ ≤ B := by
    have himage := hbound ((t.filter (fun ρ => ¬ 0 < ρ.1.im)).image stripZeroConjS1k) (by
      intro z hz
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hρ
      have hlt : (ρ : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt hp) (stripZero_im_ne_zero ρ)
      have hT := (Finset.mem_filter.mp ht).2
      rw [abs_of_neg hlt] at hT
      simpa [stripZeroConjS1k] using And.intro (neg_pos.mpr hlt) hT)
    rw [Finset.sum_image stripZeroConjS1k_injective.injOn] at himage
    simpa only [hconj] using himage
  linarith

/-- Both conjugate zeros have the same summand in display 2.19. -/
theorem zeroSummand_conj {m : ℕ} {δ u X : ℝ} (hδ : 0 ≤ δ)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    zeroSummand m δ u X (stripZeroConjS1k ρ) = zeroSummand m δ u X ρ := by
  have hne : (ρ : ℂ) ≠ 1 := fun h => (ne_of_lt ρ.2.2.2) (by rw [h]; simp)
  unfold zeroSummand
  change (analyticOrderNatAt riemannZeta (conj (ρ : ℂ)) : ℝ) *
      ‖smoothingG m δ u (conj (ρ : ℂ))‖ * X ^ ((conj (ρ : ℂ)).re - 1) = _
  rw [analyticOrderNatAt_zeta_conj_S1k hne, Complex.conj_re,
    Task301.smoothingG_norm_conj m hδ u (ρ : ℂ)]

/-- The count-only bound for the first band, display 2.53 with the second choice in 2.52.
CONDITIONAL ON the verified height and an upper zero count. -/
theorem low_height_smoothing_sum_le {m : ℕ} {δ u X N : ℝ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hRH : VerifiedHeight 1132491) (hN : Task399.inclusiveCount 1132491 ≤ N)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491), zeroSummand m δ u X ρ ≤
      4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * N * X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * X ^ (-(1 / 2) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcount (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ 1132491) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * N := by
    have hre (ρ) (hρ : ρ ∈ w) : (ρ : ℂ).re = 1 / 2 :=
      hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le (hw ρ hρ).1.le (hw ρ hρ).2
    let g : ℂ → ℝ := fun z => if z.im ≤ 1132491 then 1 else 0
    let F := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := Task399.inclusiveCount_summable 1132491
    have hsum : ∑ ρ ∈ w, F ρ ≤ N :=
      (hF.sum_le_tsum w (fun ρ _ => by dsimp [F, g]; split_ifs <;> positivity)).trans hN
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        have hG := smoothingG_norm_half m hδ hu (hre ρ hρ)
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, F, g, (hw ρ hρ).1, hre ρ hρ, (hw ρ hρ).2,
          ite_true, mul_one, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (2 * (1 + δ / 2) / (Real.exp (u / 2) + 1)) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ c * N := mul_le_mul_of_nonneg_left hsum hc
  calc
    _ ≤ 2 * (c * N) := sum_abs_ordinate_le (· ≤ 1132491) s _ (zeroSummand_conj hδ) hcount
    _ = _ := by dsimp only [c]; ring

/-- A rational upper bound for the inverse square root of Euler's number. -/
private theorem exp_neg_half_le : Real.exp (-(1 / 2 : ℝ)) ≤ 0.60653065975 := by
  have he : (0.60653065975 : ℝ)⁻¹ ^ 2 ≤ Real.exp 1 := by
    have h : (0.60653065975 : ℝ)⁻¹ ^ 2 ≤ 2.7182818283 := by norm_num
    exact h.trans Real.exp_one_gt_d9.le
  rw [Real.exp_neg, Real.exp_half]
  have h := Real.le_sqrt_of_sq_le he
  exact inv_le_comm₀ (Real.sqrt_pos.2 (Real.exp_pos 1)) (by norm_num) |>.mpr h

/-- A rational upper bound for the endpoint inverse square root on the Table 2 rows. -/
theorem endpoint_inverse_sqrt_le {r : PrintedRow} (hr : r ∈ tableTwo) :
    rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      ((1 + (r.deltaQ : ℝ) / 2) / (1 - (r.uQ : ℝ) / 2)) *
        (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hden : 0 < Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ)) := by positivity
  have hthr : 0 < r.threshold := by
    unfold PrintedRow.threshold
    split_ifs
    · norm_num [evenBase]
    · positivity
  have hscale : rowEndpointX r ^ (-(1 / 2) : ℝ) = r.threshold ^ (-(1 / 2) : ℝ) *
      (Real.exp ((r.uQ : ℝ) / 2) * Real.sqrt (1 + (r.deltaQ : ℝ))) := by
    unfold rowEndpointX
    rw [Real.div_rpow hthr.le hden.le, Real.rpow_neg hden.le, div_inv_eq_mul, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (Real.exp_nonneg _), ← Real.exp_half]
  have he : Real.exp ((r.uQ : ℝ) / 2) ≤ 1 / (1 - (r.uQ : ℝ) / 2) :=
    Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have hs : Real.sqrt (1 + (r.deltaQ : ℝ)) ≤ 1 + (r.deltaQ : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith [sq_nonneg (r.deltaQ : ℝ)]
  have hscalar : r.threshold ^ (-(1 / 2) : ℝ) ≤
      (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) := by
    unfold PrintedRow.threshold
    split_ifs
    · have h : (evenBase : ℝ) = (2000000000 : ℝ) ^ 2 := by norm_num [evenBase]
      rw [h, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by norm_num)]
      simp
    · rw [← Real.exp_mul, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le _
  have hE0 : 0 ≤ 1 / (1 - (r.uQ : ℝ) / 2) := one_div_nonneg.mpr (by linarith)
  rw [hscale]
  calc
    _ ≤ (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) *
        ((1 / (1 - (r.uQ : ℝ) / 2)) * (1 + (r.deltaQ : ℝ) / 2)) := by gcongr
    _ = _ := by ring

/-- A rational coefficient bound at the Table 2 endpoints for the count estimates in displays 2.53 and 2.54. -/
private theorem endpoint_count_factor_le {r : PrintedRow} (hr : r ∈ tableTwo) :
    4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) *
      rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      2 * (1 + (r.deltaQ : ℝ) / 2) ^ 2 / (1 - (r.uQ : ℝ) / 2) *
        (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex) := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hG : 4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) ≤
      2 * (1 + (r.deltaQ : ℝ) / 2) := by
    have h := Real.one_le_exp (by positivity : 0 ≤ (r.uQ : ℝ) / 2)
    have hd : 0 ≤ 1 + (r.deltaQ : ℝ) / 2 := by positivity
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hd]
  calc
    _ ≤ 2 * (1 + (r.deltaQ : ℝ) / 2) * rowEndpointX r ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hX _)
    _ ≤ 2 * (1 + (r.deltaQ : ℝ) / 2) *
        (((1 + (r.deltaQ : ℝ) / 2) / (1 - (r.uQ : ℝ) / 2)) *
          (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex)) :=
      mul_le_mul_of_nonneg_left (endpoint_inverse_sqrt_le hr) (by positivity)
    _ = _ := by ring

/-- Exponential certificates bound the logarithm in the Rosser main term for the middle band. -/
theorem log_ratio_le_of_exp_series {T f : ℝ} {k : ℕ} (hT : 0 < T) (hf : 0 ≤ f)
    (hcert : T / (2 * 3.14159265358979323846) ≤ (2.7182818283 : ℝ) ^ k *
      (∑ j ∈ Finset.range 12, f ^ j / (j.factorial : ℝ))) :
    Real.log (T / (2 * π)) ≤ (k : ℝ) + f := by
  have hπ := Real.pi_gt_d20.le
  have hs := Real.sum_le_exp_of_nonneg hf 12
  have hk : (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
  calc
    _ ≤ T / (2 * 3.14159265358979323846) :=
      div_le_div_of_nonneg_left hT.le (by norm_num) (by linarith)
    _ ≤ _ := hcert
    _ ≤ _ := mul_le_mul hk hs (Finset.sum_nonneg fun _ _ => by positivity) (Real.exp_pos _).le

/-- The Rosser upper count at a middle-band endpoint from a logarithm certificate. -/
private theorem countMain_add_remainder_le_of_log {T c : ℝ} (hT : 2 ≤ T)
    (hH : T ≤ 30610000000) (hc : 1 ≤ c) (hlog : Real.log (T / (2 * π)) ≤ c) :
    countMain T + countRemainder T ≤ T / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 8 := by
  have hL : Real.log T ≤ 25 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hH.trans ((by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hLL : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (Real.log_pos (by linarith)),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hL.trans ((by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hratio : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith [Real.pi_gt_d20])
  have hm : T / (2 * π) * (Real.log (T / (2 * π)) - 1) ≤
      T / (2 * 3.14159265358979323846) * (c - 1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hlog 1) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hratio (by linarith))
  unfold countMain countRemainder
  linarith

set_option maxHeartbeats 1500000 in
/-- The count-based first-band upper bound fits the recorded budget on every Table 2 row. -/
theorem low_height_count_bound_le_budget {r : PrintedRow} (hr : r ∈ tableTwo) :
    4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) * 2001100 *
        rowEndpointX r ^ (-(1 / 2) : ℝ) ≤
      if r.logIndex ≤ 57 then envelopeB0BudgetS1k r.logIndex else envelopeB0HighBudgetS1k r.logIndex := by
  rw [mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (endpoint_count_factor_le hr) (show 0 ≤ (2001100 : ℝ) by norm_num)).trans ?_
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [PrintedRow.deltaQ, PrintedRow.uQ, envelopeB0BudgetS1k, envelopeB0HighBudgetS1k]

/-- Rosser's upper count at T0, with rational room for the first-band row budgets. -/
private theorem countMain_add_remainder_at_T0_le :
    countMain 1132491 + countRemainder 1132491 ≤ 2001100 := by
  have hlog := log_ratio_le_of_exp_series (T := 1132491) (k := 12) (f := 0.1021)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  exact (countMain_add_remainder_le_of_log (by norm_num) (by norm_num) (by norm_num) hlog).trans (by norm_num)

/-- The two first-band leaves from the same count bound on all twenty rows.
CONDITIONAL ON the verified height and Rosser count in Theorem 3.2. -/
theorem endpoint_sigma0_le_budget {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight 1132491) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      if r.logIndex ≤ 57 then envelopeB0BudgetS1k r.logIndex else envelopeB0HighBudgetS1k r.logIndex := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hN := (abs_le.mp (Task399.inclusive_rosser_bound hCount (T := 1132491) (by norm_num))).2
  have hc : Task399.inclusiveCount 1132491 ≤ 2001100 := by
    linarith [countMain_add_remainder_at_T0_le]
  exact (low_height_smoothing_sum_le hδ.le hu hX hRH hc s).trans (low_height_count_bound_le_budget hr)

/-- The third band bound of displays 2.57 and 2.58, with the actual derivative factor.
CONDITIONAL ON the verified height and Rosser count in Theorem 3.2. -/
theorem sigma2_smoothing_sum_le {m : ℕ} {δ u X T : ℝ}
    (hm : 2 ≤ m) (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hT : 1132491 ≤ T) (hTH : T ≤ 30610000000)
    (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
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
        · simp [F, hp])).trans (Task399.power_interval hm hT hTH hCount)
    calc
      _ ≤ ∑ ρ ∈ w, c * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hpos, hlo, hhi⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hpos.le hhi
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
    _ ≤ 2 * (c * zeroS2 m T) := sum_abs_ordinate_le (fun y => T < y ∧ y ≤ 30610000000) s _
      (zeroSummand_conj hδ.le) hcount
    _ = _ := by dsimp only [c]; ring

/-- The exact logarithmic polynomial for S1 on page 12 after display 3.7. -/
theorem zeroS1_eq_log_polynomial {T : ℝ} (hT : 0 < T) :
    let A := 1 / (2 * π) + countQ 1132491
    zeroS1 T = A / 2 * Real.log T ^ 2 - A * Real.log (2 * π) * Real.log T +
      A * (-(Real.log 1132491) ^ 2 / 2 + Real.log 1132491 * Real.log (2 * π)) +
        2 * countRemainder 1132491 / 1132491 := by
  have hT0 : (0 : ℝ) < 1132491 := by norm_num
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hmul : 0 < T * 1132491 := mul_pos hT hT0
  dsimp only
  unfold zeroS1
  rw [Real.log_div hT.ne' hT0.ne', Real.log_div (Real.sqrt_pos.mpr hmul).ne' hπ.ne',
    Real.log_sqrt hmul.le, Real.log_mul hT.ne' hT0.ne']
  ring

/-- Finite counts in the middle band of display 2.54 from the difference of inclusive counts. -/
private theorem count_ordinate_window_le {U V : ℝ} (hUV : U ≤ V)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      Task399.inclusiveCount V - Task399.inclusiveCount U := by
  let F (T : ℝ) (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
    if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
      (if (ρ : ℂ).im ≤ T then 1 else 0) else 0
  have hF (T : ℝ) : Summable (F T) := Task399.inclusiveCount_summable T
  have hsub := (hF V).sub (hF U)
  have hnonneg (ρ) : 0 ≤ F V ρ - F U ρ := by
    dsimp [F]
    split_ifs with _ hV hU hU
    · simp
    · simp
    · exact (hV (hU.trans hUV)).elim
    · simp
    · simp
  calc
    _ = ∑ ρ ∈ w, (F V ρ - F U ρ) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      obtain ⟨hp, hlo, hhi⟩ := hw ρ hρ
      simp [F, hp, not_le.mpr hlo, hhi]
    _ ≤ ∑' ρ, (F V ρ - F U ρ) := hsub.sum_le_tsum w (fun ρ _ => hnonneg ρ)
    _ = _ := (hF V).tsum_sub (hF U)

/-- The count choice in display 2.55 for the middle band in display 2.56.
CONDITIONAL ON the verified height. -/
theorem middle_height_smoothing_sum_le {m : ℕ} {δ u X U V : ℝ}
    (hδ : 0 ≤ δ) (hu : 0 < u) (hX : 0 ≤ X) (hUV : U ≤ V)
    (hRH : VerifiedHeight V)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => U < |ρ.1.im| ∧ |ρ.1.im| ≤ V), zeroSummand m δ u X ρ ≤
      4 * (1 + δ / 2) / (Real.exp (u / 2) + 1) *
        (Task399.inclusiveCount V - Task399.inclusiveCount U) * X ^ (-(1 / 2) : ℝ) := by
  classical
  let c := 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) * X ^ (-(1 / 2) : ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hb (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ c * (Task399.inclusiveCount V - Task399.inclusiveCount U) := by
    calc
      _ ≤ ∑ ρ ∈ w, c * (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hpos, _, hhi⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hpos.le hhi
        have hG := smoothingG_norm_half m hδ hu hre
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [zeroSummand, hre, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (2 * (1 + δ / 2) / (Real.exp (u / 2) + 1)) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [c]; ring
      _ = c * ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (count_ordinate_window_le hUV w hw) hc
  calc
    _ ≤ 2 * (c * (Task399.inclusiveCount V - Task399.inclusiveCount U)) :=
      sum_abs_ordinate_le (fun y => U < y ∧ y ≤ V) s _ (zeroSummand_conj hδ) hb
    _ = _ := by dsimp only [c]; ring

/-- A lower count at the left endpoint of display 2.54 that follows from the Rosser error. -/
private theorem countMain_sub_remainder_at_T0_ge :
    2001045 ≤ countMain 1132491 - countRemainder 1132491 := by
  let T : ℝ := 1132491
  have hπ := Real.pi_lt_d20.le
  have hlog : 12.10205 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by dsimp [T]; positivity), le_div_iff₀ (by positivity)]
    have he12 : Real.exp 12 ≤ (2.7182818286 : ℝ) ^ 12 := by
      rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le 12
    have hef : Real.exp 0.10205 ≤ 1.107438843 := by
      have h := (abs_le.mp (Real.exp_bound (x := (0.10205 : ℝ)) (by norm_num) (n := 8) (by norm_num))).2
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    rw [show (12.10205 : ℝ) = 12 + 0.10205 by norm_num, Real.exp_add]
    calc
      _ ≤ (2.7182818286 : ℝ) ^ 12 * 1.107438843 * (2 * 3.14159265358979323847) := by gcongr
      _ ≤ T := by norm_num [T]
  have hL : Real.log T ≤ 14 := by
    rw [Real.log_le_iff_le_exp (by norm_num [T]),
      show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (by norm_num [T] : T ≤ (2.7182818283 : ℝ) ^ 14).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _)
  have hLL : Real.log (Real.log T) ≤ 3 := by
    rw [Real.log_le_iff_le_exp (Real.log_pos (by norm_num [T])),
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hL.trans ((by norm_num : (14 : ℝ) ≤ 2.7 ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  change 2001045 ≤ countMain T - countRemainder T
  unfold countMain countRemainder
  have hp : T / (2 * 3.14159265358979323847) * (12.10205 - 1) ≤ T / (2 * π) * (Real.log (T / (2 * π)) - 1) := by
    apply mul_le_mul _ (sub_le_sub_right hlog 1) (by norm_num) (by dsimp [T]; positivity)
    exact div_le_div_of_nonneg_left (by norm_num [T]) (by positivity) (by linarith)
  norm_num [T] at hp
  linarith

set_option maxHeartbeats 5000000 in
/-- The Rosser count difference in display 2.54 fits all twenty middle-band budgets.
CONDITIONAL ON the verified height and Rosser count. -/
theorem endpoint_sigma1_le_budget {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight (r.height : ℝ)) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      if r.logIndex ≤ 57 then envelopeB1BudgetS1k r.logIndex else envelopeB1HighBudgetS1k r.logIndex := by
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hx : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have ⟨_, _, _, _, _, _, hLo, hHi, _⟩ := tableTwo_parameters r hr
  have hlo : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hLo.le
  have hhi : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hHi.le
  have hT : (2 : ℝ) ≤ r.height := by linarith
  have hI0 := (abs_le.mp (Task399.inclusive_rosser_bound hCount (T := 1132491) (by norm_num))).1
  have hI1 := (abs_le.mp (Task399.inclusive_rosser_bound hCount (T := (r.height : ℝ)) hT)).2
  have hD : Task399.inclusiveCount (r.height : ℝ) - Task399.inclusiveCount 1132491 ≤
      countMain (r.height : ℝ) + countRemainder (r.height : ℝ) - 2001045 := by
    linarith [countMain_sub_remainder_at_T0_ge]
  have hfirst := middle_height_smoothing_sum_le hδ.le hu hx hlo hRH (m := r.m) s
  let A : ℝ := 2 * (1 + (r.deltaQ : ℝ) / 2) ^ 2 / (1 - (r.uQ : ℝ) / 2) *
    (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex)
  have hA := endpoint_count_factor_le hr
  have hfac0 : 0 ≤ 4 * (1 + (r.deltaQ : ℝ) / 2) / (Real.exp ((r.uQ : ℝ) / 2) + 1) *
      rowEndpointX r ^ (-(1 / 2) : ℝ) := by positivity
  suffices ∃ c : ℝ, 17 ≤ c ∧ Real.log ((r.height : ℝ) / (2 * π)) ≤ c ∧
      A * ((r.height : ℝ) / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 8 - 2001045) ≤
        if r.logIndex ≤ 57 then envelopeB1BudgetS1k r.logIndex else envelopeB1HighBudgetS1k r.logIndex by
    obtain ⟨c, hc, hcLog, hnum⟩ := this
    have hcount := countMain_add_remainder_le_of_log hT hhi (by linarith) hcLog
    have hR0 : 0 ≤ (r.height : ℝ) / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 8 - 2001045 := by
      have hRat : (170000 : ℝ) ≤ (r.height : ℝ) / (2 * 3.14159265358979323846) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hRat) (show 0 ≤ c - 17 by linarith)]
    refine hfirst.trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_left (hD.trans (sub_le_sub_right hcount _)) hfac0).trans
      ((mul_le_mul_of_nonneg_right hA hR0).trans hnum)
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨17 + 0.585344446, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 17) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨17 + 0.652045450, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 17) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨18 + 0.168993406, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 18) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨18 + 0.658988521, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 18) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨19 + 0.135462588, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 19) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨19 + 0.576548929, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 19) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨20 + 0.050053574, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 20) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨20 + 0.574584524, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 20) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.021540595, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.403042019, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.666627876, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.791762856, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.851283137, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.868902668, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.891570046, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.892013800, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.905592143, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.905810032, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.906027968, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  · refine ⟨21 + 0.931317081, by norm_num, ?_, by
      norm_num [A, PrintedRow.deltaQ, PrintedRow.uQ, envelopeB1BudgetS1k, envelopeB1HighBudgetS1k]⟩
    exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])

end LeanLab.KadiriLumley2014.Task92.Row59Copy

namespace LeanLab.KadiriLumley2014.Task92.Row59Copy

open Real Complex

/-- A quadratic discount for the sine quotient in the transform of display 2.17. -/
private theorem norm_exp_phase_le {y : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 2) :
    ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ ≤ y * (1 - y ^ 2 / 26) := by
  let x := y / 2
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  have hsin0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_gt_three])
  have hsin := (abs_le.mp (Real.sin_bound (show |x| ≤ 1 by rw [abs_of_nonneg hx]; exact hx1))).2
  rw [abs_of_nonneg hx] at hsin
  have hpow : x ^ 5 ≤ x ^ 3 := by
    calc
      _ = x ^ 3 * x ^ 2 := by ring
      _ ≤ x ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hx1) (by positivity)
      _ = _ := by ring
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
  change 2 * |Real.sin x| ≤ _
  rw [abs_of_nonneg hsin0]
  have hsub : 2 * Real.sin x ≤ 2 * x * (1 - (2 * x) ^ 2 / 26) := by
    linarith [show 0 ≤ x ^ 3 by positivity]
  convert hsub using 1
  dsimp [x]
  ring

/-- A phase-sensitive version of the critical-line smoothing bound in display 2.25. -/
theorem smoothingG_norm_half_phase (m : ℕ) {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    (hu₁ : u ≤ 0.00000001) {s : ℂ} (hσ : s.re = 1 / 2)
    (hγ : 1132491 ≤ s.im) (hy : u * s.im ≤ 2) :
    ‖smoothingG m δ u s‖ ≤ (1 + δ / 2) * (1.000001 - (u * s.im) ^ 2 / 26) := by
  let y : ℝ := u * s.im
  let W := 1 - y ^ 2 / 26
  have hγ₀ : 0 < s.im := by linarith
  have hy₀ : 0 < y := mul_pos hu hγ₀
  have hysq : y ^ 2 ≤ 4 := by nlinarith [mul_nonneg hy₀.le (sub_nonneg.mpr hy)]
  have hW₀ : 0 ≤ W := by dsimp [W]; linarith
  have hW₁ : W ≤ 1 := sub_le_self _ (by positivity)
  have hsplit : s * (u : ℂ) = ((u / 2 : ℝ) : ℂ) + Complex.I * (y : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hσ, y] <;> ring
  have hE₀ : 0 ≤ Real.exp (u / 2) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have hE : Real.exp (u / 2) - 1 ≤ u := by
    have he := Real.exp_bound_div_one_sub_of_interval (x := u / 2) (by positivity) (by linarith)
    have haux : 1 / (1 - u / 2) ≤ 1 + u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hu.le (show 0 ≤ 1 - u by linarith)]
    linarith
  have hnorm : ‖Complex.exp (s * (u : ℂ)) - 1‖ ≤ Real.exp (u / 2) * (y * W) + u := by
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp]
    calc
      _ = ‖(Real.exp (u / 2) : ℂ) * (Complex.exp (Complex.I * (y : ℂ)) - 1) +
          ((Real.exp (u / 2) : ℂ) - 1)‖ := by congr 1; ring
      _ ≤ ‖(Real.exp (u / 2) : ℂ) * (Complex.exp (Complex.I * (y : ℂ)) - 1)‖ +
          ‖(Real.exp (u / 2) : ℂ) - 1‖ := norm_add_le _ _
      _ = Real.exp (u / 2) * ‖Complex.exp (Complex.I * (y : ℂ)) - 1‖ + (Real.exp (u / 2) - 1) := by
        rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg hE₀]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (norm_exp_phase_le hy₀.le hy) (Real.exp_nonneg _)) hE
  have hγnorm : s.im ≤ ‖s‖ := (le_abs_self _).trans (Complex.abs_im_le_norm s)
  have hden : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hyden : y ≤ ‖s‖ * (Real.exp u - 1) := by
    calc
      _ ≤ ‖s‖ * u := by dsimp [y]; rw [mul_comm u]; exact mul_le_mul_of_nonneg_right hγnorm hu.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u]) (norm_nonneg _)
  have hnum : 0 ≤ Real.exp (u / 2) * (y * W) + u := by positivity
  have hφ : 0 ≤ (1.000001 : ℝ) - y ^ 2 / 26 := by linarith
  have hquot : ‖((Complex.exp (s * (u : ℂ)) - 1) / s) / ((Real.exp u - 1 : ℝ) : ℂ)‖ ≤
      1.000001 - y ^ 2 / 26 := by
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden, div_div]
    calc
      _ ≤ (Real.exp (u / 2) * (y * W) + u) / y := div_le_div₀ hnum hnorm hy₀ hyden
      _ = Real.exp (u / 2) * W + 1 / s.im := by
        dsimp [y]
        field_simp [hu.ne', hγ₀.ne']
      _ ≤ (1 + u) * W + 1 / 1132491 := by
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hW₀)
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) hγ)
      _ ≤ _ := by dsimp only [W]; nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hW₁)]
  have hw := weightTransform_norm_le m hδ (s := s) (by rw [hσ]; norm_num) (by rw [hσ]; norm_num)
  unfold smoothingG
  rw [norm_mul]
  calc
    _ ≤ (1.000001 - y ^ 2 / 26) * (1 + δ / 2) :=
      (mul_le_mul_of_nonneg_right hquot (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hw hφ)
    _ = _ := by dsimp [y]; ring


open Set MeasureTheory intervalIntegral

/-- The phase discount lowers the Rosser integral in the middle band of display 2.54. -/
theorem middle_phase_integral_le {V u c : ℝ} (hV : 272519712 ≤ V)
    (hc : Real.log (V / (2 * π)) ≤ c) :
    (∫ t in (1132491 : ℝ)..V, Real.log (t / (2 * π)) * (1.000001 - (u * t) ^ 2 / 26)) ≤
      1.000001 * V * (c - 1) - u ^ 2 / 26 * (7 * V ^ 3 / 24 * 16) := by
  let U : ℝ := 1132491
  let K : ℝ := 2 * π
  let L (t : ℝ) := Real.log (t / K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hU : 0 < U := by norm_num [U]
  have hUV : U ≤ V / 2 := by dsimp [U]; linarith
  have hV₀ : 0 < V := by linarith
  have hVh : V / 2 ≤ V := by linarith
  have hUV' : U ≤ V := hUV.trans hVh
  have hcont : ContinuousOn L (Ici U) := by
    apply (continuousOn_id.div_const K).log
    intro t ht
    exact (div_pos (hU.trans_le ht) hK).ne'
  have hL (t : ℝ) (ht : U ≤ t) : 0 ≤ L t := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hK]
    dsimp [U, K] at *
    linarith [Real.pi_lt_four]
  have h1 : 1 ≤ L U := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hK]
    exact (mul_le_mul Real.exp_one_lt_three.le (show K ≤ 8 by dsimp [K]; linarith [Real.pi_lt_four])
      hK.le (by norm_num)).trans (by norm_num [U])
  have hSpan : ∀ a b : ℝ, U ≤ a → a ≤ b → IntervalIntegrable L volume a b := by
    intro a b ha hab
    exact (hcont.mono fun _ hx => ha.trans hx.1).intervalIntegrable_of_Icc hab
  have hSqInt : ∀ a b : ℝ, U ≤ a → a ≤ b → IntervalIntegrable (fun t => L t * t ^ 2) volume a b := by
    intro a b ha hab
    exact ((hcont.mono (fun _ hx => ha.trans hx.1)).mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hab
  have hlog : (∫ t in U..V, L t) = V * (L V - 1) - U * (L U - 1) := by
    change (∫ t in U..V, Real.log (t / K)) = _
    rw [intervalIntegral.integral_comp_div Real.log hK.ne', integral_log]
    simp only [smul_eq_mul, L]
    field_simp [hK.ne']
    ring
  have hiLog : (∫ t in U..V, L t) ≤ V * (c - 1) :=
    hlog.le.trans ((sub_le_self _ (mul_nonneg hU.le (by linarith))).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hc _) hV₀.le))
  have hL16 : 16 ≤ L (V / 2) := by
    dsimp [L]
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hK]
    have he16 : Real.exp 16 ≤ (2.72 : ℝ) ^ 16 := by
      rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    calc
      _ ≤ (2.72 : ℝ) ^ 16 * 8 := mul_le_mul he16 (by dsimp [K]; linarith [Real.pi_lt_four]) hK.le (by norm_num)
      _ ≤ V / 2 := by
        have h : (2.72 : ℝ) ^ 16 * 8 ≤ 272519712 / 2 := by norm_num
        linarith
  have hsq : 7 * V ^ 3 / 24 * 16 ≤ (∫ t in U..V, L t * t ^ 2) := by
    have hmono : (∫ t in (V / 2)..V, 16 * t ^ 2) ≤ ∫ t in (V / 2)..V, L t * t ^ 2 := by
      apply integral_mono_on hVh ((by fun_prop : Continuous fun t : ℝ => 16 * t ^ 2).intervalIntegrable _ _)
        (hSqInt _ _ hUV hVh)
      intro t ht
      have hLt : L (V / 2) ≤ L t := Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right ht.1 hK.le)
      exact mul_le_mul_of_nonneg_right (hL16.trans hLt) (sq_nonneg _)
    have hlo : 0 ≤ ∫ t in U..(V / 2), L t * t ^ 2 :=
      intervalIntegral.integral_nonneg hUV (fun t ht => mul_nonneg (hL t ht.1) (sq_nonneg _))
    calc
      _ = ∫ t in (V / 2)..V, 16 * t ^ 2 := by rw [intervalIntegral.integral_const_mul, integral_pow]; ring
      _ ≤ _ := hmono
      _ ≤ _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hSqInt U _ le_rfl hUV) (hSqInt _ _ hUV hVh)]
        linarith
  have hfun (t : ℝ) : L t * (1.000001 - (u * t) ^ 2 / 26) =
      (1.000001 : ℝ) * L t - (u ^ 2 / 26) * (L t * t ^ 2) := by ring
  change (∫ t in U..V, L t * (1.000001 - (u * t) ^ 2 / 26)) ≤ _
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub ((hSpan U V le_rfl hUV').const_mul _) ((hSqInt U V le_rfl hUV').const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hp := mul_le_mul_of_nonneg_left hiLog (show 0 ≤ (1.000001 : ℝ) by norm_num)
  have hq := mul_le_mul_of_nonneg_left hsq (show 0 ≤ u ^ 2 / 26 by positivity)
  nlinarith


open Finset Task64 Task259 Task399

/-- The phase discount and Rosser partial summation give a tighter middle-band bound.
CONDITIONAL ON the verified height and Rosser count. -/
theorem middle_phase_sum_le {m : ℕ} {δ u X V c : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    (hu₁ : u ≤ 0.00000001) (hX : 0 ≤ X) (hV : 272519712 ≤ V) (hy : u * V ≤ 2)
    (hlog : Real.log (V / (2 * π)) ≤ c) (hRH : VerifiedHeight V) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ V), zeroSummand m δ u X ρ ≤
      2 * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) *
        ((1 / (2 * π) + countQ 1132491) *
          (1.000001 * V * (c - 1) - u ^ 2 / 26 * (7 * V ^ 3 / 24 * 16)) +
          2 * countRemainder 1132491 * (1.000001 - (u * 1132491) ^ 2 / 26)) := by
  classical
  let U : ℝ := 1132491
  let φ (t : ℝ) := (1.000001 : ℝ) - (u * t) ^ 2 / 26
  let dφ (t : ℝ) := -(u ^ 2 * t / 13)
  let B := (1 / (2 * π) + countQ U) *
    (1.000001 * V * (c - 1) - u ^ 2 / 26 * (7 * V ^ 3 / 24 * 16)) + 2 * countRemainder U * φ U
  let C := (1 + δ / 2) * X ^ (-(1 / 2) : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : 0 < U := by norm_num [U]
  have hUV : U ≤ V := by dsimp [U]; linarith
  have hcon : Continuous φ := by dsimp [φ]; fun_prop
  have hdcon : Continuous dφ := by dsimp [dφ]; fun_prop
  have hd (t : ℝ) (_ : t ∈ Icc U V) : HasDerivAt φ (dφ t) t := by
    have h := (((hasDerivAt_id t).const_mul u).pow 2).div_const 26
    convert h.const_sub 1.000001 using 1
    · rfl
    · dsimp [dφ]
      ring
  have hp (t : ℝ) (ht : t ∈ Icc U V) : 0 ≤ φ t := by
    have ht0 := hU.trans_le ht.1
    have hprod : u * t ≤ 2 := (mul_le_mul_of_nonneg_left ht.2 hu.le).trans hy
    have hsq := pow_le_pow_left₀ (mul_nonneg hu.le ht0.le) hprod 2
    dsimp [φ]
    linarith
  have hn (t : ℝ) (ht : t ∈ Icc U V) : dφ t ≤ 0 := by
    have ht0 := hU.trans_le ht.1
    exact neg_nonpos.mpr (by positivity)
  let g (z : ℂ) := if U < z.im ∧ z.im ≤ V then φ z.im else 0
  have hcount := rosser_window_bound_S1k (U := U) (V := V) le_rfl hUV hcon.continuousOn hd
    (hdcon.intervalIntegrable _ _) hp hn hCount
  have hq : 0 ≤ countQ U := by
    have hL : 0 < Real.log U := Real.log_pos (by norm_num [U])
    have hL' : 0 < Real.log (U / (2 * π)) := by
      apply Real.log_pos
      rw [lt_div_iff₀ (by positivity)]
      dsimp [U]
      linarith [Real.pi_lt_four]
    unfold countQ
    positivity
  have hi := middle_phase_integral_le hV hlog (u := u)
  have hcount' : positiveZeroSum g ≤ B := hcount.trans
    (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) le_rfl)
  have hB (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
      (hw : ∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V) :
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ C * B := by
    let F (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) : ℝ :=
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * g ρ else 0
    have hF : Summable F := summable_bounded_positive_zero_family V g (by
      intro ρ hv
      simp [g, not_le_of_gt hv])
    have hF₀ (ρ) : 0 ≤ F ρ := by
      by_cases hband : U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ V
      · have h₀ := hp (ρ : ℂ).im ⟨hband.1.le, hband.2⟩
        dsimp [F, g]
        split_ifs <;> positivity
      · simp [F, g, hband]
    have hsum := (hF.sum_le_tsum w (fun ρ _ => hF₀ ρ)).trans hcount'
    calc
      _ ≤ ∑ ρ ∈ w, C * F ρ := by
        apply Finset.sum_le_sum
        intro ρ hρ
        obtain ⟨hγ, hUρ, hVρ⟩ := hw ρ hρ
        have hre := hRH ρ ρ.2.1 ρ.2.2.1.le ρ.2.2.2.le hγ.le hVρ
        have hpoint := smoothingG_norm_half_phase m hδ hu hu₁ hre hUρ.le
          ((mul_le_mul_of_nonneg_left hVρ hu.le).trans hy)
        have hexp : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
        simp only [F, g, hγ, hUρ, hVρ, true_and, ite_true, zeroSummand, hre, hexp]
        calc
          _ ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              ((1 + δ / 2) * φ ρ.1.im) * X ^ (-(1 / 2) : ℝ) := by gcongr
          _ = _ := by dsimp only [C]; ring
      _ = C * ∑ ρ ∈ w, F ρ := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hC
  calc
    _ ≤ 2 * (C * B) := sum_abs_ordinate_le (fun t => U < t ∧ t ≤ V) s _ (zeroSummand_conj hδ) hB
    _ = _ := by dsimp only [C, B, φ, U]; ring

/-- Upper bounds for the Rosser error and its derivative factor over the zero bands. -/
private theorem count_corrections_bounds {T : ℝ} (hT : 1132491 ≤ T) (hH : T ≤ 30610000000) :
    0 ≤ countQ T ∧ countQ T ≤ 0.000002 ∧ 0 ≤ countRemainder T ∧ countRemainder T ≤ 8 := by
  have hT₀ : 0 < T := by linarith
  have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT₀).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hshift : 3 ≤ Real.log (T / (2 * π)) := by
    have hπ : 0 < 2 * π := by positivity
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hπ]
    have he : Real.exp 3 ≤ (3 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    exact (mul_le_mul he (show 2 * π ≤ 8 by linarith [Real.pi_lt_four]) hπ.le (by norm_num)).trans (by linarith)
  have hlog : Real.log T ≤ 25 := by
    rw [Real.log_le_iff_le_exp hT₀, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hH.trans ((by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact hlog.trans ((by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hlog₀ : 0 < Real.log T := by linarith
  have hshift₀ : 0 < Real.log (T / (2 * π)) := by linarith
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold countQ; positivity
  · unfold countQ
    rw [div_le_iff₀ (by positivity)]
    have hp : (3 : ℝ) ≤ Real.log T * Real.log (T / (2 * π)) := by
      simpa using mul_le_mul hlog1 hshift (by norm_num : (0 : ℝ) ≤ 3) hlog₀.le
    have hx := mul_le_mul_of_nonneg_left hp (show 0 ≤ 0.000002 * T by positivity)
    nlinarith
  · unfold countRemainder; positivity
  · unfold countRemainder; linarith

/-- A rational upper expression for the inverse-power coefficient of display 2.41. -/
private theorem zeroS2_le_of_log {m : ℕ} {T c : ℝ} (hT : 1132491 ≤ T) (hH : T ≤ 30610000000)
    (hc : 0 ≤ c) (hlog : Real.log (T / (2 * π)) ≤ c) :
    zeroS2 m T ≤ (1 / (2 * 3.141592) + 0.000002) * ((1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m)) +
      16 / T ^ (m + 1) := by
  obtain ⟨hq₀, hq, _, hR⟩ := count_corrections_bounds hT hH
  have hπ : (3.141592 : ℝ) ≤ π := Real.pi_gt_d6.le
  have hT₀ : 0 < T := by linarith
  have hHlog : 0 ≤ Real.log (30610000000 / (2 * π)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.pi_lt_four]
  have hA₀ : 0 ≤ 1 / (2 * π) + countQ T := by positivity
  have hA : 1 / (2 * π) + countQ T ≤ 1 / (2 * 3.141592) + 0.000002 :=
    add_le_add (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)) hq
  have hB : (1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) -
      (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) / ((m : ℝ) ^ 2 * 30610000000 ^ m) ≤
      (1 + (m : ℝ) * c) / ((m : ℝ) ^ 2 * T ^ m) :=
    (sub_le_self _ (by positivity)).trans (div_le_div_of_nonneg_right
      (by gcongr) (by positivity))
  have htail : 2 * countRemainder T / T ^ (m + 1) ≤ 16 / T ^ (m + 1) := by gcongr; linarith
  unfold zeroS2
  exact add_le_add ((mul_le_mul_of_nonneg_left hB hA₀).trans (mul_le_mul_of_nonneg_right hA (by positivity))) htail

set_option maxHeartbeats 8000000 in
/-- The joint middle and third band budget fits every Table 2 endpoint.
The middle band uses the phase of display 2.17. The third uses Lemma 3.1.
CONDITIONAL ON the verified height and Rosser count. -/
theorem endpoint_sigma12_phase_le_budget {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    (∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
      (∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) ≤
      if r.logIndex ≤ 57 then envelopeB1BudgetS1k r.logIndex + envelopeB2BudgetS1k r.logIndex
      else envelopeB1HighBudgetS1k r.logIndex + envelopeB2HighBudgetS1k r.logIndex := by
  let δ : ℝ := r.deltaQ
  let u : ℝ := r.uQ
  let T : ℝ := r.height
  let A := (1 / (2 * 3.141592) + 0.000002 : ℝ)
  let η : ℝ := 1.000001
  let K := ((1 + δ / 2) / (1 - u / 2)) *
    (if r.logIndex = 0 then 1 / 2000000000 else (0.60653065975 : ℝ) ^ r.logIndex)
  let I (c : ℝ) := η * T * (c - 1) - u ^ 2 / 26 * (7 * T ^ 3 / 24 * 16)
  let S (c : ℝ) := A * ((1 + (r.m : ℝ) * c) / ((r.m : ℝ) ^ 2 * T ^ r.m)) + 16 / T ^ (r.m + 1)
  let F (j : ℝ) := η * ((2 * r.m + 1).factorial : ℝ) / ((r.m.factorial : ℝ) * j)
  have hpar : ∀ t ∈ tableTwo, 272519712 ≤ t.height ∧ t.uQ ≤ 1 / 10 ^ 8 ∧
      t.uQ * (t.height : ℚ) ≤ 2 := by decide +kernel
  obtain ⟨hTLo, huQ, hyQ⟩ := hpar r hr
  have hT : 272519712 ≤ T := by dsimp [T]; exact_mod_cast hTLo
  have hT₀ : 0 < T := by linarith
  have hu₁ : u ≤ (0.00000001 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr huQ
    norm_num at h ⊢
    exact h
  have hy : u * T ≤ 2 := by dsimp [u, T]; exact_mod_cast hyQ
  have ⟨hm, _, _, _, _, _, hLo, hHi, _⟩ := tableTwo_parameters r hr
  have hL : 1132491 ≤ T := by linarith
  have hH : T ≤ 30610000000 := by dsimp [T]; exact_mod_cast hHi.le
  have hRhT : VerifiedHeight T := fun z hz ha hb hp ht => hRH z hz ha hb hp (ht.trans hH)
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hδ' : 0 < δ := hδ
  have hu' : 0 < u := hu
  have hx : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hXp : 0 ≤ rowEndpointX r ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hx _
  have hK := endpoint_inverse_sqrt_le hr
  suffices ∃ c j : ℝ, 17 ≤ c ∧ 0 < j ∧ j ^ 2 ≤ 2 * (r.m : ℝ) + 1 ∧
      Real.log (T / (2 * π)) ≤ c ∧
      ((1 + δ) ^ (2 * r.m + 3) - 1) / (δ * (2 * (r.m : ℝ) + 3)) ≤ η ^ 2 ∧
      2 * (1 + δ / 2) * K * (A * I c + 16 * η) +
        (4 * F j / (u * δ ^ r.m)) * S c * K ≤
          if r.logIndex ≤ 57 then envelopeB1BudgetS1k r.logIndex + envelopeB2BudgetS1k r.logIndex
          else envelopeB1HighBudgetS1k r.logIndex + envelopeB2HighBudgetS1k r.logIndex by
    obtain ⟨c, j, hc, hj, hj2, hlog, hq, hnum⟩ := this
    have hA : 0 ≤ A := by norm_num [A]
    have hI : 0 ≤ I c := by
      have hprod := pow_le_pow_left₀ (show 0 ≤ u * T by positivity) hy 2
      have heq : I c = T * (η * (c - 1) - (u * T) ^ 2 / 26 * (7 / 24 * 16)) := by
        dsimp [I]
        ring
      rw [heq]
      apply mul_nonneg hT₀.le
      dsimp [η]
      linarith
    have hS : 0 ≤ S c := by
      have : 0 ≤ c := by linarith
      dsimp [S, A]
      positivity
    have hPhase := middle_phase_sum_le (m := r.m) hδ'.le hu' hu₁ hx hT hy hlog hRhT hCount s
    have ⟨_, hQ₀, hR₀, hR₁⟩ := count_corrections_bounds (T := 1132491) (by norm_num) (by norm_num)
    have hQ : 1 / (2 * π) + countQ 1132491 ≤ A := by
      dsimp [A]
      exact add_le_add (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [Real.pi_gt_d6])) hQ₀
    have hR : 2 * countRemainder 1132491 * (η - (u * 1132491) ^ 2 / 26) ≤ 16 * η := by
      calc
        _ ≤ 2 * countRemainder 1132491 * η :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
        _ ≤ _ := by gcongr; linarith
    have hCoef : (1 / (2 * π) + countQ 1132491) * I c +
        2 * countRemainder 1132491 * (η - (u * 1132491) ^ 2 / 26) ≤ A * I c + 16 * η :=
      add_le_add (mul_le_mul_of_nonneg_right hQ hI) hR
    have hBound1 : (∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) ≤ 2 * (1 + δ / 2) * K * (A * I c + 16 * η) := by
      refine hPhase.trans ?_
      have hbase := mul_le_mul_of_nonneg_left hCoef (show 0 ≤ 2 * (1 + δ / 2) *
        rowEndpointX r ^ (-(1 / 2) : ℝ) by positivity)
      exact hbase.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (by positivity))
    have hHigher : higherFactor r.m δ ≤ F j := by
      refine (higher_factor_bound r.m hδ').trans ?_
      have hγ : 0 ≤ η := by norm_num [η]
      have hroot := Real.sqrt_le_iff.mpr ⟨hγ, hq⟩
      have hjs := Real.le_sqrt_of_sq_le hj2
      unfold lambdaHigher F
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hroot (by positivity))
        (by positivity) (mul_le_mul_of_nonneg_left hjs (by positivity))
    have hDen : u / 2 * δ ^ r.m ≤ (Real.exp (u / 2) - 1) * δ ^ r.m := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith [Real.add_one_le_exp (u / 2)]
    have hF : 0 ≤ F j := by dsimp [F, η]; positivity
    have hFact : 2 * higherFactor r.m δ / ((Real.exp (u / 2) - 1) * δ ^ r.m) ≤
        4 * F j / (u * δ ^ r.m) := by
      have h := div_le_div₀ (show 0 ≤ 2 * F j by positivity)
        (mul_le_mul_of_nonneg_left hHigher (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 < u / 2 * δ ^ r.m) hDen
      refine h.trans_eq ?_
      ring
    have hFact₀ : 0 ≤ 2 * higherFactor r.m δ / ((Real.exp (u / 2) - 1) * δ ^ r.m) := by
      have hE := sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ u / 2))
      have := higherFactor_nonneg_S10 r.m hδ'.le
      positivity
    have hBound2 : (∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) ≤ (4 * F j / (u * δ ^ r.m)) * S c * K := by
      refine (sigma2_smoothing_sum_le hm hδ' hu' hx hL hH hRH hCount s).trans ?_
      have hS2 : zeroS2 r.m T ≤ S c := zeroS2_le_of_log hL hH (by linarith) hlog
      have hf := (mul_le_mul_of_nonneg_left hS2 hFact₀).trans (mul_le_mul_of_nonneg_right hFact hS)
      exact (mul_le_mul_of_nonneg_right hf hXp).trans (mul_le_mul_of_nonneg_left hK (by positivity))
    exact (add_le_add hBound1 hBound2).trans hnum
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨17 + 0.585344446, 33166 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 17) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨17 + 0.652045450, 33166 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 17) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨18 + 0.168993406, 36055 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 18) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨18 + 0.658988521, 38729 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 18) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨19 + 0.135462588, 41231 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 19) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨19 + 0.576548929, 43588 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 19) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨20 + 0.050053574, 47958 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 20) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨20 + 0.574584524, 55677 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 20) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.021540595, 64031 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.403042019, 75498 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.666627876, 88881 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.791762856, 98488 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.851283137, 104403 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.868902668, 106301 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.891570046, 109087 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.892013800, 109087 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.905592143, 110905 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.905810032, 110905 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.906027968, 110905 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]
  · refine ⟨21 + 0.931317081, 113578 / 10000, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
    · exact log_ratio_le_of_exp_series (k := 21) (by norm_num) (by norm_num)
        (by norm_num [T, Finset.sum_range_succ, Nat.factorial])
    · norm_num [δ, η, PrintedRow.deltaQ]
    · norm_num [A, I, S, F, K, T, δ, u, η, PrintedRow.deltaQ, PrintedRow.uQ, Nat.factorial,
        envelopeB1BudgetS1k, envelopeB1HighBudgetS1k, envelopeB2BudgetS1k, envelopeB2HighBudgetS1k]

/-- The three low-height bands fit the Table 2 budgets in Lemma 2.6.
CONDITIONAL ON the verified height and Rosser count. -/
theorem endpoint_low_height_envelope_of_rosser_height {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      if r.logIndex ≤ 57 then lowRowEnvelopeBudgetS1k r.logIndex else highRowEnvelopeBudgetS10 r.logIndex := by
  classical
  have hlo : VerifiedHeight 1132491 := fun z hz ha hb hc hd => hRH z hz ha hb hc (hd.trans (by norm_num))
  have h₀ := endpoint_sigma0_le_budget hr hlo hCount s
  have h₁₂ := endpoint_sigma12_phase_le_budget hr hRH hCount s
  have ⟨_, _, _, _, _, _, hLo, hHi, _⟩ := tableTwo_parameters r hr
  have ht0 : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hLo.le
  have ht1 : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hHi.le
  have hsplit : ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ =
    (∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
      ((∑ ρ ∈ s.filter (fun ρ => 1132491 < |ρ.1.im| ∧ |ρ.1.im| ≤ (r.height : ℝ)),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) +
        ∑ ρ ∈ s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    by_cases h0 : |ρ.1.im| ≤ (1132491 : ℝ)
    · have hh := (h0.trans ht0).trans ht1
      have h1 := not_lt.mpr (h0.trans ht0)
      simp [h0, hh, h1, not_lt.mpr h0]
    · by_cases h1 : |ρ.1.im| ≤ (r.height : ℝ)
      · simp [h0, h1, h1.trans ht1, lt_of_not_ge h0, not_lt.mpr h1]
      · by_cases hh : |ρ.1.im| ≤ (30610000000 : ℝ)
        · simp [h0, h1, hh, lt_of_not_ge h1]
        · simp [h0, h1, hh]
  rw [hsplit]
  by_cases h : r.logIndex ≤ 57
  · rw [ite_eq_left h] at h₀ h₁₂ ⊢
    exact (add_le_add h₀ h₁₂).trans ((add_assoc _ _ _).symm.le.trans (envelope_pieces_sum_S1k hr h))
  · rw [ite_eq_right h] at h₀ h₁₂ ⊢
    exact (add_le_add h₀ h₁₂).trans ((add_assoc _ _ _).symm.le.trans (envelope_pieces_sum_high_S1k hr (by omega)))

/-- Display 2.64 with the actual zero error at every Table 2 endpoint.
CONDITIONAL ON the verified height of Platt and Trudgian and the Rosser count. -/
theorem table_endpoint_budget_of_rosser_height {r : PrintedRow} (hr : r ∈ tableTwo)
    (hRH : VerifiedHeight 3000000000000) (hCount : RosserCountBound) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  classical
  let B := if r.logIndex ≤ 57 then lowRowEnvelopeBudgetS1k r.logIndex else highRowEnvelopeBudgetS10 r.logIndex
  have hH : VerifiedHeight 30610000000 := fun z hz ha hb hc hd => hRH z hz ha hb hc (hd.trans (by norm_num))
  have hB : 0 ≤ B := by simpa [B] using endpoint_low_height_envelope_of_rosser_height hr hH hCount ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤ B + 2 / 100000 := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    exact add_le_add (endpoint_low_height_envelope_of_rosser_height hr hH hCount s)
      (endpoint_tail_le_of_rosser_height hr hRH hCount s)
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    split_ifs
    · have hbase : (0 : ℝ) ≤ evenBase := by norm_num [evenBase]
      positivity
    · positivity
  have hE : 0 ≤ Real.exp (r.uQ : ℝ) - 1 := sub_nonneg.mpr (Real.one_le_exp hu.le)
  have hP := mul_nonneg hE hX
  by_cases hrow : r.logIndex ≤ 57
  · simp only [B, ite_eq_left hrow] at hZ
    exact (endpoint_budget_numeric_env_low_S1k hr hrow).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hP)
  · simp only [B, ite_eq_right hrow] at hZ
    exact (endpoint_budget_numeric_env_high_S10_proved hr (by omega)).trans_le
      (mul_le_mul_of_nonneg_left (by linarith) hP)

/-- Display 2.64 with the published verification height and inclusive Rosser count.
CONDITIONAL ON Platt and Trudgian Theorem 1 and Rosser Theorem 19. -/
theorem table_endpoint_budget_of_published_verifications {r : PrintedRow} (hr : r ∈ tableTwo)
    (hHeight : VerifiedHeight 3000175332800)
    (hRosser : ∀ T : ℝ, 2 ≤ T →
      |(∑' z : ℂ, if 0 < z.im ∧ z.im ≤ T then ((analyticOrderAt riemannZeta z).toNat : ℝ) else 0) -
        countMain T| < countRemainder T) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  refine table_endpoint_budget_of_rosser_height hr ?_ (rosserCountBound_of_inclusive ?_)
  · intro z hz h0 h1 hp ht
    exact hHeight z hz h0 h1 hp (ht.trans (by norm_num))
  · intro T hT
    rw [inclusiveCount_eq_tsum_zeta_order]
    exact (hRosser T hT).le

end LeanLab.KadiriLumley2014.Task92.Row59Copy

