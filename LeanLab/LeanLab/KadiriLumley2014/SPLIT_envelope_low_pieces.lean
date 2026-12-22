/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, pages 8 and 9 Lemma 2.6, displays 2.50 to 2.58,
and Table 2 on page 13. SPLIT of the HARD leaf endpoint_low_height_envelope_low_S1k of
SPLIT_table_endpoint_budget_low_env.lean into the three pieces of Lemma 2.6, ROUTE BURST S1
burst-20261127, unit S1-05 p9: Sigma0 over the ordinates up to T0 = 1132491, Sigma1 from T0 to
the printed T1 of the row, and Sigma2 from T1 to H = 3.061e10, bounded by B0, B1 and B2 times
X^(-1/2). The budgets are the falsifier values B0, B1, B2 at point iii of
notes/burst-20261115/scripts/actualzeros_rows/row_00.json to row_15.json, divided by sqrt X and
rounded up at the sixth decimal; their sum is below lowRowEnvelopeBudgetS1k on every row.
AI wrote this Lean code. Goldbach is open.

PROGRESS, chat OMOS lomos 20261201T2114Z: the Sigma1 piece is proved. The other two pieces
are open with a located obstruction. Sigma0 needs `riemannZeta (1 / 2) != 0`, since by
`published_verified_height` every strip zero with ordinate zero is the single point `1/2`,
whose multiplicity `analyticOrderNatAt riemannZeta (1/2)` is the only term the published
low-zero data does not count, and the budget slack is 4.7e-4 relative (about 950 order
units). The Euler-Maclaurin zero-free boxes in HelfgottMajor/Feed1122ZetaLowBox.lean are
stated for `0 < im` only. Sigma2 needs the weighted L1 derivative mass
`higherFactor m delta` of display 2.58 at its true value: the budget equals
`2 F / ((exp (u/2) - 1) delta^m) * zeroS2 * X^(-1/2)` with `F` the numerically evaluated
integral, about `0.860` times the in-tree Cauchy-Schwarz bound `lambdaHigher` of
WeightHigherFactor.lean on every row, so the certified bound misses the budget by a
uniform factor 0.860.
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_low_env
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

set_option maxHeartbeats 4000000

/-- Budget for Sigma0 of Lemma 2.6, B0 = S02 of display 2.51 times X^(-1/2) at the row endpoint,
rows of log index at most 57 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB0BudgetS1k : ℕ → ℝ
  | 0 => 0.002002 | 43 => 0.001841 | 44 => 0.001117 | 45 => 0.000678
  | 46 => 0.000411 | 47 => 0.000250 | 48 => 0.000152 | 49 => 0.000092
  | 50 => 0.000056 | 51 => 0.000034 | 52 => 0.000021 | 53 => 0.000013
  | 54 => 0.000008 | 55 => 0.000005 | 56 => 0.000003 | 57 => 0.000002
  | _ => 0

/-- Budget for Sigma1 of Lemma 2.6, B1 = S12 of display 2.54 times X^(-1/2) at the row endpoint,
rows of log index at most 57 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB1BudgetS1k : ℕ → ℝ
  | 0 => 0.717353 | 43 => 0.708313 | 44 => 0.743599 | 45 => 0.757666
  | 46 => 0.760286 | 47 => 0.734370 | 48 => 0.733495 | 49 => 0.772476
  | 50 => 0.749329 | 51 => 0.678293 | 52 => 0.542405 | 53 => 0.375099
  | 54 => 0.242154 | 55 => 0.149611 | 56 => 0.092925 | 57 => 0.056388
  | _ => 0

/-- Budget for Sigma2 of Lemma 2.6, B2 of display 2.58 times X^(-1/2) at the row endpoint,
rows of log index at most 57 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB2BudgetS1k : ℕ → ℝ
  | 0 => 0.154281 | 43 => 0.152266 | 44 => 0.132554 | 45 => 0.115346
  | 46 => 0.100986 | 47 => 0.086507 | 48 => 0.070515 | 49 => 0.054312
  | 50 => 0.039435 | 51 => 0.025456 | 52 => 0.014599 | 53 => 0.008199
  | 54 => 0.004704 | 55 => 0.002803 | 56 => 0.001652 | 57 => 0.001003
  | _ => 0

/-- `zeroSummand` is invariant under conjugation of the zero. -/
private theorem zeroSummand_conj_S1k {m : ℕ} {δ u X : ℝ} (hδ : 0 ≤ δ)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    zeroSummand m δ u X (stripZeroConjS1k ρ) = zeroSummand m δ u X ρ := by
  have hne : (ρ : ℂ) ≠ 1 := by
    intro h
    have hre : (ρ : ℂ).re = 1 := by rw [h]; simp
    linarith [ρ.2.2.2]
  simp only [stripZeroConjS1k]
  unfold zeroSummand
  simp only
  rw [analyticOrderNatAt_zeta_conj_S1k hne, Complex.conj_re,
    Task301.smoothingG_norm_conj m hδ u (ρ : ℂ)]

/-- Page 8 display 2.52 in summand form: on the critical line each zero contributes at most
`2 (1 + delta / 2) / (e ^ (u/2) + 1)` times `X ^ (-1/2)`. -/
private theorem zeroSummand_le_critical_S1k {m : ℕ} {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u)
    {X : ℝ} (hX : 0 ≤ X) (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hre : (ρ : ℂ).re = 1 / 2) :
    zeroSummand m δ u X ρ ≤
      2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) *
        ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) := by
  have hpow : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  have hG := smoothingG_norm_half m hδ hu (s := (ρ : ℂ)) hre
  have hOrd : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  have hXp : (0 : ℝ) ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX _
  unfold zeroSummand
  rw [hre, hpow]
  calc (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * ‖smoothingG m δ u (ρ : ℂ)‖ *
        X ^ (-(1 / 2) : ℝ)
      ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (2 * (1 + δ / 2) / (Real.exp (u / 2) + 1)) * X ^ (-(1 / 2) : ℝ) := by
        gcongr
    _ = 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) := by ring

/-- A finite set of positive-ordinate strip zeros in `(1132491, T1]` carries at most the
Rosser count of `T1 + 1` minus the published low-zero count. -/
private theorem count_window_le_S1k {T1 : ℝ} (hT1 : 1132491 < T1)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hwpos : ∀ ρ ∈ w, 0 < (ρ : ℂ).im)
    (hwlo : ∀ ρ ∈ w, 1132491 ≤ (ρ : ℂ).im)
    (hwH : ∀ ρ ∈ w, (ρ : ℂ).im ≤ T1) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) - 2001052 := by
  classical
  set W : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ := fun ρ =>
    if 0 < (ρ : ℂ).im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if 1132491 ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ T1 then 1 else 0) else 0 with hWdef
  set Inc : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ := fun ρ =>
    if 0 < (ρ : ℂ).im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if (ρ : ℂ).im ≤ T1 then 1 else 0) else 0 with hIncdef
  set Low : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} → ℝ := fun ρ =>
    if 0 < (ρ : ℂ).im then
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
        (if (ρ : ℂ).im < 1132491 then 1 else 0) else 0 with hLowdef
  have hWsumm : Summable W := by
    refine Task259.summable_bounded_positive_zero_family T1
      (fun z : ℂ => if 1132491 ≤ z.im ∧ z.im ≤ T1 then 1 else 0) ?_
    intro ρ hρ
    have h : ¬ ((ρ : ℂ).im ≤ T1) := not_le.mpr hρ
    simp [h]
  have hIncsumm : Summable Inc := by
    refine Task259.summable_bounded_positive_zero_family (T1 + 1)
      (fun z : ℂ => if z.im ≤ T1 then 1 else 0) ?_
    intro ρ hρ
    have h : ¬ ((ρ : ℂ).im ≤ T1) := by linarith
    simp [h]
  have hLowsumm : Summable Low := Task259.zeroCount_summable 1132491
  have hstep1 : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ ∑' ρ, W ρ := by
    have h1 : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) = ∑ ρ ∈ w, W ρ := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hp : 0 < (ρ : ℂ).im := hwpos ρ hρ
      have hl : 1132491 ≤ (ρ : ℂ).im := hwlo ρ hρ
      have hh : (ρ : ℂ).im ≤ T1 := hwH ρ hρ
      simp [hWdef, hp, hl, hh]
    rw [h1]
    exact hWsumm.sum_le_tsum w (fun ρ _ => by
      simp only [hWdef]
      split_ifs <;> positivity)
  have hscalar : ∀ γ : ℝ, (if 1132491 ≤ γ ∧ γ ≤ T1 then (1:ℝ) else 0) +
      (if γ < 1132491 then 1 else 0) = (if γ ≤ T1 then 1 else 0) := by
    intro γ
    by_cases h1 : 1132491 ≤ γ
    · by_cases h2 : γ ≤ T1
      · have h3 : ¬ γ < 1132491 := by linarith
        simp [h1, h2, h3]
      · have h3 : ¬ γ < 1132491 := by linarith
        simp [h1, h2]
    · by_cases h2 : γ ≤ T1
      · have h3 : γ < 1132491 := by linarith
        simp [h1, h2, h3]
      · exact absurd (by linarith : γ ≤ T1) h2
  have hsplit : (∑' ρ, W ρ) + ∑' ρ, Low ρ = ∑' ρ, Inc ρ := by
    rw [← hWsumm.tsum_add hLowsumm]
    apply tsum_congr
    intro ρ
    by_cases hp : 0 < (ρ : ℂ).im
    · simp only [hWdef, hIncdef, hLowdef, ite_eq_left hp]
      rw [← mul_add, hscalar (ρ : ℂ).im]
    · simp [hWdef, hIncdef, hLowdef, hp]
  have hN0 : ∑' ρ, Low ρ = 2001052 := (Task259.published_low_zero_data).2.1
  have hInc_le : (∑' ρ, Inc ρ) ≤
      Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) := by
    have hle : (∑' ρ, Inc ρ) ≤ Task259.zeroCount (T1 + 1) := by
      refine hIncsumm.tsum_le_tsum (fun ρ => ?_) (Task259.zeroCount_summable (T1 + 1))
      by_cases hp : 0 < (ρ : ℂ).im
      · simp only [hIncdef, ite_eq_left hp]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        split_ifs with h1 h2
        · rfl
        · exact absurd (by linarith) h2
        · norm_num
        · rfl
      · simp [hIncdef, Task259.zeroCount, Task259.positiveZeroSum, hp]
    have herr := (abs_le.mp (Task259.published_zero_count (T1 + 1) (by linarith))).2
    linarith
  have key : (∑' ρ, W ρ) + 2001052 ≤
      Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) := by
    have hL : (∑' ρ, Low ρ) = 2001052 := hN0
    rw [← hL]
    calc (∑' ρ, W ρ) + ∑' ρ, Low ρ = ∑' ρ, Inc ρ := hsplit
      _ ≤ Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) := hInc_le
  linarith


/-- `π` to twenty places, from below. -/
private lemma pi_gt_S1k : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20

/-- `exp (-1/2)` is at most the rational `0.60653065975`. -/
private lemma exp_neg_half_le_S1k : Real.exp (-(1 / 2) : ℝ) ≤ 60653065975 / 10 ^ 11 := by
  have hsq : (16487212706 / 10 ^ 10 : ℝ) ^ 2 ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  have hs : (16487212706 / 10 ^ 10 : ℝ) ≤ Real.exp (1 / 2) := by
    rw [Real.exp_half]
    exact (Real.le_sqrt (by norm_num) (Real.exp_pos 1).le).2 hsq
  have hs0 : (0 : ℝ) < 16487212706 / 10 ^ 10 := by norm_num
  have hinv : Real.exp (-(1 / 2) : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  rw [hinv]
  exact (inv_anti₀ hs0 hs).trans (by norm_num)

/-- `exp (u/2)` is at most `1 + u/2 + u^2` in the small range. -/
private lemma exp_half_le_S1k {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) :
    Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := by
  set x := u / 2 with hx
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 := by rw [hx]; linarith
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 3) (by norm_num)
  have h1 := (abs_le.mp hb).2
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (m.factorial : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h1
  norm_num [Nat.factorial] at h1
  rw [abs_of_nonneg hx0] at h1
  have hx3 : x ^ 3 * (2 / 9) ≤ x ^ 2 / 2 := by nlinarith [hx0, hx1]
  have hu2 : u = 2 * x := by rw [hx]; ring
  have hx2 : x ^ 2 ≤ u ^ 2 := by rw [hu2]; nlinarith [hx0]
  linarith [h1, hx3, hx2]

/-- The smoothing coefficient of display 2.52 on the critical line is at most
`2 (1 + delta/2) / (2 + u/2)`. -/
private lemma coef_le_S1k {δ u : ℝ} (hδ : 0 ≤ δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000) :
    2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ 2 * (1 + δ / 2) / (2 + u / 2) := by
  have h1 : 2 + u / 2 ≤ Real.exp (u / 2) + 1 := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  have h2 : (0 : ℝ) < 2 + u / 2 := by linarith
  exact div_le_div_of_nonneg_left (by linarith) h2 h1

/-- The main term plus the Rosser error at `T` is bounded by the linear form in `c`, an upper
bound for `log (T / 2 pi)`. -/
private theorem countMain_add_countRemainder_le_S1k {T c : ℝ} (hT : 30 ≤ T) (hc0 : 0 ≤ c)
    (hc22 : c ≤ 22) (hlog : Real.log (T / (2 * π)) ≤ c) :
    Task259.countMain T + Task259.countRemainder T ≤
      T / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 + 0.137 * c + 3634 / 1000 := by
  have hpil := pi_gt_S1k
  have hpih : π < 3.1416 := Real.pi_lt_d4
  have hT0 : (0 : ℝ) < T := by linarith
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have hlog1 : 1 ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
    have h2 : (2.7182818286 : ℝ) ≤ T / (2 * π) := by
      rw [le_div_iff₀ h2pi]
      nlinarith [hpih]
    linarith
  have hle1 : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left hT0.le (by norm_num) (by linarith)
  have hle2 : Real.log (T / (2 * π)) - 1 ≤ c - 1 := by linarith
  have hcM : Task259.countMain T ≤ T / (2 * 3.14159265358979323846) * (c - 1) + 7 / 8 := by
    unfold Task259.countMain
    have hm := mul_le_mul hle1 hle2 (by linarith) (by positivity)
    linarith
  have hlogT : Real.log T ≤ c + 2 := by
    have hsplit : Real.log T = Real.log (T / (2 * π)) + Real.log (2 * π) := by
      rw [Real.log_div hT0.ne' h2pi.ne', sub_add_cancel]
    have h2 : Real.log (2 * π) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      have he : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 2 ≤ Real.exp 1 ^ 2 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 2
      have h6 : 2 * π ≤ 6.2832 := by linarith
      rw [he]
      norm_num at h3 ⊢
      linarith
    linarith
  have hlogT0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    have h1 : Real.log (Real.log T) ≤ Real.log 24 := Real.log_le_log hlogT0 (by linarith)
    have h2 : Real.log 24 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : Real.exp 4 = Real.exp 1 ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 1 ^ 4 :=
        pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
      rw [he]
      norm_num at h3 ⊢
      linarith
    linarith
  have hcR : Task259.countRemainder T ≤ 0.137 * c + 3634 / 1000 := by
    unfold Task259.countRemainder
    have h1 : 0.137 * Real.log T ≤ 0.137 * (c + 2) :=
      mul_le_mul_of_nonneg_left hlogT (by norm_num)
    have h2 : 0.443 * Real.log (Real.log T) ≤ 0.443 * 4 :=
      mul_le_mul_of_nonneg_left hloglog (by norm_num)
    linarith
  linarith

/-- `X ^ (-1/2)` for the endpoint threshold `X = e^L / (e^u (1+delta))` with `L = n`. -/
private theorem endpointX_rpow_le_S1k {X L : ℝ} {n : ℕ} {δ u : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000)
    (hLn : L = (n : ℝ)) (hX : X = Real.exp L / (Real.exp u * (1 + δ))) :
    X ^ (-(1 / 2) : ℝ) ≤
      (60653065975 / 10 ^ 11 : ℝ) ^ n * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by
  have hEu : (0 : ℝ) < Real.exp L := Real.exp_pos L
  have hA0 : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hEq : X ^ (-(1 / 2) : ℝ) =
      Real.exp (-(L / 2)) * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
    rw [hX, Real.div_rpow hEu.le hA0.le, Real.rpow_neg hEu.le, Real.rpow_neg hA0.le]
    have hE1 : (Real.exp L) ^ (1 / 2 : ℝ) = Real.exp (L / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hE2 : (Real.exp u) ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hA2 : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) =
        Real.exp (u / 2) * Real.sqrt (1 + δ) := by
      rw [Real.mul_rpow (Real.exp_pos u).le (by linarith), hE2, Real.sqrt_eq_rpow]
    rw [hE1, hA2]
    field_simp
    rw [← Real.exp_add]
    norm_num
  have hq : Real.exp (-(L / 2)) ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n := by
    have h1 : Real.exp (-(L / 2)) = Real.exp (-(1 / 2) : ℝ) ^ n := by
      rw [show -(L / 2) = (n : ℝ) * -(1 / 2) by rw [hLn]; ring, Real.exp_nat_mul]
    rw [h1]
    exact pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_half_le_S1k n
  have hu' : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := exp_half_le_S1k hu hu1
  have hs' : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 + δ / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [hδ]
  rw [hEq]
  have h3 : (0:ℝ) ≤ Real.exp (u / 2) := (Real.exp_pos _).le
  have h4 : (0:ℝ) ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have h5 : (0:ℝ) ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n := by positivity
  have h6 : (0:ℝ) ≤ Real.exp (-(L / 2)) := (Real.exp_pos _).le
  calc Real.exp (-(L / 2)) * Real.exp (u / 2) * Real.sqrt (1 + δ)
      ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
        gcongr
    _ ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * (1 + u / 2 + u ^ 2) * Real.sqrt (1 + δ) := by
        gcongr
    _ ≤ (60653065975 / 10 ^ 11 : ℝ) ^ n * (1 + u / 2 + u ^ 2) * (1 + δ / 2) := by
        gcongr
    _ = (60653065975 / 10 ^ 11 : ℝ) ^ n * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by ring

/-- `X ^ (-1/2)` for the even base `X = 4 10^18 / (e^u (1+delta))`. -/
private theorem endpointX_evenBase_rpow_le_S1k {X u δ : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu1 : u ≤ 1 / 10000)
    (hX : X = (4 * 10 ^ 18 : ℝ) / (Real.exp u * (1 + δ))) :
    X ^ (-(1 / 2) : ℝ) ≤
      (1 / 2000000000 : ℝ) * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by
  have hC : (0 : ℝ) < 4 * 10 ^ 18 := by norm_num
  have hA0 : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hEq : X ^ (-(1 / 2) : ℝ) =
      (1 / 2000000000 : ℝ) * Real.exp (u / 2) * Real.sqrt (1 + δ) := by
    rw [hX, Real.div_rpow hC.le hA0.le, Real.rpow_neg hC.le, Real.rpow_neg hA0.le]
    have hC1 : (4 * 10 ^ 18 : ℝ) ^ (1 / 2 : ℝ) = 2000000000 := by
      rw [← Real.sqrt_eq_rpow, show (4 * 10 ^ 18 : ℝ) = (2000000000) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hE2 : (Real.exp u) ^ (1 / 2 : ℝ) = Real.exp (u / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have hA2 : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) =
        Real.exp (u / 2) * Real.sqrt (1 + δ) := by
      rw [Real.mul_rpow (Real.exp_pos u).le (by linarith), hE2, Real.sqrt_eq_rpow]
    rw [hC1, hA2]
    field_simp
  have hu' : Real.exp (u / 2) ≤ 1 + u / 2 + u ^ 2 := exp_half_le_S1k hu hu1
  have hs' : Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
    rw [← Real.sqrt_sq (by linarith : (0:ℝ) ≤ 1 + δ / 2)]
    apply Real.sqrt_le_sqrt
    nlinarith [hδ]
  rw [hEq]
  have h3 : (0:ℝ) ≤ Real.exp (u / 2) := (Real.exp_pos _).le
  have h4 : (0:ℝ) ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have h5 : (0:ℝ) ≤ (1 / 2000000000 : ℝ) := by norm_num
  calc (1 / 2000000000 : ℝ) * Real.exp (u / 2) * Real.sqrt (1 + δ)
      ≤ (1 / 2000000000 : ℝ) * (1 + u / 2 + u ^ 2) * Real.sqrt (1 + δ) := by gcongr
    _ ≤ (1 / 2000000000 : ℝ) * (1 + u / 2 + u ^ 2) * (1 + δ / 2) := by gcongr
    _ = (1 / 2000000000 : ℝ) * ((1 + u / 2 + u ^ 2) * (1 + δ / 2)) := by ring

/-- The positive-ordinate part of a window carries at most `G * Xm * Cup`. -/
private theorem sigma1_pos_part_S1k {m : ℕ} {δ u X T1 G Xm Cup : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X) (hT1 : 1132491 < T1)
    (hT1hi : T1 < 30610000000)
    (hG0 : 0 ≤ G) (hG : 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ G)
    (hXm0 : 0 ≤ Xm) (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (hCup0 : 0 ≤ Cup)
    (hCup : Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) - 2001052 ≤ Cup)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hwpos : ∀ ρ ∈ w, 0 < (ρ : ℂ).im)
    (hwlo : ∀ ρ ∈ w, 1132491 ≤ (ρ : ℂ).im) (hwH : ∀ ρ ∈ w, (ρ : ℂ).im ≤ T1) :
    ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ G * Xm * Cup := by
  have hc := zeroSummand_le_critical_S1k (m := m) hδ.le hu hX
  have hpt : ∀ ρ ∈ w, zeroSummand m δ u X ρ ≤
      G * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) := by
    intro ρ hρ
    have hre : (ρ : ℂ).re = 1 / 2 := by
      apply verified_height_three_e12_S10
      rw [abs_of_pos (hwpos ρ hρ)]
      exact le_trans (le_trans (hwH ρ hρ) hT1hi.le) (by norm_num)
    exact (hc ρ hre).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have hsum_le : ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
      G * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * X ^ (-(1 / 2) : ℝ) := by
    calc ∑ ρ ∈ w, zeroSummand m δ u X ρ
        ≤ ∑ ρ ∈ w, G * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * X ^ (-(1 / 2) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = G * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) *
            X ^ (-(1 / 2) : ℝ) := by
          simp only [mul_assoc]
          rw [Finset.sum_mul, Finset.mul_sum]
  have hcount := count_window_le_S1k hT1 w hwpos hwlo hwH
  have hS0 : (0 : ℝ) ≤ ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) :=
    Finset.sum_nonneg (fun ρ _ => by positivity)
  calc ∑ ρ ∈ w, zeroSummand m δ u X ρ
      ≤ (G * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ))) *
          X ^ (-(1 / 2) : ℝ) := hsum_le
    _ ≤ (G * Cup) * X ^ (-(1 / 2) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (le_trans hcount hCup) hG0
    _ ≤ (G * Cup) * Xm :=
        mul_le_mul_of_nonneg_left hXm (mul_nonneg hG0 hCup0)
    _ = G * Xm * Cup := by ring

/-- Both signs of a Lemma 2.6 `Sigma1` window carry at most `G * Xm * (2 Cup)`. -/
private theorem sigma1_window_S1k {m : ℕ} {δ u X T1 G Xm Cup : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X) (hT1 : 1132491 < T1)
    (hT1hi : T1 < 30610000000)
    (hG0 : 0 ≤ G) (hG : 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ G)
    (hXm0 : 0 ≤ Xm) (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (hCup0 : 0 ≤ Cup)
    (hCup : Task259.countMain (T1 + 1) + Task259.countRemainder (T1 + 1) - 2001052 ≤ Cup)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
        ¬ |(ρ : ℂ).im| ≤ 1132491 ∧ |(ρ : ℂ).im| ≤ T1),
        zeroSummand m δ u X ρ ≤ G * Xm * (2 * Cup) := by
  classical
  have key : ∀ t : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ t, ¬ |(ρ : ℂ).im| ≤ 1132491 ∧ |(ρ : ℂ).im| ≤ T1) →
      ∑ ρ ∈ t, zeroSummand m δ u X ρ ≤ G * Xm * (2 * Cup) := by
    intro t ht
    rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im)]
    have hpos : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ ≤
        G * Xm * Cup := by
      apply sigma1_pos_part_S1k hδ hu hX hT1 hT1hi hG0 hG hXm0 hXm hCup0 hCup
      · intro ρ hρ
        exact (Finset.mem_filter.mp hρ).2
      · intro ρ hρ
        have h1 : ρ ∈ t := (Finset.mem_filter.mp hρ).1
        have h2 := (ht ρ h1).1
        rw [abs_of_pos (Finset.mem_filter.mp hρ).2] at h2
        linarith
      · intro ρ hρ
        have h1 : ρ ∈ t := (Finset.mem_filter.mp hρ).1
        have h2 := (ht ρ h1).2
        rw [abs_of_pos (Finset.mem_filter.mp hρ).2] at h2
        exact h2
    have hneg : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ ≤
        G * Xm * Cup := by
      have himg : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ
          = ∑ ρ ∈ (t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im)).image stripZeroConjS1k,
              zeroSummand m δ u X ρ := by
        rw [Finset.sum_image (f := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          zeroSummand m δ u X ρ) (g := stripZeroConjS1k) stripZeroConjS1k_injective.injOn]
        exact Finset.sum_congr rfl (fun ρ _ => (zeroSummand_conj_S1k hδ.le ρ).symm)
      rw [himg]
      apply sigma1_pos_part_S1k hδ hu hX hT1 hT1hi hG0 hG hXm0 hXm hCup0 hCup
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
        have h3 : (ρ : ℂ).im ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hρ).2
        have h6 := (ht ρ (Finset.mem_filter.mp hρ).1).1
        rw [abs_of_nonpos h3] at h6
        simp only [stripZeroConjS1k, Complex.conj_im]
        linarith
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
        have h3 : (ρ : ℂ).im ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hρ).2
        have h6 := (ht ρ (Finset.mem_filter.mp hρ).1).1
        rw [abs_of_nonpos h3] at h6
        simp only [stripZeroConjS1k, Complex.conj_im]
        linarith
      · intro x hx
        obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
        have h3 : (ρ : ℂ).im ≤ 0 := le_of_not_gt (Finset.mem_filter.mp hρ).2
        have h6 := (ht ρ (Finset.mem_filter.mp hρ).1).2
        rw [abs_of_nonpos h3] at h6
        simp only [stripZeroConjS1k, Complex.conj_im]
        linarith
    linarith
  exact key _ (fun ρ hρ => (Finset.mem_filter.mp hρ).2)



/-- A rational certificate `exp c ≥ base^k (partial sum - tail)` gives `log (T/2pi) ≤ c`. -/
private theorem log_ratio_le_S1k {T : ℝ} (hT : 0 < T) {k : ℕ} {f c : ℝ}
    (hf0 : 0 ≤ f) (hf1 : f ≤ 1) (hc : c = (k : ℝ) + f)
    (hcert : T / (2 * 3.14159265358979323846) ≤ (2.7182818283 : ℝ) ^ k *
      ((∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
        f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))))) :
    Real.log (T / (2 * π)) ≤ c := by
  have hpi := pi_gt_S1k
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  have h2pil : (0 : ℝ) < 2 * 3.14159265358979323846 := by norm_num
  have hstep : T / (2 * π) ≤ T / (2 * 3.14159265358979323846) :=
    div_le_div_of_nonneg_left hT.le h2pil (by linarith)
  have hb := Real.exp_bound (x := f) (by rw [abs_of_nonneg hf0]; exact hf1) (n := 14)
    (by norm_num)
  have hlow := (abs_le.mp hb).1
  rw [abs_of_nonneg hf0] at hlow
  have herr1 : f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))) ≤ 1 := by
    have h1 : f ^ 14 ≤ 1 := pow_le_one₀ hf0 hf1
    have h2 : (↑(Nat.succ 14) / (↑(Nat.factorial 14) * ↑(14:ℕ)) : ℝ) ≤ 1 := by
      norm_num [Nat.factorial]
    nlinarith [h1, h2, pow_nonneg hf0 14]
  have hsum1 : (1 : ℝ) ≤ ∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ) := by
    have h := Finset.single_le_sum (f := fun m => f ^ m / (m.factorial : ℝ))
      (s := Finset.range 14) (fun m _ => by positivity) (a := 0) (Finset.mem_range.mpr (by norm_num))
    simpa using h
  have hPf : (0 : ℝ) ≤ (∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
      f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ))) := by
    linarith
  have hek : (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have hmul : (2.7182818283 : ℝ) ^ k *
      ((∑ m ∈ Finset.range 14, f ^ m / (m.factorial : ℝ)) -
        f ^ 14 * ((Nat.succ 14 : ℝ) / ((Nat.factorial 14 : ℝ) * (14 : ℝ)))) ≤
      Real.exp (k : ℝ) * Real.exp f := by
    apply mul_le_mul hek ?_ hPf (Real.exp_pos _).le
    linarith [hlow]
  have hexp : Real.exp (k : ℝ) * Real.exp f = Real.exp c := by
    rw [hc, Real.exp_add]
  rw [Real.log_le_iff_le_exp (by positivity)]
  calc T / (2 * π) ≤ T / (2 * 3.14159265358979323846) := hstep
    _ ≤ _ := hcert
    _ ≤ Real.exp (k : ℝ) * Real.exp f := hmul
    _ = Real.exp c := hexp


/-- `rowEndpointX` at a printed row with nonzero log index. -/
private lemma rowEndpointX_eq_exp_S1k {L m dU T sig aU gap : ℕ} (hL : L ≠ 0) :
    rowEndpointX ⟨L, m, dU, T, sig, aU, gap⟩ =
      Real.exp (L : ℝ) /
        (Real.exp ((dU / 10 ^ 12 / m : ℚ) : ℝ) * (1 + ((dU / 10 ^ 12 : ℚ) : ℝ))) := by
  unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
  simp only [if_neg (by simpa using hL)]

/-- `rowEndpointX` at the special threshold row. -/
private lemma rowEndpointX_eq_evenBase_S1k {m dU T sig aU gap : ℕ} :
    rowEndpointX ⟨0, m, dU, T, sig, aU, gap⟩ =
      (4 * 10 ^ 18 : ℝ) /
        (Real.exp ((dU / 10 ^ 12 / m : ℚ) : ℝ) * (1 + ((dU / 10 ^ 12 : ℚ) : ℝ))) := by
  unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
  norm_num [evenBase]


/-- Display 2.52 on the critical line: a zero summand is at most its order times `1 + δ / 2`
times `X ^ (-1/2)`. -/
private theorem zeroSummand_half_le_S1k {m : ℕ} {δ u X : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (hX : 0 < X)
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (hre : (ρ : ℂ).re = 1 / 2) :
    zeroSummand m δ u X ρ ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
  have hhalf := smoothingG_norm_half m hδ.le hu (s := (ρ : ℂ)) hre
  have he1 : (1 : ℝ) ≤ Real.exp (u / 2) := Real.one_le_exp (by positivity)
  have hCf : 2 * (1 + δ / 2) / (Real.exp (u / 2) + 1) ≤ 1 + δ / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.exp (u / 2) + 1)]
    nlinarith [he1, hδ]
  have hXp : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX.le _
  have hm : 0 ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  have hE : ((ρ : ℂ).re - 1 : ℝ) = -(1 / 2) := by rw [hre]; norm_num
  unfold zeroSummand
  rw [hE]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hhalf.trans hCf) hm) hXp

/-- `X ^ (-1/2)` is at most `1 / sq` when `sq ^ 2 ≤ X`. -/
private theorem rpow_neg_half_le_inv_S1k {X sq : ℝ} (hX : 0 < X) (hsq : 0 < sq)
    (hsqX : sq ^ 2 ≤ X) : X ^ (-(1 / 2) : ℝ) ≤ 1 / sq := by
  have hsqle : sq ≤ Real.sqrt X := by
    rw [← Real.sqrt_sq hsq.le]
    exact Real.sqrt_le_sqrt hsqX
  have hy : X ^ (-(1 / 2) : ℝ) = (Real.sqrt X)⁻¹ := by
    rw [Real.rpow_neg hX.le (1 / 2), Real.sqrt_eq_rpow]
  rw [hy, one_div]
  exact inv_anti₀ hsq hsqle

/-- `e` from below at the nine-digit bound of Mathlib, as a power. -/
private theorem exp_lower_S1k (L : ℕ) :
    (27182818283 / 10 ^ 10 : ℝ) ^ L ≤ Real.exp (L : ℝ) := by
  have h1 : (27182818283 / 10 ^ 10 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  calc (27182818283 / 10 ^ 10 : ℝ) ^ L ≤ Real.exp 1 ^ L :=
        pow_le_pow_left₀ (by norm_num) h1 L
    _ = Real.exp (L : ℝ) := by
        rw [← Real.exp_nat_mul]
        norm_num

/-- `1 + 2u` bounds `exp u` on the range of the rows. -/
private theorem exp_le_one_add_two_mul_S1k {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith : u < 1)
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have h2 : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

/-- The squared rational certificate against the row endpoint. -/
private theorem sq_sq_le_rowEndpoint_S1k {L : ℕ} {δ u X sq : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hX : X = Real.exp (L : ℝ) / (Real.exp u * (1 + δ)))
    (hrat : sq ^ 2 * (1 + 2 * u) * (1 + δ) ≤ (27182818283 / 10 ^ 10 : ℝ) ^ L) :
    sq ^ 2 ≤ X := by
  have hq := exp_le_one_add_two_mul_S1k hu0 hu1
  have hden : (0 : ℝ) < Real.exp u * (1 + δ) := by positivity
  have hsq0 : (0 : ℝ) ≤ sq ^ 2 := by positivity
  have h1 : sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := by
    apply mul_le_mul_of_nonneg_left _ hsq0
    nlinarith [hq, hδ0]
  rw [hX, le_div_iff₀ hden]
  calc sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := h1
    _ = sq ^ 2 * (1 + 2 * u) * (1 + δ) := by ring
    _ ≤ (27182818283 / 10 ^ 10 : ℝ) ^ L := hrat
    _ ≤ Real.exp (L : ℝ) := exp_lower_S1k L

/-- `ζ(1/2) ≠ 0`: the second order Euler–Maclaurin formula with two Bernoulli terms,
`ζ(s) = (s+2)(s+3)/(12(s-1)) - s(s+1)/2 ∫_1^∞ B₂({u}) u^(-s-2) du` for `Re s > 0`
(`HelfgottMajor/Feed1122ZetaLowBox.riemannZeta_eq_EM2`), reads at `s = 1/2` as
`ζ(1/2) = -35/24 - (3/8) I` with `‖I‖ ≤ 1/9`, hence `‖ζ(1/2) + 35/24‖ ≤ 1/24 < 35/24`. -/
private theorem zeta_half_ne_zero_S1k : riemannZeta (((1 : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
  set I : ℂ := ∫ u in Set.Ioi (1 : ℝ),
      (((Int.fract u) ^ 2 - Int.fract u + 1 / 6 : ℝ) : ℂ) *
        (u : ℂ) ^ (-(((1 : ℝ) / 2 : ℝ) : ℂ) - 2) with hIdef
  have hform := LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_eq_EM2
    (s := (((1 : ℝ) / 2 : ℝ) : ℂ)) (by norm_num) (by norm_num)
  have hI : ‖I‖ ≤ 1 / 9 := by
    have h := LeanLab.HelfgottMajor.Feed1122ZetaLowBox.norm_EM2_int_le
      (s := (((1 : ℝ) / 2 : ℝ) : ℂ)) (by norm_num)
    rw [hIdef]
    convert h using 2
    norm_num
  have hEq : riemannZeta (((1 : ℝ) / 2 : ℝ) : ℂ) =
      -(((35 : ℝ) / 24 : ℝ) : ℂ) - ((((3 : ℝ) / 8 : ℝ)) : ℂ) * I := by
    rw [hform, ← hIdef]
    norm_num
  intro h0
  have hsplit : -(((35 : ℝ) / 24 : ℝ) : ℂ) - ((((3 : ℝ) / 8 : ℝ)) : ℂ) * I = 0 := by
    rw [← hEq]
    exact h0
  have h0' : -(((35 : ℝ) / 24 : ℝ) : ℂ) = ((((3 : ℝ) / 8 : ℝ)) : ℂ) * I :=
    sub_eq_zero.mp hsplit
  have h1 : (((35 : ℝ) / 24 : ℝ) : ℂ) = -((((3 : ℝ) / 8 : ℝ)) * I) := by
    rw [← h0', neg_neg]
  have h2 : ‖(((35 : ℝ) / 24 : ℝ) : ℂ)‖ ≤ (3 / 8) * ‖I‖ := by
    rw [h1, norm_neg, norm_mul]
    have h3 : ‖(((3 : ℝ) / 8 : ℝ) : ℂ)‖ = 3 / 8 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [h3]
  have h4 : ‖(((35 : ℝ) / 24 : ℝ) : ℂ)‖ = 35 / 24 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  rw [h4] at h2
  nlinarith [hI, norm_nonneg I]

/-- No zero of `ζ` in the open critical strip has ordinate zero: the verified height sends it to
`s = 1/2`, where `ζ` does not vanish. -/
private theorem no_zero_im_zero_S1k
    (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) (him : (ρ : ℂ).im = 0) : False := by
  have hre : (ρ : ℂ).re = 1 / 2 := verified_height_three_e12_S10 ρ (by rw [him]; norm_num)
  have hval : (ρ : ℂ) = (((1 : ℝ) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  have h0 : riemannZeta (((1 : ℝ) / 2 : ℝ) : ℂ) = 0 := by
    rw [← hval]
    exact ρ.2.1
  exact zeta_half_ne_zero_S1k h0

/-- The positive-ordinate part of the `Sigma0` window: the analytic orders of the strip zeros with
`0 < Im` and `Im ≤ T0 = 1132491` sum to at most `N0 = 2001052`, Theorem 2.4 part b, display (2.29),
with the verified height supplying the critical line. -/
private theorem count_low_strip_le_S1k
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hwpos : ∀ ρ ∈ w, 0 < (ρ : ℂ).im) (hwH : ∀ ρ ∈ w, (ρ : ℂ).im ≤ 1132491) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2001052 := by
  classical
  set f : ℂ → ℝ := fun z => if z.re = 1 / 2 ∧ z.im ≤ 1132491 then 1 else 0 with hf
  have hsumm : Summable (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0) := by
    refine Task259.summable_bounded_positive_zero_family 1132491 f ?_
    intro ρ hρ
    have hnot : ¬ ((ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491) := by
      intro h
      exact absurd h.2 (not_le.mpr hρ)
    show (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0) = 0
    rw [if_neg hnot]
  have hstep : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      ∑' ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
        (if 0 < (ρ : ℂ).im then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0) := by
    have h1 : ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        ∑ ρ ∈ w, (if 0 < (ρ : ℂ).im then
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0) := by
      apply Finset.sum_congr rfl
      intro ρ hρ
      have hre : (ρ : ℂ).re = 1 / 2 :=
        verified_height_three_e12_S10 ρ (by
          rw [abs_of_pos (hwpos ρ hρ)]
          exact le_trans (hwH ρ hρ) (by norm_num))
      have hidx : (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0) = 1 := by
        rw [if_pos (And.intro hre (hwH ρ hρ))]
      show (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        (if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * f ρ else 0)
      rw [if_pos (hwpos ρ hρ)]
      show (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
          (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0)
      rw [hidx, mul_one]
    rw [h1]
    exact hsumm.sum_le_tsum w (fun ρ _ => by
      split_ifs with hp
      · refine mul_nonneg (by positivity) ?_
        show (0 : ℝ) ≤ (if (ρ : ℂ).re = 1 / 2 ∧ (ρ : ℂ).im ≤ 1132491 then (1 : ℝ) else 0)
        split_ifs <;> norm_num
      · exact le_refl 0)
  refine hstep.trans ?_
  have hlow := (Task259.published_low_zero_data).1
  simpa only [Task259.positiveZeroSum, hf] using hlow

/-- A finite set of strip zeros with absolute ordinate at most `T0` carries at most `2 N0` units
of analytic order: at most `N0` on each side of the real axis, with no zero on the axis. -/
private theorem count_low_both_signs_le_S1k
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, |(ρ : ℂ).im| ≤ 1132491) :
    ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2 * 2001052 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not w
    (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im)]
  have hpos : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      0 < (ρ : ℂ).im), (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2001052 := by
    apply count_low_strip_le_S1k
    · intro ρ hρ
      exact (Finset.mem_filter.mp hρ).2
    · intro ρ hρ
      have h1 := hw ρ (Finset.mem_filter.mp hρ).1
      rw [abs_le] at h1
      exact h1.2
  have hneg : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
      ¬ 0 < (ρ : ℂ).im), (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤ 2001052 := by
    have himg : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
        ¬ 0 < (ρ : ℂ).im), (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) =
        ∑ ρ ∈ (w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          ¬ 0 < (ρ : ℂ).im)).image stripZeroConjS1k,
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
      rw [Finset.sum_image (g := stripZeroConjS1k) stripZeroConjS1k_injective.injOn]
      apply Finset.sum_congr rfl
      intro ρ _
      have hne : (ρ : ℂ) ≠ 1 := by
        intro h
        have h2 := ρ.2.2.2
        rw [h] at h2
        norm_num at h2
      simp only [stripZeroConjS1k]
      rw [analyticOrderNatAt_zeta_conj_S1k hne]
    rw [himg]
    apply count_low_strip_le_S1k
    · intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
      have h3 := (Finset.mem_filter.mp hρ).2
      have h5 : (ρ : ℂ).im ≠ 0 := fun h => no_zero_im_zero_S1k ρ h
      have h6 : (ρ : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt h3) h5
      simp only [stripZeroConjS1k, Complex.conj_im]
      linarith
    · intro x hx
      obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hx
      have h4 := hw ρ (Finset.mem_filter.mp hρ).1
      rw [abs_le] at h4
      simp only [stripZeroConjS1k, Complex.conj_im]
      linarith [h4.1]
  linarith

/-- Both signs of a Lemma 2.6 `Sigma0` window carry at most `G * Xm * (2 N0)`: every zero with
absolute ordinate at most `T0` lies on the critical line by the verified height, and the analytic
orders on each side of the real axis sum to at most `N0`. -/
private theorem sigma0_window_S1k {m : ℕ} {δ u X G Xm : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 < X)
    (hG0 : 0 ≤ G) (hG : 1 + δ / 2 ≤ G)
    (hXm0 : 0 ≤ Xm) (hXm : X ^ (-(1 / 2) : ℝ) ≤ Xm)
    (w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hw : ∀ ρ ∈ w, |(ρ : ℂ).im| ≤ 1132491) :
    ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ G * Xm * (2 * 2001052) := by
  have hpt : ∀ ρ ∈ w, zeroSummand m δ u X ρ ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
    intro ρ hρ
    have hre : (ρ : ℂ).re = 1 / 2 :=
      verified_height_three_e12_S10 ρ (le_trans (hw ρ hρ) (by norm_num))
    exact zeroSummand_half_le_S1k hδ hu hX ρ hre
  have hstep : ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
      (1 + δ / 2) * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) *
        X ^ (-(1 / 2) : ℝ) := by
    have h1 : ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
        ∑ ρ ∈ w, ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) *
          X ^ (-(1 / 2) : ℝ)) :=
      Finset.sum_le_sum hpt
    have h2 : ∑ ρ ∈ w, ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) *
          X ^ (-(1 / 2) : ℝ)) =
        (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * (1 + δ / 2) *
          X ^ (-(1 / 2) : ℝ) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    rw [h2] at h1
    refine h1.trans_eq ?_
    ring
  have hcount := count_low_both_signs_le_S1k w hw
  have hG1 : (0 : ℝ) ≤ 1 + δ / 2 := by linarith
  calc ∑ ρ ∈ w, zeroSummand m δ u X ρ
      ≤ (1 + δ / 2) * (∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) *
          X ^ (-(1 / 2) : ℝ) := hstep
    _ ≤ (1 + δ / 2) * (2 * 2001052) * X ^ (-(1 / 2) : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX.le _)
        exact mul_le_mul_of_nonneg_left hcount hG1
    _ ≤ (1 + δ / 2) * (2 * 2001052) * Xm := by
        refine mul_le_mul_of_nonneg_left hXm ?_
        positivity
    _ ≤ G * (2 * 2001052) * Xm := by
        refine mul_le_mul_of_nonneg_right ?_ hXm0
        exact mul_le_mul_of_nonneg_right hG (by norm_num)
    _ = G * Xm * (2 * 2001052) := by ring

/-- The squared rational certificate against the row endpoint at the even base. -/
private theorem sq_sq_le_rowEndpoint_evenBase_S1k {δ u X sq : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hδ0 : 0 ≤ δ) (hX : X = (4 * 10 ^ 18 : ℝ) / (Real.exp u * (1 + δ)))
    (hrat : sq ^ 2 * (1 + 2 * u) * (1 + δ) ≤ 4 * 10 ^ 18) :
    sq ^ 2 ≤ X := by
  have hq := exp_le_one_add_two_mul_S1k hu0 hu1
  have hden : (0 : ℝ) < Real.exp u * (1 + δ) :=
    mul_pos (Real.exp_pos u) (by linarith)
  have hsq0 : (0 : ℝ) ≤ sq ^ 2 := by positivity
  have h1 : sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := by
    apply mul_le_mul_of_nonneg_left _ hsq0
    nlinarith [hq, hδ0]
  rw [hX, le_div_iff₀ hden]
  calc sq ^ 2 * (Real.exp u * (1 + δ)) ≤ sq ^ 2 * ((1 + 2 * u) * (1 + δ)) := h1
    _ = sq ^ 2 * (1 + 2 * u) * (1 + δ) := by ring
    _ ≤ 4 * 10 ^ 18 := hrat

/-- LEAF: page 8 Lemma 2.6, displays 2.50 and 2.51, Sigma0: the zeros with absolute ordinate at
most T0 = 1132491, all on the critical line, contribute at most B0 X^(-1/2) with B0 = S02 from
N0 = 2001052 and the sum S0 = 11.637732363 of Theorem 3.2 part b, using display 2.25. Rows of log
index at most 57 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma0_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB0BudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- log index 0
    have hB : envelopeB0BudgetS1k 0 = 0.002002 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((35800 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) := hu.le
    have hu2 : ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((35800 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (1999999949880001 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ =
        (4 * 10 ^ 18 : ℝ) / (Real.exp ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ) * (1 + ((35800 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_evenBase_S1k
    have hXpos : (0 : ℝ) < rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      rw [hXeq]
      refine div_pos (by norm_num : (0 : ℝ) < 4 * 10 ^ 18) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (1999999949880001 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      refine sq_sq_le_rowEndpoint_evenBase_S1k (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩)
        (δ := ((35800 / 10 ^ 12 : ℚ) : ℝ)) (u := ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ))
        (sq := (1999999949880001 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 5) (δ := ((35800 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((35800 / 10 ^ 12 / 5 : ℚ) : ℝ)) (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩)
      (G := 1 + ((35800 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (1999999949880001 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 43
    have hB : envelopeB0BudgetS1k 43 = 0.001841 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((33490 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) := hu.le
    have hu2 : ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((33490 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (2174359499867735 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ =
        Real.exp (43 : ℝ) / (Real.exp ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ) * (1 + ((33490 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 43) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (2174359499867735 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 43) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩)
        (δ := ((33490 / 10 ^ 12 : ℚ) : ℝ)) (u := ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ))
        (sq := (2174359499867735 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 5) (δ := ((33490 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((33490 / 10 ^ 12 / 5 : ℚ) : ℝ)) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩)
      (G := 1 + ((33490 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (2174359499867735 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 44
    have hB : envelopeB0BudgetS1k 44 = 0.001117 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((23300 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) := hu.le
    have hu2 : ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((23300 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (3584912785831416 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ =
        Real.exp (44 : ℝ) / (Real.exp ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ) * (1 + ((23300 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 44) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (3584912785831416 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 44) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩)
        (δ := ((23300 / 10 ^ 12 : ℚ) : ℝ)) (u := ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ))
        (sq := (3584912785831416 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 6) (δ := ((23300 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((23300 / 10 ^ 12 / 6 : ℚ) : ℝ)) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩)
      (G := 1 + ((23300 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (3584912785831416 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 45
    have hB : envelopeB0BudgetS1k 45 = 0.000678 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((16280 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) := hu.le
    have hu2 : ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((16280 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (5910521993384471 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ =
        Real.exp (45 : ℝ) / (Real.exp ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ) * (1 + ((16280 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 45) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (5910521993384471 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 45) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩)
        (δ := ((16280 / 10 ^ 12 : ℚ) : ℝ)) (u := ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ))
        (sq := (5910521993384471 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 7) (δ := ((16280 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((16280 / 10 ^ 12 / 7 : ℚ) : ℝ)) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩)
      (G := 1 + ((16280 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (5910521993384471 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 46
    have hB : envelopeB0BudgetS1k 46 = 0.000411 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((11340 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) := hu.le
    have hu2 : ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((11340 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (9744803364068852 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ =
        Real.exp (46 : ℝ) / (Real.exp ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ) * (1 + ((11340 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 46) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (9744803364068852 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 46) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩)
        (δ := ((11340 / 10 ^ 12 : ℚ) : ℝ)) (u := ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ))
        (sq := (9744803364068852 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 8) (δ := ((11340 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((11340 / 10 ^ 12 / 8 : ℚ) : ℝ)) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩)
      (G := 1 + ((11340 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (9744803364068852 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 47
    have hB : envelopeB0BudgetS1k 47 = 0.000250 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((8080 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) := hu.le
    have hu2 : ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((8080 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (16066464619198897 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ =
        Real.exp (47 : ℝ) / (Real.exp ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ) * (1 + ((8080 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 47) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (16066464619198897 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 47) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩)
        (δ := ((8080 / 10 ^ 12 : ℚ) : ℝ)) (u := ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ))
        (sq := (16066464619198897 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 9) (δ := ((8080 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((8080 / 10 ^ 12 / 9 : ℚ) : ℝ)) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩)
      (G := 1 + ((8080 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (16066464619198897 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 48
    have hB : envelopeB0BudgetS1k 48 = 0.000152 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((6000 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) := hu.le
    have hu2 : ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((6000 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (26489121998730745 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ =
        Real.exp (48 : ℝ) / (Real.exp ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ) * (1 + ((6000 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 48) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (26489121998730745 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 48) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩)
        (δ := ((6000 / 10 ^ 12 : ℚ) : ℝ)) (u := ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ))
        (sq := (26489121998730745 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 11) (δ := ((6000 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((6000 / 10 ^ 12 / 11 : ℚ) : ℝ)) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩)
      (G := 1 + ((6000 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (26489121998730745 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 49
    have hB : envelopeB0BudgetS1k 49 = 0.000092 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4682 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) := hu.le
    have hu2 : ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4682 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (43673178919170928 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ =
        Real.exp (49 : ℝ) / (Real.exp ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ) * (1 + ((4682 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 49) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (43673178919170928 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 49) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩)
        (δ := ((4682 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ))
        (sq := (43673178919170928 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 15) (δ := ((4682 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4682 / 10 ^ 12 / 15 : ℚ) : ℝ)) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩)
      (G := 1 + ((4682 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (43673178919170928 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 50
    have hB : envelopeB0BudgetS1k 50 = 0.000056 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((3889 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) := hu.le
    have hu2 : ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((3889 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (72004899078046777 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ =
        Real.exp (50 : ℝ) / (Real.exp ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ) * (1 + ((3889 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 50) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (72004899078046777 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 50) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩)
        (δ := ((3889 / 10 ^ 12 : ℚ) : ℝ)) (u := ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ))
        (sq := (72004899078046777 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 20) (δ := ((3889 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((3889 / 10 ^ 12 / 20 : ℚ) : ℝ)) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩)
      (G := 1 + ((3889 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (72004899078046777 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 51
    have hB : envelopeB0BudgetS1k 51 = 0.000034 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((3625 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) := hu.le
    have hu2 : ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((3625 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (118716008724504120 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ =
        Real.exp (51 : ℝ) / (Real.exp ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ) * (1 + ((3625 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 51) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (118716008724504120 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 51) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩)
        (δ := ((3625 / 10 ^ 12 : ℚ) : ℝ)) (u := ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ))
        (sq := (118716008724504120 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 28) (δ := ((3625 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((3625 / 10 ^ 12 / 28 : ℚ) : ℝ)) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩)
      (G := 1 + ((3625 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (118716008724504120 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 52
    have hB : envelopeB0BudgetS1k 52 = 0.000021 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((3803 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) := hu.le
    have hu2 : ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((3803 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (195729608739819827 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ =
        Real.exp (52 : ℝ) / (Real.exp ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ) * (1 + ((3803 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 52) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (195729608739819827 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 52) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩)
        (δ := ((3803 / 10 ^ 12 : ℚ) : ℝ)) (u := ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ))
        (sq := (195729608739819827 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 39) (δ := ((3803 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((3803 / 10 ^ 12 / 39 : ℚ) : ℝ)) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩)
      (G := 1 + ((3803 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (195729608739819827 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 53
    have hB : envelopeB0BudgetS1k 53 = 0.000013 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4088 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) := hu.le
    have hu2 : ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4088 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (322703569183712935 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ =
        Real.exp (53 : ℝ) / (Real.exp ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ) * (1 + ((4088 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 53) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (322703569183712935 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 53) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩)
        (δ := ((4088 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ))
        (sq := (322703569183712935 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 48) (δ := ((4088 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4088 / 10 ^ 12 / 48 : ℚ) : ℝ)) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩)
      (G := 1 + ((4088 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (322703569183712935 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 54
    have hB : envelopeB0BudgetS1k 54 = 0.000008 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4311 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) := hu.le
    have hu2 : ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4311 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (532048238571987187 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ =
        Real.exp (54 : ℝ) / (Real.exp ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ) * (1 + ((4311 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 54) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (532048238571987187 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 54) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩)
        (δ := ((4311 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ))
        (sq := (532048238571987187 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 54) (δ := ((4311 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4311 / 10 ^ 12 / 54 : ℚ) : ℝ)) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩)
      (G := 1 + ((4311 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (532048238571987187 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 55
    have hB : envelopeB0BudgetS1k 55 = 0.000005 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4386 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) := hu.le
    have hu2 : ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4386 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (877199247914940686 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ =
        Real.exp (55 : ℝ) / (Real.exp ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ) * (1 + ((4386 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 55) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (877199247914940686 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 55) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩)
        (δ := ((4386 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ))
        (sq := (877199247914940686 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 56) (δ := ((4386 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4386 / 10 ^ 12 / 56 : ℚ) : ℝ)) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩)
      (G := 1 + ((4386 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (877199247914940686 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 56
    have hB : envelopeB0BudgetS1k 56 = 0.000003 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4508 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) := hu.le
    have hu2 : ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4508 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (1446257058551755270 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ =
        Real.exp (56 : ℝ) / (Real.exp ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ) * (1 + ((4508 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 56) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (1446257058551755270 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 56) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩)
        (δ := ((4508 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ))
        (sq := (1446257058551755270 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 59) (δ := ((4508 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4508 / 10 ^ 12 / 59 : ℚ) : ℝ)) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩)
      (G := 1 + ((4508 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (1446257058551755270 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 57
    have hB : envelopeB0BudgetS1k 57 = 0.000002 := by norm_num [envelopeB0BudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4506 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) := hu.le
    have hu2 : ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4506 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (2384474775267187708 / 10 ^ 6 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ =
        Real.exp (57 : ℝ) / (Real.exp ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ) * (1 + ((4506 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 57) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (2384474775267187708 / 10 ^ 6 : ℝ) ^ 2 ≤ rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 57) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩)
        (δ := ((4506 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ))
        (sq := (2384474775267187708 / 10 ^ 6 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 59) (δ := ((4506 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4506 / 10 ^ 12 / 59 : ℚ) : ℝ)) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩)
      (G := 1 + ((4506 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (2384474775267187708 / 10 ^ 6 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow


/-- LEAF: pages 8 and 9 Lemma 2.6, displays 2.52 to 2.55, Sigma1: the zeros with absolute
ordinate above T0 = 1132491 and at most the printed T1 of the row contribute at most B1 X^(-1/2)
with B1 = S12 of display 2.54 from the Rosser upper count at T1 and display 2.25. Rows of log
index at most 57 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma1_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB1BudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- log index 0
    have hδ : (0 : ℝ) < ((35800/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((35800/10^12/5 : ℚ) : ℝ) := by norm_num
    have hu1 : ((35800/10^12/5 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩ := by
      rw [rowEndpointX_eq_evenBase_S1k]
      positivity
    have hT1 : (1132491 : ℝ) < ((272519712 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((272519712 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((35800/10^12 : ℚ) : ℝ)/2) / (2 + ((35800/10^12/5 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((35800/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((35800/10^12/5 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((35800/10^12 : ℚ) : ℝ)/2) / (2 + ((35800/10^12/5 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (1/2000000000 : ℝ) * ((1 + ((35800/10^12/5 : ℚ) : ℝ)/2 + ((35800/10^12/5 : ℚ) : ℝ)^2) * (1 + ((35800/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) ^ (-(1 / 2) : ℝ) ≤ (1/2000000000 : ℝ) * ((1 + ((35800/10^12/5 : ℚ) : ℝ)/2 + ((35800/10^12/5 : ℚ) : ℝ)^2) * (1 + ((35800/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_evenBase_S1k]
      exact endpointX_evenBase_rpow_le_S1k hδ hu hu1 rfl
    have hlog : Real.log ((((272519712 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (17 + 146336113/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((272519712 : ℕ) : ℝ) + 1)) (by norm_num) (k := 17)
        (f := 0.58534445200000000000) (c := (17 + 146336113/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((272519712 : ℕ) : ℝ) + 1) + Task259.countRemainder (((272519712 : ℕ) : ℝ) + 1) - 2001052 ≤
        (272519712+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 146336113/250000000) - 1) + 7/8 + 0.137*(17 + 146336113/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((272519712 : ℕ) : ℝ) + 1))
        (c := (17 + 146336113/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 5) (δ := ((35800/10^12 : ℚ) : ℝ)) (u := ((35800/10^12/5 : ℚ) : ℝ)) (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩)
      (T1 := ((272519712 : ℕ) : ℝ)) (G := 2 * (1 + ((35800/10^12 : ℚ) : ℝ)/2) / (2 + ((35800/10^12/5 : ℚ) : ℝ)/2)) (Xm := (1/2000000000 : ℝ) * ((1 + ((35800/10^12/5 : ℚ) : ℝ)/2 + ((35800/10^12/5 : ℚ) : ℝ)^2) * (1 + ((35800/10^12 : ℚ) : ℝ)/2))) (Cup := (272519712+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 146336113/250000000) - 1) + 7/8 + 0.137*(17 + 146336113/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 43
    have hδ : (0 : ℝ) < ((33490/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((33490/10^12/5 : ℚ) : ℝ) := by norm_num
    have hu1 : ((33490/10^12/5 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 43) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((291316980 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((291316980 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((33490/10^12 : ℚ) : ℝ)/2) / (2 + ((33490/10^12/5 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((33490/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((33490/10^12/5 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((33490/10^12 : ℚ) : ℝ)/2) / (2 + ((33490/10^12/5 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^43 * ((1 + ((33490/10^12/5 : ℚ) : ℝ)/2 + ((33490/10^12/5 : ℚ) : ℝ)^2) * (1 + ((33490/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^43 * ((1 + ((33490/10^12/5 : ℚ) : ℝ)/2 + ((33490/10^12/5 : ℚ) : ℝ)^2) * (1 + ((33490/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 43) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 43) (L := (43 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((291316980 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (17 + 163011363/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((291316980 : ℕ) : ℝ) + 1)) (by norm_num) (k := 17)
        (f := 0.65204545200000000000) (c := (17 + 163011363/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((291316980 : ℕ) : ℝ) + 1) + Task259.countRemainder (((291316980 : ℕ) : ℝ) + 1) - 2001052 ≤
        (291316980+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 163011363/250000000) - 1) + 7/8 + 0.137*(17 + 163011363/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((291316980 : ℕ) : ℝ) + 1))
        (c := (17 + 163011363/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 5) (δ := ((33490/10^12 : ℚ) : ℝ)) (u := ((33490/10^12/5 : ℚ) : ℝ)) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩)
      (T1 := ((291316980 : ℕ) : ℝ)) (G := 2 * (1 + ((33490/10^12 : ℚ) : ℝ)/2) / (2 + ((33490/10^12/5 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^43 * ((1 + ((33490/10^12/5 : ℚ) : ℝ)/2 + ((33490/10^12/5 : ℚ) : ℝ)^2) * (1 + ((33490/10^12 : ℚ) : ℝ)/2))) (Cup := (291316980+1 : ℝ)/(2*3.14159265358979323846) * ((17 + 163011363/250000000) - 1) + 7/8 + 0.137*(17 + 163011363/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 44
    have hδ : (0 : ℝ) < ((23300/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((23300/10^12/6 : ℚ) : ℝ) := by norm_num
    have hu1 : ((23300/10^12/6 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 44) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((488509984 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((488509984 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((23300/10^12 : ℚ) : ℝ)/2) / (2 + ((23300/10^12/6 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((23300/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((23300/10^12/6 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((23300/10^12 : ℚ) : ℝ)/2) / (2 + ((23300/10^12/6 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^44 * ((1 + ((23300/10^12/6 : ℚ) : ℝ)/2 + ((23300/10^12/6 : ℚ) : ℝ)^2) * (1 + ((23300/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^44 * ((1 + ((23300/10^12/6 : ℚ) : ℝ)/2 + ((23300/10^12/6 : ℚ) : ℝ)^2) * (1 + ((23300/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 44) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 44) (L := (44 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((488509984 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (18 + 42248353/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((488509984 : ℕ) : ℝ) + 1)) (by norm_num) (k := 18)
        (f := 0.16899341200000000000) (c := (18 + 42248353/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((488509984 : ℕ) : ℝ) + 1) + Task259.countRemainder (((488509984 : ℕ) : ℝ) + 1) - 2001052 ≤
        (488509984+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 42248353/250000000) - 1) + 7/8 + 0.137*(18 + 42248353/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((488509984 : ℕ) : ℝ) + 1))
        (c := (18 + 42248353/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 6) (δ := ((23300/10^12 : ℚ) : ℝ)) (u := ((23300/10^12/6 : ℚ) : ℝ)) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩)
      (T1 := ((488509984 : ℕ) : ℝ)) (G := 2 * (1 + ((23300/10^12 : ℚ) : ℝ)/2) / (2 + ((23300/10^12/6 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^44 * ((1 + ((23300/10^12/6 : ℚ) : ℝ)/2 + ((23300/10^12/6 : ℚ) : ℝ)^2) * (1 + ((23300/10^12 : ℚ) : ℝ)/2))) (Cup := (488509984+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 42248353/250000000) - 1) + 7/8 + 0.137*(18 + 42248353/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 45
    have hδ : (0 : ℝ) < ((16280/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((16280/10^12/7 : ℚ) : ℝ) := by norm_num
    have hu1 : ((16280/10^12/7 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 45) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((797398875 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((797398875 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((16280/10^12 : ℚ) : ℝ)/2) / (2 + ((16280/10^12/7 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((16280/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((16280/10^12/7 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((16280/10^12 : ℚ) : ℝ)/2) / (2 + ((16280/10^12/7 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^45 * ((1 + ((16280/10^12/7 : ℚ) : ℝ)/2 + ((16280/10^12/7 : ℚ) : ℝ)^2) * (1 + ((16280/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^45 * ((1 + ((16280/10^12/7 : ℚ) : ℝ)/2 + ((16280/10^12/7 : ℚ) : ℝ)^2) * (1 + ((16280/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 45) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 45) (L := (45 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((797398875 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (18 + 329494261/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((797398875 : ℕ) : ℝ) + 1)) (by norm_num) (k := 18)
        (f := 0.65898852200000000000) (c := (18 + 329494261/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((797398875 : ℕ) : ℝ) + 1) + Task259.countRemainder (((797398875 : ℕ) : ℝ) + 1) - 2001052 ≤
        (797398875+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 329494261/500000000) - 1) + 7/8 + 0.137*(18 + 329494261/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((797398875 : ℕ) : ℝ) + 1))
        (c := (18 + 329494261/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 7) (δ := ((16280/10^12 : ℚ) : ℝ)) (u := ((16280/10^12/7 : ℚ) : ℝ)) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩)
      (T1 := ((797398875 : ℕ) : ℝ)) (G := 2 * (1 + ((16280/10^12 : ℚ) : ℝ)/2) / (2 + ((16280/10^12/7 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^45 * ((1 + ((16280/10^12/7 : ℚ) : ℝ)/2 + ((16280/10^12/7 : ℚ) : ℝ)^2) * (1 + ((16280/10^12 : ℚ) : ℝ)/2))) (Cup := (797398875+1 : ℝ)/(2*3.14159265358979323846) * ((18 + 329494261/500000000) - 1) + 7/8 + 0.137*(18 + 329494261/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 46
    have hδ : (0 : ℝ) < ((11340/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((11340/10^12/8 : ℚ) : ℝ) := by norm_num
    have hu1 : ((11340/10^12/8 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 46) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((1284120197 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((1284120197 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((11340/10^12 : ℚ) : ℝ)/2) / (2 + ((11340/10^12/8 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((11340/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((11340/10^12/8 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((11340/10^12 : ℚ) : ℝ)/2) / (2 + ((11340/10^12/8 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^46 * ((1 + ((11340/10^12/8 : ℚ) : ℝ)/2 + ((11340/10^12/8 : ℚ) : ℝ)^2) * (1 + ((11340/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^46 * ((1 + ((11340/10^12/8 : ℚ) : ℝ)/2 + ((11340/10^12/8 : ℚ) : ℝ)^2) * (1 + ((11340/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 46) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 46) (L := (46 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((1284120197 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (19 + 2116603/15625000 : ℝ) :=
      log_ratio_le_S1k (T := (((1284120197 : ℕ) : ℝ) + 1)) (by norm_num) (k := 19)
        (f := 0.13546259200000000000) (c := (19 + 2116603/15625000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((1284120197 : ℕ) : ℝ) + 1) + Task259.countRemainder (((1284120197 : ℕ) : ℝ) + 1) - 2001052 ≤
        (1284120197+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 2116603/15625000) - 1) + 7/8 + 0.137*(19 + 2116603/15625000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((1284120197 : ℕ) : ℝ) + 1))
        (c := (19 + 2116603/15625000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 8) (δ := ((11340/10^12 : ℚ) : ℝ)) (u := ((11340/10^12/8 : ℚ) : ℝ)) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩)
      (T1 := ((1284120197 : ℕ) : ℝ)) (G := 2 * (1 + ((11340/10^12 : ℚ) : ℝ)/2) / (2 + ((11340/10^12/8 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^46 * ((1 + ((11340/10^12/8 : ℚ) : ℝ)/2 + ((11340/10^12/8 : ℚ) : ℝ)^2) * (1 + ((11340/10^12 : ℚ) : ℝ)/2))) (Cup := (1284120197+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 2116603/15625000) - 1) + 7/8 + 0.137*(19 + 2116603/15625000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 47
    have hδ : (0 : ℝ) < ((8080/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((8080/10^12/9 : ℚ) : ℝ) := by norm_num
    have hu1 : ((8080/10^12/9 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 47) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((1996029891 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((1996029891 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((8080/10^12 : ℚ) : ℝ)/2) / (2 + ((8080/10^12/9 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((8080/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((8080/10^12/9 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((8080/10^12 : ℚ) : ℝ)/2) / (2 + ((8080/10^12/9 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^47 * ((1 + ((8080/10^12/9 : ℚ) : ℝ)/2 + ((8080/10^12/9 : ℚ) : ℝ)^2) * (1 + ((8080/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^47 * ((1 + ((8080/10^12/9 : ℚ) : ℝ)/2 + ((8080/10^12/9 : ℚ) : ℝ)^2) * (1 + ((8080/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 47) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 47) (L := (47 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((1996029891 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (19 + 144137233/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((1996029891 : ℕ) : ℝ) + 1)) (by norm_num) (k := 19)
        (f := 0.57654893200000000000) (c := (19 + 144137233/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((1996029891 : ℕ) : ℝ) + 1) + Task259.countRemainder (((1996029891 : ℕ) : ℝ) + 1) - 2001052 ≤
        (1996029891+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 144137233/250000000) - 1) + 7/8 + 0.137*(19 + 144137233/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((1996029891 : ℕ) : ℝ) + 1))
        (c := (19 + 144137233/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 9) (δ := ((8080/10^12 : ℚ) : ℝ)) (u := ((8080/10^12/9 : ℚ) : ℝ)) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩)
      (T1 := ((1996029891 : ℕ) : ℝ)) (G := 2 * (1 + ((8080/10^12 : ℚ) : ℝ)/2) / (2 + ((8080/10^12/9 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^47 * ((1 + ((8080/10^12/9 : ℚ) : ℝ)/2 + ((8080/10^12/9 : ℚ) : ℝ)^2) * (1 + ((8080/10^12 : ℚ) : ℝ)/2))) (Cup := (1996029891+1 : ℝ)/(2*3.14159265358979323846) * ((19 + 144137233/250000000) - 1) + 7/8 + 0.137*(19 + 144137233/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 48
    have hδ : (0 : ℝ) < ((6000/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((6000/10^12/11 : ℚ) : ℝ) := by norm_num
    have hu1 : ((6000/10^12/11 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 48) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((3204848430 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((3204848430 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((6000/10^12 : ℚ) : ℝ)/2) / (2 + ((6000/10^12/11 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((6000/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((6000/10^12/11 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((6000/10^12 : ℚ) : ℝ)/2) / (2 + ((6000/10^12/11 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^48 * ((1 + ((6000/10^12/11 : ℚ) : ℝ)/2 + ((6000/10^12/11 : ℚ) : ℝ)^2) * (1 + ((6000/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^48 * ((1 + ((6000/10^12/11 : ℚ) : ℝ)/2 + ((6000/10^12/11 : ℚ) : ℝ)^2) * (1 + ((6000/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 48) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 48) (L := (48 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((3204848430 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (20 + 12513393/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((3204848430 : ℕ) : ℝ) + 1)) (by norm_num) (k := 20)
        (f := 0.050053572000000000000) (c := (20 + 12513393/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((3204848430 : ℕ) : ℝ) + 1) + Task259.countRemainder (((3204848430 : ℕ) : ℝ) + 1) - 2001052 ≤
        (3204848430+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 12513393/250000000) - 1) + 7/8 + 0.137*(20 + 12513393/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((3204848430 : ℕ) : ℝ) + 1))
        (c := (20 + 12513393/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 11) (δ := ((6000/10^12 : ℚ) : ℝ)) (u := ((6000/10^12/11 : ℚ) : ℝ)) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩)
      (T1 := ((3204848430 : ℕ) : ℝ)) (G := 2 * (1 + ((6000/10^12 : ℚ) : ℝ)/2) / (2 + ((6000/10^12/11 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^48 * ((1 + ((6000/10^12/11 : ℚ) : ℝ)/2 + ((6000/10^12/11 : ℚ) : ℝ)^2) * (1 + ((6000/10^12 : ℚ) : ℝ)/2))) (Cup := (3204848430+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 12513393/250000000) - 1) + 7/8 + 0.137*(20 + 12513393/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 49
    have hδ : (0 : ℝ) < ((4682/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4682/10^12/15 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4682/10^12/15 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 49) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((5415123831 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((5415123831 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4682/10^12 : ℚ) : ℝ)/2) / (2 + ((4682/10^12/15 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4682/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4682/10^12/15 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4682/10^12 : ℚ) : ℝ)/2) / (2 + ((4682/10^12/15 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^49 * ((1 + ((4682/10^12/15 : ℚ) : ℝ)/2 + ((4682/10^12/15 : ℚ) : ℝ)^2) * (1 + ((4682/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^49 * ((1 + ((4682/10^12/15 : ℚ) : ℝ)/2 + ((4682/10^12/15 : ℚ) : ℝ)^2) * (1 + ((4682/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 49) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 49) (L := (49 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((5415123831 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (20 + 287292261/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((5415123831 : ℕ) : ℝ) + 1)) (by norm_num) (k := 20)
        (f := 0.57458452200000000000) (c := (20 + 287292261/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((5415123831 : ℕ) : ℝ) + 1) + Task259.countRemainder (((5415123831 : ℕ) : ℝ) + 1) - 2001052 ≤
        (5415123831+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 287292261/500000000) - 1) + 7/8 + 0.137*(20 + 287292261/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((5415123831 : ℕ) : ℝ) + 1))
        (c := (20 + 287292261/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 15) (δ := ((4682/10^12 : ℚ) : ℝ)) (u := ((4682/10^12/15 : ℚ) : ℝ)) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩)
      (T1 := ((5415123831 : ℕ) : ℝ)) (G := 2 * (1 + ((4682/10^12 : ℚ) : ℝ)/2) / (2 + ((4682/10^12/15 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^49 * ((1 + ((4682/10^12/15 : ℚ) : ℝ)/2 + ((4682/10^12/15 : ℚ) : ℝ)^2) * (1 + ((4682/10^12 : ℚ) : ℝ)/2))) (Cup := (5415123831+1 : ℝ)/(2*3.14159265358979323846) * ((20 + 287292261/500000000) - 1) + 7/8 + 0.137*(20 + 287292261/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 50
    have hδ : (0 : ℝ) < ((3889/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3889/10^12/20 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3889/10^12/20 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 50) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((8466793105 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((8466793105 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((3889/10^12 : ℚ) : ℝ)/2) / (2 + ((3889/10^12/20 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((3889/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((3889/10^12/20 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((3889/10^12 : ℚ) : ℝ)/2) / (2 + ((3889/10^12/20 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^50 * ((1 + ((3889/10^12/20 : ℚ) : ℝ)/2 + ((3889/10^12/20 : ℚ) : ℝ)^2) * (1 + ((3889/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^50 * ((1 + ((3889/10^12/20 : ℚ) : ℝ)/2 + ((3889/10^12/20 : ℚ) : ℝ)^2) * (1 + ((3889/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 50) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 50) (L := (50 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((8466793105 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 1346287/62500000 : ℝ) :=
      log_ratio_le_S1k (T := (((8466793105 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.021540592000000000000) (c := (21 + 1346287/62500000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((8466793105 : ℕ) : ℝ) + 1) + Task259.countRemainder (((8466793105 : ℕ) : ℝ) + 1) - 2001052 ≤
        (8466793105+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 1346287/62500000) - 1) + 7/8 + 0.137*(21 + 1346287/62500000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((8466793105 : ℕ) : ℝ) + 1))
        (c := (21 + 1346287/62500000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 20) (δ := ((3889/10^12 : ℚ) : ℝ)) (u := ((3889/10^12/20 : ℚ) : ℝ)) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩)
      (T1 := ((8466793105 : ℕ) : ℝ)) (G := 2 * (1 + ((3889/10^12 : ℚ) : ℝ)/2) / (2 + ((3889/10^12/20 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^50 * ((1 + ((3889/10^12/20 : ℚ) : ℝ)/2 + ((3889/10^12/20 : ℚ) : ℝ)^2) * (1 + ((3889/10^12 : ℚ) : ℝ)/2))) (Cup := (8466793105+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 1346287/62500000) - 1) + 7/8 + 0.137*(21 + 1346287/62500000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 51
    have hδ : (0 : ℝ) < ((3625/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3625/10^12/28 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3625/10^12/28 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 51) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((12399463961 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((12399463961 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((3625/10^12 : ℚ) : ℝ)/2) / (2 + ((3625/10^12/28 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((3625/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((3625/10^12/28 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((3625/10^12 : ℚ) : ℝ)/2) / (2 + ((3625/10^12/28 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^51 * ((1 + ((3625/10^12/28 : ℚ) : ℝ)/2 + ((3625/10^12/28 : ℚ) : ℝ)^2) * (1 + ((3625/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^51 * ((1 + ((3625/10^12/28 : ℚ) : ℝ)/2 + ((3625/10^12/28 : ℚ) : ℝ)^2) * (1 + ((3625/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 51) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 51) (L := (51 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((12399463961 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 201521011/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((12399463961 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.40304202200000000000) (c := (21 + 201521011/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((12399463961 : ℕ) : ℝ) + 1) + Task259.countRemainder (((12399463961 : ℕ) : ℝ) + 1) - 2001052 ≤
        (12399463961+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 201521011/500000000) - 1) + 7/8 + 0.137*(21 + 201521011/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((12399463961 : ℕ) : ℝ) + 1))
        (c := (21 + 201521011/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 28) (δ := ((3625/10^12 : ℚ) : ℝ)) (u := ((3625/10^12/28 : ℚ) : ℝ)) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩)
      (T1 := ((12399463961 : ℕ) : ℝ)) (G := 2 * (1 + ((3625/10^12 : ℚ) : ℝ)/2) / (2 + ((3625/10^12/28 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^51 * ((1 + ((3625/10^12/28 : ℚ) : ℝ)/2 + ((3625/10^12/28 : ℚ) : ℝ)^2) * (1 + ((3625/10^12 : ℚ) : ℝ)/2))) (Cup := (12399463961+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 201521011/500000000) - 1) + 7/8 + 0.137*(21 + 201521011/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 52
    have hδ : (0 : ℝ) < ((3803/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((3803/10^12/39 : ℚ) : ℝ) := by norm_num
    have hu1 : ((3803/10^12/39 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 52) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((16139006408 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((16139006408 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((3803/10^12 : ℚ) : ℝ)/2) / (2 + ((3803/10^12/39 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((3803/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((3803/10^12/39 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((3803/10^12 : ℚ) : ℝ)/2) / (2 + ((3803/10^12/39 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^52 * ((1 + ((3803/10^12/39 : ℚ) : ℝ)/2 + ((3803/10^12/39 : ℚ) : ℝ)^2) * (1 + ((3803/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^52 * ((1 + ((3803/10^12/39 : ℚ) : ℝ)/2 + ((3803/10^12/39 : ℚ) : ℝ)^2) * (1 + ((3803/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 52) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 52) (L := (52 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((16139006408 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 333313941/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((16139006408 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.66662788200000000000) (c := (21 + 333313941/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((16139006408 : ℕ) : ℝ) + 1) + Task259.countRemainder (((16139006408 : ℕ) : ℝ) + 1) - 2001052 ≤
        (16139006408+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 333313941/500000000) - 1) + 7/8 + 0.137*(21 + 333313941/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((16139006408 : ℕ) : ℝ) + 1))
        (c := (21 + 333313941/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 39) (δ := ((3803/10^12 : ℚ) : ℝ)) (u := ((3803/10^12/39 : ℚ) : ℝ)) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩)
      (T1 := ((16139006408 : ℕ) : ℝ)) (G := 2 * (1 + ((3803/10^12 : ℚ) : ℝ)/2) / (2 + ((3803/10^12/39 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^52 * ((1 + ((3803/10^12/39 : ℚ) : ℝ)/2 + ((3803/10^12/39 : ℚ) : ℝ)^2) * (1 + ((3803/10^12 : ℚ) : ℝ)/2))) (Cup := (16139006408+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 333313941/500000000) - 1) + 7/8 + 0.137*(21 + 333313941/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 53
    have hδ : (0 : ℝ) < ((4088/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4088/10^12/48 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4088/10^12/48 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 53) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((18290358817 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((18290358817 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4088/10^12 : ℚ) : ℝ)/2) / (2 + ((4088/10^12/48 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4088/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4088/10^12/48 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4088/10^12 : ℚ) : ℝ)/2) / (2 + ((4088/10^12/48 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^53 * ((1 + ((4088/10^12/48 : ℚ) : ℝ)/2 + ((4088/10^12/48 : ℚ) : ℝ)^2) * (1 + ((4088/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^53 * ((1 + ((4088/10^12/48 : ℚ) : ℝ)/2 + ((4088/10^12/48 : ℚ) : ℝ)^2) * (1 + ((4088/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 53) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 53) (L := (53 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((18290358817 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 395881431/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((18290358817 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.79176286200000000000) (c := (21 + 395881431/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((18290358817 : ℕ) : ℝ) + 1) + Task259.countRemainder (((18290358817 : ℕ) : ℝ) + 1) - 2001052 ≤
        (18290358817+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 395881431/500000000) - 1) + 7/8 + 0.137*(21 + 395881431/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((18290358817 : ℕ) : ℝ) + 1))
        (c := (21 + 395881431/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 48) (δ := ((4088/10^12 : ℚ) : ℝ)) (u := ((4088/10^12/48 : ℚ) : ℝ)) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩)
      (T1 := ((18290358817 : ℕ) : ℝ)) (G := 2 * (1 + ((4088/10^12 : ℚ) : ℝ)/2) / (2 + ((4088/10^12/48 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^53 * ((1 + ((4088/10^12/48 : ℚ) : ℝ)/2 + ((4088/10^12/48 : ℚ) : ℝ)^2) * (1 + ((4088/10^12 : ℚ) : ℝ)/2))) (Cup := (18290358817+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 395881431/500000000) - 1) + 7/8 + 0.137*(21 + 395881431/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 54
    have hδ : (0 : ℝ) < ((4311/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4311/10^12/54 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4311/10^12/54 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 54) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((19412056863 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((19412056863 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4311/10^12 : ℚ) : ℝ)/2) / (2 + ((4311/10^12/54 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4311/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4311/10^12/54 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4311/10^12 : ℚ) : ℝ)/2) / (2 + ((4311/10^12/54 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^54 * ((1 + ((4311/10^12/54 : ℚ) : ℝ)/2 + ((4311/10^12/54 : ℚ) : ℝ)^2) * (1 + ((4311/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^54 * ((1 + ((4311/10^12/54 : ℚ) : ℝ)/2 + ((4311/10^12/54 : ℚ) : ℝ)^2) * (1 + ((4311/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 54) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 54) (L := (54 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((19412056863 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 425641571/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((19412056863 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.85128314200000000000) (c := (21 + 425641571/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((19412056863 : ℕ) : ℝ) + 1) + Task259.countRemainder (((19412056863 : ℕ) : ℝ) + 1) - 2001052 ≤
        (19412056863+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 425641571/500000000) - 1) + 7/8 + 0.137*(21 + 425641571/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((19412056863 : ℕ) : ℝ) + 1))
        (c := (21 + 425641571/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 54) (δ := ((4311/10^12 : ℚ) : ℝ)) (u := ((4311/10^12/54 : ℚ) : ℝ)) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩)
      (T1 := ((19412056863 : ℕ) : ℝ)) (G := 2 * (1 + ((4311/10^12 : ℚ) : ℝ)/2) / (2 + ((4311/10^12/54 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^54 * ((1 + ((4311/10^12/54 : ℚ) : ℝ)/2 + ((4311/10^12/54 : ℚ) : ℝ)^2) * (1 + ((4311/10^12 : ℚ) : ℝ)/2))) (Cup := (19412056863+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 425641571/500000000) - 1) + 7/8 + 0.137*(21 + 425641571/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 55
    have hδ : (0 : ℝ) < ((4386/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4386/10^12/56 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4386/10^12/56 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 55) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((19757119193 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((19757119193 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4386/10^12 : ℚ) : ℝ)/2) / (2 + ((4386/10^12/56 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4386/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4386/10^12/56 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4386/10^12 : ℚ) : ℝ)/2) / (2 + ((4386/10^12/56 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^55 * ((1 + ((4386/10^12/56 : ℚ) : ℝ)/2 + ((4386/10^12/56 : ℚ) : ℝ)^2) * (1 + ((4386/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^55 * ((1 + ((4386/10^12/56 : ℚ) : ℝ)/2 + ((4386/10^12/56 : ℚ) : ℝ)^2) * (1 + ((4386/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 55) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 55) (L := (55 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((19757119193 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 54306417/62500000 : ℝ) :=
      log_ratio_le_S1k (T := (((19757119193 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.86890267200000000000) (c := (21 + 54306417/62500000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((19757119193 : ℕ) : ℝ) + 1) + Task259.countRemainder (((19757119193 : ℕ) : ℝ) + 1) - 2001052 ≤
        (19757119193+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 54306417/62500000) - 1) + 7/8 + 0.137*(21 + 54306417/62500000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((19757119193 : ℕ) : ℝ) + 1))
        (c := (21 + 54306417/62500000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 56) (δ := ((4386/10^12 : ℚ) : ℝ)) (u := ((4386/10^12/56 : ℚ) : ℝ)) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩)
      (T1 := ((19757119193 : ℕ) : ℝ)) (G := 2 * (1 + ((4386/10^12 : ℚ) : ℝ)/2) / (2 + ((4386/10^12/56 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^55 * ((1 + ((4386/10^12/56 : ℚ) : ℝ)/2 + ((4386/10^12/56 : ℚ) : ℝ)^2) * (1 + ((4386/10^12 : ℚ) : ℝ)/2))) (Cup := (19757119193+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 54306417/62500000) - 1) + 7/8 + 0.137*(21 + 54306417/62500000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 56
    have hδ : (0 : ℝ) < ((4508/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4508/10^12/59 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4508/10^12/59 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 56) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20210075547 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20210075547 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4508/10^12 : ℚ) : ℝ)/2) / (2 + ((4508/10^12/59 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4508/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4508/10^12/59 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4508/10^12 : ℚ) : ℝ)/2) / (2 + ((4508/10^12/59 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^56 * ((1 + ((4508/10^12/59 : ℚ) : ℝ)/2 + ((4508/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4508/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^56 * ((1 + ((4508/10^12/59 : ℚ) : ℝ)/2 + ((4508/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4508/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 56) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 56) (L := (56 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20210075547 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 222892513/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((20210075547 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.89157005200000000000) (c := (21 + 222892513/250000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20210075547 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20210075547 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20210075547+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 222892513/250000000) - 1) + 7/8 + 0.137*(21 + 222892513/250000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20210075547 : ℕ) : ℝ) + 1))
        (c := (21 + 222892513/250000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 59) (δ := ((4508/10^12 : ℚ) : ℝ)) (u := ((4508/10^12/59 : ℚ) : ℝ)) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩)
      (T1 := ((20210075547 : ℕ) : ℝ)) (G := 2 * (1 + ((4508/10^12 : ℚ) : ℝ)/2) / (2 + ((4508/10^12/59 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^56 * ((1 + ((4508/10^12/59 : ℚ) : ℝ)/2 + ((4508/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4508/10^12 : ℚ) : ℝ)/2))) (Cup := (20210075547+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 222892513/250000000) - 1) + 7/8 + 0.137*(21 + 222892513/250000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]

  · -- log index 57
    have hδ : (0 : ℝ) < ((4506/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4506/10^12/59 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4506/10^12/59 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 57) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20219045843 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20219045843 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4506/10^12 : ℚ) : ℝ)/2) / (2 + ((4506/10^12/59 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4506/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4506/10^12/59 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4506/10^12 : ℚ) : ℝ)/2) / (2 + ((4506/10^12/59 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^57 * ((1 + ((4506/10^12/59 : ℚ) : ℝ)/2 + ((4506/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4506/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^57 * ((1 + ((4506/10^12/59 : ℚ) : ℝ)/2 + ((4506/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4506/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 57) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 57) (L := (57 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20219045843 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 446006901/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((20219045843 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.89201380200000000000) (c := (21 + 446006901/500000000 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20219045843 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20219045843 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20219045843+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 446006901/500000000) - 1) + 7/8 + 0.137*(21 + 446006901/500000000) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20219045843 : ℕ) : ℝ) + 1))
        (c := (21 + 446006901/500000000 : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 59) (δ := ((4506/10^12 : ℚ) : ℝ)) (u := ((4506/10^12/59 : ℚ) : ℝ)) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩)
      (T1 := ((20219045843 : ℕ) : ℝ)) (G := 2 * (1 + ((4506/10^12 : ℚ) : ℝ)/2) / (2 + ((4506/10^12/59 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^57 * ((1 + ((4506/10^12/59 : ℚ) : ℝ)/2 + ((4506/10^12/59 : ℚ) : ℝ)^2) * (1 + ((4506/10^12 : ℚ) : ℝ)/2))) (Cup := (20219045843+1 : ℝ)/(2*3.14159265358979323846) * ((21 + 446006901/500000000) - 1) + 7/8 + 0.137*(21 + 446006901/500000000) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1BudgetS1k]
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow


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

private theorem cert_row (m d S D scale : ℕ) (eps cap : ℚ) (ns : List ℕ)
    (hS : 0 < S) (hD : 0 < D)
    (hv0 : ns.getD 0 0 = 0) (hv1 : ns.getD (m + 1) 0 = D)
    (hadj : ∀ i : Fin (m + 1), ns.getD i.val 0 ≤ ns.getD (i.val + 1) 0)
    (hε : 0 ≤ eps)
    (hres : ((∑ k ∈ Finset.range (m + 1),
      |(-1 : ℤ)^k * Nat.fast_choose m k * Nat.fast_choose (m + k) m * ((D ^ m : ℕ) : ℤ) -
        ((List.range m).foldl (fun (cs : List ℤ) (j : ℕ) =>
          List.ofFn fun i : Fin (cs.length + 1) =>
            ((ns.getD (min (j + 1) (m + 1)) 0 : ℕ) : ℤ) * cs.getD i.val 0 -
              if i.val = 0 then 0 else (D : ℤ) * cs.getD (i.val - 1) 0) [scale]).getD k 0| : ℤ) : ℚ) ≤
        eps * ((D ^ m : ℕ) : ℚ))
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
      ((2 * m + 1).factorial : ℚ) / m.factorial * ((GN : ℚ) / (PD : ℚ) + 4 * eps) ≤ cap) :
    higherFactor m ((d / S : ℚ) : ℝ) ≤ (cap : ℝ) := by
  let cs : List ℚ := (List.range m).foldl
      (fun (cs : List ℚ) (j : ℕ) => List.ofFn fun i : Fin (cs.length + 1) =>
        (((ns.getD (min (j + 1) (m + 1)) 0 : ℕ) : ℚ) / D) * cs.getD i.val 0 -
          if i.val = 0 then 0 else cs.getD (i.val - 1) 0) [(scale : ℚ)]
  have hcs := rootCoefficients_spec_S3
    (fun i => (((ns.getD (min i (m + 1)) 0 : ℕ) : ℚ) / D)) (scale : ℚ) m
  obtain ⟨hlencs, hevalcs⟩ := hcs
  have herr := coefficient_error_bound_S3 m D scale
    (fun i => ns.getD (min i (m + 1)) 0) eps hD hres
  exact higherFactor_from_grouped_certificate_S3 m d S D scale eps cap ns cs
    hS hD hv0 hv1 hadj hε hlencs hevalcs herr hw2 hmoment

set_option maxHeartbeats 20000000 in
private theorem rowCert_0 : higherFactor 5 (((35800 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((862354157817 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) := by
  exact cert_row 5 35800 (10^12) (10^(27+5)) (Nat.fast_choose (2*5) 5) (1/10^22) (((862354157817 : ℚ) / (10 : ℚ) ^ 7)) ([0, 4691007703066800360118656085030, 23076534494715845448184278964990, 50000000000000000000000000000000, 76923465505284154551815721035010, 95308992296933199639881343914970, 10^32]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_43 : higherFactor 5 (((33490 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((862354151841 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) := by
  exact cert_row 5 33490 (10^12) (10^(27+5)) (Nat.fast_choose (2*5) 5) (1/10^22) (((862354151841 : ℚ) / (10 : ℚ) ^ 7)) ([0, 4691007703066800360118656085030, 23076534494715845448184278964990, 50000000000000000000000000000000, 76923465505284154551815721035010, 95308992296933199639881343914970, 10^32]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_44 : higherFactor 6 (((23300 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((20626440897507 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) := by
  exact cert_row 6 23300 (10^12) (10^(27+6)) (Nat.fast_choose (2*6) 6) (1/10^22) (((20626440897507 : ℚ) / (10 : ℚ) ^ 7)) ([0, 33765242898423986093849222753003, 169395306766867743169300202490047, 380690406958401545684749139159644, 619309593041598454315250860840356, 830604693233132256830699797509953, 966234757101576013906150777246997, 10^33]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_45 : higherFactor 7 (((16280 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((576118881223261 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) := by
  exact cert_row 7 16280 (10^12) (10^(27+7)) (Nat.fast_choose (2*7) 7) (1/10^22) (((576118881223261 : ℚ) / (10 : ℚ) ^ 7)) ([0, 254460438286207377369051579760744, 1292344072003027800680676133596058, 2970774243113014165466967939615193, 5000000000000000000000000000000000, 7029225756886985834533032060384807, 8707655927996972199319323866403942, 9745539561713792622630948420239256, 10^34]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_46 : higherFactor 8 (((11340 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((18401303679381 : ℚ) / (10 : ℚ) ^ 4)) : ℚ) : ℝ)) := by
  exact cert_row 8 11340 (10^12) (10^(27+8)) (Nat.fast_choose (2*8) 8) (1/10^22) (((18401303679381 : ℚ) / (10 : ℚ) ^ 4)) ([0, 1985507175123188415821956571526350, 10166676129318663020422303176208478, 23723379504183550709113047540537683, 40828267875217509753026192881990801, 59171732124782490246973807118009199, 76276620495816449290886952459462317, 89833323870681336979577696823791522, 98014492824876811584178043428473650, 10^35]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_47 : higherFactor 9 (((8080 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((661472057439286 : ℚ) / (10 : ℚ) ^ 4)) : ℚ) : ℝ)) := by
  exact cert_row 9 8080 (10^12) (10^(27+9)) (Nat.fast_choose (2*9) 9) (1/10^22) (((661472057439286 : ℚ) / (10 : ℚ) ^ 4)) ([0, 15919880246186955082211898548163565, 81984446336682102850285105965132562, 193314283649704801345648980329262908, 337873288298095535480730992678331696, 500000000000000000000000000000000000, 662126711701904464519269007321668304, 806685716350295198654351019670737092, 918015553663317897149714894034867438, 984080119753813044917788101451836435, 10^36]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_48 : higherFactor 11 (((6000 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ (((((116166861825001 : ℚ)) : ℚ) : ℝ)) := by
  exact cert_row 11 6000 (10^12) (10^(27+11)) (Nat.fast_choose (2*11) 11) (1/10^22) ((116166861825001 : ℚ)) ([0, 1088567092697150359803099943857130461, 5646870011595235046242111534803636668, 13492399721297533795329187398442327098, 24045193539659409203713716527069522276, 36522842202382751383423400729956923766, 50000000000000000000000000000000000000, 63477157797617248616576599270043076234, 75954806460340590796286283472930477724, 86507600278702466204670812601557672902, 94353129988404764953757888465196363332, 98911432907302849640196900056142869539, 10^38]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_49 : higherFactor 15 (((4682 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((9716627845082823 : ℚ) * (10 : ℚ) ^ 5)) : ℚ) : ℝ)) := by
  exact cert_row 15 4682 (10^12) (10^(27+15)) (Nat.fast_choose (2*15) 15) (1/10^22) (((9716627845082823 : ℚ) * (10 : ℚ) ^ 5)) ([0, 6003740989757285755217140706693709426514, 31363303799647047846120526144895264378002, 75896708294786391899675839612891574316872, 137791134319914976291906972693030995184550, 214513913695730576231386631373044679380807, 302924326461218315051396314509477265818624, 399402953001282738849685848302701896093582, 500000000000000000000000000000000000000000, 600597046998717261150314151697298103906418, 697075673538781684948603685490522734181376, 785486086304269423768613368626955320619193, 862208865680085023708093027306969004815450, 924103291705213608100324160387108425683128, 968636696200352952153879473855104735621998, 993996259010242714244782859293306290573486, 10^42]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_50 : higherFactor 20 (((3889 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((18477138264631862 : ℚ) * (10 : ℚ) ^ 14)) : ℚ) : ℝ)) := by
  exact cert_row 20 3889 (10^12) (10^(27+20)) (Nat.fast_choose (2*20) 20) (1/10^22) (((18477138264631862 : ℚ) * (10 : ℚ) ^ 14)) ([0, 343570040745253760693880576433986088867643455, 1801403636104310436616693440136138904396983610, 4388278587433704706612377939835094347540760129, 8044151408889058830273546914923965733518531747, 12683404676992460369284746482217920484463466022, 18197315963674248727358165188685703162830544160, 24456649902458645099781797452237450078725433540, 31314695564229021966372591148753638130212683915, 38610707442917746095975190231571268762845553116, 46173673943325133312267979530058089449760186659, 53826326056674866687732020469941910550239813341, 61389292557082253904024809768428731237154446884, 68685304435770978033627408851246361869787316085, 75543350097541354900218202547762549921274566460, 81802684036325751272641834811314296837169455840, 87316595323007539630715253517782079515536533978, 91955848591110941169726453085076034266481468253, 95611721412566295293387622060164905652459239871, 98198596363895689563383306559863861095603016390, 99656429959254746239306119423566013911132356545, 10^47]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_51 : higherFactor 28 (((3625 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((15150560372225919 : ℚ) * (10 : ℚ) ^ 30)) : ℚ) : ℝ)) := by
  exact cert_row 28 3625 (10^12) (10^(27+28)) (Nat.fast_choose (2*28) 28) (1/10^22) (((15150560372225919 : ℚ) * (10 : ℚ) ^ 30)) ([0, 17787512130227750247818047583445041249347839517870477, 93484173145636231527200270960848617779225233734308452, 228703596855309013729490801473922054982980629560241623, 421834868039339630651552883350364268237516023954392457, 670537387128024755288727163101565978290685846078868315, 971793145414104142760570222873611706641492925958441659, 1321945609931841139859277448537328159919694900034790534, 1716744529805675193900509117466285892151991548750350191, 2151397640942991403459983583217845334376436571716763861, 2620628875224408694827940761662829786863919273106720243, 3118742419554606448893213952219565085641530114783885448, 3639691861824109611615868219371151325876193516532385238, 4177153589333096143592641110544172714271372921994159118, 4724603550579828647867417363290600110746020044695831581, 5275396449420171352132582636709399889253979955304168419, 5822846410666903856407358889455827285728627078005840882, 6360308138175890388384131780628848674123806483467614762, 6881257580445393551106786047780434914358469885216114552, 7379371124775591305172059238337170213136080726893279757, 7848602359057008596540016416782154665623563428283236139, 8283255470194324806099490882533714107848008451249649809, 8678054390068158860140722551462671840080305099965209466, 9028206854585895857239429777126388293358507074041558341, 9329462612871975244711272836898434021709314153921131685, 9578165131960660369348447116649635731762483976045607543, 9771296403144690986270509198526077945017019370439758377, 9906515826854363768472799729039151382220774766265691548, 9982212487869772249752181952416554958750652160482129523, 10^55]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_52 : higherFactor 39 (((3803 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((42464906511134575 : ℚ) * (10 : ℚ) ^ 53)) : ℚ) : ℝ)) := by
  exact cert_row 39 3803 (10^12) (10^(27+39)) (Nat.fast_choose (2*39) 39) (1/10^22) (((42464906511134575 : ℚ) * (10 : ℚ) ^ 53)) ([0, 926308466783546997263848574089779083995129975167894119391041017, 4874231572657008180112441376460897645153089479904101870585290208, 11950645333264473077574840055240752854626293659949148611198130684, 22112393837673861444554051404458898499114104680561932084720747701, 35295425756630885151091517821132719077948595246148236555863558629, 51416440353503556075854454569593174467153961012188498750874285608, 70373531000046923043101280436978814732457777340088969736922879734, 92046851284928447823383660795185086136092969739538071320477828135, 116299378534468250083863797885828527263582943270494669126174416972, 142977782052732660433066481924084605167827359053150892401162276116, 171913393283994544632787032511871907559946194211514784729097226611, 202923272521361005653554962690446965917204227660936732314586764422, 235811365669781263051828182095888747329641173257287612007354685820, 270369743845431975668376683445213818530625423151991381061955030576, 306379918014219272073059017181518651993711913641586692059926247402, 343614220375907038732001544107185630199047195011230324867591187679, 381837243769082116331996836333674775967140387602971202034825339935, 420807330001081100038649469319300307766586881567428429766823620140, 460278097695622261209041458403679676557498417446629033372385304163, 500000000000000000000000000000000000000000000000000000000000000000, 539721902304377738790958541596320323442501582553370966627614695837, 579192669998918899961350530680699692233413118432571570233176379860, 618162756230917883668003163666325224032859612397028797965174660065, 656385779624092961267998455892814369800952804988769675132408812321, 693620081985780727926940982818481348006288086358413307940073752598, 729630256154568024331623316554786181469374576848008618938044969424, 764188634330218736948171817904111252670358826742712387992645314180, 797076727478638994346445037309553034082795772339063267685413235578, 828086606716005455367212967488128092440053805788485215270902773389, 857022217947267339566933518075915394832172640946849107598837723884, 883700621465531749916136202114171472736417056729505330873825583028, 907953148715071552176616339204814913863907030260461928679522171865, 929626468999953076956898719563021185267542222659911030263077120266, 948583559646496443924145545430406825532846038987811501249125714392, 964704574243369114848908482178867280922051404753851763444136441371, 977887606162326138555445948595541101500885895319438067915279252299, 988049354666735526922425159944759247145373706340050851388801869316, 995125768427342991819887558623539102354846910520095898129414709792, 999073691533216453002736151425910220916004870024832105880608958983, 10^66]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_53 : higherFactor 48 (((4088 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((67709761179284917 : ℚ) * (10 : ℚ) ^ 73)) : ℚ) : ℝ)) := by
  exact cert_row 48 4088 (10^12) (10^(27+48)) (Nat.fast_choose (2*48) 48) (1/10^22) (((67709761179284917 : ℚ) * (10 : ℚ) ^ 73)) ([0, 614496373786940699729254218443179955531174861639480693529759312270578196, 3234913866824621226035624575462940821692625202664035191424080950622690897, 7937708138586571127708199986700584705380388291307635021174916007235111000, 14704203726876374769294008099669971348783044184558146985813823917338345436, 23506148419784569638519666987140828395729334088040631568026198253027064707, 34306654646722833442912809949199366140001457190524785064697567873463478891, 47060431642215163588962582164494105843868900086294577323757287264491588440, 61713989862876057047153222597451622719175733135019003626062124062663644930, 78205869187803234644455077740171975064556494131223799242543400050579472655, 96466897985278686458723478487730777013493485269792306712068529093908922998, 116420483742129830373072281238515473188678834575896313882435705667974581596, 137982934538092672662758883253167376707453593859638818635316848713324269690, 161063810183668047394074359662045470575022660486975693464479678512252676560, 185566301611743188002417533465002673987545500104919114509133502740234043011, 211387636958013648091095380729760613573001356929902235973801300286131501833, 238419512638883483160887065431245736855406189094057946209885226390292772626, 266548547624520797727535569174600745381593947870741527909065402432602803279, 295656759004641635041887252092683356770038578502555967614424508337189730758, 325622056853919630920091031364796041932845175015803711983938516109359202966, 356318756322272211632056769341601156074220847099480110545749983915500077866, 387618104802655469387567279912653861280719097979172596917628679477409029051, 419388821965554140971781304608251152612812810129052441148378681221741828950, 451497650395268650534973022073187739923631885349531506784709617027597981869, 483809914518565318983338878423932778977018598819240953787498389991311090398, 516190085481434681016661121576067221022981401180759046212501610008688909602, 548502349604731349465026977926812260076368114650468493215290382972402018131, 580611178034445859028218695391748847387187189870947558851621318778258171050, 612381895197344530612432720087346138719280902020827403082371320522590970949, 643681243677727788367943230658398843925779152900519889454250016084499922134, 674377943146080369079908968635203958067154824984196288016061483890640797034, 704343240995358364958112747907316643229961421497444032385575491662810269242, 733451452375479202272464430825399254618406052129258472090934597567397196721, 761580487361116516839112934568754263144593810905942053790114773609707227374, 788612363041986351908904619270239386426998643070097764026198699713868498167, 814433698388256811997582466534997326012454499895080885490866497259765956989, 838936189816331952605925640337954529424977339513024306535520321487747323440, 862017065461907327337241116746832623292546406140361181364683151286675730310, 883579516257870169626927718761484526811321165424103686117564294332025418404, 903533102014721313541276521512269222986506514730207693287931470906091077002, 921794130812196765355544922259828024935443505868776200757456599949420527345, 938286010137123942952846777402548377280824266864980996373937875937336355070, 952939568357784836411037417835505894156131099913705422676242712735508411560, 965693345353277166557087190050800633859998542809475214935302432126536521109, 976493851580215430361480333012859171604270665911959368431973801746972935293, 985295796273123625230705991900330028651216955815441853014186176082661654564, 992062291861413428872291800013299415294619611708692364978825083992764889000, 996765086133175378773964375424537059178307374797335964808575919049377309103, 999385503626213059300270745781556820044468825138360519306470240687729421804, 10^75]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_54 : higherFactor 54 (((4311 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((51558825223724400 : ℚ) * (10 : ℚ) ^ 87)) : ℚ) : ℝ)) := by
  exact cert_row 54 4311 (10^12) (10^(27+54)) (Nat.fast_choose (2*54) 54) (1/10^22) (((51558825223724400 : ℚ) * (10 : ℚ) ^ 87)) ([0, 486666566329508074464446508020753400978607101519834159174892622954681297104083, 2562441490830557540555002025648670257936620556500085691921659074927600276127346, 6289681301328220723927139798226869232981854580380706124429480916434562929405118, 11656835571048381399994964005846571266097013379998293987813985338421095107863807, 18646177107038208371503036547305028231540912648981214818726772621370865437396881, 27234512417502073118081488546909793718281705749506796618891270548933671804507538, 37393320066674256871861969760104306572207903216582877965964495534615149508529771, 49088856857649209621266384305786017818035797605540762859981981743321963188733057, 62282272967215530291045332138694588756726257596491913979816544589864532160101339, 76929742014613525287056244563578749801683809892929171302399325800621005461791650, 92982607043216082265180847962400527586204908383193012253122345599914329854886538, 110387542326872989232025692579733672125555452585474870445816002213362983065151708, 129086730595407841857116865623210999530135427508592198479630986009470661188446935, 149018055140413540307214511515164699365594444755160280460532810911568358316303139, 170115306184008437653855088571889762605520875702512475666277136130920308496727763, 192308400834436314635031089919135849702013652935250688904745175030113728108420919, 215523615902395285134187582911423028613079281412894190664713657020221440884802413, 239683832807033463336491430625117940560316572374560389773476861250318909674992802, 264708793759308858158393931836128698784276680092789978042135986962307520531794890, 290515368372397735981948651268744997399604908287476208634505421221495364449483630, 317017829813904409007833945917256296938981305148179200191717934056870277666045304, 344128139582765885558724804923938114303525751444908991490413410761996541077356807, 371756239965001349961294392773495848636539063454612923756028738412000481249313089, 399810353196893215110698768585350984772928406954224540623216620557770301620547012, 428197286341871923026455118550605419352647491869966129382737369941178246681309587, 456822740868375892357278411115625181815299231256468206025985003876063046379922186, 485591625900329111171882076249886473505272728911046075814252380493517381729629732, 514408374099670888828117923750113526494727271088953924185747619506482618270370268, 543177259131624107642721588884374818184700768743531793974014996123936953620077814, 571802713658128076973544881449394580647352508130033870617262630058821753318690413, 600189646803106784889301231414649015227071593045775459376783379442229698379452988, 628243760034998650038705607226504151363460936545387076243971261587999518750686911, 655871860417234114441275195076061885696474248555091008509586589238003458922643193, 682982170186095590992166054082743703061018694851820799808282065943129722333954696, 709484631627602264018051348731255002600395091712523791365494578778504635550516370, 735291206240691141841606068163871301215723319907210021957864013037692479468205110, 760316167192966536663508569374882059439683427625439610226523138749681090325007198, 784476384097604714865812417088576971386920718587105809335286342979778559115197587, 807691599165563685364968910080864150297986347064749311095254824969886271891579081, 829884693815991562346144911428110237394479124297487524333722863869079691503272237, 850981944859586459692785488484835300634405555244839719539467189088431641683696861, 870913269404592158142883134376789000469864572491407801520369013990529338811553065, 889612457673127010767974307420266327874444547414525129554183997786637016934848292, 907017392956783917734819152037599472413795091616806987746877654400085670145113462, 923070257985386474712943755436421250198316190107070828697600674199378994538208350, 937717727032784469708954667861305411243273742403508086020183455410135467839898661, 950911143142350790378733615694213982181964202394459237140018018256678036811266943, 962606679933325743128138030239895693427792096783417122034035504465384850491470229, 972765487582497926881918511453090206281718294250493203381108729451066328195492462, 981353822892961791628496963452694971768459087351018785181273227378629134562603119, 988343164428951618600005035994153428733902986620001706012186014661578904892136193, 993710318698671779276072860201773130767018145419619293875570519083565437070594882, 997437558509169442459444997974351329742063379443499914308078340925072399723872654, 999513333433670491925535553491979246599021392898480165840825107377045318702895917, 10^81]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_55 : higherFactor 56 (((4386 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((25406220827315102 : ℚ) * (10 : ℚ) ^ 92)) : ℚ) : ℝ)) := by
  exact cert_row 56 4386 (10^12) (10^(27+56)) (Nat.fast_choose (2*56) 56) (1/10^22) (((25406220827315102 : ℚ) * (10 : ℚ) ^ 92)) ([0, 45282809926720782342308745454786891199051077012181511392137076272202363397160742, 238438695946512639184561995052952722573077238300481273307288363726641548525402724, 585314222991924445503741823825689161772942838769191752128450438281703619004178075, 1084914542987180831150472423090593438649305112488578807976181517890318187695627940, 1735704904725490818690251197245215089122439067116828594433367372878063910521128383, 2535676021901868217663119860253596655521823870592773892656492286193197044983146339, 3482355987625184972636363835419957348659284700155248662969915118298857748929916272, 4572818978967225457694635502137911023389446559520654213407692615878848159503680387, 5803694583608622960549385709535663624700929488395537404623974672292544685168609103, 7171178311862568229850430661656469796316291264506785966882415158941635984269058578, 8671043392855917416393651277157483832847891201806995680139639756908982437960753680, 10298653855306675098499584575699976117139834915837897725611536072057407115824911986, 12048978864743554889879335277705306631758137536317526533485791670662209098423413732, 13916608277490595823870310647622327132797574035713087282222735898052553780210408733, 15895769365276477224921926101508183344744531626939490289363957180376829705082752689, 17980344659649655286603070196859346053809671352609708459150145648673511608576299921, 20163890861466833994793239143079580838974956537902781763337057343514253568730181934, 22439658757223269062281824271184169873716871082375487830588380515268264965897128548, 24800614080780914290238779939068093114534702532299124877936216299423843749769597404, 27239459256077021052558420933769522004638654724804606009901842149154058819285134196, 29748655953645436094056651869853855267231430881585463712849697345381979131762163389, 32320448391252273951514633648338379718266060280941401176579009221086764850738288685, 34946887306638966547345288343738282803746407693780826465158221695375877774153156038, 37619854528283139801351672251473651356016837842861649695490488386011297526185888224, 40331088068236237087990763849365791909191630361809937048192086375179975996406824069, 43072207659481187899355670978075470232425474576873572425831577060530335396400078893, 45834740658878231277985632227966877590800629290548472705445571289981003615647034635, 48610148235636228145296940161253973905581169842661275611937542206666393531703468439, 51389851764363771854703059838746026094418830157338724388062457793333606468296531561, 54165259341121768722014367772033122409199370709451527294554428710018996384352965365, 56927792340518812100644329021924529767574525423126427574168422939469664603599921107, 59668911931763762912009236150634208090808369638190062951807913624820024003593175931, 62380145471716860198648327748526348643983162157138350304509511613988702473814111776, 65053112693361033452654711656261717196253592306219173534841778304624122225846843962, 67679551608747726048485366351661620281733939719058598823420990778913235149261711315, 70251344046354563905943348130146144732768569118414536287150302654618020868237836611, 72760540743922978947441579066230477995361345275195393990098157850845941180714865804, 75199385919219085709761220060931906885465297467700875122063783700576156250230402596, 77560341242776730937718175728815830126283128917624512169411619484731735034102871452, 79836109138533166005206760856920419161025043462097218236662942656485746431269818066, 82019655340350344713396929803140653946190328647390291540849854351326488391423700079, 84104230634723522775078073898491816655255468373060509710636042819623170294917247311, 86083391722509404176129689352377672867202425964286912717777264101947446219789591267, 87951021135256445110120664722294693368241862463682473466514208329337790901576586268, 89701346144693324901500415424300023882860165084162102274388463927942592884175088014, 91328956607144082583606348722842516167152108798193004319860360243091017562039246320, 92828821688137431770149569338343530203683708735493214033117584841058364015730941422, 94196305416391377039450614290464336375299070511604462595376025327707455314831390897, 95427181021032774542305364497862088976610553440479345786592307384121151840496319613, 96517644012374815027363636164580042651340715299844751337030084881701142251070083728, 97464323978098131782336880139746403344478176129407226107343507713806802955016853661, 98264295095274509181309748802754784910877560932883171405566632627121936089478871617, 98915085457012819168849527576909406561350694887511421192023818482109681812304372060, 99414685777008075554496258176174310838227057161230808247871549561718296380995821925, 99761561304053487360815438004947047277426922761699518726692711636273358451474597276, 99954717190073279217657691254545213108800948922987818488607862923727797636602839258, 10^83]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_56 : higherFactor 59 (((4508 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((31712366314170182 : ℚ) * (10 : ℚ) ^ 99)) : ℚ) : ℝ)) := by
  exact cert_row 59 4508 (10^12) (10^(27+59)) (Nat.fast_choose (2*59) 59) (1/10^22) (((31712366314170182 : ℚ) * (10 : ℚ) ^ 99)) ([0, 40832304535265812178799024766090751288701483498864572446384936417240488461281402346, 215017980837701765639908828327584616907211154570438649600790000705257610552761155604, 527881743313453410890803248864710326337235998835032871527995431839058967138651582361, 978621302164215577519600929836611226872107443014849470207723363201388187226065641398, 1565988915910923432318333016371897116755527833509075718284385408486304207151449852314, 2288349531152447206838344390717503146304593086272643718438422167491817233349799910689, 3143690482327307029743076447835505754469893676442647003665388786057389636138365709002, 4129628060592235932372925739237708656342825499809800326080315942853014029771493763863, 5243414412826395731785158526877036248523143029500036171623031978650585784181118303074, 6481945285355886951828688344792739935790652630190617114244144789964671638398999430518, 7841768709156389926482452301388168076488701959138390371135054238096419534951659661353, 9319094635589421428245511308939977629464796745517627314828804160845649252733120289592, 10909805506881954718366059361625868598516652152480278466504487088201297734963307079097, 12609467736067988405537121049339380603955253300724275449352762734078075716572155894677, 14413344066140113420204213901704532304461877359884388297704173164322657476795684877128, 16316406774753138648798639362237315779246786244222705677120903431543711976868890979847, 18313351688057495124370953491249604372405081178051886854998648098540970026790972961835, 20398612964798492776791192012173283009787591515965316204172333505994710833998981164600, 22566378609580180781387184980649707127966334083799534917768438294674787880724617801266, 24810606672114101061595635977134555392450967555106207056801053801365157182678800993645, 27125042087336665488689236978251924591178711204383289104870665142257778719313078677287, 29503234109479051663858815312206043949263926866088329139294789204166173514805345345356, 31938554291510259500384377383297552102329301991258029789201472382203786727631188479708, 34424214959849314984081992544712512493717038119850982903671748302426203373883210978187, 36953288132859414419469186629286080999822775828343481917799277246579119988509614180117, 39518724830398172753831660468425445183397476284275341268442848042028236428579247080263, 42113374720607101594239107186422284793791268789864840581552384890633024153735371343446, 44730006049182792808154280611906535647303729453158885414826901409646277960355078568546, 47361325795584499802415983569833073108764961524541094734298878699757688744296302666576, 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 52638674204415500197584016430166926891235038475458905265701121300242311255703697333424, 55269993950817207191845719388093464352696270546841114585173098590353722039644921431454, 57886625279392898405760892813577715206208731210135159418447615109366975846264628656554, 60481275169601827246168339531574554816602523715724658731557151957971763571420752919737, 63046711867140585580530813370713919000177224171656518082200722753420880011490385819883, 65575785040150685015918007455287487506282961880149017096328251697573796626116789021813, 68061445708489740499615622616702447897670698008741970210798527617796213272368811520292, 70496765890520948336141184687793956050736073133911670860705210795833826485194654654644, 72874957912663334511310763021748075408821288795616710895129334857742221280686921322713, 75189393327885898938404364022865444607549032444893792943198946198634842817321199006355, 77433621390419819218612815019350292872033665916200465082231561705325212119275382198734, 79601387035201507223208807987826716990212408484034683795827666494005289166001018835400, 81686648311942504875629046508750395627594918821948113145001351901459029973209027038165, 83683593225246861351201360637762684220753213755777294322879096568456288023131109020153, 85586655933859886579795786098295467695538122640115611702295826835677342523204315122872, 87390532263932011594462878950660619396044746699275724550647237265921924283427844105323, 89090194493118045281633940638374131401483347847519721533495512911798702265036692920903, 90680905364410578571754488691060022370535203254482372685171195839154350747266879710408, 92158231290843610073517547698611831923511298040861609628864945761903580465048340338647, 93518054714644113048171311655207260064209347369809382885755855210035328361601000569482, 94756585587173604268214841473122963751476856970499963828376968021349414215818881696926, 95870371939407764067627074260762291343657174500190199673919684057146985970228506236137, 96856309517672692970256923552164494245530106323557352996334611213942610363861634290998, 97711650468847552793161655609282496853695406913727356281561577832508182766650200089311, 98434011084089076567681666983628102883244472166490924281715614591513695792848550147686, 99021378697835784422480399070163388773127892556985150529792276636798611812773934358602, 99472118256686546589109196751135289673662764001164967128472004568160941032861348417639, 99784982019162298234360091171672415383092788845429561350399209999294742389447238844396, 99959167695464734187821200975233909248711298516501135427553615063582759511538718597654, 10^86]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 20000000 in
private theorem rowCert_57 : higherFactor 59 (((4506 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ) ≤ ((((((31712366312267440 : ℚ) * (10 : ℚ) ^ 99)) : ℚ) : ℝ)) := by
  exact cert_row 59 4506 (10^12) (10^(27+59)) (Nat.fast_choose (2*59) 59) (1/10^22) (((31712366312267440 : ℚ) * (10 : ℚ) ^ 99)) ([0, 40832304535265812178799024766090751288701483498864572446384936417240488461281402346, 215017980837701765639908828327584616907211154570438649600790000705257610552761155604, 527881743313453410890803248864710326337235998835032871527995431839058967138651582361, 978621302164215577519600929836611226872107443014849470207723363201388187226065641398, 1565988915910923432318333016371897116755527833509075718284385408486304207151449852314, 2288349531152447206838344390717503146304593086272643718438422167491817233349799910689, 3143690482327307029743076447835505754469893676442647003665388786057389636138365709002, 4129628060592235932372925739237708656342825499809800326080315942853014029771493763863, 5243414412826395731785158526877036248523143029500036171623031978650585784181118303074, 6481945285355886951828688344792739935790652630190617114244144789964671638398999430518, 7841768709156389926482452301388168076488701959138390371135054238096419534951659661353, 9319094635589421428245511308939977629464796745517627314828804160845649252733120289592, 10909805506881954718366059361625868598516652152480278466504487088201297734963307079097, 12609467736067988405537121049339380603955253300724275449352762734078075716572155894677, 14413344066140113420204213901704532304461877359884388297704173164322657476795684877128, 16316406774753138648798639362237315779246786244222705677120903431543711976868890979847, 18313351688057495124370953491249604372405081178051886854998648098540970026790972961835, 20398612964798492776791192012173283009787591515965316204172333505994710833998981164600, 22566378609580180781387184980649707127966334083799534917768438294674787880724617801266, 24810606672114101061595635977134555392450967555106207056801053801365157182678800993645, 27125042087336665488689236978251924591178711204383289104870665142257778719313078677287, 29503234109479051663858815312206043949263926866088329139294789204166173514805345345356, 31938554291510259500384377383297552102329301991258029789201472382203786727631188479708, 34424214959849314984081992544712512493717038119850982903671748302426203373883210978187, 36953288132859414419469186629286080999822775828343481917799277246579119988509614180117, 39518724830398172753831660468425445183397476284275341268442848042028236428579247080263, 42113374720607101594239107186422284793791268789864840581552384890633024153735371343446, 44730006049182792808154280611906535647303729453158885414826901409646277960355078568546, 47361325795584499802415983569833073108764961524541094734298878699757688744296302666576, 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 52638674204415500197584016430166926891235038475458905265701121300242311255703697333424, 55269993950817207191845719388093464352696270546841114585173098590353722039644921431454, 57886625279392898405760892813577715206208731210135159418447615109366975846264628656554, 60481275169601827246168339531574554816602523715724658731557151957971763571420752919737, 63046711867140585580530813370713919000177224171656518082200722753420880011490385819883, 65575785040150685015918007455287487506282961880149017096328251697573796626116789021813, 68061445708489740499615622616702447897670698008741970210798527617796213272368811520292, 70496765890520948336141184687793956050736073133911670860705210795833826485194654654644, 72874957912663334511310763021748075408821288795616710895129334857742221280686921322713, 75189393327885898938404364022865444607549032444893792943198946198634842817321199006355, 77433621390419819218612815019350292872033665916200465082231561705325212119275382198734, 79601387035201507223208807987826716990212408484034683795827666494005289166001018835400, 81686648311942504875629046508750395627594918821948113145001351901459029973209027038165, 83683593225246861351201360637762684220753213755777294322879096568456288023131109020153, 85586655933859886579795786098295467695538122640115611702295826835677342523204315122872, 87390532263932011594462878950660619396044746699275724550647237265921924283427844105323, 89090194493118045281633940638374131401483347847519721533495512911798702265036692920903, 90680905364410578571754488691060022370535203254482372685171195839154350747266879710408, 92158231290843610073517547698611831923511298040861609628864945761903580465048340338647, 93518054714644113048171311655207260064209347369809382885755855210035328361601000569482, 94756585587173604268214841473122963751476856970499963828376968021349414215818881696926, 95870371939407764067627074260762291343657174500190199673919684057146985970228506236137, 96856309517672692970256923552164494245530106323557352996334611213942610363861634290998, 97711650468847552793161655609282496853695406913727356281561577832508182766650200089311, 98434011084089076567681666983628102883244472166490924281715614591513695792848550147686, 99021378697835784422480399070163388773127892556985150529792276636798611812773934358602, 99472118256686546589109196751135289673662764001164967128472004568160941032861348417639, 99784982019162298234360091171672415383092788845429561350399209999294742389447238844396, 99959167695464734187821200975233909248711298516501135427553615063582759511538718597654, 10^86]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem log_bounds_S1k {T : ℝ} (hT0 : 272519712 ≤ T) (hTH : T ≤ 30610000000) :
    (19 : ℝ) ≤ Real.log T ∧ Real.log T ≤ 25 ∧ (3 : ℝ) ≤ Real.log (T / (2 * π)) ∧
      Real.log (Real.log T) ≤ 4 := by
  have hT : 0 < T := by linarith
  have hpi : 0 < 2 * π := by positivity
  have h19 : Real.exp 19 ≤ (272519712 : ℝ) := by
    rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 19).trans (by norm_num)
  have h25 : (30610000000 : ℝ) ≤ Real.exp 25 := by
    rw [show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact (by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 25)
  have hl1 : (19 : ℝ) ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr (h19.trans hT0)
  have hl2 : Real.log T ≤ 25 := (Real.log_le_iff_le_exp hT).mpr (hTH.trans h25)
  have hl3 : (3 : ℝ) ≤ Real.log (T / (2 * π)) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hpi]
    have he : Real.exp 3 ≤ (3 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le _
    exact (mul_le_mul he (show 2 * π ≤ 8 by linarith [Real.pi_lt_four]) hpi.le (by norm_num)).trans
      (by linarith)
  have hl4 : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hl2.trans ((by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4))
  exact ⟨hl1, hl2, hl3, hl4⟩

private theorem inv_two_pi_le_S1k : 1 / (2 * π) ≤ (0.1591549431 : ℝ) := by
  have hpi : (3.14159265358979 : ℝ) < π := by linarith [Real.pi_gt_d20]
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [div_le_iff₀ h2pi]
  nlinarith [hpi, Real.pi_lt_four]

private theorem zeroS2_le_S1k {m : ℕ} {T C : ℝ} (hm : 1 ≤ m) (hT0 : 272519712 ≤ T)
    (hTH : T ≤ 30610000000) (hC : 0 ≤ C) (hLTh : Real.log (T / (2 * π)) ≤ C) :
    Task259.zeroS2 m T ≤ (0.1591549431 + 1 / 10 ^ 9) *
      ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) + 14 / T ^ (m + 1) := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := log_bounds_S1k hT0 hTH
  have hT : 0 < T := by linarith
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hq : Task259.countQ T ≤ 1 / 10 ^ 9 := by
    unfold Task259.countQ
    have hnum : 0.137 * Real.log T + 0.443 ≤ 0.137 * 25 + 0.443 := by linarith
    have hden : T * 19 * 3 ≤ T * Real.log T * Real.log (T / (2 * π)) := by
      have h1 : T * 19 ≤ T * Real.log T := mul_le_mul_of_nonneg_left hl1 hT.le
      exact mul_le_mul h1 hl3 (by norm_num) (by positivity)
    have hdenpos : 0 < T * 19 * 3 := by positivity
    calc (0.137 * Real.log T + 0.443) / (T * Real.log T * Real.log (T / (2 * π)))
        ≤ (0.137 * 25 + 0.443) / (T * 19 * 3) :=
          div_le_div₀ (by positivity) hnum hdenpos hden
      _ ≤ 1 / 10 ^ 9 := by
          rw [div_le_div_iff₀ hdenpos (by norm_num)]
          nlinarith [hT0]
  have hR : Task259.countRemainder T ≤ 7 := by
    unfold Task259.countRemainder
    linarith
  have hQ0 : 0 ≤ Task259.countQ T := by
    unfold Task259.countQ
    apply div_nonneg
    · linarith
    · have hL1 : 0 < Real.log T := by linarith
      have hL2 : 0 < Real.log (T / (2 * π)) := by linarith
      positivity
  have hA : 1 / (2 * π) + Task259.countQ T ≤ 0.1591549431 + 1 / 10 ^ 9 :=
    add_le_add inv_two_pi_le_S1k hq
  have hB : (1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) -
      (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) /
        ((m : ℝ) ^ 2 * 30610000000 ^ m) ≤ (1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m) := by
    have hsub : 0 ≤ (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) /
        ((m : ℝ) ^ 2 * 30610000000 ^ m) := by
      apply div_nonneg
      · have hlogH : 0 ≤ Real.log (30610000000 / (2 * π)) := by
          apply Real.log_nonneg
          rw [le_div_iff₀ (by positivity)]
          linarith [Real.pi_lt_four]
        nlinarith [mul_nonneg hm0.le hlogH]
      · positivity
    have hnum : 1 + (m : ℝ) * Real.log (T / (2 * π)) ≤ 1 + (m : ℝ) * C := by
      nlinarith [mul_le_mul_of_nonneg_left hLTh hm0.le]
    have hfrac := div_le_div_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 2 * T ^ m)
    linarith [hfrac, hsub]
  have hB0 : 0 ≤ (1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m) := by
    apply div_nonneg
    · nlinarith [mul_nonneg hm0.le hC]
    · positivity
  have htail : 2 * Task259.countRemainder T / T ^ (m + 1) ≤ 14 / T ^ (m + 1) :=
    div_le_div_of_nonneg_right (by linarith [hR]) (by positivity)
  have h1 : (1 / (2 * π) + Task259.countQ T) *
      ((1 + (m : ℝ) * Real.log (T / (2 * π))) / ((m : ℝ) ^ 2 * T ^ m) -
        (1 + (m : ℝ) * Real.log (30610000000 / (2 * π))) /
          ((m : ℝ) ^ 2 * 30610000000 ^ m)) ≤
      (0.1591549431 + 1 / 10 ^ 9) * ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) := by
    calc _ ≤ (1 / (2 * π) + Task259.countQ T) * ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA hB0
  unfold Task259.zeroS2
  linarith

private theorem b2_generic_S1k {m : ℕ} {δ u T X Fcap C Xcap B : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hu : 0 < u) (hX : 0 ≤ X)
    (hT0 : 272519712 ≤ T) (hTH : T ≤ 30610000000)
    (hF : higherFactor m δ ≤ Fcap)
    (hlogP : Real.log ((T + 1) / (2 * π)) ≤ C)
    (hXcap : X ^ (-(1 / 2) : ℝ) ≤ Xcap)
    (hfin : 2 * Fcap / ((u / 2) * δ ^ m) *
      ((0.1591549431 + 1 / 10 ^ 9) * ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) +
        14 / T ^ (m + 1)) * Xcap ≤ B) :
    2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) *
      Task259.zeroS2 m T * X ^ (-(1 / 2) : ℝ) ≤ B := by
  have hT : 0 < T := by linarith
  have hLTh : Real.log (T / (2 * π)) ≤ C :=
    (Real.log_le_log (by positivity) (by gcongr; linarith)).trans hlogP
  have hC0 : 0 ≤ C := le_trans (Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four])) hLTh
  have hS2 := zeroS2_le_S1k hm hT0 hTH hC0 hLTh
  have hF0 : 0 ≤ Fcap := le_trans (higherFactor_nonneg_S10 m hδ.le) hF
  have hG : 2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) ≤
      2 * Fcap / ((u / 2) * δ ^ m) := by
    refine div_le_div₀ (by linarith [hF0]) (by linarith) (by positivity) ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hδ.le m)
    linarith [Real.add_one_le_exp (u / 2)]
  have hG0 : 0 ≤ 2 * Fcap / ((u / 2) * δ ^ m) :=
    div_nonneg (by linarith [hF0]) (by positivity)
  have hS0 : 0 ≤ (0.1591549431 + 1 / 10 ^ 9) *
      ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) + 14 / T ^ (m + 1) := by
    have hh : 0 ≤ (1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m) :=
      div_nonneg (by nlinarith [mul_nonneg (show (0:ℝ) ≤ m by positivity) hC0]) (by positivity)
    exact add_nonneg (mul_nonneg (by norm_num) hh) (div_nonneg (by norm_num) (by positivity))
  have hprod : 2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) *
      Task259.zeroS2 m T ≤ 2 * Fcap / ((u / 2) * δ ^ m) *
      ((0.1591549431 + 1 / 10 ^ 9) * ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) +
        14 / T ^ (m + 1)) := by
    rcases le_or_gt 0 (Task259.zeroS2 m T) with hz | hz
    · exact mul_le_mul hG hS2 hz hG0
    · have hfac : 0 ≤ 2 * higherFactor m δ / ((Real.exp (u / 2) - 1) * δ ^ m) :=
        div_nonneg (by linarith [higherFactor_nonneg_S10 m hδ.le])
          (mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))) (pow_pos hδ m)).le
      exact (mul_nonpos_of_nonneg_of_nonpos hfac hz.le).trans (mul_nonneg hG0 hS0)
  have hX0 : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX _
  have hXcap0 : 0 ≤ Xcap := le_trans hX0 hXcap
  calc _ ≤ (2 * Fcap / ((u / 2) * δ ^ m) *
        ((0.1591549431 + 1 / 10 ^ 9) * ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) +
          14 / T ^ (m + 1))) * X ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_right hprod hX0
    _ ≤ (2 * Fcap / ((u / 2) * δ ^ m) *
        ((0.1591549431 + 1 / 10 ^ 9) * ((1 + (m : ℝ) * C) / ((m : ℝ) ^ 2 * T ^ m)) +
          14 / T ^ (m + 1))) * Xcap := mul_le_mul_of_nonneg_left hXcap (mul_nonneg hG0 hS0)
    _ ≤ B := hfin

/-- LEAF: page 9 Lemma 2.6, displays 2.56 to 2.58, Sigma2: the zeros with absolute ordinate above
the printed T1 of the row and at most H = 3.061e10 contribute at most B2 X^(-1/2) with B2 from S2
of display 2.41 and display 2.28. Rows of log index at most 57 of Table 2 on page 13.
Class HARD. -/
theorem envelope_sigma2_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  classical
  obtain ⟨hm, -, -, -, -, -, hTlo, hTHi, -⟩ := tableTwo_parameters r hr
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hTLo : (1132491 : ℝ) ≤ r.height := by exact_mod_cast hTlo.le
  have hTHi' : (r.height : ℝ) ≤ 30610000000 := by exact_mod_cast hTHi.le
  have hX0 : 0 ≤ rowEndpointX r := by
    have hth : 0 < r.threshold := by
      unfold PrintedRow.threshold
      split_ifs
      · norm_num [evenBase]
      · positivity
    unfold rowEndpointX
    positivity
  have hRH : Task259.VerifiedHeight 30610000000 := Task259.published_verified_height
  have hCount : Task259.RosserCountBound := Task259.published_zero_count
  have hmain := sigma2_smoothing_sum_le_lowEnv hm hδ hu hX0 hTLo hTHi' hRH hCount s
  have hXbound := endpoint_inverse_sqrt_le_lowEnv hr
  have hfil : s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) =
      s.filter (fun ρ => (r.height : ℝ) < |ρ.1.im| ∧ |ρ.1.im| ≤ 30610000000) :=
    Finset.filter_congr (fun ρ _ => by rw [not_le])
  rw [hfil]
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hlog : Real.log ((((272519712 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (17 + 146336113/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((272519712 : ℕ) : ℝ) + 1)) (by norm_num) (k := 17) (f := 0.58534445200000000000) (c := (17 + 146336113/250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 5) (δ := (((35800 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((35800 : ℚ) / (10^12 : ℚ) / (5 : ℚ) : ℚ) : ℝ)) (T := ((272519712 : ℕ) : ℝ)) (X := rowEndpointX ⟨0, 5, 35800, 272519712, 92, 2129, 36082898⟩) (Fcap := (((((862354157817 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) (C := (17 + 146336113/250000000 : ℝ)) (B := (0.154281 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_0 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((291316980 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (17 + 163011363/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((291316980 : ℕ) : ℝ) + 1)) (by norm_num) (k := 17) (f := 0.65204545200000000000) (c := (17 + 163011363/250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 5) (δ := (((33490 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((33490 : ℚ) / (10^12 : ℚ) / (5 : ℚ) : ℚ) : ℝ)) (T := ((291316980 : ℕ) : ℝ)) (X := rowEndpointX ⟨43, 5, 33490, 291316980, 92, 2147, 38753947⟩) (Fcap := (((((862354151841 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) (C := (17 + 163011363/250000000 : ℝ)) (B := (0.152266 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_43 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((488509984 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (18 + 42248353/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((488509984 : ℕ) : ℝ) + 1)) (by norm_num) (k := 18) (f := 0.16899341200000000000) (c := (18 + 42248353/250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 6) (δ := (((23300 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((23300 : ℚ) / (10^12 : ℚ) / (6 : ℚ) : ℚ) : ℝ)) (T := ((488509984 : ℕ) : ℝ)) (X := rowEndpointX ⟨44, 6, 23300, 488509984, 92, 2324, 61162616⟩) (Fcap := (((((20626440897507 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) (C := (18 + 42248353/250000000 : ℝ)) (B := (0.132554 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_44 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((797398875 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (18 + 329494261/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((797398875 : ℕ) : ℝ) + 1)) (by norm_num) (k := 18) (f := 0.65898852200000000000) (c := (18 + 329494261/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 7) (δ := (((16280 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((16280 : ℚ) / (10^12 : ℚ) / (7 : ℚ) : ℚ) : ℝ)) (T := ((797398875 : ℕ) : ℝ)) (X := rowEndpointX ⟨45, 7, 16280, 797398875, 92, 2494, 95381241⟩) (Fcap := (((((576118881223261 : ℚ) / (10 : ℚ) ^ 7)) : ℚ) : ℝ)) (C := (18 + 329494261/500000000 : ℝ)) (B := (0.115346 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_45 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((1284120197 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (19 + 2116603/15625000 : ℝ) :=
      log_ratio_le_S1k (T := (((1284120197 : ℕ) : ℝ) + 1)) (by norm_num) (k := 19) (f := 0.13546259200000000000) (c := (19 + 2116603/15625000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 8) (δ := (((11340 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((11340 : ℚ) / (10^12 : ℚ) / (8 : ℚ) : ℚ) : ℝ)) (T := ((1284120197 : ℕ) : ℝ)) (X := rowEndpointX ⟨46, 8, 11340, 1284120197, 92, 2651, 148306019⟩) (Fcap := (((((18401303679381 : ℚ) / (10 : ℚ) ^ 4)) : ℚ) : ℝ)) (C := (19 + 2116603/15625000 : ℝ)) (B := (0.100986 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_46 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((1996029891 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (19 + 144137233/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((1996029891 : ℕ) : ℝ) + 1)) (by norm_num) (k := 19) (f := 0.57654893200000000000) (c := (19 + 144137233/250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 9) (δ := (((8080 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((8080 : ℚ) / (10^12 : ℚ) / (9 : ℚ) : ℚ) : ℝ)) (T := ((1996029891 : ℕ) : ℝ)) (X := rowEndpointX ⟨47, 9, 8080, 1996029891, 92, 2836, 227619375⟩) (Fcap := (((((661472057439286 : ℚ) / (10 : ℚ) ^ 4)) : ℚ) : ℝ)) (C := (19 + 144137233/250000000 : ℝ)) (B := (0.086507 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_47 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((3204848430 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (20 + 12513393/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((3204848430 : ℕ) : ℝ) + 1)) (by norm_num) (k := 20) (f := 0.050053572000000000000) (c := (20 + 12513393/250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 11) (δ := (((6000 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((6000 : ℚ) / (10^12 : ℚ) / (11 : ℚ) : ℚ) : ℝ)) (T := ((3204848430 : ℕ) : ℝ)) (X := rowEndpointX ⟨48, 11, 6000, 3204848430, 93, 3050, 346582570⟩) (Fcap := ((((116166861825001 : ℚ)) : ℚ) : ℝ)) (C := (20 + 12513393/250000000 : ℝ)) (B := (0.070515 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_48 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((5415123831 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (20 + 287292261/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((5415123831 : ℕ) : ℝ) + 1)) (by norm_num) (k := 20) (f := 0.57458452200000000000) (c := (20 + 287292261/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 15) (δ := (((4682 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((4682 : ℚ) / (10^12 : ℚ) / (15 : ℚ) : ℚ) : ℝ)) (T := ((5415123831 : ℕ) : ℝ)) (X := rowEndpointX ⟨49, 15, 4682, 5415123831, 93, 3275, 518958776⟩) (Fcap := (((((9716627845082823 : ℚ) * (10 : ℚ) ^ 5)) : ℚ) : ℝ)) (C := (20 + 287292261/500000000 : ℝ)) (B := (0.054312 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_49 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((8466793105 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 1346287/62500000 : ℝ) :=
      log_ratio_le_S1k (T := (((8466793105 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.021540592000000000000) (c := (21 + 1346287/62500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 20) (δ := (((3889 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((3889 : ℚ) / (10^12 : ℚ) / (20 : ℚ) : ℚ) : ℝ)) (T := ((8466793105 : ℕ) : ℝ)) (X := rowEndpointX ⟨50, 20, 3889, 8466793105, 93, 3543, 753575355⟩) (Fcap := (((((18477138264631862 : ℚ) * (10 : ℚ) ^ 14)) : ℚ) : ℝ)) (C := (21 + 1346287/62500000 : ℝ)) (B := (0.039435 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_50 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((12399463961 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 201521011/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((12399463961 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.40304202200000000000) (c := (21 + 201521011/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 28) (δ := (((3625 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((3625 : ℚ) / (10^12 : ℚ) / (28 : ℚ) : ℚ) : ℝ)) (T := ((12399463961 : ℕ) : ℝ)) (X := rowEndpointX ⟨51, 28, 3625, 12399463961, 93, 3849, 1037917449⟩) (Fcap := (((((15150560372225919 : ℚ) * (10 : ℚ) ^ 30)) : ℚ) : ℝ)) (C := (21 + 201521011/500000000 : ℝ)) (B := (0.025456 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_51 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((16139006408 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 333313941/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((16139006408 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.66662788200000000000) (c := (21 + 333313941/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 39) (δ := (((3803 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((3803 : ℚ) / (10^12 : ℚ) / (39 : ℚ) : ℚ) : ℝ)) (T := ((16139006408 : ℕ) : ℝ)) (X := rowEndpointX ⟨52, 39, 3803, 16139006408, 93, 4127, 1313524036⟩) (Fcap := (((((42464906511134575 : ℚ) * (10 : ℚ) ^ 53)) : ℚ) : ℝ)) (C := (21 + 333313941/500000000 : ℝ)) (B := (0.014599 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_52 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((18290358817 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 395881431/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((18290358817 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.79176286200000000000) (c := (21 + 395881431/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 48) (δ := (((4088 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((4088 : ℚ) / (10^12 : ℚ) / (48 : ℚ) : ℚ) : ℝ)) (T := ((18290358817 : ℕ) : ℝ)) (X := rowEndpointX ⟨53, 48, 4088, 18290358817, 93, 4301, 1524171138⟩) (Fcap := (((((67709761179284917 : ℚ) * (10 : ℚ) ^ 73)) : ℚ) : ℝ)) (C := (21 + 395881431/500000000 : ℝ)) (B := (0.008199 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_53 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((19412056863 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 425641571/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((19412056863 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.85128314200000000000) (c := (21 + 425641571/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 54) (δ := (((4311 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((4311 : ℚ) / (10^12 : ℚ) / (54 : ℚ) : ℚ) : ℝ)) (T := ((19412056863 : ℕ) : ℝ)) (X := rowEndpointX ⟨54, 54, 4311, 19412056863, 93, 4398, 1670398039⟩) (Fcap := (((((51558825223724400 : ℚ) * (10 : ℚ) ^ 87)) : ℚ) : ℝ)) (C := (21 + 425641571/500000000 : ℝ)) (B := (0.004704 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_54 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((19757119193 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 54306417/62500000 : ℝ) :=
      log_ratio_le_S1k (T := (((19757119193 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.86890267200000000000) (c := (21 + 54306417/62500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 56) (δ := (((4386 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((4386 : ℚ) / (10^12 : ℚ) / (56 : ℚ) : ℚ) : ℝ)) (T := ((19757119193 : ℕ) : ℝ)) (X := rowEndpointX ⟨55, 56, 4386, 19757119193, 93, 4445, 1770251249⟩) (Fcap := (((((25406220827315102 : ℚ) * (10 : ℚ) ^ 92)) : ℚ) : ℝ)) (C := (21 + 54306417/62500000 : ℝ)) (B := (0.002803 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_55 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((20210075547 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 222892513/250000000 : ℝ) :=
      log_ratio_le_S1k (T := (((20210075547 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.89157005200000000000) (c := (21 + 222892513/250000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 59) (δ := (((4508 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((4508 : ℚ) / (10^12 : ℚ) / (59 : ℚ) : ℚ) : ℝ)) (T := ((20210075547 : ℕ) : ℝ)) (X := rowEndpointX ⟨56, 59, 4508, 20210075547, 93, 4481, 1838818070⟩) (Fcap := (((((31712366314170182 : ℚ) * (10 : ℚ) ^ 99)) : ℚ) : ℝ)) (C := (21 + 222892513/250000000 : ℝ)) (B := (0.001652 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_56 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · have hlog : Real.log ((((20219045843 : ℕ) : ℝ) + 1) / (2 * π)) ≤ (21 + 446006901/500000000 : ℝ) :=
      log_ratio_le_S1k (T := (((20219045843 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21) (f := 0.89201380200000000000) (c := (21 + 446006901/500000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hb := b2_generic_S1k (m := 59) (δ := (((4506 : ℚ) / (10^12 : ℚ) : ℚ) : ℝ)) (u := (((4506 : ℚ) / (10^12 : ℚ) / (59 : ℚ) : ℚ) : ℝ)) (T := ((20219045843 : ℕ) : ℝ)) (X := rowEndpointX ⟨57, 59, 4506, 20219045843, 93, 4496, 1886389443⟩) (Fcap := (((((31712366312267440 : ℚ) * (10 : ℚ) ^ 99)) : ℚ) : ℝ)) (C := (21 + 446006901/500000000 : ℝ)) (B := (0.001003 : ℝ))
      (by norm_num) (by simpa [PrintedRow.deltaQ] using hδ) (by simpa [PrintedRow.uQ, PrintedRow.deltaQ] using hu) hX0 (by norm_num) (by norm_num) rowCert_57 hlog hXbound (by norm_num [PrintedRow.deltaQ, PrintedRow.uQ])
    simpa [envelopeB2BudgetS1k] using hmain.trans hb
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow
  · norm_num at hlow

/-- The three budgets add up to at most the envelope budget on every row. -/
theorem envelope_pieces_sum_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57) :
    envelopeB0BudgetS1k r.logIndex + envelopeB1BudgetS1k r.logIndex +
      envelopeB2BudgetS1k r.logIndex ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  all_goals
    simp only [envelopeB0BudgetS1k, envelopeB1BudgetS1k, envelopeB2BudgetS1k,
      lowRowEnvelopeBudgetS1k]
    norm_num

/-- Assembly: the exact statement of endpoint_low_height_envelope_low_S1k from the three pieces
of Lemma 2.6. -/
theorem endpoint_low_height_envelope_low_split_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  have hp := (tableTwo_parameters r hr)
  have hT0 : (1132491 : ℝ) ≤ r.height := by
    have : 1132491 < r.height := hp.2.2.2.2.2.2.1
    exact_mod_cast this.le
  have hT1 : (r.height : ℝ) ≤ 30610000000 := by
    have : r.height < 30610000000 := hp.2.2.2.2.2.2.2.1
    exact_mod_cast this.le
  set t := s.filter (fun ρ => |ρ.1.im| ≤ 30610000000) with ht
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ => |ρ.1.im| ≤ 1132491)]
  set w := t.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491) with hw
  rw [← Finset.sum_filter_add_sum_filter_not w (fun ρ => |ρ.1.im| ≤ (r.height : ℝ))]
  have e0 : t.filter (fun ρ => |ρ.1.im| ≤ 1132491) = s.filter (fun ρ => |ρ.1.im| ≤ 1132491) := by
    rw [ht, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by linarith, h⟩
  have e1 : w.filter (fun ρ => |ρ.1.im| ≤ (r.height : ℝ)) =
      s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ (r.height : ℝ)) := by
    rw [hw, ht, Finset.filter_filter, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, h1, h2⟩
  have e2 : w.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ)) =
      s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000) := by
    rw [hw, ht, Finset.filter_filter, Finset.filter_filter]
    apply Finset.filter_congr
    intro ρ _
    constructor
    · rintro ⟨h0, _, h2⟩
      exact ⟨h2, h0⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h' => h1 (h'.trans hT0), h1⟩
  rw [e0, e1, e2]
  have h0 := envelope_sigma0_low_S1k hr hlow s
  have h1 := envelope_sigma1_low_S1k hr hlow s
  have h2 := envelope_sigma2_low_S1k hr hlow s
  have hsum := envelope_pieces_sum_S1k hr hlow
  linarith

#print axioms envelope_pieces_sum_S1k
#print axioms endpoint_low_height_envelope_low_split_S1k

end LeanLab.KadiriLumley2014.Task92
