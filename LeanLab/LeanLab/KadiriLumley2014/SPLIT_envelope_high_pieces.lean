/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, pages 8 and 9 Lemma 2.6, displays 2.50 to 2.58,
and Table 2 on page 13. SPLIT of the HARD leaf endpoint_low_height_envelope_high_S10 of
SPLIT_table_endpoint_budget_high_env.lean into the three pieces of Lemma 2.6, ROUTE BURST S1
burst-20261127, unit S1-05 p10, the high row sibling of SPLIT_envelope_low_pieces.lean: Sigma0 over the ordinates up to T0 = 1132491, Sigma1 from T0 to
the printed T1 of the row, and Sigma2 from T1 to H = 3.061e10, bounded by B0, B1 and B2 times
X^(-1/2). The budgets are the falsifier values B0, B1, B2 at point iii of
notes/burst-20261115/scripts/actualzeros_rows/row_16.json to row_19.json, divided by sqrt X and
rounded up at the sixth decimal; their sum is below highRowEnvelopeBudgetS10 on every row.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_low_pieces

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64
open scoped ComplexConjugate

set_option maxHeartbeats 4000000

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


/-- Budget for Sigma0 of Lemma 2.6, B0 = S02 of display 2.51 times X^(-1/2) at the row endpoint,
rows 58, 59, 60 and 150 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB0HighBudgetS1k : ℕ → ℝ
  | 58 => 0.000002 | 59 => 0.000001 | 60 => 0.000001 | 150 => 0.000001
  | _ => 0

/-- Budget for Sigma1 of Lemma 2.6, B1 = S12 of display 2.54 times X^(-1/2) at the row endpoint,
rows 58, 59, 60 and 150 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB1HighBudgetS1k : ℕ → ℝ
  | 58 => 0.034692 | 59 => 0.021046 | 60 => 0.012768 | 150 => 0.000001
  | _ => 0

/-- Budget for Sigma2 of Lemma 2.6, B2 of display 2.58 times X^(-1/2) at the row endpoint,
rows 58, 59, 60 and 150 of Table 2 on page 13; data only, uncertified falsifier values. -/
noncomputable def envelopeB2HighBudgetS1k : ℕ → ℝ
  | 58 => 0.000597 | 59 => 0.000362 | 60 => 0.000220 | 150 => 0.000001
  | _ => 0

/-- LEAF: page 8 Lemma 2.6, displays 2.50 and 2.51, Sigma0: the zeros with absolute ordinate at
most T0 = 1132491, all on the critical line, contribute at most B0 X^(-1/2) with B0 = S02 from
N0 = 2001052 and the sum S0 = 11.637732363 of Theorem 3.2 part b, using display 2.25. Rows 58, 59,
60 and 150 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma0_high_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB0HighBudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · -- log index 58
    have hB : envelopeB0HighBudgetS1k 58 = 0.000002 := by norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4590 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) := hu.le
    have hu2 : ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4590 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (2050000000000 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ =
        Real.exp (58 : ℝ) / (Real.exp ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) * (1 + ((4590 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 58) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (2050000000000 : ℝ) ^ 2 ≤ rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 58) (X := rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩)
        (δ := ((4590 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ))
        (sq := (2050000000000 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 61) (δ := ((4590 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩)
      (G := 1 + ((4590 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (2050000000000 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 59
    have hB : envelopeB0HighBudgetS1k 59 = 0.000001 := by norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4589 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) := hu.le
    have hu2 : ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4589 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (4500000000000 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ =
        Real.exp (59 : ℝ) / (Real.exp ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) * (1 + ((4589 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 59) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (4500000000000 : ℝ) ^ 2 ≤ rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 59) (X := rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩)
        (δ := ((4589 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ))
        (sq := (4500000000000 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 61) (δ := ((4589 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩)
      (G := 1 + ((4589 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (4500000000000 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 60
    have hB : envelopeB0HighBudgetS1k 60 = 0.000001 := by norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4588 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) := hu.le
    have hu2 : ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4588 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (4500000000000 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ =
        Real.exp (60 : ℝ) / (Real.exp ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) * (1 + ((4588 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 60) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (4500000000000 : ℝ) ^ 2 ≤ rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 60) (X := rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩)
        (δ := ((4588 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ))
        (sq := (4500000000000 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 61) (δ := ((4588 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩)
      (G := 1 + ((4588 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (4500000000000 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · -- log index 150
    have hB : envelopeB0HighBudgetS1k 150 = 0.000001 := by norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4685 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) := by norm_num
    have hu0 : (0 : ℝ) ≤ ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) := hu.le
    have hu2 : ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hδ0 : (0 : ℝ) ≤ ((4685 / 10 ^ 12 : ℚ) : ℝ) := hδ.le
    have hsq : (0 : ℝ) < (4500000000000 : ℝ) := by norm_num
    have hXeq : rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ =
        Real.exp (150 : ℝ) / (Real.exp ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) * (1 + ((4685 / 10 ^ 12 : ℚ) : ℝ))) := by
      exact rowEndpointX_eq_exp_S1k (L := 150) (by norm_num)
    have hXpos : (0 : ℝ) < rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num
    have hsqX : (4500000000000 : ℝ) ^ 2 ≤ rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ := by
      refine sq_sq_le_rowEndpoint_S1k (L := 150) (X := rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩)
        (δ := ((4685 / 10 ^ 12 : ℚ) : ℝ)) (u := ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ))
        (sq := (4500000000000 : ℝ)) hu0 hu2 hδ0 hXeq ?_
      norm_num
    have hmain := sigma0_window_S1k (m := 64) (δ := ((4685 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ)) (X := rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩)
      (G := 1 + ((4685 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / (4500000000000 : ℝ))
      hδ hu hXpos (by positivity) (le_refl _) (by norm_num)
      (rpow_neg_half_le_inv_S1k hXpos hsq hsqX)
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491)) (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num

/-- LEAF: pages 8 and 9 Lemma 2.6, displays 2.52 to 2.55, Sigma1: the zeros with absolute
ordinate above T0 = 1132491 and at most the printed T1 of the row contribute at most B1 X^(-1/2)
with B1 = S12 of display 2.54 from the Rosser upper count at T1 and display 2.25. Rows 58, 59,
60 and 150 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma1_high_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB1HighBudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · norm_num at hhigh
  · -- log index 58
    have hδ : (0 : ℝ) < ((4590/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4590/10^12/61 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4590/10^12/61 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 58) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20495459359 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20495459359 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4590/10^12 : ℚ) : ℝ)/2) / (2 + ((4590/10^12/61 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4590/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4590/10^12/61 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4590/10^12 : ℚ) : ℝ)/2) / (2 + ((4590/10^12/61 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^58 * ((1 + ((4590/10^12/61 : ℚ) : ℝ)/2 + ((4590/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4590/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^58 * ((1 + ((4590/10^12/61 : ℚ) : ℝ)/2 + ((4590/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4590/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 58) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 58) (L := (58 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20495459359 : ℕ) : ℝ) + 1) / (2 * π)) ≤ ((21 + 90559214 / 10 ^ 8 : ℝ)) :=
      log_ratio_le_S1k (T := (((20495459359 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.90559214) (c := ((21 + 90559214 / 10 ^ 8 : ℝ) : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20495459359 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20495459359 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20495459359+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 90559214 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 90559214 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20495459359 : ℕ) : ℝ) + 1))
        (c := ((21 + 90559214 / 10 ^ 8 : ℝ) : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 61) (δ := ((4590/10^12 : ℚ) : ℝ)) (u := ((4590/10^12/61 : ℚ) : ℝ)) (X := rowEndpointX ⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩)
      (T1 := ((20495459359 : ℕ) : ℝ)) (G := 2 * (1 + ((4590/10^12 : ℚ) : ℝ)/2) / (2 + ((4590/10^12/61 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^58 * ((1 + ((4590/10^12/61 : ℚ) : ℝ)/2 + ((4590/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4590/10^12 : ℚ) : ℝ)/2))) (Cup := (20495459359+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 90559214 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 90559214 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1HighBudgetS1k]
  · -- log index 59
    have hδ : (0 : ℝ) < ((4589/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4589/10^12/61 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4589/10^12/61 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 59) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20499925573 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20499925573 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4589/10^12 : ℚ) : ℝ)/2) / (2 + ((4589/10^12/61 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4589/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4589/10^12/61 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4589/10^12 : ℚ) : ℝ)/2) / (2 + ((4589/10^12/61 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^59 * ((1 + ((4589/10^12/61 : ℚ) : ℝ)/2 + ((4589/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4589/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^59 * ((1 + ((4589/10^12/61 : ℚ) : ℝ)/2 + ((4589/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4589/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 59) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 59) (L := (59 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20499925573 : ℕ) : ℝ) + 1) / (2 * π)) ≤ ((21 + 90581003 / 10 ^ 8 : ℝ)) :=
      log_ratio_le_S1k (T := (((20499925573 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.90581003) (c := ((21 + 90581003 / 10 ^ 8 : ℝ) : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20499925573 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20499925573 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20499925573+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 90581003 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 90581003 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20499925573 : ℕ) : ℝ) + 1))
        (c := ((21 + 90581003 / 10 ^ 8 : ℝ) : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 61) (δ := ((4589/10^12 : ℚ) : ℝ)) (u := ((4589/10^12/61 : ℚ) : ℝ)) (X := rowEndpointX ⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩)
      (T1 := ((20499925573 : ℕ) : ℝ)) (G := 2 * (1 + ((4589/10^12 : ℚ) : ℝ)/2) / (2 + ((4589/10^12/61 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^59 * ((1 + ((4589/10^12/61 : ℚ) : ℝ)/2 + ((4589/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4589/10^12 : ℚ) : ℝ)/2))) (Cup := (20499925573+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 90581003 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 90581003 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1HighBudgetS1k]
  · -- log index 60
    have hδ : (0 : ℝ) < ((4588/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4588/10^12/61 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4588/10^12/61 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 60) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((20504393735 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((20504393735 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4588/10^12 : ℚ) : ℝ)/2) / (2 + ((4588/10^12/61 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4588/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4588/10^12/61 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4588/10^12 : ℚ) : ℝ)/2) / (2 + ((4588/10^12/61 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^60 * ((1 + ((4588/10^12/61 : ℚ) : ℝ)/2 + ((4588/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4588/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^60 * ((1 + ((4588/10^12/61 : ℚ) : ℝ)/2 + ((4588/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4588/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 60) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 60) (L := (60 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((20504393735 : ℕ) : ℝ) + 1) / (2 * π)) ≤ ((21 + 90602797 / 10 ^ 8 : ℝ)) :=
      log_ratio_le_S1k (T := (((20504393735 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.90602797) (c := ((21 + 90602797 / 10 ^ 8 : ℝ) : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((20504393735 : ℕ) : ℝ) + 1) + Task259.countRemainder (((20504393735 : ℕ) : ℝ) + 1) - 2001052 ≤
        (20504393735+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 90602797 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 90602797 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((20504393735 : ℕ) : ℝ) + 1))
        (c := ((21 + 90602797 / 10 ^ 8 : ℝ) : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 61) (δ := ((4588/10^12 : ℚ) : ℝ)) (u := ((4588/10^12/61 : ℚ) : ℝ)) (X := rowEndpointX ⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩)
      (T1 := ((20504393735 : ℕ) : ℝ)) (G := 2 * (1 + ((4588/10^12 : ℚ) : ℝ)/2) / (2 + ((4588/10^12/61 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^60 * ((1 + ((4588/10^12/61 : ℚ) : ℝ)/2 + ((4588/10^12/61 : ℚ) : ℝ)^2) * (1 + ((4588/10^12 : ℚ) : ℝ)/2))) (Cup := (20504393735+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 90602797 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 90602797 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1HighBudgetS1k]
  · -- log index 150
    have hδ : (0 : ℝ) < ((4685/10^12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4685/10^12/64 : ℚ) : ℝ) := by norm_num
    have hu1 : ((4685/10^12/64 : ℚ) : ℝ) ≤ 1 / 10000 := by norm_num
    have hX0 : (0 : ℝ) ≤ rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ := by
      rw [rowEndpointX_eq_exp_S1k (L := 150) (by norm_num)]
      positivity
    have hT1 : (1132491 : ℝ) < ((21029543983 : ℕ) : ℝ) := by norm_num
    have hT1hi : ((21029543983 : ℕ) : ℝ) < 30610000000 := by norm_num
    have hG0 : (0 : ℝ) ≤ 2 * (1 + ((4685/10^12 : ℚ) : ℝ)/2) / (2 + ((4685/10^12/64 : ℚ) : ℝ)/2) := by positivity
    have hG : 2 * (1 + ((4685/10^12 : ℚ) : ℝ) / 2) / (Real.exp (((4685/10^12/64 : ℚ) : ℝ) / 2) + 1) ≤ 2 * (1 + ((4685/10^12 : ℚ) : ℝ)/2) / (2 + ((4685/10^12/64 : ℚ) : ℝ)/2) :=
      coef_le_S1k hδ.le hu hu1
    have hXm0 : (0 : ℝ) ≤ (60653065975/10^11 : ℝ)^150 * ((1 + ((4685/10^12/64 : ℚ) : ℝ)/2 + ((4685/10^12/64 : ℚ) : ℝ)^2) * (1 + ((4685/10^12 : ℚ) : ℝ)/2)) := by positivity
    have hXm : (rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩) ^ (-(1 / 2) : ℝ) ≤ (60653065975/10^11 : ℝ)^150 * ((1 + ((4685/10^12/64 : ℚ) : ℝ)/2 + ((4685/10^12/64 : ℚ) : ℝ)^2) * (1 + ((4685/10^12 : ℚ) : ℝ)/2)) := by
      rw [rowEndpointX_eq_exp_S1k (L := 150) (by norm_num)]
      exact endpointX_rpow_le_S1k (n := 150) (L := (150 : ℝ)) hδ hu hu1 (by norm_num) rfl
    have hlog : Real.log ((((21029543983 : ℕ) : ℝ) + 1) / (2 * π)) ≤ ((21 + 93131708 / 10 ^ 8 : ℝ)) :=
      log_ratio_le_S1k (T := (((21029543983 : ℕ) : ℝ) + 1)) (by norm_num) (k := 21)
        (f := 0.93131708) (c := ((21 + 93131708 / 10 ^ 8 : ℝ) : ℝ))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.factorial])
    have hCup : Task259.countMain (((21029543983 : ℕ) : ℝ) + 1) + Task259.countRemainder (((21029543983 : ℕ) : ℝ) + 1) - 2001052 ≤
        (21029543983+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 93131708 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 93131708 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052 := by
      have h := countMain_add_countRemainder_le_S1k (T := (((21029543983 : ℕ) : ℝ) + 1))
        (c := ((21 + 93131708 / 10 ^ 8 : ℝ) : ℝ)) (by norm_num) (by positivity)
        (by norm_num) hlog
      linarith [h]
    have hmain := (sigma1_window_S1k (m := 64) (δ := ((4685/10^12 : ℚ) : ℝ)) (u := ((4685/10^12/64 : ℚ) : ℝ)) (X := rowEndpointX ⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩)
      (T1 := ((21029543983 : ℕ) : ℝ)) (G := 2 * (1 + ((4685/10^12 : ℚ) : ℝ)/2) / (2 + ((4685/10^12/64 : ℚ) : ℝ)/2)) (Xm := (60653065975/10^11 : ℝ)^150 * ((1 + ((4685/10^12/64 : ℚ) : ℝ)/2 + ((4685/10^12/64 : ℚ) : ℝ)^2) * (1 + ((4685/10^12 : ℚ) : ℝ)/2))) (Cup := (21029543983+1 : ℝ)/(2*3.14159265358979323846) * (((21 + 93131708 / 10 ^ 8 : ℝ)) - 1) + 7/8 + 0.137*((21 + 93131708 / 10 ^ 8 : ℝ)) + 3634/1000 - 2001052)
      hδ hu hX0 hT1 hT1hi hG0 hG hXm0 hXm (by norm_num) hCup s)
    refine hmain.trans ?_
    norm_num [envelopeB1HighBudgetS1k]

/- The Sigma2 development below (from the log-Taylor helper down to the Sigma2 leaf) is
transplanted verbatim from branch omos/KadiriLumley2014-SPLIT_envelope_high_pieces-c (commit
e4b5e8b43c26fbe980f7ffd7c5fc779442f8f806, OMOS DeepSeek V4.1 Flash Low, 2026-12-03), which
closed the Sigma2 leaf on an older main; it was re-verified compiling against current main. -/

/-- The alternating tail bound of Mathlib, arranged for `log (1 + t)`. -/
private theorem log_one_add_le_taylor_S1k {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6
      + t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9 - t ^ 10 / 10 + t ^ 11 / (1 - t) := by
  have habs : |(-t : ℝ)| < 1 := by rw [abs_neg, abs_of_nonneg ht0]; exact ht1
  have h := (abs_le.mp (Real.abs_log_sub_add_sum_range_le (x := -t) habs 10)).2
  rw [abs_neg, abs_of_nonneg ht0] at h
  have hone : (1 : ℝ) - -t = 1 + t := by ring
  rw [hone] at h
  have hsum : (∑ i ∈ Finset.range 10, (-t) ^ (i + 1) / ((i : ℝ) + 1)) =
      -(t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5 - t ^ 6 / 6 + t ^ 7 / 7
        - t ^ 8 / 8 + t ^ 9 / 9 - t ^ 10 / 10) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero]
    norm_num
    ring
  linarith [hsum ▸ h]

/-- Per-row certified form of `log ((T1 + 1) / 2π) ≤ A` for the four high rows. -/
private theorem log_height_le_S1k (h : ℕ) (t A : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hn : 0 < h + 1)
    (hratio : ((h + 1 : ℕ) : ℝ) ≤ (6283185307 / 10 ^ 9 : ℝ) * (2 ^ 31 * (1 + t) ^ 4))
    (hA : 31 * (6931471808 / 10 ^ 10 : ℝ) + 4 * (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4
      + t ^ 5 / 5 - t ^ 6 / 6 + t ^ 7 / 7 - t ^ 8 / 8 + t ^ 9 / 9 - t ^ 10 / 10
      + t ^ 11 / (1 - t)) ≤ A) :
    Real.log (((h + 1 : ℕ) : ℝ) / (2 * π)) ≤ A := by
  have hpi : (6283185307 / 10 ^ 9 : ℝ) ≤ 2 * π := by
    have := Real.pi_gt_d20
    linarith
  have hq0 : (0 : ℝ) < 6283185307 / 10 ^ 9 := by norm_num
  have hT0 : (0 : ℝ) < ((h + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hstep1 : Real.log (((h + 1 : ℕ) : ℝ) / (2 * π)) ≤
      Real.log (((h + 1 : ℕ) : ℝ) / (6283185307 / 10 ^ 9)) := by
    refine Real.log_le_log (by positivity) ?_
    exact div_le_div_of_nonneg_left hT0.le hq0 hpi
  have hstep2 : Real.log (((h + 1 : ℕ) : ℝ) / (6283185307 / 10 ^ 9)) ≤
      Real.log (2 ^ 31 * (1 + t) ^ 4) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hq0]
    nlinarith [hratio]
  have hsplit : Real.log (2 ^ 31 * (1 + t) ^ 4) =
      31 * Real.log 2 + 4 * Real.log (1 + t) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hlog2 := Real.log_two_lt_d9
  have htay := log_one_add_le_taylor_S1k ht0 ht1
  rw [hsplit] at hstep2
  linarith

/-- An absolute-ordinate window of either sign, bounded from its positive ordinates and
conjugation. -/
private theorem sum_abs_window_le_S1k {m : ℕ} {δ u X U Hh B : ℝ} (hδ : 0 < δ)
    (hbound : ∀ w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Hh) →
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤ B)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Hh),
        zeroSummand m δ u X ρ ≤ 2 * B := by
  classical
  set t := s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Hh) with ht
  change ∑ ρ ∈ t, zeroSummand m δ u X ρ ≤ 2 * B
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im)]
  have hpos : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ ≤ B := by
    apply hbound
    intro ρ hρ
    obtain ⟨htρ, hp⟩ := Finset.mem_filter.mp hρ
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp htρ).2
    refine ⟨hp, ?_, ?_⟩
    · rw [abs_of_pos hp] at h1; exact h1
    · rw [abs_of_pos hp] at h2; exact h2
  have hneg : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ ≤ B := by
    set w := (t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im)).image stripZeroConjS1k with hw
    have hinj : ∀ a ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im),
        ∀ b ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im),
        stripZeroConjS1k a = stripZeroConjS1k b → a = b :=
      fun a _ b _ h => stripZeroConjS1k_injective h
    have hsum : ∑ ρ ∈ t.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ 0 < (ρ : ℂ).im), zeroSummand m δ u X ρ
        = ∑ ρ ∈ w, zeroSummand m δ u X ρ := by
      rw [hw, Finset.sum_image hinj]
      exact Finset.sum_congr rfl (fun ρ _ => (zeroSummand_conj_S1k hδ.le ρ).symm)
    rw [hsum]
    apply hbound
    intro z hz
    rw [hw, Finset.mem_image] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨htb, hb0⟩ := Finset.mem_filter.mp hb
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp htb).2
    have hbne : (b : ℂ).im ≠ 0 := fun h0 => no_zero_im_zero_S1k b h0
    have hbneg : (b : ℂ).im < 0 := lt_of_le_of_ne (le_of_not_gt hb0) hbne
    have h1' : U < -((b : ℂ).im) := by rwa [abs_of_neg hbneg] at h1
    have h2' : -((b : ℂ).im) ≤ Hh := by rwa [abs_of_neg hbneg] at h2
    have him : ((stripZeroConjS1k b : ℂ)).im = -((b : ℂ).im) := by simp [stripZeroConjS1k]
    refine ⟨?_, ?_, ?_⟩
    · rw [him]; linarith
    · rw [him]; exact h1'
    · rw [him]; exact h2'
  linarith

/-- Display 2.28 in the `1 / Im ^ m` form at real part one half: on the critical line a zero
summand is at most `higherFactor m δ / δ ^ m` times the order over `|Im| ^ m`. -/
private theorem zeroSummand_half_power_le_S1k (m : ℕ) {δ u X : ℝ} (hδ : 0 < δ) (hu : 0 < u)
    (hX : 0 ≤ X) (ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1})
    (hre : (ρ : ℂ).re = 1 / 2) (hγ : 0 < |(ρ : ℂ).im|) :
    zeroSummand m δ u X ρ ≤ higherFactor m δ / δ ^ m *
      ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m) * X ^ (-(1 / 2) : ℝ) := by
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hF := higherFactor_nonneg_S10 m hδ.le
  have hiden : Real.exp u - 1 = (Real.exp (u / 2) - 1) * (Real.exp (u / 2) + 1) := by
    have hsq : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith only [hsq]
  have hkey : ∀ s : ℂ, s.re = 1 / 2 → 0 < s.im →
      ‖smoothingG m δ u s‖ ≤ higherFactor m δ / (δ ^ m * s.im ^ m) := by
    intro s hs him
    have h := smoothingG_norm_higher_re m hδ hu (s := s) (by rw [hs]; norm_num)
      (by rw [hs]; norm_num) him
    rw [hs] at h
    have hfac : (Real.exp (u * (1 / 2)) - 1) ≤ (Real.exp u - 1) * (1 / 2) := by
      rw [show u * (1 / 2) = u / 2 by ring, hiden]
      nlinarith [Real.one_le_exp (show (0 : ℝ) ≤ u / 2 by positivity)]
    have hD : (0 : ℝ) < δ ^ m * s.im ^ m := by positivity
    have hfrac : (Real.exp (u * (1 / 2)) - 1) / ((Real.exp u - 1) * (1 / 2) * δ ^ m * s.im ^ m)
        ≤ 1 / (δ ^ m * s.im ^ m) := by
      rw [div_le_div_iff₀ (by positivity) hD]
      have h2 : (Real.exp (u * (1 / 2)) - 1) * (δ ^ m * s.im ^ m)
          ≤ 1 * ((Real.exp u - 1) * (1 / 2) * δ ^ m * s.im ^ m) := by
        have h3 := mul_le_mul_of_nonneg_right hfac hD.le
        calc (Real.exp (u * (1 / 2)) - 1) * (δ ^ m * s.im ^ m)
            ≤ ((Real.exp u - 1) * (1 / 2)) * (δ ^ m * s.im ^ m) := h3
          _ = 1 * ((Real.exp u - 1) * (1 / 2) * δ ^ m * s.im ^ m) := by ring
      linarith
    have hfac2 : higherFactor m δ * (Real.exp (u * (1 / 2)) - 1) /
        ((Real.exp u - 1) * (1 / 2) * δ ^ m * s.im ^ m)
        = higherFactor m δ * ((Real.exp (u * (1 / 2)) - 1) /
          ((Real.exp u - 1) * (1 / 2) * δ ^ m * s.im ^ m)) := by ring
    rw [hfac2] at h
    refine h.trans ?_
    calc higherFactor m δ * ((Real.exp (u * (1 / 2)) - 1) /
          ((Real.exp u - 1) * (1 / 2) * δ ^ m * s.im ^ m))
        ≤ higherFactor m δ * (1 / (δ ^ m * s.im ^ m)) :=
          mul_le_mul_of_nonneg_left hfrac hF
      _ = higherFactor m δ / (δ ^ m * s.im ^ m) := by ring
  have hpow : ∀ s : ℂ, s.re = 1 / 2 → s.im ≠ 0 → ‖smoothingG m δ u s‖ ≤
      higherFactor m δ / (δ ^ m * |s.im| ^ m) := by
    intro s hs hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have h := hkey (conj s) (by simpa using hs) (by simpa using hneg)
      rw [Task301.smoothingG_norm_conj m hδ.le u s] at h
      simpa only [abs_of_neg hneg, Complex.conj_im] using h
    · simpa only [abs_of_pos hpos] using hkey s hs hpos
  have hXp : 0 ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX _
  have hE : ((ρ : ℂ).re - 1 : ℝ) = -(1 / 2) := by rw [hre]; norm_num
  have hmult : (0 : ℝ) ≤ (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by positivity
  have hD2 : (0 : ℝ) < δ ^ m := by positivity
  unfold zeroSummand
  rw [hE]
  have hne : (ρ : ℂ).im ≠ 0 := by
    rintro h0
    rw [h0] at hγ
    exact absurd hγ (by simp)
  have hstep := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow ρ hre hne) hmult) hXp
  refine hstep.trans_eq ?_
  field_simp

/-- `countQ` is at most `0.000002` on the printed heights. -/
private theorem countQ_le_S1k {T : ℝ} (hT0 : 1132491 ≤ T) (hT1 : T ≤ 30610000000) :
    Task259.countQ T ≤ 0.000002 := by
  have hT : (0 : ℝ) < T := by linarith
  have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hlog : Real.log T ≤ 25 := by
    rw [Real.log_le_iff_le_exp hT, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hT1.trans ((by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hshift : 3 ≤ Real.log (T / (2 * π)) := by
    have hπ : 0 < 2 * π := by positivity
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hπ]
    have he : Real.exp 3 ≤ (3 : ℝ) ^ 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _
    exact (mul_le_mul he (show 2 * π ≤ 8 by linarith [Real.pi_lt_four]) hπ.le
      (by norm_num)).trans (by linarith)
  have hlog0 : 0 < Real.log T := by linarith
  unfold Task259.countQ
  rw [div_le_iff₀ (by positivity)]
  have hp : (3 : ℝ) ≤ Real.log T * Real.log (T / (2 * π)) := by
    simpa using mul_le_mul hlog1 hshift (by norm_num : (0 : ℝ) ≤ 3) hlog0.le
  have hx := mul_le_mul_of_nonneg_left hp (show 0 ≤ 0.000002 * T by positivity)
  nlinarith

/-- The Rosser remainder is at most eight on the printed heights. -/
private theorem countRemainder_le_eight_S1k {T : ℝ} (hT0 : 1132491 ≤ T) (hT1 : T ≤ 30610000000) :
    Task259.countRemainder T ≤ 8 := by
  have hT : (0 : ℝ) < T := by linarith
  have hlog1 : 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT).mpr
    (Real.exp_one_lt_three.le.trans (by linarith))
  have hlog : Real.log T ≤ 25 := by
    rw [Real.log_le_iff_le_exp hT, show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hT1.trans ((by norm_num : (30610000000 : ℝ) ≤ 2.7 ^ 25).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  have hloglog : Real.log (Real.log T) ≤ 4 := by
    rw [Real.log_le_iff_le_exp (by linarith), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      ← Real.exp_one_pow]
    exact hlog.trans ((by norm_num : (25 : ℝ) ≤ 2.7 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _))
  unfold Task259.countRemainder
  linarith

/-- `(e^u + 1) / (e^u - 1)` is at most `3 / u` below one half. -/
private theorem exp_ratio_le_S1k {u : ℝ} (hu : 0 < u) (hu2 : u ≤ 1 / 2) :
    (Real.exp u + 1) / (Real.exp u - 1) ≤ 3 / u := by
  have hEu : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have he : 0 < Real.exp u - 1 := lt_of_lt_of_le hu hEu
  have he2 : Real.exp u ≤ 1 + 2 * u := exp_le_one_add_two_mul_S1k hu.le hu2
  rw [div_le_div_iff₀ he (by positivity : (0 : ℝ) < u)]
  nlinarith

/-- The derivative of `1 / t ^ q`. -/
private theorem hasDerivAt_inv_pow_S1k (q : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => 1 / s ^ q) (-((q : ℝ) / t ^ (q + 1))) t := by
  have h := ((hasDerivAt_id t).pow q).inv (pow_ne_zero q ht.ne')
  convert h using 1
  · ext x
    simp
  · rcases q with _ | k
    · simp
    · have ht0 : t ≠ 0 := ht.ne'
      simp only [Pi.pow_apply, id_eq, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp
      ring

/-- The exact integral of `1 / t ^ p` over a positive interval. -/
private theorem integral_inv_pow_S1k (p : ℕ) (hp : 2 ≤ p) {U V : ℝ} (hU : 0 < U) (hUV : U ≤ V) :
    (∫ t in U..V, 1 / t ^ p) =
      1 / (((p : ℝ) - 1) * U ^ (p - 1)) - 1 / (((p : ℝ) - 1) * V ^ (p - 1)) := by
  have e1 : p - 2 + 1 = p - 1 := by omega
  have e2 : p - 2 + 2 = p := by omega
  have hderiv : ∀ t ∈ Icc U V,
      HasDerivAt (fun t : ℝ => -(1 / (((p : ℝ) - 1) * t ^ (p - 1)))) (1 / t ^ p) t := by
    intro t ht
    have ht0 : 0 < t := hU.trans_le ht.1
    have h := hasDerivAt_inv_pow_S1k (p - 1) ht0
    have e1 : p - 1 + 1 = p := Nat.sub_add_cancel (by omega : 1 ≤ p)
    rw [e1] at h
    have hcast : (((p - 1 : ℕ)) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast] at h
    have hc : HasDerivAt (fun t : ℝ => (1 / ((p : ℝ) - 1)) * (1 / t ^ (p - 1)))
        ((1 / ((p : ℝ) - 1)) * (-((p : ℝ) - 1) / t ^ p)) t := by
      simpa only [neg_div] using h.const_mul (1 / ((p : ℝ) - 1))
    have hc2 : HasDerivAt (fun t : ℝ => -(1 / (((p : ℝ) - 1) * t ^ (p - 1)))) (1 / t ^ p) t := by
      convert hc.neg using 1
      · funext x
        simp only [Pi.neg_apply, one_div, mul_inv, inv_pow]
      · have hp1 : ((p : ℝ) - 1) ≠ 0 := by
          have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          linarith
        field_simp
    exact hc2
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ p) (Icc U V) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow p
    · intro t ht
      exact pow_ne_zero _ (hU.trans_le ht.1).ne'
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t ^ p) volume U V :=
    hcont.intervalIntegrable_of_Icc hUV
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => -(1 / (((p : ℝ) - 1) * t ^ (p - 1))))
    (f' := fun t : ℝ => 1 / t ^ p)
    (fun t ht => hderiv t (by simpa only [uIcc_of_le hUV] using ht)) hi
  rw [h]
  ring

/-- Display 2.41 with the power `p`: a Rosser window of the positive ordinates at the power
`1 / t ^ p`, with the logarithm bounded by its value at the right endpoint. -/
private theorem power_window_S1k {p : ℕ} (hp : 2 ≤ p) {U V A : ℝ}
    (hU : 1132491 ≤ U) (hUV : U ≤ V) (hA0 : 0 ≤ A)
    (hA : Real.log (V / (2 * π)) ≤ A) (hVH : V ≤ 30610000000)
    (hCount : Task259.RosserCountBound) :
    Task259.positiveZeroSum (fun ρ => if U < ρ.im ∧ ρ.im ≤ V then 1 / ρ.im ^ p else 0) ≤
      (1 / (2 * 3.141592) + 0.000002) * A *
          (1 / (((p : ℝ) - 1) * U ^ (p - 1)) - 1 / (((p : ℝ) - 1) * V ^ (p - 1))) +
        16 * (1 / U ^ p) := by
  have hU0 : (0 : ℝ) < U := by linarith
  have hV0 : (0 : ℝ) < V := lt_of_lt_of_le hU0 hUV
  have hφc : ContinuousOn (fun t : ℝ => 1 / t ^ p) (Icc U V) := by
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow p
    · intro t ht
      exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hφd : ∀ t ∈ Icc U V, HasDerivAt (fun t : ℝ => 1 / t ^ p) (-((p : ℝ) / t ^ (p + 1))) t :=
    fun t ht => hasDerivAt_inv_pow_S1k p (hU0.trans_le ht.1)
  have hφ'i : IntervalIntegrable (fun t : ℝ => -((p : ℝ) / t ^ (p + 1))) volume U V := by
    apply ContinuousOn.intervalIntegrable_of_Icc hUV
    apply ContinuousOn.neg
    apply ContinuousOn.div continuousOn_const
    · exact continuousOn_id.pow (p + 1)
    · intro t ht
      exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hnn : ∀ t ∈ Icc U V, 0 ≤ 1 / t ^ p := by
    intro t ht
    have h : (0 : ℝ) < t := hU0.trans_le ht.1
    positivity
  have hnp : ∀ t ∈ Icc U V, -((p : ℝ) / t ^ (p + 1)) ≤ 0 := by
    intro t ht
    have h : (0 : ℝ) < t := hU0.trans_le ht.1
    have h2 : (0 : ℝ) < t ^ (p + 1) := by positivity
    have h3 : (0 : ℝ) ≤ (p : ℝ) / t ^ (p + 1) := by positivity
    linarith
  have hmain := Task399.rosser_window_bound_S1k (U := U) (V := V) hU hUV hφc hφd hφ'i hnn hnp hCount
  have hcont1 : ContinuousOn (fun t : ℝ => Real.log (t / (2 * π)) * (1 / t ^ p)) (Icc U V) := by
    apply ContinuousOn.mul
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      exact (div_pos (hU0.trans_le ht.1) (by positivity)).ne'
    · apply ContinuousOn.div continuousOn_const
      · exact continuousOn_id.pow p
      · intro t ht
        exact pow_ne_zero _ (hU0.trans_le ht.1).ne'
  have hcont2 : ContinuousOn (fun t : ℝ => A * (1 / t ^ p)) (Icc U V) :=
    continuousOn_const.mul hφc
  have hint : (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ p)) ≤
      A * (1 / (((p : ℝ) - 1) * U ^ (p - 1)) - 1 / (((p : ℝ) - 1) * V ^ (p - 1))) := by
    have hmono : ∀ t ∈ Icc U V, Real.log (t / (2 * π)) * (1 / t ^ p) ≤ A * (1 / t ^ p) := by
      intro t ht
      have ht0 : 0 < t := hU0.trans_le ht.1
      have h2pi : (0 : ℝ) < 2 * π := by positivity
      have hpos : (0 : ℝ) < t / (2 * π) := div_pos ht0 h2pi
      have hdiv : t / (2 * π) ≤ V / (2 * π) := div_le_div_of_nonneg_right ht.2 h2pi.le
      have hlog : Real.log (t / (2 * π)) ≤ A := (Real.log_le_log hpos hdiv).trans hA
      have hp0 : (0 : ℝ) ≤ 1 / t ^ p := by positivity
      exact mul_le_mul_of_nonneg_right hlog hp0
    calc (∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ p))
        ≤ ∫ t in U..V, A * (1 / t ^ p) :=
          intervalIntegral.integral_mono_on hUV (hcont1.intervalIntegrable_of_Icc hUV)
            (hcont2.intervalIntegrable_of_Icc hUV) hmono
      _ = A * ∫ t in U..V, 1 / t ^ p := by
          rw [intervalIntegral.integral_const_mul]
      _ = _ := by rw [integral_inv_pow_S1k p hp hU0 hUV]
  have hI0 : (0 : ℝ) ≤ ∫ t in U..V, Real.log (t / (2 * π)) * (1 / t ^ p) := by
    apply intervalIntegral.integral_nonneg hUV
    intro t ht
    have ht0 : 0 < t := hU0.trans_le ht.1
    have hlog : (0 : ℝ) ≤ Real.log (t / (2 * π)) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
      nlinarith [hU, ht.1, Real.pi_lt_four]
    have : (0 : ℝ) ≤ 1 / t ^ p := by positivity
    exact mul_nonneg hlog this
  have hq : (1 / (2 * π) + Task259.countQ U) ≤ (1 / (2 * 3.141592) + 0.000002) := by
    have hpil : (1 : ℝ) / (2 * π) ≤ 1 / (2 * 3.141592) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have := Real.pi_gt_d6
      linarith
    have hq' : Task259.countQ U ≤ 0.000002 :=
      countQ_le_S1k hU (le_trans hUV (le_trans hVH (by norm_num)))
    linarith
  have hC0 : (0 : ℝ) ≤ 1 / (2 * 3.141592) + 0.000002 := by norm_num
  have hrem : 2 * Task259.countRemainder U * (1 / U ^ p) ≤ 16 * (1 / U ^ p) := by
    have hR : Task259.countRemainder U ≤ 8 :=
      countRemainder_le_eight_S1k hU (le_trans hUV (le_trans hVH (by norm_num)))
    have h1 : (0 : ℝ) ≤ 1 / U ^ p := by positivity
    nlinarith
  have hmul := mul_le_mul hq hint hI0 hC0
  linarith

/-- A positive reciprocal power difference, with a real coefficient. -/
private theorem inv_pow_sub_nonneg_real_S1k {p : ℝ} (hp : 0 < p) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (k : ℕ) : (0 : ℝ) ≤ 1 / (p * a ^ k) - 1 / (p * b ^ k) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : a ^ k ≤ b ^ k := pow_le_pow_left₀ ha.le hab k
  have h2 : (0 : ℝ) < p * a ^ k := mul_pos hp (pow_pos ha k)
  have h3 : 1 / (p * b ^ k) ≤ 1 / (p * a ^ k) := by
    apply div_le_div_of_nonneg_left (by norm_num) h2
    exact mul_le_mul_of_nonneg_left h1 hp.le
  linarith

/-- `higherFactor` from the Cauchy-Schwarz constant of Lemma 3.1 and a rational square root. -/

private theorem higherFactor_le_of_sqrt_S1k (m : ℕ) {δ q j : ℝ} (hδ : 0 < δ) (hq0 : 0 ≤ q)
    (hQ : ((1 + δ) ^ (2 * m + 3) - 1) / (δ * (2 * m + 3)) ≤ q ^ 2)
    (hj : 0 < j) (hj2 : j ^ 2 ≤ 2 * (m : ℝ) + 1) :
    higherFactor m δ ≤ q * ((2 * m + 1).factorial : ℝ) / ((m.factorial : ℝ) * j) := by
  refine (higher_factor_bound m hδ).trans ?_
  unfold lambdaHigher
  have h1 : Real.sqrt (((1 + δ) ^ (2 * m + 3) - 1) / (δ * (2 * m + 3))) ≤ q :=
    (Real.sqrt_le_sqrt hQ).trans_eq (Real.sqrt_sq hq0)
  have h2 : j ≤ Real.sqrt (2 * (m : ℝ) + 1) := Real.le_sqrt_of_sq_le hj2
  have h3 : (0 : ℝ) ≤ ((2 * m + 1).factorial : ℝ) := by positivity
  have h4 : (0 : ℝ) ≤ (m.factorial : ℝ) := by positivity
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 h3) (by positivity)
    (mul_le_mul_of_nonneg_left h2 h4)

/-- The third band of Lemma 2.6 on the high rows, with the split at `Z`. -/
private theorem sigma2_generic_S1k {m : ℕ} (hm : 2 ≤ m) {δ u X U Z Hh sq A2 A3 Q B : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hu2 : u ≤ 1 / 2) (hX : 0 < X)
    (hsq : 0 < sq) (hsqX : sq ^ 2 ≤ X)
    (hU : 1132491 ≤ U) (hUZ : U ≤ Z) (hZH : Z ≤ Hh) (hHh : Hh ≤ 30610000000)
    (hA20 : 0 ≤ A2) (hA30 : 0 ≤ A3)
    (hA2 : Real.log (Z / (2 * π)) ≤ A2) (hA3 : Real.log (Hh / (2 * π)) ≤ A3)
    (hHF : higherFactor m δ ≤ Q) (hQ0 : 0 ≤ Q)
    (hCount : Task259.RosserCountBound)
    (hnum : 2 * Q * (1 / sq) *
      ((1 / δ ^ m) * ((1 / (2 * 3.141592) + 0.000002) * A2 *
          (1 / (((m : ℝ) - 1) * U ^ (m - 1)) - 1 / (((m : ℝ) - 1) * Z ^ (m - 1))) +
          16 * (1 / U ^ m)) +
        (3 / (u * δ ^ m)) * ((1 / (2 * 3.141592) + 0.000002) * A3 *
          (1 / ((m : ℝ) * Z ^ m) - 1 / ((m : ℝ) * Hh ^ m)) + 16 * (1 / Z ^ (m + 1)))) ≤ B) :
    ∀ s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      ∑ ρ ∈ s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => U < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ Hh),
        zeroSummand m δ u X ρ ≤ B := by
  intro s
  have hm1 : 1 ≤ m := by omega
  have hU0 : (0 : ℝ) < U := by linarith
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le hU0 hUZ
  have hXp : (0 : ℝ) ≤ X ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hX.le _
  have hF0 : (0 : ℝ) ≤ higherFactor m δ := higherFactor_nonneg_S10 m hδ.le
  have he : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hratio : (Real.exp u + 1) / (Real.exp u - 1) ≤ 3 / u := exp_ratio_le_S1k hu hu2
  set Wl : ℝ := (1 / (2 * 3.141592) + 0.000002) * A2 *
      (1 / (((m : ℝ) - 1) * U ^ (m - 1)) - 1 / (((m : ℝ) - 1) * Z ^ (m - 1))) +
      16 * (1 / U ^ m) with hWl
  set Wh : ℝ := (1 / (2 * 3.141592) + 0.000002) * A3 *
      (1 / ((m : ℝ) * Z ^ m) - 1 / ((m : ℝ) * Hh ^ m)) + 16 * (1 / Z ^ (m + 1)) with hWh
  have hWl0 : 0 ≤ Wl := by
    rw [hWl]
    have hP : (0 : ℝ) ≤ 1 / (((m : ℝ) - 1) * U ^ (m - 1)) -
        1 / (((m : ℝ) - 1) * Z ^ (m - 1)) := by
      have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      exact inv_pow_sub_nonneg_real_S1k (by linarith) hU0 hUZ (m - 1)
    have hA : (0 : ℝ) ≤ (1 / (2 * 3.141592) + 0.000002) * A2 := by
      have : (0 : ℝ) ≤ 1 / (2 * 3.141592) + 0.000002 := by norm_num
      exact mul_nonneg this hA20
    have h2 : (0 : ℝ) ≤ 16 * (1 / U ^ m) := by positivity
    nlinarith
  have hWh0 : 0 ≤ Wh := by
    rw [hWh]
    have hP : (0 : ℝ) ≤ 1 / ((m : ℝ) * Z ^ m) - 1 / ((m : ℝ) * Hh ^ m) :=
      inv_pow_sub_nonneg_real_S1k (by exact_mod_cast hm1) hZ0 hZH m
    have hA : (0 : ℝ) ≤ (1 / (2 * 3.141592) + 0.000002) * A3 := by
      have : (0 : ℝ) ≤ 1 / (2 * 3.141592) + 0.000002 := by norm_num
      exact mul_nonneg this hA30
    have h2 : (0 : ℝ) ≤ 16 * (1 / Z ^ (m + 1)) := by positivity
    nlinarith
  -- the head window
  have hhead : ∀ w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Hh) →
      ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z), zeroSummand m δ u X ρ ≤
        higherFactor m δ * X ^ (-(1 / 2) : ℝ) * (1 / δ ^ m) * Wl := by
    intro w hw
    have hpt : ∀ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
        zeroSummand m δ u X ρ ≤ higherFactor m δ / δ ^ m *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m) *
            X ^ (-(1 / 2) : ℝ) := by
      intro ρ hρ
      obtain ⟨hwρ, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hpos, _, hHρ⟩ := hw ρ hwρ
      have habs : |(ρ : ℂ).im| ≤ 3000000000000 := by
        rw [abs_of_pos hpos]
        exact le_trans hHρ (le_trans hHh (by norm_num))
      exact zeroSummand_half_power_le_S1k m hδ hu hX.le ρ (verified_height_three_e12_S10 ρ habs)
        (by rw [abs_of_pos hpos]; exact hpos)
    have hcount : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m ≤ Wl := by
      rw [hWl]
      have hcongr : ∀ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m
            = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 / (ρ : ℂ).im ^ m) := by
        intro ρ hρ
        obtain ⟨hwρ, _⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hpos, _, _⟩ := hw ρ hwρ
        rw [abs_of_pos hpos, div_eq_mul_one_div]
      rw [Finset.sum_congr rfl hcongr]
      have hsumm : Summable (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (if U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Z then 1 / (ρ : ℂ).im ^ m else 0) else 0) :=
        Task259.summable_bounded_positive_zero_family Z
          (fun z : ℂ => if U < z.im ∧ z.im ≤ Z then 1 / z.im ^ m else 0)
          (fun ρ hρ => by simp [not_le_of_gt hρ])
      have hstep : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 / (ρ : ℂ).im ^ m)
          = ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
            (if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (if U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Z then 1 / (ρ : ℂ).im ^ m else 0) else 0) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        obtain ⟨hwρ, hZρ⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hpos, hUρ, _⟩ := hw ρ hwρ
        simp only [hpos, if_true, hUρ, hZρ, and_self]
      rw [hstep]
      refine (hsumm.sum_le_tsum _ (fun ρ _ => ?_)).trans ?_
      · by_cases hp : 0 < (ρ : ℂ).im
        · simp only [hp, if_true]
          split_ifs <;> positivity
        · simp [hp]
      · exact power_window_S1k (p := m) hm hU hUZ hA20 hA2 (le_trans hZH hHh) hCount
    have h1 : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z), zeroSummand m δ u X ρ ≤
        (higherFactor m δ / δ ^ m) *
          (∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m) *
              X ^ (-(1 / 2) : ℝ) := by
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      simp only [mul_assoc]
      rw [Finset.sum_mul, Finset.mul_sum]

    refine h1.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hX.le (-(1 / 2)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity :
      (0 : ℝ) ≤ higherFactor m δ / δ ^ m)
    calc (higherFactor m δ / δ ^ m) *
          (∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m) *
              X ^ (-(1 / 2) : ℝ)
        = (higherFactor m δ / δ ^ m) *
          ((∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ m) *
              X ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ (higherFactor m δ / δ ^ m) * (Wl * X ^ (-(1 / 2) : ℝ)) := hmul2
      _ = higherFactor m δ * X ^ (-(1 / 2) : ℝ) * (1 / δ ^ m) * Wl := by ring
  -- the tail window
  have htail : ∀ w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Hh) →
      ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z), zeroSummand m δ u X ρ ≤
        higherFactor m δ * X ^ (-(1 / 2) : ℝ) * (3 / (u * δ ^ m)) * Wh := by
    intro w hw
    have hpt : ∀ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
        zeroSummand m δ u X ρ ≤ higherFactor m δ * (Real.exp u + 1) /
            ((Real.exp u - 1) * δ ^ m) *
          ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (m + 1)) *
            X ^ (-(1 / 2) : ℝ) := by
      intro ρ hρ
      obtain ⟨hwρ, _⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hpos, _, hHρ⟩ := hw ρ hwρ
      have hγ : 0 < |(ρ : ℂ).im| := by rw [abs_of_pos hpos]; exact hpos
      have habs : |(ρ : ℂ).im| ≤ 3000000000000 := by
        rw [abs_of_pos hpos]
        exact le_trans hHρ (le_trans hHh (by norm_num))
      have hre := verified_height_three_e12_S10 ρ habs
      have h := zeroSummand_le_rpow_S10 m hδ hu hX.le ρ hγ
      rw [hre] at h
      rw [show ((1 : ℝ) / 2 - 1) = -(1 / 2) by norm_num] at h
      exact h
    have hcount : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (m + 1) ≤ Wh := by
      rw [hWh]
      have hcongr : ∀ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (m + 1)
            = (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 / (ρ : ℂ).im ^ (m + 1)) := by
        intro ρ hρ
        obtain ⟨hwρ, _⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hpos, _, _⟩ := hw ρ hwρ
        rw [abs_of_pos hpos, div_eq_mul_one_div]
      rw [Finset.sum_congr rfl hcongr]
      have hsumm : Summable (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
          if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
            (if Z < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Hh then 1 / (ρ : ℂ).im ^ (m + 1) else 0)
            else 0) :=
        Task259.summable_bounded_positive_zero_family Hh
          (fun z : ℂ => if Z < z.im ∧ z.im ≤ Hh then 1 / z.im ^ (m + 1) else 0)
          (fun ρ hρ => by simp [not_le_of_gt hρ])
      have hstep : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 / (ρ : ℂ).im ^ (m + 1))
          = ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
            (if 0 < (ρ : ℂ).im then (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) *
              (if Z < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Hh then 1 / (ρ : ℂ).im ^ (m + 1) else 0)
              else 0) := by
        apply Finset.sum_congr rfl
        intro ρ hρ
        obtain ⟨hwρ, hZρ⟩ := Finset.mem_filter.mp hρ
        obtain ⟨hpos, _, hHρ⟩ := hw ρ hwρ
        have hZlt : Z < (ρ : ℂ).im := lt_of_not_ge hZρ
        simp only [hpos, if_true, hZlt, hHρ, and_self]
      rw [hstep]
      refine (hsumm.sum_le_tsum _ (fun ρ _ => ?_)).trans ?_
      · by_cases hp : 0 < (ρ : ℂ).im
        · simp only [hp, if_true]
          split_ifs <;> positivity
        · simp [hp]
      · have h := power_window_S1k (p := m + 1) (by omega) (le_trans hU hUZ) hZH hA30 hA3 hHh hCount
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at h
        unfold Task259.positiveZeroSum at h
        exact h
    have hC2 : higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) ≤
        higherFactor m δ * (3 / u) / δ ^ m := by
      have hstep : (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) ≤ (3 / u) / δ ^ m := by
        have hfac : (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) =
            ((Real.exp u + 1) / (Real.exp u - 1)) * (1 / δ ^ m) := by
          field_simp
        rw [hfac, show (3 / u) / δ ^ m = (3 / u) * (1 / δ ^ m) by ring]
        exact mul_le_mul_of_nonneg_right hratio (by positivity)
      calc higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)
          = higherFactor m δ * ((Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)) := by ring
        _ ≤ higherFactor m δ * ((3 / u) / δ ^ m) := mul_le_mul_of_nonneg_left hstep hF0
        _ = higherFactor m δ * (3 / u) / δ ^ m := by ring
    have h1 : ∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z), zeroSummand m δ u X ρ ≤
        (higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)) *
          (∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (m + 1)) *
              X ^ (-(1 / 2) : ℝ) := by
      refine (Finset.sum_le_sum hpt).trans_eq ?_
      simp only [mul_assoc]
      rw [Finset.sum_mul, Finset.mul_sum]
    refine h1.trans ?_
    have hmul := mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hX.le (-(1 / 2)))
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity :
      (0 : ℝ) ≤ higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m))
    have hC2' : higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) * Wh *
        X ^ (-(1 / 2) : ℝ) ≤
        (higherFactor m δ * (3 / u) / δ ^ m) * Wh * X ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 hWh0) (Real.rpow_nonneg hX.le (-(1 / 2)))
    calc (higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)) *
          (∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (m + 1)) *
              X ^ (-(1 / 2) : ℝ)
        = (higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)) *
          ((∑ ρ ∈ w.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ (ρ : ℂ).im ≤ Z),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |(ρ : ℂ).im| ^ (m + 1)) *
              X ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ (higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)) *
          (Wh * X ^ (-(1 / 2) : ℝ)) := hmul2
      _ ≤ (higherFactor m δ * (3 / u) / δ ^ m) * Wh * X ^ (-(1 / 2) : ℝ) := by
          calc (higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m)) *
                (Wh * X ^ (-(1 / 2) : ℝ))
              = higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) * Wh *
                  X ^ (-(1 / 2) : ℝ) := by ring
            _ ≤ (higherFactor m δ * (3 / u) / δ ^ m) * Wh * X ^ (-(1 / 2) : ℝ) := hC2'
      _ = higherFactor m δ * X ^ (-(1 / 2) : ℝ) * (3 / (u * δ ^ m)) * Wh := by ring
  -- the two windows together, for positive ordinates
  have hwindow : ∀ w : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      (∀ ρ ∈ w, 0 < (ρ : ℂ).im ∧ U < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ Hh) →
      ∑ ρ ∈ w, zeroSummand m δ u X ρ ≤
        higherFactor m δ * X ^ (-(1 / 2) : ℝ) * ((1 / δ ^ m) * Wl + (3 / (u * δ ^ m)) * Wh) := by
    intro w hw
    rw [← Finset.sum_filter_add_sum_filter_not w (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (ρ : ℂ).im ≤ Z)]
    have h1 := hhead w hw
    have h2 := htail w hw
    have h3 := add_le_add h1 h2
    refine h3.trans_eq ?_
    ring
  have hmain := sum_abs_window_le_S1k hδ hwindow s
  have hrpow : X ^ (-(1 / 2) : ℝ) ≤ 1 / sq := rpow_neg_half_le_inv_S1k hX hsq hsqX
  have hstep : higherFactor m δ * X ^ (-(1 / 2) : ℝ) ≤ Q * (1 / sq) :=
    mul_le_mul hHF hrpow (Real.rpow_nonneg hX.le (-(1 / 2))) (le_trans hF0 hHF)
  have hA0 : (0 : ℝ) ≤ (1 / δ ^ m) * Wl + (3 / (u * δ ^ m)) * Wh := by
    have h1 : (0 : ℝ) ≤ 1 / δ ^ m := by positivity
    have h2 : (0 : ℝ) ≤ 3 / (u * δ ^ m) := by positivity
    exact add_nonneg (mul_nonneg h1 hWl0) (mul_nonneg h2 hWh0)
  have hstep2 : higherFactor m δ * X ^ (-(1 / 2) : ℝ) * ((1 / δ ^ m) * Wl + (3 / (u * δ ^ m)) * Wh)
      ≤ Q * (1 / sq) * ((1 / δ ^ m) * Wl + (3 / (u * δ ^ m)) * Wh) :=
    mul_le_mul_of_nonneg_right hstep hA0
  refine hmain.trans ?_
  have h4 : 2 * (higherFactor m δ * X ^ (-(1 / 2) : ℝ) *
      ((1 / δ ^ m) * Wl + (3 / (u * δ ^ m)) * Wh)) ≤
      2 * (Q * (1 / sq) * ((1 / δ ^ m) * Wl + (3 / (u * δ ^ m)) * Wh)) := by linarith
  refine h4.trans ?_
  refine le_trans (le_of_eq ?_) hnum
  ring

/-- The third-band filter in its strict form. -/
private theorem sigma2_filter_eq_S1k (rr : PrintedRow) (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => ¬ |(ρ : ℂ).im| ≤ (rr.height : ℝ) ∧ |(ρ : ℂ).im| ≤ 30610000000)
      = s.filter (fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} => (rr.height : ℝ) < |(ρ : ℂ).im| ∧ |(ρ : ℂ).im| ≤ 30610000000) := by
  refine Finset.filter_congr (fun ρ _ => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_not_ge h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨not_le.mpr h1, h2⟩

/-- LEAF: page 9 Lemma 2.6, displays 2.56 to 2.58, Sigma2: the zeros with absolute ordinate above
the printed T1 of the row and at most H = 3.061e10 contribute at most B2 X^(-1/2) with B2 from S2
of display 2.41 and display 2.28. Rows 58, 59, 60 and 150 of Table 2 on page 13.
Class HARD. -/
theorem envelope_sigma2_high_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2HighBudgetS1k r.logIndex := by
  classical
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  · rw [sigma2_filter_eq_S1k]
    have hB : envelopeB2HighBudgetS1k 58 = 597 / 10 ^ 6 := by norm_num [envelopeB2HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4590 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hu2 : ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hXeq : rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) =
        Real.exp (58 : ℝ) / (Real.exp (((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) := by
      rw [hXeq]
      exact div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num [PrintedRow.deltaQ]))
    have hsq : (0 : ℝ) < (3931334281155224561 / 1000000 : ℝ) := by norm_num
    have hsqX : (3931334281155224561 / 1000000 : ℝ) ^ 2 ≤ rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 58) (X := rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow))
        (δ := (((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) (u := (((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ) : ℝ)) (sq := (3931334281155224561 / 1000000 : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hδeq : ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) = ((4590 / 10 ^ 12 : ℚ) : ℝ) := by norm_num [PrintedRow.deltaQ]
    have hueq : ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ) : ℝ)) = ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) := by
      norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    rw [hδeq, hueq]
    have hA2 : Real.log ((26579000000 : ℝ) / (2 * π)) ≤ 22170 / 1000 :=
      log_height_le_S1k 26578999999 (1855 / 10000) (22170 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hA3 : Real.log ((30610000000 : ℝ) / (2 * π)) ≤ 22309 / 1000 :=
      log_height_le_S1k 30609999999 (2274 / 10000) (22309 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hHF : higherFactor 61 ((4590 / 10 ^ 12 : ℚ) : ℝ) ≤
        (10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) / (((61 : ℕ).factorial : ℝ) * 11) :=
      higherFactor_le_of_sqrt_S1k 61 hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnum : 2 * ((10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) /
          (((61 : ℕ).factorial : ℝ) * 11)) * (1 / (3931334281155224561 / 1000000 : ℝ)) *
        ((1 / (((4590 / 10 ^ 12 : ℚ) : ℝ)) ^ 61) *
            ((1 / (2 * 3.141592) + 0.000002) * (22170 / 1000) *
                (1 / (((61 : ℝ) - 1) * (20495459359 : ℝ) ^ (61 - 1)) -
                  1 / (((61 : ℝ) - 1) * (26579000000 : ℝ) ^ (61 - 1))) +
              16 * (1 / (20495459359 : ℝ) ^ 61)) +
          (3 / (((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) * ((4590 / 10 ^ 12 : ℚ) : ℝ) ^ 61) *
            ((1 / (2 * 3.141592) + 0.000002) * (22309 / 1000) *
                (1 / ((61 : ℝ) * (26579000000 : ℝ) ^ 61) -
                  1 / ((61 : ℝ) * (30610000000 : ℝ) ^ 61)) +
              16 * (1 / (26579000000 : ℝ) ^ (61 + 1))))) ≤ 597 / 10 ^ 6 := by
      norm_num [Nat.factorial]
    exact sigma2_generic_S1k (m := 61) (by norm_num) (δ := ((4590 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow)) (U := 20495459359)
      (Z := 26579000000) (Hh := 30610000000) (sq := (3931334281155224561 / 1000000 : ℝ)) (A2 := 22170 / 1000) (A3 := 22309 / 1000)
      (Q := (10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) / (((61 : ℕ).factorial : ℝ) * 11))
      (B := 597 / 10 ^ 6) hδ hu hu2 hXpos hsq hsqX (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA2 hA3 hHF (by norm_num)
      Task259.published_zero_count hnum s
  · rw [sigma2_filter_eq_S1k]
    have hB : envelopeB2HighBudgetS1k 59 = 362 / 10 ^ 6 := by norm_num [envelopeB2HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4589 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hu2 : ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hXeq : rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) =
        Real.exp (59 : ℝ) / (Real.exp (((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) := by
      rw [hXeq]
      exact div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num [PrintedRow.deltaQ]))
    have hsq : (0 : ℝ) < (6481674451386944109 / 1000000 : ℝ) := by norm_num
    have hsqX : (6481674451386944109 / 1000000 : ℝ) ^ 2 ≤ rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 59) (X := rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow))
        (δ := (((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) (u := (((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ) : ℝ)) (sq := (6481674451386944109 / 1000000 : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hδeq : ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) = ((4589 / 10 ^ 12 : ℚ) : ℝ) := by norm_num [PrintedRow.deltaQ]
    have hueq : ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ) : ℝ)) = ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) := by
      norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    rw [hδeq, hueq]
    have hA2 : Real.log ((26585000000 : ℝ) / (2 * π)) ≤ 22170 / 1000 :=
      log_height_le_S1k 26584999999 (1855 / 10000) (22170 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hA3 : Real.log ((30610000000 : ℝ) / (2 * π)) ≤ 22309 / 1000 :=
      log_height_le_S1k 30609999999 (2274 / 10000) (22309 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hHF : higherFactor 61 ((4589 / 10 ^ 12 : ℚ) : ℝ) ≤
        (10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) / (((61 : ℕ).factorial : ℝ) * 11) :=
      higherFactor_le_of_sqrt_S1k 61 hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnum : 2 * ((10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) /
          (((61 : ℕ).factorial : ℝ) * 11)) * (1 / (6481674451386944109 / 1000000 : ℝ)) *
        ((1 / (((4589 / 10 ^ 12 : ℚ) : ℝ)) ^ 61) *
            ((1 / (2 * 3.141592) + 0.000002) * (22170 / 1000) *
                (1 / (((61 : ℝ) - 1) * (20499925573 : ℝ) ^ (61 - 1)) -
                  1 / (((61 : ℝ) - 1) * (26585000000 : ℝ) ^ (61 - 1))) +
              16 * (1 / (20499925573 : ℝ) ^ 61)) +
          (3 / (((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) * ((4589 / 10 ^ 12 : ℚ) : ℝ) ^ 61) *
            ((1 / (2 * 3.141592) + 0.000002) * (22309 / 1000) *
                (1 / ((61 : ℝ) * (26585000000 : ℝ) ^ 61) -
                  1 / ((61 : ℝ) * (30610000000 : ℝ) ^ 61)) +
              16 * (1 / (26585000000 : ℝ) ^ (61 + 1))))) ≤ 362 / 10 ^ 6 := by
      norm_num [Nat.factorial]
    exact sigma2_generic_S1k (m := 61) (by norm_num) (δ := ((4589 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow)) (U := 20499925573)
      (Z := 26585000000) (Hh := 30610000000) (sq := (6481674451386944109 / 1000000 : ℝ)) (A2 := 22170 / 1000) (A3 := 22309 / 1000)
      (Q := (10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) / (((61 : ℕ).factorial : ℝ) * 11))
      (B := 362 / 10 ^ 6) hδ hu hu2 hXpos hsq hsqX (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA2 hA3 hHF (by norm_num)
      Task259.published_zero_count hnum s
  · rw [sigma2_filter_eq_S1k]
    have hB : envelopeB2HighBudgetS1k 60 = 220 / 10 ^ 6 := by norm_num [envelopeB2HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4588 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hu2 : ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hXeq : rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) =
        Real.exp (60 : ℝ) / (Real.exp (((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) := by
      rw [hXeq]
      exact div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num [PrintedRow.deltaQ]))
    have hsq : (0 : ℝ) < (10686474537448126907 / 1000000 : ℝ) := by norm_num
    have hsqX : (10686474537448126907 / 1000000 : ℝ) ^ 2 ≤ rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 60) (X := rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow))
        (δ := (((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) (u := (((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ) : ℝ)) (sq := (10686474537448126907 / 1000000 : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hδeq : ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) = ((4588 / 10 ^ 12 : ℚ) : ℝ) := by norm_num [PrintedRow.deltaQ]
    have hueq : ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ) : ℝ)) = ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) := by
      norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    rw [hδeq, hueq]
    have hA2 : Real.log ((26591000000 : ℝ) / (2 * π)) ≤ 22170 / 1000 :=
      log_height_le_S1k 26590999999 (1855 / 10000) (22170 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hA3 : Real.log ((30610000000 : ℝ) / (2 * π)) ≤ 22309 / 1000 :=
      log_height_le_S1k 30609999999 (2274 / 10000) (22309 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hHF : higherFactor 61 ((4588 / 10 ^ 12 : ℚ) : ℝ) ≤
        (10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) / (((61 : ℕ).factorial : ℝ) * 11) :=
      higherFactor_le_of_sqrt_S1k 61 hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnum : 2 * ((10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) /
          (((61 : ℕ).factorial : ℝ) * 11)) * (1 / (10686474537448126907 / 1000000 : ℝ)) *
        ((1 / (((4588 / 10 ^ 12 : ℚ) : ℝ)) ^ 61) *
            ((1 / (2 * 3.141592) + 0.000002) * (22170 / 1000) *
                (1 / (((61 : ℝ) - 1) * (20504393735 : ℝ) ^ (61 - 1)) -
                  1 / (((61 : ℝ) - 1) * (26591000000 : ℝ) ^ (61 - 1))) +
              16 * (1 / (20504393735 : ℝ) ^ 61)) +
          (3 / (((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) * ((4588 / 10 ^ 12 : ℚ) : ℝ) ^ 61) *
            ((1 / (2 * 3.141592) + 0.000002) * (22309 / 1000) *
                (1 / ((61 : ℝ) * (26591000000 : ℝ) ^ 61) -
                  1 / ((61 : ℝ) * (30610000000 : ℝ) ^ 61)) +
              16 * (1 / (26591000000 : ℝ) ^ (61 + 1))))) ≤ 220 / 10 ^ 6 := by
      norm_num [Nat.factorial]
    exact sigma2_generic_S1k (m := 61) (by norm_num) (δ := ((4588 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow)) (U := 20504393735)
      (Z := 26591000000) (Hh := 30610000000) (sq := (10686474537448126907 / 1000000 : ℝ)) (A2 := 22170 / 1000) (A3 := 22309 / 1000)
      (Q := (10000002 / 10 ^ 7) * ((2 * 61 + 1).factorial : ℝ) / (((61 : ℕ).factorial : ℝ) * 11))
      (B := 220 / 10 ^ 6) hδ hu hu2 hXpos hsq hsqX (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA2 hA3 hHF (by norm_num)
      Task259.published_zero_count hnum s
  · rw [sigma2_filter_eq_S1k]
    have hB : envelopeB2HighBudgetS1k 150 = 1 / 10 ^ 6 := by norm_num [envelopeB2HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4685 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) := by norm_num
    have hu2 : ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) ≤ 1 / 2 := by norm_num
    have hXeq : rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) =
        Real.exp (150 : ℝ) / (Real.exp (((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) := by
      rw [hXeq]
      exact div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by norm_num [PrintedRow.deltaQ]))
    have hsq : (0 : ℝ) < (186662098569917297354296356901635503281 / 1000000 : ℝ) := by norm_num
    have hsqX : (186662098569917297354296356901635503281 / 1000000 : ℝ) ^ 2 ≤ rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 150) (X := rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow))
        (δ := (((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) (u := (((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ) : ℝ)) (sq := (186662098569917297354296356901635503281 / 1000000 : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hδeq : ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ) : ℝ)) = ((4685 / 10 ^ 12 : ℚ) : ℝ) := by norm_num [PrintedRow.deltaQ]
    have hueq : ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ) : ℝ)) = ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) := by
      norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    rw [hδeq, hueq]
    have hA2 : Real.log ((27321000000 : ℝ) / (2 * π)) ≤ 22198 / 1000 :=
      log_height_le_S1k 27320999999 (1932 / 10000) (22198 / 1000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hA3 : Real.log ((30610000000 : ℝ) / (2 * π)) ≤ 22309 / 1000 :=
      log_height_le_S1k 30609999999 (2274 / 10000) (22309 / 1000) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    have hHF : higherFactor 64 ((4685 / 10 ^ 12 : ℚ) : ℝ) ≤
        (10000002 / 10 ^ 7) * ((2 * 64 + 1).factorial : ℝ) / (((64 : ℕ).factorial : ℝ) * 11) :=
      higherFactor_le_of_sqrt_S1k 64 hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hnum : 2 * ((10000002 / 10 ^ 7) * ((2 * 64 + 1).factorial : ℝ) /
          (((64 : ℕ).factorial : ℝ) * 11)) * (1 / (186662098569917297354296356901635503281 / 1000000 : ℝ)) *
        ((1 / (((4685 / 10 ^ 12 : ℚ) : ℝ)) ^ 64) *
            ((1 / (2 * 3.141592) + 0.000002) * (22198 / 1000) *
                (1 / (((64 : ℝ) - 1) * (21029543983 : ℝ) ^ (64 - 1)) -
                  1 / (((64 : ℝ) - 1) * (27321000000 : ℝ) ^ (64 - 1))) +
              16 * (1 / (21029543983 : ℝ) ^ 64)) +
          (3 / (((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) * ((4685 / 10 ^ 12 : ℚ) : ℝ) ^ 64) *
            ((1 / (2 * 3.141592) + 0.000002) * (22309 / 1000) *
                (1 / ((64 : ℝ) * (27321000000 : ℝ) ^ 64) -
                  1 / ((64 : ℝ) * (30610000000 : ℝ) ^ 64)) +
              16 * (1 / (27321000000 : ℝ) ^ (64 + 1))))) ≤ 1 / 10 ^ 6 := by
      norm_num [Nat.factorial]
    exact sigma2_generic_S1k (m := 64) (by norm_num) (δ := ((4685 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ)) (X := rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow)) (U := 21029543983)
      (Z := 27321000000) (Hh := 30610000000) (sq := (186662098569917297354296356901635503281 / 1000000 : ℝ)) (A2 := 22198 / 1000) (A3 := 22309 / 1000)
      (Q := (10000002 / 10 ^ 7) * ((2 * 64 + 1).factorial : ℝ) / (((64 : ℕ).factorial : ℝ) * 11))
      (B := 1 / 10 ^ 6) hδ hu hu2 hXpos hsq hsqX (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hA2 hA3 hHF (by norm_num)
      Task259.published_zero_count hnum s

/-- The three budgets add up to at most the envelope budget on every row. -/
theorem envelope_pieces_sum_high_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex) :
    envelopeB0HighBudgetS1k r.logIndex + envelopeB1HighBudgetS1k r.logIndex +
      envelopeB2HighBudgetS1k r.logIndex ≤ highRowEnvelopeBudgetS10 r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  all_goals
    simp only [envelopeB0HighBudgetS1k, envelopeB1HighBudgetS1k, envelopeB2HighBudgetS1k,
      highRowEnvelopeBudgetS10]
    norm_num

/-- Assembly: the exact statement of endpoint_low_height_envelope_high_S10 from the three pieces
of Lemma 2.6. -/
theorem endpoint_low_height_envelope_high_split_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ highRowEnvelopeBudgetS10 r.logIndex := by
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
  have h0 := envelope_sigma0_high_S1k hr hhigh s
  have h1 := envelope_sigma1_high_S1k hr hhigh s
  have h2 := envelope_sigma2_high_S1k hr hhigh s
  have hsum := envelope_pieces_sum_high_S1k hr hhigh
  linarith

#print axioms envelope_pieces_sum_high_S1k
#print axioms endpoint_low_height_envelope_high_split_S1k

end LeanLab.KadiriLumley2014.Task92
