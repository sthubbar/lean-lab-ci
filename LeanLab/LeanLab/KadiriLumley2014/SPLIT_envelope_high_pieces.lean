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

PROGRESS, chat OMOS lomos 20261203T1229Z: all three pieces of Lemma 2.6 are proved on the four
high rows, and every declaration in the file is now proved. Sigma0 and Sigma1 were proved in the same round by the
chat OMOS lomos 20261202T0216Z (commit 31520cda4e of branch
omos/KadiriLumley2014-SPLIT_envelope_high_pieces-b); Sigma2 is closed here. Sigma2 needed no
new analytic input: display 2.28 appears in the tree in two forms, `smoothingG_norm_higher_im`
with the factor `(e^u + 1) / (e^u - 1)` against `Im ^ (-(m+1))` and `smoothingG_norm_higher_re`
at real part one half with the factor `2 / (e^(u/2) + 1)`, at most one, against `Im ^ (-m)`.
The second is the smaller of the two below `Im = 2 / u` and the first above it, so splitting
the third band at a rational `Z` just below `2 / u` and applying the Rosser window bound of
display 2.41 to each piece beats the Cauchy-Schwarz constant `lambdaHigher` of Lemma 3.1 by
`1.276`, where the accepted one-piece route misses the printed budget by `1.16195`. The
per-row certificates are rational and checked by `norm_num`. See
results/KadiriLumley2014-SPLIT_envelope_high_pieces-report-20261203T1330Z.md.
-/
import LeanLab.KadiriLumley2014.SPLIT_envelope_low_pieces
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64
open scoped ComplexConjugate

set_option maxHeartbeats 4000000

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

/-! ## Helpers for the three pieces of Lemma 2.6 on the high rows

The zero summand is bounded pointwise on the critical line by display 2.52, the zero count by
Theorem 3.2 part b at T0 = 1132491 and by the Rosser bound of part d above T0, and the numbers
per row by rational certificates checked in the kernel. -/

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

/-- The positive-ordinate zero count is the multiplicity sum over the finite cutoff. -/
private theorem zeroCount_eq_sum_positiveZerosBelow_S1k (T : ℝ) :
    Task259.zeroCount T = ∑ ρ ∈ Task399.positiveZerosBelow T,
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) := by
  rw [Task259.zeroCount,
    Task399.positiveZeroSum_eq_finite T (fun z : ℂ => if z.im < T then 1 else 0)]
  · refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hlt : (ρ : ℂ).im < T := (Task399.mem_positiveZerosBelow.mp hρ).2
    simp [hlt]
  · intro ρ hle
    simp [not_lt.mpr hle]

/-- Theorem 3.2 part d at one height, in the direction of an upper bound. -/
private theorem zeroCount_le_countMain_add_S1k {T : ℝ} (hT : 2 ≤ T) :
    Task259.zeroCount T ≤ Task259.countMain T + Task259.countRemainder T := by
  have h := Task259.published_zero_count T hT
  linarith [(abs_le.mp h).2]

/-- The main term of the zero count against an upper bound for `log (T / 2π)`. -/
private theorem countMain_le_S1k {T A : ℝ} (hT : 0 < T) (hA : Real.log (T / (2 * π)) ≤ A) :
    Task259.countMain T ≤ (1 / (2 * π)) * T * (A - 1) + 7 / 8 := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  have hlt : T / (2 * π) = (1 / (2 * π)) * T := by ring
  have h1 : (1 / (2 * π)) * T * Real.log (T / (2 * π)) ≤ (1 / (2 * π)) * T * A :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  unfold Task259.countMain
  rw [hlt] at h1 ⊢
  linarith

/-- The Rosser remainder is at most `6.37` below `3.061e10`, from `log T ≤ 24.2` and
`log log T ≤ 3.3`. -/
private theorem countRemainder_le_S1k {T : ℝ} (hlogT : Real.log T ≤ 242 / 10)
    (hloglog : Real.log (Real.log T) ≤ 33 / 10) :
    Task259.countRemainder T ≤ 637 / 100 := by
  unfold Task259.countRemainder
  linarith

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

/-- `1 + 2u` bounds `exp u` on the range of the rows. -/
private theorem exp_le_one_add_two_mul_S1k {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := by
  have h := Real.exp_bound_div_one_sub_of_interval hu0 (by linarith : u < 1)
  have hpos : (0 : ℝ) < 1 - u := by linarith
  have h2 : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ hpos]
    nlinarith
  linarith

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

/-- `1 / (2π)` from above at the twenty-digit bound of `π`. -/
private theorem inv_two_pi_le_S1k : (1 : ℝ) / (2 * π) ≤ 15915494309190 / 10 ^ 14 := by
  have h2 : (0 : ℝ) < 2 * π := by positivity
  rw [div_le_iff₀ h2]
  have hp := Real.pi_gt_d20
  nlinarith [hp]

/-- `3.061e10 + 1` is below `e ^ 24.2`, from `e` at nine digits. -/
private theorem height_le_exp_S1k : (30610000001 : ℝ) ≤ Real.exp (242 / 10) := by
  have h1 : (27182818283 / 10 ^ 10 : ℝ) ^ 24 ≤ Real.exp (24 : ℝ) := exp_lower_S1k 24
  have h2 : (1 + 2 / 10 : ℝ) ≤ Real.exp (2 / 10) := by
    have := Real.add_one_le_exp (2 / 10)
    linarith
  have h3 : Real.exp (242 / 10 : ℝ) = Real.exp (24 : ℝ) * Real.exp (2 / 10) := by
    rw [← Real.exp_add]
    norm_num
  rw [h3]
  nlinarith [h1, h2]

/-- `24.2` is below `e ^ 3.3`. -/
private theorem exp_three_three_S1k : (242 / 10 : ℝ) ≤ Real.exp (33 / 10) := by
  have h1 : (27182818283 / 10 ^ 10 : ℝ) ^ 3 ≤ Real.exp (3 : ℝ) := exp_lower_S1k 3
  have h2 : (1 + 3 / 10 : ℝ) ≤ Real.exp (3 / 10) := by
    have := Real.add_one_le_exp (3 / 10)
    linarith
  have h3 : Real.exp (33 / 10 : ℝ) = Real.exp (3 : ℝ) * Real.exp (3 / 10) := by
    rw [← Real.exp_add]
    norm_num
  rw [h3]
  nlinarith [h1, h2]

/-- `log T ≤ 24.2` below the largest printed height. -/
private theorem log_le_S1k {T : ℝ} (hT : 0 < T) (h : T ≤ Real.exp (242 / 10)) :
    Real.log T ≤ 242 / 10 := by
  have := Real.log_le_log hT h
  rwa [Real.log_exp] at this

/-- `log log T ≤ 3.3` from `log T ≤ 24.2`. -/
private theorem loglog_le_S1k {T : ℝ} (hT : 1 < T) (h : Real.log T ≤ 242 / 10) :
    Real.log (Real.log T) ≤ 33 / 10 := by
  have h1 : Real.log (Real.log T) ≤ Real.log (242 / 10) :=
    Real.log_le_log (Real.log_pos hT) h
  have h2 : Real.log (242 / 10) ≤ 33 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact exp_three_three_S1k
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

/-- The count of the window `(T0, T1]` of either sign, against the Rosser count difference. -/
private theorem sigma1_count_S1k {T1 : ℝ} (hT10 : 1132491 ≤ T1)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ T1),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) ≤
      2 * (Task259.zeroCount (T1 + 1) - Task259.zeroCount 1132491) := by
  classical
  set g := fun ρ : {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1} =>
    (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) with hg
  have hQP : Task399.positiveZerosBelow 1132491 ⊆ Task399.positiveZerosBelow (T1 + 1) := by
    intro ρ hρ
    rw [Task399.mem_positiveZerosBelow] at hρ ⊢
    exact ⟨hρ.1, by linarith [hρ.2]⟩
  have hPsum : Task259.zeroCount (T1 + 1) = ∑ ρ ∈ Task399.positiveZerosBelow (T1 + 1), g ρ :=
    zeroCount_eq_sum_positiveZerosBelow_S1k _
  have hQsum : Task259.zeroCount 1132491 = ∑ ρ ∈ Task399.positiveZerosBelow 1132491, g ρ :=
    zeroCount_eq_sum_positiveZerosBelow_S1k _
  have hdiff : Task259.zeroCount (T1 + 1) - Task259.zeroCount 1132491 =
      ∑ ρ ∈ Task399.positiveZerosBelow (T1 + 1) \ Task399.positiveZerosBelow 1132491, g ρ := by
    have hsdiff := Finset.sum_sdiff
      (s₁ := Task399.positiveZerosBelow 1132491)
      (s₂ := Task399.positiveZerosBelow (T1 + 1)) (f := g) hQP
    rw [hPsum, hQsum]
    linarith [hsdiff]
  set A := s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ T1) with hA
  have hsplit : ∑ ρ ∈ A, g ρ = ∑ ρ ∈ A.filter (fun ρ => 0 < ρ.1.im), g ρ
      + ∑ ρ ∈ A.filter (fun ρ => ¬ 0 < ρ.1.im), g ρ :=
    (Finset.sum_filter_add_sum_filter_not A (fun ρ => 0 < ρ.1.im) (f := g)).symm
  have hnonneg : ∀ ρ ∈ Task399.positiveZerosBelow (T1 + 1) \ Task399.positiveZerosBelow 1132491,
      (0:ℝ) ≤ g ρ := fun ρ _ => by simp only [hg]; positivity
  -- the positive part sits in the difference
  have hpos : ∑ ρ ∈ A.filter (fun ρ => 0 < ρ.1.im), g ρ ≤
      ∑ ρ ∈ Task399.positiveZerosBelow (T1 + 1) \ Task399.positiveZerosBelow 1132491, g ρ := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hnonneg i hi)
    intro ρ hρ
    obtain ⟨hAρ, hpos⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hlt, hle⟩ := (Finset.mem_filter.mp hAρ).2
    simp only [not_le] at hlt
    obtain ⟨-, hle2⟩ := abs_le.mp hle
    have hmemP : ρ ∈ Task399.positiveZerosBelow (T1 + 1) :=
      Task399.mem_positiveZerosBelow.mpr ⟨hpos, by linarith⟩
    have hmemQ : ρ ∉ Task399.positiveZerosBelow 1132491 := by
      intro hQmem
      have hQ2 := Task399.mem_positiveZerosBelow.mp hQmem
      have hab : |ρ.1.im| = ρ.1.im := abs_of_pos hpos
      rw [hab] at hlt
      linarith [hQ2.2]
    exact Finset.mem_sdiff.mpr ⟨hmemP, hmemQ⟩
  -- the negative part maps to the same set by conjugation
  have hneg : ∑ ρ ∈ A.filter (fun ρ => ¬ 0 < ρ.1.im), g ρ ≤
      ∑ ρ ∈ Task399.positiveZerosBelow (T1 + 1) \ Task399.positiveZerosBelow 1132491, g ρ := by
    set B := (A.filter (fun ρ => ¬ 0 < ρ.1.im)).image stripZeroConjS1k with hB
    have hinj : ∀ b₁ ∈ A.filter (fun ρ => ¬ 0 < ρ.1.im),
        ∀ b₂ ∈ A.filter (fun ρ => ¬ 0 < ρ.1.im), stripZeroConjS1k b₁ = stripZeroConjS1k b₂ →
          b₁ = b₂ := fun b₁ _ b₂ _ hab => stripZeroConjS1k_injective hab
    have hsum : ∑ ρ ∈ A.filter (fun ρ => ¬ 0 < ρ.1.im), g ρ = ∑ ρ ∈ B, g ρ := by
      rw [hB, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hne : (ρ : ℂ) ≠ 1 := by
        intro h1
        have hlt1 := ρ.2.2.2
        rw [h1] at hlt1
        norm_num at hlt1
      simp only [hg, stripZeroConjS1k, Complex.conj_im]
      rw [analyticOrderNatAt_zeta_conj_S1k hne]
    rw [hsum]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => hnonneg i hi)
    intro ρ hρ
    rw [hB, Finset.mem_image] at hρ
    obtain ⟨b, hb, rfl⟩ := hρ
    obtain ⟨hAb, hb0⟩ := Finset.mem_filter.mp hb
    obtain ⟨hblt, hble⟩ := (Finset.mem_filter.mp hAb).2
    simp only [not_le] at hblt
    have hbne : b.1.im ≠ 0 := by
      intro h0
      rw [h0] at hblt
      simp only [abs_zero] at hblt
      linarith
    have hbneg : b.1.im < 0 := lt_of_le_of_ne (le_of_not_gt hb0) hbne
    have h1 : (1132491 : ℝ) < -b.1.im := by
      rw [abs_of_neg hbneg] at hblt
      linarith
    have h2 : -b.1.im ≤ T1 := by
      rw [abs_of_neg hbneg] at hble
      linarith
    have him : ((stripZeroConjS1k b : ℂ)).im = -b.1.im := by
      simp [stripZeroConjS1k]
    have hmemP : stripZeroConjS1k b ∈ Task399.positiveZerosBelow (T1 + 1) := by
      refine Task399.mem_positiveZerosBelow.mpr ⟨?_, ?_⟩
      · rw [him]; linarith
      · rw [him]; linarith
    have hmemQ : stripZeroConjS1k b ∉ Task399.positiveZerosBelow 1132491 := by
      intro hQmem
      have hQ2 := Task399.mem_positiveZerosBelow.mp hQmem
      rw [him] at hQ2
      linarith [hQ2.2]
    exact Finset.mem_sdiff.mpr ⟨hmemP, hmemQ⟩
  linarith [hsplit, hpos, hneg, hdiff]

/-- Display 2.52 and the Rosser window count: the middle piece of Lemma 2.6. -/
private theorem sigma1_generic_S1k {m : ℕ} {δ u X T1 N B sq : ℝ}
    (hδ : 0 < δ) (hu : 0 < u) (hX : 0 < X) (hsq : 0 < sq) (hsqX : sq ^ 2 ≤ X)
    (hT1 : T1 ≤ 3000000000000) (hT10 : 1132491 ≤ T1) (hN : 0 ≤ N)
    (hcount : Task259.zeroCount (T1 + 1) - Task259.zeroCount 1132491 ≤ N)
    (hB : 2 * (N * (1 + δ / 2) * (1 / sq)) ≤ B) :
    ∀ s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1},
      ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ T1),
        zeroSummand m δ u X ρ ≤ B := by
  intro s
  set A := s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ T1) with hA
  have hpt : ∀ ρ ∈ A, zeroSummand m δ u X ρ ≤
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
    intro ρ hρ
    have hle : |ρ.1.im| ≤ T1 := (Finset.mem_filter.mp hρ).2.2
    have habs : |(ρ : ℂ).im| ≤ 3000000000000 := by
      have h1 : |(ρ : ℂ).im| = |ρ.1.im| := rfl
      rw [h1, abs_le]
      obtain ⟨hle1, hle2⟩ := abs_le.mp hle
      constructor <;> linarith
    exact zeroSummand_half_le_S1k hδ hu hX ρ (verified_height_three_e12_S10 ρ habs)
  have hstep1 : ∑ ρ ∈ A, zeroSummand m δ u X ρ ≤
      ∑ ρ ∈ A, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) :=
    Finset.sum_le_sum hpt
  have hstep2 : ∑ ρ ∈ A, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) * (1 + δ / 2)
      * X ^ (-(1 / 2) : ℝ) = (∑ ρ ∈ A,
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
    rw [Finset.sum_mul, Finset.sum_mul]
  have hcnt := sigma1_count_S1k hT10 s
  have hrpow := rpow_neg_half_le_inv_S1k hX hsq hsqX
  have hC1 : (0 : ℝ) ≤ 1 + δ / 2 := by linarith
  have hsqinv : (0 : ℝ) ≤ 1 / sq := by positivity
  have h2N : (0 : ℝ) ≤ 2 * N := by linarith
  have hstep3 : (∑ ρ ∈ A, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) * (1 + δ / 2)
      * X ^ (-(1 / 2) : ℝ) ≤ (2 * N) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by
    have h2 : (∑ ρ ∈ A, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ)) ≤ 2 * N :=
      le_trans hcnt (by linarith)
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ (1 + δ / 2) * X ^ (-(1 / 2) : ℝ))
    calc (∑ ρ ∈ A, _) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ)
        = (∑ ρ ∈ A, _) * ((1 + δ / 2) * X ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ (2 * N) * ((1 + δ / 2) * X ^ (-(1 / 2) : ℝ)) := h3
      _ = (2 * N) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) := by ring
  have hstep4 : (2 * N) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ) ≤ (2 * N) * (1 + δ / 2) * (1 / sq) := by
    have h3 := mul_le_mul_of_nonneg_left hrpow (by positivity : (0:ℝ) ≤ (2 * N) * (1 + δ / 2))
    calc (2 * N) * (1 + δ / 2) * X ^ (-(1 / 2) : ℝ)
        = ((2 * N) * (1 + δ / 2)) * X ^ (-(1 / 2) : ℝ) := by ring
      _ ≤ ((2 * N) * (1 + δ / 2)) * (1 / sq) := h3
      _ = (2 * N) * (1 + δ / 2) * (1 / sq) := by ring
  calc ∑ ρ ∈ A, zeroSummand m δ u X ρ ≤ (2 * N) * (1 + δ / 2) * (1 / sq) :=
        le_trans hstep1 (le_trans (le_of_eq hstep2) (le_trans hstep3 hstep4))
    _ = 2 * (N * (1 + δ / 2) * (1 / sq)) := by ring
    _ ≤ B := hB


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
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  · have hB : envelopeB0HighBudgetS1k 58 = 2 / 10 ^ 6 := by
      norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4590 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hXeq : rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) =
        Real.exp (58 : ℝ) / (Real.exp (((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num [PrintedRow.deltaQ]
    have hsqX : ((3931334281155224561 / 1000000) : ℝ) ^ 2 ≤
        rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 58) (X := rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow))
        (δ := ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ)) : ℝ))
        (sq := ((3931334281155224561 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hsq : (0 : ℝ) < ((3931334281155224561 / 1000000) : ℝ) := by norm_num
    have hrpow := rpow_neg_half_le_inv_S1k hXpos hsq hsqX
    have hmain := sigma0_window_S1k (m := 61) (δ := ((4590 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4590 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow))
      (G := 1 + ((4590 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / ((3931334281155224561 / 1000000) : ℝ))
      hδ hu hXpos (by norm_num) (le_refl _) (by norm_num) hrpow
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491))
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · have hB : envelopeB0HighBudgetS1k 59 = 1 / 10 ^ 6 := by
      norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4589 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hXeq : rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) =
        Real.exp (59 : ℝ) / (Real.exp (((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num [PrintedRow.deltaQ]
    have hsqX : ((6481674451386944109 / 1000000) : ℝ) ^ 2 ≤
        rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 59) (X := rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow))
        (δ := ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ)) : ℝ))
        (sq := ((6481674451386944109 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hsq : (0 : ℝ) < ((6481674451386944109 / 1000000) : ℝ) := by norm_num
    have hrpow := rpow_neg_half_le_inv_S1k hXpos hsq hsqX
    have hmain := sigma0_window_S1k (m := 61) (δ := ((4589 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4589 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow))
      (G := 1 + ((4589 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / ((6481674451386944109 / 1000000) : ℝ))
      hδ hu hXpos (by norm_num) (le_refl _) (by norm_num) hrpow
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491))
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · have hB : envelopeB0HighBudgetS1k 60 = 1 / 10 ^ 6 := by
      norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4588 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ) := by norm_num
    have hXeq : rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) =
        Real.exp (60 : ℝ) / (Real.exp (((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num [PrintedRow.deltaQ]
    have hsqX : ((10686474537448126907 / 1000000) : ℝ) ^ 2 ≤
        rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 60) (X := rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow))
        (δ := ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ)) : ℝ))
        (sq := ((10686474537448126907 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hsq : (0 : ℝ) < ((10686474537448126907 / 1000000) : ℝ) := by norm_num
    have hrpow := rpow_neg_half_le_inv_S1k hXpos hsq hsqX
    have hmain := sigma0_window_S1k (m := 61) (δ := ((4588 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4588 / 10 ^ 12 / 61 : ℚ) : ℝ)) (X := rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow))
      (G := 1 + ((4588 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / ((10686474537448126907 / 1000000) : ℝ))
      hδ hu hXpos (by norm_num) (le_refl _) (by norm_num) hrpow
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491))
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    refine hmain.trans ?_
    norm_num
  · have hB : envelopeB0HighBudgetS1k 150 = 1 / 10 ^ 6 := by
      norm_num [envelopeB0HighBudgetS1k]
    rw [hB]
    have hδ : (0 : ℝ) < ((4685 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    have hu : (0 : ℝ) < ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ) := by norm_num
    have hXeq : rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) =
        Real.exp (150 : ℝ) / (Real.exp (((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ) : ℝ) * (1 + (((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hXpos : (0 : ℝ) < rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) := by
      rw [hXeq]
      refine div_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) ?_)
      norm_num [PrintedRow.deltaQ]
    have hsqX : ((186662098569917297354296356901635503281 / 1000000) : ℝ) ^ 2 ≤
        rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 150) (X := rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow))
        (δ := ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ)) : ℝ))
        (sq := ((186662098569917297354296356901635503281 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    have hsq : (0 : ℝ) < ((186662098569917297354296356901635503281 / 1000000) : ℝ) := by norm_num
    have hrpow := rpow_neg_half_le_inv_S1k hXpos hsq hsqX
    have hmain := sigma0_window_S1k (m := 64) (δ := ((4685 / 10 ^ 12 : ℚ) : ℝ))
      (u := ((4685 / 10 ^ 12 / 64 : ℚ) : ℝ)) (X := rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow))
      (G := 1 + ((4685 / 10 ^ 12 : ℚ) : ℝ) / 2) (Xm := 1 / ((186662098569917297354296356901635503281 / 1000000) : ℝ))
      hδ hu hXpos (by norm_num) (le_refl _) (by norm_num) hrpow
      (s.filter (fun ρ => |ρ.1.im| ≤ 1132491))
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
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
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hhigh <;> try omega
  · have hB : envelopeB1HighBudgetS1k 58 = 34692 / 10^6 := by norm_num [envelopeB1HighBudgetS1k]
    rw [hB]
    have hlog : Real.log ((20495459360 : ℝ) / (2 * π)) ≤ 109527961 / 5000000 :=
      log_height_le_S1k 20495459359 (275409 / 2500000) (109527961 / 5000000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hz1 : Task259.zeroCount (20495459360 : ℝ) ≤
        Task259.countMain (20495459360 : ℝ) + Task259.countRemainder (20495459360 : ℝ) :=
      zeroCount_le_countMain_add_S1k (by norm_num)
    have hm : Task259.countMain (20495459360 : ℝ) ≤
        (1 / (2 * π)) * 20495459360 * (109527961 / 5000000 - 1) + 7 / 8 :=
      countMain_le_S1k (by norm_num) hlog
    have hlogT : Real.log (20495459360 : ℝ) ≤ 242 / 10 :=
      log_le_S1k (by norm_num) (by linarith [height_le_exp_S1k])
    have hll : Real.log (Real.log (20495459360 : ℝ)) ≤ 33 / 10 :=
      loglog_le_S1k (by norm_num) hlogT
    have hr := countRemainder_le_S1k hlogT hll
    have hpi := inv_two_pi_le_S1k
    have hz0 : Task259.zeroCount 1132491 = 2001052 := (Task259.published_low_zero_data).2.1
    have hcount : Task259.zeroCount ((20495459359 : ℝ) + 1) - Task259.zeroCount 1132491 ≤ 34095536057743 / 500 := by
      norm_num only [Nat.cast_add, Nat.cast_one]
      have h1 : Task259.zeroCount (20495459360 : ℝ) - Task259.zeroCount 1132491 ≤
          (1 / (2 * π)) * 20495459360 * (109527961 / 5000000 - 1) + 7 / 8 + 637 / 100 - 2001052 := by
        linarith [hz1, hm, hr, hz0]
      have h2 : (1 / (2 * π)) * 20495459360 * (109527961 / 5000000 - 1) ≤
          (15915494309190 / 10 ^ 14) * 20495459360 * (109527961 / 5000000 - 1) := by
        have h3 : (0 : ℝ) ≤ 20495459360 * (109527961 / 5000000 - 1) := by norm_num
        nlinarith [hpi, h3]
      linarith [h1, h2]
    have hXeq : rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) =
        Real.exp (58 : ℝ) / (Real.exp ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ)) : ℝ) * (1 + ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hsqX : ((3931334281155224561 / 1000000) : ℝ) ^ 2 ≤ rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 58) (X := rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow))
        (δ := ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ)) : ℝ)) (sq := ((3931334281155224561 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    exact sigma1_generic_S1k (m := 61) (δ := ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ)) : ℝ))
      (X := rowEndpointX (⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow)) (T1 := 20495459359) (N := 34095536057743 / 500) (B := 34692 / 10^6) (sq := ((3931334281155224561 / 1000000) : ℝ))
      (by norm_num [PrintedRow.deltaQ]) (by norm_num [PrintedRow.uQ, PrintedRow.deltaQ])
      (by
        have h1 : (0 : ℝ) < ((3931334281155224561 / 1000000) : ℝ) ^ 2 := by norm_num
        linarith [hsqX])
      (by norm_num) hsqX (by norm_num) (by norm_num) (by norm_num) hcount
      (by norm_num [PrintedRow.deltaQ]) s
  · have hB : envelopeB1HighBudgetS1k 59 = 21046 / 10^6 := by norm_num [envelopeB1HighBudgetS1k]
    rw [hB]
    have hlog : Real.log ((20499925574 : ℝ) / (2 * π)) ≤ 219058101 / 10^7 :=
      log_height_le_S1k 20499925573 (11022407 / 10^8) (219058101 / 10^7) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hz1 : Task259.zeroCount (20499925574 : ℝ) ≤
        Task259.countMain (20499925574 : ℝ) + Task259.countRemainder (20499925574 : ℝ) :=
      zeroCount_le_countMain_add_S1k (by norm_num)
    have hm : Task259.countMain (20499925574 : ℝ) ≤
        (1 / (2 * π)) * 20499925574 * (219058101 / 10^7 - 1) + 7 / 8 :=
      countMain_le_S1k (by norm_num) hlog
    have hlogT : Real.log (20499925574 : ℝ) ≤ 242 / 10 :=
      log_le_S1k (by norm_num) (by linarith [height_le_exp_S1k])
    have hll : Real.log (Real.log (20499925574 : ℝ)) ≤ 33 / 10 :=
      loglog_le_S1k (by norm_num) hlogT
    have hr := countRemainder_le_S1k hlogT hll
    have hpi := inv_two_pi_le_S1k
    have hz0 : Task259.zeroCount 1132491 = 2001052 := (Task259.published_low_zero_data).2.1
    have hcount : Task259.zeroCount ((20499925573 : ℝ) + 1) - Task259.zeroCount 1132491 ≤ 68206643163857 / 1000 := by
      norm_num only [Nat.cast_add, Nat.cast_one]
      have h1 : Task259.zeroCount (20499925574 : ℝ) - Task259.zeroCount 1132491 ≤
          (1 / (2 * π)) * 20499925574 * (219058101 / 10^7 - 1) + 7 / 8 + 637 / 100 - 2001052 := by
        linarith [hz1, hm, hr, hz0]
      have h2 : (1 / (2 * π)) * 20499925574 * (219058101 / 10^7 - 1) ≤
          (15915494309190 / 10 ^ 14) * 20499925574 * (219058101 / 10^7 - 1) := by
        have h3 : (0 : ℝ) ≤ 20499925574 * (219058101 / 10^7 - 1) := by norm_num
        nlinarith [hpi, h3]
      linarith [h1, h2]
    have hXeq : rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) =
        Real.exp (59 : ℝ) / (Real.exp ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ)) : ℝ) * (1 + ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hsqX : ((6481674451386944109 / 1000000) : ℝ) ^ 2 ≤ rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 59) (X := rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow))
        (δ := ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ)) : ℝ)) (sq := ((6481674451386944109 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    exact sigma1_generic_S1k (m := 61) (δ := ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ)) : ℝ))
      (X := rowEndpointX (⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow)) (T1 := 20499925573) (N := 68206643163857 / 1000) (B := 21046 / 10^6) (sq := ((6481674451386944109 / 1000000) : ℝ))
      (by norm_num [PrintedRow.deltaQ]) (by norm_num [PrintedRow.uQ, PrintedRow.deltaQ])
      (by
        have h1 : (0 : ℝ) < ((6481674451386944109 / 1000000) : ℝ) ^ 2 := by norm_num
        linarith [hsqX])
      (by norm_num) hsqX (by norm_num) (by norm_num) (by norm_num) hcount
      (by norm_num [PrintedRow.deltaQ]) s
  · have hB : envelopeB1HighBudgetS1k 60 = 12768 / 10^6 := by norm_num [envelopeB1HighBudgetS1k]
    rw [hB]
    have hlog : Real.log ((20504393736 : ℝ) / (2 * π)) ≤ 5476507 / 250000 :=
      log_height_le_S1k 20504393735 (1378557 / 12500000) (5476507 / 250000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hz1 : Task259.zeroCount (20504393736 : ℝ) ≤
        Task259.countMain (20504393736 : ℝ) + Task259.countRemainder (20504393736 : ℝ) :=
      zeroCount_le_countMain_add_S1k (by norm_num)
    have hm : Task259.countMain (20504393736 : ℝ) ≤
        (1 / (2 * π)) * 20504393736 * (5476507 / 250000 - 1) + 7 / 8 :=
      countMain_le_S1k (by norm_num) hlog
    have hlogT : Real.log (20504393736 : ℝ) ≤ 242 / 10 :=
      log_le_S1k (by norm_num) (by linarith [height_le_exp_S1k])
    have hll : Real.log (Real.log (20504393736 : ℝ)) ≤ 33 / 10 :=
      loglog_le_S1k (by norm_num) hlogT
    have hr := countRemainder_le_S1k hlogT hll
    have hpi := inv_two_pi_le_S1k
    have hz0 : Task259.zeroCount 1132491 = 2001052 := (Task259.published_low_zero_data).2.1
    have hcount : Task259.zeroCount ((20504393735 : ℝ) + 1) - Task259.zeroCount 1132491 ≤ 3411111050179 / 50 := by
      norm_num only [Nat.cast_add, Nat.cast_one]
      have h1 : Task259.zeroCount (20504393736 : ℝ) - Task259.zeroCount 1132491 ≤
          (1 / (2 * π)) * 20504393736 * (5476507 / 250000 - 1) + 7 / 8 + 637 / 100 - 2001052 := by
        linarith [hz1, hm, hr, hz0]
      have h2 : (1 / (2 * π)) * 20504393736 * (5476507 / 250000 - 1) ≤
          (15915494309190 / 10 ^ 14) * 20504393736 * (5476507 / 250000 - 1) := by
        have h3 : (0 : ℝ) ≤ 20504393736 * (5476507 / 250000 - 1) := by norm_num
        nlinarith [hpi, h3]
      linarith [h1, h2]
    have hXeq : rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) =
        Real.exp (60 : ℝ) / (Real.exp ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ)) : ℝ) * (1 + ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hsqX : ((10686474537448126907 / 1000000) : ℝ) ^ 2 ≤ rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 60) (X := rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow))
        (δ := ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ)) : ℝ)) (sq := ((10686474537448126907 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    exact sigma1_generic_S1k (m := 61) (δ := ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ)) : ℝ))
      (X := rowEndpointX (⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow)) (T1 := 20504393735) (N := 3411111050179 / 50) (B := 12768 / 10^6) (sq := ((10686474537448126907 / 1000000) : ℝ))
      (by norm_num [PrintedRow.deltaQ]) (by norm_num [PrintedRow.uQ, PrintedRow.deltaQ])
      (by
        have h1 : (0 : ℝ) < ((10686474537448126907 / 1000000) : ℝ) ^ 2 := by norm_num
        linarith [hsqX])
      (by norm_num) hsqX (by norm_num) (by norm_num) (by norm_num) hcount
      (by norm_num [PrintedRow.deltaQ]) s
  · have hB : envelopeB1HighBudgetS1k 150 = 1 / 10^6 := by norm_num [envelopeB1HighBudgetS1k]
    rw [hB]
    have hlog : Real.log ((21029543984 : ℝ) / (2 * π)) ≤ 54828293 / 2500000 :=
      log_height_le_S1k 21029543983 (11732633 / 10^8) (54828293 / 2500000) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
    have hz1 : Task259.zeroCount (21029543984 : ℝ) ≤
        Task259.countMain (21029543984 : ℝ) + Task259.countRemainder (21029543984 : ℝ) :=
      zeroCount_le_countMain_add_S1k (by norm_num)
    have hm : Task259.countMain (21029543984 : ℝ) ≤
        (1 / (2 * π)) * 21029543984 * (54828293 / 2500000 - 1) + 7 / 8 :=
      countMain_le_S1k (by norm_num) hlog
    have hlogT : Real.log (21029543984 : ℝ) ≤ 242 / 10 :=
      log_le_S1k (by norm_num) (by linarith [height_le_exp_S1k])
    have hll : Real.log (Real.log (21029543984 : ℝ)) ≤ 33 / 10 :=
      loglog_le_S1k (by norm_num) hlogT
    have hr := countRemainder_le_S1k hlogT hll
    have hpi := inv_two_pi_le_S1k
    have hz0 : Task259.zeroCount 1132491 = 2001052 := (Task259.published_low_zero_data).2.1
    have hcount : Task259.zeroCount ((21029543983 : ℝ) + 1) - Task259.zeroCount 1132491 ≤ 70054194050669 / 1000 := by
      norm_num only [Nat.cast_add, Nat.cast_one]
      have h1 : Task259.zeroCount (21029543984 : ℝ) - Task259.zeroCount 1132491 ≤
          (1 / (2 * π)) * 21029543984 * (54828293 / 2500000 - 1) + 7 / 8 + 637 / 100 - 2001052 := by
        linarith [hz1, hm, hr, hz0]
      have h2 : (1 / (2 * π)) * 21029543984 * (54828293 / 2500000 - 1) ≤
          (15915494309190 / 10 ^ 14) * 21029543984 * (54828293 / 2500000 - 1) := by
        have h3 : (0 : ℝ) ≤ 21029543984 * (54828293 / 2500000 - 1) := by norm_num
        nlinarith [hpi, h3]
      linarith [h1, h2]
    have hXeq : rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) =
        Real.exp (150 : ℝ) / (Real.exp ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ)) : ℝ) * (1 + ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
      unfold rowEndpointX PrintedRow.threshold PrintedRow.uQ PrintedRow.deltaQ
      norm_num
    have hsqX : ((186662098569917297354296356901635503281 / 1000000) : ℝ) ^ 2 ≤ rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow) := by
      refine sq_sq_le_rowEndpoint_S1k (L := 150) (X := rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow))
        (δ := ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ)) : ℝ)) (sq := ((186662098569917297354296356901635503281 / 1000000) : ℝ)) ?_ ?_ ?_ hXeq ?_
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
      · norm_num [PrintedRow.deltaQ]
      · norm_num [PrintedRow.uQ, PrintedRow.deltaQ]
    exact sigma1_generic_S1k (m := 64) (δ := ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ)) : ℝ)) (u := ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ)) : ℝ))
      (X := rowEndpointX (⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow)) (T1 := 21029543983) (N := 70054194050669 / 1000) (B := 1 / 10^6) (sq := ((186662098569917297354296356901635503281 / 1000000) : ℝ))
      (by norm_num [PrintedRow.deltaQ]) (by norm_num [PrintedRow.uQ, PrintedRow.deltaQ])
      (by
        have h1 : (0 : ℝ) < ((186662098569917297354296356901635503281 / 1000000) : ℝ) ^ 2 := by norm_num
        linarith [hsqX])
      (by norm_num) hsqX (by norm_num) (by norm_num) (by norm_num) hcount
      (by norm_num [PrintedRow.deltaQ]) s


/-! ### The third band `Sigma2`: the two in-tree forms of display 2.28

`smoothingG_norm_higher_im` (the form used by the accepted route) gives the factor
`(e^u + 1) / (e^u - 1)`, about `2 / u`, against the power `|Im| ^ (-(m + 1))`, while
`smoothingG_norm_higher_re` at real part one half gives the factor `2 / (e^(u/2) + 1)`, at most
one, against the power `|Im| ^ (-m)`. The second is the smaller of the two below `|Im| = 2 / u`
and the first above it, so splitting the third band at a rational `Z` near `2 / u` and applying
the Rosser window bound of display 2.41 to each piece recovers a factor `1.276` over the
Cauchy-Schwarz constant `lambdaHigher` of Lemma 3.1, which is what the printed budgets of rows
58, 59 and 60 need (the accepted route misses them by `1.16195`). -/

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

#print axioms envelope_sigma0_high_S1k
#print axioms envelope_sigma1_high_S1k
#print axioms envelope_sigma2_high_S1k
#print axioms envelope_pieces_sum_high_S1k
#print axioms endpoint_low_height_envelope_high_split_S1k

end LeanLab.KadiriLumley2014.Task92
