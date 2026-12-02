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
import LeanLab.HelfgottMajor.Feed1122ZetaLowBox

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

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
        Real.exp (58 : ℝ) / (Real.exp ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).uQ : ℚ)) : ℝ) *
          (1 + ((((⟨58, 61, 4590, 20495459359, 93, 4514, 1920768795⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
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
        Real.exp (59 : ℝ) / (Real.exp ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).uQ : ℚ)) : ℝ) *
          (1 + ((((⟨59, 61, 4589, 20499925573, 93, 4522, 1946282821⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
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
        Real.exp (60 : ℝ) / (Real.exp ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).uQ : ℚ)) : ℝ) *
          (1 + ((((⟨60, 61, 4588, 20504393735, 93, 4527, 1966196911⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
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
        Real.exp (150 : ℝ) / (Real.exp ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).uQ : ℚ)) : ℝ) *
          (1 + ((((⟨150, 64, 4685, 21029543983, 96, 4641, 2442159714⟩ : PrintedRow).deltaQ : ℚ)) : ℝ))) := by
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

/-- LEAF: page 9 Lemma 2.6, displays 2.56 to 2.58, Sigma2: the zeros with absolute ordinate above
the printed T1 of the row and at most H = 3.061e10 contribute at most B2 X^(-1/2) with B2 from S2
of display 2.41 and display 2.28. Rows 58, 59, 60 and 150 of Table 2 on page 13.
Class HARD. -/
theorem envelope_sigma2_high_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2HighBudgetS1k r.logIndex := by
  sorry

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
