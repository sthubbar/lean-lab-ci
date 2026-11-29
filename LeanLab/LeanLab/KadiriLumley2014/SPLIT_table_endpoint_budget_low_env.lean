/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, pages 8 and 9 Lemma 2.6 displays 2.50 to 2.58,
page 9 Theorem 2.7 display 2.64 and Table 2 on page 13. Second SPLIT of table_endpoint_budget_low
from SPLIT_table_endpoint_budget.lean, ROUTE BURST S1 burst-20261127, unit S1-05 p3, the analogue
for the sixteen rows of log index at most 57 of step tablehighd of burst-20261124.
The first split bounds the zeros up to H = 3.061e10 by their actual sum, a step the paper does
not take. This file uses instead the paper's own envelope for that range, Sigma0 + Sigma1 +
Sigma2 of Lemma 2.6 bounded by (B0 + B1 + B2) X^(-1/2), and the zeros above H through the
Platt and Trudgian height 3e12 as in SPLIT_endpoint_high_height_zero_tail_low.lean. The numeric
check of display 2.64 with these budgets is PROVED here for all sixteen rows, with certified
rational margins 0.0026 at row 45 up to 0.0211 at row 57, in units of (e^u - 1) X.
Uncertified inputs: the envelope values envelope_low at point iii of
notes/burst-20261115/scripts/actualzeros_rows/row_00.json to row_15.json.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_endpoint_high_height_zero_tail_low

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

/-- Per row budget for the Lemma 2.6 envelope (B0 + B1 + B2) X^(-1/2) of the zeros of ordinate
at most H = 3.061e10, the sixteen rows of log index at most 57 of Table 2 on page 13; data only,
the uncertified falsifier values envelope_low at point iii in
notes/burst-20261115/scripts/actualzeros_rows/row_00.json to row_15.json, rounded up at the fifth
decimal and raised by 1e-5. -/
noncomputable def lowRowEnvelopeBudgetS1k : ℕ → ℝ
  | 0 => 0.87365 | 43 => 0.86243 | 44 => 0.87728 | 45 => 0.87370
  | 46 => 0.86170 | 47 => 0.82114 | 48 => 0.80417 | 49 => 0.82689
  | 50 => 0.78883 | 51 => 0.70380 | 52 => 0.55704 | 53 => 0.38332
  | 54 => 0.24688 | 55 => 0.15243 | 56 => 0.09459 | 57 => 0.05741
  | _ => 0

/-- The envelope budget is nonnegative on every Table 2 row of log index at most 57. -/
theorem lowRowEnvelopeBudgetS1k_nonneg {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) : 0 ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  all_goals
    simp only [lowRowEnvelopeBudgetS1k]
    norm_num

/-- LEAF: pages 8 and 9 Lemma 2.6, displays 2.50 to 2.58, for the sixteen rows of log index at
most 57 of Table 2 on page 13: the zeros with ordinate at most H = 3.061e10 contribute at most
(B0 + B1 + B2) X^(-1/2), with B0 = S02 of display 2.51 from N0 = 2001052, B1 = S12 of display
2.54 with the Rosser upper count at the printed T1 of the row, and B2 of display 2.58 from S2 of
display 2.41 with the printed sigma of the row, using Theorem 2.4 a, b and c with H = 3.061e10
and the bounds 2.25 and 2.28. The sibling of endpoint_low_height_envelope_high_S10 for rows 58 to
150. Uncertified mpmath envelope 0.873634 at log 4e18, 0.873689 at row 45, 0.057392 at row 57.
Class HARD. -/
theorem endpoint_low_height_envelope_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
  -- Approach 1: empty filter reduces to budget nonnegativity.
  obtain ⟨_hδ, _hu, _hu2⟩ := row_reals_S10f hr
  have hth : 0 < r.threshold := by
    unfold PrintedRow.threshold
    split_ifs
    · norm_num [evenBase]
    · exact Real.exp_pos _
  have hX : 0 ≤ rowEndpointX r := by
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hB := lowRowEnvelopeBudgetS1k_nonneg hr hlow
  set t := s.filter (fun ρ => |ρ.1.im| ≤ 30610000000) with ht
  have _hnn : ∀ ρ ∈ t, 0 ≤ zeroSummand r.m (r.deltaQ : ℝ) (r.uQ : ℝ) (rowEndpointX r) ρ :=
    fun ρ _ => zeroSummand_nonneg r.m (r.deltaQ : ℝ) (r.uQ : ℝ) hX ρ
  by_cases he : t = ∅
  · rw [he, sum_empty]
    exact hB
  -- Approach 2: reduce to Sigma0 + Sigma1 + Sigma2 as in SPLIT_envelope_low_pieces;
  -- those three leaves envelope_sigma0_low_S1k, envelope_sigma1_low_S1k, envelope_sigma2_low_S1k
  -- are still open HARD sorries, and this file cannot import that split without a cycle.
  -- Approach 3: Task259.lemma2_6_positive is the paper Lemma 2.6 envelope for the full zeroError,
  -- still a sorry CONDITIONAL ON VerifiedHeight, LowZeroData, RosserCountBound, DensityBound and
  -- Lemma25Bounds; even if closed it would not by itself give the low-height band versus
  -- lowRowEnvelopeBudgetS1k without the Sigma0/1/2 cut and a certified numeric comparison.
  -- Searches: LeanSearch for zeta-zero height sums and finite-subset bounds; Loogle for
  -- Finset.sum_le_sum, Real.rpow_le_rpow_of_exponent_le, riemannZeta Zero; Mathlib has
  -- RiemannHypothesis as a Prop and no zero enumeration to height 3.061e10.
  -- Lab search: ZeroBounds259.lemma2_6_positive sorry; G92.smoothingG_norm_half PROVED for the
  -- pointwise half-line bound behind display 2.52, not the summed envelope.
  clear he _hnn hX hth _hδ _hu _hu2 hB
  sorry

/-- budget_from_facts_S10e of PROVE_table_numeric_env_high.lean with u at least 2^(-k) for a
per row k in place of 2^(-34). -/
theorem budget_from_facts_k_S1k {δ u X L s c B R K : ℝ} {n k : ℕ} (hLn : L = n)
    (hXeq : X = Real.exp L / (Real.exp u * (1 + δ))) (hδ0 : 0 ≤ δ) (hu34 : 1 / 2 ^ k ≤ u)
    (hu1 : u < 1) (hs0 : 0 < s) (hsX : s ^ 2 * (1 + δ) ≤ (2718 / 1000) ^ n * (1 - u))
    (hell : 0 < L - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) (hR0 : 0 ≤ R) (hR : R ≤ c)
    (hK : 0 ≤ K)
    (hnum : K / (u * s) + 2 * (1 + δ) * L * c / (L - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + δ / 2 - B) :
    K * Real.sqrt X + tailCoefficient δ u X * R + u / (2 * X) <
      (Real.exp u - 1) * X * (1 + δ / 2 - B) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu34
  have hden : 0 < Real.exp u * (1 + δ) := by positivity
  have hthr : Real.exp u * X * (1 + δ) = Real.exp L := by
    rw [hXeq]
    field_simp
  have hX0 : 0 < X := by rw [hXeq]; positivity
  have hE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hlogX : Real.log X = L - u - Real.log (1 + δ) := by
    rw [hXeq, Real.log_div (Real.exp_pos L).ne' hden.ne', Real.log_mul (Real.exp_pos u).ne'
      (by positivity), Real.log_exp, Real.log_exp]
    ring
  have hlog1 : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + δ)
    linarith
  have hlogu : -((k : ℝ) * Real.log 2) ≤ Real.log u := by
    have h1 : Real.log ((1 : ℝ) / 2 ^ k) ≤ Real.log u := Real.log_le_log (by positivity) hu34
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogE : Real.log u ≤ Real.log (Real.exp u - 1) := Real.log_le_log hu0 hE
  have hl2 := Real.log_two_lt_d9
  have hk2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left (by norm_num at hl2 ⊢; linarith) (Nat.cast_nonneg k)
  have hlog : L - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10) ≤ Real.log (X * (Real.exp u - 1)) := by
    rw [Real.log_mul hX0.ne' (by linarith), hlogX]
    norm_num at hl2 hk2 ⊢
    linarith
  have hsX' : s ^ 2 ≤ X := by
    have he1 : Real.exp u ≤ 1 / (1 - u) :=
      Real.exp_bound_div_one_sub_of_interval hu0.le hu1
    have he2 : (2718 / 1000 : ℝ) ^ n ≤ Real.exp L := by
      rw [hLn, ← Real.exp_one_pow]
      apply pow_le_pow_left₀ (by norm_num)
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    have h1u : 0 < 1 - u := by linarith
    have hs2 : (0 : ℝ) ≤ s ^ 2 * (1 + δ) := by positivity
    have h3 : s ^ 2 * (1 + δ) * Real.exp u ≤ s ^ 2 * (1 + δ) * (1 / (1 - u)) :=
      mul_le_mul_of_nonneg_left he1 hs2
    have h2 : s ^ 2 * (1 + δ) * (1 / (1 - u)) ≤ Real.exp L := by
      rw [mul_one_div, div_le_iff₀ h1u]
      nlinarith [mul_le_mul_of_nonneg_right he2 h1u.le]
    have hfin : s ^ 2 * (Real.exp u * (1 + δ)) ≤ X * (Real.exp u * (1 + δ)) := by
      nlinarith
    exact le_of_mul_le_mul_right hfin hden
  exact budget_generic_S10e hK hu0 hδ0 hs0 hsX' hthr hell hlog
    (by rw [hLn]; positivity) hR0 hR hnum



/-- Per row form of the envelope numeric check for rows of log index 43 to 57, from rational facts about
one row of Table 2 on page 13; the zero budget is lowRowEnvelopeBudgetS1k plus 4e-5. -/
theorem numeric_env_low_of_row_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex ≠ 0)
    (k : ℕ) (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ k ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hell : 0 < (r.logIndex : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10))
    (hB : lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * r.logIndex * c /
          ((r.logIndex : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - bQ) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000)) := by
  have hs := table_small_steps r hr
  have hrt := tableTwo_rounding_arithmetic r hr
  have hrat := tail_ratio_le_of_rat_S10e r.m (r.aQ + 1 / 10000) c hratio
  push_cast at hrat
  have hR0 : 0 ≤ tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t) := by
    have ha0 : (0 : ℝ) ≤ (r.aQ : ℝ) + 1 / 10000 := by
      have : (0 : ℝ) ≤ ((r.aQ : ℚ) : ℝ) := by exact_mod_cast hrt.1.2.2.2.1
      linarith
    have ha2 : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hrt.1.2.2.2.2.1
      push_cast at this
      exact this
    exact (tailMass_ratio_bounds r.m ha0 ha2).1
  have hXeq : rowEndpointX r =
      Real.exp (r.logIndex : ℝ) / (Real.exp (r.uQ : ℝ) * (1 + (r.deltaQ : ℝ))) := by
    unfold rowEndpointX PrintedRow.threshold
    rw [if_neg hL0]
  have hKeq : (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = ((205022 / 10 ^ 8 : ℚ) : ℝ) := by norm_num
  rw [mul_div_assoc, hKeq]
  have f1 : (1 : ℝ) / 2 ^ k ≤ (r.uQ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hu34
    push_cast at this
    exact this
  have f2 : (r.uQ : ℝ) < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hu1
    push_cast at this
    exact this
  have f3 : (s : ℝ) ^ 2 * (1 + (r.deltaQ : ℝ)) ≤
      (2718 / 1000 : ℝ) ^ r.logIndex * (1 - (r.uQ : ℝ)) := by
    have := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at this
    exact this
  have f4 : 0 < (r.logIndex : ℝ) - (r.uQ : ℝ) - (r.deltaQ : ℝ) -
      (k : ℝ) * (6931471808 / 10 ^ 10) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hell
    push_cast at this
    exact this
  have f5 : (0 : ℝ) ≤ (r.deltaQ : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).mpr hs.1.le
    push_cast at this
    exact this
  have f6 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  refine budget_from_facts_k_S1k (k := k) (δ := (r.deltaQ : ℝ)) (u := (r.uQ : ℝ)) (s := (s : ℝ))
    (c := (c : ℝ)) (L := (r.logIndex : ℝ)) (n := r.logIndex) rfl hXeq
    f5 f1 f2 f6 f3 f4 hR0 hrat (by norm_num) ?_
  rw [hB]
  have h := (Rat.cast_lt (K := ℝ)).mpr hnum
  push_cast at h ⊢
  linarith

/-- Per row form of the envelope numeric check for the first row of Table 2 on page 13, threshold 4 10^18,
from rational facts about the row; L = log (4 10^18) enters through log_evenBase_bounds_S1k. -/
theorem numeric_env_row0_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hL0 : r.logIndex = 0)
    (k : ℕ) (c s bQ : ℚ) (hs0 : 0 < s)
    (hratio : 2 * (∑ k ∈ range (r.m + 1), (-1 : ℚ) ^ k *
        ((r.m.factorial / (k.factorial * (r.m - k).factorial) : ℕ) : ℚ) *
        ((r.aQ + 1 / 10000) ^ (r.m + k + 1) / ((r.m + k + 1 : ℕ) : ℚ))) *
        ((2 * r.m + 1).factorial : ℚ) ≤ c * (r.m.factorial : ℚ) ^ 2)
    (hu34 : 1 / 2 ^ k ≤ r.uQ) (hu1 : r.uQ < 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hell : 0 < 61 * (6931471803 / 10 ^ 10 : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10))
    (hB : lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 = (bQ : ℝ))
    (hnum : (205022 / 10 ^ 8 : ℚ) / (r.uQ * s) +
        2 * (1 + r.deltaQ) * (62 * (6931471808 / 10 ^ 10)) * c /
          (61 * (6931471803 / 10 ^ 10 : ℚ) - r.uQ - r.deltaQ - (k : ℚ) * (6931471808 / 10 ^ 10)) +
        1 / (2 * s ^ 4) < 1 + r.deltaQ / 2 - bQ) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 -
          (lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000)) := by
  have hs := table_small_steps r hr
  have hrt := tableTwo_rounding_arithmetic r hr
  have hrat := tail_ratio_le_of_rat_S10e r.m (r.aQ + 1 / 10000) c hratio
  push_cast at hrat
  have hR0 : 0 ≤ tailMass r.m ((r.aQ : ℝ) + 1 / 10000) / (∫ t in (0 : ℝ)..1, weight r.m t) := by
    have ha0 : (0 : ℝ) ≤ (r.aQ : ℝ) + 1 / 10000 := by
      have : (0 : ℝ) ≤ ((r.aQ : ℚ) : ℝ) := by exact_mod_cast hrt.1.2.2.2.1
      linarith
    have ha2 : (r.aQ : ℝ) + 1 / 10000 ≤ 1 / 2 := by
      have := (Rat.cast_le (K := ℝ)).mpr hrt.1.2.2.2.2.1
      push_cast at this
      exact this
    exact (tailMass_ratio_bounds r.m ha0 ha2).1
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := hR0.trans hrat
  set δ : ℝ := (r.deltaQ : ℝ) with hδdef
  set u : ℝ := (r.uQ : ℝ) with hudef
  set L : ℝ := Real.log ((evenBase : ℕ) : ℝ) with hLdef
  have hEB : (0 : ℝ) < ((evenBase : ℕ) : ℝ) := by norm_num [evenBase]
  have hXeq : rowEndpointX r = Real.exp L / (Real.exp u * (1 + δ)) := by
    unfold rowEndpointX PrintedRow.threshold
    rw [if_pos hL0, hLdef, Real.exp_log hEB]
  have f1 : (1 : ℝ) / 2 ^ k ≤ u := by
    have := (Rat.cast_le (K := ℝ)).mpr hu34
    push_cast at this
    exact this
  have f2 : u < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hu1
    push_cast at this
    exact this
  have f3 : (s : ℝ) ^ 2 * (1 + δ) ≤ 4 * 10 ^ 18 * (1 - u) := by
    have := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at this
    exact this
  have f4 : 0 < 61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10) := by
    have := (Rat.cast_lt (K := ℝ)).mpr hell
    push_cast at this
    exact this
  have f5 : (0 : ℝ) ≤ δ := by
    have := (Rat.cast_le (K := ℝ)).mpr hs.1.le
    push_cast at this
    exact this
  have f6 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs0
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) f1
  have hden : 0 < Real.exp u * (1 + δ) := by positivity
  set X := rowEndpointX r with hXdef
  have hthr : Real.exp u * X * (1 + δ) = Real.exp L := by
    rw [hXeq]
    field_simp
  have hX0 : 0 < X := by rw [hXeq]; positivity
  have hE : u ≤ Real.exp u - 1 := by linarith [Real.add_one_le_exp u]
  have hlogX : Real.log X = L - u - Real.log (1 + δ) := by
    rw [hXeq, Real.log_div (Real.exp_pos L).ne' hden.ne', Real.log_mul (Real.exp_pos u).ne'
      (by positivity), Real.log_exp, Real.log_exp]
    ring
  have hlog1 : Real.log (1 + δ) ≤ δ := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + δ)
    linarith
  have hlogu : -((k : ℝ) * Real.log 2) ≤ Real.log u := by
    have h1 : Real.log ((1 : ℝ) / 2 ^ k) ≤ Real.log u := Real.log_le_log (by positivity) f1
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogE : Real.log u ≤ Real.log (Real.exp u - 1) := Real.log_le_log hu0 hE
  have hl2 := Real.log_two_lt_d9
  have hk2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * (6931471808 / 10 ^ 10) :=
    mul_le_mul_of_nonneg_left (by norm_num at hl2 ⊢; linarith) (Nat.cast_nonneg k)
  have hLb := log_evenBase_bounds_S1k
  rw [← hLdef] at hLb
  have hlog : 61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10) ≤
      Real.log (X * (Real.exp u - 1)) := by
    rw [Real.log_mul hX0.ne' (by linarith), hlogX]
    norm_num at hl2 hLb hk2 ⊢
    linarith
  have hsX' : (s : ℝ) ^ 2 ≤ X := by
    have he1 : Real.exp u ≤ 1 / (1 - u) :=
      Real.exp_bound_div_one_sub_of_interval hu0.le f2
    have he2 : (4 * 10 ^ 18 : ℝ) = Real.exp L := by
      rw [hLdef, Real.exp_log hEB]; norm_num [evenBase]
    have h1u : 0 < 1 - u := by linarith
    have hs2 : (0 : ℝ) ≤ (s : ℝ) ^ 2 * (1 + δ) := by positivity
    have h3 : (s : ℝ) ^ 2 * (1 + δ) * Real.exp u ≤ (s : ℝ) ^ 2 * (1 + δ) * (1 / (1 - u)) :=
      mul_le_mul_of_nonneg_left he1 hs2
    have h2 : (s : ℝ) ^ 2 * (1 + δ) * (1 / (1 - u)) ≤ Real.exp L := by
      rw [mul_one_div, div_le_iff₀ h1u, ← he2]
      linarith
    have hfin : (s : ℝ) ^ 2 * (Real.exp u * (1 + δ)) ≤ X * (Real.exp u * (1 + δ)) := by
      nlinarith
    exact le_of_mul_le_mul_right hfin hden
  have hKeq : (2.05022 * 10 ^ (-3 : ℤ) : ℝ) = ((205022 / 10 ^ 8 : ℚ) : ℝ) := by norm_num
  rw [mul_div_assoc, hKeq]
  refine budget_generic_S10e (K := ((205022 / 10 ^ 8 : ℚ) : ℝ)) (by norm_num) hu0 f5 f6 hsX'
    hthr f4 hlog (by linarith) hR0 hrat ?_
  rw [hB]
  have h := (Rat.cast_lt (K := ℝ)).mpr hnum
  push_cast at h
  have hmono : 2 * (1 + δ) * L * (c : ℝ) /
        (61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) ≤
      2 * (1 + δ) * (62 * (6931471808 / 10 ^ 10)) * (c : ℝ) /
        (61 * (6931471803 / 10 ^ 10 : ℝ) - u - δ - (k : ℝ) * (6931471808 / 10 ^ 10)) := by
    apply div_le_div_of_nonneg_right _ f4.le
    have : L ≤ 62 * (6931471808 / 10 ^ 10 : ℝ) := hLb.2.le
    have h1d : (0 : ℝ) ≤ 2 * (1 + δ) := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h1d) hc0
  norm_num at h hmono ⊢
  linarith

/-- Page 9 display 2.64 at the row endpoint with the zero sum replaced by the envelope budget and
4e-5 for the zeros above H, for the sixteen rows of log index at most 57 of Table 2 on page 13.
PROVED, certified margins 0.0026 to 0.0211 in units of (e^u - 1) X. -/
theorem endpoint_budget_numeric_env_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - (lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000)) := by
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · exact numeric_env_row0_S1k hr' rfl 28 (15917 / 500000) 1999000000 (87369 / 100000)
      (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 28 (1327 / 40000) 2169000000
      (86247 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 28 (3273 / 100000) 3576000000
      (21933 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 29 (34183 / 1000000) 5896000000
      (43687 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 30 (18351 / 500000) 9721000000
      (43087 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 31 (22171 / 500000) 16020000000
      (41059 / 50000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 31 (49011 / 1000000) 26420000000
      (80421 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 32 (45823 / 1000000) 43560000000
      (82693 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 33 (55139 / 1000000) 71810000000
      (78887 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 33 (77081 / 1000000) 118400000000
      (4399 / 6250) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (7319 / 62500) 195200000000
      (13927 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (165979 / 1000000) 321800000000
      (1198 / 3125) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (206809 / 1000000) 530500000000
      (6173 / 25000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (118191 / 500000) 874700000000
      (15247 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (128067 / 500000) 1442000000000
      (9463 / 100000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)
  · exact numeric_env_low_of_row_S1k hr' (by decide) 34 (135117 / 500000) 2377000000000
      (1149 / 20000) (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by simp [lowRowEnvelopeBudgetS1k]; norm_num) (by decide +kernel)

/-- Per row form of the bound 4e-5 on the zeros above 3.061e10 for rows of log index 43 to 57, from rational facts. -/
theorem low_row_tail4_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hL0 : r.logIndex ≠ 0) (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs1 : 1 ≤ s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ (2718 / 1000) ^ r.logIndex * (1 - r.uQ))
    (hmidN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000)
    (htopN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (3000000000000 : ℚ) ^ r.m) ≤ 1 / 100000)
    (Z : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ Z.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsq : (s : ℝ) ^ 2 ≤ rowEndpointX r := by
    refine sq_le_endpoint_S10f hL0 hδ.le hu (by linarith) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at h ⊢
    linarith
  have hX1 := one_le_endpoint_of_sq_S1k hsR hsq
  have hmid := mid_numeric_of_row_S10f hr hL0 q j s hq hj (by linarith) hQ hj2 hsX hmidN
  have htop := top_numeric_of_row_S10f hr q j hq hj hQ hj2 htopN
  exact high_tail_of_facts_S1k hr hlow hX1 hmid htop Z

/-- Per row form of the bound 4e-5 on the zeros above 3.061e10 for the first row of Table 2, threshold 4 10^18. -/
theorem row0_tail4_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hL0 : r.logIndex = 0) (q j s : ℚ) (hq : 0 ≤ q) (hj : 0 < j) (hs1 : 1 ≤ s)
    (hQ : ((1 + r.deltaQ) ^ (2 * r.m + 3) - 1) / (r.deltaQ * (2 * r.m + 3)) ≤ q ^ 2)
    (hj2 : j ^ 2 ≤ 2 * r.m + 1)
    (hsX : s ^ 2 * (1 + r.deltaQ) ≤ 4 * 10 ^ 18 * (1 - r.uQ))
    (hmidN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (30610000000 : ℚ) ^ r.m) * (1 / s) ≤ 1 / 100000)
    (htopN : q * ((2 * r.m + 1).factorial : ℚ) / ((r.m.factorial : ℚ) * j) * 3 /
        (r.uQ * r.deltaQ ^ r.m) * (1 / (3000000000000 : ℚ) ^ r.m) ≤ 1 / 100000)
    (Z : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ Z.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsq : (s : ℝ) ^ 2 ≤ rowEndpointX r := by
    refine sq_le_endpoint_row0_S1k hL0 hδ.le hu (by linarith) ?_
    have h := (Rat.cast_le (K := ℝ)).mpr hsX
    push_cast at h ⊢
    linarith
  have hX1 := one_le_endpoint_of_sq_S1k hsR hsq
  have hmid := mid_numeric_row0_S1k hr hL0 q j s hq hj (by linarith) hQ hj2 hsX hmidN
  have htop := top_numeric_of_row_S10f hr q j hq hj hQ hj2 htopN
  exact high_tail_of_facts_S1k hr hlow hX1 hmid htop Z

/-- The zeros of ordinate above 3.061e10 contribute at most 4e-5 at the endpoint of each of the
sixteen rows of log index at most 57. CONDITIONAL ON verified_height_three_e12_S10 and
endpoint_power_tail_low_S1k. -/
theorem endpoint_above_H_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · exact row0_tail4_S1k hr' hlow rfl (11 / 10) 3 1999000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 3 2169000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 3 3576000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 3 5896000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 4 9721000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 4 16020000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 4 26420000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 5 43560000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 6 71810000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 7 118400000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 8 195200000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 9 321800000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 530500000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 874700000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 1442000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_S1k hr' hlow (by decide) (11 / 10) 10 2377000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s

/-- Assembly: the exact statement of table_endpoint_budget_low through the paper's Lemma 2.6
envelope below 3.061e10 and the Platt and Trudgian height above. CONDITIONAL ON
endpoint_low_height_envelope_low_S1k, verified_height_three_e12_S10 and
endpoint_power_tail_low_S1k. -/
theorem table_endpoint_budget_low_env_route_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hL0 : 0 ≤ lowRowEnvelopeBudgetS1k r.logIndex := by
    simpa using endpoint_low_height_envelope_low_S1k hr hlow ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      lowRowEnvelopeBudgetS1k r.logIndex + 4 / 100000 := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    exact add_le_add (endpoint_low_height_envelope_low_S1k hr hlow s)
      (endpoint_above_H_low_S1k hr hlow s)
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have hth : 0 < r.threshold := by
    unfold PrintedRow.threshold
    split_ifs
    · norm_num [evenBase]
    · exact Real.exp_pos _
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    positivity
  have hE : 0 < Real.exp (r.uQ : ℝ) - 1 := by
    have := Real.add_one_lt_exp hu.ne'
    linarith
  have hP : 0 < (Real.exp r.uQ - 1) * rowEndpointX r := mul_pos hE hX
  refine (endpoint_budget_numeric_env_low_S1k hr hlow).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith

/-- Assembly: the exact statement of Task92.table_endpoint_budget of Decomp92.lean for all twenty
rows of Table 2, by the paper's own Lemma 2.6 envelope below 3.061e10 on every row and the Platt
and Trudgian height 3e12 above. CONDITIONAL ON six HARD leaves: endpoint_low_height_envelope_low_S1k,
endpoint_low_height_envelope_high_S10, verified_height_three_e12_S10, endpoint_power_tail_low_S1k,
endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10. No actual zero sum, no B41 term and
no zero density input remain. -/
theorem table_endpoint_budget_env_route_S1k {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  by_cases h : r.logIndex ≤ 57
  · exact table_endpoint_budget_low_env_route_S1k hr h
  · exact table_endpoint_budget_high_numeric_closed_S10f hr (by omega)

#print axioms budget_from_facts_k_S1k
#print axioms numeric_env_low_of_row_S1k
#print axioms numeric_env_row0_S1k
#print axioms endpoint_budget_numeric_env_low_S1k
#print axioms low_row_tail4_S1k
#print axioms row0_tail4_S1k
#print axioms endpoint_above_H_low_S1k
#print axioms table_endpoint_budget_low_env_route_S1k
#print axioms table_endpoint_budget_env_route_S1k

end LeanLab.KadiriLumley2014.Task92
