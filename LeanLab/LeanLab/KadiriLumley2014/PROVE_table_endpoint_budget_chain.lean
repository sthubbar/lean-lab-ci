/-
P0059, Kadiri and Lumley 2014, arXiv 1407.7902v1, page 9 Theorem 2.7 display 2.64 and Table 2 on
page 13. ROUTE BURST S1 burst-20261127, unit S1-05 p8. The assemblies of p2, p3 and of
PROVE_table_numeric_mid_top.lean call the power tail leaves by name. This file repeats them with
the PROVED twins of p6 and p7 substituted, so one theorem, table_endpoint_budget_chain_S1k, states
Task92.table_endpoint_budget on all twenty rows CONDITIONAL ON exactly two HARD Lemma 2.6 envelope
leaves and two cited inputs: verified_height_three_e12_S10, Platt and Trudgian 2021, and
published_zero_count, Rosser 1941. Proof texts are copied from those files with names suffixed.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.PROVE_high_power_tails
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_low_env

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open scoped ComplexConjugate
open Task64 Task259 Task399

/-- PROVED twin of the LEAF endpoint_power_tail_low_S1k, display 2.47 for both signs on the
sixteen low rows, CONDITIONAL ON published_zero_count only. -/
theorem endpoint_power_tail_low_proved_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ H),
        (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      2 / H ^ r.m := by
  obtain ⟨h5, h59⟩ := row_m_bounds_S1k r hr hlow
  have hm0 : 0 < r.m := by omega
  have h := power_tail_both_generic_S1k (m := r.m) (C := 1 / H ^ r.m) hH
    (fun t => power_tail_pos_generic_S1k hH
      (fun V hV => power_window_generic_S1k hm0 hH hV (window_numeric_S1k h5 h59 hH)) t) s
  have e : 2 * (1 / H ^ r.m) = 2 / H ^ r.m := by ring
  linarith

/-- Generic assembly for one row: zeros above 3.061e10 split at 3e12, from the pointwise bounds
zeroSummand_le_rpow_S10 and zeroSummand_le_top_S10, the Platt and Trudgian height, the power
tail leaf and the two numeric bounds; the total is at most 4e-5. -/
theorem high_tail_of_facts_chain_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hX1 : 1 ≤ rowEndpointX r)
    (hmid : higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
        ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) ≤ 1 / 100000)
    (htop : higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
        ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (3000000000000 : ℝ) ^ r.m) ≤ 1 / 100000)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  obtain ⟨hδ, hu, hu2⟩ := row_reals_S10f hr
  have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  set C := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) with hCdef
  have hC : 0 ≤ C :=
    div_nonneg (mul_nonneg (higherFactor_nonneg_S10 r.m hδ.le) (by positivity))
      (mul_pos he (pow_pos hδ _)).le
  have hXh : 0 ≤ rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := Real.rpow_nonneg (by linarith) _
  set t := s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) with ht
  rw [← Finset.sum_filter_add_sum_filter_not t (fun ρ => |ρ.1.im| ≤ 3000000000000)]
  have hmidS : ∑ ρ ∈ t.filter (fun ρ => |ρ.1.im| ≤ 3000000000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000 := by
    have hsub : t.filter (fun ρ => |ρ.1.im| ≤ 3000000000000) =
        (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) := by
      rw [ht, Finset.filter_filter, Finset.filter_filter]
      exact Finset.filter_congr (fun ρ _ => and_comm)
    rw [hsub]
    calc ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
            (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
        ≤ ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
            (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
            C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
              rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          have hρ1 := Finset.mem_filter.mp hρ
          have hρ2 := (Finset.mem_filter.mp hρ1.1).2
          have hre := verified_height_three_e12_S10 ρ hρ2
          have h := zeroSummand_le_rpow_S10 r.m (X := rowEndpointX r) hδ hu (by linarith) ρ
            (by linarith [hρ1.2])
          rw [hre] at h
          exact h
      _ = C * (∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
            (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
              rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ C * (2 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
          gcongr
          exact endpoint_power_tail_low_proved_S1k hr hlow (Or.inl rfl) _
      _ = 2 * (C * (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1)) := by
          ring
      _ ≤ 2 / 100000 := by linarith
  have htopS : ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
      zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 2 / 100000 := by
    calc ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
          zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
        ≤ ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
            C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) := by
          refine Finset.sum_le_sum (fun ρ hρ => ?_)
          have hρ' := (Finset.mem_filter.mp hρ).2
          exact zeroSummand_le_top_S10 r.m hδ hu hX1 ρ (by linarith)
      _ = C * ∑ ρ ∈ t.filter (fun ρ => ¬ |ρ.1.im| ≤ 3000000000000),
            (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C * (2 / (3000000000000 : ℝ) ^ r.m) :=
          mul_le_mul_of_nonneg_left (endpoint_power_tail_low_proved_S1k hr hlow (Or.inr rfl) t) hC
      _ = 2 * (C * (1 / (3000000000000 : ℝ) ^ r.m)) := by ring
      _ ≤ 2 / 100000 := by linarith
  linarith

/-- Per row form of the bound 4e-5 on the zeros above 3.061e10 for rows of log index 43 to 57, from rational facts. -/
theorem low_row_tail4_chain_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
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
  exact high_tail_of_facts_chain_S1k hr hlow hX1 hmid htop Z

/-- Per row form of the bound 4e-5 on the zeros above 3.061e10 for the first row of Table 2, threshold 4 10^18. -/
theorem row0_tail4_chain_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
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
  exact high_tail_of_facts_chain_S1k hr hlow hX1 hmid htop Z

/-- The zeros of ordinate above 3.061e10 contribute at most 4e-5 at the endpoint of each of the
sixteen rows of log index at most 57. CONDITIONAL ON verified_height_three_e12_S10 and
endpoint_power_tail_low_S1k. -/
theorem endpoint_above_H_low_chain_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 4 / 100000 := by
  have hr' := hr
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  · exact row0_tail4_chain_S1k hr' hlow rfl (11 / 10) 3 1999000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 3 2169000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 3 3576000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 3 5896000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 4 9721000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 4 16020000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 4 26420000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 5 43560000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 6 71810000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 7 118400000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 8 195200000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 9 321800000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 10 530500000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 10 874700000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 10 1442000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s
  · exact low_row_tail4_chain_S1k hr' hlow (by decide) (11 / 10) 10 2377000000000 (by norm_num) (by norm_num) (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) s

/-- Assembly: the exact statement of table_endpoint_budget_low through the paper's Lemma 2.6
envelope below 3.061e10 and the Platt and Trudgian height above. CONDITIONAL ON
endpoint_low_height_envelope_low_S1k, verified_height_three_e12_S10 and
endpoint_power_tail_low_S1k. -/
theorem table_endpoint_budget_low_env_route_chain_S1k {r : PrintedRow} (hr : r ∈ tableTwo)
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
      (endpoint_above_H_low_chain_S1k hr hlow s)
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

/-- Assembly: the exact statement of endpoint_mid_height_zero_sum_high_S10 with the proof of
step tablehighc repeated and its numeric leaf replaced by the proved form above. CONDITIONAL ON
the HARD leaves verified_height_three_e12_S10 and endpoint_mid_power_tail_S10. -/
theorem endpoint_mid_height_zero_sum_high_split_S10f_chain {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000 ∧ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    have hne : r.logIndex ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    positivity
  have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hC : 0 ≤ higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) :=
    div_nonneg (mul_nonneg (higherFactor_nonneg_S10 r.m hδ.le) (by positivity))
      (mul_pos he (pow_pos hδ _)).le
  have hXh : 0 ≤ rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := Real.rpow_nonneg hX.le _
  have hsub : s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000 ∧ |ρ.1.im| ≤ 3000000000000) =
      (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
        (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun ρ _ => and_comm)
  rw [hsub]
  set C := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) with hCdef
  calc ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
      ≤ ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
          C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
            rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
        refine Finset.sum_le_sum (fun ρ hρ => ?_)
        have hρ1 := Finset.mem_filter.mp hρ
        have hρ2 := (Finset.mem_filter.mp hρ1.1).2
        have hre := verified_height_three_e12_S10 ρ hρ2
        have h := zeroSummand_le_rpow_S10 r.m hδ hu hX.le ρ (by linarith [hρ1.2])
        rw [hre] at h
        exact h
    _ = C * (∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
            rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C * (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
        gcongr
        exact endpoint_mid_power_tail_S10_proved_S1k hr hhigh _
    _ ≤ 1 / 100000 := endpoint_mid_numeric_S10_proved hr hhigh

/-- Assembly: the exact statement of endpoint_top_height_zero_tail_high_S10 with the proof of
step tablehighb repeated and its numeric leaf replaced by the proved form above. CONDITIONAL ON
the HARD leaf endpoint_top_power_tail_S10. -/
theorem endpoint_top_height_zero_tail_high_split_S10f_chain {r : PrintedRow} (hr : r ∈ tableTwo)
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
        mul_le_mul_of_nonneg_left (endpoint_top_power_tail_S10_proved_S1k hr hhigh s) hC
    _ ≤ 1 / 100000 := endpoint_top_numeric_S10_proved hr hhigh

/-- Assembly: the exact statement of table_endpoint_budget_high, with all three numeric leaves of
steps tablehighb, tablehighc and tablehighd now PROVED. CONDITIONAL ON the HARD leaves
endpoint_low_height_envelope_high_S10, verified_height_three_e12_S10,
endpoint_mid_power_tail_S10 and endpoint_top_power_tail_S10. -/
theorem table_endpoint_budget_high_numeric_closed_S10f_chain {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  have hL0 : 0 ≤ highRowEnvelopeBudgetS10 r.logIndex := by
    simpa using endpoint_low_height_envelope_high_S10 hr hhigh ∅
  have hZ : zeroError r.m r.deltaQ r.uQ (rowEndpointX r) ≤
      highRowEnvelopeBudgetS10 r.logIndex + 1 / 100000 + 1 / 100000 := by
    unfold zeroError
    refine tsum_le_of_sum_le' (by linarith) (fun s => ?_)
    rw [← Finset.sum_filter_add_sum_filter_not s (fun ρ => |ρ.1.im| ≤ 30610000000)]
    rw [← Finset.sum_filter_add_sum_filter_not (s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000))
      (fun ρ => |ρ.1.im| ≤ 3000000000000)]
    rw [Finset.filter_filter]
    have h1 := endpoint_low_height_envelope_high_S10 hr hhigh s
    have h2 := endpoint_mid_height_zero_sum_high_split_S10f_chain hr hhigh s
    have h3 := endpoint_top_height_zero_tail_high_split_S10f_chain hr hhigh
      (s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000))
    linarith
  have hs := table_small_steps r hr
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX
    have := Real.exp_pos (r.uQ : ℝ)
    have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
    have hth : 0 < r.threshold := by
      unfold PrintedRow.threshold
      split_ifs
      · norm_num [evenBase]
      · exact Real.exp_pos _
    positivity
  have hE : 0 < Real.exp (r.uQ : ℝ) - 1 := by
    have := Real.add_one_lt_exp hu.ne'
    linarith
  have hP : 0 < (Real.exp r.uQ - 1) * rowEndpointX r := mul_pos hE hX
  refine (endpoint_budget_numeric_env_high_S10_proved hr hhigh).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ hP.le
  linarith


/-- Assembly: the exact statement of Task92.table_endpoint_budget of Decomp92.lean, page 9
display 2.64 and page 13 Table 2, on all twenty rows. CONDITIONAL ON the HARD Lemma 2.6 envelope
leaves endpoint_low_height_envelope_low_S1k and endpoint_low_height_envelope_high_S10 and the
cited inputs verified_height_three_e12_S10 and published_zero_count, and nothing else. -/
theorem table_endpoint_budget_chain_S1k {r : PrintedRow} (hr : r ∈ tableTwo) :
    (2.05022 * 10 ^ (-3 : ℤ)) * Real.sqrt (rowEndpointX r) +
      tailCoefficient r.deltaQ r.uQ (rowEndpointX r) * tailMass r.m ((r.aQ : ℝ) + 1 / 10000) /
        (∫ t in (0 : ℝ)..1, weight r.m t) + (r.uQ : ℝ) / (2 * rowEndpointX r) <
      (Real.exp r.uQ - 1) * rowEndpointX r *
        (1 + (r.deltaQ : ℝ) / 2 - zeroError r.m r.deltaQ r.uQ (rowEndpointX r)) := by
  by_cases h : r.logIndex ≤ 57
  · exact table_endpoint_budget_low_env_route_chain_S1k hr h
  · exact table_endpoint_budget_high_numeric_closed_S10f_chain hr (by omega)

#print axioms endpoint_power_tail_low_proved_S1k
#print axioms table_endpoint_budget_chain_S1k

end LeanLab.KadiriLumley2014.Task92
