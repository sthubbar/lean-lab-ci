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
-/
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_low_env

namespace LeanLab.KadiriLumley2014.Task92
open Real Set MeasureTheory Finset
open Task64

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

/-- LEAF: page 8 Lemma 2.6, displays 2.50 and 2.51, Sigma0: the zeros with absolute ordinate at
most T0 = 1132491, all on the critical line, contribute at most B0 X^(-1/2) with B0 = S02 from
N0 = 2001052 and the sum S0 = 11.637732363 of Theorem 3.2 part b, using display 2.25. Rows of log
index at most 57 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma0_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 1132491),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB0BudgetS1k r.logIndex := by
  sorry

/-- LEAF: pages 8 and 9 Lemma 2.6, displays 2.52 to 2.55, Sigma1: the zeros with absolute
ordinate above T0 = 1132491 and at most the printed T1 of the row contribute at most B1 X^(-1/2)
with B1 = S12 of display 2.54 from the Rosser upper count at T1 and display 2.25. Rows of log
index at most 57 of Table 2 on page 13. Class HARD. -/
theorem envelope_sigma1_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 1132491 ∧ |ρ.1.im| ≤ (r.height : ℝ)),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB1BudgetS1k r.logIndex := by
  sorry

/-- LEAF: page 9 Lemma 2.6, displays 2.56 to 2.58, Sigma2: the zeros with absolute ordinate above
the printed T1 of the row and at most H = 3.061e10 contribute at most B2 X^(-1/2) with B2 from S2
of display 2.41 and display 2.28. Rows of log index at most 57 of Table 2 on page 13.
Class HARD. -/
theorem envelope_sigma2_low_S1k {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (s : Finset {z : ℂ // riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1}) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ (r.height : ℝ) ∧ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ envelopeB2BudgetS1k r.logIndex := by
  sorry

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
