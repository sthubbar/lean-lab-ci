import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- The window condition as a bound on the sum of the densities in a window: for 2 ≤ w < z' ≤ √D
the densities of the primes of PP inside the window sum to at most the logarithm of the window
product bound, with the K / log w term. -/
theorem cai118TwoG_window_sum_le (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ}
    {g : ℕ → ℝ} (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {w z' : ℝ} (hw : 2 ≤ w) (hwz : w < z') (hz : z' ≤ Real.sqrt D) :
    ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), g q ≤
      Real.log (Real.log z' / Real.log w) + K / Real.log w := by
  have hlw : 0 < Real.log w := Real.log_pos (by linarith : (1:ℝ) < w)
  have hlz : Real.log w < Real.log z' := Real.log_lt_log (by linarith : (0:ℝ) < w) hwz
  have hratio : 0 < Real.log z' / Real.log w :=
    div_pos (Real.log_pos (by linarith : (1:ℝ) < z')) hlw
  have hB : 0 < 1 + K / Real.log w := by
    have hKw := div_pos hK hlw
    linarith
  have hfact : ∀ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'),
      (1 - g q)⁻¹ ≠ 0 ∧ 0 < (1 - g q)⁻¹ := by
    intro q hq
    have hqP : q ∈ PP := (Finset.mem_filter.mp hq).1
    have h1g : 0 < 1 - g q := by have := (hg q hqP).2; linarith
    exact ⟨inv_ne_zero (sub_ne_zero_of_ne (Ne.symm (ne_of_lt (hg q hqP).2))), inv_pos.mpr h1g⟩
  have hstep1 : ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), g q ≤
      ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), Real.log ((1 - g q)⁻¹) := by
    apply Finset.sum_le_sum
    intro q hq
    have hqP : q ∈ PP := (Finset.mem_filter.mp hq).1
    have h1g : 0 < 1 - g q := by have := (hg q hqP).2; linarith
    have hle : (1:ℝ) - g q ≤ Real.exp (-(g q)) := by
      have := Real.add_one_le_exp (-(g q))
      linarith
    have h2 : Real.log (1 - g q) ≤ -(g q) := by
      have h3 := Real.log_le_log h1g hle
      rwa [Real.log_exp] at h3
    have h4 : Real.log ((1 - g q)⁻¹) = -Real.log (1 - g q) := Real.log_inv (1 - g q)
    linarith
  have hstep2 : ∑ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'),
      Real.log ((1 - g q)⁻¹) =
      Real.log (∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹) := by
    rw [← Real.log_prod (fun q hq => (hfact q hq).1)]
  have hstep3 : Real.log (∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'),
      (1 - g q)⁻¹) ≤
      Real.log (Real.log z' / Real.log w * (1 + K / Real.log w)) := by
    refine Real.log_le_log (Finset.prod_pos (fun q hq => (hfact q hq).2)) ?_
    exact hA w z' hw hwz hz
  have hstep4 : Real.log (Real.log z' / Real.log w * (1 + K / Real.log w))
      = Real.log (Real.log z' / Real.log w) + Real.log (1 + K / Real.log w) :=
    Real.log_mul (ne_of_gt hratio) (ne_of_gt hB)
  have hstep5 : Real.log (1 + K / Real.log w) ≤ K / Real.log w := by
    have h55 := Real.log_le_sub_one_of_pos hB
    have h56 : (1:ℝ) + K / Real.log w - 1 = K / Real.log w := by ring
    rwa [h56] at h55
  linarith

open Classical in
/-- The window condition holds for every window, so the one-prime window at p forces each
individual density down: for p in PP, (1 - g p)⁻¹ ≤ 1 + K / log p, hence g p ≤ K / log p. -/
theorem cai118TwoG_single_le (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ}
    (hPP : ∀ q ∈ PP, q.Prime ∧ (q : ℝ) < Real.sqrt D)
    {g : ℕ → ℝ} (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {p : ℕ} (hp : p ∈ PP) :
    (1 - g p)⁻¹ ≤ 1 + K / Real.log (p : ℝ) := by
  have hpr := (hPP p hp).1
  have h2p : 2 ≤ p := hpr.two_le
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_two h2p
  have hpw : (2:ℝ) ≤ (p:ℝ) := Nat.cast_le.mpr h2p
  have hltD : (p:ℝ) < Real.sqrt D := (hPP p hp).2
  have hlp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast h2p)
  have hB : 0 < 1 + K / Real.log (p:ℝ) := by
    have hKp := div_pos hK hlp
    linarith
  have hwind : ∀ z' : ℝ, (p:ℝ) < z' → z' ≤ Real.sqrt D →
      (1 - g p)⁻¹ ≤ Real.log z' / Real.log (p:ℝ) * (1 + K / Real.log (p:ℝ)) := by
    intro z' hz' hle
    have hprod := hA (p:ℝ) z' hpw hz' hle
    have hone : ∀ q ∈ PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z'),
        1 ≤ (1 - g q)⁻¹ := by
      intro q hq
      have hqP : q ∈ PP := (Finset.mem_filter.mp hq).1
      have h1g : 0 < 1 - g q := by have := (hg q hqP).2; linarith
      have hprod1 : (1 - g q) * (1 - g q)⁻¹ = 1 :=
        mul_inv_cancel₀ (sub_ne_zero_of_ne (Ne.symm (ne_of_lt (hg q hqP).2)))
      calc (1:ℝ) = (1 - g q) * (1 - g q)⁻¹ := hprod1.symm
        _ ≤ (1:ℝ) * (1 - g q)⁻¹ := mul_le_mul_of_nonneg_right
            (by have := (hg q hqP).1; linarith) (le_of_lt (inv_pos.mpr h1g))
        _ = (1 - g q)⁻¹ := one_mul _
    have hmem : p ∈ PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z') :=
      Finset.mem_filter.mpr ⟨hp, le_refl _, hz'⟩
    have hsingle : (1 - g p)⁻¹ ≤ ∏ q ∈ PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z'),
        (1 - g q)⁻¹ := by
      have herase := Finset.mul_prod_erase
        (PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z')) (fun q : ℕ => (1 - g q)⁻¹) hmem
      have hone2 : 1 ≤ ∏ q ∈ (PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z')).erase p,
          (1 - g q)⁻¹ :=
        Finset.one_le_prod₀ (fun q hq => hone q (Finset.mem_erase.mp hq).2)
      have h1g : 0 < 1 - g p := by have := (hg p hp).2; linarith
      calc (1 - g p)⁻¹ = (1 - g p)⁻¹ * 1 := (mul_one _).symm
        _ ≤ (1 - g p)⁻¹ * ∏ q ∈ (PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z')).erase p,
            (1 - g q)⁻¹ := mul_le_mul_of_nonneg_left hone2 (le_of_lt (inv_pos.mpr h1g))
        _ = ∏ q ∈ PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z'), (1 - g q)⁻¹ := herase
    calc (1 - g p)⁻¹ ≤ ∏ q ∈ PP.filter (fun q : ℕ => (p:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) < z'), (1 - g q)⁻¹ :=
        hsingle
      _ ≤ Real.log z' / Real.log (p:ℝ) * (1 + K / Real.log (p:ℝ)) := hprod
  have hlogle : ∀ h : ℝ, 0 < h → (p:ℝ) + h ≤ Real.sqrt D →
      (1 - g p)⁻¹ ≤ (1 + h / ((p:ℝ) * Real.log (p:ℝ))) * (1 + K / Real.log (p:ℝ)) := by
    intro h h0 hD
    have hexp : (p:ℝ) + h ≤ (p:ℝ) * Real.exp (h / (p:ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h / (p:ℝ))) hp0.le
      have h2 : (p:ℝ) * (h / (p:ℝ) + 1) = (p:ℝ) + h := by
        field_simp
        ring
      rw [h2] at h1
      exact h1
    have hlog : Real.log ((p:ℝ) + h) ≤ Real.log (p:ℝ) + h / (p:ℝ) := by
      have h1 : Real.log ((p:ℝ) + h) ≤
          Real.log ((p:ℝ) * Real.exp (h / (p:ℝ))) :=
        Real.log_le_log (by have := hp0; have := h0; linarith) hexp
      rw [Real.log_mul (by linarith) (Real.exp_ne_zero _), Real.log_exp] at h1
      exact h1
    have hwind' := hwind ((p:ℝ) + h) (by have := h0; have := hltD; linarith) hD
    calc (1 - g p)⁻¹ ≤ Real.log ((p:ℝ) + h) / Real.log (p:ℝ)
          * (1 + K / Real.log (p:ℝ)) := hwind'
      _ ≤ (1 + h / ((p:ℝ) * Real.log (p:ℝ))) * (1 + K / Real.log (p:ℝ)) := by
          have hsplit : Real.log ((p:ℝ) + h) / Real.log (p:ℝ)
              ≤ 1 + h / ((p:ℝ) * Real.log (p:ℝ)) := by
            rw [div_le_iff₀ hlp]
            have hmul : (1 + h / ((p:ℝ) * Real.log (p:ℝ))) * Real.log (p:ℝ)
                = Real.log (p:ℝ) + h / (p:ℝ) := by
              field_simp
            rw [hmul]
            exact hlog
          exact mul_le_mul_of_nonneg_right hsplit (le_of_lt hB)
  have H : 0 < Real.sqrt D - (p:ℝ) := by have := hltD; linarith
  by_contra hcon
  push_neg at hcon
  have hAB1 : (1:ℝ) < (1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) := by
    exact (one_lt_div_iff).mpr (Or.inl ⟨hB, hcon⟩)
  have hc0 : 0 < (1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1 := by linarith
  have hc1 : ∀ h : ℝ, 0 < h → (p:ℝ) + h ≤ Real.sqrt D →
      (1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1 ≤ h / ((p:ℝ) * Real.log (p:ℝ)) := by
    intro h h0 hD
    have hstep := hlogle h h0 hD
    have hdivided : (1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ))
        ≤ 1 + h / ((p:ℝ) * Real.log (p:ℝ)) := by
      rw [div_le_iff₀ hB]
      exact hstep
    linarith
  by_cases hcase : ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1)
      * ((p:ℝ) * Real.log (p:ℝ)) / 2 ≤ Real.sqrt D - (p:ℝ)
  · have hval : 0 < ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1)
        * ((p:ℝ) * Real.log (p:ℝ)) / 2 :=
      div_pos (mul_pos hc0 (mul_pos hp0 hlp)) two_pos
    have hD' : (p:ℝ) + ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1)
        * ((p:ℝ) * Real.log (p:ℝ)) / 2 ≤ Real.sqrt D := by
      have h3 := hcase; have h4 := H; linarith
    have hstep := hc1 _ hval hD'
    have hE : ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1)
        * ((p:ℝ) * Real.log (p:ℝ)) / 2 / ((p:ℝ) * Real.log (p:ℝ))
        = ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1) / 2 := by
      field_simp
    rw [hE] at hstep
    linarith
  · have hnum : Real.sqrt D - (p:ℝ) < ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1)
        * ((p:ℝ) * Real.log (p:ℝ)) / 2 := by
      have h3 := hcase
      push_neg at h3
      linarith
    have hstep := hc1 (Real.sqrt D - (p:ℝ)) H (by linarith)
    have hE : (Real.sqrt D - (p:ℝ)) / ((p:ℝ) * Real.log (p:ℝ))
        < ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1) / 2 := by
      rw [div_lt_iff₀ (mul_pos hp0 hlp)]
      have hEq : (((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1) / 2)
          * ((p:ℝ) * Real.log (p:ℝ))
          = ((1 - g p)⁻¹ / (1 + K / Real.log (p:ℝ)) - 1)
            * ((p:ℝ) * Real.log (p:ℝ)) / 2 := by ring
      rw [hEq]
      exact hnum
    linarith

open Classical in
/-- LEAF: the chains of cardinality six, the base rank of the remaining tail, are dominated by the
sorted seven-variable logarithmic model integral, with a quarter of epsilon reserved for the
passage from the finite chain sums to the continuum model. -/
theorem leaf118TwoF_card_six_simplex_approx (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ,
        if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
            1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = 6)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (F + ε / 4)
  := by
  sorry
open Classical in
/-- LEAF: the seven-variable model integral of the cardinality-six chains stays below the rational
share of the available tail constant that the assembly reserves for the base rank. -/
theorem leaf118TwoF_card_six_simplex_budget :
    let F : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ,
        if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
            1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹
        else 0);
    F ≤ 9 / 250 := by
  sorry
open Classical in
/-- LEAF: the chains of cardinality at least eight but still inside the growing rank cutoff, the
range the inductive estimates govern, stay within the share of the tail constant left after the
base rank, plus an eighth of epsilon. -/
theorem leaf118TwoF_card_eight_up_inductive_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8)
  := by
  sorry
open Classical in
/-- LEAF: the chains of cardinality at or above the growing rank cutoff, the range the direct
estimates govern, contribute only an eighth of epsilon once the level is large. -/
theorem leaf118TwoF_card_eight_up_direct_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (((rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (ε / 8)
  := by
  sorry
open Classical in
/-- Assembly of the cardinality-six base rank, its model budget, and the two
higher-rank ranges into the exact target statement. -/
theorem leaf118TwoF_tail_card_six_or_more_half_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧
                T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by

  obtain ⟨D1, h1⟩ := leaf118TwoF_card_six_simplex_approx K hK ε hε
  have h2 := leaf118TwoF_card_six_simplex_budget
  obtain ⟨D3, h3⟩ := leaf118TwoF_card_eight_up_inductive_half K hK ε hε
  obtain ⟨D4, h4⟩ := leaf118TwoF_card_eight_up_direct_half K hK ε hε
  refine ⟨max D1 (max D3 D4), fun D hD PP hPP g hg hA => ?_⟩
  have h1' := h1 D (le_trans (le_max_left D1 (max D3 D4)) hD) PP hPP g hg hA
  have h3' := h3 D (le_trans (le_trans (le_max_left D3 D4) (le_max_right D1 (max D3 D4))) hD)
      PP hPP g hg hA
  have h4' := h4 D (le_trans (le_max_right D3 D4) (le_trans (le_max_right D1 (max D3 D4)) hD))
      PP hPP g hg hA
  have hV : 0 ≤ ∏ p ∈ PP, (1 - g p) := Finset.prod_nonneg (fun p hp => by
    have := (hg p hp).2
    linarith)
  have hPg : ∀ q ∈ PP, 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q := by
    intro q hq
    refine mul_nonneg (Finset.prod_nonneg (fun p hp => ?_)) (hg q hq).1
    have hlt := (hg p (Finset.mem_filter.mp hp).1).2
    linarith
  have hNN : ∀ q ∈ PP, ∀ T ∈ (PP.filter (fun p : ℕ => q < p)).powerset, 0 ≤ ∏ p ∈ T, g p := by
    intro q hq T hT
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpP : p ∈ PP := (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).1
    have := (hg p hpP).1
    linarith
  have hsplit : ∀ q : ℕ,
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p
        = (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p)
          + ((∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)
            + (∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)) := by
    intro q
    rw [show (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p)
        = (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p)
          + (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6), ∏ p ∈ T, g p) from
      (Finset.sum_filter_add_sum_filter_not _ (fun T => T.card = 6) (fun T => ∏ p ∈ T, g p)).symm]
    rw [show (∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6), ∏ p ∈ T, g p)
        = (∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)
          + (∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) from
      (Finset.sum_filter_add_sum_filter_not _ (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2) (fun T => ∏ p ∈ T, g p)).symm]
  have houter : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4), ∏ p ∈ T, g p)
      = ((∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p)
        + ((∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p)
          + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [hsplit q, mul_add, mul_add]
  have h2' : (1 / 2) * (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, ∫ t6 : ℝ, ∫ t7 : ℝ, if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ 1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹ else 0) ≤ 9 / 250 := h2
  have step1 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p) ≤ (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = 6)),
        ∏ p ∈ T, g p) := by
    apply Finset.sum_le_sum
    intro q hq
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
        (fun T hT _ => hNN q hq T (Finset.mem_filter.mp hT).1)) (hPg q hq)
    · have h6c : T.card = 6 := (Finset.mem_filter.mp hT).2
      have hBIG : (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1, ?_⟩
      exact ⟨⟨hBIG.1, hBIG.2⟩, h6c⟩
  have b1 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ ((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => T.card = 6), ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) * (9 / 250 + ε / 4) :=
    (step1.trans h1').trans (mul_le_mul_of_nonneg_left (add_le_add_left h2' (ε / 4)) hV)
  have step3 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 8 ≤ T.card ∧ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2)),
        ∏ p ∈ T, g p) := by
    apply Finset.sum_le_sum
    intro q hq
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
        (fun T hT _ => hNN q hq T (Finset.mem_filter.mp hT).1)) (hPg q hq)
    · have hlt : (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2 :=
        (Finset.mem_filter.mp hT).2
      have h6c : ¬ T.card = 6 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).2
      have hBIG : (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2
      have h0 : T.card ≠ 0 := by
        intro hc
        exact hBIG.2.1 (Finset.card_eq_zero.mp hc)
      have h8 : 8 ≤ T.card := by
        rcases hBIG.1.2.1 with ⟨k, hk⟩
        omega
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hT).1).1).1, ?_⟩
      exact ⟨hBIG, ⟨h8, hlt⟩⟩
  have b3 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) *
      ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8) :=
    step3.trans h3'
  have step4 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ 2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
        ∏ p ∈ T, g p) := by
    apply Finset.sum_le_sum
    intro q hq
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_)
        (fun T hT _ => hNN q hq T (Finset.mem_filter.mp hT).1)) (hPg q hq)
    · have hge : ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2 :=
        (Finset.mem_filter.mp hT).2
      have hBIG : (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4 :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_filter.mp hT).1).1).1, ?_⟩
      exact ⟨hBIG, le_of_not_gt hge⟩
  have b4 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (((PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4)).filter (fun T => ¬ T.card = 6)).filter (fun T => ¬ (T.card : ℝ) < 2 * Real.log (Real.log D) / Real.log 2), ∏ p ∈ T, g p) ≤ (∏ p ∈ PP, (1 - g p)) * (ε / 8) :=
    step4.trans h4'
  have hfin : (∏ p ∈ PP, (1 - g p)) * (9 / 250 + ε / 4) +
      ((∏ p ∈ PP, (1 - g p)) *
          ((Real.exp Real.eulerMascheroniConstant - 3 / 2 - 1 / 8) / 2 - 9 / 250 + ε / 8) +
        (∏ p ∈ PP, (1 - g p)) * (ε / 8))
      = (∏ p ∈ PP, (1 - g p)) *
        ((Real.exp Real.eulerMascheroniConstant - 3 / 2 + ε - 1 / 8) / 2) := by
    ring
  rw [houter]
  linarith

end LeanLab.Cai2002
