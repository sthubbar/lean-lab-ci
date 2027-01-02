import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_ne_two
import LeanLab.Cai2002.SPLIT_leaf118TwoF_tail_card_six_or_more_half_helpers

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
  -- Attempted reduction: cai118_chain_card_le with k = 6 bounds the per-q inner sum by
  -- 9 * (2 * log q + K) / log D * ∑ m ∈ PP.powersetCard 5, ∏ g, and cai118_q_sum_bound then
  -- handles the Abel tail; the remaining estimate needs the recursive fiber peel down to the
  -- simplex integral F, see PROGRESS.md BLOCKED line.
  sorry

private lemma six_integral_Ioo_indicator (a b : ℝ) (f : ℝ → ℝ) (hab : a ≤ b) :
    (∫ x : ℝ, if a < x ∧ x < b then f x else 0) = ∫ x in a..b, f x := by
  have hfun : (fun x : ℝ => if a < x ∧ x < b then f x else 0) = (Set.Ioo a b).indicator f := by
    ext x
    by_cases h : a < x ∧ x < b <;> simp [Set.indicator, Set.mem_Ioo, h]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioo]
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma six_integral_inv_sq_Ioo {L U : ℝ} (hL : 0 < L) (hLU : L < U) :
    (∫ e : ℝ, if L < e ∧ e < U then (e ^ 2)⁻¹ else 0) = L⁻¹ - U⁻¹ := by
  rw [six_integral_Ioo_indicator L U (fun e : ℝ => (e ^ 2)⁻¹) hLU.le]
  have hderiv : ∀ x ∈ Set.uIcc L U, HasDerivAt (fun y : ℝ => -(y)⁻¹) (x ^ 2)⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hLU.le] at hx
    have hx0 : x ≠ 0 := by nlinarith [hx.1, hL]
    have h := (hasDerivAt_id x).inv hx0
    convert h.neg using 1
    · ext y; simp
    · simp [id_eq]; field_simp
  have hint : IntervalIntegrable (fun x : ℝ => (x ^ 2)⁻¹) MeasureTheory.volume L U := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hLU.le]
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    nlinarith [hx.1, hL]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  ring

/-- The innermost t7 integral of the cardinality-six model integrand in closed form. -/
private lemma six_inner_t7_eq (t1 t2 t3 t4 t5 t6 : ℝ) :
    (∫ t7 : ℝ, if 0 < t7 ∧ t7 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * t7 then
          (t1 * t2 * t3 * t4 * t5 * t6 * t7 ^ 2)⁻¹ else 0)
    = if 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
        3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6 then
        (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
          (((1 - t1 - t2 - t3 - t4 - t5 - t6) / 3)⁻¹ - t6⁻¹) else 0 := by
  by_cases hbase : 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
      3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1
  · obtain ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345⟩ := hbase
    have h50 : 0 < t5 := by linarith
    have h40 : 0 < t4 := by linarith
    have h30 : 0 < t3 := by linarith
    have h20 : 0 < t2 := by linarith
    have h10 : 0 < t1 := by linarith
    set L : ℝ := (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 with hLdef
    have hLpos : 0 < L := by
      rw [hLdef]
      linarith
    have hcond : ∀ e : ℝ, (0 < e ∧ e < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * e) ↔ (L < e ∧ e < t6) := by
      intro e
      constructor
      · rintro ⟨_, he6, _, _, _, _, _, _, _, _, _, hsum⟩
        refine ⟨?_, he6⟩
        rw [hLdef]
        linarith
      · rintro ⟨hLe, he6⟩
        refine ⟨by linarith, he6, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, ?_⟩
        have h3L : 3 * L = 1 - t1 - t2 - t3 - t4 - t5 - t6 := by rw [hLdef]; ring
        linarith
    have hfun : (fun e : ℝ => if 0 < e ∧ e < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧
        t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
        t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ 1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * e then
          (t1 * t2 * t3 * t4 * t5 * t6 * e ^ 2)⁻¹ else 0)
        = fun e : ℝ => if L < e ∧ e < t6 then
            (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ * (e ^ 2)⁻¹ else 0 := by
      funext e
      by_cases he : L < e ∧ e < t6
      · rw [if_pos ((hcond e).mpr he), if_pos he]
        rw [← mul_inv]
      · rw [if_neg (fun h => he ((hcond e).mp h)), if_neg he]
    rw [hfun]
    have hfactor : (∫ e : ℝ, if L < e ∧ e < t6 then
          (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ * (e ^ 2)⁻¹ else 0)
        = (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
            (∫ e : ℝ, if L < e ∧ e < t6 then (e ^ 2)⁻¹ else 0) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with e
      by_cases he : L < e ∧ e < t6 <;> simp [he]
    rw [hfactor]
    by_cases hL6 : L < t6
    · rw [six_integral_inv_sq_Ioo hLpos hL6,
        if_pos ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, hL6⟩]
    · have hzero : (fun e : ℝ => if L < e ∧ e < t6 then (e ^ 2)⁻¹ else 0) = fun _ : ℝ => 0 := by
        funext e
        rw [if_neg (fun h => hL6 (lt_trans h.1 h.2))]
      rw [hzero, MeasureTheory.integral_zero, mul_zero, if_neg (fun h => hL6 h.2.2.2.2.2.2.2.2.2.2)]
  · have hzero : (fun e : ℝ => if 0 < e ∧ e < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧
        t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
        t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ 1 < t1 + t2 + t3 + t4 + t5 + t6 + 3 * e then
          (t1 * t2 * t3 * t4 * t5 * t6 * e ^ 2)⁻¹ else 0) = fun _ : ℝ => 0 := by
      funext e
      rw [if_neg]
      intro h
      obtain ⟨he0, he6, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, _⟩ := h
      exact hbase ⟨by linarith, h65, h54, h43, h32, h21, h1h, h13, h123, h12345⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    intro h
    obtain ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, _⟩ := h
    exact hbase ⟨h60, h65, h54, h43, h32, h21, h1h, h13, h123, h12345⟩

private lemma six_integral_d_exact {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (hcA : c < A)
    (hAc : A < 4 * c) :
    (∫ d in A / 4..c, (3 / (d * (A - d)) - 1 / d ^ 2)) =
      (3 / A) * Real.log (3 * c / (A - c)) + 1 / c - 4 / A := by
  let F : ℝ → ℝ := fun d => (3 / A) * (Real.log d - Real.log (A - d)) + 1 / d
  have hderiv : ∀ d ∈ Set.uIcc (A / 4) c,
      HasDerivAt F (3 / (d * (A - d)) - 1 / d ^ 2) d := by
    intro d hd
    rw [Set.uIcc_of_le (by linarith)] at hd
    have hd0 : d ≠ 0 := by nlinarith [hd.1, hA]
    have hAd : A - d ≠ 0 := by nlinarith [hd.2, hcA]
    have h1 : HasDerivAt (fun x : ℝ => Real.log x) (1 / d) d := by
      simpa [one_div] using Real.hasDerivAt_log hd0
    have h2 : HasDerivAt (fun x : ℝ => Real.log (A - x)) (1 / (A - d) * (-1)) d := by
      have hsub : HasDerivAt (fun x : ℝ => A - x) (-1) d := by
        simpa using (hasDerivAt_id d).const_sub A
      have := hsub.log hAd
      convert this using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => 1 / x) (-1 / d ^ 2) d := by
      have := (hasDerivAt_id d).inv hd0
      convert this using 1
      · ext x; simp [one_div]
      · simp [id_eq, hd0]
    have h := (h1.sub h2).const_mul (3 / A)
    have htot := h.add h3
    convert htot using 1
    · field_simp [hA.ne', hd0, hAd]
      ring
  have hint : IntervalIntegrable (fun d : ℝ => 3 / (d * (A - d)) - 1 / d ^ 2)
      MeasureTheory.volume (A / 4) c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    have hcont1 : ContinuousOn (fun d : ℝ => 3 / (d * (A - d))) (Set.Icc (A / 4) c) := by
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro d hd
      have hd0 : d ≠ 0 := by nlinarith [hd.1, hA]
      have hAd : A - d ≠ 0 := by nlinarith [hd.2, hcA]
      positivity
    have hcont2 : ContinuousOn (fun d : ℝ => 1 / d ^ 2) (Set.Icc (A / 4) c) := by
      apply ContinuousOn.div continuousOn_const (by fun_prop)
      intro d hd
      have hd0 : d ≠ 0 := by nlinarith [hd.1, hA]
      positivity
    exact hcont1.sub hcont2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h]
  simp only [F]
  have hlogA : Real.log (A / 4) - Real.log (A - A / 4) = - Real.log 3 := by
    have h1 : A - A / 4 = 3 * (A / 4) := by ring
    rw [h1, Real.log_mul (by norm_num) (by positivity), Real.log_div]
    · ring
    · positivity
    · norm_num
  rw [hlogA]
  have hlogc : Real.log c - Real.log (A - c) = Real.log (c / (A - c)) := by
    rw [Real.log_div hc.ne' (by linarith)]
  have harg : c / (A - c) = 3 * c / (3 * (A - c)) := by field_simp
  have hlog3c : Real.log (3 * c / (A - c)) = Real.log c - Real.log (A - c) + Real.log 3 := by
    have h : 3 * c / (A - c) = 3 * (c / (A - c)) := by ring
    rw [h, Real.log_mul (by norm_num) (by positivity)]
    rw [Real.log_div hc.ne' (by linarith)]
    ring
  rw [hlog3c]
  field_simp [hA.ne', hc.ne', (by linarith : A - c ≠ 0)]
  ring

/-- The t6 layer of the cardinality-six model integral in closed form: the integral in `t6` of the
cardinality-six inner result is an explicit logarithmic expression whenever the window is
nonempty, and zero otherwise. -/
private lemma six_t6_eq (t1 t2 t3 t4 t5 : ℝ) :
    (∫ t6 : ℝ, (if 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
        3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6 then
          (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
            (((1 - t1 - t2 - t3 - t4 - t5 - t6) / 3)⁻¹ - t6⁻¹) else 0))
    = if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧
        t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        1 - t1 - t2 - t3 - t4 - t5 < 4 * t5 then
        (1 / (t1 * t2 * t3 * t4 * t5)) * ((3 / (1 - t1 - t2 - t3 - t4 - t5)) *
          Real.log (3 * t5 / (1 - t1 - t2 - t3 - t4 - 2 * t5)) + 1 / t5
          - 4 / (1 - t1 - t2 - t3 - t4 - t5))
      else 0 := by
  by_cases hbase : 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
      3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1
  · rcases hbase with ⟨h50, h54, h43, h32, h21, h1h, h13, h123, h12345⟩
    have h40 : 0 < t4 := by linarith
    have h30 : 0 < t3 := by linarith
    have h20 : 0 < t2 := by linarith
    have h10 : 0 < t1 := by linarith
    set A : ℝ := 1 - t1 - t2 - t3 - t4 - t5 with hAdef
    have hApos : 0 < A := by
      rw [hAdef]
      have heq : 1 - t1 - t2 - t3 - t4 - t5 = (1 - t1 - t2 - t3 - t4 - 3 * t5) + 2 * t5 := by ring
      rw [heq]; nlinarith
    have hcA : t5 < A := by
      rw [hAdef]
      have heq : 1 - t1 - t2 - t3 - t4 - t5 = (1 - t1 - t2 - t3 - t4 - 3 * t5) + 2 * t5 := by ring
      rw [heq]; nlinarith
    have hcond : ∀ t6 : ℝ, (0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6) ↔ (A / 4 < t6 ∧ t6 < t5) := by
      intro t6
      constructor
      · rintro ⟨h60, h65, _, _, _, _, _, _, _, _, hLd⟩
        refine ⟨?_, h65⟩
        rw [← hAdef] at hLd
        linarith
      · rintro ⟨hdA, h65⟩
        refine ⟨by linarith, h65, h54, h43, h32, h21, h1h, h13, h123, h12345, ?_⟩
        have hEq : 1 - t1 - t2 - t3 - t4 - t5 - t6 = A - t6 := by rw [hAdef]
        rw [hEq]
        linarith
    have hfun : (fun t6 : ℝ => if 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6 then
          (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
            (((1 - t1 - t2 - t3 - t4 - t5 - t6) / 3)⁻¹ - t6⁻¹) else 0)
        = fun t6 : ℝ => if A / 4 < t6 ∧ t6 < t5 then
            (1 / (t1 * t2 * t3 * t4 * t5)) * (3 / (t6 * (A - t6)) - 1 / t6 ^ 2) else 0 := by
      funext t6
      by_cases hd : A / 4 < t6 ∧ t6 < t5
      · rw [if_pos ((hcond t6).mpr hd), if_pos hd]
        have hd0 : t6 ≠ 0 := by nlinarith [hd.1, hApos]
        have hAd : A - t6 ≠ 0 := by nlinarith [hd.2, hcA]
        rw [show (1 - t1 - t2 - t3 - t4 - t5 - t6) = A - t6 by rw [hAdef]]
        field_simp [h10.ne', h20.ne', h30.ne', h40.ne', h50.ne', hApos.ne', hd0, hAd]
      · rw [if_neg (fun h => hd ((hcond t6).mp h)), if_neg hd]
    rw [hfun]
    have hfactor : (∫ t6 : ℝ, if A / 4 < t6 ∧ t6 < t5 then
          (1 / (t1 * t2 * t3 * t4 * t5)) * (3 / (t6 * (A - t6)) - 1 / t6 ^ 2) else 0)
        = (1 / (t1 * t2 * t3 * t4 * t5)) * (∫ t6 : ℝ, if A / 4 < t6 ∧ t6 < t5 then
            (3 / (t6 * (A - t6)) - 1 / t6 ^ 2) else 0) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t6
      by_cases hd : A / 4 < t6 ∧ t6 < t5 <;> simp [hd]
    rw [hfactor]
    by_cases hAc : A < 4 * t5
    · have hcondfull : 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
        3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧ A < 4 * t5 :=
        ⟨h50, h54, h43, h32, h21, h1h, h13, h123, h12345, hAc⟩
      rw [if_pos hcondfull]
      have hA4c : A / 4 < t5 := by linarith
      rw [six_integral_Ioo_indicator (A / 4) t5
        (fun t6 : ℝ => 3 / (t6 * (A - t6)) - 1 / t6 ^ 2) hA4c.le]
      rw [six_integral_d_exact hApos h50 hcA hAc]
      congr 2
      rw [hAdef]
      ring
    · have hzero : (fun t6 : ℝ => if A / 4 < t6 ∧ t6 < t5 then
          (3 / (t6 * (A - t6)) - 1 / t6 ^ 2) else 0) = fun _ : ℝ => 0 := by
        funext t6
        rw [if_neg]
        intro h
        exact hAc (by linarith [h.1, h.2])
      rw [hzero, MeasureTheory.integral_zero, mul_zero]
      rw [if_neg]
      intro h
      exact hAc h.2.2.2.2.2.2.2.2.2
  · have hzero : (fun t6 : ℝ => if 0 < t6 ∧ t6 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧
        t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ t1 + t2 + t3 + t4 + 3 * t5 < 1 ∧
        (1 - t1 - t2 - t3 - t4 - t5 - t6) / 3 < t6 then
          (t1 * t2 * t3 * t4 * t5 * t6)⁻¹ *
            (((1 - t1 - t2 - t3 - t4 - t5 - t6) / 3)⁻¹ - t6⁻¹) else 0) = fun _ : ℝ => 0 := by
      funext t6
      rw [if_neg]
      intro h
      exact hbase ⟨by linarith, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
    rw [hzero, MeasureTheory.integral_zero, if_neg]
    intro h
    exact hbase ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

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
  dsimp only
  exact six_budget_main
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
  -- Proof attempt for leaf118TwoF_card_eight_up_inductive_half.
  --
  -- Goal: for sufficiently large D, bound the sum over q∈PP and even-cardinality chains
  -- 8 ≤ |T| < 2*log(log D)/log 2 by V * ((e^γ - 3/2 - 1/8)/2 - 9/250 + ε/8).
  --
  -- Strategy:
  --   1. Choose D0 large enough that the cutoff 2*log(log D)/log 2 exceeds 8.
  --   2. For each even k in [8, cutoff), apply cai118_chain_card_le to bound the k-chain sum
  --      by ((k+3)*(2 log q + K)/log D) * (sum over (k-1)-subsets of product g).
  --   3. Bound the (k-1)-subset sum via sum_powersetCard_prod_le_exp.
  --   4. Sum over k and q using Abel summation (cai118_q_sum_bound).
  --
  -- Obstruction: sum_powersetCard_prod_le_exp gives (e*Λ/(k-1))^(k-1) where Λ = sum g,
  -- but Λ is not bounded by k-1 when log log D is large. The rank induction needed to
  -- handle this gap (peeling k down to 6) is not available in the codebase; see PROGRESS.md:
  -- "sum g <= k - 1, false at k = 8 whenever log log D > 7".
  --
  -- This is left as a sorry pending the missing rank-induction lemma.
  have h₁ : (0 : ℝ) < Real.exp Real.eulerMascheroniConstant := Real.exp_pos _
  sorry
/-- Elementary symmetric sum bound for a fixed cardinality: if `Λ = ∑ p ∈ S, w p ≤ r` and
`0 ≤ w`, then the weight of the `r`-element subsets of `S` is at most `(e Λ / r)^r`. -/
private lemma sum_powersetCard_prod_le_exp (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p)
    (r : ℕ) (hr : 1 ≤ r) (hΛ : ∑ p ∈ S, w p ≤ (r : ℝ)) :
    ∑ T ∈ S.powersetCard r, ∏ p ∈ T, w p ≤
      (Real.exp 1 * (∑ p ∈ S, w p) / (r : ℝ)) ^ r := by
  set Λ := ∑ p ∈ S, w p with hΛdef
  have hΛ0 : 0 ≤ Λ := Finset.sum_nonneg hw
  by_cases hlam : Λ = 0
  · have hzero : ∀ T ∈ S.powersetCard r, ∏ p ∈ T, w p = 0 := by
      intro T hT
      have hTsub : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      have hcard : T.card = r := (Finset.mem_powersetCard.mp hT).2
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p, hp⟩ := hne
      have hle : w p ≤ ∑ q ∈ S, w q :=
        Finset.single_le_sum (fun q hq => hw q hq) (hTsub hp)
      have hp0 : w p = 0 := le_antisymm (by linarith) (hw p (hTsub hp))
      exact Finset.prod_eq_zero hp hp0
    rw [Finset.sum_eq_zero hzero]
    have : Real.exp 1 * Λ / (r : ℝ) = 0 := by simp [hlam]
    rw [this]
    exact le_of_eq (by rw [zero_pow (by omega)])
  · have hΛpos : 0 < Λ := lt_of_le_of_ne hΛ0 (Ne.symm hlam)
    set t : ℝ := (r : ℝ) / Λ with htdef
    have ht1 : 1 ≤ t := by
      rw [htdef, le_div_iff₀ hΛpos]
      simpa using hΛ
    have htpos : 0 < t := by linarith
    have htne : t ≠ 0 := htpos.ne'
    have hterm : ∀ T ∈ S.powersetCard r,
        ∏ p ∈ T, w p ≤ t⁻¹ ^ r * ∏ p ∈ T, (t * w p) := by
      intro T hT
      obtain ⟨hTsub, hcard⟩ := Finset.mem_powersetCard.mp hT
      have hprod : ∏ p ∈ T, (t * w p) = t ^ T.card * ∏ p ∈ T, w p := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [hprod, hcard]
      have hcalc : t⁻¹ ^ r * (t ^ r * ∏ p ∈ T, w p) = (t⁻¹ * t) ^ r * ∏ p ∈ T, w p := by
        rw [mul_pow]; ring
      rw [hcalc, inv_mul_cancel₀ htne, one_pow, one_mul]
    have hstep1 : ∑ T ∈ S.powersetCard r, ∏ p ∈ T, w p
        ≤ ∑ T ∈ S.powersetCard r, t⁻¹ ^ r * ∏ p ∈ T, (t * w p) :=
      Finset.sum_le_sum hterm
    have hnonneg : ∀ T ∈ S.powerset, 0 ≤ t⁻¹ ^ r * ∏ p ∈ T, (t * w p) := by
      intro T hT
      have hTsub := Finset.mem_powerset.mp hT
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr htpos.le) r)
        (Finset.prod_nonneg (fun p hp => mul_nonneg htpos.le (hw p (hTsub hp))))
    have hstep2 : ∑ T ∈ S.powersetCard r, t⁻¹ ^ r * ∏ p ∈ T, (t * w p)
        ≤ t⁻¹ ^ r * ∑ T ∈ S.powerset, ∏ p ∈ T, (t * w p) := by
      rw [Finset.mul_sum]
      have hsub : S.powersetCard r ⊆ S.powerset := by
        intro T hT
        exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T hT _ => hnonneg T hT)
    have hstep3 : ∑ T ∈ S.powerset, ∏ p ∈ T, (t * w p) = ∏ p ∈ S, (1 + t * w p) :=
      (Finset.prod_one_add (f := fun p => t * w p) S).symm
    have hstep4 : ∏ p ∈ S, (1 + t * w p) ≤ Real.exp (t * Λ) := by
      have hle : ∏ p ∈ S, (1 + t * w p) ≤ ∏ p ∈ S, Real.exp (t * w p) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have := hw p hp
          nlinarith [htpos]
        · intro p hp
          linarith [Real.add_one_le_exp (t * w p)]
      have hexp : ∏ p ∈ S, Real.exp (t * w p) = Real.exp (t * Λ) := by
        rw [← Real.exp_sum]
        congr 1
        rw [← Finset.mul_sum, hΛdef]
      exact hle.trans_eq hexp
    have hstep5 : t⁻¹ ^ r * ∑ T ∈ S.powerset, ∏ p ∈ T, (t * w p)
        ≤ t⁻¹ ^ r * Real.exp (t * Λ) :=
      mul_le_mul_of_nonneg_left (by rw [hstep3]; exact hstep4)
        (pow_nonneg (inv_nonneg.mpr htpos.le) r)
    have hfinal : t⁻¹ ^ r * Real.exp (t * Λ) = (Real.exp 1 * Λ / (r : ℝ)) ^ r := by
      have htΛ : t * Λ = (r : ℝ) := by
        rw [htdef]; field_simp
      rw [htΛ]
      have htr : t⁻¹ = Λ / (r : ℝ) := by
        rw [htdef]; field_simp
      rw [htr]
      have hexpr : Real.exp (r : ℝ) = Real.exp 1 ^ r := by
        rw [← Real.exp_nat_mul]
        simp
      rw [hexpr, ← mul_pow]
      ring
    exact hstep1.trans (hstep2.trans (hstep5.trans_eq hfinal))

/-- Window sum bound from the density hypothesis: if the window `[a,b)` has ratio at most `q^2`
and `log a ≥ log D / (n+2)`, the mass of the window is at most `(n+2)(2 log q + K) / log D`. -/
private lemma cai118_window_bound (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {a b q : ℝ} {n : ℕ} (hD1 : 1 < D) (ha : 2 ≤ a) (hb : b ≤ Real.sqrt D)
    (hbc : b ≤ a * q ^ 2) (hq1 : 1 ≤ q)
    (hlog : Real.log D / ((n : ℝ) + 2) ≤ Real.log a) :
    ∑ p ∈ PP.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), g p ≤
      ((n : ℝ) + 2) * (2 * Real.log q + K) / Real.log D := by
  have hLpos : 0 < Real.log D := Real.log_pos hD1
  have hqpos : 0 < q := by linarith
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
  have hnpos : 0 ≤ (n : ℝ) + 2 := by positivity
  have hRHS_nonneg : 0 ≤ ((n : ℝ) + 2) * (2 * Real.log q + K) / Real.log D := by
    apply div_nonneg _ hLpos.le
    apply mul_nonneg hnpos
    nlinarith
  by_cases hab : a < b
  · have hlogapos : 0 < Real.log a := Real.log_pos (by linarith)
    have hsum := cai118TwoG_window_sum_le K hK hg hA (w := a) (z' := b) ha hab hb
    refine hsum.trans ?_
    have hlogb_le : Real.log b ≤ Real.log a + 2 * Real.log q := by
      have h1 := Real.log_le_log (by linarith : 0 < b) hbc
      rw [Real.log_mul (by linarith : a ≠ 0) (pow_ne_zero 2 hqpos.ne')] at h1
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith
    have hla_inv : 1 / Real.log a ≤ ((n : ℝ) + 2) / Real.log D := by
      have h1 : Real.log D ≤ ((n : ℝ) + 2) * Real.log a := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)] at hlog
        linarith
      rw [div_le_div_iff₀ hlogapos hLpos]
      simpa using h1
    have h2le : 2 * Real.log q / Real.log a ≤ 2 * Real.log q * ((n : ℝ) + 2) / Real.log D := by
      calc 2 * Real.log q / Real.log a = 2 * Real.log q * (1 / Real.log a) := by ring
        _ ≤ 2 * Real.log q * (((n : ℝ) + 2) / Real.log D) :=
            mul_le_mul_of_nonneg_left hla_inv (by positivity)
        _ = 2 * Real.log q * ((n : ℝ) + 2) / Real.log D := by ring
    have hu : Real.log b / Real.log a ≤ 1 + 2 * Real.log q * ((n : ℝ) + 2) / Real.log D := by
      have h1 : Real.log b / Real.log a ≤ 1 + 2 * Real.log q / Real.log a := by
        rw [div_le_iff₀ hlogapos]
        have h2 : (1 + 2 * Real.log q / Real.log a) * Real.log a
            = Real.log a + 2 * Real.log q := by
          field_simp [hlogapos.ne']
        rw [h2]
        linarith
      linarith
    have hlogratio : Real.log (Real.log b / Real.log a) ≤
        2 * Real.log q * ((n : ℝ) + 2) / Real.log D := by
      have hpos : 0 < Real.log b / Real.log a := by
        apply div_pos (Real.log_pos (by linarith)) hlogapos
      have hle1 : Real.log (Real.log b / Real.log a) ≤ Real.log b / Real.log a - 1 :=
        Real.log_le_sub_one_of_pos hpos
      linarith
    have hKle : K / Real.log a ≤ K * ((n : ℝ) + 2) / Real.log D := by
      calc K / Real.log a = K * (1 / Real.log a) := by ring
        _ ≤ K * (((n : ℝ) + 2) / Real.log D) := mul_le_mul_of_nonneg_left hla_inv hK.le
        _ = K * ((n : ℝ) + 2) / Real.log D := by ring
    calc Real.log (Real.log b / Real.log a) + K / Real.log a
        ≤ 2 * Real.log q * ((n : ℝ) + 2) / Real.log D + K * ((n : ℝ) + 2) / Real.log D :=
          add_le_add hlogratio hKle
      _ = ((n : ℝ) + 2) * (2 * Real.log q + K) / Real.log D := by ring
  · have hemp : PP.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b) = ∅ := by
      apply Finset.filter_false_of_mem
      intro p hp h
      exact hab (by linarith [h.2])
    rw [hemp, Finset.sum_empty]
    exact hRHS_nonneg

/-- Abel-type bound for the smallest prime sum: `∑ V(q) g(q) (2 log q + K)` is at most
`V(PP) (log D (1 + K/log 2) ∑ g + K)`. -/
private lemma cai118_q_sum_bound (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD4 : 4 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w)) :
    ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        (2 * Real.log (q : ℝ) + K)
      ≤ (∏ p ∈ PP, (1 - g p)) *
          (Real.log D * (1 + K / Real.log 2) * (∑ p ∈ PP, g p)) + K := by
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < Real.log D := Real.log_pos (by linarith : (1:ℝ) < D)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2ge : Real.log 2 ≤ Real.log 2 := le_rfl
  set V := ∏ p ∈ PP, (1 - g p) with hVdef
  have hVpos : 0 < V := Finset.prod_pos (fun p hp => by
    have := (hg p hp).2; linarith)
  have hV_nonneg : 0 ≤ V := hVpos.le
  have hpoint : ∀ q ∈ PP,
      (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (2 * Real.log (q : ℝ) + K)
        ≤ V * (Real.log D * (1 + K / Real.log 2) * g q) + K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := by
    intro q hq
    have hqprime := (hPP q hq).1
    have hq2 : 2 ≤ q := hqprime.two_le
    have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hqpos : 0 < (q : ℝ) := by linarith
    have hlogqpos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
    have hVqpos : 0 < ∏ p ∈ PP.filter (fun p => p < q), (1 - g p) :=
      Finset.prod_pos (fun p hp => by
        have hpP : p ∈ PP := (Finset.mem_filter.mp hp).1
        have := (hg p hpP).2; linarith)
    have hVq_nonneg : 0 ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) := hVqpos.le
    -- split V into before q and at/after q
    have hsplit : (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) *
        (∏ p ∈ PP.filter (fun p => ¬ p < q), (1 - g p)) = V := by
      rw [hVdef, ← Finset.prod_filter_mul_prod_filter_not PP (fun p => p < q) (fun p => 1 - g p)]
    have hfilter_ge : PP.filter (fun p => ¬ p < q) = PP.filter (fun p => q ≤ p) := by
      ext p; simp [Nat.le_iff_lt_or_eq, not_lt]
    have hVrest_pos : 0 < ∏ p ∈ PP.filter (fun p => ¬ p < q), (1 - g p) :=
      Finset.prod_pos (fun p hp => by
        have hpP : p ∈ PP := (Finset.mem_filter.mp hp).1
        have := (hg p hpP).2; linarith)
    -- (A) on [q, sqrt D)
    have hqlt : (q : ℝ) < Real.sqrt D := (hPP q hq).2
    have hAge : PP.filter (fun p : ℕ => (q : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D)
        = PP.filter (fun p => q ≤ p) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hp, hle, _⟩
        exact ⟨hp, by exact_mod_cast hle⟩
      · rintro ⟨hp, hle⟩
        exact ⟨hp, by exact_mod_cast hle, (hPP p hp).2⟩
    have hAq := hA (q : ℝ) (Real.sqrt D) hq2r hqlt le_rfl
    rw [hAge] at hAq
    have hlogsqrt : Real.log (Real.sqrt D) = Real.log D / 2 := Real.log_sqrt hDpos.le
    rw [hlogsqrt] at hAq
    -- Vrest⁻¹ = ∏_{q≤p}(1-g p)⁻¹
    have hVrestinv : (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p))⁻¹
        = ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹ := by
      rw [Finset.prod_inv_distrib]
    have hVq_le : (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * Real.log (q : ℝ)
        ≤ V * (Real.log D / 2 * (1 + K / Real.log 2)) := by
      have hVqeq : (∏ p ∈ PP.filter (fun p => p < q), (1 - g p))
          = V * (∏ p ∈ PP.filter (fun p => ¬ p < q), (1 - g p))⁻¹ := by
        rw [← hsplit]
        field_simp [hVrest_pos.ne']
      rw [hVqeq]
      rw [hfilter_ge, hVrestinv] at *
      -- hAq bound on Vrestinv
      have h1 : V * (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)⁻¹) * Real.log (q : ℝ)
          ≤ V * (Real.log D / 2 / Real.log (q : ℝ) * (1 + K / Real.log (q : ℝ))) * Real.log (q : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hlogqpos.le
        apply mul_le_mul_of_nonneg_left hAq hV_nonneg
      refine h1.trans ?_
      have h2 : V * (Real.log D / 2 / Real.log (q : ℝ) * (1 + K / Real.log (q : ℝ))) * Real.log (q : ℝ)
          = V * (Real.log D / 2 * (1 + K / Real.log (q : ℝ))) := by
        field_simp [hlogqpos.ne']
      rw [h2]
      apply mul_le_mul_of_nonneg_left _ hV_nonneg
      have hKq : K / Real.log (q : ℝ) ≤ K / Real.log 2 := by
        apply div_le_div_of_nonneg_left hK.le hlog2pos (by
          exact Real.log_le_log (by norm_num) hq2r)
      nlinarith
    have hgq_nonneg : 0 ≤ g q := (hg q hq).1
    calc (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (2 * Real.log (q : ℝ) + K)
        = 2 * (((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * Real.log (q : ℝ)) * g q)
            + K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := by ring
      _ ≤ 2 * ((V * (Real.log D / 2 * (1 + K / Real.log 2))) * g q)
            + K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := by
          have h1 : 2 * (((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * Real.log (q : ℝ)) * g q)
              ≤ 2 * ((V * (Real.log D / 2 * (1 + K / Real.log 2))) * g q) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right hVq_le hgq_nonneg
          linarith [h1]
      _ = V * (Real.log D * (1 + K / Real.log 2) * g q)
            + K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := by ring
  have hsum := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib] at hsum
  have hterm1 : ∑ q ∈ PP, V * (Real.log D * (1 + K / Real.log 2) * g q)
      = V * (Real.log D * (1 + K / Real.log 2) * (∑ p ∈ PP, g p)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  have hterm2 : ∑ q ∈ PP, K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q)
      ≤ K := by
    rw [← Finset.mul_sum]
    have htel := telescope_split118TwoF g PP
    have hle1 : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) ≤ 1 := by
      rw [htel]
      linarith
    exact mul_le_of_le_one_right hK.le hle1
  calc ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        (2 * Real.log (q : ℝ) + K)
      ≤ ∑ q ∈ PP, V * (Real.log D * (1 + K / Real.log 2) * g q) +
          ∑ q ∈ PP, K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := hsum
    _ = V * (Real.log D * (1 + K / Real.log 2) * (∑ p ∈ PP, g p)) +
          ∑ q ∈ PP, K * ((∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q) := by rw [hterm1]
    _ ≤ V * (Real.log D * (1 + K / Real.log 2) * (∑ p ∈ PP, g p)) + K := by
        linarith [hterm2]

open Classical in
/-- For fixed even cardinality `k ≥ 4`, the chains of length `k` in `D⁺` above `q` contributing to
the direct estimate have `max T` in a window whose sum is controlled, so they are bounded by the
`(k-1)`-fold subset sum over `PP`. -/
private lemma cai118_chain_card_le (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (k : ℕ) (hk : 4 ≤ k) (heven : Even k) (q : ℕ) (hq : q ∈ PP) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = k)),
      ∏ p ∈ T, g p
    ≤ ((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D *
        ∑ m ∈ PP.powersetCard (k - 1), ∏ p ∈ m, g p := by
  have hDpos : 0 < D := by linarith
  have hLpos : 0 < Real.log D := Real.log_pos hD1
  have hqprime : q.Prime := (hPP q hq).1
  have hq2 : 2 ≤ q := hqprime.two_le
  have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hqpos : 0 < (q : ℝ) := by linarith
  have hW_nonneg : 0 ≤ ((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D := by
    apply div_nonneg _ hLpos.le
    apply mul_nonneg (by positivity)
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1r
    nlinarith
  set S : Finset (Finset ℕ) := (PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = k)) with hSdef
  have hS_pow : ∀ T ∈ S, T ∈ (PP.filter (fun p => q < p)).powerset :=
    fun T hT => (Finset.mem_filter.mp hT).1
  have hS_cond : ∀ T ∈ S,
      (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = k) :=
    fun T hT => (Finset.mem_filter.mp hT).2
  have hS_sub_PP : ∀ T ∈ S, T ⊆ PP := by
    intro T hT x hx
    exact (Finset.mem_filter.mp (Finset.mem_powerset.mp (hS_pow T hT) hx)).1
  have hS_gt_q : ∀ T ∈ S, ∀ x ∈ T, q < x := by
    intro T hT x hx
    exact (Finset.mem_filter.mp (Finset.mem_powerset.mp (hS_pow T hT) hx)).2
  have hS_card : ∀ T ∈ S, T.card = k := fun T hT => (hS_cond T hT).2
  have hS_ne : ∀ T ∈ S, T.Nonempty := by
    intro T hT
    exact Finset.card_pos.mp (by rw [hS_card T hT]; omega)
  have hS_ross : ∀ T ∈ S, rosserUpper118TwoI D T := fun T hT => (hS_cond T hT).1.1.1
  have hS_Dle : ∀ T ∈ S, D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3 :=
    fun T hT => (hS_cond T hT).1.1.2.2
  let φ : Finset ℕ → Finset ℕ := fun T => if h : T.Nonempty then T.erase (T.max' h) else ∅
  have hφ_eq : ∀ (T : Finset ℕ) (hT : T ∈ S), φ T = T.erase (T.max' (hS_ne T hT)) := by
    intro T hT
    simp only [φ]
    rw [dif_pos (hS_ne T hT)]
  have hfiber : ∀ m ∈ S.image φ,
      ∑ T ∈ S.filter (fun T => φ T = m), ∏ p ∈ T, g p
        ≤ ((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D *
            ∏ p ∈ m, g p := by
    intro m hm
    obtain ⟨T0, hT0S, hT0φ⟩ := Finset.mem_image.mp hm
    have hT0ne := hS_ne T0 hT0S
    have hm_eq : m = T0.erase (T0.max' hT0ne) := by
      rw [← hT0φ, hφ_eq T0 hT0S]
    have hm_card : m.card = k - 1 := by
      rw [hm_eq, Finset.card_erase_of_mem (Finset.max'_mem T0 hT0ne), hS_card T0 hT0S]
    have hm_sub_PP : m ⊆ PP := by
      intro x hx
      rw [hm_eq] at hx
      exact hS_sub_PP T0 hT0S (Finset.mem_of_mem_erase hx)
    have hm_gt_q : ∀ x ∈ m, q < x := by
      intro x hx
      rw [hm_eq] at hx
      exact hS_gt_q T0 hT0S x (Finset.mem_of_mem_erase hx)
    have hm_ne : m.Nonempty := Finset.card_pos.mp (by omega)
    set pk := m.min' hm_ne with hpkdef
    have hpk_m : pk ∈ m := Finset.min'_mem m hm_ne
    have hpk_le : ∀ x ∈ m, pk ≤ x := fun x hx => Finset.min'_le m x hx
    have hmerase_card : (m.erase pk).card = k - 2 := by
      rw [Finset.card_erase_of_mem hpk_m, hm_card]; omega
    have hmerase_ne : (m.erase pk).Nonempty := Finset.card_pos.mp (by omega)
    set pkm1 := (m.erase pk).min' hmerase_ne with hpkm1def
    have hpkm1_mem_erase : pkm1 ∈ m.erase pk := Finset.min'_mem _ _
    have hpkm1_m : pkm1 ∈ m := Finset.mem_of_mem_erase hpkm1_mem_erase
    have hpkm1_le : ∀ x ∈ m.erase pk, pkm1 ≤ x := fun x hx => Finset.min'_le _ x hx
    have hpk_lt_pkm1 : pk < pkm1 := by
      have hne : pk ≠ pkm1 := Ne.symm (Finset.mem_erase.mp hpkm1_mem_erase).1
      exact lt_of_le_of_ne (hpk_le pkm1 hpkm1_m) hne
    have hpk_PP : pk ∈ PP := hm_sub_PP hpk_m
    have hpkm1_PP : pkm1 ∈ PP := hm_sub_PP hpkm1_m
    have hpk_pos : (0 : ℝ) < (pk : ℝ) := by exact_mod_cast (hPP pk hpk_PP).1.pos
    have hpkm1_pos : (0 : ℝ) < (pkm1 : ℝ) := by exact_mod_cast (hPP pkm1 hpkm1_PP).1.pos
    have hq_lt_pk : q < pk := hm_gt_q pk hpk_m
    have hq_lt_pkm1 : q < pkm1 := hm_gt_q pkm1 hpkm1_m
    set Pm : ℕ := ∏ p ∈ m, p with hPmdef
    have hPm_pos_nat : 0 < Pm := Finset.prod_pos (fun p hp => (hPP p (hm_sub_PP hp)).1.pos)
    have hPm_pos : (0 : ℝ) < (Pm : ℝ) := by exact_mod_cast hPm_pos_nat
    have hq3pos : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    set a : ℝ := max 2 (max (D / ((Pm : ℝ) * (q : ℝ) ^ 3))
      (Real.exp (Real.log D / ((k : ℝ) + 3)))) with hadef
    set b : ℝ := min (D * (pk : ℝ) / ((Pm : ℝ) * (pkm1 : ℝ) ^ 2)) (Real.sqrt D) with hbdef
    have ha2 : 2 ≤ a := le_max_left _ _
    have haw : D / ((Pm : ℝ) * (q : ℝ) ^ 3) ≤ a :=
      le_trans (le_max_left _ _) (le_max_right 2 _)
    have hae : Real.exp (Real.log D / ((k : ℝ) + 3)) ≤ a :=
      le_trans (le_max_right _ _) (le_max_right 2 _)
    have hb_le_z : b ≤ D * (pk : ℝ) / ((Pm : ℝ) * (pkm1 : ℝ) ^ 2) := min_le_left _ _
    have hb_le_sqrt : b ≤ Real.sqrt D := min_le_right _ _
    have hz_le : D * (pk : ℝ) / ((Pm : ℝ) * (pkm1 : ℝ) ^ 2) ≤ D / ((Pm : ℝ) * (q : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpkq : (pk : ℝ) * (q : ℝ) ≤ (pkm1 : ℝ) ^ 2 := by
        have h1 : (pk : ℝ) < (pkm1 : ℝ) := by exact_mod_cast hpk_lt_pkm1
        have h2 : (q : ℝ) < (pk : ℝ) := by exact_mod_cast hq_lt_pk
        nlinarith [hpk_pos, hpkm1_pos, hqpos]
      calc D * (pk : ℝ) * ((Pm : ℝ) * (q : ℝ))
          = (D * (Pm : ℝ)) * ((pk : ℝ) * (q : ℝ)) := by ring
        _ ≤ (D * (Pm : ℝ)) * ((pkm1 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hpkq (by positivity)
        _ = D * ((Pm : ℝ) * (pkm1 : ℝ) ^ 2) := by ring
    have hawq : D / ((Pm : ℝ) * (q : ℝ)) ≤ a * (q : ℝ) ^ 2 := by
      have h1 : D / ((Pm : ℝ) * (q : ℝ) ^ 3) * (q : ℝ) ^ 2 = D / ((Pm : ℝ) * (q : ℝ)) := by
        field_simp [hPm_pos.ne', hqpos.ne']
      calc D / ((Pm : ℝ) * (q : ℝ))
          = D / ((Pm : ℝ) * (q : ℝ) ^ 3) * (q : ℝ) ^ 2 := h1.symm
        _ ≤ a * (q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right haw (by positivity)
    have hb_le_aq2 : b ≤ a * (q : ℝ) ^ 2 := by
      calc b ≤ D * (pk : ℝ) / ((Pm : ℝ) * (pkm1 : ℝ) ^ 2) := hb_le_z
        _ ≤ D / ((Pm : ℝ) * (q : ℝ)) := hz_le
        _ ≤ a * (q : ℝ) ^ 2 := hawq
    have hlog_a : Real.log D / ((k : ℝ) + 3) ≤ Real.log a := by
      have h1 := Real.log_le_log (Real.exp_pos _) hae
      rwa [Real.log_exp] at h1
    let F : Finset (Finset ℕ) := S.filter (fun T => φ T = m)
    let maxfun : Finset ℕ → ℕ := fun T => if h : T.Nonempty then T.max' h else 0
    have hFsub : ∀ T ∈ F, T ∈ S := fun T hT => (Finset.mem_filter.mp hT).1
    have hFφ : ∀ T ∈ F, φ T = m := fun T hT => (Finset.mem_filter.mp hT).2
    have hmaxfun : ∀ (T : Finset ℕ) (hT : T ∈ F), maxfun T = T.max' (hS_ne T (hFsub T hT)) := by
      intro T hT
      have hTne := hS_ne T (hFsub T hT)
      simp only [maxfun]
      rw [dif_pos hTne]
    have hT_erase : ∀ (T : Finset ℕ) (hT : T ∈ F), T.erase (T.max' (hS_ne T (hFsub T hT))) = m := by
      intro T hT
      have h1 := hφ_eq T (hFsub T hT)
      rw [← h1]
      exact hFφ T hT
    have hT_eq_insert : ∀ (T : Finset ℕ) (hT : T ∈ F), insert (T.max' (hS_ne T (hFsub T hT))) m = T := by
      intro T hT
      rw [← hT_erase T hT]
      exact Finset.insert_erase (Finset.max'_mem T (hS_ne T (hFsub T hT)))
    have hmaxmem : ∀ T ∈ F, maxfun T ∈ PP.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b) := by
      intro T hT
      have hTS : T ∈ S := hFsub T hT
      have hTne := hS_ne T hTS
      set p1 := T.max' (hS_ne T hTS) with hp1def
      have hmaxfun_eq : maxfun T = p1 := by
        rw [hmaxfun T hT]
      have hp1T : p1 ∈ T := Finset.max'_mem T (hS_ne T hTS)
      have hp1_le : ∀ x ∈ T, x ≤ p1 := fun x hx => Finset.le_max' T x hx
      have herase_eq : T.erase p1 = m := by
        rw [hp1def]; exact hT_erase T hT
      have hT_eq_ins : T = insert p1 m := by
        rw [← herase_eq]
        exact (Finset.insert_erase hp1T).symm
      have hp1_not_m : p1 ∉ m := by
        intro hmem
        rw [← herase_eq] at hmem
        exact (Finset.notMem_erase p1 T) hmem
      have hgt_m : ∀ x ∈ m, x < p1 := by
        intro x hx
        have hxT : x ∈ T := by rw [hT_eq_ins]; exact Finset.mem_insert_of_mem hx
        have hne : x ≠ p1 := by
          intro h; rw [h] at hx; exact hp1_not_m hx
        exact lt_of_le_of_ne (hp1_le x hxT) hne
      have hp1PP : p1 ∈ PP := hS_sub_PP T hTS hp1T
      have hp1q : q < p1 := hS_gt_q T hTS p1 hp1T
      have hp1_pos : (0 : ℝ) < (p1 : ℝ) := by
        have := (hPP p1 hp1PP).1.pos
        exact_mod_cast this
      have hp1_two : (2 : ℝ) ≤ (p1 : ℝ) := by
        have := (hPP p1 hp1PP).1.two_le
        exact_mod_cast this
      -- product identity
      have hprod_T : ∏ p ∈ T, p = p1 * Pm := by
        rw [hT_eq_ins, Finset.prod_insert hp1_not_m, hPmdef]
      have hDle := hS_Dle T hTS
      rw [hprod_T] at hDle
      push_cast at hDle
      -- p1 ≥ w
      have hp1_ge_w : D / ((Pm : ℝ) * (q : ℝ) ^ 3) ≤ (p1 : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [hDle]
      -- p1 ≥ exp(L/(k+3))
      have hprod_le_pow : ∏ p ∈ T, (p : ℝ) ≤ (p1 : ℝ) ^ k := by
        calc ∏ p ∈ T, (p : ℝ) ≤ ∏ _p ∈ T, (p1 : ℝ) := by
              apply Finset.prod_le_prod₀
              · intro p hp; positivity
              · intro p hp
                exact_mod_cast hp1_le p hp
          _ = (p1 : ℝ) ^ T.card := by rw [Finset.prod_const]
          _ = (p1 : ℝ) ^ k := by rw [hS_card T hTS]
      have hq3_le : (q : ℝ) ^ 3 ≤ (p1 : ℝ) ^ 3 := by
        apply pow_le_pow_left₀ (by positivity)
        have : q ≤ p1 := le_of_lt hp1q
        exact_mod_cast this
      have hD_le_pow : D ≤ (p1 : ℝ) ^ (k + 3) := by
        calc D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3 := hS_Dle T hTS
          _ = (∏ p ∈ T, (p : ℝ)) * (q : ℝ) ^ 3 := by push_cast; rfl
          _ ≤ (p1 : ℝ) ^ k * (p1 : ℝ) ^ 3 := mul_le_mul hprod_le_pow hq3_le (by positivity) (by positivity)
          _ = (p1 : ℝ) ^ (k + 3) := by rw [← pow_add]
      have hp1_ge_exp : Real.exp (Real.log D / ((k : ℝ) + 3)) ≤ (p1 : ℝ) := by
        have hlog_le : Real.log D ≤ ((k : ℝ) + 3) * Real.log (p1 : ℝ) := by
          have h1 := Real.log_le_log hDpos hD_le_pow
          rw [Real.log_pow] at h1
          push_cast at h1
          exact h1
        have h2 : Real.log D / ((k : ℝ) + 3) ≤ Real.log (p1 : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        calc Real.exp (Real.log D / ((k : ℝ) + 3)) ≤ Real.exp (Real.log (p1 : ℝ)) :=
              Real.exp_le_exp.mpr h2
          _ = (p1 : ℝ) := Real.exp_log hp1_pos
      -- p1 < z'
      have hp1_lt_z : (p1 : ℝ) < D * (pk : ℝ) / ((Pm : ℝ) * (pkm1 : ℝ) ^ 2) := by
        have hpkm1_T : pkm1 ∈ T := by
          rw [hT_eq_ins]; exact Finset.mem_insert_of_mem hpkm1_m
        have hpk_T : pk ∈ T := by
          rw [hT_eq_ins]; exact Finset.mem_insert_of_mem hpk_m
        have hfilt_eq : T.filter (fun p => pkm1 ≤ p) = T.erase pk := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hxT, hle⟩
            refine ⟨?_, hxT⟩
            intro hxpk
            rw [hxpk] at hle
            exact absurd hle (not_le.mpr hpk_lt_pkm1)
          · rintro ⟨hne, hxT⟩
            refine ⟨hxT, ?_⟩
            rw [hT_eq_ins] at hxT
            rcases Finset.mem_insert.mp hxT with rfl | hxm
            · exact le_of_lt (hgt_m pkm1 hpkm1_m)
            · exact hpkm1_le x (Finset.mem_erase.mpr ⟨hne, hxm⟩)
        have hodd : Odd (T.filter (fun p => pkm1 ≤ p)).card := by
          rw [hfilt_eq, Finset.card_erase_of_mem hpk_T, hS_card T hTS]
          rcases heven with ⟨j, hj⟩
          exact ⟨j - 1, by omega⟩
        have hross := hS_ross T hTS pkm1 hpkm1_T hodd
        have hfilt2 : T.filter (fun p => pkm1 < p) = (T.erase pk).erase pkm1 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hxT, hlt⟩
            refine ⟨?_, ?_, hxT⟩
            · intro hx; rw [hx] at hlt; exact lt_irrefl _ hlt
            · intro hx; rw [hx] at hlt; exact absurd hlt (not_lt.mpr (le_of_lt hpk_lt_pkm1))
          · rintro ⟨hne1, hne2, hxT⟩
            refine ⟨hxT, ?_⟩
            rw [hT_eq_ins] at hxT
            rcases Finset.mem_insert.mp hxT with rfl | hxm
            · exact hgt_m pkm1 hpkm1_m
            · have hxm' : x ∈ m.erase pk := Finset.mem_erase.mpr ⟨hne2, hxm⟩
              exact lt_of_le_of_ne (hpkm1_le x hxm') (Ne.symm hne1)
        rw [hfilt2] at hross
        set R : ℕ := ∏ p ∈ (T.erase pk).erase pkm1, p with hRdef
        -- product relation pk * pkm1 * R = p1 * Pm
        have hRmem : pkm1 ∈ T.erase pk :=
          Finset.mem_erase.mpr ⟨ne_of_gt hpk_lt_pkm1, hpkm1_T⟩
        have hprod1 : pk * ∏ p ∈ T.erase pk, p = ∏ p ∈ T, p := Finset.mul_prod_erase T (fun p => p) hpk_T
        have hprod2 : pkm1 * ∏ p ∈ (T.erase pk).erase pkm1, p = ∏ p ∈ T.erase pk, p :=
          Finset.mul_prod_erase (T.erase pk) (fun p => p) hRmem
        have hnat : pk * pkm1 * R = p1 * Pm := by
          rw [hRdef]
          calc pk * pkm1 * ∏ p ∈ (T.erase pk).erase pkm1, p
              = pk * (pkm1 * ∏ p ∈ (T.erase pk).erase pkm1, p) := by ring
            _ = pk * ∏ p ∈ T.erase pk, p := by rw [hprod2]
            _ = ∏ p ∈ T, p := hprod1
            _ = p1 * Pm := hprod_T
        have hnatR : ((∏ p ∈ (T.erase pk).erase pkm1, p : ℕ) : ℝ) = (R : ℝ) := by rw [hRdef]
        -- from hross: R * pkm1^3 < D
        rw [hnatR] at hross
        have hpos_pk : (0 : ℝ) < (pk : ℝ) := hpk_pos
        have hmul := mul_lt_mul_of_pos_left hross hpos_pk
        have hcast : (pk : ℝ) * ((R : ℝ) * (pkm1 : ℝ) ^ 3) = ((p1 : ℝ) * (Pm : ℝ) * (pkm1 : ℝ) ^ 2) := by
          have hnat_cast : ((pk : ℝ) * (pkm1 : ℝ) * (R : ℝ)) = (p1 : ℝ) * (Pm : ℝ) := by
            have h := congrArg (fun n : ℕ => (n : ℝ)) hnat
            simpa [Nat.cast_mul] using h
          calc (pk : ℝ) * ((R : ℝ) * (pkm1 : ℝ) ^ 3)
              = ((pk : ℝ) * (pkm1 : ℝ) * (R : ℝ)) * (pkm1 : ℝ) ^ 2 := by ring
            _ = (p1 : ℝ) * (Pm : ℝ) * (pkm1 : ℝ) ^ 2 := by rw [hnat_cast]
        rw [hcast] at hmul
        have hden : (0 : ℝ) < (Pm : ℝ) * (pkm1 : ℝ) ^ 2 := by positivity
        rw [lt_div_iff₀ hden]
        nlinarith [hmul]
      have hp1_lt_b : (p1 : ℝ) < b := by
        have hsqrt : (p1 : ℝ) < Real.sqrt D := by
          exact (hPP p1 hp1PP).2
        exact lt_min hp1_lt_z hsqrt
      have ha_le_p1 : a ≤ (p1 : ℝ) := by
        rw [hadef]
        exact max_le hp1_two (max_le hp1_ge_w hp1_ge_exp)
      have hp1_lt_b' : (p1 : ℝ) < b := hp1_lt_b
      have : a ≤ (p1 : ℝ) := ha_le_p1
      rw [hmaxfun_eq]
      exact Finset.mem_filter.mpr ⟨hp1PP, ⟨this, hp1_lt_b'⟩⟩
    have hinj : ∀ T1 ∈ F, ∀ T2 ∈ F, maxfun T1 = maxfun T2 → T1 = T2 := by
      intro T1 hT1 T2 hT2 hmax
      have h1 := hT_eq_insert T1 hT1
      have h2 := hT_eq_insert T2 hT2
      have hmax1 : maxfun T1 = T1.max' (hS_ne T1 (hFsub T1 hT1)) := hmaxfun T1 hT1
      have hmax2 : maxfun T2 = T2.max' (hS_ne T2 (hFsub T2 hT2)) := hmaxfun T2 hT2
      calc T1 = insert (T1.max' (hS_ne T1 (hFsub T1 hT1))) m := h1.symm
        _ = insert (maxfun T1) m := by rw [hmax1]
        _ = insert (maxfun T2) m := by rw [hmax]
        _ = insert (T2.max' (hS_ne T2 (hFsub T2 hT2))) m := by rw [hmax2]
        _ = T2 := h2
    have hfiber_sum : ∑ T ∈ F, ∏ p ∈ T, g p = (∑ T ∈ F, g (maxfun T)) * ∏ p ∈ m, g p := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro T hT
      have hTS := hFsub T hT
      have hTne := hS_ne T hTS
      have hp1T : maxfun T ∈ T := by
        rw [hmaxfun T hT]; exact Finset.max'_mem T hTne
      have herase : T.erase (maxfun T) = m := by
        rw [hmaxfun T hT]
        exact hT_erase T hT
      calc ∏ p ∈ T, g p = g (maxfun T) * ∏ p ∈ T.erase (maxfun T), g p :=
            (Finset.mul_prod_erase T g hp1T).symm
        _ = g (maxfun T) * ∏ p ∈ m, g p := by rw [herase]
    have hsum_le : ∑ T ∈ F, g (maxfun T) ≤
        ∑ p ∈ PP.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), g p := by
      have hinj' : Set.InjOn maxfun (F : Set (Finset ℕ)) := fun x hx y hy h => hinj x hx y hy h
      rw [← Finset.sum_image (s := F) (g := maxfun) hinj']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp hp
        exact hmaxmem T hTF
      · intro p hp _
        exact (hg p (Finset.mem_filter.mp hp).1).1
    have hwindow : ∑ p ∈ PP.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), g p ≤
        ((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D := by
      have hk1 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      have := cai118_window_bound K hK hg hA (D := D) (PP := PP) (n := k + 1)
        hD1 ha2 hb_le_sqrt hb_le_aq2 hq1r (by rw [hk1]; exact hlog_a)
      rwa [hk1] at this
    calc ∑ T ∈ F, ∏ p ∈ T, g p
        = (∑ T ∈ F, g (maxfun T)) * ∏ p ∈ m, g p := hfiber_sum
      _ ≤ (∑ p ∈ PP.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), g p) * ∏ p ∈ m, g p :=
          mul_le_mul_of_nonneg_right hsum_le
            (Finset.prod_nonneg (fun p hp => (hg p (hm_sub_PP hp)).1))
      _ ≤ (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D) * ∏ p ∈ m, g p :=
          mul_le_mul_of_nonneg_right hwindow
            (Finset.prod_nonneg (fun p hp => (hg p (hm_sub_PP hp)).1))
      _ = ((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D * ∏ p ∈ m, g p := by ring
  have hfiber_total := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image φ) (g := φ)
    (fun T hT => Finset.mem_image_of_mem φ hT) (fun T => ∏ p ∈ T, g p)
  calc ∑ T ∈ S, ∏ p ∈ T, g p
      = ∑ m ∈ S.image φ, ∑ T ∈ S.filter (fun T => φ T = m), ∏ p ∈ T, g p := hfiber_total.symm
    _ ≤ ∑ m ∈ S.image φ, (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D) *
          ∏ p ∈ m, g p := Finset.sum_le_sum hfiber
    _ = (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D) *
          ∑ m ∈ S.image φ, ∏ p ∈ m, g p := by rw [Finset.mul_sum]
    _ ≤ (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D) *
          ∑ m ∈ PP.powersetCard (k - 1), ∏ p ∈ m, g p := by
        apply mul_le_mul_of_nonneg_left _ hW_nonneg
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm
          obtain ⟨T, hTS, rfl⟩ := Finset.mem_image.mp hm
          have hTne := hS_ne T hTS
          rw [hφ_eq T hTS]
          refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
          · intro x hx
            exact hS_sub_PP T hTS (Finset.mem_of_mem_erase hx)
          · rw [Finset.card_erase_of_mem (Finset.max'_mem T hTne), hS_card T hTS]
        · intro m hm _
          exact Finset.prod_nonneg (fun p hp => (hg p ((Finset.mem_powersetCard.mp hm).1 hp)).1)

private lemma geom_sum_range_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, ρ ^ j ≤ 1 / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := by linarith
  rw [le_div_iff₀ hpos, mul_comm]
  have hid : (1 - ρ) * ∑ j ∈ Finset.range N, ρ ^ j = 1 - ρ ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  rw [hid]
  have hpow : 0 ≤ ρ ^ N := pow_nonneg h0 N
  linarith

private lemma geom_weighted_sum_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, (j : ℝ) * ρ ^ j ≤ 1 / (1 - ρ) ^ 2 := by
  have hpos : 0 < 1 - ρ := by linarith
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [le_div_iff₀ (pow_pos hpos 2), mul_comm]
    have hid : (1 - ρ) ^ 2 * ∑ j ∈ Finset.range (N + 1), (j : ℝ) * ρ ^ j
        = ρ - (N + 1 : ℝ) * ρ ^ (N + 1) + (N : ℝ) * ρ ^ (N + 2) := by
      induction N with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        push_cast
        ring
    rw [hid]
    have hρN : 0 ≤ ρ ^ (N + 1) := pow_nonneg h0 _
    have hcoef : 0 ≤ (N + 1 : ℝ) - (N : ℝ) * ρ := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      nlinarith
    have hnonneg : 0 ≤ ρ ^ (N + 1) * ((N + 1 : ℝ) - (N : ℝ) * ρ) := mul_nonneg hρN hcoef
    have heq : ρ - (N + 1 : ℝ) * ρ ^ (N + 1) + (N : ℝ) * ρ ^ (N + 2)
        = ρ - ρ ^ (N + 1) * ((N + 1 : ℝ) - (N : ℝ) * ρ) := by
      rw [pow_succ]; ring
    rw [heq]
    linarith

private lemma geom_linear_sum_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (R N : ℕ) :
    ∑ j ∈ Finset.range N, ((R : ℝ) + (j : ℝ) + 4) * ρ ^ (R + j) ≤
      ρ ^ R * (((R : ℝ) + 4) / (1 - ρ) + 1 / (1 - ρ) ^ 2) := by
  have hpos : 0 < 1 - ρ := by linarith
  have hpowR : 0 ≤ ρ ^ R := pow_nonneg h0 R
  have hsplit : ∀ j : ℕ, ((R : ℝ) + (j : ℝ) + 4) * ρ ^ (R + j)
      = ρ ^ R * (((R : ℝ) + 4) * ρ ^ j + (j : ℝ) * ρ ^ j) := by
    intro j
    rw [pow_add]
    ring
  calc ∑ j ∈ Finset.range N, ((R : ℝ) + (j : ℝ) + 4) * ρ ^ (R + j)
      = ρ ^ R * ∑ j ∈ Finset.range N, (((R : ℝ) + 4) * ρ ^ j + (j : ℝ) * ρ ^ j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => hsplit j)
    _ = ρ ^ R * (((R : ℝ) + 4) * ∑ j ∈ Finset.range N, ρ ^ j +
          ∑ j ∈ Finset.range N, (j : ℝ) * ρ ^ j) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ρ ^ R * (((R : ℝ) + 4) * (1 / (1 - ρ)) + 1 / (1 - ρ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hpowR
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left (geom_sum_range_le ρ h0 h1 N) (by positivity)
        · exact geom_weighted_sum_le ρ h0 h1 N
    _ = ρ ^ R * (((R : ℝ) + 4) / (1 - ρ) + 1 / (1 - ρ) ^ 2) := by ring

open Classical in
private lemma cai118_inner_sum_bound
    (K : ℝ) (hK : 0 < K) {D : ℝ} {PP : Finset ℕ} {g : ℕ → ℝ}
    (hD1 : 1 < D)
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ q ∈ PP, 0 ≤ g q ∧ g q < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ q ∈ PP.filter (fun q : ℕ => w ≤ (q : ℝ) ∧ (q : ℝ) < z'), (1 - g q)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (q : ℕ) (hq : q ∈ PP)
    (k0 : ℕ) (hk0 : 4 ≤ k0)
    (hceil : k0 = Nat.ceil (2 * Real.log (Real.log D) / Real.log 2)) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧
            2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
      ∏ p ∈ T, g p
    ≤ ∑ k ∈ (Finset.range (PP.card + 1)).filter (fun k => k0 ≤ k ∧ Even k),
        (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / Real.log D) *
          ∑ m ∈ PP.powersetCard (k - 1), ∏ p ∈ m, g p := by
  have hLpos : 0 < Real.log D := Real.log_pos hD1
  set Sall : Finset (Finset ℕ) := (PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (((rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧
          2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))) with hSall
  set Kset : Finset ℕ := (Finset.range (PP.card + 1)).filter (fun k => k0 ≤ k ∧ Even k) with hKset
  have hcard_mem : ∀ T ∈ Sall, T.card ∈ Kset := by
    intro T hT
    have hT' := Finset.mem_filter.mp hT
    have hpow := hT'.1
    have hcond := hT'.2
    have hsub : T ⊆ PP := by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hpow hx)).1
    have hcard_le : T.card ≤ PP.card := Finset.card_le_card hsub
    have hthr : 2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ) := hcond.2
    have hk0_le : k0 ≤ T.card := by
      rw [hceil]
      exact Nat.ceil_le.mpr hthr
    have heven : Even T.card := hcond.1.1.2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨hk0_le, heven⟩⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := Sall) (t := Kset)
    (g := fun T : Finset ℕ => T.card) (f := fun T : Finset ℕ => ∏ p ∈ T, g p) hcard_mem
  rw [← hfiber]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Finset.mem_filter.mp hk
  have hk_range : k < PP.card + 1 := Finset.mem_range.mp hk'.1
  have hk_ge : k0 ≤ k := hk'.2.1
  have hk_even : Even k := hk'.2.2
  have hk4 : 4 ≤ k := le_trans hk0 hk_ge
  have hfilt_eq : Sall.filter (fun T => T.card = k) =
      (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (((rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧ T.card = k)) := by
    ext T
    simp only [Sall, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hpow, hcond, hthr⟩, hcard⟩
      exact ⟨hpow, ⟨hcond, hcard⟩⟩
    · rintro ⟨hpow, hcond, hcard⟩
      refine ⟨⟨hpow, hcond, ?_⟩, hcard⟩
      rw [hcard]
      have hle : 2 * Real.log (Real.log D) / Real.log 2 ≤ (k0 : ℝ) := by
        rw [hceil]; exact Nat.le_ceil _
      have hk0k : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
      linarith
  rw [hfilt_eq]
  exact cai118_chain_card_le K hK hD1 hPP hg hA k hk4 hk_even q hq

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
  let C1 : ℝ := (1 / (2 * Real.log 2)) * (1 + K / Real.log 2)
  let C2 : ℝ := K / Real.log 2 + |Real.log (2 * Real.log 2)| + 1
  let A : ℝ := 2 * (1 + K / Real.log 2) + K * C1
  let x0 : ℝ := 1000 * C2 + 235200000 * A / ε + 10
  refine ⟨Real.exp (Real.exp x0) + 5, fun D hD PP hPP g hg hA => ?_⟩
  have hD5 : 5 ≤ D := by
    have hpos : 0 < Real.exp (Real.exp x0) := Real.exp_pos _
    linarith
  have hD1 : 1 < D := by linarith
  have hD4 : 4 < D := by linarith
  have hDpos : 0 < D := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 7 / 10 := by
    have h := Real.log_two_lt_d9
    linarith
  have hlog2_ge : (693 : ℝ) / 1000 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hexp1_le : Real.exp 1 ≤ 272 / 100 := by
    have h := Real.exp_one_lt_d9
    linarith
  have hC1pos : 0 < C1 := by
    apply mul_pos
    · exact div_pos one_pos (by positivity)
    · have := div_pos hK hlog2pos; linarith
  have hC2_ge1 : 1 ≤ C2 := by
    have h1 : 0 ≤ |Real.log (2 * Real.log 2)| := abs_nonneg _
    have h2 : 0 < K / Real.log 2 := div_pos hK hlog2pos
    simp only [C2]; linarith
  have hC2pos : 0 < C2 := by linarith
  have hApos : 0 < A := by
    have h1 : 0 < 1 + K / Real.log 2 := by have := div_pos hK hlog2pos; linarith
    have h2 : 0 < K * C1 := mul_pos hK hC1pos
    simp only [A]; nlinarith
  have hx0_ge_C2 : 1000 * C2 ≤ x0 := by
    have h1 : 0 ≤ 235200000 * A / ε := by positivity
    simp only [x0]; linarith
  have hx0_ge_Aeps : 235200000 * A / ε ≤ x0 := by
    have h1 : 0 ≤ 1000 * C2 := by positivity
    simp only [x0]; linarith
  have hx0_ge10 : 10 ≤ x0 := by
    have h1 : 0 ≤ 1000 * C2 := by positivity
    have h2 : 0 ≤ 235200000 * A / ε := by positivity
    simp only [x0]; linarith
  set L : ℝ := Real.log D with hLdef
  have hLpos : 0 < L := Real.log_pos hD1
  have hL_ge : Real.exp x0 ≤ L := by
    have h1 : Real.exp (Real.exp x0) ≤ D := by
      have hpos : 0 < Real.exp (Real.exp x0) := Real.exp_pos _
      linarith
    have h2 := Real.log_le_log (Real.exp_pos (Real.exp x0)) h1
    rwa [Real.log_exp] at h2
  set x : ℝ := Real.log L with hxdef
  have hx_ge : x0 ≤ x := by
    have h1 := Real.log_le_log (Real.exp_pos x0) hL_ge
    rwa [Real.log_exp] at h1
  have hx_ge_C2 : 1000 * C2 ≤ x := le_trans hx0_ge_C2 hx_ge
  have hx_ge_Aeps : 235200000 * A / ε ≤ x := le_trans hx0_ge_Aeps hx_ge
  have hx_ge10 : 10 ≤ x := le_trans hx0_ge10 hx_ge
  have hx_ge1000 : 1000 ≤ x := by
    have : 1000 ≤ 1000 * C2 := by nlinarith
    linarith
  have hxpos : 0 < x := by linarith
  have hC2_le_x : C2 ≤ x / 1000 := by nlinarith
  have hC2_le_x' : C2 ≤ x := by nlinarith
  set V : ℝ := ∏ p ∈ PP, (1 - g p) with hVdef
  set Λ : ℝ := ∑ p ∈ PP, g p with hΛdef
  have hVpos : 0 < V := Finset.prod_pos (fun p hp => by have := (hg p hp).2; linarith)
  have hΛnonneg : 0 ≤ Λ := by
    rw [hΛdef]; exact Finset.sum_nonneg (fun p hp => (hg p hp).1)
  have hsqrtD2 : (2 : ℝ) < Real.sqrt D := by
    have h4 : (2 : ℝ) ^ 2 < D := by norm_num; linarith
    exact (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)).mpr h4
  have hfilt_PP : PP.filter (fun p : ℕ => 2 ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) = PP := by
    apply Finset.filter_true_of_mem
    intro p hp
    have hprime := (hPP p hp).1
    exact ⟨by exact_mod_cast hprime.two_le, (hPP p hp).2⟩
  have hlogsqrt : Real.log (Real.sqrt D) = L / 2 := by
    rw [hLdef]
    exact Real.log_sqrt hDpos.le
  have hA2 := hA 2 (Real.sqrt D) (le_refl 2) hsqrtD2 le_rfl
  rw [hfilt_PP, hlogsqrt] at hA2
  have hA2' : ∏ p ∈ PP, (1 - g p)⁻¹ ≤ C1 * L := by
    refine hA2.trans_eq ?_
    simp only [C1]
    field_simp [hlog2pos.ne']
  have hVinv : V * (∏ p ∈ PP, (1 - g p)⁻¹) = 1 := by
    rw [hVdef, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have h1 : (1 - g p) ≠ 0 := by have := (hg p hp).2; linarith
    exact mul_inv_cancel₀ h1
  have hVlow : 1 / (C1 * L) ≤ V := by
    have hdenpos : 0 < C1 * L := mul_pos hC1pos hLpos
    rw [div_le_iff₀ hdenpos]
    have h1 : 1 ≤ V * (C1 * L) := by
      calc (1 : ℝ) = V * (∏ p ∈ PP, (1 - g p)⁻¹) := hVinv.symm
        _ ≤ V * (C1 * L) := mul_le_mul_of_nonneg_left hA2' hVpos.le
    linarith
  have hΛle : Λ ≤ x + C2 := by
    have hW := cai118TwoG_window_sum_le K hK hg hA (w := 2) (z' := Real.sqrt D)
      (by norm_num) hsqrtD2 le_rfl
    rw [hfilt_PP, hlogsqrt] at hW
    have h2log2pos : 0 < 2 * Real.log 2 := by positivity
    have hEq : (L / 2) / Real.log 2 = L / (2 * Real.log 2) := by field_simp
    have hlogratio : Real.log ((L / 2) / Real.log 2) = x - Real.log (2 * Real.log 2) := by
      rw [hEq, Real.log_div hLpos.ne' h2log2pos.ne', hxdef]
    rw [hlogratio] at hW
    have habs : -Real.log (2 * Real.log 2) ≤ |Real.log (2 * Real.log 2)| := neg_le_abs _
    have hC2eq : C2 = K / Real.log 2 + |Real.log (2 * Real.log 2)| + 1 := rfl
    linarith
  set k0 : ℕ := Nat.ceil (2 * Real.log (Real.log D) / Real.log 2) with hk0def
  have hthr_eq : 2 * Real.log (Real.log D) / Real.log 2 = 2 * x / Real.log 2 := by
    rw [hxdef, hLdef]
  have hk0_ge : 2 * x / Real.log 2 ≤ (k0 : ℝ) := by
    have h := Nat.le_ceil (2 * Real.log (Real.log D) / Real.log 2)
    rw [hk0def]
    rwa [hthr_eq] at h
  have hk0_ge4 : 4 ≤ k0 := by
    have h1 : (4 : ℝ) ≤ 2 * x / Real.log 2 := by
      rw [le_div_iff₀ hlog2pos]
      nlinarith [hx_ge10, hlog2_le]
    have h2 : (4 : ℝ) ≤ (k0 : ℝ) := le_trans h1 hk0_ge
    exact_mod_cast h2
  have hk0_pos : 1 ≤ k0 := by omega
  have hk0_ub : (k0 : ℝ) ≤ 3 * x := by
    have h1 : (k0 : ℝ) < 2 * x / Real.log 2 + 1 := by
      rw [hk0def]
      have h := Nat.ceil_lt_add_one
        (show (0 : ℝ) ≤ 2 * Real.log (Real.log D) / Real.log 2 by positivity)
      rwa [hthr_eq] at h
    have h2 : 2 * x / Real.log 2 ≤ 3 * x - 1 := by
      rw [div_le_iff₀ hlog2pos]
      have h3 := mul_le_mul_of_nonneg_left hlog2_ge
        (by linarith only [hx_ge10] : (0:ℝ) ≤ 3 * x - 1)
      nlinarith only [h3, hx_ge10]
    have h4 : (k0 : ℝ) ≤ 2 * x / Real.log 2 + 1 := le_of_lt h1
    linarith
  have hk0_ge_20 : 20 * x / 7 ≤ (k0 : ℝ) := by
    have h1 : 20 * x / 7 ≤ 2 * x / Real.log 2 := by
      rw [div_le_div_iff₀ (by norm_num) hlog2pos]
      have h2 := mul_le_mul_of_nonneg_left hlog2_le (by positivity : (0:ℝ) ≤ 20 * x)
      calc 20 * x * Real.log 2 ≤ 20 * x * (7 / 10) := h2
        _ = 2 * x * 7 := by ring
    exact le_trans h1 hk0_ge
  have hk0_sub_ge : (19993 / 7000 : ℝ) * x ≤ ((k0 - 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ x / 1000 := by
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000)]
      linarith only [hx_ge1000]
    have h2 : (k0 : ℝ) - 1 ≥ (20 / 7 : ℝ) * x - 1 := by
      have h20 : (20 * x / 7) = (20 / 7 : ℝ) * x := by ring
      linarith only [hk0_ge_20, h20]
    have h3 : ((k0 - 1 : ℕ) : ℝ) = (k0 : ℝ) - 1 := by
      rw [Nat.cast_sub hk0_pos]; norm_num
    rw [h3]
    have h4 : (19993 / 7000 : ℝ) * x = (20 / 7 : ℝ) * x - x / 1000 := by ring
    rw [h4]
    linarith only [h2, h1]
  set Kset : Finset ℕ := (Finset.range (PP.card + 1)).filter (fun k => k0 ≤ k ∧ Even k) with hKset
  set Sk : ℕ → ℝ := fun k => ∑ m ∈ PP.powersetCard (k - 1), ∏ p ∈ m, g p with hSkdef
  have hSk_nonneg : ∀ k, 0 ≤ Sk k := by
    intro k
    rw [hSkdef]
    apply Finset.sum_nonneg
    intro m hm
    exact Finset.prod_nonneg (fun p hp => (hg p ((Finset.mem_powersetCard.mp hm).1 hp)).1)
  have hinner_bound : ∀ q ∈ PP,
      (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (((rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧
              2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (∑ k ∈ Kset, (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / L) * Sk k) := by
    intro q hq
    have hVq_nonneg : 0 ≤ ∏ p ∈ PP.filter (fun p => p < q), (1 - g p) :=
      Finset.prod_nonneg (fun p hp => by
        have := (hg p (Finset.mem_filter.mp hp).1).2; linarith)
    have hgq_nonneg : 0 ≤ g q := (hg q hq).1
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hVq_nonneg hgq_nonneg)
    have hq := cai118_inner_sum_bound K hK hD1 hPP hg hA q hq k0 hk0_ge4 hk0def
    simpa [hKset, hSkdef, hLdef] using hq
  have hLHS_le := Finset.sum_le_sum hinner_bound
  have hQsum_nonneg : 0 ≤ ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      (2 * Real.log (q : ℝ) + K) := by
    apply Finset.sum_nonneg
    intro q hq
    apply mul_nonneg
    · apply mul_nonneg
      · apply Finset.prod_nonneg
        intro p hp
        have := (hg p (Finset.mem_filter.mp hp).1).2
        linarith
      · exact (hg q hq).1
    · have hq2 : 2 ≤ q := (hPP q hq).1.two_le
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have := Real.log_nonneg hq1
      linarith only [this, hK]
  have hswap : ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        (∑ k ∈ Kset, (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / L) * Sk k)
      = ∑ k ∈ Kset, (((k : ℝ) + 3) / L) * Sk k *
          (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            (2 * Real.log (q : ℝ) + K)) := by
    calc ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          (∑ k ∈ Kset, (((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / L) * Sk k)
        = ∑ q ∈ PP, ∑ k ∈ Kset, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ((((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / L) * Sk k) := by
            apply Finset.sum_congr rfl
            intro q hq
            rw [Finset.mul_sum]
      _ = ∑ k ∈ Kset, ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            ((((k : ℝ) + 3) * (2 * Real.log (q : ℝ) + K) / L) * Sk k) := Finset.sum_comm
      _ = ∑ k ∈ Kset, (((k : ℝ) + 3) / L) * Sk k *
          (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
            (2 * Real.log (q : ℝ) + K)) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro q hq
            ring
  have hQbound := cai118_q_sum_bound K hK hD4 hPP hg hA
  have hK_L_le : K / L ≤ K * C1 * V := by
    have h1 : 1 / L ≤ C1 * V := by
      have h2 := mul_le_mul_of_nonneg_left hVlow hC1pos.le
      have h3 : C1 * (1 / (C1 * L)) = 1 / L := by
        field_simp [hC1pos.ne', hLpos.ne']
      rwa [h3] at h2
    have h4 := mul_le_mul_of_nonneg_left h1 hK.le
    calc K / L = K * (1 / L) := by ring
      _ ≤ K * (C1 * V) := h4
      _ = K * C1 * V := by ring
  have hSk_le : ∀ k ∈ Kset, Sk k ≤ (24 / 25 : ℝ) ^ (k - 1) := by
    intro k hk
    have hkf := Finset.mem_filter.mp hk
    have hk_ge : k0 ≤ k := hkf.2.1
    have hk4 : 4 ≤ k := le_trans hk0_ge4 hk_ge
    have hk1 : 1 ≤ k := by omega
    have hk_ge_20 : 20 * x / 7 ≤ (k : ℝ) := le_trans hk0_ge_20 (by exact_mod_cast hk_ge)
    have hk_sub_ge : (19993 / 7000 : ℝ) * x ≤ ((k - 1 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ x / 1000 := by
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000)]
        linarith only [hx_ge1000]
      have h2 : (k : ℝ) - 1 ≥ (20 / 7 : ℝ) * x - 1 := by
        have h20 : (20 * x / 7) = (20 / 7 : ℝ) * x := by ring
        linarith only [hk_ge_20, h20]
      have h3 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; norm_num
      rw [h3]
      have h4 : (19993 / 7000 : ℝ) * x = (20 / 7 : ℝ) * x - x / 1000 := by ring
      rw [h4]
      linarith only [h2, h1]
    have hΛ_le_r : Λ ≤ ((k - 1 : ℕ) : ℝ) := by
      have hΛx : Λ ≤ (1001 / 1000 : ℝ) * x := by
        linarith only [hΛle, hC2_le_x]
      linarith only [hΛx, hk_sub_ge, hxpos]
    have hL1 := sum_powersetCard_prod_le_exp PP g (fun p hp => (hg p hp).1) (k - 1)
      (by omega) hΛ_le_r
    refine hL1.trans ?_
    have hdenpos : 0 < ((k - 1 : ℕ) : ℝ) := by
      have : 0 < k - 1 := by omega
      exact_mod_cast this
    have hrho_k : Real.exp 1 * Λ / ((k - 1 : ℕ) : ℝ) ≤ 24 / 25 := by
      rw [div_le_iff₀ hdenpos]
      have hΛ_upper : Λ ≤ (1001 / 1000 : ℝ) * x := by
        linarith only [hΛle, hC2_le_x]
      have hmul : Real.exp 1 * Λ ≤ (272 / 100 : ℝ) * ((1001 / 1000 : ℝ) * x) :=
        mul_le_mul hexp1_le hΛ_upper hΛnonneg (by norm_num)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk1]; norm_num
      have hk_lower : (19993 / 7000 : ℝ) * x ≤ (k : ℝ) - 1 := by
        rw [← hcast]; exact hk_sub_ge
      have harith : (272 / 100 : ℝ) * ((1001 / 1000 : ℝ) * x)
          ≤ (24 / 25 : ℝ) * ((19993 / 7000 : ℝ) * x) := by
        linarith only [hxpos]
      have hrhs : (24 / 25 : ℝ) * ((19993 / 7000 : ℝ) * x) ≤ (24 / 25 : ℝ) * ((k - 1 : ℕ) : ℝ) := by
        rw [hcast]
        exact mul_le_mul_of_nonneg_left hk_lower (by norm_num)
      linarith only [hmul, harith, hrhs]
    have hbase_nonneg : 0 ≤ Real.exp 1 * Λ / ((k - 1 : ℕ) : ℝ) := by
      apply div_nonneg (mul_nonneg (Real.exp_pos 1).le hΛnonneg) hdenpos.le
    exact pow_le_pow_left₀ hbase_nonneg hrho_k (k - 1)
  have hgeom : ∑ k ∈ Kset, (((k : ℝ) + 3) * (24 / 25 : ℝ) ^ (k - 1))
      ≤ (24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3)) := by
    have hKimg : Kset.image (fun k => k - k0) ⊆ Finset.range (PP.card + 1 - k0) := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      have hkf := Finset.mem_filter.mp hk
      have hkr := Finset.mem_range.mp hkf.1
      have hkge := hkf.2.1
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (fun k : ℕ => k - k0) (Kset : Set ℕ) := by
      intro a ha b hb hab
      have ha' : k0 ≤ a := (Finset.mem_filter.mp ha).2.1
      have hb' : k0 ≤ b := (Finset.mem_filter.mp hb).2.1
      have hab' : a - k0 = b - k0 := hab
      calc a = a - k0 + k0 := (Nat.sub_add_cancel ha').symm
        _ = b - k0 + k0 := by rw [hab']
        _ = b := Nat.sub_add_cancel hb'
    have himage_eq : ∑ j ∈ Kset.image (fun k => k - k0),
          (((k0 + j : ℕ) : ℝ) + 3) * (24 / 25 : ℝ) ^ (k0 + j - 1)
        = ∑ k ∈ Kset, (((k : ℝ) + 3) * (24 / 25 : ℝ) ^ (k - 1)) := by
      have hsum := (Finset.sum_image (s := Kset) (g := fun k : ℕ => k - k0)
        (f := fun j : ℕ => (((k0 + j : ℕ) : ℝ) + 3) * (24 / 25 : ℝ) ^ (k0 + j - 1)) hinj).symm
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkge : k0 ≤ k := (Finset.mem_filter.mp hk).2.1
      have h1 : k0 + (k - k0) = k := Nat.add_sub_of_le hkge
      rw [h1]
    rw [← himage_eq]
    calc ∑ j ∈ Kset.image (fun k => k - k0),
          (((k0 + j : ℕ) : ℝ) + 3) * (24 / 25 : ℝ) ^ (k0 + j - 1)
        ≤ ∑ j ∈ Finset.range (PP.card + 1 - k0),
            (((k0 + j : ℕ) : ℝ) + 3) * (24 / 25 : ℝ) ^ (k0 + j - 1) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hKimg
          intro j hj _
          apply mul_nonneg
          · positivity
          · positivity
      _ = ∑ j ∈ Finset.range (PP.card + 1 - k0),
            ((((k0 - 1 : ℕ) : ℝ) + (j : ℝ) + 4) * (24 / 25 : ℝ) ^ ((k0 - 1) + j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hexp : k0 + j - 1 = (k0 - 1) + j := by omega
          have hcast : (((k0 + j : ℕ) : ℝ) + 3) = (((k0 - 1 : ℕ) : ℝ) + (j : ℝ) + 4) := by
            rw [Nat.cast_sub hk0_pos]
            push_cast
            ring
          rw [hexp, hcast]
      _ ≤ (24 / 25 : ℝ) ^ (k0 - 1) *
            ((((k0 - 1 : ℕ) : ℝ) + 4) / (1 - 24 / 25) + 1 / (1 - 24 / 25) ^ 2) :=
          geom_linear_sum_le (24 / 25) (by norm_num) (by norm_num) (k0 - 1) (PP.card + 1 - k0)
      _ ≤ (24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3)) := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
          have hcast : (((k0 - 1 : ℕ) : ℝ) + 4) = (k0 : ℝ) + 3 := by
            rw [Nat.cast_sub hk0_pos]
            push_cast
            ring
          rw [hcast]
          norm_num
          linarith only [show (0:ℝ) ≤ (k0:ℝ) by positivity]
  have hrho_pow : (24 / 25 : ℝ) ^ (k0 - 1) ≤ Real.exp (-x / 10) := by
    have hbase : (24 / 25 : ℝ) ≤ Real.exp (-1 / 25) := by
      have h := Real.add_one_le_exp (-1 / 25)
      norm_num at h ⊢
      exact h
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 24 / 25) hbase (k0 - 1)
    have hexpr : Real.exp (-1 / 25) ^ (k0 - 1) = Real.exp (-(((k0 - 1 : ℕ) : ℝ) / 25)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hexpr] at hpow
    refine hpow.trans ?_
    apply Real.exp_le_exp.mpr
    have h1 : x / 10 ≤ ((k0 - 1 : ℕ) : ℝ) / 25 := by
      linarith only [hk0_sub_ge, hxpos]
    linarith only [h1]
  have hCq_le : (1 + K / Real.log 2) * Λ + K * C1 ≤ A * x := by
    have hcoef1 : 1 + K / Real.log 2 ≤ A := by
      have h2 : 0 < K * C1 := mul_pos hK hC1pos
      have hpos : 0 < 1 + K / Real.log 2 := by
        have h := div_pos hK hlog2pos
        linarith only [h]
      simp only [A]
      linarith only [h2, hpos]
    have hΛx : Λ ≤ 2 * x := by
      linarith only [hΛle, hC2_le_x', hx_ge10]
    have h1 : (1 + K / Real.log 2) * Λ ≤ (1 + K / Real.log 2) * (2 * x) :=
      mul_le_mul_of_nonneg_left hΛx (by have := div_pos hK hlog2pos; linarith)
    have h2 : K * C1 ≤ K * C1 * x := by
      have hKC1 : 0 ≤ K * C1 := (mul_pos hK hC1pos).le
      nlinarith only [hKC1, hx_ge10]
    have h3 : (1 + K / Real.log 2) * (2 * x) + K * C1 * x = A * x := by
      simp only [A]; ring
    linarith only [h1, h2, h3]
  have hkx_bound : (k0 : ℝ) + 3 ≤ 7 * x := by
    linarith only [hk0_ub, hx_ge10]
  have hfinal_bound : ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (((rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧
              2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
          ∏ p ∈ T, g p
      ≤ V * (A * x) * ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) := by
    calc ∑ q ∈ PP, _ ≤ ∑ q ∈ PP, _ := hLHS_le
      _ = ∑ k ∈ Kset, (((k : ℝ) + 3) / L) * Sk k *
            (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
              (2 * Real.log (q : ℝ) + K)) := hswap
      _ ≤ ∑ k ∈ Kset, (((k : ℝ) + 3) / L) * (24 / 25 : ℝ) ^ (k - 1) *
            (V * L * ((1 + K / Real.log 2) * Λ) + K) := by
          apply Finset.sum_le_sum
          intro k hk
          have h1 : (((k : ℝ) + 3) / L) * Sk k ≤ (((k : ℝ) + 3) / L) * (24 / 25 : ℝ) ^ (k - 1) :=
            mul_le_mul_of_nonneg_left (hSk_le k hk) (by positivity)
          have hQsum_nonneg' : 0 ≤ ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
              (2 * Real.log (q : ℝ) + K) := hQsum_nonneg
          have hQbound' : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
              (2 * Real.log (q : ℝ) + K)) ≤ V * L * ((1 + K / Real.log 2) * Λ) + K := by
            have := hQbound
            rw [hΛdef]
            calc (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
                  (2 * Real.log (q : ℝ) + K))
                ≤ V * (L * (1 + K / Real.log 2) * (∑ p ∈ PP, g p)) + K := this
              _ = V * L * ((1 + K / Real.log 2) * Λ) + K := by rw [hΛdef]; ring
          calc (((k : ℝ) + 3) / L) * Sk k *
                (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
                  (2 * Real.log (q : ℝ) + K))
              ≤ (((k : ℝ) + 3) / L) * (24 / 25 : ℝ) ^ (k - 1) *
                (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
                  (2 * Real.log (q : ℝ) + K)) :=
                mul_le_mul_of_nonneg_right h1 hQsum_nonneg'
            _ ≤ (((k : ℝ) + 3) / L) * (24 / 25 : ℝ) ^ (k - 1) *
                (V * L * ((1 + K / Real.log 2) * Λ) + K) :=
                mul_le_mul_of_nonneg_left hQbound' (by positivity)
      _ = (V * ((1 + K / Real.log 2) * Λ) + K / L) *
            ∑ k ∈ Kset, (((k : ℝ) + 3) * (24 / 25 : ℝ) ^ (k - 1)) := by
          conv_rhs => rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          field_simp [hLpos.ne']
      _ ≤ (V * ((1 + K / Real.log 2) * Λ) + K * C1 * V) *
            ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) := by
          have hfac : V * ((1 + K / Real.log 2) * Λ) + K / L
              ≤ V * ((1 + K / Real.log 2) * Λ) + K * C1 * V := by
            have hKL := hK_L_le
            linarith only [hKL]
          have hfac_nonneg : 0 ≤ V * ((1 + K / Real.log 2) * Λ) + K / L := by
            have h1 : 0 ≤ (1 + K / Real.log 2) * Λ :=
              mul_nonneg (by have := div_pos hK hlog2pos; linarith) hΛnonneg
            have h2 : 0 ≤ V * ((1 + K / Real.log 2) * Λ) := mul_nonneg hVpos.le h1
            have h3 : 0 ≤ K / L := by positivity
            linarith only [h2, h3]
          have hright_nonneg : 0 ≤ (24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3)) := by
            positivity
          calc (V * ((1 + K / Real.log 2) * Λ) + K / L) *
                ∑ k ∈ Kset, (((k : ℝ) + 3) * (24 / 25 : ℝ) ^ (k - 1))
              ≤ (V * ((1 + K / Real.log 2) * Λ) + K / L) *
                  ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) :=
                mul_le_mul_of_nonneg_left hgeom hfac_nonneg
            _ ≤ (V * ((1 + K / Real.log 2) * Λ) + K * C1 * V) *
                  ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) :=
                mul_le_mul_of_nonneg_right hfac hright_nonneg
      _ = V * ((1 + K / Real.log 2) * Λ + K * C1) *
            ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) := by ring
      _ ≤ V * (A * x) * ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) := by
          have hnonneg : 0 ≤ (24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3)) := by positivity
          apply mul_le_mul_of_nonneg_right _ hnonneg
          exact mul_le_mul_of_nonneg_left hCq_le hVpos.le
  have hexp_ineq : 4900 * A * x ^ 2 * Real.exp (-x / 10) ≤ ε / 8 := by
    have hexp_lower : (x / 10) ^ 3 / 6 ≤ Real.exp (x / 10) := by
      have h := pow_div_factorial_le_exp (x := x / 10) (by positivity) 3
      norm_num at h
      exact h
    have hx3 : x ^ 3 / 6000 ≤ Real.exp (x / 10) := by
      have hcalc : (x / 10) ^ 3 / 6 = x ^ 3 / 6000 := by ring
      rwa [hcalc] at hexp_lower
    have hexp_pos : 0 < Real.exp (x / 10) := Real.exp_pos _
    have hrecip : Real.exp (-x / 10) ≤ 6000 / x ^ 3 := by
      rw [show -x / 10 = -(x / 10) by ring, Real.exp_neg]
      rw [inv_eq_one_div]
      rw [div_le_div_iff₀ hexp_pos (by positivity)]
      have h := mul_le_mul_of_nonneg_left hx3 (by norm_num : (0 : ℝ) ≤ 6000)
      have h' : 6000 * (x ^ 3 / 6000) = x ^ 3 := by field_simp
      rw [h'] at h
      linarith only [h]
    have h1 : 4900 * A * x ^ 2 * Real.exp (-x / 10) ≤ 4900 * A * x ^ 2 * (6000 / x ^ 3) := by
      apply mul_le_mul_of_nonneg_left hrecip
      positivity
    have h2 : 4900 * A * x ^ 2 * (6000 / x ^ 3) = 29400000 * A / x := by
      field_simp [hxpos.ne']
      ring
    rw [h2] at h1
    have h3 : A / x ≤ ε / 235200000 := by
      rw [div_le_div_iff₀ hxpos (by norm_num)]
      rw [div_le_iff₀ hε] at hx_ge_Aeps
      linarith only [hx_ge_Aeps]
    have h4 : 29400000 * A / x = 29400000 * (A / x) := by ring
    rw [h4] at h1
    have h5 : 29400000 * (A / x) ≤ 29400000 * (ε / 235200000) :=
      mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h6 : 29400000 * (ε / 235200000) = ε / 8 := by
      field_simp; ring
    linarith only [h1, h5, h6]
  have hB_le : A * x * ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) ≤ ε / 8 := by
    have h1 : A * x * ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3)))
        ≤ A * x * (Real.exp (-x / 10) * (700 * (7 * x))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul hrho_pow _ (by positivity) (by positivity)
      · exact mul_le_mul_of_nonneg_left hkx_bound (by norm_num)
    have h2 : A * x * (Real.exp (-x / 10) * (700 * (7 * x)))
        = 4900 * A * x ^ 2 * Real.exp (-x / 10) := by ring
    rw [h2] at h1
    exact h1.trans hexp_ineq
  calc ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (((rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card ≠ 2 ∧ T.card ≠ 4) ∧
              2 * Real.log (Real.log D) / Real.log 2 ≤ (T.card : ℝ))),
          ∏ p ∈ T, g p
      ≤ V * (A * x) * ((24 / 25 : ℝ) ^ (k0 - 1) * (700 * ((k0 : ℝ) + 3))) := hfinal_bound
    _ ≤ V * (ε / 8) := by
        have := hB_le
        have := mul_le_mul_of_nonneg_left this hVpos.le
        linarith only [this]
    _ = (∏ p ∈ PP, (1 - g p)) * (ε / 8) := by rw [hVdef]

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
