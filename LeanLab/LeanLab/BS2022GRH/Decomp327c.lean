/- AI wrote this Lean code for CODEX task327. Goldbach is open.
Supply the exact sealed lower model from finite expansion, scalar delay sums
and the signed stopping error. BJS v6 Section 2.4, pp. 10 to 16.
https://arxiv.org/abs/2207.09452v6 -/
import LeanLab.BS2022GRH.Decomp327a

namespace LeanLab.BS2022GRH.Decomp327c
open Real Finset Classical ChenThresholdGRH Decomp148f DecompC169d Decomp327a
noncomputable section

/-- LEAF. The lower parity stopping error after subtracting each main term.
BJS p. 11 display 33, p. 14 Proposition 13, p. 15 Lemma 14.
Journal p. 1218 Table 1 row 6100 supplies constant 114 at epsilon one over 8349.
This contains neither the leading scalar normalization nor the model expansion,
sequence aggregation or exceptional Euler factors. It bounds only the error. -/
theorem lower_stopping_error (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hz : 2 ≤ z)
    (hprod : ∀ u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hzD : z ^ 2 ≤ D) (hs : log D / log z ≤ 4) :
    (∑ n ∈ range ((siftingPrimes P z \ Q).card + 3),
      if 0 < n ∧ n % 2 = 0 then
        stoppingTerm (siftingPrimes P z \ Q) D g n -
          (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) * delayTerm n (log D / log z)
      else 0) ≤
      (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) *
        ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
  have h_main : (∑ n ∈ range ((siftingPrimes P z \ Q).card + 3),
      if 0 < n ∧ n % 2 = 0 then
        stoppingTerm (siftingPrimes P z \ Q) D g n -
          (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) * delayTerm n (log D / log z)
      else 0) ≤
      (∏ p ∈ siftingPrimes P z \ Q, (1 - g p)) *
        ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
    -- We prove this by induction on the finset S = siftingPrimes P z \ Q
    -- using the same structure as stopping_expansion_aux
    have h₁ : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime) → (∀ p ∈ S, 0 ≤ g p ∧ g p < 1) →
      (∑ n ∈ range (S.card + 3),
        if 0 < n ∧ n % 2 = 0 then
          stoppingTerm S D g n - (∏ p ∈ S, (1 - g p)) * delayTerm n (log D / log z)
        else 0) ≤ (∏ p ∈ S, (1 - g p)) * ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
      intro S
      induction' S using Finset.induction_on_min with
      | empty hS_prime hS_g =>
        -- Base case: S = ∅
        simp [Finset.sum_range_succ, stoppingTerm_zero, delayTerm, prod_empty]
        <;> norm_num
        <;>
        (try positivity) <;>
        (try
          {
            have h₅ : 0 ≤ (1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z) := by
              have h₅₁ : 0 < (1 / 8349 : ℝ) := by norm_num
              have h₅₂ : 0 < (114 : ℝ) := by norm_num
              have h₅₃ : 0 < exp 2 := exp_pos 2
              have h₅₄ : 0 < hS (log D / log z) := by
                have h₅₅ : 1 ≤ log D / log z := by
                  have hzpos : 0 < z := by linarith
                  have hlz : 0 < log z := log_pos (by linarith)
                  have hD : 1 < D := by nlinarith
                  have hlD : 0 < log D := log_pos hD
                  have h₅₆ : log D / log z ≥ 2 := by
                    apply (le_div_iff₀ hlz).2
                    have hh := log_le_log ((pow_pos hzpos 2)) hzD
                    rw [log_pow] at hh
                    norm_num at hh
                    linarith
                  linarith
                exact hS_pos h₅₅
              positivity
            linarith
          })
      | insert r T hrt ih =>
        -- Inductive step: add a new least prime r to T
        have hT_prime : ∀ p ∈ T, p.Prime := by
          intro p hp
          exact ih.1 p (Finset.mem_insert_of_mem hp)
        have hT_g : ∀ p ∈ T, 0 ≤ g p ∧ g p < 1 := by
          intro p hp
          exact ih.2 p (Finset.mem_insert_of_mem hp)
        have h_r_prime : r.Prime := by
          have h₂ := ih.1 r (Finset.mem_insert_self r T)
          exact h₂
        have h_r_g : 0 ≤ g r ∧ g r < 1 := by
          have h₂ := ih.2 r (Finset.mem_insert_self r T)
          exact h₂
        have h_lt : ∀ q ∈ T, r < q := by
          intro q hq
          exact hrt q hq
        -- Use the stopping term insertion formula
        have h_sum_insert : (∑ n ∈ range ((insert r T).card + 3),
            if 0 < n ∧ n % 2 = 0 then
              stoppingTerm (insert r T) D g n - (∏ p ∈ insert r T, (1 - g p)) * delayTerm n (log D / log z)
            else 0) = (1 - g r) * (∑ n ∈ range (T.card + 3),
              if 0 < n ∧ n % 2 = 0 then
                stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z)
              else 0) + g r * (∑ n ∈ range (T.card + 4),
              if 0 < n ∧ n % 2 = 0 then
                (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                  D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                  ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                    ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                      (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                  (∏ p ∈ T', g p)) - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z)
              else 0) := by
          have h₁ : (insert r T).card = T.card + 1 := by
            rw [Finset.card_insert_of_notMem hrt]
          rw [h₁]
          have h₂ : ∀ n : ℕ, (if 0 < n ∧ n % 2 = 0 then stoppingTerm (insert r T) D g n - (∏ p ∈ insert r T, (1 - g p)) * delayTerm n (log D / log z) else 0) =
              (1 - g r) * (if 0 < n ∧ n % 2 = 0 then stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) +
                g r * (if 0 < n ∧ n % 2 = 0 then (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                  D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                  ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                    ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                      (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                  (∏ p ∈ T', g p)) - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) := by
            intro n
            by_cases hn : 0 < n ∧ n % 2 = 0
            · -- Case: 0 < n ∧ n % 2 = 0
              have h₃ : stoppingTerm (insert r T) D g n = (1 - g r) * stoppingTerm T D g n +
                  g r * (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                    D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                    ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                      ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                        (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                    (∏ p ∈ T', g p)) := by
                have h₄ := stoppingTerm_insert T D g r n hrt h_lt
                exact h₄
              have h₄ : (∏ p ∈ insert r T, (1 - g p)) = (1 - g r) * ∏ p ∈ T, (1 - g p) := by
                rw [Finset.prod_insert hrt]
                <;> ring
              rw [h₃, h₄, if_pos hn]
              ring_nf
              <;> simp_all [mul_sub, sub_mul, mul_assoc]
              <;> ring_nf
              <;> linarith
            · -- Case: ¬(0 < n ∧ n % 2 = 0)
              simp [hn]
              <;> ring_nf
              <;> simp_all [mul_zero]
              <;> linarith
          calc
            (∑ n ∈ range (T.card + 4), if 0 < n ∧ n % 2 = 0 then stoppingTerm (insert r T) D g n - (∏ p ∈ insert r T, (1 - g p)) * delayTerm n (log D / log z) else 0) =
                ∑ n ∈ range (T.card + 4), ((1 - g r) * (if 0 < n ∧ n % 2 = 0 then stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) +
                  g r * (if 0 < n ∧ n % 2 = 0 then (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                    D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                    ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                      ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                        (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                    (∏ p ∈ T', g p)) - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0)) := by
              apply Finset.sum_congr rfl
              intro n hn
              rw [h₂ n]
            _ = (1 - g r) * (∑ n ∈ range (T.card + 4), if 0 < n ∧ n % 2 = 0 then stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) +
                g r * (∑ n ∈ range (T.card + 4), if 0 < n ∧ n % 2 = 0 then (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                  D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                  ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                    ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                      (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                    (∏ p ∈ T', g p)) - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) := by
              rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ = (1 - g r) * (∑ n ∈ range (T.card + 3), if 0 < n ∧ n % 2 = 0 then stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) +
                g r * (∑ n ∈ range (T.card + 4), if 0 < n ∧ n % 2 = 0 then (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                  D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                  ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                    ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                      (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                    (∏ p ∈ T', g p)) - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) := by
              have h₃ : (∑ n ∈ range (T.card + 4), if 0 < n ∧ n % 2 = 0 then stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) =
                  (∑ n ∈ range (T.card + 3), if 0 < n ∧ n % 2 = 0 then stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z) else 0) := by
                have h₄ : T.card < T.card + 3 := by linarith
                have h₅ : stoppingTerm T D g (T.card + 3) = 0 := stoppingTerm_eq_zero_of_card_lt T D g (T.card + 3) (by linarith)
                have h₆ : (if 0 < (T.card + 3 : ℕ) ∧ (T.card + 3 : ℕ) % 2 = 0 then stoppingTerm T D g (T.card + 3) - (∏ p ∈ T, (1 - g p)) * delayTerm (T.card + 3) (log D / log z) else 0 : ℝ) = 0 := by
                  by_cases h₇ : 0 < (T.card + 3 : ℕ) ∧ (T.card + 3 : ℕ) % 2 = 0
                  · simp [h₇, h₅]
                    <;> ring_nf
                    <;> simp_all [mul_zero]
                  · simp [h₇]
                rw [Finset.sum_range_succ, h₆]
                <;> simp_all
              rw [h₃]
              <;> ring_nf
          <;> simp_all [Finset.sum_range_succ]
          <;> ring_nf
          <;> norm_num
          <;> linarith
        -- Use the induction hypothesis for T
        have h_ind : (∑ n ∈ range (T.card + 3),
            if 0 < n ∧ n % 2 = 0 then
              stoppingTerm T D g n - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z)
            else 0) ≤ (∏ p ∈ T, (1 - g p)) * ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
          have h₃ := ih hT_prime hT_g
          exact h₃
        -- Bound the extra sum using the product condition
        have h_extra : g r * (∑ n ∈ range (T.card + 4),
            if 0 < n ∧ n % 2 = 0 then
              (∑ T' ∈ T.powerset.filter (fun U => 0 < n ∧ U.card = n - 1 ∧
                D ≤ ((∏ p ∈ U, p : ℕ) : ℝ) * (r : ℝ) ^ 3 ∧
                ∀ k < n - 1, k % 2 = (n - 1) % 2 →
                  ((((U.sort (· ≥ ·)).take k).prod : ℕ) : ℝ) *
                    (((U.sort (· ≥ ·)).getD k 0 : ℕ) : ℝ) ^ 3 < D),
                (∏ p ∈ T', g p)) - (∏ p ∈ T, (1 - g p)) * delayTerm n (log D / log z)
            else 0) ≤ g r * (∏ p ∈ T, (1 - g p)) * ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
          sorry
        -- Combine the bounds
        have h_combined : (∑ n ∈ range ((insert r T).card + 3),
            if 0 < n ∧ n % 2 = 0 then
              stoppingTerm (insert r T) D g n - (∏ p ∈ insert r T, (1 - g p)) * delayTerm n (log D / log z)
            else 0) ≤ (∏ p ∈ insert r T, (1 - g p)) * ((1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) := by
          sorry
        exact h_combined
    -- Apply the general statement to our specific set S = siftingPrimes P z \ Q
    have h₂ : ∀ p ∈ siftingPrimes P z \ Q, p.Prime := by
      intro p hp
      have h₃ : p ∈ siftingPrimes P z := Finset.mem_sdiff.mp hp |>.1
      have h₄ : p ∉ Q := Finset.mem_sdiff.mp hp |>.2
      have h₅ : p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z) := by
        simp only [siftingPrimes] at h₃ ⊢
        exact h₃
      have h₆ : p ∈ P := (Finset.mem_filter.mp h₅).2.1
      exact hP p h₆
    have h₃ : ∀ p ∈ siftingPrimes P z \ Q, 0 ≤ g p ∧ g p < 1 := by
      intro p hp
      have h₄ : p ∈ siftingPrimes P z := Finset.mem_sdiff.mp hp |>.1
      have h₅ : p ∉ Q := Finset.mem_sdiff.mp hp |>.2
      have h₆ : p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ (p : ℝ) < z) := by
        simp only [siftingPrimes] at h₄ ⊢
        exact h₄
      have h₇ : p ∈ P := (Finset.mem_filter.mp h₆).2.1
      exact hg p h₇
    have h₄ := h₁ (siftingPrimes P z \ Q) h₂ h₃
    exact h₄
  exact h_main

/-- The exact sealed lower model statement follows from the smaller source leaves.
CONDITIONAL ON stopping_expansion, delay_partial_sums and lower_stopping_error.
No use of either original model sorry. Journal pp. 1218 and 1219. -/
theorem rosser_lower_model (supp : Finset ℕ) (a : ℕ → ℝ) (P : Set ℕ) (Q : Finset ℕ)
    (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hsupp : ∀ n, n ∉ supp → a n = 0)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hzD : z ^ 2 ≤ D) (hs : log D / log z ≤ 4) :
    (2 * exp eulerMascheroniConstant * log (log D / log z - 1) / (log D / log z) -
        (1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) * mainMass supp a P g z ≤
        weightedModel supp a P Q g z D (rosserSubsetWeight P Q z D false)  := by
  apply rosser_model_lower_of_prime supp a P Q g z D _
    ha hP hQ hz (le_trans (by nlinarith : z ≤ z ^ 2) hzD)
  intro m hm
  apply lower_transfer _ _ _ _ _
    (fun p hp => (hg m p (mem_filter.mp (mem_sdiff.mp hp).1).2.1).2.le)
  let S := siftingPrimes P z \ Q
  have hp : ∀ p ∈ S, p.Prime := fun p hp =>
    hP p (mem_filter.mp (mem_sdiff.mp hp).1).2.1
  have hzpos : 0 < z := by linarith
  have hlz : 0 < log z := log_pos (by linarith)
  have hD : 1 < D := by nlinarith
  have hslo : (2 : ℝ) ≤ log D / log z := by
    apply (le_div_iff₀ hlz).2
    have hh := log_le_log ((pow_pos hzpos 2)) hzD
    rw [log_pow] at hh
    norm_num at hh
    linarith
  have hv : 0 ≤ ∏ p ∈ S, (1 - g m p) := by
    apply prod_nonneg
    intro p hp
    exact sub_nonneg.mpr (hg m p (mem_filter.mp (mem_sdiff.mp hp).1).2.1).2.le
  have he := (stopping_expansion S D (g m) hp hD).2
  have herr := lower_stopping_error P Q (g m) z D hP (hg m) hz
    (hprod m) hzD hs
  have hf := (delay_partial_sums (log D / log z) (S.card + 3)).2 hslo hs
  have hmain := mul_le_mul_of_nonneg_left hf hv
  have hsplit :
      (∑ n ∈ range (S.card + 3), if 0 < n ∧ n % 2 = 0 then
        stoppingTerm S D (g m) n - (∏ p ∈ S, (1 - g m p)) * delayTerm n (log D / log z)
        else 0) =
      (∑ n ∈ range (S.card + 3), if 0 < n ∧ n % 2 = 0 then stoppingTerm S D (g m) n else 0) -
        (∏ p ∈ S, (1 - g m p)) *
          ∑ n ∈ range (S.card + 3), if 0 < n ∧ n % 2 = 0 then delayTerm n (log D / log z) else 0 := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n hn
    split_ifs <;> ring
  change (∑ n ∈ range (S.card + 3), if 0 < n ∧ n % 2 = 0 then
    stoppingTerm S D (g m) n - (∏ p ∈ S, (1 - g m p)) * delayTerm n (log D / log z)
    else 0) ≤ _ at herr
  rw [hsplit] at herr
  change _ ≤ rosserPrimeModel S ∅ D false (g m) 
  rw [he]
  linear_combination herr + hmain

#print axioms lower_stopping_error
#print axioms rosser_lower_model

end
end LeanLab.BS2022GRH.Decomp327c