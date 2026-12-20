/- AI wrote this Lean code for CODEX task883. Goldbach is open.
The uniform analytic envelope of BJS v6 Lemma 8 and the stopping recurrence
of display 31. https://arxiv.org/abs/2207.09452v6 -/
import LeanLab.BS2022GRH.SPLIT_lower_stopping_even
import LeanLab.BS2022GRH.SPLIT_delay_bound18

namespace LeanLab.BS2022GRH.RosserUniformBudget883

open Real Finset Decomp327a Decomp327c

private theorem xi_mul (ε κ γ a b t : ℝ) (ht : 0 < t) :
    t * bjsXi ε κ γ a b t = (κ + (γ + κ) * ε) * t + 2 * γ * a + 2 * b := by
  unfold bjsXi
  field_simp [ht.ne']

private theorem xi_mul_mono {ε κ γ a A b B t T : ℝ} (hε : 0 ≤ ε)
    (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (ha : a ≤ A) (hb : b ≤ B)
    (ht : 0 < t) (hT : 0 < T) (htT : t ≤ T) :
    t * bjsXi ε κ γ a b t ≤ T * bjsXi ε κ γ A B T := by
  rw [xi_mul _ _ _ _ _ _ ht, xi_mul _ _ _ _ _ _ hT]
  gcongr

private theorem bjsTau_pos_of_nonneg (ε : ℝ) (hε : 0 ≤ ε) (c : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (n : ℕ) : 0 < bjsTau ε c (n + 1) := by
  induction n with
  | zero => norm_num [bjsTau]
  | succ n ih =>
    rw [show n.succ + 1 = n + 2 by omega, bjsTau]
    have ha := pow_nonneg (hc (n + 1)) n
    have hb := pow_nonneg (hc (n + 2)) (n + 1)
    split_ifs
    all_goals
      apply mul_pos ih
      apply lt_of_lt_of_le _ (le_max_left _ _)
      unfold bjsXi
      positivity

/-- Increasing the nonnegative delay envelope coefficients increases each
coefficient in the stopping error recurrence. -/
theorem bjsTau_mono_envelope (ε : ℝ) (hε : 0 ≤ ε) (c d : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n) (hcd : ∀ n, c n ≤ d n) (n : ℕ) :
    bjsTau ε c n ≤ bjsTau ε d n := by
  have hd (n : ℕ) : 0 ≤ d n := (hc n).trans (hcd n)
  induction n using Nat.twoStepInduction with
  | zero => simp [bjsTau]
  | one => simp [bjsTau]
  | more n _ ih =>
    let t := bjsTau ε c (n + 1)
    let T := bjsTau ε d (n + 1)
    have ht : 0 < t := bjsTau_pos_of_nonneg ε hε c hc n
    have hT : 0 < T := bjsTau_pos_of_nonneg ε hε d hd n
    have ha := pow_le_pow_left₀ (hc (n + 1)) (hcd (n + 1)) n
    have hb := pow_le_pow_left₀ (hc (n + 2)) (hcd (n + 2)) (n + 1)
    have hx (κ γ : ℝ) (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) :
        t * bjsXi ε κ γ (c (n + 1) ^ n) (c (n + 2) ^ (n + 1)) t ≤
          T * bjsXi ε κ γ (d (n + 1) ^ n) (d (n + 2) ^ (n + 1)) T :=
      xi_mul_mono hε hκ hγ ha hb ht hT ih
    have halt :
        t * ((9214 / 10000) + (5 + 4 * ε) * ε +
          6 * (1 + ε) * (c (n + 1) ^ n / t) + 2 * (2 + ε) * (c (n + 2) ^ (n + 1) / t)) ≤
        T * ((9214 / 10000) + (5 + 4 * ε) * ε +
          6 * (1 + ε) * (d (n + 1) ^ n / T) + 2 * (2 + ε) * (d (n + 2) ^ (n + 1) / T)) := by
      have hcancel (A B q : ℝ) (hq : 0 < q) :
          q * ((9214 / 10000) + (5 + 4 * ε) * ε + 6 * (1 + ε) * (A / q) +
            2 * (2 + ε) * (B / q)) =
          ((9214 / 10000) + (5 + 4 * ε) * ε) * q + 6 * (1 + ε) * A +
            2 * (2 + ε) * B := by
        field_simp [hq.ne']
      rw [hcancel _ _ _ ht, hcancel _ _ _ hT]
      have htT : t ≤ T := ih
      gcongr
    simp only [bjsTau]
    change (if (n + 2) % 2 = 0 then t * _ else t * _) ≤
      (if (n + 2) % 2 = 0 then T * _ else T * _)
    have hmt (a b : ℝ) := mul_max_of_nonneg a b ht.le
    have hmT (a b : ℝ) := mul_max_of_nonneg a b hT.le
    split_ifs
    · simp only [hmt, hmT]
      repeat' apply max_le_max
      all_goals exact hx _ _ (by norm_num) (by positivity)
    · simp only [hmt, hmT]
      exact max_le_max (hx _ _ (by norm_num) (by positivity)) halt

/-- The first delay coefficient is one. All later coefficients use the
uniform Nathanson envelope. -/
def uniformEnvelope (n : ℕ) : ℝ := if n ≤ 1 then 1 else 0.9607

theorem uniformEnvelope_valid (n : ℕ) (hn : 1 ≤ n) (s : ℝ)
    (hs : if n % 2 = 1 then 1 ≤ s else 2 ≤ s) :
    delayTerm n s ≤ 2 * exp 2 * uniformEnvelope n ^ (n - 1) * hS s := by
  have h := bound18 n hn s hs
  by_cases h1 : n ≤ 1
  · have : n = 1 := by omega
    subst n
    simpa [uniformEnvelope] using h
  · simpa only [uniformEnvelope, ite_eq_right h1] using h

set_option maxHeartbeats 1000000 in
/-- The valid uniform envelope spends more than the selected even budget
in the formalized coefficient recurrence. -/
theorem uniform_envelope_even_budget_exceeded :
    (114 : ℝ) < ∑ n ∈ range 81, if 0 < n ∧ n % 2 = 0 then
      bjsTau (1 / 8349) uniformEnvelope n else 0 := by
  have htable (n : ℕ) : bjsTable2C n ≤ uniformEnvelope n := by
    by_cases h : n ≤ 1
    · rw [bjsTable2C, uniformEnvelope, ite_eq_left h, ite_eq_left h]
    · rw [bjsTable2C, uniformEnvelope, ite_eq_right h, ite_eq_right h]
      have hite (p : Prop) [Decidable p] {a b : ℝ} (ha : a ≤ 0.9607) (hb : b ≤ 0.9607) :
          (if p then a else b) ≤ 0.9607 := by
        split_ifs <;> assumption
      repeat' apply hite
      all_goals norm_num
  apply bjsTau_even_sum_counterexample.trans_le
  apply sum_le_sum
  intro n _
  split_ifs
  · exact bjsTau_mono_envelope _ (by norm_num) _ _ bjsTable2C_nonneg htable n
  · exact le_rfl

#print axioms bjsTau_mono_envelope
#print axioms uniformEnvelope_valid
#print axioms uniform_envelope_even_budget_exceeded

end LeanLab.BS2022GRH.RosserUniformBudget883
