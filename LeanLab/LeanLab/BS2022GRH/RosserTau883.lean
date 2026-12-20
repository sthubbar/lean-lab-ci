/- AI wrote this Lean code for CODEX task883. Goldbach is open.
BJS v2 Table 2 and Lemma 12 display 6, pp. 6 and 9.
The rounded entries are used as printed. The authors used higher precision.
https://arxiv.org/abs/2207.09452v2 -/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace LeanLab.BS2022GRH.RosserTau883

open Real Finset

/-- The first eighteen displayed entries of BJS v2 Table 2.
Zero replaces the unused entries of this lower comparison. -/
def tablePrefix (n : ℕ) : ℚ :=
  ([0, 1, 33 / 100, 39 / 100, 45 / 100, 51 / 100, 54 / 100, 57 / 100, 58 / 100,
    61 / 100, 61 / 100, 63 / 100, 63 / 100, 64 / 100, 65 / 100, 66 / 100,
    66 / 100, 66 / 100, 66 / 100] : List ℚ).getD n 0

/-- Display 6 in its affine form at epsilon one over 8349. -/
noncomputable def tauV2 (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | n + 2 =>
    ((9214 / 10000 : ℝ) + (4 * exp 1 / 3 + 9214 / 10000) / 8349) * tauV2 c (n + 1) +
      (8 * exp 1 / 3) * c (n + 1) ^ n + 2 * c (n + 2) ^ (n + 1)

/-- A rational lower comparison for display 6. It rounds exp one down
to 2.718 and uses the first eighteen printed entries. -/
private def tauLower : ℕ → ℚ
  | 0 => 0
  | 1 => 3
  | n + 2 =>
    ((9214 / 10000 : ℚ) + (4 * (2718 / 1000) / 3 + 9214 / 10000) / 8349) *
      tauLower (n + 1) +
      (8 * (2718 / 1000) / 3) * tablePrefix (n + 1) ^ n +
      2 * tablePrefix (n + 2) ^ (n + 1)

private theorem tablePrefix_eq_zero {n : ℕ} (hn : 19 ≤ n) : tablePrefix n = 0 := by
  unfold tablePrefix
  apply List.getD_eq_default
  simpa using hn

private theorem tablePrefix_nonneg (n : ℕ) : 0 ≤ tablePrefix n := by
  by_cases hn : n ≤ 18
  · interval_cases n <;> norm_num [tablePrefix, List.getD]
  · rw [tablePrefix_eq_zero (by omega)]

private theorem tauLower_nonneg (n : ℕ) : 0 ≤ tauLower n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tauLower]
  | one => norm_num [tauLower]
  | more n _ ih =>
    rw [tauLower]
    have h₁ := tablePrefix_nonneg (n + 1)
    have h₂ := tablePrefix_nonneg (n + 2)
    positivity

set_option maxHeartbeats 800000 in
private theorem tauLower_le (c : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n)
    (hprefix : ∀ n, n ≤ 18 → (tablePrefix n : ℝ) ≤ c n) (n : ℕ) :
    (tauLower n : ℝ) ≤ tauV2 c n := by
  have he : (2718 / 1000 : ℝ) ≤ exp 1 := by
    have h := sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
    norm_num [sum_range_succ] at h
    linarith
  have htable (k : ℕ) : (tablePrefix k : ℝ) ≤ c k := by
    by_cases hk : k ≤ 18
    · exact hprefix k hk
    · rw [tablePrefix_eq_zero (by omega), Rat.cast_zero]
      exact hc k
  have ht (k : ℕ) : (0 : ℝ) ≤ (tablePrefix k : ℝ) := by
    exact_mod_cast tablePrefix_nonneg k
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tauLower, tauV2]
  | one => norm_num [tauLower, tauV2]
  | more n _ ih =>
    rw [tauLower, tauV2]
    push_cast
    have hcoeff : (9214 / 10000 : ℝ) + (4 * (2718 / 1000) / 3 + 9214 / 10000) / 8349 ≤
        9214 / 10000 + (4 * exp 1 / 3 + 9214 / 10000) / 8349 := by linarith
    have h₀ : (0 : ℝ) ≤ tauLower (n + 1) := by exact_mod_cast tauLower_nonneg (n + 1)
    have hp₁ := pow_le_pow_left₀ (ht (n + 1)) (htable (n + 1)) n
    have hp₂ := pow_le_pow_left₀ (ht (n + 2)) (htable (n + 2)) (n + 1)
    have hh₁ := mul_le_mul hcoeff ih h₀ (by positivity)
    have hh₂ := mul_le_mul (show (8 * (2718 / 1000) / 3 : ℝ) ≤ 8 * exp 1 / 3 by linarith)
      hp₁ (pow_nonneg (ht (n + 1)) n) (by positivity)
    have hh₃ := mul_le_mul_of_nonneg_left hp₂ (show (0 : ℝ) ≤ 2 by norm_num)
    exact add_le_add (add_le_add hh₁ hh₂) hh₃

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The visible rounded inputs in display 6 already exceed both selected
journal budgets in a finite sum. This comparison also allows larger inputs. -/
theorem rounded_v2_recurrence_exceeds_journal_budgets (c : ℕ → ℝ)
    (hc : ∀ n, 0 ≤ c n)
    (hprefix : ∀ n, n ≤ 18 → (tablePrefix n : ℝ) ≤ c n) :
    (112 : ℝ) < (∑ n ∈ range 101, if n % 2 = 1 then tauV2 c n else 0) ∧
    (114 : ℝ) < (∑ n ∈ range 101, if 0 < n ∧ n % 2 = 0 then tauV2 c n else 0) := by
  have hcertificate (P : ℕ → Prop) [DecidablePred P] (B : ℕ)
      (hB : (B : ℚ) < ∑ n ∈ range 101, if P n then tauLower n else 0) :
      (B : ℝ) < ∑ n ∈ range 101, if P n then tauV2 c n else 0 := by
    have hreal : (B : ℝ) < ∑ n ∈ range 101, if P n then ((tauLower n : ℚ) : ℝ) else 0 := by
      have hcast := (Rat.cast_lt (K := ℝ)).2 hB
      change Rat.castHom ℝ (B : ℚ) < Rat.castHom ℝ
        (∑ n ∈ range 101, if P n then tauLower n else 0) at hcast
      simpa only [map_sum, apply_ite, map_zero, map_natCast, Rat.coe_castHom] using hcast
    apply hreal.trans_le
    apply sum_le_sum
    intro n _
    split_ifs
    · exact tauLower_le c hc hprefix n
    · rfl
  exact ⟨hcertificate (fun n => n % 2 = 1) 112 (by decide +kernel),
    hcertificate (fun n => 0 < n ∧ n % 2 = 0) 114 (by decide +kernel)⟩

#print axioms rounded_v2_recurrence_exceeds_journal_budgets

end LeanLab.BS2022GRH.RosserTau883
