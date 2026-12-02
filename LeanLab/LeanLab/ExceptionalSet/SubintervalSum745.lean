import Mathlib

/-!
Finite interval estimates for the use of Brüdern and Perelli Lemma 9 on a subinterval.
Source: https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.SubintervalSum745

open Finset

/-- A uniform bound on upper half sums controls every subinterval of the full range.
The initial segment below the cutoff is bounded by the number of its terms. -/
theorem interval_norm_le_of_half_norm_le (f : ℕ → ℂ) (N L : ℕ) (ε : ℝ)
    (hε : 0 ≤ ε) (hunit : ∀ n, ‖f n‖ ≤ 1)
    (hhalf : ∀ m : ℕ, L < m → m ≤ N →
      ‖∑ n ∈ Ioc (m / 2) m, f n‖ ≤ (m : ℝ) * ε)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) :
    ‖∑ n ∈ Ioc a b, f n‖ ≤ 2 * (a + b : ℝ) * ε + 2 * L := by
  have hprefix (m : ℕ) (hm : m ≤ N) :
      ‖∑ n ∈ Ioc 0 m, f n‖ ≤ 2 * (m : ℝ) * ε + L := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases hLm : L < m
      · have hmid : m / 2 ≤ m := Nat.div_le_self _ _
        have hmidlt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
        have hmidCast : (2 : ℝ) * (m / 2 : ℕ) ≤ m := by
          exact_mod_cast (show 2 * (m / 2) ≤ m by omega)
        rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le (m / 2)) hmid]
        calc
          _ ≤ ‖∑ n ∈ Ioc 0 (m / 2), f n‖ + ‖∑ n ∈ Ioc (m / 2) m, f n‖ :=
            norm_add_le _ _
          _ ≤ (2 * (m / 2 : ℕ) * ε + L) + (m : ℝ) * ε :=
            add_le_add (ih _ hmidlt (hmid.trans hm)) (hhalf m hLm hm)
          _ ≤ 2 * (m : ℝ) * ε + L := by
            linarith [mul_le_mul_of_nonneg_right hmidCast hε]
      · have hmL : (m : ℝ) ≤ L := by exact_mod_cast (le_of_not_gt hLm)
        calc
          _ ≤ ∑ n ∈ Ioc 0 m, ‖f n‖ := norm_sum_le _ _
          _ ≤ ∑ _n ∈ Ioc 0 m, (1 : ℝ) := sum_le_sum fun n _ => hunit n
          _ = (m : ℝ) := by simp [Nat.card_Ioc]
          _ ≤ 2 * (m : ℝ) * ε + L := by
            linarith [mul_nonneg (show 0 ≤ 2 * (m : ℝ) by positivity) hε]
  have hsplit : (∑ n ∈ Ioc a b, f n) =
      (∑ n ∈ Ioc 0 b, f n) - ∑ n ∈ Ioc 0 a, f n := by
    rw [← Finset.sum_Ioc_consecutive f (Nat.zero_le a) hab]
    abel
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ Ioc 0 b, f n‖ + ‖∑ n ∈ Ioc 0 a, f n‖ := norm_sub_le _ _
    _ ≤ (2 * (b : ℝ) * ε + L) + (2 * (a : ℝ) * ε + L) :=
      add_le_add (hprefix b hb) (hprefix a (hab.trans hb))
    _ = _ := by ring

end LeanLab.ExceptionalSet.SubintervalSum745
