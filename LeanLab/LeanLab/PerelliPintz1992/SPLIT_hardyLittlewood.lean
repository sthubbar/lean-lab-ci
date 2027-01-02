/-
Split of `hardyLittlewood` in `Statements.lean` into two leaves.

* `leaf_dyadic_power_bound_h4t9`: under GRH, for every small positive epsilon, the Goldbach
  exceptional count at powers of two is bounded by a constant times the same power.
* `leaf_dyadic_to_all_h4t9`: a dyadic bound for any monotone sequence extends to every
  natural argument X at least one, multiplying the constant by 2 raised to the exponent.

`hardyLittlewood_split` assembles the two leaves into the sealed statement.
-/
import LeanLab.PerelliPintz1992.Statements

namespace LeanLab.PerelliPintz1992
open Real Filter Topology ArithmeticFunction

attribute [local instance] Classical.propDecidable

/-- LEAF: dyadic power bound for the Goldbach exceptional set under GRH. For every real
delta with 0 < delta < 1/4 there is a nonnegative constant C such that for every natural
j, the number of exceptional even integers up to 2 ^ j is at most
C * (2 ^ j) ^ (1 / 2 + delta). This is the dyadic restriction of the analytic estimate. -/
theorem leaf_dyadic_power_bound_h4t9 (hG : LeanLab.DERZ1997.GRH) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ C : ℝ, 0 ≤ C ∧
      ∀ j : ℕ, (LeanLab.ExceptionalSet.E (2 ^ j) : ℝ) ≤
        C * ((2 ^ j : ℝ) ^ (1 / 2 + δ)) := by
  sorry

/-- LEAF: rounding estimate from powers of two to all natural arguments. For every
monotone real sequence f, every exponent theta with 0 < theta < 1 and every nonnegative
constant C, if f (2 ^ j) is at most C * (2 ^ j) ^ theta for every natural j, then
f X is at most C * 2 ^ theta * X ^ theta for every natural X at least one. -/
theorem leaf_dyadic_to_all_h4t9 :
    ∀ (f : ℕ → ℝ), (∀ n m : ℕ, n ≤ m → f n ≤ f m) →
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ C : ℝ, 0 ≤ C →
        (∀ j : ℕ, f (2 ^ j) ≤ C * ((2 ^ j : ℝ) ^ θ)) →
          ∀ X : ℕ, 1 ≤ X → f X ≤ (C * (2 : ℝ) ^ θ) * (X : ℝ) ^ θ := by
  intro f hmono θ hθ hθ1 C hC hdy X hX
  let k := Nat.clog 2 X
  have hX2 : X ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) X
  have h2k_le : 2 ^ k ≤ 2 * X := by
    by_cases hx1 : X = 1
    · subst X
      simp [k]
    · have h2 : 2 ≤ X := by omega
      have hkpos : 0 < k := Nat.clog_pos (by norm_num) h2
      have hpred : 2 ^ (Nat.clog 2 X).pred < X :=
        Nat.pow_pred_clog_lt_self (by norm_num) h2
      have hk : Nat.clog 2 X = (Nat.clog 2 X).pred + 1 :=
        (Nat.succ_pred_eq_of_pos hkpos).symm
      have hkpow : 2 ^ k = 2 * 2 ^ (Nat.clog 2 X).pred := by
        have h := congrArg (fun t : ℕ => 2 ^ t)
          (show k = (Nat.clog 2 X).pred + 1 from hk)
        rw [h, pow_succ]
        ring
      rw [hkpow]
      exact Nat.mul_le_mul_left 2 hpred.le
  have h2kR : ((2 : ℝ) ^ k) ≤ 2 * (X : ℝ) := by
    have hcast : ((2 : ℝ) ^ k) = ((2 ^ k : ℕ) : ℝ) := by norm_num [Nat.cast_pow]
    rw [hcast]
    exact_mod_cast h2k_le
  have hrpow_le : ((2 : ℝ) ^ k) ^ θ ≤ (2 : ℝ) ^ θ * (X : ℝ) ^ θ := by
    calc ((2 : ℝ) ^ k) ^ θ ≤ (2 * (X : ℝ)) ^ θ :=
          Real.rpow_le_rpow (by positivity) h2kR hθ.le
      _ = (2 : ℝ) ^ θ * (X : ℝ) ^ θ :=
          Real.mul_rpow (by norm_num) (Nat.cast_nonneg X)
  calc f X ≤ f (2 ^ k) := hmono X (2 ^ k) hX2
    _ ≤ C * ((2 : ℝ) ^ k) ^ θ := hdy k
    _ ≤ C * ((2 : ℝ) ^ θ * (X : ℝ) ^ θ) :=
        mul_le_mul_of_nonneg_left hrpow_le hC
    _ = (C * (2 : ℝ) ^ θ) * (X : ℝ) ^ θ := by ring

/-- The Hardy-Littlewood GRH bound, assembled from the dyadic bound and the rounding
estimate with no sorry. -/
theorem hardyLittlewood_split : LeanLab.DERZ1997.GRH → HLBound := by
  intro hG
  unfold HLBound
  intro ε hε
  have hδpos : 0 < min ε (1 / 8) := lt_min hε (by norm_num)
  have hδlt : min ε (1 / 8) < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨C, hC0, hC⟩ := leaf_dyadic_power_bound_h4t9 hG (min ε (1 / 8)) hδpos hδlt
  have hθ0 : 0 < 1 / 2 + min ε (1 / 8) := by linarith
  have hθ1 : 1 / 2 + min ε (1 / 8) < 1 := by
    have hmin := min_le_right ε (1 / 8)
    linarith
  have hEmono : ∀ n m : ℕ, n ≤ m →
      (LeanLab.ExceptionalSet.E n : ℝ) ≤ (LeanLab.ExceptionalSet.E m : ℝ) := by
    intro n m hnm
    unfold LeanLab.ExceptionalSet.E
    exact_mod_cast Finset.card_le_card
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm))
  have hfall := leaf_dyadic_to_all_h4t9 (fun n : ℕ => (LeanLab.ExceptionalSet.E n : ℝ))
    hEmono (1 / 2 + min ε (1 / 8)) hθ0 hθ1 C hC0 hC
  have hConst0 : 0 ≤ C * (2 : ℝ) ^ (1 / 2 + min ε (1 / 8)) :=
    mul_nonneg hC0 (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C * (2 : ℝ) ^ (1 / 2 + min ε (1 / 8)), ?_⟩
  intro X hX
  have hbound := hfall X hX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hθle : 1 / 2 + min ε (1 / 8) ≤ 1 / 2 + ε := by
    have hmin := min_le_left ε (1 / 8)
    linarith
  calc (LeanLab.ExceptionalSet.E X : ℝ)
      ≤ (C * (2 : ℝ) ^ (1 / 2 + min ε (1 / 8))) *
          (X : ℝ) ^ (1 / 2 + min ε (1 / 8)) := hbound
    _ ≤ (C * (2 : ℝ) ^ (1 / 2 + min ε (1 / 8))) *
          (X : ℝ) ^ (1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hθle) hConst0

end LeanLab.PerelliPintz1992
