/-
Energy of the short frequencies for the model in Pintz and Althöfer page 8.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.SPLIT_s6_leaf_ofw_short
import LeanLab.ExceptionalSet.OddWindow741
import LeanLab.ExceptionalSet.ShortModel741

namespace LeanLab.ExceptionalSet.ShortEnergy741

open Finset Real MeasureTheory AddCircle PintzAlthofer2026Bessel PintzAlthofer2026Model
open BG2026.Decomp522a.OfwShort
open private tsum_sq_split summable_of_support_Icc from LeanLab.ExceptionalSet.SPLIT_s6_leaf_ofw_short

/-- The two certified component bounds give this part of the off-window energy for every Θ ≥ 1/2. -/
theorem short (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  classical
  obtain ⟨C1, hC1, X1, h1⟩ := OddWindow741.short_primes
  obtain ⟨C2, hC2, X2, h2⟩ := ShortModel741.short_model ε hε
  refine ⟨2 * C1 + 2 * C2, by positivity, X1 + X2 + 1, ?_⟩
  intro X hX
  have hXpos : 0 < X := by omega
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  let P : ℤ → Prop := fun n => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let a : ℤ → ℂ := fun n => ((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
      Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let b : ℤ → ℂ := fun n => fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n
  let c : ℤ → ℂ := fun _ => 0
  have hsupp : ∀ (g : ℤ → ℝ) (n : ℤ), ¬ ((0 : ℤ) ≤ n ∧ n ≤ (X : ℤ)) →
      (if P n then g n else 0) = 0 := by
    intro g n hn
    exact if_neg (fun h => hn ⟨h.1, h.2.1⟩)
  have hs1 : Summable (fun n => if P n then ‖a n - c n‖ ^ 2 else 0) :=
    summable_of_support_Icc _ _ _ (hsupp _)
  have hs2 : Summable (fun n => if P n then ‖c n - b n‖ ^ 2 else 0) :=
    summable_of_support_Icc _ _ _ (hsupp _)
  have hmain := tsum_sq_split P a b c hs1 hs2
  have hac : (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) =
      ∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn]
      simp only [a, c, sub_zero]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [if_neg hn, if_neg hn]
  have hcb : (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) =
      ∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn]
      simp only [b, c, zero_sub, norm_neg]
    · rw [if_neg hn, if_neg hn]
  have e1 := h1 X (by omega)
  have e2 := h2 X (by omega)
  rw [← hac] at e1
  rw [← hcb] at e2
  have hpow1 : (X : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hpow2 : (X : ℝ) ^ (5 / 2 + ε) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  calc _ ≤ 2 * (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) := hmain
    _ ≤ 2 * (C1 * (X : ℝ) ^ (2 : ℝ)) + 2 * (C2 * (X : ℝ) ^ (5 / 2 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num))
          (mul_le_mul_of_nonneg_left e2 (by norm_num))
    _ ≤ (2 * C1 + 2 * C2) * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow1 hC1, mul_le_mul_of_nonneg_left hpow2 hC2]

example : type_of% @BG2026.Decomp522a.leaf_ofw_short :=
  fun Θ hΘ1 _ _ ε hε _ => short Θ hΘ1 ε hε

#print axioms short

end LeanLab.ExceptionalSet.ShortEnergy741
