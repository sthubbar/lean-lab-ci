/-
BJS arXiv page 8 display 21. An interpolation bound for the finite
suffix sum used in a coarser grid for Lemma 7.
Source https://arxiv.org/abs/2207.09452v6
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ChenExplicit.LinearSieve
import Mathlib.Analysis.SumIntegralComparisons

open Finset Real
namespace LeanLab.Cai2002

/-- For antitone samples the finite suffix sum lies below the chord
between two grid nodes. This bounds the sums in a coarse interpolation
of BJS page 8 display 21. The coefficients clear the chord denominator. -/
theorem antitone_suffix_chord781 (f : ℕ → ℝ) (hf : Antitone f)
    (a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ((c - a : ℕ) : ℝ) * (∑ i ∈ Ico b d, f i) ≤
      ((c - b : ℕ) : ℝ) * (∑ i ∈ Ico a d, f i) +
        ((b - a : ℕ) : ℝ) * (∑ i ∈ Ico c d, f i) := by
  have hleft : ((b - a : ℕ) : ℝ) * f b ≤ ∑ i ∈ Ico a b, f i := by
    have h := sum_le_sum (s := Ico a b) (fun i hi => hf (mem_Ico.mp hi).2.le)
    simpa only [sum_const, Nat.card_Ico, nsmul_eq_mul] using h
  have hright : ∑ i ∈ Ico b c, f i ≤ ((c - b : ℕ) : ℝ) * f b := by
    have h := sum_le_sum (s := Ico b c) (fun i hi => hf (mem_Ico.mp hi).1)
    simpa only [sum_const, Nat.card_Ico, nsmul_eq_mul] using h
  have hcross : ((b - a : ℕ) : ℝ) * (∑ i ∈ Ico b c, f i) ≤
      ((c - b : ℕ) : ℝ) * (∑ i ∈ Ico a b, f i) := by
    calc
      _ ≤ ((b - a : ℕ) : ℝ) * (((c - b : ℕ) : ℝ) * f b) :=
        mul_le_mul_of_nonneg_left hright (Nat.cast_nonneg _)
      _ = ((c - b : ℕ) : ℝ) * (((b - a : ℕ) : ℝ) * f b) := mul_left_comm ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hleft (Nat.cast_nonneg _)
  have hlength : ((c - a : ℕ) : ℝ) = ((c - b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) := by
    exact_mod_cast (show c - a = (c - b) + (b - a) by omega)
  rw [hlength, ← sum_Ico_consecutive f hab (hbc.trans hcd), ← sum_Ico_consecutive f hbc hcd]
  nlinarith only [hcross]

/-- The smaller of the two affine tangents bounds the BJS weight from
below on the even parameter range. BJS page 5 display 7 and the grid
comparison on page 8. -/
theorem hSieve_tangents781 (c x : ℝ) (hc : 0 < c) (hx : 2 ≤ x) :
    min (exp (-c) * (1 + c - x))
      (3 * exp (-c) / c * (1 + (1 + 1 / c) * (c - x))) ≤
        LeanLab.ChenExplicit.hSieve x := by
  have hx0 : 0 < x := by linarith
  have hbase : 1 + c - x ≤ exp (c - x) := by
    linarith only [add_one_le_exp (c - x)]
  have hExp : exp (-c) * (1 + c - x) ≤ exp (-x) := by
    calc
      _ ≤ exp (-c) * exp (c - x) := mul_le_mul_of_nonneg_left hbase (exp_nonneg _)
      _ = _ := by rw [← exp_add, show -c + (c - x) = -x by ring]
  have htangent : x * (1 + (1 + 1 / c) * (c - x)) ≤ c * exp (c - x) := by
    calc
      _ = c * (1 + c - x) - (c - x) ^ 2 * (1 + 1 / c) := by
        field_simp
        ring
      _ ≤ c * (1 + c - x) := sub_le_self _ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase hc.le
  have hInv : 3 * exp (-c) / c * (1 + (1 + 1 / c) * (c - x)) ≤
      3 * x⁻¹ * exp (-x) := by
    have h := mul_le_mul_of_nonneg_left htangent (show 0 ≤ 3 * exp (-c) by positivity)
    have hce : 3 * exp (-c) * (c * exp (c - x)) = c * (3 * exp (-x)) := by
      calc
        _ = 3 * c * (exp (-c) * exp (c - x)) := by ring
        _ = _ := by
          rw [← exp_add, show -c + (c - x) = -x by ring]
          ring
    rw [hce] at h
    calc
      _ = 3 * exp (-c) * (1 + (1 + 1 / c) * (c - x)) / c := by ring
      _ ≤ (3 * exp (-x)) / x := by
        apply (div_le_div_iff₀ hc hx0).mpr
        calc
          _ = 3 * exp (-c) * (x * (1 + (1 + 1 / c) * (c - x))) := by ring
          _ ≤ c * (3 * exp (-x)) := h
          _ = _ := mul_comm ..
      _ = _ := by ring
  unfold LeanLab.ChenExplicit.hSieve
  split_ifs with h2 h3
  · have h : x = 2 := le_antisymm h2 hx
    subst x
    exact (min_le_left ..).trans hExp
  · exact (min_le_left ..).trans hExp
  · exact (min_le_right ..).trans hInv

end LeanLab.Cai2002
