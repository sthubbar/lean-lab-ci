/-
P0069 pages 27 and 32. Identity 4.14 preserves the joint contribution of
c2 and c3 in display 4.24 when their common inner cutoff is changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.P02Buchstab

open MinorantDefs1208 Task308
open scoped BigOperators

/-- Change the inner cutoff in display 4.24 while keeping the outer prime range.
The cutoff may depend on the outer prime, as long as it is at most that prime. -/
theorem lowerC2_add_lowerC3_of_inner_cutoff (x : ℝ) (k : ℕ) (z : ℕ → ℕ)
    (hz : ∀ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k), z p ≤ p) :
    lowerC2 x k + lowerC3 x k =
      -(∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
        roughIndicator (k / p) (z p)) +
      ∑ p ∈ (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k),
        ∑ q ∈ p.primesBelow.filter (fun q => z p ≤ q ∧ q ∣ k / p),
          roughIndicator (k / p / q) q := by
  let S := (topCut x).primesBelow.filter (fun p => lowCut x ≤ p ∧ p ∣ k)
  have sum_at_cut (t : ℕ → ℕ) (ht : ∀ p ∈ S, t p ≤ p) :
      (∑ p ∈ S, roughIndicator (k / p) p) =
      (∑ p ∈ S, roughIndicator (k / p) (t p)) -
      ∑ p ∈ S, ∑ q ∈ p.primesBelow.filter (fun q => t p ≤ q ∧ q ∣ k / p),
        roughIndicator (k / p / q) q := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    exact rough_buchstab_finite (k / p) (t p) p (ht p hp)
  have hlow : ∀ p ∈ S, lowCut x ≤ p := fun p hp => (Finset.mem_filter.mp hp).2.1
  change -(∑ p ∈ S, roughIndicator (k / p) (lowCut x)) +
      (∑ p ∈ S, ∑ q ∈ p.primesBelow.filter (fun q => lowCut x ≤ q ∧ q ∣ k / p),
        roughIndicator (k / p / q) q) =
    -(∑ p ∈ S, roughIndicator (k / p) (z p)) +
      (∑ p ∈ S, ∑ q ∈ p.primesBelow.filter (fun q => z p ≤ q ∧ q ∣ k / p),
        roughIndicator (k / p / q) q)
  linarith only [sum_at_cut (fun _ => lowCut x) hlow, sum_at_cut z hz]

open Filter in
/-- P0069 page 31, display 4.23 at level four. With M equal to x to the power μ,
the upper bound from that display cannot hold for the fixed cutoff x to the
power 11 over 90 when μ exceeds 22 over 45, even with a constant multiplier. -/
theorem lemma16_fixed_inner_cutoff_exceeds_bound {μ : ℝ} (hμ : 22 / 45 < μ) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (x ^ (11 / 10 : ℝ) / (x ^ μ) ^ 2) < x ^ (11 / 90 : ℝ) := by
  have hgap : 0 < 11 / 90 - (11 / 10 - 2 * μ) := by linarith
  filter_upwards [(tendsto_rpow_atTop hgap).eventually (eventually_gt_atTop C),
    eventually_gt_atTop (0 : ℝ)] with x hC hx
  have hpow : (x ^ μ) ^ 2 = x ^ (2 * μ) := by
    rw [mul_comm (2 : ℝ) μ, Real.rpow_mul hx.le, Real.rpow_two]
  rw [hpow, ← Real.rpow_sub hx]
  calc
    _ < x ^ (11 / 90 - (11 / 10 - 2 * μ)) * x ^ (11 / 10 - 2 * μ) :=
      mul_lt_mul_of_pos_right hC (Real.rpow_pos_of_pos hx _)
    _ = _ := by rw [← Real.rpow_add hx, sub_add_cancel]

/-- The exponent conditions of display 4.23 at level four admit a lower cutoff
in the fixed-cutoff gap when N is one and M has exponent below one half. -/
theorem lemma16_level_four_lowered_cutoff {μ : ℝ} (hμ : 22 / 45 < μ) (hhalf : μ < 1 / 2) :
    ∃ ζ : ℝ, 1 / 10 < ζ ∧ ζ < 11 / 90 ∧ ζ + 2 * μ < 11 / 10 ∧ μ < 31 / 40 := by
  refine ⟨3 / 5 - μ, ?_, ?_, ?_, ?_⟩ <;> linarith

end LeanLab.BHP1997.P02Buchstab
