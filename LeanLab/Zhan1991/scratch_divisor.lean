import Mathlib
open Finset Real

noncomputable section

/-- The harmonic sum bound: ∑_{n=1}^m 1/n ≤ log m + 1 for m ≥ 1. -/
lemma harmonic_sum_le (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ≤ Real.log (m : ℝ) + 1 := by
  induction' m using Nat.strong_induction_on with m ih
  rcases Nat.eq_or_lt_of_le hm with (rfl | hm')
  · norm_num [Real.log_one]
  · have hm1 : 1 ≤ m := by omega
    rw [Finset.sum_Icc_succ_top (by omega) (fun n => (1 : ℝ) / (n : ℝ))]
    -- not quite right, let me use a different approach
    sorry

/-- Divisor moment bound: for any m, ∑_{n≤x} τ(n)^m / n ≤ C * (log x)^{2^m}. -/
lemma divisor_moment_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (((Nat.divisors n).card : ℝ) ^ m) * ((n : ℝ)⁻¹)
    ≤ C * Real.log x ^ (2 ^ m) := by
  induction' m with m ih
  · -- m = 0: τ(n)^0 = 1
    refine ⟨2, by norm_num, fun x hx => ?_⟩
    have hx' : 1 ≤ ⌊x⌋₊ := by
      have : 1 ≤ x := by linarith
      exact Nat.one_le_floor this
    calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) * ((n : ℝ)⁻¹)
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((n : ℝ)⁻¹) := by simp
      _ ≤ Real.log (⌊x⌋₊ : ℝ) + 1 := harmonic_sum_le ⌊x⌋₊ hx'
      _ ≤ Real.log x + 1 := by
        apply add_le_add_right
        exact Real.log_le_log (by positivity) (by exact mod_cast Nat.floor_le (by linarith : 0 ≤ x))
      _ ≤ 2 * Real.log x ^ (2 ^ 0) := by
        rw [pow_one, pow_zero, mul_one]
        have hlog : 1 ≤ Real.log x := by
          apply Real.one_le_log_of_le ?_ hx
          -- need x ≥ e, but we only have x ≥ 2
          sorry
        linarith
  · -- inductive step
    sorry
