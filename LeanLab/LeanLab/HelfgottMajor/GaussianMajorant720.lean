import Mathlib

/-!
Summability support for the Gaussian Mellin expansion in the small twist window estimates.
The source profile is P0014 page 43, proof of display 4.43.
The series and its two step recurrence are derived auxiliary statements, not quoted paper bounds.
No numerical tail bound or zero sampling bound is asserted.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.GaussianMajorant720
open Real Filter

/-- Exact two step recurrence for the Gaussian Gamma majorant.
Derived support for the twist expansion, P0014 page 43.
-/
theorem gaussian_majorant_step (c : ℝ) (n : ℕ) :
    c ^ (n + 2) / ((n + 2).factorial : ℝ) *
      ((2 : ℝ) ^ (((n + 2 : ℕ) : ℝ) / 2 - 3 / 4) * Real.Gamma (((n + 2 : ℕ) : ℝ) / 2 + 1 / 4)) =
    (c ^ n / (n.factorial : ℝ) *
      ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) *
      (c ^ 2 * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
  have he : ((n + 2 : ℕ) : ℝ) / 2 - 3 / 4 = (n : ℝ) / 2 - 3 / 4 + 1 := by
    push_cast; ring
  have hg : ((n + 2 : ℕ) : ℝ) / 2 + 1 / 4 = ((n : ℝ) / 2 + 1 / 4) + 1 := by
    push_cast; ring
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  rw [he, hg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
    Real.Gamma_add_one (by positivity : (n : ℝ) / 2 + 1 / 4 ≠ 0),
    pow_add, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  field_simp
  <;> ring

/-- The Gamma majorant of the Gaussian Mellin twist series is summable for every nonnegative
coefficient c. The proof uses the exact Gamma recurrence on the even and odd subsequences.
Derived support for the Gaussian profile on P0014 page 43.
-/
theorem gaussian_majorant_summable (c : ℝ) (hc : 0 ≤ c) :
    Summable (fun n : ℕ => c ^ n / (n.factorial : ℝ) *
      ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))) := by
  let A : ℕ → ℝ := fun n => c ^ n / (n.factorial : ℝ) *
    ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))
  have hA (n : ℕ) : 0 ≤ A n := by
    dsimp [A]
    exact mul_nonneg (div_nonneg (pow_nonneg hc _) (Nat.cast_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity)).le)
  have hstep (n : ℕ) : A (n + 2) = A n *
      (c ^ 2 * ((n : ℝ) + 1 / 2) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) :=
    gaussian_majorant_step c n
  have hcontract (k : ℕ) (hk : max 1 (4 * c ^ 2) ≤ (k : ℝ)) :
      A (k + 2) ≤ (1 / 2) * A k := by
    have hk1 : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
    have hkc : 4 * c ^ 2 ≤ (k : ℝ) := (le_max_right _ _).trans hk
    have hden : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    have hr : c ^ 2 * ((k : ℝ) + 1 / 2) /
        (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [sq_nonneg c, mul_nonneg (sub_nonneg.mpr hkc) (by linarith : 0 ≤ (k : ℝ) + 1 / 2)]
    rw [hstep]
    nlinarith [mul_nonneg (hA k) (sub_nonneg.mpr hr)]
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (4 * c ^ 2))
  have hsub (r : ℕ) : Summable (fun n : ℕ => A (2 * n + r)) := by
    apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hA _), abs_of_nonneg (hA _)]
    have hkn : max 1 (4 * c ^ 2) ≤ ((2 * n + r : ℕ) : ℝ) := by
      exact hN.trans (by exact_mod_cast (show N ≤ 2 * n + r by omega))
    convert hcontract (2 * n + r) hkn using 1 <;> congr 1 <;> omega
  exact (hsub 0).even_add_odd (hsub 1)

/-- A two step geometric estimate for the tail of the Gaussian Gamma majorant.
Only the first two retained terms need numerical bounds.
Derived support for the small twist tail estimates, P0014 page 43.
-/
theorem gaussian_majorant_tail_le (c : ℝ) (hc : 0 ≤ c) (N : ℕ)
    (hN : max 1 (2 * c ^ 2) ≤ (N : ℝ)) :
    (∑' n : ℕ, c ^ (n + N) / ((n + N).factorial : ℝ) *
      ((2 : ℝ) ^ (((n + N : ℕ) : ℝ) / 2 - 3 / 4) *
        Real.Gamma (((n + N : ℕ) : ℝ) / 2 + 1 / 4))) ≤
    2 * (c ^ N / (N.factorial : ℝ) *
      ((2 : ℝ) ^ ((N : ℝ) / 2 - 3 / 4) * Real.Gamma ((N : ℝ) / 2 + 1 / 4)) +
      c ^ (N + 1) / ((N + 1).factorial : ℝ) *
      ((2 : ℝ) ^ (((N + 1 : ℕ) : ℝ) / 2 - 3 / 4) *
        Real.Gamma (((N + 1 : ℕ) : ℝ) / 2 + 1 / 4))) := by
  let A : ℕ → ℝ := fun n => c ^ n / (n.factorial : ℝ) *
    ((2 : ℝ) ^ ((n : ℝ) / 2 - 3 / 4) * Real.Gamma ((n : ℝ) / 2 + 1 / 4))
  have hA (n : ℕ) : 0 ≤ A n := by
    dsimp [A]
    exact mul_nonneg (div_nonneg (pow_nonneg hc _) (Nat.cast_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity)).le)
  have hstep (n : ℕ) : A (n + N + 2) ≤ (1 / 2) * A (n + N) := by
    have hk1 : (1 : ℝ) ≤ (n + N : ℕ) :=
      (le_max_left _ _).trans (hN.trans (by exact_mod_cast Nat.le_add_left N n))
    have hkc : 2 * c ^ 2 ≤ ((n + N : ℕ) : ℝ) :=
      (le_max_right _ _).trans (hN.trans (by exact_mod_cast Nat.le_add_left N n))
    have hden : 0 < (((n + N : ℕ) : ℝ) + 1) * (((n + N : ℕ) : ℝ) + 2) := by positivity
    have hr : c ^ 2 * (((n + N : ℕ) : ℝ) + 1 / 2) /
        ((((n + N : ℕ) : ℝ) + 1) * (((n + N : ℕ) : ℝ) + 2)) ≤ 1 / 2 := by
      apply (div_le_iff₀ hden).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hkc)
        (by linarith : 0 ≤ ((n + N : ℕ) : ℝ) + 1 / 2)]
    have he : A (n + N + 2) = A (n + N) *
        (c ^ 2 * (((n + N : ℕ) : ℝ) + 1 / 2) /
          ((((n + N : ℕ) : ℝ) + 1) * (((n + N : ℕ) : ℝ) + 2))) :=
      gaussian_majorant_step c (n + N)
    rw [he]
    nlinarith [mul_nonneg (hA (n + N)) (sub_nonneg.mpr hr)]
  have hs : Summable A := gaussian_majorant_summable c hc
  have hg : Summable (fun n => A (n + N)) := (summable_nat_add_iff N).mpr hs
  have hg2 : Summable (fun n => A (n + N + 2)) := by
    simpa only [Nat.add_assoc, Nat.add_comm N 2] using (summable_nat_add_iff 2).mpr hg
  have hle := hg2.tsum_le_tsum hstep (hg.mul_left (1 / 2))
  rw [tsum_mul_left] at hle
  have heq := hg.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at heq
  have htail : (∑' n, A (n + 2 + N)) = ∑' n, A (n + N + 2) := by
    apply tsum_congr
    intro n
    congr 1
    omega
  rw [htail] at heq
  change (∑' n, A (n + N)) ≤ 2 * (A N + A (N + 1))
  rw [Nat.add_comm 1 N] at heq
  linarith only [hle, heq]

end LeanLab.HelfgottMajor.GaussianMajorant720
