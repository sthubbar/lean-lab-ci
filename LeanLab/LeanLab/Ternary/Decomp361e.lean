/-
P0028 https://arxiv.org/abs/1610.02017v2, pages 11 and 12, equation 5.1.
Make the sieve majorant explicit before leaving its Fourier estimate OPEN.
At n zero the finite extension is set by the displayed finite sums.
Only positive n occur in the paper comparison.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.MMSTransference

namespace LeanLab.Ternary.MMS.Task361
open Finset

/-- The rough number indicator from P0028 page 11, before equation 5.1. -/
noncomputable def roughIndicator (n : ℕ) (y : ℝ) : ℝ := by
  classical
  exact if ∀ p : ℕ, p.Prime → (p : ℝ) < y → ¬ p ∣ n then 1 else 0

/-- The explicit Harman sieve majorant in P0028 page 11, equation 5.1.
Each ordered prime triple determines its remaining factor by division.
The finite bounds cover every such factorization when n is positive. -/
noncomputable def harmanMajorant (x : ℝ) (n : ℕ) : ℝ := by
  classical
  exact roughIndicator n (x ^ (1 / 4 : ℝ)) +
    ∑ p₁ ∈ range (n + 1), ∑ p₂ ∈ range (n + 1), ∑ p₃ ∈ range (n + 1),
      if p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ x ^ (1 / 10 : ℝ) < p₁ ∧
          p₁ < p₂ ∧ p₂ < p₃ ∧ (p₃ : ℝ) < x ^ (1 / 4 : ℝ) ∧ p₁ * p₂ * p₃ ∣ n then
        roughIndicator (n / (p₁ * p₂ * p₃)) p₁ else 0

/-- The rough number indicator is nonnegative. Directly from its paper definition. -/
theorem roughIndicator_nonneg (n : ℕ) (y : ℝ) : 0 ≤ roughIndicator n y := by
  classical
  unfold roughIndicator
  split_ifs <;> norm_num

/-- A prime at least y has no prime divisor below y.
P0028 page 11, the majorization behind equation 5.1. -/
theorem roughIndicator_prime {n : ℕ} (hn : n.Prime) {y : ℝ} (hy : y ≤ n) :
    roughIndicator n y = 1 := by
  classical
  unfold roughIndicator
  rw [if_pos]
  intro p hp hpy hpn
  rcases (Nat.dvd_prime hn).mp hpn with hp1 | hpeq
  · exact hp.ne_one hp1
  · subst p
    linarith

/-- The correction terms in equation 5.1 are nonnegative. -/
theorem harmanMajorant_nonneg (x : ℝ) (n : ℕ) : 0 ≤ harmanMajorant x n := by
  classical
  unfold harmanMajorant
  apply add_nonneg (roughIndicator_nonneg _ _)
  apply sum_nonneg
  intro p₁ hp₁
  apply sum_nonneg
  intro p₂ hp₂
  apply sum_nonneg
  intro p₃ hp₃
  split_ifs
  · exact roughIndicator_nonneg _ _
  · exact le_rfl

/-- The explicit sieve majorant dominates the prime indicator above its roughness cutoff.
P0028 page 11, equation 5.1. -/
theorem primeIndicator_le_harmanMajorant {x : ℝ} {n : ℕ}
    (hcut : x ^ (1 / 4 : ℝ) ≤ n) : ρ n ≤ harmanMajorant x n := by
  classical
  by_cases hn : n.Prime
  · unfold harmanMajorant
    rw [roughIndicator_prime hn hcut]
    have hsum : 0 ≤ ∑ p₁ ∈ range (n + 1), ∑ p₂ ∈ range (n + 1), ∑ p₃ ∈ range (n + 1),
        if p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ x ^ (1 / 10 : ℝ) < p₁ ∧
          p₁ < p₂ ∧ p₂ < p₃ ∧ (p₃ : ℝ) < x ^ (1 / 4 : ℝ) ∧ p₁ * p₂ * p₃ ∣ n then
          roughIndicator (n / (p₁ * p₂ * p₃)) p₁ else 0 := by
      apply sum_nonneg
      intro p₁ hp₁
      apply sum_nonneg
      intro p₂ hp₂
      apply sum_nonneg
      intro p₃ hp₃
      split_ifs
      · exact roughIndicator_nonneg _ _
      · exact le_rfl
    simpa [ρ, hn] using hsum
  · simpa [ρ, hn] using harmanMajorant_nonneg x n

/-- The whole Theorem 2.1 interval lies above the roughness cutoff once x is at least 16.
Derived interval arithmetic for P0028 pages 3 and 11. -/
theorem interval_above_rough_cutoff {x θ : ℝ} (hx : 16 ≤ x) (hθ : θ ≤ 1) :
    x ^ (1 / 4 : ℝ) ≤ x - x ^ θ / 3 := by
  have hxpos : 0 < x := by linarith
  have hroot : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hxpos.le]
    norm_num
  have hpow : (16 : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hx _
  have hfour : x ≤ (x / 2) ^ (4 : ℕ) := by nlinarith [mul_nonneg hxpos.le (sub_nonneg.mpr hpow)]
  have hhalf : x ^ (1 / 4 : ℝ) ≤ x / 2 :=
    le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (by rwa [hroot])
  have htheta : x ^ θ ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hθ
  linarith

end LeanLab.Ternary.MMS.Task361

namespace LeanLab.Ternary.MMS.Task379
open Finset MeasureTheory
open scoped Interval

/-- The reference interval length h1 from MMS page 11 before Proposition 5.1. -/
noncomputable def referenceLength (x : ℝ) : ℝ :=
  x * Real.exp (-Real.sqrt (Real.log x))

/-- A fixed smooth profile rescaled to the paper long reference interval.
MMS page 11, the arbitrary smooth g1 in Proposition 5.1.
The Mathlib flat exponential factors give support in the closed interval
and strict positivity inside it. This particular profile is our choice. -/
noncomputable def referenceWeight (x t : ℝ) : ℝ :=
  expNegInvGlue ((t - x) / referenceLength x) *
    expNegInvGlue (1 - (t - x) / referenceLength x)

/-- The normalized reference mean, multiplied by log x.
MMS page 11 bottom display and page 12 definition of alpha plus.
The denominator is the zero frequency Fourier integral of g1.
For positive x the smooth weight has a positive integral. -/
noncomputable def referenceMean (x : ℝ) : ℝ :=
  Real.log x *
    (∑ n ∈ ints x (x + referenceLength x),
      referenceWeight x n * Task361.harmanMajorant x n) /
    (∫ t in x..(x + referenceLength x), referenceWeight x t)

/-- The chosen smooth reference profile is nonnegative.
Derived verification of the allowed g1 in MMS page 11 Proposition 5.1. -/
theorem referenceWeight_nonneg (x t : ℝ) : 0 ≤ referenceWeight x t := by
  exact mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- The reference length is positive whenever x is positive.
MMS page 11 definition of h1. -/
theorem referenceLength_pos {x : ℝ} (hx : 0 < x) : 0 < referenceLength x :=
  mul_pos hx (Real.exp_pos _)

/-- The chosen g1 is strictly positive at the midpoint of its interval.
Derived nonvacuity check for MMS page 11 Proposition 5.1. -/
theorem referenceWeight_midpoint_pos {x : ℝ} (hx : 0 < x) :
    0 < referenceWeight x (x + referenceLength x / 2) := by
  have hh := referenceLength_pos hx
  have he : (x + referenceLength x / 2 - x) / referenceLength x = (1 / 2 : ℝ) := by
    field_simp [hh.ne']; ring
  unfold referenceWeight
  rw [he]
  exact mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))

/-- The chosen g1 is smooth of every finite order, including at its endpoints.
Derived verification of the allowed smooth reference profile in MMS page 11. -/
theorem referenceWeight_contDiff (x : ℝ) (k : ℕ) :
    ContDiff ℝ k (referenceWeight x) := by
  unfold referenceWeight
  exact (expNegInvGlue.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
    (expNegInvGlue.contDiff.comp
      (contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)))

/-- The reference weight is positive at every interior point.
Derived verification of the reference interval in MMS page 11. -/
theorem referenceWeight_pos_inside {x t : ℝ} (hx : 0 < x)
    (ht : x < t) (htu : t < x + referenceLength x) :
    0 < referenceWeight x t := by
  have hh := referenceLength_pos hx
  have hu : 0 < (t - x) / referenceLength x := div_pos (by linarith) hh
  have hv : (t - x) / referenceLength x < 1 :=
    (div_lt_one hh).mpr (by linarith)
  exact mul_pos (expNegInvGlue.pos_of_pos hu) (expNegInvGlue.pos_of_pos (by linarith))

/-- The reference weight vanishes off the interior of its prescribed interval.
Derived support verification for MMS page 11 Proposition 5.1. -/
theorem referenceWeight_zero_outside {x t : ℝ} (hx : 0 < x)
    (ht : t ≤ x ∨ x + referenceLength x ≤ t) : referenceWeight x t = 0 := by
  have hh := referenceLength_pos hx
  unfold referenceWeight
  rcases ht with ht | ht
  · rw [expNegInvGlue.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh.le),
      zero_mul]
  · have hu : 1 ≤ (t - x) / referenceLength x :=
      (one_le_div hh).mpr (by linarith)
    rw [expNegInvGlue.zero_of_nonpos (by linarith : 1 - (t - x) / referenceLength x ≤ 0),
      mul_zero]

/-- The normalization denominator is strictly positive for every positive x.
Derived nonvacuity verification for the reference mean on MMS page 11. -/
theorem referenceWeight_integral_pos {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in x..(x + referenceLength x), referenceWeight x t := by
  have hh := referenceLength_pos hx
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    ((referenceWeight_contDiff x 0).continuous.intervalIntegrable _ _)
  · intro t ht
    exact referenceWeight_pos_inside hx ht.1 ht.2
  · linarith

/-- The normalized reference mean is nonnegative once x is at least one.
Derived sign verification of the mean in MMS page 11 bottom display. -/
theorem referenceMean_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ referenceMean x := by
  have hx0 : 0 < x := by linarith
  unfold referenceMean
  apply div_nonneg
  · apply mul_nonneg (Real.log_nonneg hx)
    apply sum_nonneg
    intro n hn
    exact mul_nonneg (referenceWeight_nonneg x n) (Task361.harmanMajorant_nonneg x n)
  · exact (referenceWeight_integral_pos hx0).le

end LeanLab.Ternary.MMS.Task379
