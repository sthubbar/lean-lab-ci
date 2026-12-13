/-
Decomposition of `s219f_outer_sum_p2` for FREE-nv-9 task8637.

The assembly separates the analytic partial summation step at a fixed first prime
from the elementary reciprocal-prime sum and the finite-sum triangle step.
No existing Lean file is edited. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF The reciprocal-prime sum is at most one plus the logarithm of its upper
endpoint. The primes are a subfamily of the positive integers, and the harmonic
sum is at most one plus the logarithm of the endpoint. At the endpoint two the
left side is one half. -/
theorem s219f_reciprocal_prime_sum_F8637 {t : ℝ} (ht : 2 ≤ t) :
    (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ)) ≤
      1 + Real.log t := by
  have ht0 : 1 ≤ t := le_trans ht (by norm_num)
  have hn1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht0)
  have hsub : (∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), 1 / (p : ℝ)) ≤
      ∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun k _ _ => by positivity)
  have hh : ∑ k ∈ Finset.range (⌊t⌋₊ + 1), 1 / (k : ℝ) =
      ((harmonic ⌊t⌋₊ : ℚ) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp [harmonic]
  have hlog := harmonic_le_one_add_log ⌊t⌋₊
  have hlt : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t :=
    Real.log_le_log (by exact_mod_cast hn1) (Nat.floor_le (by linarith))
  rw [hh] at hlog
  exact hsub.trans (hlog.trans (by linarith))

/-- LEAF The finite-sum triangle step. A pointwise absolute bound by a
nonnegative weight gives the same bound after summing. On a singleton set with
weight one and function value minus one, both sides equal one. -/
theorem s219f_abs_sum_F8637 {P : Finset ℕ} {f w : ℕ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hw : ∀ p ∈ P, 0 ≤ w p)
    (hf : ∀ p ∈ P, |f p| ≤ K * w p) :
    |∑ p ∈ P, f p| ≤ K * ∑ p ∈ P, w p := by
  calc
    |∑ p ∈ P, f p| ≤ ∑ p ∈ P, |f p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ P, K * w p :=
      Finset.sum_le_sum fun p hp => hf p hp
    _ = K * ∑ p ∈ P, w p := by simp only [Finset.mul_sum]

/-- LEAF The fixed first-prime partial summation estimate. For one fixed prime
p1, the prime sum over p2 is replaced by the integral over u2. The discrepancy
has one extra logarithmic saving and is weighted by one divided by p1. The
prime-counting hypothesis supplies the short-interval estimate used by partial
summation. The concrete local shape is one first prime equal to two, with an
empty second-prime sum and a zero inner integral. -/
theorem s219f_fixed_p1_partial_sum_F8637
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧
      q.2.1 ≤ q.1 ∧ q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ t : ℝ,
      x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      ∀ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        |(∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3) -
          (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
            s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3))| ≤
          C * (1 / (p1 : ℝ)) * x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by
  sorry

/-- The assembly combines the fixed first-prime estimate with the reciprocal-prime
sum and the finite-sum triangle step. It is conditional on the analytic LEAF and
contains no direct open goal. -/
theorem s219f_outer_sum_p2_F8637
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧
      q.2.1 ≤ q.1 ∧ q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1, hC1_bound⟩ :=
    s219f_fixed_p1_partial_sum_F8637 hpnt hε hε8 hmeas (A + 1) (by linarith)
  refine ⟨max (max (Real.exp 43) C1) (3 * C1 + 1), fun x hx t ht1 ht2 => ?_⟩
  have hxexp : Real.exp 43 ≤ x := le_trans (le_max_left _ _) hx
  have hxC1 : C1 ≤ x := le_trans (le_max_right (le_max_left _ _) _) hx
  let P : Finset ℕ := (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime
  let f : ℕ → ℝ := fun p1 =>
    (∑ p2 ∈ P, ∫ u3 in (2 : ℝ)..t,
      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3) -
      (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3))
  let w : ℕ → ℝ := fun p1 => (1 / (p1 : ℝ)) * x ^ (11 / 20 + ε) *
    Real.log x ^ (-(A + 1))
  have hshape : (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3))) =
      ∑ p1 ∈ P, f p1 := by
    simp only [P, f, Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p1 hp1 => rfl)
  have hw : ∀ p1 ∈ P, 0 ≤ w p1 := by
    intro p1 hp1
    have hp1pos : 0 < (p1 : ℝ) := by
      exact_mod_cast (Nat.Prime.pos ((Finset.mem_filter.mp hp1).2))
    simp only [w]
    positivity
  have hf : ∀ p1 ∈ P, |f p1| ≤ C1 * w p1 := by
    intro p1 hp1
    simpa only [f, w, P] using hC1_bound x hxC1 t ht1 ht2 hp1
  have hsum := s219f_abs_sum_F8637 P f w C1 hC1 hw hf
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hlogx : 43 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 43) hxexp
    rwa [Real.log_exp] at h
  have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have ht0 : 0 < t := by linarith
  have hlogt : Real.log t ≤ Real.log 2 + (11 / 20 + ε) * Real.log x := by
    have h := Real.log_le_log hY0.ne' ht2
    rwa [Real.log_mul (by norm_num) hY0.ne', Real.log_rpow hx0] at h
  have heps : 11 / 20 + ε ≤ 1 := by norm_num [hε8]
  have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9
  have hlt : Real.log t ≤ 2 * Real.log x := by
    nlinarith
  have hlogpow : 0 ≤ Real.log x ^ (-(A + 1)) := Real.rpow_nonneg hlogx.le _
  have hpow : Real.log x ^ (-(A + 1)) * Real.log x = Real.log x ^ (-A) := by
    rw [← Real.rpow_add (Real.log_pos (by linarith))]
    congr 1
    ring
  rw [hshape]
  calc
    |∑ p1 ∈ P, f p1| ≤ C1 * ∑ p1 ∈ P, w p1 := hsum
    _ = C1 * (∑ p1 ∈ P, (1 / (p1 : ℝ))) *
        x ^ (11 / 20 + ε) * Real.log x ^ (-(A + 1)) := by
          simp only [w]
          rw [Finset.sum_mul]
          rw [← Finset.mul_sum]
          ring
    _ ≤ C1 * (1 + Real.log t) * x ^ (11 / 20 + ε) *
        Real.log x ^ (-(A + 1)) := by
          apply mul_le_mul_of_nonneg_left
          apply mul_le_mul_of_nonneg_left
          · apply mul_le_mul_of_nonneg_left
            exact s219f_reciprocal_prime_sum_F8637 (by linarith [ht1])
          · positivity
          · positivity
    _ ≤ C1 * (3 * Real.log x) * x ^ (11 / 20 + ε) *
        Real.log x ^ (-(A + 1)) := by
          apply mul_le_mul_of_nonneg_left
          apply mul_le_mul_of_nonneg_left
          · linarith
          · positivity
          · positivity
    _ = 3 * C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          rw [← hpow]
          ring
    _ ≤ max (max (Real.exp 43) C1) (3 * C1 + 1) *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          apply mul_le_mul_of_nonneg_right
          · linarith
          · positivity

end LeanLab.BHP1997.Upper312Route
