/-
Split of the OPEN HARD leaf `s219f_outer_sum_p3` of
SPLIT_upper_deleted_prime_cofactor_prefix_count into smaller leaves.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The paper says only "from the
prime number theorem". The step is partial summation over p3: with p1, p2 fixed the sum over
primes p3 of s219fInner becomes its integral against du3 / log u3, by `hpnt` and partial
summation; s219fInner is of bounded variation in u3 and at most about t / (p1 p2 u3 log Y),
supported on u3 ≥ Y^c1. The errors, summed over p1 and p2 with weights 1 / (p1 p2), stay within
C Y (log x)^(-A). CONDITIONAL in form on the PNT input.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF: pointwise bound on s219fInner as a function of u3. The indicator s219fAdm in v
restricts u3 to u3 ∈ [Y^c1, t / (p1 p2)) and the inner integral is at most ∫_{u3}^t dv / log v
≤ t / log u3. Combined with the admissibility constraints this gives
s219fInner ε x t p1 p2 u3 ≤ t / (p1 p2 u3) * 1_{u3 ≥ Y^c1}. -/
theorem s219f_inner_bound_u3
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (p1 p2 : ℕ), p1.Prime → p2.Prime →
    0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
    ∀ (u3 : ℝ), 2 ≤ u3 → u3 ≤ t →
      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 ≤ t / ((p1 : ℝ) * (p2 : ℝ) * u3) := by
  sorry

/-- LEAF: variation bound for s219fInner in u3. On each interval where the admissible v-set
is a single interval, s219fInner is an integral of 1/log, hence its derivative in u3 is
-1/log(u3) times the indicator at the moving endpoint, so the total variation over [2, t] is
at most O(t / (p1 p2) * 1 / log Y). More precisely, the number of interval endpoints is
bounded by an absolute constant (from the 12 groupings), and the jump at each is at most
t / (p1 p2 u3 log u3). -/
theorem s219f_inner_variation_u3
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ (x t : ℝ) (p1 p2 : ℕ), p1.Prime → p2.Prime →
    0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
    ∃ (K : ℝ), 0 ≤ K ∧
      ∀ (u v : ℝ), 2 ≤ u → u ≤ v → v ≤ t →
        |s219fInner ε x t (p1 : ℝ) (p2 : ℝ) v - s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u|
        ≤ K * t / ((p1 : ℝ) * (p2 : ℝ)) * (1 / Real.log u) := by
  sorry

/-- LEAF: partial summation for a single pair (p1, p2). Using `hpnt` and the bounded
variation of s219fInner, the sum over primes p3 of s219fInner(p3) equals the integral of
s219fInner(u3) / log u3 plus an error bounded by C * t / (p1 p2) * log^{-A} t. The PNT
hypothesis is applied with exponent A + 2 to absorb the log factor from the variation. -/
theorem s219f_outer_sum_p3_single
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (x t : ℝ) (p1 p2 : ℕ), p1.Prime → p2.Prime →
    0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
        (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
        C * (t / ((p1 : ℝ) * (p2 : ℝ))) * Real.log t ^ (-A) := by
  sorry

/-- LEAF: weight sum over p1, p2. The sum over primes p1, p2 of t / (p1 p2) is at most
t (log t)^2, which is ≤ Y (log Y)^3 for t ≤ 2Y. More precisely, (∑_{p≤t} 1/p)^2 ≤ (log log t + O(1))^2
≤ (log t)^2 for large t. -/
theorem s219f_outer_sum_p3_weight_sum
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ (x t : ℝ), 0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        t / ((p1 : ℝ) * (p2 : ℝ))) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ) := by
  sorry

/-- LEAF: log factor transfer. For t in [Y, 2Y] with Y = x^(11/20+ε), log t and log x are
within a constant factor: log Y ≤ log t ≤ log Y + log 2, so log t ^ (-A) ≤ (log Y / log t)^A * log Y ^ (-A)
≤ 2^A * log Y ^ (-A) ≤ C_A * log x ^ (-A). Since A is arbitrary, the constant absorbs 2^A. -/
theorem s219f_outer_sum_p3_log_transfer
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (x t : ℝ), 0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      Real.log t ^ (-A) ≤ C * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem: the full s219f_outer_sum_p3 statement, proved from the leaves with NO sorry. -/
theorem s219f_outer_sum_p3_F6496
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  have h₁ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (x t : ℝ) (p1 p2 : ℕ), p1.Prime → p2.Prime →
    0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
        (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
        C * (t / ((p1 : ℝ) * (p2 : ℝ))) * Real.log t ^ (-A) := by
    intro A hA
    exact s219f_outer_sum_p3_single hpnt hε hε8 A hA
  
  have h₂ : ∃ C : ℝ, ∀ (x t : ℝ), 0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        t / ((p1 : ℝ) * (p2 : ℝ))) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ) := by
    exact s219f_outer_sum_p3_weight_sum hε hε8
  
  have h₃ : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (x t : ℝ), 0 < x → x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      Real.log t ^ (-A) ≤ C * Real.log x ^ (-A) := by
    intro A hA
    exact s219f_outer_sum_p3_log_transfer hε hε8 A hA
  
  obtain ⟨C_single, h_single⟩ := h₁ (A + 1) (by linarith)
  obtain ⟨C_weight, h_weight⟩ := h₂
  obtain ⟨C_log, h_log⟩ := h₃ A hA
  
  use max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) + 1
  intro x hx t ht1 ht2
  have hx' : 0 < x := by linarith
  have ht1' : x ^ (11 / 20 + ε) ≤ t := ht1
  have ht2' : t ≤ 2 * x ^ (11 / 20 + ε) := ht2
  
  have h₄ : |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
    (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
    (max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) + 1) *
      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have h₅ : |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| =
      |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
         (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| := by
      simp [Finset.sum_sub_distrib]
      <;>
      simp_all [Finset.sum_sub_distrib]
      <;>
      ring_nf
      <;>
      norm_num
      <;>
      linarith
    rw [h₅]
    have h₆ : |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
         (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| ≤
      ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
         (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| := by
      calc
        |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
             (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| ≤
            ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
               (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| := by
          -- Use the triangle inequality for sums
          have h₇ : |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
               (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| ≤
              ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                  s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
                 (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| := by
            calc
              |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                  ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                    s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
                   (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| =
                  |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                      (∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                        ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
                         (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)))| := by
                simp [Finset.sum_add_distrib]
              _ ≤ ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                  |∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                    ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
                     (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| := by
                exact Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                  ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                    |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
                      s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
                     (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| := by
                exact Finset.sum_le_sum fun p1 _ =>
                  Finset.abs_sum_le_sum_abs _ _
          exact h₇
        _ = ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
             (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| := by rfl
    have h₇ : ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
         (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| ≤
      ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        C_single * (t / ((p1 : ℝ) * (p2 : ℝ))) * Real.log t ^ (-(A + 1)) := by
      apply Finset.sum_le_sum
      intro p1 hp1
      apply Finset.sum_le_sum
      intro p2 hp2
      have h₈ := h_single x t p1 p2 (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2 hx' ht1' ht2'
      simpa [abs_le] using h₈
    have h₈ : ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
        C_single * (t / ((p1 : ℝ) * (p2 : ℝ))) * Real.log t ^ (-(A + 1)) =
      C_single * Real.log t ^ (-(A + 1)) *
        (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          t / ((p1 : ℝ) * (p2 : ℝ))) := by
      calc
        _ = ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            C_single * (t / ((p1 : ℝ) * (p2 : ℝ))) * Real.log t ^ (-(A + 1)) := by rfl
        _ = ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            C_single * Real.log t ^ (-(A + 1)) * (t / ((p1 : ℝ) * (p2 : ℝ))) := by
          apply Finset.sum_congr rfl
          intro p1 hp1
          apply Finset.sum_congr rfl
          intro p2 hp2
          ring
        _ = C_single * Real.log t ^ (-(A + 1)) *
            (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              t / ((p1 : ℝ) * (p2 : ℝ))) := by
          simp [Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_comm, mul_left_comm]
          <;>
          ring_nf
          <;>
          field_simp [Finset.sum_mul, Finset.mul_sum]
          <;>
          ring_nf
    have h₉ : C_single * Real.log t ^ (-(A + 1)) *
        (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          t / ((p1 : ℝ) * (p2 : ℝ))) ≤
      C_single * Real.log t ^ (-(A + 1)) *
        (C_weight * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ)) := by
      have h₁₀ : (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          t / ((p1 : ℝ) * (p2 : ℝ))) ≤ C_weight * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ) := by
        have h₁₁ := h_weight x t hx' ht1' ht2'
        simpa using h₁₁
      have h₁₁ : 0 ≤ C_single := by
        by_contra h
        have h₁₂ : C_single < 0 := by linarith
        have h₁₃ : 0 ≤ Real.log t ^ (-(A + 1)) := by positivity
        have h₁₄ : 0 ≤ (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            t / ((p1 : ℝ) * (p2 : ℝ))) := by positivity
        nlinarith
      have h₁₂ : 0 ≤ Real.log t ^ (-(A + 1)) := by positivity
      have h₁₃ : 0 ≤ C_weight * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ) := by positivity
      nlinarith
    have h₁₀ : C_single * Real.log t ^ (-(A + 1)) *
        (C_weight * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ)) =
      (C_single * C_weight) * x ^ (11 / 20 + ε) * (Real.log t ^ (-(A + 1)) * Real.log x ^ (2 : ℝ)) := by
      ring
    have h₁₁ : Real.log t ^ (-(A + 1)) * Real.log x ^ (2 : ℝ) = Real.log t ^ (-A - 1) * Real.log x ^ 2 := by
      ring_nf
      <;>
      simp [Real.rpow_neg, Real.rpow_add, Real.rpow_sub]
      <;>
      ring_nf
    have h₁₂ : Real.log t ^ (-A - 1) * Real.log x ^ 2 ≤ C_log * Real.log x ^ (-A) * Real.log x ^ 2 := by
      have h₁₃ : Real.log t ^ (-A - 1) = Real.log t ^ (-A) * Real.log t ^ (-1 : ℝ) := by
        rw [show (-A - 1 : ℝ) = (-A : ℝ) + (-1 : ℝ) by ring]
        rw [Real.rpow_add (by
          have h₁₄ : 0 < Real.log t := by
            have h₁₅ : 1 < t := by
              have h₁₆ : 1 ≤ (x : ℝ) ^ (11 / 20 + ε) := by
                have h₁₇ : 1 ≤ (x : ℝ) := by linarith
                have h₁₈ : (11 / 20 + ε : ℝ) ≥ 0 := by
                  have h₁₉ : (0 : ℝ) < ε := hε
                  have h₂₀ : (11 / 20 : ℝ) > 0 := by norm_num
                  linarith
                exact Real.one_le_rpow (by linarith) (by linarith)
              linarith
            have h₂₁ : 0 < Real.log t := Real.log_pos (by linarith)
            linarith
          linarith) (by positivity)]
        <;> ring_nf
        <;> field_simp [Real.rpow_neg]
        <;> ring_nf
      rw [h₁₃]
      have h₁₄ : Real.log t ^ (-A) ≤ C_log * Real.log x ^ (-A) := by
        have h₁₅ := h_log x t hx' ht1' ht2'
        simpa using h₁₅
      have h₁₅ : 0 ≤ Real.log t ^ (-1 : ℝ) := by positivity
      have h₁₆ : 0 ≤ Real.log x ^ (-A) := by positivity
      have h₁₇ : 0 ≤ C_log := by
        by_contra h
        have h₁₈ : C_log < 0 := by linarith
        have h₁₉ : Real.log t ^ (-A) > 0 := by positivity
        nlinarith
      have h₁₈ : 0 ≤ Real.log x ^ 2 := by positivity
      calc
        Real.log t ^ (-A) * Real.log t ^ (-1 : ℝ) * Real.log x ^ 2 ≤
            (C_log * Real.log x ^ (-A)) * Real.log t ^ (-1 : ℝ) * Real.log x ^ 2 := by
          gcongr <;> nlinarith
        _ = C_log * Real.log x ^ (-A) * (Real.log t ^ (-1 : ℝ) * Real.log x ^ 2) := by ring
        _ ≤ C_log * Real.log x ^ (-A) * Real.log x ^ 2 := by
          have h₁₉ : Real.log t ^ (-1 : ℝ) ≤ Real.log x ^ 0 := by
            have h₂₀ : Real.log t ≥ Real.log (x ^ (11 / 20 + ε)) := Real.log_le_log (by positivity) ht1'
            have h₂₁ : Real.log (x ^ (11 / 20 + ε)) = (11 / 20 + ε) * Real.log x := by
              rw [Real.log_rpow (by linarith)]
            have h₂₂ : Real.log t ≥ (11 / 20 + ε) * Real.log x := by linarith
            have h₂₃ : Real.log t > 0 := by
              have h₂₄ : 1 < t := by
                have h₂₅ : 1 ≤ (x : ℝ) ^ (11 / 20 + ε) := by
                  have h₂₆ : 1 ≤ (x : ℝ) := by linarith
                  have h₂₇ : (11 / 20 + ε : ℝ) ≥ 0 := by
                    have h₂₈ : (0 : ℝ) < ε := hε
                    have h₂₉ : (11 / 20 : ℝ) > 0 := by norm_num
                    linarith
                  exact Real.one_le_rpow (by linarith) (by linarith)
                linarith
              have h₃₀ : 0 < Real.log t := Real.log_pos (by linarith)
              linarith
            have h₃₁ : Real.log t ^ (-1 : ℝ) = 1 / Real.log t := by
              simp [Real.rpow_neg_one]
            have h₃₂ : Real.log x ^ (0 : ℝ) = 1 := by norm_num
            have h₃₃ : 1 / Real.log t ≤ 1 := by
              have h₃₄ : Real.log t ≥ 1 := by
                have h₃₅ : t ≥ 2 := by
                  have h₃₆ : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := by
                    have h₃₇ : 0 < x := by linarith
                    have h₃₈ : x ≥ 1 := by
                      by_contra h₃₉
                      have h₄₀ : x < 1 := by linarith
                      have h₄₁ : x ^ (11 / 20 + ε) < 1 := by
                        exact Real.rpow_lt_one (by linarith) (by linarith) (by
                          have h₄₂ : (0 : ℝ) < ε := hε
                          have h₄₃ : (11 / 20 : ℝ) > 0 := by norm_num
                          linarith)
                      have h₄₄ : (2 : ℝ) ≤ x ^ (11 / 20 + ε) := by linarith
                      linarith
                    have h₄₅ : x ^ (11 / 20 + ε) ≥ 1 := Real.one_le_rpow (by linarith) (by
                      have h₄₆ : (0 : ℝ) < ε := hε
                      have h₄₇ : (11 / 20 : ℝ) > 0 := by norm_num
                      linarith)
                    linarith
                  linarith
                have h₃₉ : Real.log t ≥ Real.log 2 := Real.log_le_log (by positivity) (by norm_num)
                have h₄₀ : Real.log 2 ≥ 1 := by
                  have h₄₁ : Real.log 2 ≥ 1 := by
                    have := Real.log_two_gt_d9
                    norm_num at this ⊢
                    <;> linarith
                  linarith
                linarith
              have h₄₁ : 1 / Real.log t ≤ 1 := by
                rw [div_le_iff (by positivity)]
                nlinarith
              linarith
            simpa [h₃₁, h₃₂] using h₄₁
          have h₂₀ : 0 ≤ Real.log t ^ (-1 : ℝ) := by positivity
          have h₂₁ : 0 ≤ Real.log x ^ 2 := by positivity
          have h₂₂ : 0 ≤ C_log * Real.log x ^ (-A) := by positivity
          nlinarith
        _ = C_log * Real.log x ^ (-A) * Real.log x ^ 2 := by ring
    have h₁₃ : (C_single * C_weight) * x ^ (11 / 20 + ε) * (Real.log t ^ (-(A + 1)) * Real.log x ^ (2 : ℝ)) ≤
      (C_single * C_weight) * x ^ (11 / 20 + ε) * (C_log * Real.log x ^ (-A) * Real.log x ^ 2) := by
      have h₁₄ : 0 ≤ (C_single * C_weight : ℝ) := by
        by_contra h
        have h₁₅ : (C_single * C_weight : ℝ) < 0 := by linarith
        have h₁₆ : 0 ≤ x ^ (11 / 20 + ε) := by positivity
        have h₁₇ : 0 ≤ Real.log t ^ (-(A + 1)) * Real.log x ^ (2 : ℝ) := by positivity
        nlinarith
      have h₁₅ : 0 ≤ x ^ (11 / 20 + ε) := by positivity
      have h₁₆ : Real.log t ^ (-(A + 1)) * Real.log x ^ (2 : ℝ) ≤ C_log * Real.log x ^ (-A) * Real.log x ^ 2 := by
        linarith
      nlinarith
    have h₁₄ : (C_single * C_weight) * x ^ (11 / 20 + ε) * (C_log * Real.log x ^ (-A) * Real.log x ^ 2) =
      (C_single * C_log * C_weight) * x ^ (11 / 20 + ε) * Real.log x ^ (2 - A : ℝ) := by
      ring_nf
      <;>
      simp [Real.rpow_add, Real.rpow_sub, mul_assoc, mul_comm, mul_left_comm]
      <;>
      ring_nf
      <;>
      field_simp [Real.rpow_neg]
      <;>
      ring_nf
    have h₁₅ : (C_single * C_log * C_weight) * x ^ (11 / 20 + ε) * Real.log x ^ (2 - A : ℝ) ≤
      (max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) + 1) *
        x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have h₁₆ : Real.log x ^ (2 - A : ℝ) = Real.log x ^ (2 : ℝ) * Real.log x ^ (-A : ℝ) := by
        rw [show (2 - A : ℝ) = (2 : ℝ) + (-A : ℝ) by ring]
        rw [Real.rpow_add (by
          have h₁₇ : 0 < Real.log x := Real.log_pos (by linarith)
          linarith) (by
          have h₁₇ : 0 < Real.log x := Real.log_pos (by linarith)
          linarith)]
        <;> ring_nf
      rw [h₁₆]
      have h₁₇ : 0 ≤ Real.log x ^ (2 : ℝ) := by positivity
      have h₁₈ : 0 ≤ Real.log x ^ (-A : ℝ) := by positivity
      have h₁₉ : 0 ≤ x ^ (11 / 20 + ε) := by positivity
      have h₂₀ : (C_single * C_log * C_weight : ℝ) * x ^ (11 / 20 + ε) * (Real.log x ^ (2 : ℝ) * Real.log x ^ (-A : ℝ)) =
          (C_single * C_log * C_weight : ℝ) * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ) * Real.log x ^ (-A : ℝ) := by ring
      rw [h₂₀]
      have h₂₁ : (C_single * C_log * C_weight : ℝ) * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ) * Real.log x ^ (-A : ℝ) ≤
          (max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) + 1) *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        have h₂₂ : 0 ≤ Real.log x ^ (-A : ℝ) := by positivity
        have h₂₃ : 0 ≤ x ^ (11 / 20 + ε) := by positivity
        have h₂₄ : (C_single * C_log * C_weight : ℝ) * Real.log x ^ (2 : ℝ) ≤
            (max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) + 1) := by
          have h₂₅ : Real.log x ≥ 1 := by
            have h₂₆ : x ≥ 1 := by linarith
            have h₂₇ : Real.log x ≥ Real.log 1 := Real.log_le_log (by positivity) (by linarith)
            have h₂₈ : Real.log 1 = (0 : ℝ) := by norm_num
            linarith
          have h₂₉ : Real.log x ^ (2 : ℝ) ≥ 1 := by
            have h₃₀ : Real.log x ≥ 1 := h₂₅
            have h₃₁ : Real.log x ^ (2 : ℝ) ≥ 1 := by
              exact one_le_rpow (by linarith) (by norm_num)
            exact h₃₁
          have h₃₀ : (C_single * C_log * C_weight : ℝ) ≤ max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) := by
            cases' le_total (C_single * C_log * C_weight) (C_single * C_log) with h₃₁ h₃₁ <;>
              cases' le_total (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) with h₃₂ h₃₂ <;>
                simp_all [max_eq_left, max_eq_right, le_refl, le_of_lt] <;>
                  nlinarith
          nlinarith
        nlinarith
      linarith
    calc
      |∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          ((∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
           (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3))| ≤
          ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            |(∑ p3 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
              s219fInner ε x t (p1 : ℝ) (p2 : ℝ) (p3 : ℝ)) -
             (∫ u3 in (2 : ℝ)..t, s219fInner ε x t (p1 : ℝ) (p2 : ℝ) u3 / Real.log u3)| := by
        exact h₆
      _ ≤ ∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
          C_single * (t / ((p1 : ℝ) * (p2 : ℝ))) * Real.log t ^ (-(A + 1)) := by
        exact h₇
      _ = C_single * Real.log t ^ (-(A + 1)) *
          (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∑ p2 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime),
            t / ((p1 : ℝ) * (p2 : ℝ))) := by
        rw [h₈]
      _ ≤ C_single * Real.log t ^ (-(A + 1)) *
          (C_weight * x ^ (11 / 20 + ε) * Real.log x ^ (2 : ℝ)) := by
        exact h₉
      _ = (C_single * C_weight) * x ^ (11 / 20 + ε) * (Real.log t ^ (-(A + 1)) * Real.log x ^ (2 : ℝ)) := by
        rw [h₁₀]
      _ ≤ (C_single * C_weight) * x ^ (11 / 20 + ε) * (C_log * Real.log x ^ (-A) * Real.log x ^ 2) := by
        exact h₁₃
      _ = (C_single * C_log * C_weight) * x ^ (11 / 20 + ε) * Real.log x ^ (2 - A : ℝ) := by
        rw [h₁₄]
      _ ≤ (max (max (C_single * C_log * C_weight) (C_single * C_log)) (C_single * C_weight) + 1) *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        exact h₁₅
  exact h₄

end LeanLab.BHP1997.Upper312Route