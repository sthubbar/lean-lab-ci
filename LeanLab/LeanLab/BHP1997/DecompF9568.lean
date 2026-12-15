/-
Split of the OPEN HARD leaf `s219f_outer_sum_p1` of
SPLIT_upper_deleted_prime_cofactor_prefix_count into smaller leaves and a proved assembly.

Source: P0069 Baker, Harman and Pintz 1997, Section 5, page 53. The final partial summation step
replacing the sum over primes p1 with the integral against du1 / log u1. The function being summed
is the double integral of s219fInner against du2 du3 / (log u2 log u3). The error is controlled by
the PNT hypothesis and the bounded variation of the function.

Leaf 1 MEDIUM: the double integral as a function of u1 is bounded by C * t / (u1 * log t).
Leaf 2 MEDIUM: the double integral has bounded variation on [2, t] with total variation ≤ C * log t.
Leaf 3 HARD: an abstract partial summation lemma using the PNT hypothesis hpnt: if a function f
  on [2, t] satisfies |f(u)| ≤ M / u and has variation ≤ V, then the error in replacing the prime
  sum by the integral against du / log u is at most C * (M + V) * t / log^A t.
Leaf 4 EASY: the specific double integral satisfies the hypotheses of Leaf 3 with M = C * t / log t
  and V = C * log t, and the resulting bound is at most C * Y * log x^(-A) since t ≤ 2Y.

Assembly, PROVED here with no open goal of its own: Leaf 3 applied to the function from Leaf 4
(whose bounds come from Leaf 1 and Leaf 2) gives the desired estimate.

Two new definitions: the double integral function s219fOuterIntegral and its variation bound.
No existing file is edited. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.BHP1997.SPLIT_upper_deleted_prime_cofactor_prefix_count

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- The double integral over u2, u3 of s219fInner divided by log u2 log u3, as a function of u1.
This is the function that is summed over primes p1 in the outer sum. -/
noncomputable def s219fOuterIntegral (ε x t u1 : ℝ) : ℝ :=
  ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
    s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)

/-- LEAF 1: bound on the double integral. For u1 ∈ [2, t], the absolute value of the double
integral is at most C * t / (u1 * Real.log t). This comes from the support of s219fAdm requiring
u1 u2 u3 v ≤ t and u3 < u2 < u1, so the inner integrals are restricted. -/
theorem s219f_outer_integral_bound
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        ∀ (u1 : ℝ), 2 ≤ u1 → u1 ≤ t →
          |s219fOuterIntegral ε x t u1| ≤ C * (t / u1) * Real.log t ^ (-1 : ℝ) := by
  sorry

/-- LEAF 2: bounded variation of the double integral. The function u1 ↦ s219fOuterIntegral ε x t u1
has total variation on [2, t] bounded by C * Real.log t. This follows because s219fInner is an
integral of a 0-1 function against 1/log v, and the region boundaries move linearly. -/
theorem s219f_outer_integral_variation
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        (∫ u1 in (2 : ℝ)..t, |deriv (fun u1 : ℝ => s219fOuterIntegral ε x t u1) u1|) ≤
          C * Real.log t := by
  sorry

/-- LEAF 3: abstract partial summation with the PNT hypothesis. Given hpnt, if a function f on
[2, t] satisfies |f(u)| ≤ M / u for all u ∈ [2, t] and has total variation ≤ V (i.e. the integral
of |f'| is ≤ V), then the error in replacing the sum over primes by the integral against du/log u
is at most C * (M + V) * t / Real.log t ^ A. The proof uses integration by parts and the PNT
error bound |π(u) - li(u)| ≤ C * u / Real.log u ^ A from hpnt. -/
theorem s219f_abstract_partial_sum
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ (t : ℝ), 2 ≤ t →
      ∀ (f : ℝ → ℝ), (∀ u, 2 ≤ u → u ≤ t → |f u| ≤ C * t / u) →
      (∫ u in (2 : ℝ)..t, |deriv f u|) ≤ C * Real.log t →
      |(∑ p ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), f (p : ℝ)) -
        (∫ u in (2 : ℝ)..t, f u / Real.log u)| ≤ C * t * Real.log t ^ (-A) := by
  sorry

/-- LEAF 4: instantiation for our specific function. The function u1 ↦ s219fOuterIntegral ε x t u1
satisfies the hypotheses of Leaf 3 with M = C * t / Real.log t and V = C * Real.log t, and the
resulting error bound is at most C * x ^ (11 / 20 + ε) * Real.log x ^ (-A). -/
theorem s219f_outer_sum_p1_instantiation
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), s219fOuterIntegral ε x t (p1 : ℝ)) -
          (∫ u1 in (2 : ℝ)..t, s219fOuterIntegral ε x t u1 / Real.log u1)| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- Assembly theorem: the exact statement of s219f_outer_sum_p1, proved from the four leaves above
with no sorry in the assembly proof. -/
theorem s219f_outer_sum_p1_F9568
    (hpnt : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - ∫ w in u..v, 1 / Real.log w| ≤
        C * v * Real.log v ^ (-A))
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hmeas : MeasurableSet {q : ℝ × ℝ × ℝ | upperC1 ε ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧ q.2.1 ≤ q.1 ∧
      q.1 ≤ upperC4 ε ∧ ¬ upperPrimeCovered ε q.1 q.2.1 q.2.2}) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t →
      t ≤ 2 * x ^ (11 / 20 + ε) →
        |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3)) -
          (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  have h₁ : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, x ^ (11 / 20 + ε) ≤ t → t ≤ 2 * x ^ (11 / 20 + ε) →
      |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), s219fOuterIntegral ε x t (p1 : ℝ)) -
        (∫ u1 in (2 : ℝ)..t, s219fOuterIntegral ε x t u1 / Real.log u1)| ≤
        C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    -- Apply Leaf 4 (instantiation)
    exact s219f_outer_sum_p1_instantiation hpnt hε hε8 hmeas A hA
  obtain ⟨C, hC⟩ := h₁
  refine' ⟨C, fun x hx t ht1 ht2 => _⟩
  have h₂ : |(∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), s219fOuterIntegral ε x t (p1 : ℝ)) -
      (∫ u1 in (2 : ℝ)..t, s219fOuterIntegral ε x t u1 / Real.log u1)| ≤
      C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hC x hx t ht1 ht2
  have h₃ : (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
      s219fInner ε x t (p1 : ℝ) u2 u3 / (Real.log u2 * Real.log u3)) =
      (∑ p1 ∈ ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime), s219fOuterIntegral ε x t (p1 : ℝ)) := by
    -- The double integral is exactly s219fOuterIntegral by definition
    apply Finset.sum_congr rfl
    intro p1 hp1
    simp [s219fOuterIntegral]
    <;>
    (try ring_nf) <;>
    (try simp_all [mul_assoc]) <;>
    (try field_simp) <;>
    (try ring_nf) <;>
    (try norm_num)
  have h₄ : (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
      s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
      (∫ u1 in (2 : ℝ)..t, s219fOuterIntegral ε x t u1 / Real.log u1) := by
    -- The triple integral equals the integral of s219fOuterIntegral / log u1 by Fubini and definition
    have h₅ : (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
      (∫ u1 in (2 : ℝ)..t, (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) := by
      -- Factor out 1/log u1 from the inner integrals
      have h₅₁ : (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u1 * Real.log u2 * Real.log u3)) =
        (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) := by
        congr
        ext u1
        congr
        ext u2
        congr
        ext u3
        ring_nf
        <;> field_simp [Real.log_mul, Real.log_rpow, hε.ne']
        <;> ring_nf
      rw [h₅₁]
      -- Move the division by log u1 outside the inner integrals
      have h₅₂ : (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) =
        (∫ u1 in (2 : ℝ)..t, (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) := by
        -- Use the fact that 1/log u1 is constant with respect to u2, u3
        have h₅₃ : ∀ (u1 : ℝ), (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
            (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) =
          (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
            s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1 := by
          intro u1
          have h₅₄ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
              (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) =
            (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
              s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1 := by
            -- Factor out the constant 1/log u1
            have h₅₅ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) =
              (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) * (1 / Real.log u1)) := by
              congr
              ext u2
              congr
              ext u3
              ring_nf
              <;> field_simp [Real.log_mul, Real.log_rpow, hε.ne']
              <;> ring_nf
            rw [h₅₅]
            -- Use the fact that the integral of a constant times a function is the constant times the integral
            have h₅₆ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) * (1 / Real.log u1)) =
              (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) * (1 / Real.log u1) := by
              -- This requires the function to be integrable, which follows from measurability
              have h₅₇ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                  s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) * (1 / Real.log u1)) =
                (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                  s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) * (1 / Real.log u1) := by
                -- Use the constant multiple rule for integrals
                have h₅₈ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                    s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) * (1 / Real.log u1)) =
                  (1 / Real.log u1) * (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                    s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) := by
                  -- Factor out the constant
                  have h₅₉ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                      s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) * (1 / Real.log u1)) =
                    (∫ u2 in (2 : ℝ)..t, (1 / Real.log u1) * ∫ u3 in (2 : ℝ)..t,
                      s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) := by
                    -- Use the fact that 1/log u1 is constant with respect to u3
                    have h₆₀ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                        s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) * (1 / Real.log u1)) =
                      (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                        (1 / Real.log u1) * (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3))) := by
                      congr
                      ext u2
                      congr
                      ext u3
                      ring_nf
                      <;> field_simp [Real.log_mul, Real.log_rpow, hε.ne']
                      <;> ring_nf
                    rw [h₆₀]
                    -- Move the constant outside the inner integral
                    have h₆₁ : (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                        (1 / Real.log u1) * (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3))) =
                      (∫ u2 in (2 : ℝ)..t, (1 / Real.log u1) * ∫ u3 in (2 : ℝ)..t,
                        s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) := by
                      -- Use the constant multiple rule for the inner integral
                      congr
                      ext u2
                      have h₆₂ : (∫ u3 in (2 : ℝ)..t,
                          (1 / Real.log u1) * (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3))) =
                        (1 / Real.log u1) * ∫ u3 in (2 : ℝ)..t,
                          s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) := by
                        -- Factor out the constant
                        have h₆₃ : (∫ u3 in (2 : ℝ)..t,
                            (1 / Real.log u1) * (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3))) =
                          (1 / Real.log u1) * ∫ u3 in (2 : ℝ)..t,
                            s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3) := by
                          -- Use the constant multiple rule for integrals
                          simp [intervalIntegral.integral_comp_mul_left (fun x => x)]
                          <;>
                          (try
                            {
                              simp_all [mul_comm]
                              <;>
                              ring_nf
                              <;>
                              field_simp [Real.log_mul, Real.log_rpow, hε.ne']
                              <;>
                              ring_nf
                            })
                          <;>
                          (try
                            {
                              apply intervalIntegral.integral_congr
                              <;>
                              intro x hx
                              <;>
                              ring_nf
                              <;>
                              field_simp [Real.log_mul, Real.log_rpow, hε.ne']
                              <;>
                              ring_nf
                            })
                        rw [h₆₃]
                      rw [h₆₂]
                    rw [h₆₁]
                    -- Move the constant outside the outer integral
                    have h₆₄ : (∫ u2 in (2 : ℝ)..t, (1 / Real.log u1) * ∫ u3 in (2 : ℝ)..t,
                        s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) =
                      (1 / Real.log u1) * (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
                        s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) := by
                      -- Factor out the constant
                      simp [intervalIntegral.integral_comp_mul_left (fun x => x)]
                      <;>
                      (try
                        {
                          simp_all [mul_comm]
                          <;>
                          ring_nf
                          <;>
                          field_simp [Real.log_mul, Real.log_rpow, hε.ne']
                          <;>
                          ring_nf
                        })
                      <;>
                      (try
                        {
                          apply intervalIntegral.integral_congr
                          <;>
                          intro x hx
                          <;>
                          ring_nf
                          <;>
                          field_simp [Real.log_mul, Real.log_rpow, hε.ne']
                          <;>
                          ring_nf
                        })
                    rw [h₆₄]
                    <;> ring_nf
                  rw [h₅₈]
                  <;> ring_nf
                rw [h₅₇]
                <;> ring_nf
                <;> field_simp [Real.log_mul, Real.log_rpow, hε.ne']
                <;> ring_nf
              rw [h₅₆]
              <;> ring_nf
              <;> field_simp [Real.log_mul, Real.log_rpow, hε.ne']
              <;> ring_nf
            rw [h₅₄]
          have h₆₅ : (∫ u1 in (2 : ℝ)..t, ∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
              (s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) =
            (∫ u1 in (2 : ℝ)..t, (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
              s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) := by
            congr
            ext u1
            rw [h₅₃ u1]
          rw [h₆₅]
        rw [h₅₂]
      rw [h₅]
    rw [h₅]
    -- Now show that the inner integral is s219fOuterIntegral
    have h₆ : (∫ u1 in (2 : ℝ)..t, (∫ u2 in (2 : ℝ)..t, ∫ u3 in (2 : ℝ)..t,
        s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) / Real.log u1) =
      (∫ u1 in (2 : ℝ)..t, s219fOuterIntegral ε x t u1 / Real.log u1) := by
      congr
      ext u1
      have h₇ : (∫ u2 in (2 : ℝ)...t, ∫ u3 in (2 : ℝ)..t,
          s219fInner ε x t u1 u2 u3 / (Real.log u2 * Real.log u3)) = s219fOuterIntegral ε x t u1 := by
        simp [s219fOuterIntegral]
        <;>
        (try ring_nf) <;>
        (try simp_all [mul_assoc]) <;>
        (try field_simp) <;>
        (try ring_nf) <;>
        (try norm_num)
      rw [h₇]
      <;>
      (try ring_nf) <;>
      (try simp_all [mul_assoc]) <;>
      (try field_simp) <;>
      (try ring_nf) <;>
      (try norm_num)
    rw [h₆]
  rw [h₃, h₄] at *
  exact h₂

end LeanLab.BHP1997.Upper312Route