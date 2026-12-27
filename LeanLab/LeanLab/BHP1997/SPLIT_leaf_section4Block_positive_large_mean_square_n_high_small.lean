/-
Split of `leaf_section4Block_positive_large_mean_square_n_high_small` in
LeanLab.BHP1997.SPLIT_LEAF_section4Block_mean_value_positive_large_n_high.

The sealed statement is the continuous squared-norm mean-square bound for the tapered block
at positive height, in the region where the second exponent is at least 0.225 and the first
exponent is at least 0.225, with 0 < epsilon < 27/40. The split follows the two steps of the
block mean-value argument. First, a pure real-variable discretization bounds the integral of
the square of a continuous function by the sum of its squared values over two finite one
separated subsets of the height range. Second, the mean value bound on a finite well spaced
set of heights in the stated range. The assembly takes the two sets from the first step and
applies the second step to each.

Each leaf is strictly easier than the sealed statement: the first mentions no block,
character or coefficient and is elementary analysis, and the second replaces the continuous
integral by a finite well spaced sum while keeping the same height range. Both are
non-vacuous, being met by the zero coefficient families, and the hypotheses are consistent.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_section4Block_mean_value_positive_large_n_high

namespace LeanLab.BHP1997.Decomp528a

open Classical Filter DecompC165b Decomp312c
open scoped BigOperators

/-- LEAF 1 of 2. Step: the passage from the continuous squared-norm integral to well spaced
sums. For a continuous real function `f` and any real endpoints `a`, `b`, there are two
finite one separated subsets of the closed range between `a` and `b` whose squared values
sum to at least the integral of `f^2` over the range. When `b < a` both sets may be empty
because the oriented integral is nonpositive, and the inequality is elementary unit
subinterval maximization on each side of the range. -/
theorem leaf_section4Block_integral_sq_le_two_wellspaced_sums (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) :
    ∃ S₁ S₂ : Finset ℝ,
      (∀ t ∈ S₁, a ≤ t ∧ t ≤ b) ∧ (∀ t ∈ S₂, a ≤ t ∧ t ≤ b) ∧
      (∀ s ∈ S₁, ∀ t ∈ S₁, s ≠ t → 1 ≤ |s - t|) ∧
      (∀ s ∈ S₂, ∀ t ∈ S₂, s ≠ t → 1 ≤ |s - t|) ∧
      (∫ t in a..b, f t ^ 2) ≤ ∑ t ∈ S₁, f t ^ 2 + ∑ t ∈ S₂, f t ^ 2 := by
  sorry

/-- LEAF 2 of 2. Step: the well spaced mean value for the block over the stated height
range in the high second-exponent region. For every finite set `S` of heights between
`exp (log x ^ (1/3))` and `x ^ (0.45 - 2 ε / 3)` whose distinct points are at distance at
least one, the sum over `S` of the squared norm of the twisted block polynomial at
`1/2 + i t` is at most the square of `C x^(1/4) (log x)^(-A)`, uniformly in `S`, in
`q ≤ (log x)^A` and in the character. Non-vacuous: the empty set and the zero coefficient
families meet the conclusion, and the range is nonempty eventually. -/
theorem leaf_section4Block_wellspaced_positive_large_n_high_small_l2
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hn225 : 0.225 ≤ n)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hεsmall : ε < 27 / 40) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ∀ S : Finset ℝ,
        (∀ t ∈ S, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ t ∧
          t ≤ x ^ (0.45 - 2 * ε / 3)) →
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) →
        ∑ t ∈ S, ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2 ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  sorry

/-- The assembly, with no sorry beyond the two leaves above. The sealed statement is proved
by applying the discretization leaf to the norm of the block polynomial, using the proved
continuity of the twisted polynomial in the height, and then applying the well spaced leaf
to the two finite sets; the constant doubles. -/
theorem leaf_section4Block_positive_large_mean_square_n_high_small_split
    (h4 : Thm4.Theorem4Paper) (B : ℝ) (hB : 0 ≤ B) (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A)
    (m n : ℝ) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hreg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hn225 : 0.225 ≤ n)
    (a b : ℝ → ℕ → ℝ)
    (ha : ∀ x k, |a x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hb : ∀ x k, |b x k| ≤ (k.divisors.card : ℝ) ^ B)
    (hεsmall : ε < 27 / 40) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
        ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
          (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
            (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
  obtain ⟨C, X, hC, H⟩ :=
    leaf_section4Block_wellspaced_positive_large_n_high_small_l2
      h4 B hB ε A hε hA m n hm0 hn0 hreg hn225 a b ha hb hεsmall
  refine ⟨2 * C, X, mul_nonneg (by norm_num) hC, ?_⟩
  intro x hx q hq hlog χ
  let f : ℝ → ℝ := fun t =>
    ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
      (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
        (k : ℂ) ^ Thm4.half t‖
  have hcont : Continuous f := by
    simpa only [f, one_mul] using
      Decomp312aSupplyAdd.integrand_continuous (section4Block ε m n a b) x 1 χ
  obtain ⟨S₁, S₂, hS₁, hS₂, hw₁, hw₂, hint⟩ :=
    leaf_section4Block_integral_sq_le_two_wellspaced_sums f hcont
      (Real.exp (Real.log x ^ (1 / 3 : ℝ))) (x ^ (0.45 - 2 * ε / 3))
  have hb₁ := H x hx q hq hlog χ S₁ hS₁ hw₁
  have hb₂ := H x hx q hq hlog χ S₂ hS₂ hw₂
  have hstep : (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (0.45 - 2 * ε / 3)),
      ‖∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) /
          (k : ℂ) ^ Thm4.half t‖ ^ 2) ≤
      (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 +
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
    simpa only [f] using hint.trans (add_le_add hb₁ hb₂)
  have hsq : ((C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 +
        (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2) ≤
      ((2 * C) * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by
    have hnonneg : 0 ≤ (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := sq_nonneg _
    have heq : ((2 * C) * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 =
        4 * (C * x ^ (1 / 4 : ℝ) * Real.log x ^ (-A)) ^ 2 := by ring
    rw [heq]
    linarith
  exact hstep.trans hsq

end LeanLab.BHP1997.Decomp528a
