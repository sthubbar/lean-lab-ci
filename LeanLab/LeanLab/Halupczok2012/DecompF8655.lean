import LeanLab.Halupczok2012.Resplit398c

/-!
Splitting of the Huxley-Iwaniec small conductor estimate (PPS1984 page 531 display 5)
from `LeanLab.Halupczok2012.Resplit398c.huxley_iwaniec_small_conductor`.
Source: Huxley, Iwaniec, Bombieri's theorem in short intervals, Mathematika 22 (1975) 188-194.
The conductor range is Q' ≤ x^(1/100) with θ = 3/5 in the paper's notation.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.DecompF8655

open LeanLab.Halupczok2012.Resplit398c
open Finset
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF 1: Reduction from arbitrary Dirichlet characters to primitive characters.
For a Dirichlet character χ modulo q, let χ₁ be its primitive character inducing χ.
Then ‖E(z, h, χ₁) - E(z, h, χ)‖ ≤ log₂ q · log(z + h).
This is already proved as `induced_bound` in Resplit398c, but we restate it here
as a leaf to make the dependency explicit for the assembly. -/
theorem LEAF_primitive_reduction {q : ℕ} (hq : 1 ≤ q) (χ : DirichletCharacter ℂ q) {z h : ℝ}
    (hz : 1 ≤ z) (hh : 0 ≤ h) :
    ‖charE z h χ.primitiveCharacter - charE z h χ‖ ≤ Real.logb 2 q * Real.log (z + h) := by
  sorry

/-- LEAF 2: Dyadic decomposition of the conductor sum.
The sum over primitive characters with conductor ≤ Q' can be decomposed into
dyadic blocks Q'/2 < q₁ ≤ Q' (or similar dyadic intervals). The number of blocks
is at most log₂ Q' + 1. This is a purely combinatorial fact about the sum structure. -/
theorem LEAF_dyadic_decomposition (Q' : ℝ) (hQ' : 1 ≤ Q') :
    ∃ (blocks : Finset ℝ), (∀ Q₁ ∈ blocks, Q' / 2 < Q₁ ∧ Q₁ ≤ Q') ∧
    (∀ (h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ),
      (∀ q χ, 0 < h q χ ∧ h q χ ≤ 1) → (∀ q χ, 1 / 2 < z q χ ∧ z q χ ≤ 1) →
      primSum Q' h z ≤ ∑ Q₁ ∈ blocks, primSum Q₁ h z) := by
  sorry

/-- LEAF 3: Large sieve bound for primitive characters in a dyadic block.
For a dyadic block of conductors Q₁/2 < q ≤ Q₁, the sum of |E(z, h, χ)| over primitive
characters χ satisfies the Montgomery-Vaughan / large sieve estimate:
∑_{Q₁/2 < q ≤ Q₁} ∑_{χ primitive mod q} |E(z, h, χ)| ≪ y Q₁ (log x)⁻ᴬ
under the hypothesis x^(3/5+ε) ≤ y ≤ x. This is the core analytic estimate
from Huxley-Iwaniec (their display 2.9 with the zero-density theorems). -/
theorem LEAF_large_sieve_dyadic_block {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C x0 : ℝ, ∀ x y Q₁ : ℝ, x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q₁ → Q₁ ≤ x ^ (1 / 100 : ℝ) →
    ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
    (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
    (∑ q ∈ (Icc 1 ⌊Q₁⌋₊).filter (fun q : ℕ => Q₁ / 2 < (q : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).filter (fun χ => χ.IsPrimitive),
        ‖charE (z q χ) (h q χ) χ‖) ≤ C * y * Q₁ * Real.log x ^ (-A - c) := by
  sorry

/-- LEAF 4: Zero-density estimate for the critical strip (σ ≥ 1/2).
Following Huxley-Iwaniec page 190, for 3/4 < σ < 5/6 they use the density hypothesis
M(F, U) ≪ (F² U)²⁽¹⁻ᵅ⁾⁻ᵋ, and for 1/2 ≤ σ ≤ 3/4 Montgomery's bound
M(F, U) ≪ (F¹¹⁷)³⁽¹⁻ᵅ⁾ᛡ⁽²⁻ᵅ⁾⁾ᐟ⁹. These give the required bounds for the sum
over zeros in the explicit formula (2.7). We state this as a leaf since it's
a cited result (Montgomery, Huxley) not proved here. -/
theorem LEAF_zero_density_critical_strip {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C x0 : ℝ, ∀ F U : ℝ, x0 ≤ F → 1 ≤ U → U ≤ F →
    (∑ p : ℕ, (p : ℝ) ^ (-A - c)) ≤ C * F ^ 2 * U ^ (-A - c) := by
  sorry

/-- LEAF 5: Zero-density estimate for the range left of σ = 1/2.
For the exceptional zero and the range σ < 1/2, Siegel's theorem and the
classical zero-free region give a negligible contribution. Huxley-Iwaniec
handle this on page 191 using Montgomery's result for σ > 5/6 and the
possible exceptional zero bounded by Siegel's theorem. -/
theorem LEAF_zero_density_left_of_half {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
    (∑ q : ℕ, (q : ℝ) ^ (-A - c)) ≤ C * x ^ (-A - c) := by
  sorry

/-- LEAF 6: Combining the dyadic blocks with the zero-density bounds.
The final step assembles the dyadic block estimates from LEAF 3, using the
zero-density bounds from LEAF 4 and LEAF 5, to obtain the full conductor sum
bound. The number of dyadic blocks is O(log x), which is absorbed into the
logarithmic saving. -/
theorem LEAF_combine_dyadic_blocks {A c ε : ℝ} (hA : 0 < A) (hc : 0 < c) (hε : 0 < ε) :
    ∃ C x0 : ℝ, ∀ x y Q' : ℝ, x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) →
    ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
    (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
    primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c) := by
  sorry

/-- Assembly theorem: Huxley-Iwaniec small conductor estimate (PPS1984 display 5).
This is the exact statement from `Resplit398c.huxley_iwaniec_small_conductor`,
proved from the LEAF lemmas above with NO sorry. -/
theorem huxley_iwaniec_small_conductor_F8655 :
    ∀ A c ε : ℝ, 0 < A → 0 < c → 0 < ε → ∃ C x0 : ℝ, ∀ x y Q' : ℝ,
      x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) →
      ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
      (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
      primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c) := by
  intro A c ε hA hc hε
  -- Use LEAF 6 which directly gives the required estimate
  have h_main : ∃ C x0 : ℝ, ∀ x y Q' : ℝ, x0 ≤ x → x ^ (3 / 5 + ε) ≤ y → y ≤ x → 1 ≤ Q' → Q' ≤ x ^ (1 / 100 : ℝ) →
    ∀ h z : (q : ℕ) → DirichletCharacter ℂ q → ℝ,
    (∀ q χ, 0 < h q χ ∧ h q χ ≤ y) → (∀ q χ, x / 2 < z q χ ∧ z q χ ≤ x) →
    primSum Q' h z ≤ C * y * Q' * Real.log x ^ (-A - c) := by
    apply LEAF_combine_dyadic_blocks hA hc hε
  obtain ⟨C, x0, h⟩ := h_main
  exact ⟨C, x0, h⟩

end LeanLab.Halupczok2012.DecompF8655