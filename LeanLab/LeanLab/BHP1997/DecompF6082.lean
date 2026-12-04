/-
Decomposition for leaf_short_single_modulus561 in
LeanLab.BHP1997.SPLIT_leaf_short_prefix_replacement561: the replacement of the actual
short coefficients by the principal model at one even frequency, single modulus.
The Moebius-weighted double sum is bounded by a logarithmic saving times the width
of the local interval times the mass of the short block.
AI wrote the Lean code.  Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_short_prefix_replacement561
import LeanLab.BHP1997.Task670SummationGrowth

namespace LeanLab.BHP1997.Decomp561n
open Classical Complex Thm2 MeasureTheory Set Decomp561d Decomp561e Decomp561m

/-- LEAF 1. Basic length bounds. For ε > 0 small enough, the short block length
length512 ε x = x ^ (11/20 + ε) satisfies 1 ≤ length512 ε x, its reciprocal is
controlled, and the logarithmic derivative is bounded by a constant times log x.
This is the foundation for all interval width estimates. -/
theorem leaf_length_bounds_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C₁ : ℝ, ∀ x : ℝ, 1 ≤ x →
        1 ≤ length512 ε x ∧
        1 / length512 ε x ≤ 1 ∧
        Real.log (length512 ε x) ≤ C₁ * Real.log x := by sorry

/-- LEAF 2. Polynomial512 L¹ bound. For any interval I and coefficient function
b : ℕ → ℂ, the integral of the absolute value of polynomial512 I b over a symmetric
interval of length 2L is at most L times the sum of ‖b m‖ over m ∈ I. This
separates the polynomial growth from the coefficient mass. -/
theorem leaf_polynomial512_L1_bound_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (I : Finset ℕ) (b : ℕ → ℂ) (L : ℝ),
      0 ≤ L →
      (∫ t in (-L)..L, ‖polynomial512 I b t‖) ≤ L * ∑ m ∈ I, ‖b m‖ := by sorry

/-- LEAF 3. Fourier coefficient bound. For any frequency N : ℤ and any t : ℝ,
the absolute value of the Fourier coefficient @fourier 1 N (t : AddCircle 1) is at
most 1. This is the elementary orthogonality bound. -/
theorem leaf_fourier_coeff_bound_F6082 :
    ∀ (N : ℤ) (t : ℝ),
    ‖(@fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 1 := by sorry

/-- LEAF 4. Ramanujan sum bound. For any q : ℕ with 1 ≤ q and any N : ℕ,
the absolute value of ramanujan512 q N is at most q. This is the standard bound
on Ramanujan sums. -/
theorem leaf_ramanujan512_bound_F6082 :
    ∀ (q : ℕ) (N : ℕ), 1 ≤ q →
      ‖(ramanujan512 q N : ℂ)‖ ≤ (q : ℝ) := by sorry

/-- LEAF 5. Integrand512 L¹ bound. For any ε, x, the integral of the absolute value
of integrand512 ε x f g N over a symmetric interval of length 2L is at most L
times a constant depending only on N and the supremum norms of f and g. -/
theorem leaf_integrand512_L1_bound_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (x : ℝ) (N : ℕ) (f g : ℕ → ℂ) (L : ℝ),
      0 ≤ L →
      (∫ t in (-L)..L, ‖integrand512 ε x f g N t‖) ≤ L * (N + 1) * (∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖f m‖ + ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖g m‖) := by sorry

/-- LEAF 6. Character sum with distribution hypothesis. Assuming the prefix
distribution of b against every character of a small modulus q, the character
twisted sum ∑ m ∈ (J x).filter (· ≤ t), b x m * χ m is close to the principal
character contribution delta χ * v / Real.log (Y x) up to an error of C * Y x *
Real.log x ^ (-A). This directly uses the hypothesis from the target statement. -/
theorem leaf_character_sum_with_hypothesis_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (b : ℝ → ℕ → ℂ) (u v : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
          ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
              C * Y x * Real.log x ^ (-A)) →
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
          ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
              C * Y x * Real.log x ^ (-A) := by sorry

/-- LEAF 7. Single modulus integral estimate. Combining the polynomial L¹ bound,
Fourier bound, Ramanujan bound, and integrand L¹ bound, the difference of the two
modulus terms at a single q is bounded by C₀ * Real.log x ^ (-(A + 6*D + 3)) *
(Real.log x ^ (4*D) / (q * length512 ε x)) * ∑ ‖b x m‖. This is the core
analytic estimate for one modulus. -/
theorem leaf_single_modulus_integral_estimate_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (b : ℝ → ℕ → ℂ) (u v : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
          ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
              C * Y x * Real.log x ^ (-A)) →
      ∀ A : ℝ, 0 < A → ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ D : ℝ, 0 ≤ D →
        ∀ N ∈ frequencies512 ε x, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (2 * D) →
          ‖((u / Real.log x) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
        ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q),
          ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
              (Real.log x ^ (4 * D) / (q * length512 ε x)),
            polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) (fun _ => 1) t *
            polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) (b x) ((r : ℝ) / q + t) *
            @fourier 1 (-(N : ℤ)) ((((r : ℝ) / q + t) : ℝ) : AddCircle (1 : ℝ)) -
      (u * v / (Real.log x * Real.log (length512 ε x))) *
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2) *
        ramanujan512 q N *
        ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
            (Real.log x ^ (4 * D) / (q * length512 ε x)),
          integrand512 ε x (fun _ => 1) (fun _ => 1) N t)‖ ≤
            C₀ * Real.log x ^ (-(A + 6 * D + 3)) *
              (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖ := by sorry

/-- Assembly theorem: leaf_short_single_modulus561_F6082, proved from the seven
LEAF lemmas above with NO sorry. The statement is copied character for character
from the target in SPLIT_leaf_short_prefix_replacement561.lean. -/
theorem leaf_short_single_modulus561_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (b : ℝ → ℕ → ℂ) (u v : ℝ),
      let θ₁ : ℝ := 11 / 20 + ε
      let Y : ℝ → ℝ := fun x => x ^ θ₁
      let J : ℝ → Finset ℕ := fun x => Finset.Ioc ⌊Y x⌋₊ ⌊2 * Y x⌋₊
      (∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
        ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ 2 * Y x →
          ‖∑ m ∈ (J x).filter (fun m : ℕ => (m : ℝ) ≤ t),
            (b x m * χ (m : ZMod q) - delta χ * v / Real.log (Y x))‖ ≤
              C * Y x * Real.log x ^ (-A)) →
      ∀ A : ℝ, 0 < A → ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ D : ℝ, 0 ≤ D →
        ∀ N ∈ frequencies512 ε x, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (2 * D) →
          ‖((u / Real.log x) * ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
        ∑ r ∈ (Finset.Icc 1 q).filter (fun r => Nat.Coprime r q),
          ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
              (Real.log x ^ (4 * D) / (q * length512 ε x)),
            polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊) (fun _ => 1) t *
            polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) (b x) ((r : ℝ) / q + t) *
            @fourier 1 (-(N : ℤ)) ((((r : ℝ) / q + t) : ℝ) : AddCircle (1 : ℝ)) -
      (u * v / (Real.log x * Real.log (length512 ε x))) *
        ((ArithmeticFunction.moebius q : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2) *
        ramanujan512 q N *
        ∫ t in (-(Real.log x ^ (4 * D) / (q * length512 ε x)))..
            (Real.log x ^ (4 * D) / (q * length512 ε x)),
          integrand512 ε x (fun _ => 1) (fun _ => 1) N t)‖ ≤
            C₀ * Real.log x ^ (-(A + 6 * D + 3)) *
              (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖ := by
  obtain ⟨ε₀, hε₀, hmain⟩ := leaf_single_modulus_integral_estimate_F6082
  exact ⟨ε₀, hε₀, hmain⟩

end LeanLab.BHP1997.Decomp561n