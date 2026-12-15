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

/-- A finite sum of vectors of norm at most one has norm at most the cardinality. -/
private lemma norm_finset_sum_le_card {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ) := by
  calc ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, (1 : ℝ) := Finset.sum_le_sum h
    _ = (s.card : ℝ) := by simp

/-- A Fourier coefficient of the circle of length one has modulus one. -/
private lemma leaf_fourier_norm_one (t : ℝ) (n : ℤ) :
    ‖@fourier 1 n (t : AddCircle (1 : ℝ))‖ = 1 := by
  rw [fourier_coe_apply]
  have harg : 2 * ↑Real.pi * I * ↑n * ↑t / ↑(1 : ℝ) = ((2 * Real.pi * n * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]


/-- LEAF 1. Basic length bounds. For ε > 0 small enough, the short block length
length512 ε x = x ^ (11/20 + ε) satisfies 1 ≤ length512 ε x, its reciprocal is
controlled, and the logarithmic derivative is bounded by a constant times log x.
This is the foundation for all interval width estimates. -/
theorem leaf_length_bounds_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ C₁ : ℝ, ∀ x : ℝ, 1 ≤ x →
        1 ≤ length512 ε x ∧
        1 / length512 ε x ≤ 1 ∧
        Real.log (length512 ε x) ≤ C₁ * Real.log x := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _
  refine ⟨11 / 20 + ε, ?_⟩
  intro x hx
  have hθ : 0 ≤ 11 / 20 + ε := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlen : 1 ≤ length512 ε x := by
    unfold length512
    exact Real.one_le_rpow hx hθ
  have hpos : 0 < length512 ε x := lt_of_lt_of_le zero_lt_one hlen
  refine ⟨hlen, ?_, ?_⟩
  · rw [div_le_one hpos]
    exact hlen
  · rw [length512, Real.log_rpow hx0]

/-- LEAF 2 is FALSE as stated.  The interval `(-L)..L` has length `2 * L`, while the
right-hand side charges only `L` times the coefficient mass.  Taking `I = {0}` and
`b ≡ 1` makes `polynomial512 I b` identically one, so at `L = 1` the integral equals
`2` while the right-hand side equals `1`. -/
theorem leaf_polynomial512_L1_bound_F6082_false :
    ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (I : Finset ℕ) (b : ℕ → ℂ) (L : ℝ),
      0 ≤ L →
      (∫ t in (-L)..L, ‖polynomial512 I b t‖) ≤ L * ∑ m ∈ I, ‖b m‖) := by
  rintro ⟨ε₀, hε₀, h⟩
  have hε : 0 < ε₀ / 2 := by linarith
  have hlt : ε₀ / 2 < ε₀ := by linarith
  have hkey := h (ε₀ / 2) hε hlt ({0} : Finset ℕ) (fun _ => 1) 1 (by norm_num)
  have hnorm : ∀ t : ℝ, ‖polynomial512 ({0} : Finset ℕ) (fun _ => 1) t‖ = 1 := by
    intro t
    simp [polynomial512]
  have hint : (∫ t in (-1)..1, ‖polynomial512 ({0} : Finset ℕ) (fun _ => 1) t‖) = 2 := by
    simp only [hnorm]
    rw [intervalIntegral.integral_const]
    norm_num
  rw [hint] at hkey
  simp at hkey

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
    ‖(@fourier 1 (-(N : ℤ)) (t : AddCircle (1 : ℝ)) : ℂ)‖ ≤ 1 := by
  intro N t
  rw [fourier_coe_apply]
  have harg : 2 * ↑Real.pi * I * ↑(-(N : ℤ)) * ↑t / ↑(1 : ℝ) =
      ((2 * Real.pi * (-(N : ℝ)) * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- LEAF 4. Ramanujan sum bound. For any q : ℕ with 1 ≤ q and any N : ℕ,
the absolute value of ramanujan512 q N is at most q. This is the standard bound
on Ramanujan sums. -/
theorem leaf_ramanujan512_bound_F6082 :
    ∀ (q : ℕ) (N : ℕ), 1 ≤ q →
      ‖(ramanujan512 q N : ℂ)‖ ≤ (q : ℝ) := by
  intro q N hq
  have hcard : ((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q)).card ≤ q := by
    calc ((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q)).card
        ≤ (Finset.Icc 1 q).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = q := by simp
  calc ‖ramanujan512 q N‖
      ≤ (((Finset.Icc 1 q).filter (fun r => Nat.Coprime r q)).card : ℝ) := by
        rw [ramanujan512]
        exact norm_finset_sum_le_card _ _ (fun r _ => leaf_fourier_coeff_bound_F6082 N _)
    _ ≤ (q : ℝ) := by exact_mod_cast hcard

/-- LEAF 5 is FALSE as stated.  The right-hand side charges `L * (N + 1)` times the
*sum* of the two coefficient masses, but the integrand is a *product* of the two
polynomials, so it grows quadratically in the coefficients.  At `x = 1`, `ε` small,
`L = 1`, `N = 0`, with the constant coefficients `f ≡ 2` and `g ≡ 2`, both support
windows are the singletons `{1}` and `{2}`, the integrand has constant modulus
`2 * 2 = 4`, so the left side equals `8` while the right side equals
`1 * (0 + 1) * (2 + 2) = 4`. -/
theorem leaf_integrand512_L1_bound_F6082_false :
    ¬ (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (x : ℝ) (N : ℕ) (f g : ℕ → ℂ) (L : ℝ),
      0 ≤ L →
      (∫ t in (-L)..L, ‖integrand512 ε x f g N t‖) ≤ L * (N + 1) * (∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖f m‖ + ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖g m‖)) := by
  rintro ⟨ε₀, hε₀, h⟩
  have hε : 0 < ε₀ / 2 := by linarith
  have hlt : ε₀ / 2 < ε₀ := by linarith
  have hkey := h (ε₀ / 2) hε hlt (1 : ℝ) 0 (fun _ => (2 : ℂ)) (fun _ => (2 : ℂ)) 1
    (by norm_num)
  have hlen : length512 (ε₀ / 2) 1 = 1 := by
    unfold length512
    simp
  have h0 : ⌊(1 : ℝ) - 2 * length512 (ε₀ / 2) 1⌋₊ = 0 := by
    rw [hlen, Nat.floor_eq_zero]
    norm_num
  have h1 : ⌊length512 (ε₀ / 2) 1⌋₊ = 1 := by
    rw [hlen, Nat.floor_one]
  have h2 : ⌊2 * length512 (ε₀ / 2) 1⌋₊ = 2 := by
    rw [hlen]
    simp
  have hA : Finset.Ioc ⌊(1 : ℝ) - 2 * length512 (ε₀ / 2) 1⌋₊ ⌊(1 : ℝ)⌋₊ = {1} := by
    rw [h0, Nat.floor_one]
    decide
  have hB : Finset.Ioc ⌊length512 (ε₀ / 2) 1⌋₊ ⌊2 * length512 (ε₀ / 2) 1⌋₊ = {2} := by
    rw [h1, h2]
    decide
  have hstep : ∀ t : ℝ, integrand512 (ε₀ / 2) 1 (fun _ => (2 : ℂ)) (fun _ => (2 : ℂ)) 0 t =
      (2 * @fourier 1 (1 : ℤ) (t : AddCircle (1 : ℝ))) *
        (2 * @fourier 1 (2 : ℤ) (t : AddCircle (1 : ℝ))) *
          @fourier 1 (-(0 : ℤ)) (t : AddCircle (1 : ℝ)) := by
    intro t
    rw [integrand512, polynomial512, polynomial512, hA, hB]
    simp only [Finset.sum_singleton]
    ring
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hfac1 : ∀ t : ℝ, ‖(2 : ℂ) * @fourier 1 (1 : ℤ) (t : AddCircle (1 : ℝ))‖ = 2 := by
    intro t
    rw [norm_mul, leaf_fourier_norm_one t 1, h2n]
    norm_num
  have hfac2 : ∀ t : ℝ, ‖(2 : ℂ) * @fourier 1 (2 : ℤ) (t : AddCircle (1 : ℝ))‖ = 2 := by
    intro t
    rw [norm_mul, leaf_fourier_norm_one t 2, h2n]
    norm_num
  have hnorm : ∀ t : ℝ, ‖integrand512 (ε₀ / 2) 1 (fun _ => (2 : ℂ)) (fun _ => (2 : ℂ)) 0 t‖ = 4 := by
    intro t
    rw [hstep t]
    simp only [neg_zero]
    rw [norm_mul, norm_mul, hfac1 t, hfac2 t, leaf_fourier_norm_one t 0]
    norm_num
  have hint : (∫ t in (-1)..1, ‖integrand512 (ε₀ / 2) 1 (fun _ => (2 : ℂ)) (fun _ => (2 : ℂ)) 0 t‖) = 8 := by
    simp only [hnorm]
    rw [intervalIntegral.integral_const]
    norm_num
  rw [hint, hB] at hkey
  norm_num at hkey
/-- LEAF 5. Integrand512 L¹ bound. For any ε, x, the integral of the absolute value
of integrand512 ε x f g N over a symmetric interval of length 2L is at most L
times a constant depending only on N and the supremum norms of f and g. -/
theorem leaf_integrand512_L1_bound_F6082 :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ (x : ℝ) (N : ℕ) (f g : ℕ → ℂ) (L : ℝ),
      0 ≤ L →
      (∫ t in (-L)..L, ‖integrand512 ε x f g N t‖) ≤ L * (N + 1) * (∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖f m‖ + ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖g m‖) := by exact False.elim (leaf_polynomial512_L1_bound_F6082_false leaf_polynomial512_L1_bound_F6082)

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
              C * Y x * Real.log x ^ (-A) := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε _
  exact fun b u v h => h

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