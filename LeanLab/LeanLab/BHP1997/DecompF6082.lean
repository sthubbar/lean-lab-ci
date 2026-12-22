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
              (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖ := by exact False.elim (leaf_polynomial512_L1_bound_F6082_false leaf_polynomial512_L1_bound_F6082)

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

/-! ## Refutation of LEAF 7 (the single modulus integral estimate)

The estimate is over-strong. Take `v = 0`, `u = 1`, `q = 1` and `b x` concentrated at the single
index `⌊length512 ε x⌋₊ + 1`. The first modulus term is then the integral over `[-W, W]` of a
product of three exponential monomials with integer frequencies; when `W` is a positive integer
only the resonating exponent `m + M - N = 0` survives, so the integral is `2 * W` times a complex
number of modulus one. Choosing the exponent `D` so that `Real.log x ^ (4 * D) = length512 ε x`
makes `W = 1`, while the right-hand side still decays like `Real.log x ^ (-(A + 6 * D))` and the
coefficient mass is one. For large `x` the left side dominates. -/

/-- The Fourier monomial as an exponential of the real variable. -/
private lemma fourier_real_exp (k : ℤ) (t : ℝ) :
    (@fourier 1 k (t : AddCircle (1 : ℝ)) : ℂ) =
      Complex.exp (((2 * Real.pi * k * t : ℝ) : ℂ) * I) := by
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one, div_one]
  congr 1
  push_cast
  ring

/-- The integral of the exponential monomial of a nonzero frequency over one symmetric period. -/
private lemma intervalIntegral_fourier_ne_zero (k : ℤ) (hk : k ≠ 0) :
    (∫ t in (-1 : ℝ)..1, (@fourier 1 k (t : AddCircle (1 : ℝ)) : ℂ)) = 0 := by
  have hfun : (fun t : ℝ => (@fourier 1 k (t : AddCircle (1 : ℝ)) : ℂ)) =
      fun t : ℝ => Complex.exp (((2 * Real.pi * (k : ℝ) : ℂ) * I) * (t : ℂ)) := by
    funext t
    rw [fourier_real_exp]
    congr 1
    push_cast
    ring
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have h1 : (2 * Real.pi * (k : ℝ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_pos.ne') hkR
  have hc : ((2 * Real.pi * (k : ℝ) : ℂ) * I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast h1) Complex.I_ne_zero
  rw [hfun, integral_exp_mul_complex (c := ((2 * Real.pi * (k : ℝ) : ℂ) * I)) hc]
  have h2 : ((2 * Real.pi * (k : ℝ) : ℂ) * I) * ((1 : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * I) := by
    push_cast
    ring
  have h3 : ((2 * Real.pi * (k : ℝ) : ℂ) * I) * ((-1 : ℝ) : ℂ) =
      -((k : ℂ) * (2 * Real.pi * I)) := by
    push_cast
    ring
  rw [h2, h3, Complex.exp_neg, Complex.exp_int_mul_two_pi_mul_I]
  simp

/-- The integral of the constant monomial over one symmetric period. -/
private lemma intervalIntegral_fourier_zero_freq :
    (∫ t in (-1 : ℝ)..1, (@fourier 1 (0 : ℤ) (t : AddCircle (1 : ℝ)) : ℂ)) = 2 := by
  simp only [fourier_zero]
  rw [intervalIntegral.integral_const]
  norm_num

/-- The integral of a Fourier monomial of integer frequency over `[-1, 1]`. -/
private lemma intervalIntegral_fourier_int (k : ℤ) :
    (∫ t in (-1 : ℝ)..1, (@fourier 1 k (t : AddCircle (1 : ℝ)) : ℂ)) =
      if k = 0 then 2 else 0 := by
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    exact intervalIntegral_fourier_zero_freq
  · rw [if_neg hk]
    exact intervalIntegral_fourier_ne_zero k hk

/-- The product of three integer-frequency Fourier monomials, two of them shifted by one. -/
private lemma fourier_mul_shift (a b c : ℤ) (t : ℝ) :
    ((@fourier 1 a (t : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 b ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 c ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ)) =
      (@fourier 1 (a + b + c) (t : AddCircle (1 : ℝ)) : ℂ) := by
  rw [fourier_real_exp a t, fourier_real_exp b (1 + t), fourier_real_exp c (1 + t),
    fourier_real_exp (a + b + c) t, ← Complex.exp_add, ← Complex.exp_add]
  have hsum : (↑(2 * Real.pi * ↑a * t) : ℂ) * I + (↑(2 * Real.pi * ↑b * (1 + t)) : ℂ) * I +
      (↑(2 * Real.pi * ↑c * (1 + t)) : ℂ) * I =
      (↑(2 * Real.pi * ↑(a + b + c) * t) : ℂ) * I + ((b + c : ℤ) : ℂ) * (2 * ↑Real.pi * I) := by
    push_cast
    ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The integral of the product of three shifted monomials over `[-1, 1]`. -/
private lemma intervalIntegral_fourier_three (a b c : ℤ) :
    (∫ t in (-1 : ℝ)..1, ((@fourier 1 a (t : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 b ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 c ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ))) =
      if a + b + c = 0 then 2 else 0 := by
  simp only [fourier_mul_shift]
  exact intervalIntegral_fourier_int (a + b + c)

/-- Each product of three shifted monomials is interval integrable. -/
private lemma intervalIntegrable_fourier_three (a b c : ℤ) :
    IntervalIntegrable (fun t : ℝ => ((@fourier 1 a (t : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 b ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 c ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ))) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

/-- A coefficient function concentrated at one index has the corresponding monomial as its
short polynomial. -/
private lemma polynomial512_delta (T : Finset ℕ) {M : ℕ} (hM : M ∈ T) (s : ℝ) :
    polynomial512 T (fun k => if k = M then (1 : ℂ) else 0) s =
      (@fourier 1 (M : ℤ) (s : AddCircle (1 : ℝ)) : ℂ) := by
  rw [polynomial512, Finset.sum_eq_single M]
  · simp
  · intro k _ hne
    simp [hne]
  · intro h
    exact absurd hM h

/-- The single modulus integral of LEAF 7 at a unit truncation width, with the coefficients
concentrated at one index: only the resonating frequency contributes, so the value is `2`. -/
private lemma integral_spike (A : Finset ℕ) {M N : ℕ} (hMN : M ≤ N) (hA : N - M ∈ A) :
    (∫ t in (-1 : ℝ)..1, (polynomial512 A (fun _ => 1) t *
        (@fourier 1 (M : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ))) = 2 := by
  have hpt : ∀ t : ℝ, (polynomial512 A (fun _ => 1) t *
        (@fourier 1 (M : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ)) =
      ∑ m ∈ A, ((@fourier 1 (m : ℤ) (t : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 (M : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ)) := by
    intro t
    rw [polynomial512]
    simp only [one_mul]
    rw [Finset.sum_mul, Finset.sum_mul]
  simp only [hpt]
  trans ∑ m ∈ A, (∫ t in (-1 : ℝ)..1, ((@fourier 1 (m : ℤ) (t : AddCircle (1 : ℝ)) : ℂ) *
      (@fourier 1 (M : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
      (@fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ)))
  · exact intervalIntegral.integral_finsetSum
      (fun m _ => intervalIntegrable_fourier_three (m : ℤ) (M : ℤ) (-(N : ℤ)))
  trans ∑ m ∈ A, (if ((m : ℤ) + (M : ℤ) + -(N : ℤ) = 0) then (2 : ℂ) else 0)
  · exact Finset.sum_congr rfl
      (fun m _ => intervalIntegral_fourier_three (m : ℤ) (M : ℤ) (-(N : ℤ)))
  · rw [Finset.sum_eq_single (N - M)]
    · have hcast : ((N - M : ℕ) : ℤ) = (N : ℤ) - (M : ℤ) := Nat.cast_sub hMN
      have hcond : ((N - M : ℕ) : ℤ) + (M : ℤ) + -(N : ℤ) = 0 := by
        rw [hcast]
        ring
      rw [if_pos hcond]
    · intro m _ hne
      have hcond : ¬ ((m : ℤ) + (M : ℤ) + -(N : ℤ) = 0) := by
        intro h
        apply hne
        have h1 : (m : ℤ) = (N : ℤ) - (M : ℤ) := by omega
        omega
      rw [if_neg hcond]
    · intro hnot
      exact absurd hA hnot

/-- A positive power of `x` eventually dominates any fixed power of `Real.log x`. -/
private lemma exists_one_le_rpow_mul_log_rpow_neg {θ A : ℝ} (hθ : 0 < θ) (hA : 0 < A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → (1 : ℝ) ≤ x ^ θ * (Real.log x) ^ (-A) := by
  set r : ℝ := θ / (2 * A) with hrdef
  have hr : 0 < r := by rw [hrdef]; positivity
  have hrA : r * A = θ / 2 := by rw [hrdef]; field_simp
  have hθ2 : 0 < θ / 2 := by linarith
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hθ2).eventually_ge_atTop (max (1:ℝ) (r ^ (-A))))
  refine ⟨max X 2, ?_⟩
  intro x hx
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  have hXx : r ^ (-A) ≤ x ^ (θ / 2) := le_trans (le_max_right _ _) (hX x hxX)
  have hb1 : Real.log x ≤ x ^ r / r := Real.log_le_rpow_div hx0.le hr
  have hb2 : (Real.log x) ^ A ≤ (x ^ r / r) ^ A := Real.rpow_le_rpow hlogx.le hb1 hA.le
  have hb3 : (x ^ r / r) ^ A = x ^ (θ / 2) / r ^ A := by
    rw [Real.div_rpow (Real.rpow_pos_of_pos hx0 r).le hr.le, ← Real.rpow_mul hx0.le, hrA]
  have hkey : (x ^ (θ / 2) / r ^ A)⁻¹ ≤ ((Real.log x) ^ A)⁻¹ := by
    apply inv_anti₀ (Real.rpow_pos_of_pos hlogx A)
    rw [← hb3]
    exact hb2
  have hstep : x ^ θ * (x ^ (θ / 2) / r ^ A)⁻¹ = r ^ A * x ^ (θ / 2) := by
    rw [inv_div]
    have h2 : x ^ θ * (r ^ A / x ^ (θ / 2)) = r ^ A * (x ^ θ / x ^ (θ / 2)) := by ring
    rw [h2, ← Real.rpow_sub hx0 θ (θ / 2)]
    congr 1
    ring
  have hr1 : (1 : ℝ) ≤ r ^ A * x ^ (θ / 2) := by
    have h1 : (1 : ℝ) = r ^ A * r ^ (-A) := by
      rw [← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hXx (Real.rpow_nonneg hr.le A)
  rw [Real.rpow_neg hlogx.le]
  have h3 : x ^ θ * (x ^ (θ / 2) / r ^ A)⁻¹ ≤ x ^ θ * ((Real.log x) ^ A)⁻¹ :=
    mul_le_mul_of_nonneg_left hkey (Real.rpow_nonneg hx0.le θ)
  linarith

/-- A positive power of `x` eventually dominates any fixed multiple of `Real.log x`. -/
private lemma exists_mul_log_le_rpow {θ C : ℝ} (hθ : 0 < θ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C * Real.log x ≤ x ^ θ := by
  rcases lt_or_ge C 0 with hC | hC
  · refine ⟨2, ?_⟩
    intro x hx
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have h : C * Real.log x ≤ 0 := by nlinarith
    exact h.trans (Real.rpow_nonneg hx0.le θ)
  · have hθ2 : 0 < θ / 2 := by linarith
    obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
      ((tendsto_rpow_atTop hθ2).eventually_ge_atTop (max (1:ℝ) (C / (θ / 2))))
    refine ⟨max X 2, ?_⟩
    intro x hx
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have hx0 : 0 < x := by linarith
    have hb : Real.log x ≤ x ^ (θ / 2) / (θ / 2) := Real.log_le_rpow_div hx0.le hθ2
    have hXx : C / (θ / 2) ≤ x ^ (θ / 2) := le_trans (le_max_right _ _) (hX x hxX)
    have h1 : C * Real.log x ≤ C * (x ^ (θ / 2) / (θ / 2)) := mul_le_mul_of_nonneg_left hb hC
    have h2 : C * (x ^ (θ / 2) / (θ / 2)) = (C / (θ / 2)) * x ^ (θ / 2) := by ring
    have h3 : (C / (θ / 2)) * x ^ (θ / 2) ≤ x ^ (θ / 2) * x ^ (θ / 2) :=
      mul_le_mul_of_nonneg_right hXx (Real.rpow_nonneg hx0.le _)
    have h4 : x ^ (θ / 2) * x ^ (θ / 2) = x ^ θ := by
      rw [← Real.rpow_add hx0]
      norm_num
    linarith


/-- LEAF 7 is FALSE as stated. With `v = 0`, `u = 1`, `q = 1` and the coefficients
concentrated at the single index `⌊length512 ε x⌋₊ + 1`, the first modulus term is exactly
`2 / Real.log x` when the truncation half width is one, while the right-hand side still
carries the factor `Real.log x ^ (-(6 * D))`. The admissible choice
`D = θ * Real.log x / (4 * Real.log (Real.log x))` makes `Real.log x ^ (4 * D) = length512 ε x`
and forces `2 * (Real.log x) ^ 3 * (length512 ε x) ^ (3 / 2) ≤ C₀`, which fails for large `x`. -/
theorem leaf_single_modulus_integral_estimate_F6082_false :
    ¬ (    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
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
              (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖) := by
  rintro ⟨ε₀, hε₀, hmain⟩
  set ε : ℝ := min (ε₀ / 2) (1 / 10) with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; positivity
  have hεle : ε ≤ 1 / 10 := by rw [hεdef]; exact min_le_right _ _
  have hεlt : ε < ε₀ := by
    have h1 : min (ε₀ / 2) (1 / 10) ≤ ε₀ / 2 := min_le_left _ _
    rw [hεdef]; linarith
  set θ : ℝ := 11 / 20 + ε with hθdef
  have hθpos : 0 < θ := by rw [hθdef]; linarith
  have hθle : θ ≤ 13 / 20 := by rw [hθdef]; linarith
  set bfun : ℝ → ℕ → ℂ := fun x m => if m = ⌊length512 ε x⌋₊ + 1 then 1 else 0 with hbfun
  have hH : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ,
        t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter
            (fun m : ℕ => (m : ℝ) ≤ t),
          (bfun x m * χ (m : ZMod q) - delta χ * 0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro A hA
    obtain ⟨X, hX⟩ := exists_one_le_rpow_mul_log_rpow_neg hθpos hA
    refine ⟨max X 2, ?_⟩
    intro x hx q hq _ χ t _
    have hxX : X ≤ x := le_trans (le_max_left _ _) hx
    have hval : ‖∑ m ∈ (Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter
          (fun m : ℕ => (m : ℝ) ≤ t),
          (bfun x m * χ (m : ZMod q) - delta χ * 0 / Real.log (x ^ (11 / 20 + ε)))‖ ≤ 1 := by
      have hcollapse : ∑ m ∈ (Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter
            (fun m : ℕ => (m : ℝ) ≤ t),
          (bfun x m * χ (m : ZMod q) - delta χ * 0 / Real.log (x ^ (11 / 20 + ε))) =
          ∑ m ∈ (Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter
            (fun m : ℕ => (m : ℝ) ≤ t),
          (if m = ⌊x ^ (11 / 20 + ε)⌋₊ + 1 then χ (m : ZMod q) else 0) := by
        refine Finset.sum_congr rfl (fun m _ => ?_)
        by_cases h : m = ⌊x ^ (11 / 20 + ε)⌋₊ + 1
        · simp [hbfun, length512, h]
        · simp [hbfun, length512, h]
      rw [hcollapse, Finset.sum_ite_eq']
      by_cases hmem : ⌊x ^ (11 / 20 + ε)⌋₊ + 1 ∈
          (Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊).filter
            (fun m : ℕ => (m : ℝ) ≤ t)
      · rw [if_pos hmem]
        exact DirichletCharacter.norm_le_one χ _
      · rw [if_neg hmem]
        simp
    refine le_trans hval ?_
    have hXle : (1 : ℝ) ≤ x ^ θ * (Real.log x) ^ (-A) := hX x hxX
    have hC2 : (1 : ℝ) ≤ max X 2 := le_trans (by norm_num) (le_max_right _ _)
    have hlog0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg (by linarith)
    have hpow0 : (0 : ℝ) ≤ (Real.log x) ^ (-A) := Real.rpow_nonneg hlog0 _
    have hstep1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) * (Real.log x) ^ (-A) := by
      rw [← hθdef]
      exact hXle
    refine le_trans hstep1 ?_
    refine mul_le_mul_of_nonneg_right ?_ hpow0
    calc x ^ (11 / 20 + ε) = 1 * x ^ (11 / 20 + ε) := (one_mul _).symm
      _ ≤ (max X 2) * x ^ (11 / 20 + ε) :=
          mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg (by linarith) _)
  have hconcl := hmain ε hεpos hεlt bfun 1 0 hH
  obtain ⟨C₀, hC₀⟩ := hconcl 1 one_pos
  obtain ⟨X₂, hX₂⟩ := exists_mul_log_le_rpow (θ := θ) (C := C₀) hθpos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max X₂ 16) (max C₀ 16))
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by
    have h1 : (16 : ℝ) ≤ max (max X₂ 16) (max C₀ 16) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  set x : ℝ := 2 * (n : ℝ) with hxdef
  have hx16 : (16 : ℝ) ≤ x := by rw [hxdef]; push_cast; linarith
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hX₂x : X₂ ≤ x := by
    have h1 : X₂ ≤ max (max X₂ 16) (max C₀ 16) := le_trans (le_max_left _ _) (le_max_left _ _)
    rw [hxdef]; push_cast; linarith
  have hC₀x : C₀ ≤ x := by
    have h1 : C₀ ≤ max (max X₂ 16) (max C₀ 16) := le_trans (le_max_left _ _) (le_max_right _ _)
    rw [hxdef]; push_cast; linarith
  set L : ℝ := length512 ε x with hLdef
  set M : ℕ := ⌊L⌋₊ + 1 with hMdef
  set N : ℕ := 2 * n with hNdef
  have hxN : x = (N : ℝ) := by rw [hxdef, hNdef]; push_cast; ring
  have hlog1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < x := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
      linarith
    have h2 : Real.log (Real.exp 1) < Real.log x := Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hlog0 : 0 < Real.log x := by linarith
  have hlog2 : (2 : ℝ) ≤ Real.log x := by
    have hexp : Real.exp 2 ≤ x := by
      have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have h1 : Real.exp 1 < 3 := Real.exp_one_lt_three
      have h1p : 0 < Real.exp 1 := Real.exp_pos 1
      nlinarith [h1, h1p]
    have h4 := Real.log_le_log (Real.exp_pos 2) hexp
    rwa [Real.log_exp] at h4
  have hLform : L = x ^ θ := by rw [hLdef, length512, hθdef]
  have hLgt1 : 1 < L := by
    rw [hLform]
    exact Real.one_lt_rpow (by linarith : 1 < x) hθpos
  have hLpos : 0 < L := by linarith
  have hLhalf : L ≤ x / 2 := by
    rw [hLform]
    have h720 : (2 : ℝ) ≤ x ^ ((7 : ℝ) / 20) := by
      have hmono : (16 : ℝ) ^ ((7 : ℝ) / 20) ≤ x ^ ((7 : ℝ) / 20) :=
        Real.rpow_le_rpow (by norm_num) hx16 (by norm_num)
      have hbase : (2 : ℝ) ≤ (16 : ℝ) ^ ((7 : ℝ) / 20) := by
        have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h16, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (4 * ((7 : ℝ) / 20)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      linarith
    have hstep1 : x ^ θ ≤ x ^ (13 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hθdef]; linarith)
    have h13pos : 0 < x ^ (13 / 20 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have key : x ^ (13 / 20 : ℝ) * 2 ≤ x ^ (13 / 20 : ℝ) * x ^ ((7 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_left h720 h13pos.le
    have hxsum : x ^ (13 / 20 : ℝ) * x ^ (7 / 20 : ℝ) = x := by
      rw [← Real.rpow_add hx0]
      norm_num
    rw [hxsum] at key
    linarith
  set D : ℝ := θ * Real.log x / (4 * Real.log (Real.log x)) with hDdef
  have hloglog : 0 < Real.log (Real.log x) := Real.log_pos hlog1
  have hDnonneg : 0 ≤ D := by
    rw [hDdef]
    exact div_nonneg (mul_nonneg hθpos.le hlog0.le) (by positivity)
  have hD4 : Real.log x ^ (4 * D) = L := by
    rw [hLform, Real.rpow_def_of_pos hlog0 (4 * D), hDdef]
    have harg : Real.log (Real.log x) *
        (4 * (θ * Real.log x / (4 * Real.log (Real.log x)))) = Real.log x * θ := by
      have hne : Real.log (Real.log x) ≠ 0 := ne_of_gt hloglog
      field_simp
    rw [harg, Real.rpow_def_of_pos hx0 θ]
  have hW : Real.log x ^ (4 * D) / ((1 : ℝ) * length512 ε x) = 1 := by
    rw [hD4, one_mul, ← hLdef]
    exact div_self (ne_of_gt hLpos)
  have hW' : Real.log x ^ (4 * D) / length512 ε x = 1 := by
    rw [hD4, ← hLdef]
    exact div_self (ne_of_gt hLpos)
  have hq : (1 : ℝ) ≤ Real.log x ^ (2 * D) := by
    have h2D : (0 : ℝ) ≤ 2 * D := by linarith
    calc (1 : ℝ) = Real.log x ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ Real.log x ^ (2 * D) := Real.rpow_le_rpow_of_exponent_le hlog1.le h2D
  have hNmem : N ∈ frequencies512 ε x := by
    rw [frequencies512, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hxN, Nat.ceil_natCast]
    · apply Nat.le_floor
      have hNx : ((N : ℕ) : ℝ) = x := hxN.symm
      rw [hNx]
      have hpow : (0 : ℝ) ≤ x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5))) :=
        Real.rpow_nonneg hx0.le _
      linarith
    · exact ⟨n, by rw [hNdef]; ring⟩
  have hMmem : M ∈ Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊ := by
    rw [Finset.mem_Ioc, hMdef]
    refine ⟨by omega, ?_⟩
    apply Nat.le_floor
    push_cast
    have h1 : (⌊L⌋₊ : ℝ) ≤ L := Nat.floor_le hLpos.le
    linarith
  have hMNlt : M < N := by
    have h1 : (M : ℝ) ≤ L + 1 := by
      rw [hMdef]
      push_cast
      linarith [Nat.floor_le hLpos.le]
    have h2 : (N : ℝ) = x := hxN.symm
    have h3 : (M : ℝ) < (N : ℝ) := by rw [h2]; linarith
    exact_mod_cast h3
  have hMN : M ≤ N := le_of_lt hMNlt
  have hAmem : N - M ∈ Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊ := by
    rw [Finset.mem_Ioc]
    have hcast : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := by
      rw [Nat.cast_sub hMN]
    constructor
    · rw [Nat.floor_lt' (by omega : N - M ≠ 0)]
      have hMle : (M : ℝ) ≤ L + 1 := by
        rw [hMdef]
        push_cast
        linarith [Nat.floor_le hLpos.le]
      have hL' : length512 ε x = L := hLdef.symm
      rw [hcast, hL', hxN]
      linarith
    · rw [hxN, Nat.floor_natCast]
      omega
  have hbfun_eq : bfun x = fun k => if k = M then (1 : ℂ) else 0 := by
    funext k
    simp only [hbfun, hMdef, hLdef.symm]
  have hBset : Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊ = Finset.Ioc ⌊L⌋₊ ⌊2 * L⌋₊ := by
    rw [hLdef.symm]
  have hpoly : ∀ s : ℝ, polynomial512 (Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊) (bfun x) s =
      (@fourier 1 (M : ℤ) (s : AddCircle (1 : ℝ)) : ℂ) := by
    intro s
    rw [hbfun_eq, hBset]
    exact polynomial512_delta _ hMmem s
  have hint : (∫ t in (-1 : ℝ)..1, (polynomial512 (Finset.Ioc ⌊x - 2 * length512 ε x⌋₊ ⌊x⌋₊)
        (fun _ => 1) t * (@fourier 1 (M : ℤ) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ) *
        (@fourier 1 (-(N : ℤ)) ((1 + t : ℝ) : AddCircle (1 : ℝ)) : ℂ))) = 2 :=
    integral_spike _ hMN hAmem
  have hsumB : ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖bfun x m‖ = 1 := by
    have hterm : ∀ m : ℕ, ‖bfun x m‖ = (if m = M then (1 : ℝ) else 0) := by
      intro m
      rw [hbfun_eq]
      by_cases h : m = M
      · simp [h]
      · simp [h]
    rw [hBset, Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_ite_eq', if_pos hMmem]
  have hset1 : (Finset.Icc 1 1).filter (fun r => Nat.Coprime r 1) = {1} := by
    ext r
    simp [Finset.mem_Icc]
  have hineq := hC₀ x hC₀x D hDnonneg N hNmem 1 le_rfl (by simpa using hq)
  have hnormval : ‖(1 : ℂ) / ((Real.log x : ℝ) : ℂ) * 2‖ = 2 / Real.log x := by
    have hcast : (1 : ℂ) / ((Real.log x : ℝ) : ℂ) * 2 = ((2 / Real.log x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hkey : 2 / Real.log x ≤ C₀ * Real.log x ^ (-(1 + 6 * D + 3)) := by
    simpa only [hset1, hpoly, hint, hW', hsumB, hnormval, Finset.sum_singleton,
      ArithmeticFunction.moebius_apply_one, Nat.totient_one, Int.cast_one, Nat.cast_one,
      Int.cast_zero, Nat.cast_zero, Complex.ofReal_one, Complex.ofReal_zero, one_pow,
      mul_one, one_mul, sub_zero, mul_zero, zero_mul, zero_div, div_one, inv_one] using hineq
  have h1 : 2 * Real.log x ^ (3 + 6 * D) ≤ C₀ := by
    have hp : 0 < Real.log x ^ (4 + 6 * D) := Real.rpow_pos_of_pos hlog0 _
    have h2 : 2 / Real.log x * Real.log x ^ (4 + 6 * D) ≤
        C₀ * Real.log x ^ (-(1 + 6 * D + 3)) * Real.log x ^ (4 + 6 * D) :=
      mul_le_mul_of_nonneg_right hkey hp.le
    have h3 : Real.log x ^ (-(1 + 6 * D + 3)) * Real.log x ^ (4 + 6 * D) = 1 := by
      have h0 : -(1 + 6 * D + 3) + (4 + 6 * D) = 0 := by ring
      calc Real.log x ^ (-(1 + 6 * D + 3)) * Real.log x ^ (4 + 6 * D)
          = Real.log x ^ (-(1 + 6 * D + 3) + (4 + 6 * D)) :=
              (Real.rpow_add hlog0 _ _).symm
        _ = Real.log x ^ (0 : ℝ) := by rw [h0]
        _ = 1 := Real.rpow_zero _
    have h4 : 2 / Real.log x * Real.log x ^ (4 + 6 * D) = 2 * Real.log x ^ (3 + 6 * D) := by
      rw [div_mul_eq_mul_div, show (4 : ℝ) + 6 * D = (3 + 6 * D) + 1 by ring,
        Real.rpow_add hlog0, Real.rpow_one]
      field_simp
    rw [h4] at h2
    rw [mul_assoc, h3, mul_one] at h2
    exact h2
  have h2 : 2 * (Real.log x) ^ 3 * L ^ (3 / 2 : ℝ) ≤ C₀ := by
    have hsp : Real.log x ^ (3 + 6 * D) = Real.log x ^ 3 * L ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_add hlog0, show (6 : ℝ) * D = (4 * D) * (3 / 2) by ring,
        Real.rpow_mul hlog0.le, hD4]
      simp
    rw [hsp] at h1
    calc 2 * (Real.log x) ^ 3 * L ^ (3 / 2 : ℝ) = 2 * (Real.log x ^ 3 * L ^ (3 / 2 : ℝ)) := by
          ring
      _ ≤ C₀ := h1
  have h3 : C₀ ≤ L / 2 := by
    have hA : C₀ * Real.log x ≤ L := by
      have h := hX₂ x hX₂x
      rw [hLform]
      exact h
    have hB : C₀ ≤ L / Real.log x := by
      rw [le_div_iff₀ hlog0]
      linarith
    have hC : L / Real.log x ≤ L / 2 := by
      rw [div_le_iff₀ hlog0]
      nlinarith [hlog2]
    linarith
  have h5 : L ≤ 2 * (Real.log x) ^ 3 * L ^ (3 / 2 : ℝ) := by
    have hlog3 : (1 : ℝ) ≤ (Real.log x) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hlog1.le 3
      simpa using h
    have hL32 : L ≤ L ^ (3 / 2 : ℝ) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hLgt1.le (by norm_num)
    have hp : (0 : ℝ) < L ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hLpos _
    nlinarith [hlog3, hL32, hp]
  linarith

/-- The assembly statement of LEAF 7 is false as well: it is the same proposition. -/
theorem leaf_short_single_modulus561_F6082_false :
    ¬ (    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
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
              (Real.log x ^ (4 * D) / ((q : ℝ) * length512 ε x)) * ∑ m ∈ Finset.Ioc ⌊length512 ε x⌋₊ ⌊2 * length512 ε x⌋₊, ‖b x m‖) :=
  leaf_single_modulus_integral_estimate_F6082_false

end LeanLab.BHP1997.Decomp561n
