/-
Split of the OPEN leaf `upper_self_scaled_moment_single_character` of
`LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution` into leaves, with a
sorry-free assembly. The sealed statement is unchanged.

The target quantifies over `q` with `1 ≤ q` and `q ≤ 1`, so `q = 1` and the character group
has exactly one element. The split isolates three algebraic reductions and one analytic
estimate. The algebraic leaves are proved. The analytic leaf keeps the integral bound.

* Leaf 1: from the bounds on `q`, deduce `q = 1`.
* Leaf 2: at `q = 1`, the universal character sum is the single principal character.
* Leaf 3: the delta factor at the principal character is `1`.
* Leaf 4: the integral mean square estimate, which is the analytic content.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d

/-- LEAF: from `1 ≤ q` and `q ≤ 1` deduce `q = 1`. This is the modulus-one reduction step:
the target's `q` range collapses to the single modulus one. -/
theorem q_eq_one_of_bounds {q : ℕ} (h1 : 1 ≤ q) (h2 : q ≤ 1) : q = 1 := by
  omega

/-- LEAF: at modulus one, the universal character sum over `Finset.univ` for
`DirichletCharacter ℂ 1` is the singleton sum over the principal character. This is the
character-group collapse step: the sum over all characters of modulus one reduces to one
term. -/
theorem univ_singleton_sum_eq {q : ℕ} (hq : q = 1) (f : DirichletCharacter ℂ q → ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ =
      f (1 : DirichletCharacter ℂ q) := by
  subst hq
  simp

/-- LEAF: the delta factor of the principal character is `1`. This is the density
simplification step: `Thm2.delta` evaluates to `1` on the trivial character, so the centred
summand becomes `b1 x m * χ (m : ZMod 1) - v / Real.log (x ^ (11/20 + ε))`. -/
theorem delta_principal_eq_one {q : ℕ} (hq : q = 1) :
    Thm2.delta (1 : DirichletCharacter ℂ q) = 1 := by
  subst hq
  simp [Thm2.delta]

/-- LEAF: the integral mean square estimate for modulus one. Given the divisor bound at
exponent two and the short-interval distribution clause at density `v`, the averaged square
of the centred short moving windows at modulus one obeys the mean square bound with any
negative power of the logarithm. This is the analytic heart of the single-character case:
the integral over `y` of the squared norm of the windowed sum is bounded by
`C * (1 * sieveQ ε x)^2 * x^(11/20+ε) * (log x)^(-A)`. Non-vacuity: `b1 = 0` satisfies both
hyposeses and makes the left side zero. -/
theorem integral_mean_square_bound_F6089
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ z : ℝ,
      ((1 : ℕ) * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * (1 : ℕ) * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((b1 x m : ℂ) * (1 : DirichletCharacter ℂ 1) (m : ZMod 1) -
            Thm2.delta (1 : DirichletCharacter ℂ 1) * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (((1 : ℕ) : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The assembly: `upper_self_scaled_moment_single_character` with its statement copied
character for character, proved from the four leaves with no sorry. The bounds on `q`
force `q = 1`, which collapses the character sum to the principal character, whose delta
factor is `1`; the integral bound leaf then supplies the estimate. -/
theorem upper_self_scaled_moment_single_character_F6089
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, hC⟩ := integral_mean_square_bound_F6089 hdiv hdist hA
  refine ⟨C, fun x hx q hq1 hq2 z hzl hzu => ?_⟩
  have hq : q = 1 := q_eq_one_of_bounds hq1 hq2
  subst hq
  have hsum := univ_singleton_sum_eq (q := 1) rfl
    (fun χ => ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((b1 x m : ℂ) * χ (m : ZMod 1) -
          Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2)
  rw [hsum]
  have hdelta : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 :=
    delta_principal_eq_one (q := 1) rfl
  simp only [hdelta, one_mul]
  simpa using hC x hx z hzl hzu

end LeanLab.BHP1997.Upper312Route
