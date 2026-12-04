/-
Split of `leaf_nonprincipal_reference_average` into its character cancellation and
normalisation steps. The source argument uses a uniform character estimate on the
reference interval and then divides by its width.

The universal statement for arbitrary coefficients is already refuted on main by a
spike family. This split preserves that obstruction in the numerator leaf rather than
hiding it in extra hypotheses. The normalisation leaf and the assembly are proved.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_auxiliary_family_supply

namespace LeanLab.BHP1997.Decomp312a
open Classical Complex DecompC165b Decomp312c Decomp132
open scoped BigOperators
open Filter

/-- LEAF The character cancellation step bounds the unnormalised weighted sum over the
reference interval by the interval width times an arbitrary negative power of the
logarithm. This isolates the analytic input for nonprincipal characters, without the
normalised average or any division. The zero coefficient family is a concrete instance
with constant zero. -/
theorem leaf_nonprincipal_window_sum_F6053
    (c0 : ℝ → ℕ → ℝ) :
    ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ‖∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
          (section4SiftedFamily c0 x k : ℂ) * χ (k : ZMod q)‖ ≤
            C * referenceWidth x * Real.log x ^ (-A) := by
  sorry

/-- LEAF The normalisation step identifies the norm of the reference average with the
norm of its unnormalised sum divided by the positive reference width. This is the
elementary denominator identity used after character cancellation. At `x = 1` the width
is positive, so the identity is nonvacuous. -/
theorem leaf_referenceAverage_norm_div_F6053
    (c0 : ℝ → ℕ → ℝ) {x : ℝ} (hx : 0 < x) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    ‖referenceAverage (section4SiftedFamily c0) x χ‖ =
      ‖∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        (section4SiftedFamily c0 x k : ℂ) * χ (k : ZMod q)‖ /
          referenceWidth x := by
  rw [referenceAverage, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (referenceWidth_pos hx).le]

/-- The assembly divides the unnormalised character estimate by the reference width.
No analytic statement is hidden in this proof. -/
theorem leaf_nonprincipal_reference_average_F6053
    (c0 : ℝ → ℕ → ℝ) : ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖referenceAverage (section4SiftedFamily c0) x χ‖ ≤ C * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, X, hsum⟩ := leaf_nonprincipal_window_sum_F6053 c0 A hA
  refine ⟨C, max X 1, ?_⟩
  intro x hx q hq hlog χ hχ
  have hxX : X ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  rw [leaf_referenceAverage_norm_div_F6053 c0 hx0 χ]
  apply (div_le_iff₀ (referenceWidth_pos hx0)).2
  calc
    _ ≤ C * referenceWidth x * Real.log x ^ (-A) :=
      hsum x hxX q hq hlog χ hχ
    _ = C * Real.log x ^ (-A) * referenceWidth x := by ring

end LeanLab.BHP1997.Decomp312a
