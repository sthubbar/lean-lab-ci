/-
Split of the OPEN leaf `LEAF_prefix_filter_mid_lower_small_full` of
SPLIT_LEAF_prefix_filter_mid_lower.  Below scale two the normalized coefficient
vanishes pointwise, so each twisted term vanishes and the finite sum over the
right interval is zero.  The new file adds no definition and leaves every
sealed statement untouched.  The assembly
`LEAF_prefix_filter_mid_lower_small_full_split` has the target statement
verbatim and is proved from the leaves with no sorry.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_LEAF_prefix_filter_mid_lower

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: below scale two the normalized coefficient is zero for every index `m`. -/
theorem LEAF_prefix_filter_mid_lower_small_coeff_zero
    {ε x : ℝ} (hx : x ^ (11 / 20 + ε) < 2) (lam : ℝ → ℕ → ℝ) (m : ℕ) :
    upperNormCoeff ε lam x m = 0 := by
  simp [upperNormCoeff, not_le.mpr hx]

/-- LEAF: a vanishing real normalized coefficient remains zero after the cast to `ℂ`. -/
theorem LEAF_prefix_filter_mid_lower_small_coeff_cast_zero
    {ε x : ℝ} (hx : x ^ (11 / 20 + ε) < 2) (lam : ℝ → ℕ → ℝ) (m : ℕ) :
    (upperNormCoeff ε lam x m : ℂ) = 0 := by
  simp [LEAF_prefix_filter_mid_lower_small_coeff_zero hx lam m]

/-- LEAF: the twisted term with a Dirichlet character vanishes when its normalized coefficient vanishes. -/
theorem LEAF_prefix_filter_mid_lower_small_term_zero
    {ε x : ℝ} (hx : x ^ (11 / 20 + ε) < 2) (lam : ℝ → ℕ → ℝ)
    (q : ℕ) (χ : DirichletCharacter ℂ q) (m : ℕ) :
    (upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q) = 0 := by
  rw [LEAF_prefix_filter_mid_lower_small_coeff_cast_zero hx lam m, zero_mul]

/-- LEAF: a finite sum over any set of indices is zero when every summand is zero. -/
theorem LEAF_prefix_filter_mid_lower_small_sum_eq_zero
    (s : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ m : ℕ, f m = 0) :
    (∑ m ∈ s, f m) = 0 := by
  exact Finset.sum_eq_zero fun m _ => hf m

/-- Assembly: pointwise vanishing of the twisted terms makes the full right-interval sum zero. -/
theorem LEAF_prefix_filter_mid_lower_small_full_split
    {ε x : ℝ} (hx : x ^ (11 / 20 + ε) < 2) (lam : ℝ → ℕ → ℝ) :
    ∀ q : ℕ, ∀ χ : DirichletCharacter ℂ q,
      (∑ m ∈ rightInterval ε x,
        ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q))) = 0 := by
  intro q χ
  exact LEAF_prefix_filter_mid_lower_small_sum_eq_zero (rightInterval ε x)
    (fun m : ℕ => ((upperNormCoeff ε lam x m : ℂ) * χ (m : ZMod q)))
    (fun m => LEAF_prefix_filter_mid_lower_small_term_zero hx lam q χ m)

end LeanLab.BHP1997.DecompC165d
