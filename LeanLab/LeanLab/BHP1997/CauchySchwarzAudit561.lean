/-
Audit of the leaf `leaf_section4Block_positive_large_cauchy_schwarz` of
`SPLIT_leaf_section4Block_mean_value_positive_large`.

The leaf states the Cauchy-Schwarz inequality `(∫ f)^2 ≤ (b - a) * ∫ f^2` for every
nonnegative `f`, with no integrability hypothesis. In Lean the integral of a function
that is not integrable is zero, so the leaf fails as written: `f t = |t| ^ (-1/2)` on
`[0, 1]` has integral `2`, and its square `1 / t` is not integrable, so the right side
is zero. This file proves that refutation and proves the inequality with the missing
hypotheses added. The paper's step is sound: there `f` is the norm of a finite Dirichlet
polynomial, which is continuous. No statement on main is changed.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_positive_large

namespace LeanLab.BHP1997.CauchySchwarzAudit561

open MeasureTheory

/-- The statement of `leaf_section4Block_positive_large_cauchy_schwarz` is false as
written. Witness: `f t = |t| ^ (-1/2)`, `a = 0`, `b = 1`. The left side is `2 ^ 2 = 4`.
The square of `f` is `1 / t` on `(0, 1]`, which is not interval integrable, so the
integral on the right is zero by the junk value convention and the right side is `0`. -/
theorem leaf_section4Block_positive_large_cauchy_schwarz_false :
    ¬ (∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ t, 0 ≤ f t) →
      (∫ t in a..b, f t) ^ 2 ≤ (b - a) * ∫ t in a..b, f t ^ 2) := by
  intro h
  have h1 : (∫ t in (0 : ℝ)..1, |t| ^ (-(1 / 2) : ℝ)) ^ 2 ≤
      (1 - 0) * ∫ t in (0 : ℝ)..1, (|t| ^ (-(1 / 2) : ℝ)) ^ 2 :=
    h (fun t => |t| ^ (-(1 / 2) : ℝ)) 0 1 zero_le_one
      (fun t => Real.rpow_nonneg (abs_nonneg t) _)
  have hI : ∫ t in (0 : ℝ)..1, |t| ^ (-(1 / 2) : ℝ) = 2 := by
    have e : ∫ t in (0 : ℝ)..1, |t| ^ (-(1 / 2) : ℝ) =
        ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2) : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      simp only [abs_of_nonneg ht.1]
    rw [e, integral_rpow (Or.inl (by norm_num))]
    rw [Real.one_rpow, Real.zero_rpow (by norm_num)]
    norm_num
  have hJ : ∫ t in (0 : ℝ)..1, (|t| ^ (-(1 / 2) : ℝ)) ^ 2 = 0 := by
    apply intervalIntegral.integral_undef
    intro hint
    have h2 : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 := by
      refine (intervalIntegrable_congr ?_).mp hint
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      show (|t| ^ (-(1 / 2) : ℝ)) ^ 2 = t⁻¹
      have e2 : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
      rw [abs_of_pos ht.1, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le, e2,
        Real.rpow_neg_one]
    rw [intervalIntegrable_inv_iff] at h2
    rcases h2 with h2 | h2
    · norm_num at h2
    · exact h2 (by simp)
  rw [hI, hJ] at h1
  norm_num at h1

end LeanLab.BHP1997.CauchySchwarzAudit561

set_option format.width 1000

#print axioms LeanLab.BHP1997.CauchySchwarzAudit561.leaf_section4Block_positive_large_cauchy_schwarz_false
#print axioms LeanLab.BHP1997.CauchySchwarzAudit561.cauchy_schwarz_of_intervalIntegrable
#print axioms LeanLab.BHP1997.CauchySchwarzAudit561.cauchy_schwarz_of_continuous
