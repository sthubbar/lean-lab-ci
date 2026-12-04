import LeanLab.HelfgottMajor.SPLIT_critical_zero_height_grid

/-!
# Finite approximation split for the conductor thirteen lower grid

Each residue class is truncated after one hundred terms. Its tail is replaced by
the integral and half of the first omitted term. A scalar trapezoidal error bound
and a finite numerical lower bound then give the grid estimate.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_czh
open Complex Set

variable {q : ℕ} [NeZero q]

/-- The first one hundred terms in one residue class, with its integral and endpoint tail. -/
noncomputable def thirteenEulerBlock_F5996 (a : ℕ) (s : ℂ) : ℂ :=
  (∑ m ∈ Finset.range 100, ((13 * m + a : ℕ) : ℂ) ^ (-s)) +
    ((1300 + a : ℕ) : ℂ) ^ (1 - s) / (13 * (s - 1)) +
    ((1300 + a : ℕ) : ℂ) ^ (-s) / 2

/-- The finite conductor thirteen approximation, weighted by the character values. -/
noncomputable def thirteenApprox_F5996 (χ : DirichletCharacter ℂ 13) (s : ℂ) : ℂ :=
  ∑ a : ZMod 13, χ a * thirteenEulerBlock_F5996 a.val s

/-- LEAF Trapezoidal remainder step. For one residue class, compare the Hurwitz
continuation with the first one hundred terms and the integral and endpoint tail.
The kernel on an interval of length thirteen is bounded by thirteen squared
divided by eight. Integrating the norm of the second derivative gives this bound.
No character enumeration or finite lower-bound computation is involved. -/
theorem thirteen_progression_trapezoid_F5996 (a : ZMod 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
      thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ ≤
      13 * ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ /
        (12 * ((1300 + a.val : ℕ) : ℝ) * Real.sqrt ((1300 + a.val : ℕ) : ℝ)) := by
  sorry

/-- LEAF Scalar tail step. The integral and endpoint correction to one residue
class has error at most one twenty-thousandth on the critical segment.
The trapezoidal kernel gives the sharper majorant
`13 * ‖s * (s + 1)‖ / (12 * (1300 + a.val) ^ (3 / 2 : ℝ))`.
The zero residue uses the zeta convention that omits its zero term. -/
theorem thirteen_progression_error_F5996 (a : ZMod 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
        HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
      thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ ≤ 1 / 20000 := by
  have hnorm : ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ ≤ 17 / 8 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have ht4 : (t ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg t]
    have hsq : ‖(⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1)‖ ^ 2 =
        (1 / 4 + t ^ 2) * (9 / 4 + t ^ 2) := by
      rw [Complex.sq_norm, Complex.normSq_mul]
      simp [Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg ((⟨1 / 2, t⟩ : ℂ) * (⟨1 / 2, t⟩ + 1))]
  refine (thirteen_progression_trapezoid_F5996 a t ht0 ht1).trans ?_
  have hx : (1300 : ℝ) ≤ ((1300 + a.val : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) a.val]
  have hsqrt : (36 : ℝ) ≤ Real.sqrt ((1300 + a.val : ℕ) : ℝ) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hden : 0 < 12 * ((1300 + a.val : ℕ) : ℝ) *
      Real.sqrt ((1300 + a.val : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hden).mpr
  nlinarith

/-- LEAF Finite evaluation step. The explicitly corrected finite sum has norm
at least three two-hundred-fiftieths at all ninety-two grid points for every
primitive character modulo thirteen. This involves only finite sums,
character values, and complex powers with positive bases after discarding
the zero residue. -/
theorem thirteen_finite_lower_F5996 (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive)
    (k : ℕ) (hk : k < 92) :
    3 / 250 ≤ ‖thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  sorry

/-- LEAF Grid location step. Every lower grid point lies on the unit height segment. -/
theorem thirteen_grid_range_F5996 (k : ℕ) (hk : k < 92) :
    0 ≤ (2 * (k : ℝ) + 1) * (19 / 4000) ∧
      (2 * (k : ℝ) + 1) * (19 / 4000) ≤ 1 := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk91 : (k : ℝ) ≤ 91 := by exact_mod_cast (show k ≤ 91 by omega)
  constructor <;> linarith

/-- Summing the scalar errors against character values of norm at most one. -/
theorem thirteen_truncation_error_F5996 (χ : DirichletCharacter ℂ 13) (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖DirichletCharacter.LFunction χ ⟨1 / 2, t⟩ -
      thirteenApprox_F5996 χ ⟨1 / 2, t⟩‖ ≤ 13 / 20000 := by
  unfold DirichletCharacter.LFunction ZMod.LFunction thirteenApprox_F5996
  norm_num only [Nat.cast_ofNat]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hfactor :
      (∑ a : ZMod 13, ((13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
          (χ a * HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩) -
        χ a * thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩)) =
      ∑ a : ZMod 13, χ a *
        ((13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
            HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
          thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩) := by
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hfactor]
  calc
    _ ≤ ∑ a : ZMod 13, ‖χ a *
        ((13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
            HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
          thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩)‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod 13, (1 / 20000 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖(13 : ℂ) ^ (-(⟨1 / 2, t⟩ : ℂ)) *
              HurwitzZeta.hurwitzZeta (ZMod.toAddCircle a) ⟨1 / 2, t⟩ -
            thirteenEulerBlock_F5996 a.val ⟨1 / 2, t⟩‖ :=
          mul_le_mul_of_nonneg_right (χ.norm_le_one a) (norm_nonneg _)
        _ ≤ 1 / 20000 := by simpa using thirteen_progression_error_F5996 a t ht0 ht1
    _ = 13 / 20000 := by norm_num

/-- Assembly of the scalar tail estimate and the finite numerical lower bound. -/
theorem thirteen_grid_lower_F5996 (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 13) (k : ℕ) (hk : k < 92) : 1 / 100 ≤ ‖DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩‖ := by
  subst q
  obtain ⟨ht0, ht1⟩ := thirteen_grid_range_F5996 k hk
  have herr := thirteen_truncation_error_F5996 χ _ ht0 ht1
  have hfinite := thirteen_finite_lower_F5996 χ hχ k hk
  have htriangle := norm_sub_norm_le
    (thirteenApprox_F5996 χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩)
    (DirichletCharacter.LFunction χ ⟨1 / 2, (2 * k + 1) * (19 / 4000)⟩)
  rw [norm_sub_rev] at htriangle
  linarith

example : type_of% @thirteen_grid_lower_F5996 = type_of% @thirteen_grid_lower := rfl

end LeanLab.HelfgottMajor.B1129S3_czh

#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_grid_range_F5996
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_progression_error_F5996
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_truncation_error_F5996
#print axioms LeanLab.HelfgottMajor.B1129S3_czh.thirteen_grid_lower_F5996
