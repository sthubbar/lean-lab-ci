import LeanLab.HelfgottMajor.DecompF10073

/-!
A split of the target real-zero estimate into four smaller leaves:
the weighted sum restricted to real zeros, the multiplicity bound at the
central point one half, the multiplicity bound at the other real zeros in
the critical strip, and the bound of two on the number of distinct real
zeros up to the cutoff. The assembly theorem below proves the target
statement from these leaves with no remaining open proof holes.
-/

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-- LEAF: The weighted sum over all strip zeros up to the cutoff equals the same sum restricted to real zeros, since every term at a non-real zero is zero. -/
theorem real_zero_sum_eq_filter (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
      if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 : ℝ) =
    ∑ ρ ∈ ((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter
      (fun ρ => ρ.im = 0)), (ZeroCount1623.mult χ ρ : ℝ) := by
  classical
  rw [Finset.sum_filter]

/-- LEAF: The central point one half has multiplicity at most one as a zero of the Dirichlet L-function, so the center contributes at most one to the real zero count. -/
theorem real_zero_mult_le_one_center (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ZeroCount1623.mult χ (1 / 2 : ℂ) ≤ 1 := by
  simpa using
    (ZeroCount1623.real_zero_mult_le_one_center (q := q) (χ := χ))

/-- LEAF: Every real zero in the critical strip with real part different from one half has multiplicity at most one. -/
theorem real_zero_mult_le_one_offcenter (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (ρ : ℂ)
    (hρ : ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset)
    (him : ρ.im = 0) (hne : ρ ≠ (1 / 2 : ℂ)) :
    ZeroCount1623.mult χ ρ ≤ 1 := by
  simpa using
    (ZeroCount1623.real_zero_mult_le_one_offcenter
      (q := q) (χ := χ) (ρ := ρ) (hρ := hρ) (him := him) (hne := hne))

/-- LEAF: The set of real zeros in the critical strip up to the cutoff has at most two elements. -/
theorem real_zero_card_le_two (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    (((ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter
      (fun ρ => ρ.im = 0)).card) ≤ 2 := by
  simpa using
    (ZeroCount1623.real_zero_card_le_two (q := q) (χ := χ) (hχ := hχ))

/-- Assembly: the exact target statement follows from the four leaves above without any remaining open proof holes. -/
theorem at_most_two_real_zeros_in_strip_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    (∑ ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset,
      if ρ.im = 0 then (ZeroCount1623.mult χ ρ : ℝ) else 0 : ℝ) ≤ 2 := by
  classical
  let F : Finset ℂ := ((ZeroCount1623.stripZeros_finite χ
    (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset.filter (fun ρ => ρ.im = 0))
  rw [real_zero_sum_eq_filter q χ]
  change (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ : ℝ)) ≤ 2
  have hmult : ∀ ρ ∈ F, (ZeroCount1623.mult χ ρ : ℝ) ≤ 1 := by
    intro ρ hρ
    have hF : ρ ∈ (ZeroCount1623.stripZeros_finite χ
        (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset ∧ ρ.im = 0 :=
      Finset.mem_filter.mp hρ
    by_cases hc : ρ = (1 / 2 : ℂ)
    · rw [hc]
      exact_mod_cast real_zero_mult_le_one_center q χ
    · exact_mod_cast real_zero_mult_le_one_offcenter q χ ρ hF.1 hF.2 hc
  have hsum : (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ : ℝ)) ≤ (F.card : ℝ) := by
    calc
      (∑ ρ ∈ F, (ZeroCount1623.mult χ ρ : ℝ)) ≤ ∑ ρ ∈ F, (1 : ℝ) :=
        Finset.sum_le_sum hmult
      _ = (F.card : ℝ) := by simp
  have hcard : (F.card : ℝ) ≤ 2 := by
    exact_mod_cast real_zero_card_le_two q χ hχ
  exact hsum.trans hcard

end LeanLab.HelfgottMajor.DecompF10073
