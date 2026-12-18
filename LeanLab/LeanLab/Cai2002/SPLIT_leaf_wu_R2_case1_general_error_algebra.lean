/-
Split of the scalar error algebra leaf for the first general conductor case.

The quadratic block factor is reduced with the Q' bound, the natural-number floor is
replaced by its real power bound, and the two powers of x are combined.  The remaining
scalar growth estimate is isolated as the single open core.

No definitions added.
-/
import LeanLab.Cai2002.SPLIT_leaf_wu_R2_case1_general_coprime_removal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Replace one factor Q' in the quadratic block term by the admissible upper
bound x ^ (θ - 1 / 2) / Real.log x ^ B, leaving the other Q', the constant C and the
logarithmic factor untouched. -/
theorem leaf_wu_R2_case1_general_error_algebra_qsquare
    (θ B C x Q' Lf : ℝ) (hx : 1 ≤ x) (hC : 0 < C) (hQ'0 : 0 ≤ Q')
    (hQ : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B) (hLf : 0 ≤ Lf) :
    4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) ≤
      4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
        (Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) := by
  have hxpos : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  have hwindow : 0 ≤ x ^ θ * Lf / x + 1 := by
    have hmul : 0 ≤ x ^ θ * Lf := mul_nonneg hxθ hLf
    have hdiv : 0 ≤ x ^ θ * Lf / x := div_nonneg hmul hxpos.le
    linarith
  have hfactor : 0 ≤ 4 * (C * Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) := by
    have hlog3 : 0 ≤ Real.log x ^ 3 := by positivity
    have hinner : 0 ≤ C * Real.log x ^ 3 * (x ^ θ * Lf / x + 1) :=
      mul_nonneg (mul_nonneg hC.le hlog3) hwindow
    positivity
  have hQmul : Q' * Q' ≤ Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) :=
    mul_le_mul_of_nonneg_left hQ hQ'0
  have hmul := mul_le_mul_of_nonneg_left hQmul hfactor
  calc
    4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) =
        4 * (Q' * Q') * (C * Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) := by ring
    _ ≤ 4 * (Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B)) *
        (C * Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) := hmul
    _ = 4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
        (Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) := by ring

/-- LEAF: Drop the natural-number floor from the outer exponent using the elementary
floor bound, for x at least one. -/
theorem leaf_wu_R2_case1_general_error_algebra_floor_le
    (θ ε x : ℝ) (hx : 1 ≤ x) :
    ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := by
  have hx0 : 0 ≤ x := by linarith
  exact Nat.floor_le (Real.rpow_nonneg hx0 _)

/-- LEAF: Combine the two powers of x after substituting the floor bound: for x at least
one and 0 ≤ Lf ≤ x ^ ((5 * θ - 3) / 2 - ε), the window factor is at most
x ^ ((7 * θ - 5) / 2 - ε) + 1. -/
theorem leaf_wu_R2_case1_general_error_algebra_window_power
    (θ ε x Lf : ℝ) (hx : 1 ≤ x) (hLf0 : 0 ≤ Lf)
    (hLf : Lf ≤ x ^ ((5 * θ - 3) / 2 - ε)) :
    x ^ θ * Lf / x + 1 ≤ x ^ ((7 * θ - 5) / 2 - ε) + 1 := by
  have hxpos : 0 < x := by linarith
  have hxθ : 0 ≤ x ^ θ := Real.rpow_nonneg hxpos.le _
  have hcoef : 0 ≤ x ^ θ / x := by positivity
  have hmul : x ^ θ * Lf / x ≤ x ^ θ * (x ^ ((5 * θ - 3) / 2 - ε)) / x :=
    mul_le_mul_of_nonneg_left hLf hcoef
  have hprod : x ^ θ * (x ^ ((5 * θ - 3) / 2 - ε)) =
      x ^ (θ + ((5 * θ - 3) / 2 - ε)) := by
    rw [Real.rpow_add hxpos]
  have hdiv : x ^ (θ + ((5 * θ - 3) / 2 - ε)) / x =
      x ^ (θ + ((5 * θ - 3) / 2 - ε) - 1) := by
    rw [show θ + ((5 * θ - 3) / 2 - ε) =
      (θ + ((5 * θ - 3) / 2 - ε) - 1) + 1 by ring]
    rw [Real.rpow_add hxpos, Real.rpow_one]
    field_simp
  calc
    x ^ θ * Lf / x + 1 ≤ x ^ θ * (x ^ ((5 * θ - 3) / 2 - ε)) / x + 1 := by linarith
    _ = x ^ (θ + ((5 * θ - 3) / 2 - ε)) / x + 1 := by rw [hprod]
    _ = x ^ (θ + ((5 * θ - 3) / 2 - ε) - 1) + 1 := by rw [hdiv]
    _ = x ^ ((7 * θ - 5) / 2 - ε) + 1 := by congr 1 <;> ring

/-- LEAF: The remaining scalar growth estimate after the Q' reduction, the floor bound
and the power combination: the scalar left side is at most K x ^ θ / log x ^ (A + 5)
for every sufficiently large x. -/
theorem leaf_wu_R2_case1_general_error_algebra_scalar_core
    (θ ε A C B : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ) (hθ2 : θ ≤ 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      4 * C * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
          (Real.log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) ≤
        K * x ^ θ / Real.log x ^ (A + 5) := by
  sorry

/-- ASSEMBLY: Combine the Q' reduction, the floor bound, the power combination and the
scalar core to obtain the target estimate. -/
theorem leaf_wu_R2_case1_general_error_algebra_split
    (θ ε A C B : ℝ) (hε : 0 < ε) (hθ1 : 3 / 5 + ε ≤ θ) (hθ2 : θ ≤ 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Q' : ℝ, 1 ≤ Q' →
      Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      4 * Q' ^ 2 * (C * Real.log x ^ 3 *
          (x ^ θ * ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) / x + 1)) ≤
        K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
  obtain ⟨K, hK, x0, Hcore⟩ :=
    leaf_wu_R2_case1_general_error_algebra_scalar_core θ ε A C B hε hθ1 hθ2 hA hC hB
  refine ⟨K, hK, max x0 1, ?_⟩
  intro x hx Q' hQ1 hQbound
  have hx1 : 1 ≤ x := le_trans (le_max_right x0 1) hx
  have hx0 : x0 ≤ x := le_trans (le_max_left x0 1) hx
  have hxpos : 0 < x := by linarith
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hQ'pos : 0 < Q' := by linarith
  have hQ'0 : 0 ≤ Q' := hQ'pos.le
  set Lf : ℝ := ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) with hLfdef
  have hLf0 : 0 ≤ Lf := by
    rw [hLfdef]
    exact Nat.cast_nonneg _
  have hfloor : Lf ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    leaf_wu_R2_case1_general_error_algebra_floor_le θ ε x hx1
  have hwindow : x ^ θ * Lf / x + 1 ≤ x ^ ((7 * θ - 5) / 2 - ε) + 1 :=
    leaf_wu_R2_case1_general_error_algebra_window_power θ ε x Lf hx1 hLf0 hfloor
  have hstep1 := leaf_wu_R2_case1_general_error_algebra_qsquare θ B C x Q' Lf
    hx1 hC hQ'0 hQbound hLf0
  have hfac : 0 ≤ 4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) * Real.log x ^ 3 := by
    have hxp : 0 ≤ x ^ (θ - 1 / 2) := Real.rpow_nonneg hxpos.le _
    have hlB : 0 ≤ Real.log x ^ B := Real.rpow_nonneg hlog0 B
    have hdiv : 0 ≤ x ^ (θ - 1 / 2) / Real.log x ^ B := div_nonneg hxp hlB
    have hl3 : 0 ≤ Real.log x ^ 3 := by positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hQ'0) hdiv) hl3
  have hstep2 : 4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
        (Real.log x ^ 3 * (x ^ θ * Lf / x + 1)) ≤
      4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
        (Real.log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) := by
    have h := mul_le_mul_of_nonneg_left hwindow hfac
    calc 4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
          (Real.log x ^ 3 * (x ^ θ * Lf / x + 1))
        = (4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) * Real.log x ^ 3) *
            (x ^ θ * Lf / x + 1) := by ring
      _ ≤ (4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) * Real.log x ^ 3) *
            (x ^ ((7 * θ - 5) / 2 - ε) + 1) := h
      _ = 4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
            (Real.log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) := by ring
  have hcore := Hcore x hx0
  have hstep3 : 4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
        (Real.log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) ≤
      K * Q' * x ^ θ / Real.log x ^ (A + 5) := by
    have h := mul_le_mul_of_nonneg_left hcore hQ'0
    have h1 : Q' * (4 * C * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
          (Real.log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1))) =
        4 * C * Q' * (x ^ (θ - 1 / 2) / Real.log x ^ B) *
          (Real.log x ^ 3 * (x ^ ((7 * θ - 5) / 2 - ε) + 1)) := by ring
    have h2 : Q' * (K * x ^ θ / Real.log x ^ (A + 5)) =
        K * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring
    rwa [h1, h2] at h
  exact hstep1.trans (hstep2.trans hstep3)

end LeanLab.Cai2002
