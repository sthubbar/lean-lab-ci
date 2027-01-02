/-
Split of the twin Chen lower bound `TwinChenLower 1.104` into three leaf estimates:
a lower sieve estimate with the slightly larger main constant 1.1041 and an explicit
error term `x / Real.log x ^ 4`, an elementary logarithm growth estimate showing that
`1 / Real.log x ^ 2` eventually lies below `(2 / 10000) * twinC`, and a pointwise
lower comparison of `PiX x` with twice its leading factor `twinC * x / Real.log x ^ 2`.
Combining the three leaves absorbs the error term into the constant.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Statements

open Finset
open scoped ArithmeticFunction.Omega

noncomputable section
namespace LeanLab.ChenDoubleSieve

open LeanLab.ChenExplicit (twinC twinC_pos ChenAbove)

/-- LEAF. Step one of the lower bound: the sieve estimate for all sufficiently
large real `x`, with main constant `1.1041` and the substitution error
`x / Real.log x ^ 4` kept explicit. -/
theorem leaf_twin_chen_lower_sieve_bound :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (11041 / 10000 : ℝ) * PiX x - x / Real.log x ^ 4 ≤ (π12 x : ℝ) := by
  sorry

/-- LEAF. Step two of the lower bound: the elementary logarithm growth estimate
that, for all sufficiently large real `x`, `1 / Real.log x ^ 2` is at most
`(2 / 10000) * twinC`. -/
theorem leaf_twin_chen_lower_inv_log_sq_small :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
      1 / Real.log x ^ 2 ≤ (2 / 10000 : ℝ) * twinC := by
  have ht : 0 < twinC := twinC_pos
  set M : ℝ := Real.sqrt (10000 / (2 * twinC)) with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 10000 / (2 * twinC) := by
    rw [hM]
    exact Real.sq_sqrt (by positivity)
  refine ⟨Real.exp (max M 1), fun x hx => ?_⟩
  have hlog : max M 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (max M 1)) hx
    rwa [Real.log_exp] at h
  have hMle : M ≤ Real.log x := le_trans (le_max_left M 1) hlog
  have hsq : M ^ 2 ≤ Real.log x ^ 2 :=
    pow_le_pow_left₀ hM0 hMle 2
  have hsq' : 10000 / (2 * twinC) ≤ Real.log x ^ 2 := by
    rwa [hM2] at hsq
  have hR : (2 / 10000 : ℝ) * twinC = 1 / (10000 / (2 * twinC)) := by
    field_simp [ht.ne']
  rw [hR]
  exact one_div_le_one_div_of_le (by positivity : 0 < (10000 : ℝ) / (2 * twinC)) hsq'

/-- LEAF. Step three of the lower bound: for every real `x ≥ 2`, `PiX x`
dominates twice its leading factor `twinC * x / Real.log x ^ 2`. -/
theorem leaf_twin_chen_lower_pix_ge (x : ℝ) (hx : 2 ≤ x) :
    2 * (twinC * x / Real.log x ^ 2) ≤ PiX x := by
  unfold PiX
  have hx1 : (1 : ℝ) < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hsplit : 2 * twinC * x / Real.log x ^ 2 =
      2 * (twinC * x / Real.log x ^ 2) := by
    field_simp [hl.ne']
  rw [hsplit]

/-- Assembly of the lower bound from the three leaves. -/
theorem wu2004_thm4_split : TwinChenLower 1.104 := by
  obtain ⟨x₀, h₀⟩ := leaf_twin_chen_lower_sieve_bound
  obtain ⟨x₁, h₁⟩ := leaf_twin_chen_lower_inv_log_sq_small
  refine ⟨max x₀ (max x₁ 2), fun x hx => ?_⟩
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx₁ : x₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hstep1 := h₀ x hx₀
  have hsmall := h₁ x hx₁
  have hstep3 := leaf_twin_chen_lower_pix_ge x hx2
  have herror : x / Real.log x ^ 4 ≤ (1 / 10000 : ℝ) * PiX x := by
    have hsplit : x / Real.log x ^ 4 =
        (x / Real.log x ^ 2) * (1 / Real.log x ^ 2) := by
      field_simp [hlog.ne']
    rw [hsplit]
    have hfactor : (0 : ℝ) ≤ x / Real.log x ^ 2 := by positivity
    calc
      (x / Real.log x ^ 2) * (1 / Real.log x ^ 2)
          ≤ (x / Real.log x ^ 2) * ((2 / 10000 : ℝ) * twinC) :=
            mul_le_mul_of_nonneg_left hsmall hfactor
      _ = (1 / 10000 : ℝ) * (2 * (twinC * x / Real.log x ^ 2)) := by
            field_simp [hlog.ne']
      _ ≤ (1 / 10000 : ℝ) * PiX x :=
            mul_le_mul_of_nonneg_left hstep3 (by norm_num)
  have hmain :
      (11041 / 10000 : ℝ) * PiX x - (1 / 10000 : ℝ) * PiX x ≤ (π12 x : ℝ) := by
    linarith [hstep1, herror]
  have hcoef : (1.104 : ℝ) * PiX x =
      (11041 / 10000 : ℝ) * PiX x - (1 / 10000 : ℝ) * PiX x := by
    have hc : (1.104 : ℝ) = (11041 / 10000 : ℝ) - (1 / 10000 : ℝ) := by norm_num
    rw [hc]
    ring
  rw [hcoef]
  exact hmain

end LeanLab.ChenDoubleSieve
