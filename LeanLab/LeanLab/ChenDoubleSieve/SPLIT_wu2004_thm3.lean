/-
Split of the twin prime upper bound `TwinUpper 3.3996` into three leaf estimates:
an upper sieve estimate with the slightly smaller main constant 3.399 and an explicit
error term `x / (log x)^4`, an elementary logarithm growth estimate showing that
`1 / (log x)^2` eventually lies below `(1 / 100000) * twinC`, and a pointwise
lower comparison of `PiX x` with its leading factor `twinC * x / (log x)^2`.
Combining the three leaves absorbs the error term into the constant.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Statements

open Finset
open scoped ArithmeticFunction.Omega

noncomputable section
namespace LeanLab.ChenDoubleSieve

open LeanLab.ChenExplicit (twinC twinC_pos ChenAbove)

/-- LEAF. Step one of the upper bound: the sieve estimate for all sufficiently
large real `x`, with main constant `3.399` and the substitution error
`x / (log x)^4` kept explicit. -/
theorem leaf_twin_upper_sieve_bound :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
      (π2 x : ℝ) ≤ (3399 / 1000 : ℝ) * PiX x + x / Real.log x ^ 4 := by
  sorry

/-- LEAF. Step two of the upper bound: the elementary logarithm growth estimate
that, for all sufficiently large real `x`, `1 / (log x)^2` is at most
`(1 / 100000) * twinC`. -/
theorem leaf_twin_upper_inv_log_sq_small :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
      1 / Real.log x ^ 2 ≤ (1 / 100000 : ℝ) * twinC := by
  have ht : 0 < twinC := twinC_pos
  set M : ℝ := Real.sqrt (100000 / twinC) with hM
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact Real.sqrt_nonneg _
  have hM2 : M ^ 2 = 100000 / twinC := by
    rw [hM]
    exact Real.sq_sqrt (by positivity)
  refine ⟨Real.exp (max M 1), fun x hx => ?_⟩
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog : max M 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (max M 1)) hx
    rwa [Real.log_exp] at h
  have hMle : M ≤ Real.log x := le_trans (le_max_left M 1) hlog
  have h1le : (1 : ℝ) ≤ Real.log x := le_trans (le_max_right M 1) hlog
  have hlpos : 0 < Real.log x := lt_of_lt_of_le zero_lt_one h1le
  have hsq : M ^ 2 ≤ Real.log x ^ 2 := by
    exact pow_le_pow_left₀ hM0 hMle 2
  have hsq' : 100000 / twinC ≤ Real.log x ^ 2 := by
    rwa [hM2] at hsq
  have hR : (1 / 100000 : ℝ) * twinC = 1 / (100000 / twinC) := by
    field_simp [ht.ne']
  rw [hR]
  exact one_div_le_one_div_of_le (by positivity : 0 < (100000 : ℝ) / twinC) hsq'

/-- LEAF. Step three of the upper bound: for every real `x ≥ 2`, `PiX x`
dominates its leading factor `twinC * x / (log x)^2`. -/
theorem leaf_twin_upper_pix_lower (x : ℝ) (hx : 2 ≤ x) :
    twinC * x / Real.log x ^ 2 ≤ PiX x := by
  unfold PiX
  have hx1 : (1 : ℝ) < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hbase : 0 ≤ twinC * x / Real.log x ^ 2 := by
    have ht := twinC_pos
    positivity
  have hsplit : 2 * twinC * x / Real.log x ^ 2 =
      2 * (twinC * x / Real.log x ^ 2) := by
    field_simp [hl.ne']
  rw [hsplit]
  linarith

/-- Assembly of the upper bound from the three leaves. -/
theorem wu2004_thm3_split : TwinUpper 3.3996 := by
  obtain ⟨x₀, h₀⟩ := leaf_twin_upper_sieve_bound
  obtain ⟨x₁, h₁⟩ := leaf_twin_upper_inv_log_sq_small
  refine ⟨max x₀ (max x₁ 2), fun x hx => ?_⟩
  have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx₁ : x₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx2 : 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx1 : (1 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx1
  have hstep1 : (π2 x : ℝ) ≤ (3399 / 1000 : ℝ) * PiX x + x / Real.log x ^ 4 :=
    h₀ x hx₀
  have hsmall := h₁ x hx₁
  have hstep3 := leaf_twin_upper_pix_lower x hx2
  have herror : x / Real.log x ^ 4 ≤ (1 / 100000 : ℝ) * PiX x := by
    have hsplit : x / Real.log x ^ 4 =
        (x / Real.log x ^ 2) * (1 / Real.log x ^ 2) := by
      field_simp [hlog.ne']
    rw [hsplit]
    have hfactor : (0 : ℝ) ≤ x / Real.log x ^ 2 := by positivity
    calc
      (x / Real.log x ^ 2) * (1 / Real.log x ^ 2)
          ≤ (x / Real.log x ^ 2) * ((1 / 100000 : ℝ) * twinC) :=
            mul_le_mul_of_nonneg_left hsmall hfactor
      _ = (1 / 100000 : ℝ) * (twinC * x / Real.log x ^ 2) := by
            field_simp [hlog.ne']
      _ ≤ (1 / 100000 : ℝ) * PiX x :=
            mul_le_mul_of_nonneg_left hstep3 (by norm_num)
  calc
    (π2 x : ℝ) ≤ (3399 / 1000 : ℝ) * PiX x + x / Real.log x ^ 4 := hstep1
    _ ≤ (3399 / 1000 : ℝ) * PiX x + (1 / 100000 : ℝ) * PiX x := by linarith
    _ = (339901 / 100000 : ℝ) * PiX x := by ring
    _ ≤ 3.3996 * PiX x := by
        have hle : (339901 / 100000 : ℝ) ≤ 3.3996 := by norm_num
        exact mul_le_mul_of_nonneg_right hle (PiX_nonneg (by linarith))
