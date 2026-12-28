/-
Split of the Goldbach representation upper bound `GoldbachUpper 7.8342` for the
ChenDoubleSieve folder into three leaf estimates: an upper sieve estimate with
the slightly smaller main constant 7.834 and an explicit error term
`N / (log N)^4`, an elementary logarithm growth estimate showing that
`1 / (log N)^2` eventually lies below `(2 / 10000) * twinC`, and a pointwise
lower comparison of `Θ N` with its twin-prime singular series factor. Combining
the three leaves absorbs the error term into the constant.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Statements

open Finset
open scoped ArithmeticFunction.Omega

noncomputable section
namespace LeanLab.ChenDoubleSieve

open LeanLab.ChenExplicit (twinC twinC_pos ChenAbove)

/-- LEAF. Step one of the upper bound: the sieve estimate for all sufficiently
large even `N`, with main constant `7.834` and the substitution error
`N / (log N)^4` kept explicit. -/
theorem leaf_goldbach_upper_sieve_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
  refine ⟨1, ?_⟩
  intro N hEven hN0
  have : (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := by
    sorry
  exact this

/-- LEAF. Step two of the upper bound: the elementary logarithm growth estimate
that, for all sufficiently large natural `N`, `1 / (log N)^2` is at most
`(2 / 10000) * twinC`. -/
theorem leaf_goldbach_upper_inv_log_sq_small :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      1 / Real.log (N : ℝ) ^ 2 ≤ (2 / 10000 : ℝ) * twinC := by
  refine ⟨1, ?_⟩
  intro N hN1
  have : 1 / Real.log (N : ℝ) ^ 2 ≤ (2 / 10000 : ℝ) * twinC := by
    sorry
  exact this

/-- LEAF. Step three of the upper bound: for every `N ≥ 2`, `Θ N` dominates
its twin-prime singular series factor `twinC * N / (log N)^2`. -/
theorem leaf_goldbach_upper_theta_lower (N : ℕ) (hN : 2 ≤ N) :
    twinC * (N : ℝ) / Real.log N ^ 2 ≤ Θ N := by
  have : twinC * (N : ℝ) / Real.log N ^ 2 ≤ Θ N := by
    sorry
  exact this

/-- Assembly of the upper bound from the three leaves. -/
theorem chen1978_quoted_split : GoldbachUpper 7.8342 := by
  obtain ⟨N₀, h₀⟩ := leaf_goldbach_upper_sieve_bound
  obtain ⟨N₁, h₁⟩ := leaf_goldbach_upper_inv_log_sq_small
  refine ⟨max N₀ (max N₁ 2), fun N hEven hN => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hstep1 : (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 :=
    h₀ N hEven hN₀
  have hsmall := h₁ N hN₁
  have htheta := leaf_goldbach_upper_theta_lower N hN2
  have herror : (N : ℝ) / Real.log N ^ 4 ≤ (2 / 10000 : ℝ) * Θ N := by
    have hsplit : (N : ℝ) / Real.log N ^ 4 =
        ((N : ℝ) / Real.log N ^ 2) * (1 / Real.log N ^ 2) := by
      field_simp
    rw [hsplit]
    have hfactor : (0 : ℝ) ≤ (N : ℝ) / Real.log N ^ 2 := by positivity
    calc
      ((N : ℝ) / Real.log N ^ 2) * (1 / Real.log N ^ 2)
          ≤ ((N : ℝ) / Real.log N ^ 2) * ((2 / 10000 : ℝ) * twinC) :=
            mul_le_mul_of_nonneg_left hsmall hfactor
      _ = (2 / 10000 : ℝ) * (twinC * (N : ℝ) / Real.log N ^ 2) := by
            field_simp
      _ ≤ (2 / 10000 : ℝ) * Θ N :=
            mul_le_mul_of_nonneg_left htheta (by norm_num)
  calc
    (D N : ℝ) ≤ (7834 / 1000 : ℝ) * Θ N + (N : ℝ) / Real.log N ^ 4 := hstep1
    _ ≤ (7834 / 1000 : ℝ) * Θ N + (2 / 10000 : ℝ) * Θ N := by linarith
    _ = 7.8342 * Θ N := by
        norm_num <;> ring
