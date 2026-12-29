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
  have htwin : 0 < (2 / 10000 : ℝ) * twinC := by
    have := twinC_pos; norm_num; positivity
  have hsq : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ 2)
      Filter.atTop Filter.atTop := by
    have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ))
        Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Filter.Tendsto (fun x : ℝ => x ^ (2 : ℕ))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (α := ℝ) (by norm_num : (2 : ℕ) ≠ 0)
    exact hpow.comp hlog
  have hinv : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ) ^ 2)⁻¹)
      Filter.atTop (nhds (0 : ℝ)) :=
    hsq.inv_tendsto_atTop
  have hle : ∀ᶠ N : ℕ in Filter.atTop,
      (Real.log (N : ℝ) ^ 2)⁻¹ ≤ (2 / 10000 : ℝ) * twinC := by
    have := hinv.eventually (Iic_mem_nhds htwin)
    simpa [one_div] using this
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hle
  exact ⟨N₁, fun N hN => by simpa [one_div] using hN₁ N hN⟩

/-- LEAF. Step three of the upper bound: for every `N ≥ 2`, `Θ N` dominates
its twin-prime singular series factor `twinC * N / (log N)^2`. -/
theorem leaf_goldbach_upper_theta_lower (N : ℕ) (hN : 2 ≤ N) :
    twinC * (N : ℝ) / Real.log N ^ 2 ≤ Θ N := by
  unfold Θ CN
  have hodd : 1 ≤ oddFactor N := oddFactor_one_le N
  have hlog : 0 < Real.log (N : ℝ) := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    exact Real.log_pos this
  have hA : 0 ≤ twinC * (N : ℝ) / Real.log N ^ 2 := by
    have := twinC_pos; positivity
  calc twinC * (N : ℝ) / Real.log N ^ 2
      = 1 * (twinC * (N : ℝ) / Real.log N ^ 2) := by ring
    _ ≤ oddFactor N * (twinC * (N : ℝ) / Real.log N ^ 2) := by
      exact mul_le_mul_of_nonneg_right hodd hA
    _ = oddFactor N * twinC * (N : ℝ) / Real.log N ^ 2 := by ring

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
