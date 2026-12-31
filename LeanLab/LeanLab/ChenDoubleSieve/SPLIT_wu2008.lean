/-
Split of the Chen lower bound `ChenLower 0.899` into three leaf estimates:
a lower sieve estimate with the slightly larger main constant `0.8991` and an explicit
error term `N / (log N)^4`, an elementary logarithm growth estimate showing that
`1 / (log N)^2` eventually lies below `(1 / 10000) * twinC`, and a pointwise
lower comparison of `Theta N` with its twin-prime singular series factor. Combining
the three leaves absorbs the error term into the constant.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Statements

open Finset
open scoped ArithmeticFunction.Omega

noncomputable section
namespace LeanLab.ChenDoubleSieve

open LeanLab.ChenExplicit (twinC twinC_pos ChenAbove)

/-- LEAF. Step one of the lower bound: the double sieve applied to the
Goldbach sequence, for all sufficiently large even `N`, with main constant
`0.8991` and the substitution error `N / (log N)^4` kept explicit. This is the
analytic core of the bound: the weighted sieve combination of the prime and
almost-prime terms with the printed kappa and sigma choices, with the `o(1)`
remainder absorbed into the explicit error. -/
theorem leaf_wu2008_sieve_bound :
    ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
      (8991 / 10000 : ℝ) * Θ N - (N : ℝ) / Real.log N ^ 4 ≤ (D12 N : ℝ) := by
  sorry

/-- LEAF. Step two of the lower bound: the elementary logarithm growth
estimate that, for all sufficiently large natural `N`, `1 / (log N)^2` is at most
`(1 / 10000) * twinC`. -/
theorem leaf_wu2008_inv_log_sq_small :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      1 / Real.log (N : ℝ) ^ 2 ≤ (1 / 10000 : ℝ) * twinC := by
  have htw : 0 < twinC := twinC_pos
  let R : ℝ := Real.sqrt (10000 / twinC)
  have hRpos : 0 < R := by
    dsimp [R]
    exact Real.sqrt_pos.mpr (by positivity)
  have hev : ∀ᶠ N : ℕ in Filter.atTop, R ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop R
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N₁, fun N hN => ?_⟩
  have hlogR : R ≤ Real.log (N : ℝ) := hN₁ N hN
  have hlogpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hRpos hlogR
  have hsq : (10000 / twinC : ℝ) ≤ Real.log (N : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (show (0 : ℝ) ≤ 10000 / twinC by positivity)]
    exact pow_le_pow_left₀ hRpos.le hlogR 2
  have hmul : (10000 : ℝ) ≤ Real.log (N : ℝ) ^ 2 * twinC := by
    rw [div_le_iff₀ htw] at hsq
    exact hsq
  have hlog2pos : 0 < Real.log (N : ℝ) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hlogpos)
  rw [div_le_iff₀ hlog2pos]
  calc
    (1 : ℝ) = (1 / 10000 : ℝ) * 10000 := by norm_num
    _ ≤ (1 / 10000 : ℝ) * (Real.log (N : ℝ) ^ 2 * twinC) :=
      mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = (1 / 10000 : ℝ) * twinC * Real.log (N : ℝ) ^ 2 := by ring

/-- LEAF. Step three of the lower bound: for every `N ≥ 2`, `Theta N`
dominates its twin-prime singular series factor `twinC * N / (log N)^2`, because
`oddFactor N ≥ 1`. -/
theorem leaf_wu2008_theta_lower (N : ℕ) (hN : 2 ≤ N) :
    twinC * (N : ℝ) / Real.log N ^ 2 ≤ Θ N := by
  have hof : 1 ≤ oddFactor N := oddFactor_one_le N
  have htw : 0 ≤ twinC := twinC_pos.le
  have hNnonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hprod : twinC * (N : ℝ) ≤ oddFactor N * twinC * (N : ℝ) := by
    calc
      twinC * (N : ℝ) = (1 : ℝ) * (twinC * (N : ℝ)) := by ring
      _ ≤ oddFactor N * (twinC * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hof (mul_nonneg htw hNnonneg)
      _ = oddFactor N * twinC * (N : ℝ) := by ring
  unfold Θ CN
  exact div_le_div_of_nonneg_right hprod (sq_nonneg (Real.log N))

/-- Assembly of the Chen lower bound from the three leaves. -/
theorem wu2008_split : ChenLower 0.899 := by
  obtain ⟨N₀, h₀⟩ := leaf_wu2008_sieve_bound
  obtain ⟨N₁, h₁⟩ := leaf_wu2008_inv_log_sq_small
  refine ⟨max N₀ (max N₁ 2), fun N hEven hN => ?_⟩
  have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hstep1 : (8991 / 10000 : ℝ) * Θ N - (N : ℝ) / Real.log N ^ 4 ≤ (D12 N : ℝ) :=
    h₀ N hEven hN₀
  have hsmall := h₁ N hN₁
  have htheta := leaf_wu2008_theta_lower N hN2
  have herror : (N : ℝ) / Real.log N ^ 4 ≤ (1 / 10000 : ℝ) * Θ N := by
    have hsplit : (N : ℝ) / Real.log N ^ 4 =
        ((N : ℝ) / Real.log N ^ 2) * (1 / Real.log N ^ 2) := by
      field_simp
    rw [hsplit]
    have hfactor : (0 : ℝ) ≤ (N : ℝ) / Real.log N ^ 2 := by positivity
    calc
      ((N : ℝ) / Real.log N ^ 2) * (1 / Real.log N ^ 2)
          ≤ ((N : ℝ) / Real.log N ^ 2) * ((1 / 10000 : ℝ) * twinC) :=
            mul_le_mul_of_nonneg_left hsmall hfactor
      _ = (1 / 10000 : ℝ) * (twinC * (N : ℝ) / Real.log N ^ 2) := by
            field_simp
      _ ≤ (1 / 10000 : ℝ) * Θ N :=
            mul_le_mul_of_nonneg_left htheta (by norm_num)
  have hmain :
      (8991 / 10000 : ℝ) * Θ N - (1 / 10000 : ℝ) * Θ N ≤ (D12 N : ℝ) := by
    linarith [hstep1, herror]
  have hcoef : (0.899 : ℝ) * Θ N =
      (8991 / 10000 : ℝ) * Θ N - (1 / 10000 : ℝ) * Θ N := by
    have hc : (0.899 : ℝ) = (8991 / 10000 : ℝ) - (1 / 10000 : ℝ) := by norm_num
    rw [hc]
    ring
  rw [hcoef]
  exact hmain

end LeanLab.ChenDoubleSieve
