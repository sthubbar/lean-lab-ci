/-
Split of `Wu2004Thm5` into six leaf estimates: short-interval sieve lower bounds
for the Goldbach and twin sequences with shifted main constants and explicit
`N ^ θ / (log N) ^ 4` errors, two elementary logarithm growth estimates, and two
pointwise lower comparisons of `Ξ` and `PiShort` with their leading twin-series
factors. Combining the leaves absorbs each error term into the constant.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Statements

open Finset
open scoped ArithmeticFunction.Omega

noncomputable section
namespace LeanLab.ChenDoubleSieve

open LeanLab.ChenExplicit (twinC twinC_pos ChenAbove)

/-- LEAF. Step one of the short-interval Goldbach lower bound: the double sieve
estimate for all sufficiently large even `N`, with main constant `0.0121` and
the explicit substitution error `N ^ θ / (log N) ^ 4`. -/
theorem leaf_d12short_sieve_bound :
    ∀ α : ℝ, 0 < α → α < 1 → ∀ θ : ℝ, (971 / 1000 : ℝ) ≤ θ → θ < 1 →
      ∃ N₀ : ℕ, ∀ N : ℕ, Even N → N₀ ≤ N →
        (121 / 10000 : ℝ) * Ξ N θ - (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 4 ≤
          (D12short α θ N : ℝ) := by
  sorry

/-- LEAF. Step two of the short-interval Goldbach lower bound: the elementary
logarithm growth estimate that for all sufficiently large natural `N`,
`1 / (log N)^2` is at most `(1 / 10000) * twinC`. -/
theorem leaf_d12short_inv_log_sq_small :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      1 / Real.log (N : ℝ) ^ 2 ≤ (1 / 10000 : ℝ) * twinC := by
  have htw : 0 < twinC := twinC_pos
  have hcpos : 0 < Real.sqrt (10000 / twinC) := Real.sqrt_pos.mpr (by positivity)
  have hev := Real.tendsto_log_atTop.eventually
    (Filter.eventually_ge_atTop (Real.sqrt (10000 / twinC)))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn⟩ := exists_nat_gt a
  refine ⟨n, fun N hN => ?_⟩
  have hNr : a ≤ (N : ℝ) := (le_of_lt hn).trans (by exact_mod_cast hN)
  have hge : Real.sqrt (10000 / twinC) ≤ Real.log (N : ℝ) := ha (N : ℝ) hNr
  have hsq : (Real.sqrt (10000 / twinC)) ^ 2 ≤ Real.log (N : ℝ) ^ 2 := by
    nlinarith [hge, hcpos]
  have hsqpos : 0 < (Real.sqrt (10000 / twinC)) ^ 2 := by positivity
  have hle : 1 / Real.log (N : ℝ) ^ 2 ≤ 1 / (Real.sqrt (10000 / twinC)) ^ 2 :=
    one_div_le_one_div_of_le hsqpos hsq
  have hc2 : (Real.sqrt (10000 / twinC)) ^ 2 = 10000 / twinC :=
    Real.sq_sqrt (by positivity)
  rw [hc2] at hle
  have heq : 1 / (10000 / twinC) = (1 / 10000 : ℝ) * twinC := by
    field_simp [htw.ne']
  rw [heq] at hle
  exact hle

/-- LEAF. Step three of the short-interval Goldbach lower bound: for every
`N ≥ 2` and real `θ`, `Ξ N θ` dominates its leading twin-prime factor
`twinC * N ^ θ / (log N)^2`. -/
theorem leaf_d12short_xi_lower (N : ℕ) (hN : 2 ≤ N) (θ : ℝ) :
    twinC * (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2 ≤ Ξ N θ := by
  unfold Ξ CN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hlogpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hof : 1 ≤ oddFactor N := oddFactor_one_le N
  have hfactor : 0 ≤ (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2 :=
    div_nonneg (Real.rpow_pos_of_pos hNpos θ).le (sq_nonneg _)
  calc
    twinC * (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2
        = (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2 * twinC := by ring
    _ ≤ (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2 * (oddFactor N * twinC) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left twinC_pos.le hof) hfactor

/-- LEAF. Step one of the short-interval twin lower bound: the sieve estimate
for all sufficiently large real `x`, with main constant `0.0061` and the
explicit substitution error `x ^ θ / (log x)^4`. -/
theorem leaf_pi12short_sieve_bound :
    ∀ θ : ℝ, (971 / 1000 : ℝ) ≤ θ → θ < 1 →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
        (61 / 10000 : ℝ) * PiShort x θ - x ^ θ / Real.log x ^ 4 ≤
          (π12short θ x : ℝ) := by
  sorry

/-- LEAF. Step two of the short-interval twin lower bound: the elementary
logarithm growth estimate that for all sufficiently large real `x`,
`1 / (log x)^2` is at most `(2 / 10000) * twinC`. -/
theorem leaf_pi12short_inv_log_sq_small :
    ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
      1 / Real.log x ^ 2 ≤ (2 / 10000 : ℝ) * twinC := by
  have htw : 0 < twinC := twinC_pos
  have hcpos : 0 < Real.sqrt (10000 / (2 * twinC)) :=
    Real.sqrt_pos.mpr (by positivity)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop (Real.sqrt (10000 / (2 * twinC)))))
  refine ⟨x₁, fun x hx => ?_⟩
  have hge : Real.sqrt (10000 / (2 * twinC)) ≤ Real.log x := hx₁ x hx
  have hsq : (Real.sqrt (10000 / (2 * twinC))) ^ 2 ≤ Real.log x ^ 2 := by
    nlinarith [hge, hcpos]
  have hsqpos : 0 < (Real.sqrt (10000 / (2 * twinC))) ^ 2 := by positivity
  have hle : 1 / Real.log x ^ 2 ≤ 1 / (Real.sqrt (10000 / (2 * twinC))) ^ 2 :=
    one_div_le_one_div_of_le hsqpos hsq
  have hc2 : (Real.sqrt (10000 / (2 * twinC))) ^ 2 = 10000 / (2 * twinC) :=
    Real.sq_sqrt (by positivity)
  rw [hc2] at hle
  have heq : 1 / (10000 / (2 * twinC)) = (2 / 10000 : ℝ) * twinC := by
    field_simp [htw.ne']
  rw [heq] at hle
  exact hle

/-- LEAF. Step three of the short-interval twin lower bound: for every real
`x ≥ 2` and real `θ`, `PiShort x θ` dominates twice its leading twin-prime
factor `twinC * x ^ θ / (log x)^2`. -/
theorem leaf_pi12short_pishort_lower (x : ℝ) (hx : 2 ≤ x) (θ : ℝ) :
    2 * (twinC * x ^ θ / Real.log x ^ 2) ≤ PiShort x θ := by
  unfold PiShort
  apply le_of_eq
  ring

/-- Assembly of `Wu2004Thm5` from the six leaves. -/
theorem wu2004_thm5_split : Wu2004Thm5 := by
  intro α hα hα1 θ hθ hθ1
  constructor
  · obtain ⟨N₀, h₀⟩ := leaf_d12short_sieve_bound α hα hα1 θ hθ hθ1
    obtain ⟨N₁, h₁⟩ := leaf_d12short_inv_log_sq_small
    refine ⟨max N₀ (max N₁ 2), fun N hEven hN => ?_⟩
    have hN₀ : N₀ ≤ N := (le_max_left _ _).trans hN
    have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    have hlog : 0 < Real.log (N : ℝ) := Real.log_pos hN1
    have hstep1 := h₀ N hEven hN₀
    have hsmall := h₁ N hN₁
    have hxi := leaf_d12short_xi_lower N hN2 θ
    have hfactor : (0 : ℝ) ≤ (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2 :=
      div_nonneg (Real.rpow_pos_of_pos hNpos θ).le (sq_nonneg _)
    have hsplit : (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 4 =
        ((N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2) * (1 / Real.log (N : ℝ) ^ 2) := by
      field_simp [hlog.ne']
    have herror : (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 4 ≤
        (1 / 10000 : ℝ) * Ξ N θ := by
      rw [hsplit]
      calc
        ((N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2) * (1 / Real.log (N : ℝ) ^ 2)
            ≤ ((N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2) *
                ((1 / 10000 : ℝ) * twinC) :=
              mul_le_mul_of_nonneg_left hsmall hfactor
        _ = (1 / 10000 : ℝ) * (twinC * (N : ℝ) ^ θ / Real.log (N : ℝ) ^ 2) := by
              field_simp [hlog.ne']
        _ ≤ (1 / 10000 : ℝ) * Ξ N θ :=
              mul_le_mul_of_nonneg_left hxi (by norm_num)
    have hmain :
        (121 / 10000 : ℝ) * Ξ N θ - (1 / 10000 : ℝ) * Ξ N θ ≤
          (D12short α θ N : ℝ) := by
      linarith [hstep1, herror]
    have hcoef : (12 / 1000 : ℝ) * Ξ N θ =
        (121 / 10000 : ℝ) * Ξ N θ - (1 / 10000 : ℝ) * Ξ N θ := by
      have hc : (12 / 1000 : ℝ) = (121 / 10000 : ℝ) - (1 / 10000 : ℝ) := by norm_num
      rw [hc]
      ring
    rw [hcoef]
    exact hmain
  · obtain ⟨x₀, h₀⟩ := leaf_pi12short_sieve_bound θ hθ hθ1
    obtain ⟨x₁, h₁⟩ := leaf_pi12short_inv_log_sq_small
    refine ⟨max x₀ (max x₁ 2), fun x hx => ?_⟩
    have hx₀ : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx₁ : x₁ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
    have hx2 : 2 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
    have hxpos : (0 : ℝ) < x := by linarith
    have hx1 : (1 : ℝ) < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hstep1 := h₀ x hx₀
    have hsmall := h₁ x hx₁
    have hpilower := leaf_pi12short_pishort_lower x hx2 θ
    have hfactor : (0 : ℝ) ≤ x ^ θ / Real.log x ^ 2 :=
      div_nonneg (Real.rpow_pos_of_pos hxpos θ).le (sq_nonneg _)
    have hsplit : x ^ θ / Real.log x ^ 4 =
        (x ^ θ / Real.log x ^ 2) * (1 / Real.log x ^ 2) := by
      field_simp [hlog.ne']
    have herror : x ^ θ / Real.log x ^ 4 ≤ (1 / 10000 : ℝ) * PiShort x θ := by
      rw [hsplit]
      calc
        (x ^ θ / Real.log x ^ 2) * (1 / Real.log x ^ 2)
            ≤ (x ^ θ / Real.log x ^ 2) * ((2 / 10000 : ℝ) * twinC) :=
              mul_le_mul_of_nonneg_left hsmall hfactor
        _ = (1 / 10000 : ℝ) * (2 * (twinC * x ^ θ / Real.log x ^ 2)) := by
              field_simp [hlog.ne']
        _ ≤ (1 / 10000 : ℝ) * PiShort x θ :=
              mul_le_mul_of_nonneg_left hpilower (by norm_num)
    have hmain :
        (61 / 10000 : ℝ) * PiShort x θ - (1 / 10000 : ℝ) * PiShort x θ ≤
          (π12short θ x : ℝ) := by
      linarith [hstep1, herror]
    have hcoef : (6 / 1000 : ℝ) * PiShort x θ =
        (61 / 10000 : ℝ) * PiShort x θ - (1 / 10000 : ℝ) * PiShort x θ := by
      have hc : (6 / 1000 : ℝ) = (61 / 10000 : ℝ) - (1 / 10000 : ℝ) := by norm_num
      rw [hc]
      ring
    rw [hcoef]
    exact hmain

end LeanLab.ChenDoubleSieve
