/-
P0069 Baker Harman Pintz 1997, page 19.
Montgomery Theorem 12.1 and the width of the region from Prachar.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LeanLab.BHP1997.Task891
open Classical Filter
open scoped BigOperators Topology

/-- The large sigma bound in Montgomery 1971, page 98, display 12.10,
implies the power used in P0069 on page 19. -/
theorem montgomery_12_10_bound_le_page19 {base σ : ℝ} (hbase : 1 ≤ base)
    (hσ : 4 / 5 ≤ σ) (hσ1 : σ ≤ 1) :
    base ^ (2 * (1 - σ) / σ) * Real.log base ^ 14 ≤
      base ^ (3 * (1 - σ)) * Real.log base ^ 14 := by
  have hσ0 : 0 < σ := by linarith
  have hσ3 : 2 ≤ 3 * σ := by linarith
  have hgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ1
  have hexp : 2 * (1 - σ) / σ ≤ 3 * (1 - σ) := by
    apply (div_le_iff₀ hσ0).mpr
    calc
      2 * (1 - σ) ≤ (3 * σ) * (1 - σ) := mul_le_mul_of_nonneg_right hσ3 hgap
      _ = 3 * (1 - σ) * σ := by ring
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase hexp)
    (pow_nonneg (Real.log_nonneg hbase) 14)

/-- The exact lab density input from Montgomery 1971, page 98, display 12.10.
Conditional on that printed zero-density bound. -/
theorem montgomery_12_1_of_printed
    (hPrinted : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ),
      2 ≤ T → 4 / 5 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (2 * (1 - σ) / σ) * Real.log ((q : ℝ) * T) ^ 14) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ),
      2 ≤ T → 4 / 5 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → χ.LFunction ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (3 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14 := by
  obtain ⟨C, hC, h⟩ := hPrinted
  refine ⟨C, hC, ?_⟩
  intro q _ T σ hT hσ hσ1 Z hZ
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hbase : (1 : ℝ) ≤ (q : ℝ) * T :=
    one_le_mul_of_one_le_of_one_le hq (by linarith)
  refine (h q T σ hT hσ hσ1 Z hZ).trans ?_
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (montgomery_12_10_bound_le_page19 hbase hσ hσ1) hC.le

/-- At the conductor scale q times x, the classical reciprocal logarithm
is eventually smaller than the zero-free width on P0069 page 19.
This applies the scalar comparison in `Prachar784.classical_height_width_insufficient`
uniformly in the modulus. -/
theorem classical_zero_free_width_lt_page19 {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      c / Real.log ((q : ℝ) * x) < ε / Real.log x ^ (4 / 5 : ℝ) := by
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).eventually_gt_atTop (c / ε)
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually hpow]
    with x hx hxp
  intro q hq
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL : 0 < Real.log x := Real.log_pos hx
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlarger := Real.log_le_log hx0 (le_mul_of_one_le_left hx0.le hq1)
  refine (div_le_div_of_nonneg_left hc hL hlarger).trans_lt ?_
  have hwidth : c < ε * Real.log x ^ (1 / 5 : ℝ) := by
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hxp
  apply (div_lt_div_iff₀ hL (Real.rpow_pos_of_pos hL _)).mpr
  calc
    _ < (ε * Real.log x ^ (1 / 5 : ℝ)) * Real.log x ^ (4 / 5 : ℝ) :=
      mul_lt_mul_of_pos_right hwidth (Real.rpow_pos_of_pos hL _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hL]; norm_num

end LeanLab.BHP1997.Task891
