/-
Split of the logarithmic threshold leaf for P06 Theorem 6.5 upper estimate.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.SPLIT_leaf_P06_theorem65_upper

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
namespace P06

/-- LEAF. Zero constant case: for a vanishing constant the scaled logarithmic
kernel is zero at every scale, hence below every positive tolerance. -/
theorem leaf_P06_log_threshold_zero_case (η : ℝ) (hη : 0 < η) :
    ∀ X : ℕ, |(0 : ℝ)| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100 ≤ η := by
  sorry

/-- LEAF. Logarithmic growth: for every real threshold the natural logarithm
of a sufficiently large natural number exceeds that threshold. -/
theorem leaf_P06_log_threshold_log_eventually_ge (B : ℝ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → B ≤ Real.log X := by
  sorry

/-- LEAF. Threshold constant lower bound: the quantity formed from the
constant magnitude and the tolerance is at least one. -/
theorem leaf_P06_log_threshold_constant_ge_one (Cst η : ℝ) (hη : 0 < η) :
    1 ≤ |Cst| / η + 1 := by
  sorry

/-- LEAF. Threshold constant domination: the tolerance times the threshold
constant dominates the constant magnitude. -/
theorem leaf_P06_log_threshold_constant_bound (Cst η : ℝ) (hη : 0 < η) :
    |Cst| ≤ η * (|Cst| / η + 1) := by
  sorry

/-- LEAF. Exponent reduction: for a positive base the ratio of the
three-halves power to the hundredth power equals the reciprocal of the
ninety-seven-halves power. -/
theorem leaf_P06_log_threshold_power_identity (x : ℝ) (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) / x ^ 100 = (x ^ ((197 : ℝ) / 2))⁻¹ := by
  sorry

/-- LEAF. Power domination: for a base at least one, the ninety-seven-halves
power is at least the base itself. -/
theorem leaf_P06_log_threshold_power_ge (x : ℝ) (hx : 1 ≤ x) :
    x ≤ x ^ ((197 : ℝ) / 2) := by
  sorry

/-- LEAF. Reciprocal comparison: for a positive threshold, reciprocal is
antitone on the range above the threshold. -/
theorem leaf_P06_log_threshold_inv_le (B y : ℝ) (hB : 0 < B) (hyB : B ≤ y) :
    y⁻¹ ≤ B⁻¹ := by
  sorry

/-- Assembly of the logarithmic threshold from the zero constant case, the
logarithmic growth estimate, the threshold constant, the exponent reduction,
the power domination and the reciprocal comparison. -/
theorem leaf_P06_theorem65_upper_log_threshold_split
    (Cst η : ℝ) (hη : 0 < η) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      |Cst| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100 ≤ η := by
  by_cases hC : Cst = 0
  · refine ⟨0, fun X _ => ?_⟩
    simpa [hC] using leaf_P06_log_threshold_zero_case η hη X
  · have hB1 := leaf_P06_log_threshold_constant_ge_one Cst η hη
    have hCstle := leaf_P06_log_threshold_constant_bound Cst η hη
    have hBpos : 0 < |Cst| / η + 1 := lt_of_lt_of_le zero_lt_one hB1
    obtain ⟨X₀, hX₀⟩ :=
      leaf_P06_log_threshold_log_eventually_ge (|Cst| / η + 1)
    refine ⟨X₀, fun X hX => ?_⟩
    have hlogB : |Cst| / η + 1 ≤ Real.log X := hX₀ X hX
    have hlog1 : (1 : ℝ) ≤ Real.log X := hB1.trans hlogB
    have hlogpos : 0 < Real.log X := lt_of_lt_of_le zero_lt_one hlog1
    have hpow : Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100 =
        (Real.log X ^ ((197 : ℝ) / 2))⁻¹ :=
      leaf_P06_log_threshold_power_identity _ hlogpos
    have hge : Real.log X ≤ Real.log X ^ ((197 : ℝ) / 2) :=
      leaf_P06_log_threshold_power_ge _ hlog1
    have hBigB : |Cst| / η + 1 ≤ Real.log X ^ ((197 : ℝ) / 2) :=
      hlogB.trans hge
    have hinv : (Real.log X ^ ((197 : ℝ) / 2))⁻¹ ≤ (|Cst| / η + 1)⁻¹ :=
      leaf_P06_log_threshold_inv_le _ _ hBpos hBigB
    have hCstnonneg : 0 ≤ |Cst| := abs_nonneg Cst
    have hfactor : |Cst| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100
        = |Cst| * (Real.log X ^ ((197 : ℝ) / 2))⁻¹ := by
      calc
        |Cst| * Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100
            = |Cst| * (Real.log X ^ ((3 : ℝ) / 2) / Real.log X ^ 100) := by ring
        _ = |Cst| * (Real.log X ^ ((197 : ℝ) / 2))⁻¹ := by rw [hpow]
    rw [hfactor]
    calc
      |Cst| * (Real.log X ^ ((197 : ℝ) / 2))⁻¹
          ≤ |Cst| * (|Cst| / η + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv hCstnonneg
      _ ≤ η * (|Cst| / η + 1) * (|Cst| / η + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right hCstle (inv_nonneg.mpr hBpos.le)
      _ = η := by
            rw [mul_assoc, mul_inv_cancel₀ hBpos.ne', mul_one]

end P06
end LeanLab.Teravainen2016
