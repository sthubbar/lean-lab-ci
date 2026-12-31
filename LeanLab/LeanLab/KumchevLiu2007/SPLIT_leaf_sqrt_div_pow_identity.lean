import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_support_exponent_gap_t13516

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

/-- LEAF. Step 1: for a positive real Y, the square root of Y equals Y raised to the one fourth power times Y raised to the one fourth power. -/
theorem leaf_sqrt_root_mul_root (Y : ℝ) (hY : 0 < Y) :
    Real.sqrt Y = Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
  have h : (1 / 4 : ℝ) + (1 / 4 : ℝ) = (1 / 2 : ℝ) := by norm_num
  have hpow : Y ^ (1 / 2 : ℝ) = Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) := by
    simpa [h] using Real.rpow_add Y (1 / 4) (1 / 4)
  simpa [Real.sqrt_eq_rpow] using hpow

/-- LEAF. Step 2: for every real P, the negative integer power P to the minus two equals the inverse of P squared. -/
theorem leaf_zpow_neg_two_eq_inv_sq (P : ℝ) :
    P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by
  simpa using zpow_neg_two P

/-- LEAF. Step 3: for all reals a, b and c, dividing a by b times the inverse of c equals dividing a by b and then multiplying by c. -/
theorem leaf_div_mul_inv_eq_div_mul (a b c : ℝ) :
    a / (b * c⁻¹) = a / b * c := by
  field_simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- LEAF. Step 4: for a positive real Y, the square root of Y divided by Y raised to the one fourth power equals Y raised to the one fourth power. -/
theorem leaf_sqrt_div_root (Y : ℝ) (hY : 0 < Y) :
    Real.sqrt Y / Y ^ (1 / 4 : ℝ) = Y ^ (1 / 4 : ℝ) := by
  have h := leaf_sqrt_root_mul_root Y hY
  calc
    Real.sqrt Y / Y ^ (1 / 4 : ℝ)
        = (Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ)) / Y ^ (1 / 4 : ℝ) := by simpa [h]
    _ = Y ^ (1 / 4 : ℝ) := by
      field_simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

/-- Assembly theorem: the square-root quotient identity proved from the four LEAF lemmas above with no sorry. -/
theorem leaf_sqrt_div_pow_identity_split (Y P : ℝ) (hY : 0 < Y) :
    Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) =
      Y ^ (1 / 4 : ℝ) * P ^ 2 := by
  rw [leaf_zpow_neg_two_eq_inv_sq P]
  rw [leaf_div_mul_inv_eq_div_mul (Real.sqrt Y) (Y ^ (1 / 4 : ℝ)) (P ^ 2)]
  rw [leaf_sqrt_div_root Y hY]

end

end LeanLab.KumchevLiu2007.BlockSplit628
