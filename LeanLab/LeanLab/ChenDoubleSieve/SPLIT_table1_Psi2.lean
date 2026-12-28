/-
Split of the four Table 1 lower bounds for Psi2. For each of the four parameter rows the
estimate separates into two pieces: a bound on the three J integrals and the two K
integrals, which involves only the fixed rational parameters, and a bound on the sum of
the thirteen I2 terms. The assembly adds the two pieces row by row and then performs the
finite case split over the four rows.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ChenDoubleSieve.Burst4Split

noncomputable section
open Real Set MeasureTheory
namespace LeanLab.ChenDoubleSieve.Burst4Split
open Wu04Functional

/-- LEAF. Row 1 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 1. -/
theorem leaf_table1_Psi2_scalar_row0 :
    (0.015826357 : ℝ) + 2 / 5 * (70617826659731 / 885780500000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 0).sp - 1) - 2 / 5 * J 2 ((tableParams 0).k1 - 1) -
        1 / 5 * J 2 ((tableParams 0).k2 - 1) +
        1 / 5 * K (tableParams 0).sp (1 - 1 / (tableParams 0).s) (1 - 1 / (tableParams 0).sp) +
        1 / 5 * K (tableParams 0).k1 (1 - 1 / (tableParams 0).k3) (1 - 1 / (tableParams 0).k1) := by
  sorry

/-- LEAF. Row 1 I2 sum step. The sum of the thirteen I2 terms of row 1 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row0 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 0) j ≤ (70617826659731 / 885780500000000 : ℝ) := by
  sorry

/-- LEAF. Row 2 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 2. -/
theorem leaf_table1_Psi2_scalar_row1 :
    (0.015247971 : ℝ) + 2 / 5 * (14142319035748283 / 222053833500000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 1).sp - 1) - 2 / 5 * J 2 ((tableParams 1).k1 - 1) -
        1 / 5 * J 2 ((tableParams 1).k2 - 1) +
        1 / 5 * K (tableParams 1).sp (1 - 1 / (tableParams 1).s) (1 - 1 / (tableParams 1).sp) +
        1 / 5 * K (tableParams 1).k1 (1 - 1 / (tableParams 1).k3) (1 - 1 / (tableParams 1).k1) := by
  sorry

/-- LEAF. Row 2 I2 sum step. The sum of the thirteen I2 terms of row 2 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row1 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 1) j ≤ (14142319035748283 / 222053833500000000 : ℝ) := by
  sorry

/-- LEAF. Row 3 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 3. -/
theorem leaf_table1_Psi2_scalar_row2 :
    (0.013898757 : ℝ) + 2 / 5 * (51245049 / 1000000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 2).sp - 1) - 2 / 5 * J 2 ((tableParams 2).k1 - 1) -
        1 / 5 * J 2 ((tableParams 2).k2 - 1) +
        1 / 5 * K (tableParams 2).sp (1 - 1 / (tableParams 2).s) (1 - 1 / (tableParams 2).sp) +
        1 / 5 * K (tableParams 2).k1 (1 - 1 / (tableParams 2).k3) (1 - 1 / (tableParams 2).k1) := by
  sorry

/-- LEAF. Row 3 I2 sum step. The sum of the thirteen I2 terms of row 3 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 2) j ≤ (51245049 / 1000000000 : ℝ) := by
  sorry

/-- LEAF. Row 4 scalar step. The three J integrals contribute upper bounds and the two
K integrals contribute lower bounds, so their weighted combination is at least the target
value plus two fifths of the I2 sum budget of row 4. -/
theorem leaf_table1_Psi2_scalar_row3 :
    (0.011776059 : ℝ) + 2 / 5 * (32262113 / 1000000000 : ℝ) ≤
      -2 / 5 * J 2 ((tableParams 3).sp - 1) - 2 / 5 * J 2 ((tableParams 3).k1 - 1) -
        1 / 5 * J 2 ((tableParams 3).k2 - 1) +
        1 / 5 * K (tableParams 3).sp (1 - 1 / (tableParams 3).s) (1 - 1 / (tableParams 3).sp) +
        1 / 5 * K (tableParams 3).k1 (1 - 1 / (tableParams 3).k3) (1 - 1 / (tableParams 3).k1) := by
  sorry

/-- LEAF. Row 4 I2 sum step. The sum of the thirteen I2 terms of row 4 is at most the
rational budget implied by the thirteen upper bounds on its interval domains. -/
theorem leaf_table1_Psi2_i2sum_row3 {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∑ j : Fin 13, I2 ω (tableParams 3) j ≤ (32262113 / 1000000000 : ℝ) := by
  sorry

/-- Assembly. Unfolding Psi2, the scalar estimate and the I2 sum estimate of each row
give the row inequality by linear arithmetic, and the four rows cover the index type. -/
theorem table1_Psi2_split {ω : ℝ → ℝ} (hω : IsBuchstab ω) :
    ∀ i : Fin 4, tablePsi ⟨i.val, by omega⟩ ≤ Psi2 ω (tableParams i) := by
  have hS0 := leaf_table1_Psi2_scalar_row0
  have hS1 := leaf_table1_Psi2_scalar_row1
  have hS2 := leaf_table1_Psi2_scalar_row2
  have hS3 := leaf_table1_Psi2_scalar_row3
  have hI0 := leaf_table1_Psi2_i2sum_row0 hω
  have hI1 := leaf_table1_Psi2_i2sum_row1 hω
  have hI2 := leaf_table1_Psi2_i2sum_row2 hω
  have hI3 := leaf_table1_Psi2_i2sum_row3 hω
  intro i
  fin_cases i
  · norm_num [tablePsi]
    unfold Psi2
    linarith
  · norm_num [tablePsi]
    unfold Psi2
    linarith
  · norm_num [tablePsi]
    unfold Psi2
    linarith
  · norm_num [tablePsi]
    unfold Psi2
    linarith

end LeanLab.ChenDoubleSieve.Burst4Split
