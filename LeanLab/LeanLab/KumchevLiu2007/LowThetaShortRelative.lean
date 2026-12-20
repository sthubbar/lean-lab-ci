/-
Kumchev and Liu 2007, P0088 arXiv page 5 hypothesis A2.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.DecompF10656
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width

namespace LeanLab.KumchevLiu2007.Task768e

open Real Filter Asymptotics Task556a BlockSplit628
open scoped Topology

/-- P0088 page 5 hypothesis A2.2. Counting supplies the short relative
windows on the whole low-theta slice. -/
theorem low_theta_short_relative_square_energy (B ε η : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        ∀ χ : DirichletCharacter ℂ q, ∀ δ : ℝ, 0 ≤ δ →
          let Y := windowY X ε
          let P := Real.log X ^ B
          let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
          δ * Y ≤ Y ^ (3 / 5 : ℝ) →
            relativeSquareEnergy Y δ
              (squareCharacterCoefficient χ (roughWeight z) (fun m => (f2Weight z (m : ℝ) : ℂ))) ≤
              36 * ((q : ℝ) * (H / P)) ^ 2 * P ^ (-4 : ℤ) := by
  classical
  obtain ⟨X9, h9⟩ := LEAF_L9_parameters hB hε hε' hη
  have hsmall := (isLittleO_log_rpow_rpow_atTop (B * 5) (by norm_num : (0 : ℝ) < 7 / 288)).bound
    (by norm_num : (0 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop X9, eventually_ge_atTop (16 : ℝ),
    blockSquareWidth_eventually B ε hB hε, hsmall] with X hX9 hX16 hwidth hXpow
  intro H hlo _ q hq _ χ δ hδ
  dsimp only
  intro hshort
  let Y := windowY X ε
  let P := Real.log X ^ B
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let W := (q : ℝ) * (H / P)
  obtain ⟨hL, hP, _, _, _, hz, hP4, _, _, _⟩ := h9 X hX9
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hP0 : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hY4 : 4 ≤ Y := by
    calc
      _ = Real.sqrt 16 := by norm_num
      _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hX16
      _ ≤ Y := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hzsq : z ^ 2 ≤ Real.sqrt Y / 2 := by
    have hzform : z ^ 2 = Real.sqrt Y / P ^ 4 := by
      dsimp only [z]
      rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hY0.le,
        Real.sqrt_eq_rpow, show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num,
        zpow_neg, zpow_ofNat, inv_pow, ← pow_mul]
      norm_num [div_eq_mul_inv]
    rw [hzform]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hP4
  have hL0 : 0 < Real.log X := by linarith
  have hP5 : P ^ 5 ≤ Y ^ (1 / 24 : ℝ) := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at hXpow
    calc
      P ^ 5 = Real.log X ^ (B * 5) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
      _ ≤ X ^ (7 / 288 : ℝ) := hXpow
      _ ≤ Y ^ (1 / 24 : ℝ) := by
        change X ^ (7 / 288 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 24 : ℝ)
        rw [← Real.rpow_mul hX0.le]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hH : Y ^ (5 / 8 : ℝ) * P ≤ H := by
    calc
      _ = Y ^ (5 / 8 : ℝ) * P ^ 5 * P ^ (-4 : ℤ) := by
        rw [zpow_neg, zpow_ofNat]
        field_simp
      _ ≤ (Y ^ (5 / 8 : ℝ) * Y ^ (1 / 24 : ℝ)) * P ^ (-4 : ℤ) := by gcongr
      _ ≤ Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) := by
        rw [← Real.rpow_add hY0, show (5 / 8 + 1 / 24 : ℝ) = 2 / 3 by norm_num]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)) (zpow_nonneg hP0.le _)
      _ ≤ H := hlo
  have hQ : Y ^ (5 / 8 : ℝ) ≤ H / P := (le_div_iff₀ hP0).2 hH
  have hW : Y ^ (5 / 8 : ℝ) ≤ W :=
    hQ.trans (le_mul_of_one_le_left ((Real.rpow_nonneg hY0.le _).trans hQ) (by exact_mod_cast hq))
  refine relativeSquareEnergy_short_le hY1 hδ hshort hW hP0 hwidth.2.1 ?_
  intro m hm
  have hRough : ‖roughWeight z m * χ m‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (roughWeight_norm_le_one z m) (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  obtain ⟨hf0, hf⟩ := LEAF_L6_square_side_weight hY4 hP hz hzsq m hm
  have hlogz : 1 ≤ Real.log z := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hz
  have hmodel : ‖(if χ = 1 then (f2Weight z (m : ℝ) : ℂ) else 0)‖ ≤ 2 := by
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg hf0]
      exact hf.trans ((div_le_iff₀ (by linarith : 0 < Real.log z)).2 (by linarith))
    · simp
  change ‖roughWeight z m * χ m - (if χ = 1 then (f2Weight z (m : ℝ) : ℂ) else 0)‖ ≤ 3
  exact (norm_sub_le _ _).trans ((add_le_add hRough hmodel).trans_eq (by norm_num))

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.low_theta_short_relative_square_energy
