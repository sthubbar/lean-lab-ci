import LeanLab.KumchevLiu2007.SemiprimeEnergy858
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.SPLIT_leaf_block_square_semiprime_primitive_energy

/-!
Kumchev and Liu, hypothesis A2.2 and the distinct semiprime contribution.
The finite square count proves the estimate for the small relative widths.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 5 hypothesis A2.2. Bounded coefficients suffice when the
window length is at most the target length divided by P squared. -/
theorem relative_square_energy_le_of_scaled_width {Y δ W P K : ℝ} {c : ℕ → ℂ}
    (hY : 0 < Y) (hδ : 0 ≤ δ) (hP : 0 < P) (hK : 0 ≤ K)
    (hshort : δ * Y ≤ W / P ^ 2) (hscale : Real.sqrt Y * P ^ 2 ≤ W)
    (hc : ∀ m ∈ squareWindow Y, ‖c m‖ ≤ K) :
    relativeSquareEnergy Y δ c ≤ 4 * K ^ 2 * W ^ 2 * P ^ (-4 : ℤ) := by
  let R := Real.sqrt Y
  let L := W / P ^ 2
  have hR : 0 < R := Real.sqrt_pos.mpr hY
  have hRL : R ≤ L := (le_div_iff₀ (pow_pos hP 2)).mpr hscale
  have hpoints (t : ℝ) (ht : t ∈ Set.Icc (Y / 4) Y) :
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t), c m‖ ^ 2 ≤
        (2 * K * L / R) ^ 2 := by
    let T := (squareWindow Y).filter
      (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + δ * t)
    have hcard : (T.card : ℝ) ≤ 2 * L / R := calc
      _ ≤ δ * Y / R + 1 := card_relativeSquares_le hY hδ ht.2
      _ ≤ L / R + L / R :=
        add_le_add (div_le_div_of_nonneg_right hshort hR.le) ((one_le_div hR).mpr hRL)
      _ = _ := by ring
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hn := norm_sum_le_of_le T (fun m hm => hc m (Finset.mem_filter.mp hm).1)
    rw [Finset.sum_const, nsmul_eq_mul] at hn
    calc
      _ ≤ (T.card : ℝ) * K := hn
      _ ≤ (2 * L / R) * K := mul_le_mul_of_nonneg_right hcard hK
      _ = _ := by ring
  have hInt := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (relativeSquareEnergy_integrable Y δ c) intervalIntegrable_const hpoints
  change relativeSquareEnergy Y δ c ≤ _ at hInt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  calc
    _ ≤ (Y - Y / 4) * (2 * K * L / R) ^ 2 := hInt
    _ ≤ Y * (2 * K * L / R) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = R ^ 2 * (2 * K * L / R) ^ 2 := by rw [Real.sq_sqrt hY.le]
    _ = _ := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      dsimp only [L]
      field_simp [hR.ne', hP.ne']
      ring

/-- P0088 page 15, the semiprime contribution to hypothesis A2.2.
The distinct-factor coefficient with the full semiprime correction has
the required energy bound for relative widths at most W over Y P squared. -/
theorem distinct_semiprime_primitive_energy_short (B ε : ℝ) (hB : 0 < B)
    (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      ∀ {q : ℕ} (χ : DirichletCharacter ℂ q),
      ∀ δ : ℝ, 0 ≤ δ → δ * windowY X ε ≤ W / (Real.log X ^ B) ^ 2 →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          64 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨X1, hparams⟩ := S7Dyadic.semiprime_window_diagonal_parameters B ε hB hε
  obtain ⟨X2, hmodel_bound⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  refine ⟨max X1 X2, ?_⟩
  intro X hX W hW q χ δ hδ hwidth
  obtain ⟨_, hY, hP, hmargin⟩ := hparams X ((le_max_left _ _).trans hX)
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hscale : Real.sqrt Y * P ^ 2 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hP (show 2 ≤ (8 : ℕ) by decide)).trans hmargin) (Real.sqrt_nonneg Y)
    _ = Y ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
      norm_num
    _ ≤ W := hW
  have hc (m : ℕ) (hm : m ∈ squareWindow Y) :
      ‖((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
        (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m‖ ≤ 4 := by
    have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    have hmodel : ‖(if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
        1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)‖ ≤ 3 := by
      split_ifs
      · exact hmodel_bound X ((le_max_right _ _).trans hX) m hm
      · simp
    rw [norm_mul]
    have hχ : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    refine (mul_le_mul ((norm_sub_le _ _).trans (show _ ≤ 4 by linarith))
      hχ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
    norm_num
  have h := relative_square_energy_le_of_scaled_width hY0 hδ
    (zero_lt_one.trans_le hP) (by norm_num : (0 : ℝ) ≤ 4) hwidth hscale hc
  rw [show (4 * (4 : ℝ) ^ 2) = 64 by norm_num] at h
  exact h

/-- P0088 page 15, the distinct-prime semiprime estimate from the energy
bound for all semiprimes and the elementary equal-factor bound.
CONDITIONAL ON the full semiprime energy estimate. -/
theorem distinct_semiprime_primitive_energy_of_full (B ε : ℝ) (hB : 0 < B)
    (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18)
    (hFull : type_of% (leaf_block_square_semiprime_primitive_energy B ε hB hε hε')) :
    type_of% (leaf_block_square_distinct_semiprime_primitive_energy B ε hB hBig hε hε') := by
  obtain ⟨C, X1, hC, hfull⟩ := hFull
  obtain ⟨X2, hparams⟩ := S7Dyadic.semiprime_window_diagonal_parameters B ε hB hε
  refine ⟨2 * C + 8, max X1 X2, by positivity, ?_⟩
  intro X hX W hW hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  obtain ⟨_, hY, hP, hmargin⟩ := hparams X ((le_max_right _ _).trans hX)
  let Y := windowY X ε
  let P := Real.log X ^ B
  let w := blockSquareSemiprimeWeight X B ε
  let model (m : ℕ) : ℂ :=
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let f := squareCharacterCoefficient χ w model
  let repeated (m : ℕ) : ℂ := if IsSquare m then -(w m * χ m) else 0
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hW0 : 0 ≤ W := (Real.rpow_nonneg hY0.le _).trans hW
  have hscale : Real.sqrt Y * P ^ 4 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left
        ((pow_le_pow_right₀ hP (show 4 ≤ (8 : ℕ) by decide)).trans hmargin) (Real.sqrt_nonneg Y)
    _ = Y ^ (5 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY0]
      norm_num
    _ ≤ W := hW
  have hc (m : ℕ) (_ : m ∈ squareWindow Y) : ‖-(w m * χ m)‖ ≤ 1 := by
    have hw : ‖w m‖ ≤ 1 := by
      dsimp only [w, blockSquareSemiprimeWeight]
      split_ifs <;> simp
    rw [norm_neg, norm_mul]
    simpa using mul_le_mul hw (DirichletCharacter.norm_le_one χ (m : ZMod q))
      (norm_nonneg _) (show (0 : ℝ) ≤ 1 by norm_num)
  have hrep : relativeSquareEnergy Y δ repeated ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ ≤ 4 * Real.sqrt Y * W :=
      relativeSquareEnergy_square_inputs_le hY hδ.le ((le_div_iff₀ hY0).mp hδhi) hc
    _ ≤ _ := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP0 4)]
      nlinarith only [mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ 4 * W)]
  have hsplit : relativeSquareEnergy Y δ
      (fun m => ((if IsSquare m then 0 else w m) - (if χ = 1 then model m else 0)) * χ m) =
      relativeSquareEnergy Y δ (fun m => f m + repeated m) := by
    apply relativeSquareEnergy_congr
    intro m _
    unfold f
    rw [squareCharacterCoefficient_eq_paper_of_isPrimitive hq χ hχ w model m]
    by_cases hm : IsSquare m
    · simp only [ite_eq_left hm, repeated]
      ring
    · simp [hm, repeated]
  change relativeSquareEnergy Y δ
      (fun m => ((if IsSquare m then 0 else w m) - (if χ = 1 then model m else 0)) * χ m) ≤
      (2 * C + 8) * W ^ 2 * P ^ (-4 : ℤ)
  rw [hsplit]
  have hf := hfull X ((le_max_left _ _).trans hX) W hW hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ f + 2 * relativeSquareEnergy Y δ repeated :=
      relativeSquareEnergy_add_le hY0.le f repeated
    _ ≤ 2 * (C * W ^ 2 * P ^ (-4 : ℤ)) + 2 * (4 * W ^ 2 * P ^ (-4 : ℤ)) := by
      gcongr
    _ = _ := by ring

example :
    let X := (2 : ℝ) ^ (240 : ℕ)
    let Y := windowY X (1 / 6)
    let P := Real.log X
    let W := (2 : ℝ) ^ (120 : ℕ)
    let δ := (2 : ℝ) ^ (-64 : ℤ)
    Y ^ (5 / 8 : ℝ) ≤ W ∧ W ≤ Y * P ^ (-4 : ℤ) ∧ 0 < δ ∧
      Y ^ (3 / 5 : ℝ) ≤ δ * Y ∧ δ * Y ≤ W / P ^ 2 := by
  let X := (2 : ℝ) ^ (240 : ℕ)
  let P := Real.log X
  have hY : windowY X (1 / 6) = (2 : ℝ) ^ (160 : ℕ) := by
    unfold windowY X
    rw [show (7 / 12 + 1 / 6 / 2 : ℝ) = 2 / 3 by norm_num,
      ← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  have hPlog : P = 240 * Real.log 2 := by unfold P X; rw [Real.log_pow]; norm_num
  have hP0 : 0 < P := by rw [hPlog]; exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  have hPmax : P ≤ 256 := by rw [hPlog]; linarith [Real.log_two_lt_d9]
  change ((windowY X (1 / 6)) ^ (5 / 8 : ℝ) ≤ (2 : ℝ) ^ (120 : ℕ)) ∧
    (2 : ℝ) ^ (120 : ℕ) ≤ windowY X (1 / 6) * P ^ (-4 : ℤ) ∧
    0 < (2 : ℝ) ^ (-64 : ℤ) ∧ windowY X (1 / 6) ^ (3 / 5 : ℝ) ≤
      (2 : ℝ) ^ (-64 : ℤ) * windowY X (1 / 6) ∧
    (2 : ℝ) ^ (-64 : ℤ) * windowY X (1 / 6) ≤ (2 : ℝ) ^ (120 : ℕ) / P ^ 2
  rw [hY]
  refine ⟨?_, ?_, by norm_num, ?_, ?_⟩
  · rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  · rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP0 4)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0.le hPmax 4)
      (by norm_num)).trans (by norm_num)
  · rw [← Real.rpow_natCast_mul (by norm_num)]
    norm_num
  · rw [le_div_iff₀ (pow_pos hP0 2)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP0.le hPmax 2)
      (by norm_num)).trans (by norm_num)

end LeanLab.KumchevLiu2007.BlockSplit628
