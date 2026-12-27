/-
Split of the target semiprime primitive energy upper estimate into two leaves.
For logarithmic power B above one half the bound is reduced to the nonprincipal
and principal distinct semiprime window energy estimates with the epsilon cap
widened to five sixths. For B at most one half the branch uses the upper sieve
bound already proved in the imported modules.
-/
import LeanLab.KumchevLiu2007.SPLIT_P13_termB

namespace LeanLab.KumchevLiu2007.P13

open Real Complex MeasureTheory Filter Asymptotics LeanLab.KumchevLiu2007 Task556a Task556d
  BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. The nonprincipal distinct semiprime window energy estimate with the epsilon cap widened to five sixths. For B above one half and positive epsilon at most five sixths, a primitive character of conductor at least two has the relative window mean square bound for the distinct semiprime indicator twisted by the character. This is the nonprincipal estimate feeding the large B branch of the assembly. -/
theorem leaf_distinct_semiprime_nonprincipal_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- LEAF. The principal distinct semiprime window energy estimate with the epsilon cap widened to five sixths. For B above one half and positive epsilon at most five sixths, the distinct semiprime indicator minus the smooth integral model has the relative window mean square bound at conductor one. This is the principal estimate feeding the large B branch of the assembly. -/
theorem leaf_distinct_semiprime_principal_energy_wide (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  sorry

/-- Assembly of the distinct semiprime estimate from the nonprincipal and principal estimates. A primitive character of conductor at least two is nonprincipal, so no model is subtracted; at conductor one the character is trivial and the twisted sum is the untwisted defect against the model. -/

private theorem split_distinct_semiprime_energy (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6)
    (hNP : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ))
    (hP : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
            (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C₁, X₁, hC₁, h₁⟩ := hNP
  obtain ⟨C₂, X₂, hC₂, h₂⟩ := hP
  refine ⟨C₁ + C₂, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  have hnn : 0 ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
    mul_nonneg (sq_nonneg _) (logPower_zpow_neg_four_nonneg X B)
  rcases Nat.lt_or_ge q 2 with hq1 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    obtain ⟨hχ1, hval⟩ := level_one_eq_one_and_apply χ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) =
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp only [hval m, mul_one, ite_eq_left hχ1, distinctSemiprimeWeight, semiprimeModel]
    rw [hcongr]
    calc
      _ ≤ C₂ * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        h₂ X ((le_max_right _ _).trans hX) W hWlo hWhi δ hδ hδlo hδhi
      _ ≤ (C₁ + C₂) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn
  · have hne : χ ≠ 1 := isPrimitive_ne_one_of_two_le hq2 χ hχ
    have hcongr : relativeSquareEnergy (windowY X ε) δ
        (fun m => ((if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) -
          (if χ = 1 then ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
              1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * χ m) =
        relativeSquareEnergy (windowY X ε) δ
          (fun m => distinctSemiprimeWeight X B ε m * χ m) := by
      apply relativeSquareEnergy_congr
      intro m _
      simp only [ite_eq_right hne, sub_zero, distinctSemiprimeWeight]
    rw [hcongr]
    calc
      _ ≤ C₁ * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) :=
        h₁ X ((le_max_left _ _).trans hX) W hWlo hWhi q hq2 hqP χ hχ δ hδ hδlo hδhi
      _ ≤ (C₁ + C₂) * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) hnn

private theorem split_semiprime_energy_from_inputs (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6)
    (hNP : ∀ hBig : 1 / 2 < B, ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ q : ℕ, 2 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
    ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m * χ m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ))
    (hP : ∀ hBig : 1 / 2 < B, ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
    ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
      δ ≤ W / windowY X ε →
      relativeSquareEnergy (windowY X ε) δ
        (fun m => distinctSemiprimeWeight X B ε m - semiprimeModel X B ε m) ≤
        C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε)
            (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
                1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  rcases le_or_gt B (1 / 2) with hSmall | hBig
  · obtain ⟨C, X0, hC, hEnergy⟩ := block_square_semiprime_energy_small_log_power B ε hB hSmall hε
    refine ⟨C, X0, hC, ?_⟩
    intro X hX W _ _ q _ _ χ _ δ hδ hlo hhi
    exact hEnergy X hX W q χ δ hδ hlo hhi
  obtain ⟨C, X₁, hC, henergy⟩ := split_distinct_semiprime_energy B ε hB hBig hε hε' (hNP hBig) (hP hBig)
  obtain ⟨X₂, hparams⟩ := Filter.eventually_atTop.mp (blockSquareWidth_eventually B ε hB hε)
  refine ⟨2 * C + 8, max X₁ X₂, by linarith, ?_⟩
  intro X hX W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  obtain ⟨hX₁, hX₂⟩ := max_le_iff.mp hX
  obtain ⟨hX3, hlog, _⟩ := hparams X hX₂
  let Y := windowY X ε
  let P := Real.log X ^ B
  let w := blockSquareSemiprimeWeight X B ε
  let model : ℕ → ℂ := fun m =>
    ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ)
  let distinct := squareCharacterCoefficient χ (fun m => if IsSquare m then 0 else w m) model
  let repeated : ℕ → ℂ := fun m => if IsSquare m then w m * χ m else 0
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hYpos : 0 < Y := by linarith
  have hP : 0 < P := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) B
  have hW : 0 ≤ W := (Real.rpow_nonneg hYpos.le _).trans hWlo
  have hsplit : relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) =
      relativeSquareEnergy Y δ (fun m => distinct m + repeated m) := by
    apply relativeSquareEnergy_congr
    intro m _
    unfold distinct repeated squareCharacterCoefficient
    by_cases hm : IsSquare m
    · simp [hm, sub_eq_add_neg, add_comm]
    · simp [hm]
  have hcoeff (m : ℕ) (_ : m ∈ squareWindow Y) : ‖w m * χ m‖ ≤ 1 := by
    have hw : ‖w m‖ ≤ 1 := by
      unfold w blockSquareSemiprimeWeight
      split_ifs <;> simp
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans
      (by simpa using DirichletCharacter.norm_le_one χ m)
  have hscale : Real.sqrt Y * P ^ 4 ≤ W := calc
    _ ≤ Real.sqrt Y * Y ^ (1 / 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg _)
    _ = Y ^ (11 / 20 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_add hYpos]; norm_num
    _ ≤ Y ^ (5 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
    _ ≤ _ := hWlo
  have hrep : relativeSquareEnergy Y δ repeated ≤ 4 * W ^ 2 * P ^ (-4 : ℤ) := by
    calc
      _ ≤ 4 * Real.sqrt Y * W := relativeSquareEnergy_square_inputs_le hY hδ.le
        ((le_div_iff₀ hYpos).mp hδhi) hcoeff
      _ ≤ _ := by
        rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4)]
        calc
          _ = (4 * W) * (Real.sqrt Y * P ^ 4) := by ring
          _ ≤ (4 * W) * W := mul_le_mul_of_nonneg_left hscale (by positivity)
          _ = _ := by ring
  have hdist : relativeSquareEnergy Y δ distinct ≤ C * W ^ 2 * P ^ (-4 : ℤ) := calc
    _ = relativeSquareEnergy Y δ (fun m =>
        ((if IsSquare m then 0 else w m) - (if χ = 1 then model m else 0)) * χ m) :=
      relativeSquareEnergy_congr fun m _ =>
        squareCharacterCoefficient_eq_paper_of_isPrimitive (by omega) χ hχ _ _ m
    _ ≤ _ := henergy X hX₁ W hWlo hWhi q hq hqP χ hχ δ hδ hδlo hδhi
  change relativeSquareEnergy Y δ (squareCharacterCoefficient χ w model) ≤ _
  rw [hsplit]
  calc
    _ ≤ 2 * relativeSquareEnergy Y δ distinct + 2 * relativeSquareEnergy Y δ repeated :=
      relativeSquareEnergy_add_le hYpos.le distinct repeated
    _ ≤ 2 * (C * W ^ 2 * P ^ (-4 : ℤ)) + 2 * (4 * W ^ 2 * P ^ (-4 : ℤ)) := by
      gcongr
    _ = _ := by ring

/-- LEAF-SPLIT assembly: the target statement follows from the two leaves above with no new sorry. -/
theorem leaf_semiprime_primitive_energy_upper_split (B ε : ℝ) (hB : 0 < B) (hεlo : 7 / 18 < ε) (hεhi : ε ≤ 5 / 6) : ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X → ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W → W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive → ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε → δ ≤ W / windowY X ε → relativeSquareEnergy (windowY X ε) δ (squareCharacterCoefficient χ (blockSquareSemiprimeWeight X B ε) (fun m => ((f2Weight (Task506b.z0 X B ε) (m : ℝ) - 1 / Real.log (m : ℝ) : ℝ) : ℂ))) ≤ C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have hε : 0 < ε := lt_trans (by norm_num) hεlo
  exact split_semiprime_energy_from_inputs B ε hB hε hεhi
    (fun hBig => leaf_distinct_semiprime_nonprincipal_energy_wide B ε hB hBig hε hεhi)
    (fun hBig => leaf_distinct_semiprime_principal_energy_wide B ε hB hBig hε hεhi)

end LeanLab.KumchevLiu2007.P13
