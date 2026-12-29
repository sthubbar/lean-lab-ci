import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux8Base_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux8C_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux8M_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux8L0_z4q7
/-!
# Helper module for Feed1122BandZeroFree: conductor eight (tag z4q7)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
lemma EL_part8_1_z4q7 (χ : DirichletCharacter ℂ 8) (hχ : χ.IsPrimitive) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 3 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 5 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 7 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a
    ∀ (j : Fin 2),
      (∀ a : ℕ, a ∈ Finset.Icc 1 8 →
        (((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) = χ a) →
      ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (8 : ℝ) → (5:ℝ)/8 < s.re → s.re ≤ (3:ℝ)/4 →
      ‖s‖ * ‖s + 1‖ / 12 * (8 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 8) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(8 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 8 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 8) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 8) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 8) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 8) ^ (-s - 1) / 12)‖ := by
  intro wOf j hrow s hσ₀ hσ₁ ht₀ ht₁ hσlo hσhi
  have hTb : s.im ≤ (214/100 : ℝ) := ht₁.trans height_eight_le_z4q7
  have hlow : 1 ≤ s.im := le_of_lt ht₀
  have hσc0 : ((((11:ℚ)/(16)) : ℚ) : ℝ) - 1/16 ≤ s.re := by rw [hc8_11_16_z4q7]; linarith only [hσlo]
  have hσc1 : s.re ≤ ((((11:ℚ)/(16)) : ℚ) : ℝ) + 1/16 := by rw [hc8_11_16_z4q7]; linarith only [hσhi]
  have hCσ : 1/(s.re + 1) ≤ ((((8:ℚ)/(13)) : ℚ) : ℝ) := by
    rw [div_le_iff₀ (by linarith only [hσc0] : 0 < s.re + 1)]
    rw [hc8_8_13_z4q7]
    linarith only [hσc0]
  by_cases him0 : s.im ≤ ((107:ℝ)/100)
  · have htc0 : ((((207:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_207_200_z4q7]; linarith only [hlow]
    have htc1 : s.im ≤ ((((207:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_207_200_z4q7]; linarith only [him0]
    have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((207:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
      apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((207:ℚ)/(200)) : ℚ)
      · exact hσc0
      · exact hσc1
      · exact htc0
      · exact htc1
    apply main_beats_cell_eight_z4q7 ⟨17, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
    · dsimp only; exact hσc0
    · dsimp only; exact hσc1
    · dsimp only; exact hcell
    · dsimp only; exact htc0
    · dsimp only; exact htc1
    · dsimp only; exact hCσ
  · push_neg at him0
    by_cases him1 : s.im ≤ ((57:ℝ)/50)
    · have htc0 : ((((221:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_221_200_z4q7]; linarith only [him0]
      have htc1 : s.im ≤ ((((221:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_221_200_z4q7]; linarith only [him1]
      have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((221:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
        apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((221:ℚ)/(200)) : ℚ)
        · exact hσc0
        · exact hσc1
        · exact htc0
        · exact htc1
      apply main_beats_cell_eight_z4q7 ⟨18, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
      · dsimp only; exact hσc0
      · dsimp only; exact hσc1
      · dsimp only; exact hcell
      · dsimp only; exact htc0
      · dsimp only; exact htc1
      · dsimp only; exact hCσ
    · push_neg at him1
      by_cases him2 : s.im ≤ ((121:ℝ)/100)
      · have htc0 : ((((47:ℚ)/(40)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_47_40_z4q7]; linarith only [him1]
        have htc1 : s.im ≤ ((((47:ℚ)/(40)) : ℚ) : ℝ) + 7/200 := by rw [hc8_47_40_z4q7]; linarith only [him2]
        have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((47:ℚ)/(40)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
          apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((47:ℚ)/(40)) : ℚ)
          · exact hσc0
          · exact hσc1
          · exact htc0
          · exact htc1
        apply main_beats_cell_eight_z4q7 ⟨19, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
        · dsimp only; exact hσc0
        · dsimp only; exact hσc1
        · dsimp only; exact hcell
        · dsimp only; exact htc0
        · dsimp only; exact htc1
        · dsimp only; exact hCσ
      · push_neg at him2
        by_cases him3 : s.im ≤ ((32:ℝ)/25)
        · have htc0 : ((((249:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_249_200_z4q7]; linarith only [him2]
          have htc1 : s.im ≤ ((((249:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_249_200_z4q7]; linarith only [him3]
          have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((249:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((249:ℚ)/(200)) : ℚ)
            · exact hσc0
            · exact hσc1
            · exact htc0
            · exact htc1
          apply main_beats_cell_eight_z4q7 ⟨20, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
          · dsimp only; exact hσc0
          · dsimp only; exact hσc1
          · dsimp only; exact hcell
          · dsimp only; exact htc0
          · dsimp only; exact htc1
          · dsimp only; exact hCσ
        · push_neg at him3
          by_cases him4 : s.im ≤ ((27:ℝ)/20)
          · have htc0 : ((((263:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_263_200_z4q7]; linarith only [him3]
            have htc1 : s.im ≤ ((((263:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_263_200_z4q7]; linarith only [him4]
            have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((263:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
              apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((263:ℚ)/(200)) : ℚ)
              · exact hσc0
              · exact hσc1
              · exact htc0
              · exact htc1
            apply main_beats_cell_eight_z4q7 ⟨21, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
            · dsimp only; exact hσc0
            · dsimp only; exact hσc1
            · dsimp only; exact hcell
            · dsimp only; exact htc0
            · dsimp only; exact htc1
            · dsimp only; exact hCσ
          · push_neg at him4
            by_cases him5 : s.im ≤ ((71:ℝ)/50)
            · have htc0 : ((((277:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_277_200_z4q7]; linarith only [him4]
              have htc1 : s.im ≤ ((((277:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_277_200_z4q7]; linarith only [him5]
              have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((277:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((277:ℚ)/(200)) : ℚ)
                · exact hσc0
                · exact hσc1
                · exact htc0
                · exact htc1
              apply main_beats_cell_eight_z4q7 ⟨22, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
              · dsimp only; exact hσc0
              · dsimp only; exact hσc1
              · dsimp only; exact hcell
              · dsimp only; exact htc0
              · dsimp only; exact htc1
              · dsimp only; exact hCσ
            · push_neg at him5
              by_cases him6 : s.im ≤ ((149:ℝ)/100)
              · have htc0 : ((((291:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_291_200_z4q7]; linarith only [him5]
                have htc1 : s.im ≤ ((((291:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_291_200_z4q7]; linarith only [him6]
                have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((291:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                  apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((291:ℚ)/(200)) : ℚ)
                  · exact hσc0
                  · exact hσc1
                  · exact htc0
                  · exact htc1
                apply main_beats_cell_eight_z4q7 ⟨23, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                · dsimp only; exact hσc0
                · dsimp only; exact hσc1
                · dsimp only; exact hcell
                · dsimp only; exact htc0
                · dsimp only; exact htc1
                · dsimp only; exact hCσ
              · push_neg at him6
                by_cases him7 : s.im ≤ ((39:ℝ)/25)
                · have htc0 : ((((61:ℚ)/(40)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_61_40_z4q7]; linarith only [him6]
                  have htc1 : s.im ≤ ((((61:ℚ)/(40)) : ℚ) : ℝ) + 7/200 := by rw [hc8_61_40_z4q7]; linarith only [him7]
                  have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((61:ℚ)/(40)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                    apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((61:ℚ)/(40)) : ℚ)
                    · exact hσc0
                    · exact hσc1
                    · exact htc0
                    · exact htc1
                  apply main_beats_cell_eight_z4q7 ⟨24, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                  · dsimp only; exact hσc0
                  · dsimp only; exact hσc1
                  · dsimp only; exact hcell
                  · dsimp only; exact htc0
                  · dsimp only; exact htc1
                  · dsimp only; exact hCσ
                · push_neg at him7
                  by_cases him8 : s.im ≤ ((163:ℝ)/100)
                  · have htc0 : ((((319:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_319_200_z4q7]; linarith only [him7]
                    have htc1 : s.im ≤ ((((319:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_319_200_z4q7]; linarith only [him8]
                    have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((319:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                      apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((319:ℚ)/(200)) : ℚ)
                      · exact hσc0
                      · exact hσc1
                      · exact htc0
                      · exact htc1
                    apply main_beats_cell_eight_z4q7 ⟨25, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                    · dsimp only; exact hσc0
                    · dsimp only; exact hσc1
                    · dsimp only; exact hcell
                    · dsimp only; exact htc0
                    · dsimp only; exact htc1
                    · dsimp only; exact hCσ
                  · push_neg at him8
                    by_cases him9 : s.im ≤ ((17:ℝ)/10)
                    · have htc0 : ((((333:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_333_200_z4q7]; linarith only [him8]
                      have htc1 : s.im ≤ ((((333:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_333_200_z4q7]; linarith only [him9]
                      have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((333:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                        apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((333:ℚ)/(200)) : ℚ)
                        · exact hσc0
                        · exact hσc1
                        · exact htc0
                        · exact htc1
                      apply main_beats_cell_eight_z4q7 ⟨26, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                      · dsimp only; exact hσc0
                      · dsimp only; exact hσc1
                      · dsimp only; exact hcell
                      · dsimp only; exact htc0
                      · dsimp only; exact htc1
                      · dsimp only; exact hCσ
                    · push_neg at him9
                      by_cases him10 : s.im ≤ ((177:ℝ)/100)
                      · have htc0 : ((((347:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_347_200_z4q7]; linarith only [him9]
                        have htc1 : s.im ≤ ((((347:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_347_200_z4q7]; linarith only [him10]
                        have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((347:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                          apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((347:ℚ)/(200)) : ℚ)
                          · exact hσc0
                          · exact hσc1
                          · exact htc0
                          · exact htc1
                        apply main_beats_cell_eight_z4q7 ⟨27, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                        · dsimp only; exact hσc0
                        · dsimp only; exact hσc1
                        · dsimp only; exact hcell
                        · dsimp only; exact htc0
                        · dsimp only; exact htc1
                        · dsimp only; exact hCσ
                      · push_neg at him10
                        by_cases him11 : s.im ≤ ((46:ℝ)/25)
                        · have htc0 : ((((361:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_361_200_z4q7]; linarith only [him10]
                          have htc1 : s.im ≤ ((((361:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_361_200_z4q7]; linarith only [him11]
                          have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((361:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                            apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((361:ℚ)/(200)) : ℚ)
                            · exact hσc0
                            · exact hσc1
                            · exact htc0
                            · exact htc1
                          apply main_beats_cell_eight_z4q7 ⟨28, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                          · dsimp only; exact hσc0
                          · dsimp only; exact hσc1
                          · dsimp only; exact hcell
                          · dsimp only; exact htc0
                          · dsimp only; exact htc1
                          · dsimp only; exact hCσ
                        · push_neg at him11
                          by_cases him12 : s.im ≤ ((191:ℝ)/100)
                          · have htc0 : ((((15:ℚ)/(8)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_15_8_z4q7]; linarith only [him11]
                            have htc1 : s.im ≤ ((((15:ℚ)/(8)) : ℚ) : ℝ) + 7/200 := by rw [hc8_15_8_z4q7]; linarith only [him12]
                            have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((15:ℚ)/(8)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                              apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((15:ℚ)/(8)) : ℚ)
                              · exact hσc0
                              · exact hσc1
                              · exact htc0
                              · exact htc1
                            apply main_beats_cell_eight_z4q7 ⟨29, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                            · dsimp only; exact hσc0
                            · dsimp only; exact hσc1
                            · dsimp only; exact hcell
                            · dsimp only; exact htc0
                            · dsimp only; exact htc1
                            · dsimp only; exact hCσ
                          · push_neg at him12
                            by_cases him13 : s.im ≤ ((99:ℝ)/50)
                            · have htc0 : ((((389:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_389_200_z4q7]; linarith only [him12]
                              have htc1 : s.im ≤ ((((389:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_389_200_z4q7]; linarith only [him13]
                              have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((389:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                                apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((389:ℚ)/(200)) : ℚ)
                                · exact hσc0
                                · exact hσc1
                                · exact htc0
                                · exact htc1
                              apply main_beats_cell_eight_z4q7 ⟨30, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                              · dsimp only; exact hσc0
                              · dsimp only; exact hσc1
                              · dsimp only; exact hcell
                              · dsimp only; exact htc0
                              · dsimp only; exact htc1
                              · dsimp only; exact hCσ
                            · push_neg at him13
                              by_cases him14 : s.im ≤ ((41:ℝ)/20)
                              · have htc0 : ((((403:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_403_200_z4q7]; linarith only [him13]
                                have htc1 : s.im ≤ ((((403:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_403_200_z4q7]; linarith only [him14]
                                have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((403:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                                  apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((403:ℚ)/(200)) : ℚ)
                                  · exact hσc0
                                  · exact hσc1
                                  · exact htc0
                                  · exact htc1
                                apply main_beats_cell_eight_z4q7 ⟨31, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                                · dsimp only; exact hσc0
                                · dsimp only; exact hσc1
                                · dsimp only; exact hcell
                                · dsimp only; exact htc0
                                · dsimp only; exact htc1
                                · dsimp only; exact hCσ
                              · push_neg at him14
                                by_cases him15 : s.im ≤ ((53:ℝ)/25)
                                · have htc0 : ((((417:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_417_200_z4q7]; linarith only [him14]
                                  have htc1 : s.im ≤ ((((417:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_417_200_z4q7]; linarith only [him15]
                                  have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((417:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                                    apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((417:ℚ)/(200)) : ℚ)
                                    · exact hσc0
                                    · exact hσc1
                                    · exact htc0
                                    · exact htc1
                                  apply main_beats_cell_eight_z4q7 ⟨32, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                                  · dsimp only; exact hσc0
                                  · dsimp only; exact hσc1
                                  · dsimp only; exact hcell
                                  · dsimp only; exact htc0
                                  · dsimp only; exact htc1
                                  · dsimp only; exact hCσ
                                · push_neg at him15
                                  have htc0 : ((((431:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc8_431_200_z4q7]; linarith only [him15]
                                  have htc1 : s.im ≤ ((((431:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc8_431_200_z4q7]; linarith only [hTb]
                                  have hcell : ‖s - (((((11:ℚ)/(16)) : ℚ) : ℂ) + ((((431:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                                    apply norm_cell_le_z4q7 s (((11:ℚ)/(16)) : ℚ) (((431:ℚ)/(200)) : ℚ)
                                    · exact hσc0
                                    · exact hσc1
                                    · exact htc0
                                    · exact htc1
                                  apply main_beats_cell_eight_z4q7 ⟨33, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb
                                  · dsimp only; exact hσc0
                                  · dsimp only; exact hσc1
                                  · dsimp only; exact hcell
                                  · dsimp only; exact htc0
                                  · dsimp only; exact htc1
                                  · dsimp only; exact hCσ
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
