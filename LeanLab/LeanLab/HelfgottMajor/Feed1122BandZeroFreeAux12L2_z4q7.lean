import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12P1_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12G_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12M_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux12C_z4q7
/-!
# L part module (tag z4q7)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
lemma EL_part2_z4q7 (χ : DirichletCharacter ℂ 12) (hχ : χ.IsPrimitive) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (12 : ℝ) → (3:ℝ)/4 < s.re → s.re ≤ (7:ℝ)/8 →
      ‖s‖ * ‖s + 1‖ / 12 * (12 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 12) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(12 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 12 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 12) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 12) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 12) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 12) ^ (-s - 1) / 12)‖ := by
  intro s hσ₀ hσ₁ ht₀ ht₁ hre1 hre2
  have hrow := character_row_twelve_z4q7 χ hχ
  have hTb : s.im ≤ (143/100 : ℝ) := ht₁.trans height_twelve_le_z4q7
  have hlow : 1 ≤ s.im := le_of_lt ht₀
  have hσc0 : ((((13:ℚ)/(16)) : ℚ) : ℝ) - 1/16 ≤ s.re := by rw [hc_13_16_z4q7]; linarith only [hre1]
  have hσc1 : s.re ≤ ((((13:ℚ)/(16)) : ℚ) : ℝ) + 1/16 := by rw [hc_13_16_z4q7]; linarith only [hre2]
  have hCσ : 1/(s.re + 1) ≤ ((((4:ℚ)/(7)) : ℚ) : ℝ) := by
    rw [div_le_iff₀ (by linarith only [hσc0] : 0 < s.re + 1)]
    rw [hc_4_7_z4q7]
    linarith only [hσc0]
  by_cases him0 : s.im ≤ ((107:ℝ)/100)
  · have htc0 : ((((207:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_207_200_z4q7]; linarith only [hlow]
    have htc1 : s.im ≤ ((((207:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc_207_200_z4q7]; linarith only [him0]
    have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((207:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
      apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((207:ℚ)/(200)) : ℚ)
      · exact hσc0
      · exact hσc1
      · exact htc0
      · exact htc1
    apply main_beats_cell_twelve_z4q7 ⟨14, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
    · dsimp only; exact hσc0
    · dsimp only; exact hσc1
    · dsimp only; exact hcell
    · dsimp only; exact htc0
    · dsimp only; exact htc1
    · dsimp only; exact hCσ
  · push_neg at him0
    by_cases him1 : s.im ≤ ((57:ℝ)/50)
    · have htc0 : ((((221:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_221_200_z4q7]; linarith only [him0]
      have htc1 : s.im ≤ ((((221:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc_221_200_z4q7]; linarith only [him1]
      have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((221:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
        apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((221:ℚ)/(200)) : ℚ)
        · exact hσc0
        · exact hσc1
        · exact htc0
        · exact htc1
      apply main_beats_cell_twelve_z4q7 ⟨15, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
      · dsimp only; exact hσc0
      · dsimp only; exact hσc1
      · dsimp only; exact hcell
      · dsimp only; exact htc0
      · dsimp only; exact htc1
      · dsimp only; exact hCσ
    · push_neg at him1
      by_cases him2 : s.im ≤ ((121:ℝ)/100)
      · have htc0 : ((((47:ℚ)/(40)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_47_40_z4q7]; linarith only [him1]
        have htc1 : s.im ≤ ((((47:ℚ)/(40)) : ℚ) : ℝ) + 7/200 := by rw [hc_47_40_z4q7]; linarith only [him2]
        have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((47:ℚ)/(40)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
          apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((47:ℚ)/(40)) : ℚ)
          · exact hσc0
          · exact hσc1
          · exact htc0
          · exact htc1
        apply main_beats_cell_twelve_z4q7 ⟨16, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
        · dsimp only; exact hσc0
        · dsimp only; exact hσc1
        · dsimp only; exact hcell
        · dsimp only; exact htc0
        · dsimp only; exact htc1
        · dsimp only; exact hCσ
      · push_neg at him2
        by_cases him3 : s.im ≤ ((32:ℝ)/25)
        · have htc0 : ((((249:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_249_200_z4q7]; linarith only [him2]
          have htc1 : s.im ≤ ((((249:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc_249_200_z4q7]; linarith only [him3]
          have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((249:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((249:ℚ)/(200)) : ℚ)
            · exact hσc0
            · exact hσc1
            · exact htc0
            · exact htc1
          apply main_beats_cell_twelve_z4q7 ⟨17, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
          · dsimp only; exact hσc0
          · dsimp only; exact hσc1
          · dsimp only; exact hcell
          · dsimp only; exact htc0
          · dsimp only; exact htc1
          · dsimp only; exact hCσ
        · push_neg at him3
          by_cases him4 : s.im ≤ ((27:ℝ)/20)
          · have htc0 : ((((263:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_263_200_z4q7]; linarith only [him3]
            have htc1 : s.im ≤ ((((263:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc_263_200_z4q7]; linarith only [him4]
            have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((263:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
              apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((263:ℚ)/(200)) : ℚ)
              · exact hσc0
              · exact hσc1
              · exact htc0
              · exact htc1
            apply main_beats_cell_twelve_z4q7 ⟨18, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
            · dsimp only; exact hσc0
            · dsimp only; exact hσc1
            · dsimp only; exact hcell
            · dsimp only; exact htc0
            · dsimp only; exact htc1
            · dsimp only; exact hCσ
          · push_neg at him4
            by_cases him5 : s.im ≤ ((71:ℝ)/50)
            · have htc0 : ((((277:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_277_200_z4q7]; linarith only [him4]
              have htc1 : s.im ≤ ((((277:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc_277_200_z4q7]; linarith only [him5]
              have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((277:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((277:ℚ)/(200)) : ℚ)
                · exact hσc0
                · exact hσc1
                · exact htc0
                · exact htc1
              apply main_beats_cell_twelve_z4q7 ⟨19, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
              · dsimp only; exact hσc0
              · dsimp only; exact hσc1
              · dsimp only; exact hcell
              · dsimp only; exact htc0
              · dsimp only; exact htc1
              · dsimp only; exact hCσ
            · push_neg at him5
              have htc0 : ((((291:ℚ)/(200)) : ℚ) : ℝ) - 7/200 ≤ s.im := by rw [hc_291_200_z4q7]; linarith only [him5]
              have htc1 : s.im ≤ ((((291:ℚ)/(200)) : ℚ) : ℝ) + 7/200 := by rw [hc_291_200_z4q7]; linarith only [hTb]
              have hcell : ‖s - (((((13:ℚ)/(16)) : ℚ) : ℂ) + ((((291:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                apply norm_cell_le_z4q7 s (((13:ℚ)/(16)) : ℚ) (((291:ℚ)/(200)) : ℚ)
                · exact hσc0
                · exact hσc1
                · exact htc0
                · exact htc1
              apply main_beats_cell_twelve_z4q7 ⟨20, by decide⟩ χ hrow s hσ₀ hσ₁ ht₀ hTb
              · dsimp only; exact hσc0
              · dsimp only; exact hσc1
              · dsimp only; exact hcell
              · dsimp only; exact htc0
              · dsimp only; exact htc1
              · dsimp only; exact hCσ
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
