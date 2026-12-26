import LeanLab.HelfgottMajor.Feed1122BandZeroFreeGeneric_z4q7
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux9Base_r8k2d
import LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux9M_r8k2d
/-!
# Helper module for Feed1122BandZeroFree: conductor nine EL part 0 (tag r8k2d)
-/
namespace LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
open Complex Set Filter Topology
open MeasureTheory HurwitzZeta
open scoped ComplexConjugate
set_option maxHeartbeats 40000000
set_option Elab.async false
set_option maxRecDepth 200000
lemma EL_part9_0_r8k2d (χ : DirichletCharacter ℂ 9) (hχ : χ.IsPrimitive) :
    let wOf : ℕ → ℕ → ℚ × ℚ := fun j a : ℕ => if j = 0 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 5 then (((1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 1 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 5 then (((1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 8 then (((-1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 2 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 5 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else if j = 3 then (fun a : ℕ => if a = 1 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else if a = 2 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 4 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 5 then (((-1:ℚ)/(2)), ((34641:ℚ)/(40000))) else if a = 7 then (((-1:ℚ)/(2)), ((-34641:ℚ)/(40000))) else if a = 8 then (((1:ℚ)/(1)), ((0:ℚ)/(1))) else (0,0)) a else (0,0)
    ∀ (j : Fin 4),
      (∀ a : ℕ, a ∈ Finset.Icc 1 9 →
        ‖(((wOf j.val a).1 : ℂ) + ((wOf j.val a).2 : ℂ) * Complex.I) - χ a‖ ≤ 1/10000) →
      ∀ s : ℂ, 1/2 ≤ s.re → s.re ≤ 1 → 1 < s.im → s.im ≤ 2 * Real.pi * Real.exp 1 / (9 : ℝ) → s.re ≤ (5:ℝ)/8 →
      ‖s‖ * ‖s + 1‖ / 12 * (9 : ℝ) ^ (-s.re) *
        (∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / 9) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(9 : ℂ) ^ (-s) * ∑ a ∈ (Finset.Icc 1 9 : Finset ℕ), χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / 9) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / 9) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / 9) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / 9) ^ (-s - 1) / 12)‖ := by
  intro wOf j hrow s hσ₀ hσ₁ ht₀ ht₁ hσhi
  have hTb : s.im ≤ (190/100 : ℝ) := ht₁.trans height_nine_le_r8k2d
  have hlow : 1 ≤ s.im := le_of_lt ht₀
  have hσc0 : (((((9:ℚ)/(16)) : ℚ) : ℝ)) - 1/16 ≤ s.re := by norm_num; linarith
  have hσc1 : s.re ≤ (((((9:ℚ)/(16)) : ℚ) : ℝ)) + 1/16 := by norm_num; linarith
  have hCσ : 1/(s.re + 1) ≤ (((((2:ℚ)/(3)) : ℚ) : ℝ)) := by
    rw [div_le_iff₀ (by norm_num; linarith : 0 < s.re + 1)]; norm_num; linarith
  by_cases him0 : s.im ≤ (((((107:ℚ)/(100)) : ℚ) : ℝ))
  · have htc0 : (((((207:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
    have htc1 : s.im ≤ (((((207:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
    have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((207:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
      apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((207:ℚ)/(200)) : ℚ)
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
      · norm_num; linarith
    exact main_beats_cell_nine_r8k2d ⟨0, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
  · push_neg at him0
    by_cases him1 : s.im ≤ (((((57:ℚ)/(50)) : ℚ) : ℝ))
    · have htc0 : (((((221:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
      have htc1 : s.im ≤ (((((221:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
      have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((221:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
        apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((221:ℚ)/(200)) : ℚ)
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
        · norm_num; linarith
      exact main_beats_cell_nine_r8k2d ⟨1, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
    · push_neg at him1
      by_cases him2 : s.im ≤ (((((121:ℚ)/(100)) : ℚ) : ℝ))
      · have htc0 : (((((47:ℚ)/(40)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
        have htc1 : s.im ≤ (((((47:ℚ)/(40)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
        have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((47:ℚ)/(40)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
          apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((47:ℚ)/(40)) : ℚ)
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
          · norm_num; linarith
        exact main_beats_cell_nine_r8k2d ⟨2, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
      · push_neg at him2
        by_cases him3 : s.im ≤ (((((32:ℚ)/(25)) : ℚ) : ℝ))
        · have htc0 : (((((249:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
          have htc1 : s.im ≤ (((((249:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
          have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((249:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
            apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((249:ℚ)/(200)) : ℚ)
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
            · norm_num; linarith
          exact main_beats_cell_nine_r8k2d ⟨3, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
        · push_neg at him3
          by_cases him4 : s.im ≤ (((((27:ℚ)/(20)) : ℚ) : ℝ))
          · have htc0 : (((((263:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
            have htc1 : s.im ≤ (((((263:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
            have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((263:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
              apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((263:ℚ)/(200)) : ℚ)
              · norm_num; linarith
              · norm_num; linarith
              · norm_num; linarith
              · norm_num; linarith
            exact main_beats_cell_nine_r8k2d ⟨4, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
          · push_neg at him4
            by_cases him5 : s.im ≤ (((((71:ℚ)/(50)) : ℚ) : ℝ))
            · have htc0 : (((((277:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
              have htc1 : s.im ≤ (((((277:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
              have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((277:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((277:ℚ)/(200)) : ℚ)
                · norm_num; linarith
                · norm_num; linarith
                · norm_num; linarith
                · norm_num; linarith
              exact main_beats_cell_nine_r8k2d ⟨5, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
            · push_neg at him5
              by_cases him6 : s.im ≤ (((((149:ℚ)/(100)) : ℚ) : ℝ))
              · have htc0 : (((((291:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                have htc1 : s.im ≤ (((((291:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((291:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                  apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((291:ℚ)/(200)) : ℚ)
                  · norm_num; linarith
                  · norm_num; linarith
                  · norm_num; linarith
                  · norm_num; linarith
                exact main_beats_cell_nine_r8k2d ⟨6, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
              · push_neg at him6
                by_cases him7 : s.im ≤ (((((39:ℚ)/(25)) : ℚ) : ℝ))
                · have htc0 : (((((61:ℚ)/(40)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                  have htc1 : s.im ≤ (((((61:ℚ)/(40)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                  have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((61:ℚ)/(40)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                    apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((61:ℚ)/(40)) : ℚ)
                    · norm_num; linarith
                    · norm_num; linarith
                    · norm_num; linarith
                    · norm_num; linarith
                  exact main_beats_cell_nine_r8k2d ⟨7, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
                · push_neg at him7
                  by_cases him8 : s.im ≤ (((((163:ℚ)/(100)) : ℚ) : ℝ))
                  · have htc0 : (((((319:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                    have htc1 : s.im ≤ (((((319:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                    have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((319:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                      apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((319:ℚ)/(200)) : ℚ)
                      · norm_num; linarith
                      · norm_num; linarith
                      · norm_num; linarith
                      · norm_num; linarith
                    exact main_beats_cell_nine_r8k2d ⟨8, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
                  · push_neg at him8
                    by_cases him9 : s.im ≤ (((((17:ℚ)/(10)) : ℚ) : ℝ))
                    · have htc0 : (((((333:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                      have htc1 : s.im ≤ (((((333:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                      have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((333:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                        apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((333:ℚ)/(200)) : ℚ)
                        · norm_num; linarith
                        · norm_num; linarith
                        · norm_num; linarith
                        · norm_num; linarith
                      exact main_beats_cell_nine_r8k2d ⟨9, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
                    · push_neg at him9
                      by_cases him10 : s.im ≤ (((((177:ℚ)/(100)) : ℚ) : ℝ))
                      · have htc0 : (((((347:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                        have htc1 : s.im ≤ (((((347:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                        have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((347:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                          apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((347:ℚ)/(200)) : ℚ)
                          · norm_num; linarith
                          · norm_num; linarith
                          · norm_num; linarith
                          · norm_num; linarith
                        exact main_beats_cell_nine_r8k2d ⟨10, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
                      · push_neg at him10
                        by_cases him11 : s.im ≤ (((((46:ℚ)/(25)) : ℚ) : ℝ))
                        · have htc0 : (((((361:ℚ)/(200)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                          have htc1 : s.im ≤ (((((361:ℚ)/(200)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                          have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((361:ℚ)/(200)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                            apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((361:ℚ)/(200)) : ℚ)
                            · norm_num; linarith
                            · norm_num; linarith
                            · norm_num; linarith
                            · norm_num; linarith
                          exact main_beats_cell_nine_r8k2d ⟨11, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
                        · push_neg at him11
                          have htc0 : (((((15:ℚ)/(8)) : ℚ) : ℝ)) - 7/200 ≤ s.im := by norm_num; linarith
                          have htc1 : s.im ≤ (((((15:ℚ)/(8)) : ℚ) : ℝ)) + 7/200 := by norm_num; linarith
                          have hcell : ‖s - (((((9:ℚ)/(16)) : ℚ) : ℂ) + ((((15:ℚ)/(8)) : ℚ) : ℂ) * Complex.I)‖ ≤ 72/1000 := by
                            apply norm_cell_le_z4q7 s (((9:ℚ)/(16)) : ℚ) (((15:ℚ)/(8)) : ℚ)
                            · norm_num; linarith
                            · norm_num; linarith
                            · norm_num; linarith
                            · norm_num; linarith
                          exact main_beats_cell_nine_r8k2d ⟨12, by decide⟩ j χ hrow s hσ₀ hσ₁ ht₀ hTb hσc0 hσc1 hcell htc0 htc1 hCσ
end LeanLab.HelfgottMajor.Feed1122BandZeroFreeAux
