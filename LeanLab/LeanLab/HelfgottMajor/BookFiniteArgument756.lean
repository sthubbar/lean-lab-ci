import LeanLab.HelfgottMajor.BookZeroArgument756
import LeanLab.HelfgottMajor.SPLIT_book_zero_count_band
import LeanLab.HelfgottMajor.BookZeroFirst757

/-!
Endpoint bounds for the finite check of the zeta argument.
The sources are Helfgott Part I page 73 and Bellotti and Wong Appendix A.2 pages 29 and 30.
The verified initial range uses the first zero count in BookZeroFirst757.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookFiniteArgument756

open Complex
open ZeroCount1623 BookZeroS1127 BookZeroS1127b BookZeroArgument756

/-- Opposite endpoint bounds on the count and phase certify the argument on a bracket.
Derived from the count formula in Helfgott Part I page 73. -/
theorem abs_zetaS_le_of_count_bracket {a b T bound : ℝ} (ha : 14 ≤ a)
    (haT : a ≤ T) (hTb : T ≤ b)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hlower : rsTheta b / Real.pi + 1 - bound ≤ bookCount (1 : DirichletCharacter ℂ 1) a)
    (hupper : bookCount (1 : DirichletCharacter ℂ 1) b ≤ rsTheta a / Real.pi + 1 + bound) :
    |zetaS T| ≤ bound := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hT := ha.trans haT
  have hb := hT.trans hTb
  have hlo := bookCount_mono χ haT
  have hhi := bookCount_mono χ hTb
  have hθlo := div_le_div_of_nonneg_right (theta_monotone ha hT haT) Real.pi_pos.le
  have hθhi := div_le_div_of_nonneg_right (theta_monotone hT hb hTb) Real.pi_pos.le
  have hc := Backlund746.backlund_362_wired χ hT hord
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The finite argument bound follows from endpoint certificates on a finite cover.
CONDITIONAL ON a complete count and phase certificate for the given cover. -/
theorem bw_S_low_of_brackets (cover : Finset (ℝ × ℝ))
    (hcover : ∀ T : ℝ, 14 ≤ T → T ≤ 30610046000 →
      ∃ p ∈ cover, p.1 ≤ T ∧ T ≤ p.2)
    (hcheck : ∀ p ∈ cover, 14 ≤ p.1 ∧
      rsTheta p.2 / Real.pi + 1 - 2.5167 ≤ bookCount (1 : DirichletCharacter ℂ 1) p.1 ∧
      bookCount (1 : DirichletCharacter ℂ 1) p.2 ≤ rsTheta p.1 / Real.pi + 1 + 2.5167) :
    type_of% @bw_S_low := by
  intro T hT hmax hord
  obtain ⟨p, hp, hleft, hright⟩ := hcover T hT hmax
  obtain ⟨hmin, hlo, hhi⟩ := hcheck p hp
  exact abs_zetaS_le_of_count_bracket hmin hleft hright hord hlo hhi

/-- The absolute argument is at most six fifths through height 14.2 off ordinates.
Derived from the checked first zero and Helfgott Part I page 73. -/
theorem abs_zetaS_le_near_first_zero {T : ℝ} (hT : 14 ≤ T) (hmax : T ≤ 14.2)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 6 / 5 := by
  let χ : DirichletCharacter ℂ 1 := 1
  obtain ⟨t, _, _, hstep⟩ := BookZeroWindow757.book_count_first_zero_step χ
  have hcount : 0 ≤ bookCount χ T ∧ bookCount χ T ≤ 1 := by
    rw [hstep T hmax]
    split_ifs <;> norm_num
  have hband : (1 : ℝ) * T ≤ 2 * Real.pi * Real.exp 1 :=
    calc
      _ ≤ (2 * 3 * 2.7 : ℝ) := by linarith
      _ ≤ _ := mul_le_mul (by linarith [Real.pi_gt_three]) (by linarith [Real.exp_one_gt_d9])
        (by norm_num) (by positivity)
  have hm := bookMain_band_agy37 (q := 1) (by linarith : 1 ≤ T)
    (by simpa only [Nat.cast_one] using hband)
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_gt_three.le
  have he₁ : 5 / (48 * Real.pi * T) ≤ (1 : ℝ) / 100 := by
    calc
      _ ≤ (5 : ℝ) / (48 * 3 * 14) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by gcongr)
      _ ≤ _ := by norm_num
  have he₂ : 0.068 / T ^ 3 ≤ (1 : ℝ) / 100 := by
    calc
      _ ≤ 0.068 / (14 : ℝ) ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by gcongr)
      _ ≤ _ := by norm_num
  rcases abs_le.mp (book_362_weak χ hT hord) with ⟨hl, hu⟩
  exact abs_le.mpr ⟨by linarith [hcount.1, hm.2], by linarith [hcount.2, hm.1]⟩

end LeanLab.HelfgottMajor.BookFiniteArgument756
