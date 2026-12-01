import LeanLab.HelfgottMajor.BacklundCount746

/-!
The argument bounds in Helfgott Part I page 73 display 3.63 imply the book count estimates.
The exact count input is discharged by the checked Backlund identity and theta estimate.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Backlund746
open ZeroCount1623 BookZeroS1127

/-- A continuous bound for the argument term on an open interval gives the weak book count
bound at its interior heights, including ordinates. -/
theorem book_count_bound_of_argument (χ : DirichletCharacter ℂ 1) {T a b : ℝ}
    (ha : 14 ≤ a) (haT : a < T) (hTb : T < b) (B : ℝ → ℝ) (hB : ContinuousAt B T)
    (hS : ∀ t : ℝ, a < t → t < b →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) → |zetaS t| ≤ B t) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      B T + (5 / (48 * Real.pi * T) + 0.068 / T ^ 3) := by
  have hT0 : 0 < T := by linarith
  refine (bound_at χ hT0 haT hTb _ (hB.add (continuousAt_err hT0)) ?_).1
  intro t hat htb hord
  have hw := book_362_weak_wired χ (ha.trans hat.le) hord
  have hs := hS t hat htb hord
  change |bookCount χ t - bookMain 1 t - 7 / 8| ≤
    B t + (5 / (48 * Real.pi * t) + 0.068 / t ^ 3)
  rw [abs_le] at hw hs ⊢
  constructor <;> linarith [hw.1, hw.2, hs.1, hs.2]

/-- The first count estimate from displays 3.62 and 3.63.
CONDITIONAL ON Trudgian 2012 Theorem 1 for the Backlund argument term. -/
theorem zeta_362_363_first_of_trudgian
    (χ : DirichletCharacter ℂ 1) {T a b : ℝ} (hT : 14.13 ≤ T)
    (ha : 14 ≤ a) (haT : a < T) (hTb : T < b)
    (hS : ∀ t : ℝ, a < t → t < b →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.17 * Real.log t + 1.998) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.17 * Real.log T + 1.998 + 5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hT0 : 0 < T := by linarith only [hT]
  have hB : ContinuousAt (fun t : ℝ => 0.17 * Real.log t + 1.998) T :=
    (continuousAt_const.mul (Real.continuousAt_log hT0.ne')).add continuousAt_const
  have h := book_count_bound_of_argument χ ha haT hTb _ hB hS
  linarith

/-- The second count estimate from displays 3.62 and 3.63.
CONDITIONAL ON Trudgian 2014 Theorem 1 for the Backlund argument term. -/
theorem zeta_362_363_second_of_trudgian
    (χ : DirichletCharacter ℂ 1) {T a b : ℝ} (hT : 14.13 ≤ T)
    (ha : 14 ≤ a) (haT : a < T) (hTb : T < b)
    (hS : ∀ t : ℝ, a < t → t < b →
      (∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t) →
      |zetaS t| ≤ 0.112 * Real.log t + 0.278 * Real.log (Real.log t) + 2.51) :
    |bookCount χ T - bookMain 1 T - 7 / 8| ≤
      0.112 * Real.log T + 0.278 * Real.log (Real.log T) + 2.51 +
        5 / (48 * Real.pi * T) + 0.068 / T ^ 3 := by
  have hB := continuousAt_loglog (show 1 < T by linarith only [hT]) 0.112 0.278 2.51
  have h := book_count_bound_of_argument χ ha haT hTb _ hB hS
  linarith

end LeanLab.HelfgottMajor.Backlund746
