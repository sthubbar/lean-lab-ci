/-
Kumchev and Liu 2007, arXiv 0801.0130.
Kumchev 2006, DOI 10.1307/mmj/1156345592.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.Perron.Cutoff

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped Classical

/-- P0088 page 10 Lemma 3.3 and page 12 Case 3. A single cut on the
sum of two logarithms admits separate unit modulus twists. The error
uses the distance to either endpoint. A lower endpoint below the
support gives an upper cut alone. -/
theorem perron_log_window_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ l r T δ : ℝ, l < r → 1 ≤ T → 0 < δ →
      ∀ u v : ℝ, δ ≤ |u + v - l| → δ ≤ |u + v - r| →
      let β := (r - l) / 2
      let c := (l + r) / 2
      ‖(∫ t in (-T)..T,
        (Complex.exp (Complex.I * (u * t : ℝ)) *
          Complex.exp (Complex.I * (v * t : ℝ))) *
          (Complex.exp (Complex.I * (-c * t : ℝ)) *
            ((Real.sin (β * t) / (Real.pi * t) : ℝ) : ℂ))) -
        (if l < u + v ∧ u + v < r then (1 : ℂ) else 0)‖ ≤ C / (T * δ) := by
  obtain ⟨C, hC, hP⟩ := LeanLab.PNTPort.Perron.perron_cutoff
  refine ⟨C, hC, ?_⟩
  intro l r T δ hlr hT hδ u v hlo hhi
  let β := (r - l) / 2
  let c := (l + r) / 2
  let w := u + v - c
  have hβ : 0 < β := by dsimp [β]; linarith
  have hGap : δ ≤ |(|w| - β)| := by
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw]
      have h : w - β = u + v - r := by dsimp [w, c, β]; ring
      rwa [h]
    · rw [abs_of_nonpos hw.le]
      have h : -w - β = -(u + v - l) := by dsimp [w, c, β]; ring
      rwa [h, abs_neg]
  have hne : |w| ≠ β := by
    intro h
    rw [h, sub_self, abs_zero] at hGap
    linarith
  have hcut : |w| < β ↔ l < u + v ∧ u + v < r := by
    rw [abs_lt]
    dsimp [w, β, c]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith, by linarith⟩
  have hInt : (∫ t in (-T)..T,
      (Complex.exp (Complex.I * (u * t : ℝ)) *
        Complex.exp (Complex.I * (v * t : ℝ))) *
        (Complex.exp (Complex.I * (-c * t : ℝ)) *
          ((Real.sin (β * t) / (Real.pi * t) : ℝ) : ℂ))) =
      ∫ t in (-T)..T, Complex.exp (Complex.I * (w * t : ℝ)) *
          ((Real.sin (β * t) / (Real.pi * t) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    dsimp [w]
    push_cast
    ring
  dsimp only
  change ‖(∫ t in (-T)..T, _) - (if l < u + v ∧ u + v < r then (1 : ℂ) else 0)‖ ≤ C / (T * δ)
  rw [hInt]
  have h := (hP T hT β hβ w hne).trans
    (div_le_div_of_nonneg_left hC.le (by positivity)
      (mul_le_mul_of_nonneg_left hGap (by linarith)))
  by_cases hc : l < u + v ∧ u + v < r
  · simpa only [if_pos hc, if_pos (hcut.mpr hc)] using h
  · simpa only [if_neg hc, if_neg (fun hh => hc (hcut.mp hh))] using h

end LeanLab.KumchevLiu2007.BlockSplit628
