import LeanLab.ExceptionalSet.WeightedGallagher264
import LeanLab.LanguascoPintzZaccagnini2007.ArcDefinitions131

/-!
Pintz 2018 page 13 Lemma 4.11 and page 23 displays 8.3 to 8.5.
The real-frequency Gallagher inequality gives the variance on the conductor interval.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory

/-- Gallagher's inequality with the native Fourier phase and the exact support
of the moving window. The coefficients and their weights may be complex. -/
theorem pintz_gallagher_supported900 (S : Finset ℕ) (a : ℕ → ℂ) {A B κ : ℝ}
    (hκ : 0 < κ) (hS : ∀ n ∈ S, A ≤ (n : ℝ) ∧ (n : ℝ) ≤ B) :
    (∫ η in -κ..κ, ‖∑ n ∈ S, a n * phase131 (n * η)‖ ^ 2) ≤
      Real.pi ^ 2 * κ ^ 2 * ∫ x : ℝ in Set.Icc (A - 1 / (2 * κ)) B,
        ‖∑ n ∈ S.filter (fun (n : ℕ) => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 1 / (2 * κ)), a n‖ ^ 2 := by
  let F (x : ℝ) :=
    ‖∑ n ∈ S.filter (fun (n : ℕ) => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 1 / (2 * κ)), a n‖ ^ 2
  let U := Set.Icc (A - 1 / (2 * κ)) B
  have h := LeanLab.ExceptionalSet.WeightedGallagher264.real_frequency_gallagher
    S (fun n => (n : ℝ)) a hκ
  have hphase (n : ℕ) (η : ℝ) :
      Complex.exp ((2 * (Real.pi : ℂ) * (η : ℂ) * Complex.I) * ((n : ℝ) : ℂ)) =
        phase131 ((n : ℝ) * η) := by
    unfold phase131
    congr 1
    push_cast
    ring
  simp_rw [hphase] at h
  have hzero (x : ℝ) (hx : x ∉ U) : F x = 0 := by
    have he : S.filter (fun (n : ℕ) => x < (n : ℝ) ∧ (n : ℝ) ≤ x + 1 / (2 * κ)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn hw
      obtain ⟨hnA, hnB⟩ := hS n hn
      exact hx ⟨by linarith [hw.2], hw.1.le.trans hnB⟩
    dsimp only [F]
    rw [he]
    simp
  have eqIntegral : (∫ x, F x) = ∫ x in U, F x := by
    rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hzero x hx]
  change _ ≤ Real.pi ^ 2 * κ ^ 2 * ∫ x in U, F x
  rw [← eqIntegral]
  exact h

/-- Pintz page 23 display 8.3. The squared conductor-window Fourier norm
is bounded by the moving-window variance of the strict prime-cutoff coefficients. -/
theorem pintz_gallagher_conductor900 {X r : ℕ} (hr : 0 < r) {Q : ℝ} (hQ : 0 < Q)
    (y : ℝ) (a : ℕ → ℂ) :
    let S := (Icc 1 X).filter (fun (n : ℕ) => y < (n : ℝ))
    let Y := (r : ℝ) * Q / 2
    let κ := 1 / ((r : ℝ) * Q)
    (∫ η in -κ..κ, ‖∑ n ∈ S, a n * phase131 (n * η)‖ ^ 2) ≤
      Real.pi ^ 2 / ((r : ℝ) * Q) ^ 2 * ∫ x : ℝ in Set.Icc (y - Y) X,
        ‖∑ n ∈ S.filter (fun (n : ℕ) => x < (n : ℝ) ∧ (n : ℝ) ≤ x + Y), a n‖ ^ 2 := by
  intro S Y κ
  have hr₀ : (0 : ℝ) < r := by exact_mod_cast hr
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hY : 1 / (2 * κ) = Y := by
    dsimp [κ, Y]
    field_simp [hr₀.ne', hQ.ne']
  have hscale : Real.pi ^ 2 * κ ^ 2 = Real.pi ^ 2 / ((r : ℝ) * Q) ^ 2 := by
    dsimp [κ]
    rw [div_pow, one_pow, mul_one_div]
  have hS (n : ℕ) (hn : n ∈ S) : y ≤ (n : ℝ) ∧ (n : ℝ) ≤ X := by
    obtain ⟨hn, hny⟩ := mem_filter.mp hn
    exact ⟨hny.le, by exact_mod_cast (mem_Icc.mp hn).2⟩
  simpa only [hY, hscale] using pintz_gallagher_supported900 S a hκ hS

#print axioms pintz_gallagher_supported900
#print axioms pintz_gallagher_conductor900

end LeanLab.LPZ2007
