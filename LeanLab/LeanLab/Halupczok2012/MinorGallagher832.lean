import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory Set
open LeanLab.Halupczok2012.Decomp398a (phase)
open scoped Classical ArithmeticFunction.vonMangoldt
open LeanLab.BHP1997.Gallagher605

/-- Perelli Pintz 1993 page 47 display 21. The finite Gallagher inequality
applies with interval length h over two and frequency radius one over h.
AI wrote the Lean code. Goldbach is open. -/
theorem leaf_B9_proved : StmtB9 := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro Y h q _ χ hY hh
  have hh0 : 0 < h := by linarith
  have hh2 : 0 < h / 2 := by positivity
  let S := kRange 0 Y
  let a (n : ℕ) : ℂ := (Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ
  let f (x : ℝ) : ℝ := ‖winSum Y χ x (h / 2)‖ ^ 2
  have hne : ∀ᵐ x : ℝ, ∀ n : ℕ, x ≠ (n : ℝ) := ae_all_iff.mpr fun n => by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_eq_eq_singleton] using (measure_singleton (n : ℝ))
  have hwin : frequencyWindow S a (fun n : ℕ => (n : ℝ)) (h / 2) =ᵐ[volume]
      fun x => winSum Y χ x (h / 2) := by
    filter_upwards [hne] with x hx
    unfold frequencyWindow winSum
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    have he : x ∈ Set.Icc ((n : ℝ) - h / 2) n ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ x + h / 2 := by
      simp only [Set.mem_Icc]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨lt_of_le_of_ne h₂ (hx n), by linarith⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨by linarith, h₁.le⟩
    simp only [Set.indicator_apply, he, a]
  have hae : (fun x : ℝ => ‖frequencyWindow S a (fun n : ℕ => (n : ℝ)) (h / 2) x‖ ^ 2)
      =ᵐ[volume] f := hwin.mono fun x hx => by simp only [f, hx]
  have hi : Integrable f := (integrable_congr hae).mp
    (integrable_frequencyWindow_energy S a (fun n : ℕ => (n : ℝ)) (h / 2))
  have hG := gallagher_window_smoothing S a (fun n : ℕ => (n : ℝ)) hh2
    (show 0 ≤ 1 / h by positivity) (show h / 2 * (1 / h) ≤ 1 / 2 by field_simp; norm_num)
  rw [intervalIntegral.integral_of_le (by linarith [show 0 ≤ 1 / h by positivity]),
    ← integral_Icc_eq_integral_Ioc, integral_congr_ae hae] at hG
  have hconst : Real.pi ^ 2 / (4 * (h / 2) ^ 2) = Real.pi ^ 2 / h ^ 2 := by ring_nf
  rw [hconst] at hG
  change (∫ t in Set.Icc (-(1 / h)) (1 / h), ‖W2 Y χ t‖ ^ 2) ≤
    Real.pi ^ 2 / h ^ 2 * ∫ x, f x at hG
  have hsupport (x : ℝ) (hx : x ∉ Set.Icc (-(h / 2)) Y) : f x = 0 := by
    have hW : winSum Y χ x (h / 2) = 0 := by
      unfold winSum
      apply sum_eq_zero
      intro n hn
      obtain ⟨hn, hxn, hnx⟩ := mem_filter.mp hn
      obtain ⟨-, hn0, hnY⟩ := mem_filter.mp hn
      exact (hx ⟨by linarith, by linarith⟩).elim
    simp [f, hW]
  have hf0 (x : ℝ) : 0 ≤ f x := by dsimp [f]; positivity
  have hi0 (S : Set ℝ) (x : ℝ) : 0 ≤ S.indicator f x := by
    by_cases hx : x ∈ S
    · simpa only [indicator_of_mem hx] using hf0 x
    · simp only [indicator_of_notMem hx, le_refl]
  have hpieces : (∫ x, f x) ≤
      (∫ x in Set.Icc (100 * h) Y, f x) + ∫ x in Set.Icc (-(h / 2)) (100 * h), f x := by
    let U := Set.Icc (100 * h) Y
    let V := Set.Icc (-(h / 2)) (100 * h)
    have hUi := hi.indicator (measurableSet_Icc : MeasurableSet U)
    have hVi := hi.indicator (measurableSet_Icc : MeasurableSet V)
    calc
      _ ≤ ∫ x, U.indicator f x + V.indicator f x := by
        apply integral_mono hi (hUi.add hVi)
        intro x
        change f x ≤ U.indicator f x + V.indicator f x
        by_cases hx : x ∈ Set.Icc (-(h / 2)) Y
        · rcases le_total x (100 * h) with h | h
          · rw [indicator_of_mem (show x ∈ V from ⟨hx.1, h⟩)]
            exact le_add_of_nonneg_left (hi0 U x)
          · rw [indicator_of_mem (show x ∈ U from ⟨h, hx.2⟩)]
            exact le_add_of_nonneg_right (hi0 V x)
        · rw [hsupport x hx]
          exact add_nonneg (hi0 U x) (hi0 V x)
      _ = _ := by
        rw [integral_add hUi hVi, integral_indicator measurableSet_Icc,
          integral_indicator measurableSet_Icc]
  exact hG.trans (mul_le_mul_of_nonneg_left hpieces (by positivity))

end LeanLab.Halupczok2012.Split398aMinor
