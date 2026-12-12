import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.Linnik.Decomp1532b

/-!
The Gallagher window bound used by Perelli and Pintz 1993 on page 47.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF: Perelli and Pintz 1993 page 47 display 21.
Apply Gallagher 1970 page 330 Lemma 1 to the finite twisted sum.
The window is supported between minus half h and Y. Class MEDIUM. -/
theorem leaf_B9_proved : StmtB9 := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro Y h q _ χ hY hh
  let δ := h / 2
  let T := 1 / h
  let a (n : ℕ) : ℂ := (Λ n : ℂ) * χ n - deltaChi χ
  let s := kRange 0 Y
  let w (x : ℝ) : ℂ := LeanLab.Linnik.Decomp1532b.frequencyWindow s a (fun n => (n : ℝ)) δ x
  let f (x : ℝ) : ℝ := ‖winSum Y χ x δ‖ ^ 2
  have hh0 : 0 < h := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hδT : δ * T ≤ 1 / 2 := by dsimp [δ, T]; field_simp <;> linarith
  have hg := LeanLab.Linnik.Decomp1532b.gallagher_window_smoothing s a
    (fun n => (n : ℝ)) hδ hT hδT
  have hbound :
      (∫ η in Set.Icc (-T) T, ‖W2 Y χ η‖ ^ 2) ≤
        Real.pi ^ 2 / h ^ 2 * ∫ x : ℝ, ‖w x‖ ^ 2 := by
    have he : Real.pi ^ 2 / (4 * δ ^ 2) = Real.pi ^ 2 / h ^ 2 := by
      dsimp [δ]
      ring
    rw [he, intervalIntegral.integral_of_le (by linarith : -T ≤ T)] at hg
    rw [integral_Icc_eq_integral_Ioc]
    exact hg
  have hne : ∀ᵐ x : ℝ ∂volume, ∀ n : ℕ, x ≠ (n : ℝ) := by
    rw [ae_all_iff]
    intro n
    exact Measure.ae_ne _ _
  have hwindow : (fun x => ‖w x‖ ^ 2) =ᵐ[volume] f := by
    filter_upwards [hne] with x hx
    congr 2
    unfold w LeanLab.Linnik.Decomp1532b.frequencyWindow winSum
    rw [sum_filter]
    apply sum_congr rfl
    intro n _
    have he : x ∈ Set.Icc ((n : ℝ) - δ) (n : ℝ) ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ x + δ := by
      rw [Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2.lt_of_ne (hx n), by linarith⟩,
        fun ⟨h1, h2⟩ => ⟨by linarith, h1.le⟩⟩
    simp only [Set.indicator_apply, he, a]
  have hf : Integrable f :=
    (LeanLab.Linnik.Decomp1532b.integrable_frequencyWindow_energy s a
      (fun n => (n : ℝ)) δ).congr hwindow
  have hsupport (x : ℝ) (hx : x ∉ Set.Icc (-δ) Y) : f x = 0 := by
    have hempty : (kRange 0 Y).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + δ) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn h_n
      have hn' := (mem_filter.mp hn).2
      exact hx ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
    simp [f, winSum, hempty]
  have hsplit :
      (∫ x : ℝ, f x) ≤ (∫ x in Set.Icc (100 * h) Y, f x) +
        ∫ x in Set.Icc (-δ) (100 * h), f x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]
    by_cases hmid : 100 * h ≤ Y
    · rw [add_comm, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -δ ≤ Y),
        ← intervalIntegral.integral_of_le (by dsimp [δ]; linarith : -δ ≤ 100 * h),
        ← intervalIntegral.integral_of_le hmid,
        intervalIntegral.integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable]
    · refine (setIntegral_mono_set hf.integrableOn (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right (le_of_not_ge hmid)))).trans ?_
      exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  refine hbound.trans ?_
  rw [integral_congr_ae hwindow]
  exact mul_le_mul_of_nonneg_left hsplit (by positivity)

end LeanLab.Halupczok2012.Split398aMinor
