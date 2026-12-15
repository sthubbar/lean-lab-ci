import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.ExceptionalSet.WindowParseval264

/-!
The window estimate in Perelli and Pintz 1993 page 47 display 21.
Specialize the finite Fourier integral form of Gallagher 1970 Lemma 1.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMinor

open Finset MeasureTheory
open LeanLab.Halupczok2012.Decomp398a (phase)
open scoped Classical ArithmeticFunction.vonMangoldt

/-- Perelli and Pintz 1993 page 47 display 21. Gallagher's bound for the
short Fourier integral, with the moving window split at one hundred times
its scale. Exact twin of `leaf_B9`. -/
theorem gallagher_display21_proved : StmtB9 := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro Y h q _ χ _hY hh
  let S : Finset ℤ := (kRange 0 Y).map Nat.castEmbedding
  let a (n : ℤ) : ℂ := (Λ n.toNat : ℂ) * χ (n.toNat : ZMod q) - deltaChi χ
  let T : ℝ := 1 / h
  have hT : 0 < T := by dsimp [T]; positivity
  have hhT : 1 / (2 * T) = h / 2 := by dsimp [T]; field_simp
  have hpoly (t : ℝ) :
      (∑ n ∈ S, a n * Complex.exp ((-2 * Real.pi * t * Complex.I) * (n : ℝ))) =
        W2 Y χ (-t) := by
    unfold W2 phase LeanLab.PNTPort.LargeSieve.e
    dsimp only [S]
    rw [sum_map]
    refine sum_congr rfl fun n _ => ?_
    simp only [a, Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast]
    congr 2
    push_cast
    ring
  have hwin (x : ℝ) :
      LeanLab.ExceptionalSet.WindowParseval264.window S a (h / 2) x = winSum Y χ x (h / 2) := by
    rw [LeanLab.ExceptionalSet.WindowParseval264.window_eq_sum_filter]
    unfold winSum
    rw [sum_filter, show S = (kRange 0 Y).map Nat.castEmbedding from rfl, sum_map, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [a, Nat.castEmbedding_apply, Int.toNat_natCast, Int.cast_natCast]
  have hG := LeanLab.ExceptionalSet.WindowParseval264.window_bound S a hT
  simp_rw [hpoly, hhT, hwin] at hG
  have hflip : (∫ t in (-T)..T, ‖W2 Y χ (-t)‖ ^ 2) =
      ∫ t in (-T)..T, ‖W2 Y χ t‖ ^ 2 := by
    simpa only [neg_neg] using
      (intervalIntegral.integral_comp_neg (fun t : ℝ => ‖W2 Y χ t‖ ^ 2) (a := -T) (b := T))
  rw [hflip, intervalIntegral.integral_of_le (neg_le_self hT.le),
    ← integral_Icc_eq_integral_Ioc] at hG
  have hcoef : Real.pi ^ 2 * T ^ 2 = Real.pi ^ 2 / h ^ 2 := by dsimp [T]; ring
  rw [hcoef] at hG
  let F : ℝ → ℝ := fun x => ‖winSum Y χ x (h / 2)‖ ^ 2
  have hLp := LeanLab.ExceptionalSet.WindowParseval264.window_memLp S a (h / 2) 2
  rw [show LeanLab.ExceptionalSet.WindowParseval264.window S a (h / 2) =
    (fun x => winSum Y χ x (h / 2)) from funext hwin] at hLp
  have hFin : Integrable F := hLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  let L : Set ℝ := Set.Icc (-(h / 2)) (100 * h)
  let R : Set ℝ := Set.Ioc (100 * h) Y
  have hd : Disjoint L R := Set.disjoint_left.mpr fun _ hxL hxR => hxR.1.not_ge hxL.2
  have hzero (x : ℝ) (hx : x ∉ L ∪ R) : F x = 0 := by
    have hempty :
        ((kRange 0 Y).filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + h / 2)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro n hn hnx
      have hnY : (n : ℝ) ≤ Y := by
        unfold kRange at hn
        simpa only [zero_add] using (mem_filter.mp hn).2.2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hxl : -(h / 2) ≤ x := by linarith [hnx.2]
      have hxr : x ≤ Y := hnx.1.le.trans hnY
      apply hx
      rcases le_or_gt x (100 * h) with h | h
      · exact Or.inl ⟨hxl, h⟩
      · exact Or.inr ⟨h, hxr⟩
    simp [F, winSum, hempty]
  have hsplit := (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) hzero).symm
  rw [setIntegral_union hd measurableSet_Ioc hFin.integrableOn hFin.integrableOn] at hsplit
  change (∫ x, F x) = (∫ x in Set.Icc (-(h / 2)) (100 * h), F x) +
    ∫ x in Set.Ioc (100 * h) Y, F x at hsplit
  rw [← integral_Icc_eq_integral_Ioc, add_comm] at hsplit
  change (∫ t in Set.Icc (-T) T, ‖W2 Y χ t‖ ^ 2) ≤
    Real.pi ^ 2 / h ^ 2 * ∫ x, F x at hG
  rw [hsplit] at hG
  exact hG

end LeanLab.Halupczok2012.Split398aMinor
