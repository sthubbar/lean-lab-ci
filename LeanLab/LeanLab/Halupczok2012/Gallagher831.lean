import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.ExceptionalSet.WindowParseval264

/-!
Gallagher's continuous inequality in Perelli and Pintz 1993 page 47 display 21.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Gallagher831

open Finset MeasureTheory Split398aMinor
open LeanLab.ExceptionalSet.WindowParseval264
open scoped Classical ArithmeticFunction.vonMangoldt

/-- LEAF. Perelli and Pintz 1993 page 47 display 21. Class MEDIUM.
The symmetric Gallagher bound for the finite character polynomial has the
stated two spatial integrals of its moving short window sum. -/
theorem character_window_gallagher : StmtB9 := by
  refine ⟨Real.pi ^ 2, by positivity, ?_⟩
  intro Y h q _ χ _hY hh
  let H := h / 2
  let T := 1 / h
  have hh0 : 0 < h := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  let W := kRange 0 Y
  let e : ℕ ↪ ℤ := ⟨fun n => (n : ℤ), Int.ofNat_injective⟩
  let S := W.map e
  let b := fun n : ℕ => (Λ n : ℂ) * χ (n : ZMod q) - deltaChi χ
  let a := fun n : ℤ => b n.toNat
  have hf (t : ℝ) : W2 Y χ (-t) = ∑ n ∈ S, a n *
      Complex.exp ((-2 * Real.pi * t * Complex.I) * (n : ℝ)) := by
    unfold W2 S
    rw [Finset.sum_map]
    apply sum_congr rfl
    intro n hn
    simp only [a, e, Function.Embedding.coeFn_mk, Int.toNat_natCast, Int.cast_natCast, b]
    congr 1
    unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e
    push_cast
    ring_nf
  have hm (x : ℝ) : window S a H x = winSum Y χ x H := by
    rw [window_eq_sum_filter, winSum, sum_filter, sum_filter]
    unfold S
    rw [Finset.sum_map]
    apply sum_congr rfl
    intro n hn
    simp [a, b, e]
  have hmem := window_memLp S a H 2
  have hi := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hb := window_bound S a hT
  have hHT : 1 / (2 * T) = H := by
    dsimp [T, H]
    field_simp
  simp_rw [hHT, ← hf, hm] at hb
  rw [intervalIntegral.integral_comp_neg (f := fun t => ‖W2 Y χ t‖ ^ 2), neg_neg,
    intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc] at hb
  simp_rw [hm] at hi
  let f := fun x : ℝ => ‖winSum Y χ x H‖ ^ 2
  have hf0 (x : ℝ) : 0 ≤ f x := sq_nonneg _
  have hfsupp : (∫ x in Set.Icc (-H) Y, f x) = ∫ x, f x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hw : (W.filter (fun n : ℕ => x < (n : ℝ) ∧ (n : ℝ) ≤ x + H)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hn, hxn, hnx⟩ := mem_filter.mp hn
      obtain ⟨hn0, hnY⟩ := (Fourier398.window_mem 0 Y n).mp hn
      exact hx ⟨by linarith, by linarith⟩
    simp only [f, winSum, ← show W = kRange 0 Y by rfl, hw, sum_empty, norm_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hsplit : (∫ x, f x) ≤ (∫ x in Set.Icc (100 * h) Y, f x) +
      ∫ x in Set.Icc (-H) (100 * h), f x := by
    rw [← hfsupp]
    by_cases hY' : 100 * h ≤ Y
    · have hH' : -H ≤ 100 * h := by dsimp [H]; linarith
      simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hY',
        ← intervalIntegral.integral_of_le hH', ← intervalIntegral.integral_of_le (hH'.trans hY')]
      rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
    · have hs : Set.Icc (-H) Y ⊆ Set.Icc (-H) (100 * h) := Set.Icc_subset_Icc_right (by linarith)
      refine (setIntegral_mono_set hi.integrableOn (ae_of_all _ hf0) hs.eventuallyLE).trans ?_
      exact le_add_of_nonneg_left (setIntegral_nonneg measurableSet_Icc (fun x _ => hf0 x))
  calc
    _ ≤ Real.pi ^ 2 * T ^ 2 * (∫ x, f x) := hb
    _ = (Real.pi ^ 2 / h ^ 2) * (∫ x, f x) := by
      dsimp [T]
      rw [div_pow, one_pow, div_eq_mul_inv, one_mul, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (by positivity)

end LeanLab.Halupczok2012.Gallagher831
