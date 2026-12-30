/-
Mikawa, DOI 10.21099/tkbjm/1496164156, page 359, display 22.
Used in Teräväinen, arXiv:1611.08585v2, display 8.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIIProgression

open Finset LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Group the squared quadratic phase sum by signed differences.
Each difference leaves an ordinary geometric sum on the overlap of two intervals. -/
theorem typeII_quadratic_phase_sq_le {A B : ℤ} (hAB : A ≤ B) (α : ℝ) :
    ‖∑ n ∈ Ioc A B, e (α * (n : ℝ) ^ 2)‖ ^ 2 ≤
      ∑ h ∈ Icc (A - B) (B - A), G (1 + ((B : ℝ) - A)) (2 * α * (h : ℝ)) := by
  let S := Ioc A B
  let H := Icc (A - B) (B - A)
  let z (n : ℤ) := e (α * (n : ℝ) ^ 2)
  let F (p : ℤ × ℤ) := z p.1 * (starRingEnd ℂ) (z p.2)
  let diff (p : ℤ × ℤ) := p.1 - p.2
  have hmaps (p : ℤ × ℤ) (hp : p ∈ S ×ˢ S) : diff p ∈ H := by
    obtain ⟨h₁, h₂⟩ := mem_product.mp hp
    have h₁' := mem_Ioc.mp h₁
    have h₂' := mem_Ioc.mp h₂
    exact mem_Icc.mpr ⟨by dsimp [diff]; omega, by dsimp [diff]; omega⟩
  have hsq : ‖∑ n ∈ S, z n‖ ^ 2 = ‖∑ p ∈ S ×ˢ S, F p‖ := by
    rw [sum_product]
    simp only [F, ← mul_sum, ← map_sum, ← sum_mul, norm_mul, Complex.norm_conj, pow_two]
  have hrow (h : ℤ) (hh : h ∈ H) :
      ‖∑ p ∈ (S ×ˢ S).filter (fun p => diff p = h), F p‖ ≤
        G (1 + ((B : ℝ) - A)) (2 * α * (h : ℝ)) := by
    let U := max A (A - h)
    let V := min B (B - h)
    let f : ℤ ↪ ℤ × ℤ := ⟨fun n => (n + h, n), fun _ _ he => congrArg Prod.snd he⟩
    have hf (n : ℤ) : f n = (n + h, n) := rfl
    have hmap : (S ×ˢ S).filter (fun p => diff p = h) = (Ioc U V).map f := by
      ext p
      simp only [S, diff, U, V, mem_filter, mem_product, mem_Ioc,
        mem_map, hf, max_lt_iff, le_min_iff]
      constructor
      · rintro ⟨⟨⟨hp₁a, hp₁b⟩, hp₂a, hp₂b⟩, hdiff⟩
        exact ⟨p.2, ⟨⟨hp₂a, by omega⟩, hp₂b, by omega⟩, Prod.ext (by omega) rfl⟩
      · rintro ⟨n, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, ha, hb⟩, by omega⟩
    have hphase :
        (∑ n ∈ Ioc U V, F (f n)) =
          e (α * (h : ℝ) ^ 2) * ∑ n ∈ Ioc U V, e ((n : ℝ) * (2 * α * (h : ℝ))) := by
      rw [mul_sum]
      refine sum_congr rfl fun n _ => ?_
      simp only [hf, F, z, ← e_neg, ← e_add, Int.cast_add]
      congr 1
      ring
    rw [hmap, sum_map, hphase, norm_mul, norm_e, one_mul]
    by_cases hUV : U ≤ V
    · have hk := norm_additive_residue_le (m₀ := 0) (L := 1) hUV (by decide)
        (2 * α * (h : ℝ))
      simp only [Int.modEq_one, filter_true, Int.cast_one, div_one, one_mul] at hk
      refine hk.trans (G_mono ?_ _)
      have hUa : (A : ℝ) ≤ U := by exact_mod_cast le_max_left A (A - h)
      have hVb : (V : ℝ) ≤ B := by exact_mod_cast min_le_left B (B - h)
      linarith only [hUa, hVb]
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hUV), sum_empty, norm_zero]
      have hAB' : (A : ℝ) ≤ B := by exact_mod_cast hAB
      exact G_nonneg (by linarith only [hAB']) _
  change ‖∑ n ∈ S, z n‖ ^ 2 ≤ ∑ h ∈ H, _
  rw [hsq, ← sum_fiberwise_of_maps_to hmaps F]
  exact (norm_sum_le _ _).trans (sum_le_sum hrow)

#print axioms typeII_quadratic_phase_sq_le

end LeanLab.Teravainen2016
