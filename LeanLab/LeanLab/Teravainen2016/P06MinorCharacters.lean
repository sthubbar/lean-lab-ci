/-
Teräväinen, arXiv:1611.08585v2, page 33, display 8.3.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- Remove the product residue condition by a single Dirichlet character.
The summand may retain the progression at the base modulus and any interval cut. -/
theorem typeII_exists_character_ge_product_residue {ι κ : Type*}
    {q : ℕ} [NeZero q] (S : Finset ι) (T : Finset κ)
    (x : ι → ZMod q) (y : κ → ZMod q) {c : ZMod q} (hc : IsUnit c)
    (F : ι → κ → ℂ) :
    ∃ χ : DirichletCharacter ℂ q,
      ‖∑ m ∈ S, ∑ n ∈ T, if x m * y n = c then F m n else 0‖ ≤
        ‖∑ m ∈ S, ∑ n ∈ T, χ (x m) * χ (y n) * F m n‖ := by
  let Z := ∑ m ∈ S, ∑ n ∈ T, if x m * y n = c then F m n else 0
  let W (χ : DirichletCharacter ℂ q) := ∑ m ∈ S, ∑ n ∈ T, χ (x m) * χ (y n) * F m n
  have hφN := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast hφN
  have hcard : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have horth : (q.totient : ℂ) * Z = ∑ χ : DirichletCharacter ℂ q, χ c⁻¹ * W χ := by
    simp only [Z, W, mul_sum]
    rw [sum_comm (t := S)]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm (t := T)]
    refine sum_congr rfl fun n _ => ?_
    symm
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, (χ c⁻¹ * χ (x m * y n)) * F m n := by
        refine sum_congr rfl fun χ _ => ?_
        rw [map_mul]
        ring
      _ = _ := by
        rw [← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hc]
        by_cases h : x m * y n = c
        · rw [ite_eq_left h, ite_eq_left h.symm]
        · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul, mul_zero]
  obtain ⟨χ, _, hχ⟩ := exists_max_image (univ : Finset (DirichletCharacter ℂ q))
    (fun ψ => ‖W ψ‖) ⟨1, mem_univ _⟩
  refine ⟨χ, le_of_mul_le_mul_left ?_ hφ⟩
  calc
    (q.totient : ℝ) * ‖Z‖ = ‖(q.totient : ℂ) * Z‖ := by rw [norm_mul, norm_natCast]
    _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖ψ c⁻¹ * W ψ‖ := by
      rw [horth]
      exact norm_sum_le _ _
    _ ≤ ∑ ψ : DirichletCharacter ℂ q, ‖W χ‖ := by
      refine sum_le_sum fun ψ hψ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans (hχ ψ hψ)
    _ = _ := by rw [sum_const, card_univ, hcard, nsmul_eq_mul]

end LeanLab.Teravainen2016.P06
