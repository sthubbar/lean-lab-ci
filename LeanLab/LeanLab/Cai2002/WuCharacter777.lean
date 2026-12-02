/-
Wu 1993, page 116, display 3.1, in the unweighted prime form of display 1.7.
Source https://doi.org/10.1093/qmath/44.1.109
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.WuTheorem2
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

open Finset Real
open scoped Classical

namespace LeanLab.Cai2002

/-- The progression error in Wu page 111 display 1.7 is the orthogonality
average of the twisted prime counts. The logarithmic integral belongs to
the principal character. This is the prime count form of display 3.1 on
page 116. -/
theorem wuH1_characters777 (z h : ℝ) (q a l : ℕ) [NeZero q] (ha : a.Coprime q) :
    let primes := (range (⌊z + h⌋₊ + 1)).filter (fun p =>
      p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧ ((l * p : ℕ) : ℝ) ≤ z + h)
    let main := ∫ t in z / l..(z + h) / l, 1 / log t
    (wuH1 z h q a l : ℂ) =
      (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) *
        ((∑ p ∈ primes, χ ((l * p : ℕ) : ZMod q)) -
          if χ = 1 then (main : ℂ) else 0)) / (q.totient : ℂ) := by
  intro primes main
  let count := (primes.filter (fun p => l * p ≡ a [MOD q])).card
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hcount : wuH1 z h q a l = (count : ℝ) - 1 / (q.totient : ℝ) * main := by
    unfold wuH1
    simp [count, primes, main, Finset.filter_filter, and_assoc]
  have horth :
      (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) *
        ∑ p ∈ primes, χ ((l * p : ℕ) : ZMod q)) = (count : ℂ) * (q.totient : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit]
    have hcongr (p : ℕ) : (a : ZMod q) = ((l * p : ℕ) : ZMod q) ↔ l * p ≡ a [MOD q] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    simp_rw [hcongr]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hone : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) = 1 := by
    obtain ⟨u, hu⟩ := hunit
    rw [← hu, ZMod.inv_coe_unit, MulChar.one_apply_coe]
  have hmain :
      (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) *
        (if χ = 1 then (main : ℂ) else 0)) = (main : ℂ) := by
    rw [Finset.sum_eq_single 1
      (fun χ _ hχ => by rw [ite_eq_right hχ, mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim), ite_eq_left rfl, hone, one_mul]
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [hcount]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_natCast]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [horth, hmain]
  field_simp

/-- The weighted progression error is bounded by the principal term and
the sum of the nonprincipal character terms. This is the fixed modulus
prime count form of Wu page 116 display 3.2. -/
theorem wuH1_character_bound777 (z h : ℝ) (q a : ℕ) [NeZero q] (ha : a.Coprime q)
    (E : Finset ℕ) (g : ℕ → ℝ) :
    let twist := fun (l : ℕ) (χ : DirichletCharacter ℂ q) =>
      ∑ p ∈ (range (⌊z + h⌋₊ + 1)).filter (fun p =>
        p.Prime ∧ z < ((l * p : ℕ) : ℝ) ∧ ((l * p : ℕ) : ℝ) ≤ z + h),
        χ ((l * p : ℕ) : ZMod q)
    let main := fun l : ℕ => ∫ t in z / l..(z + h) / l, 1 / log t
    |∑ l ∈ E, g l * wuH1 z h q a l| ≤
      (‖∑ l ∈ E, (g l : ℂ) * (twist l 1 - (main l : ℂ))‖ +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖∑ l ∈ E, (g l : ℂ) * twist l χ‖) / (q.totient : ℝ) := by
  intro twist main
  let part := fun χ : DirichletCharacter ℂ q =>
    ∑ l ∈ E, (g l : ℂ) * (twist l χ - if χ = 1 then (main l : ℂ) else 0)
  have hsum :
      ((∑ l ∈ E, g l * wuH1 z h q a l : ℝ) : ℂ) =
        (∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * part χ) / (q.totient : ℂ) := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    simp_rw [wuH1_characters777 z h q a _ ha, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    change (∑ l ∈ E, ∑ χ : DirichletCharacter ℂ q,
      (g l : ℂ) * (χ ((a : ZMod q)⁻¹) *
        (twist l χ - if χ = 1 then (main l : ℂ) else 0))) / (q.totient : ℂ) = _
    rw [Finset.sum_comm]
    simp only [part, Finset.mul_sum, mul_left_comm ((g _ : ℝ) : ℂ)]
  have hunit : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hone : (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) = 1 := by
    obtain ⟨u, hu⟩ := hunit
    rw [← hu, ZMod.inv_coe_unit, MulChar.one_apply_coe]
  have hp : part 1 = ∑ l ∈ E, (g l : ℂ) * (twist l 1 - (main l : ℂ)) := by
    simp [part]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hsum, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← hp, ← Finset.sum_erase_add _ _ (Finset.mem_univ 1), hone, one_mul]
  rw [add_comm]
  calc
    _ ≤ ‖part 1‖ + ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        χ ((a : ZMod q)⁻¹) * part χ‖ := norm_add_le _ _
    _ ≤ _ := by
      refine add_le_add le_rfl ?_
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ hχ => ?_)
      have hχ' := (mem_erase.mp hχ).1
      rw [norm_mul, show part χ = ∑ l ∈ E, (g l : ℂ) * twist l χ by simp [part, hχ']]
      simpa using mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (norm_nonneg _)

end LeanLab.Cai2002
