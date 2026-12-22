/-
The finite character inversion behind P0029 page 27 display 7.10.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

namespace LeanLab.BhowmikGrimmelt2026

/-- Summing the coefficients against all characters recovers a function on
units, multiplied by the totient. The result is zero off the units. -/
theorem character_inversion_on_units902 {q : ℕ} [NeZero q] (F : ZMod q → ℂ) (b : ZMod q) :
    (∑ χ : DirichletCharacter ℂ q,
      (∑ a : ZMod q, starRingEnd ℂ (χ a) * F a) * χ b) =
        if IsUnit b then (Nat.totient q : ℂ) * F b else 0 := by
  classical
  have hstar (χ : DirichletCharacter ℂ q) (a : ZMod q) :
      starRingEnd ℂ (χ a) = χ⁻¹ a := by
    change star (χ a) = χ⁻¹ a
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have horth (a : ZMod q) : (∑ χ : DirichletCharacter ℂ q, χ⁻¹ a * χ b) =
      if a = b ∧ IsUnit a then (Nat.totient q : ℂ) else 0 := by
    by_cases ha : IsUnit a
    · have hInv (χ : DirichletCharacter ℂ q) : χ⁻¹ a = χ a⁻¹ := by
        rw [MulChar.inv_apply_eq_inv']
        have hne : χ a ≠ 0 := MulChar.apply_ne_zero_iff.mpr ha
        apply mul_left_cancel₀ hne
        rw [mul_inv_cancel₀ hne, ← map_mul, ZMod.mul_inv_of_unit a ha, map_one]
      simp_rw [hInv]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b]
      simp [ha]
    · rw [Finset.sum_eq_zero (fun χ _ => by rw [MulChar.map_nonunit _ ha, zero_mul])]
      simp [ha]
  calc
    _ = ∑ a : ZMod q, F a * ∑ χ : DirichletCharacter ℂ q, χ⁻¹ a * χ b := by
      simp_rw [hstar, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun χ _ => by ring))
    _ = _ := by
      simp_rw [horth]
      by_cases hb : IsUnit b
      · rw [ite_eq_left hb, Finset.sum_eq_single b]
        · simp [hb, mul_comm]
        · intro a _ hab
          simp [hab]
        · simp
      · rw [ite_eq_right hb]
        exact Finset.sum_eq_zero fun a _ => by
          have hab : ¬ (a = b ∧ IsUnit a) := fun h => hb (h.1 ▸ h.2)
          simp [hab]

/-- With positive Gauss and target phases, character inversion on two
unit inputs produces the sum of both inputs and the target in the additive
phase. This tracks the phase convention in the lab definition of `Aq`. -/
theorem character_pair_positive_phase902 {q : ℕ} [NeZero q] (n k N : ZMod q)
    (hn : IsUnit n) (hk : IsUnit k) :
    let K := fun b : ZMod q => ∑ χ : DirichletCharacter ℂ q,
      (∑ a : ZMod q, starRingEnd ℂ (χ a) * ZMod.stdAddChar a) * χ b
    (∑ a : ZMod q, if IsUnit a then K (a * n) * K (a * k) * ZMod.stdAddChar (a * N) else 0) =
      (Nat.totient q : ℂ) ^ 2 *
        ∑ a : ZMod q, if IsUnit a then ZMod.stdAddChar (a * (n + k + N)) else 0 := by
  classical
  dsimp only
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : IsUnit a
  · rw [ite_eq_left ha, ite_eq_left ha, character_inversion_on_units902,
      character_inversion_on_units902, ite_eq_left (ha.mul hn), ite_eq_left (ha.mul hk)]
    rw [mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  · simp [ha]

/-- At modulus three and unit indices two and two, a positive target phase
at target four gives a different coefficient from the negative target phase
of the Fourier integral. This checks the two signs in the lab convention. -/
theorem character_pair_phase_sign_obstruction902 :
    (∑ a : ZMod 3, if IsUnit a then ZMod.stdAddChar (a * (2 + 2 + 4)) else 0) ≠
      ∑ a : ZMod 3, if IsUnit a then ZMod.stdAddChar (a * (2 + 2 - 4)) else 0 := by
  have hpos : (2 + 2 + 4 : ZMod 3) = 2 := by decide
  have hneg : (2 + 2 - 4 : ZMod 3) = 0 := by decide
  have hne : (2 : ZMod 3) ≠ 0 := by decide
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  classical
  have hfull : ∑ a : ZMod 3, ZMod.stdAddChar (a * 2) = 0 := by
    rw [AddChar.sum_mulShift (2 : ZMod 3) (ZMod.isPrimitive_stdAddChar 3)]
    simp [hne]
  let A : Finset (ZMod 3) := Finset.univ.erase 0
  have hfilter : (Finset.univ.filter fun a : ZMod 3 => IsUnit a) = A := by
    ext a
    simp [A, isUnit_iff_ne_zero]
  rw [hpos, hneg, ← Finset.sum_filter, ← Finset.sum_filter, hfilter]
  have hsum := Finset.sum_erase_add (Finset.univ : Finset (ZMod 3))
    (fun a => ZMod.stdAddChar (a * 2)) (Finset.mem_univ 0)
  rw [zero_mul, AddChar.map_zero_eq_one, hfull] at hsum
  change (∑ a ∈ A, ZMod.stdAddChar (a * 2)) + 1 = 0 at hsum
  have hcard : A.card = 2 := by
    change (Finset.univ.erase (0 : ZMod 3)).card = 2
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hb : ∑ a ∈ A, ZMod.stdAddChar (a * 0) = 2 := by
    simp [hcard, AddChar.map_zero_eq_one]
  rw [hb]
  intro h
  rw [h] at hsum
  norm_num at hsum

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.character_inversion_on_units902
#print axioms LeanLab.BhowmikGrimmelt2026.character_pair_positive_phase902
#print axioms LeanLab.BhowmikGrimmelt2026.character_pair_phase_sign_obstruction902
