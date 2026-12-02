import Mathlib
import LeanLab.PNTPort.BV.PolyaVinogradov

/-! Five existing proved Gauss lemmas moved unchanged from PV420Split1122.
Source Pomerance 2011 printed page 7 display 10 and Frolenkov displays 13 and 14.
AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.HelfgottMajor.PV420Split1122

open Real Finset

/-- Pomerance display 10 in exponential form, as quoted by Frolenkov display 14:
for χ primitive, `χ⁻¹(n) τ(χ) = ∑_x χ(x) e(n x / q)`. PROVED from Mathlib's
`gaussSum_mulShift_of_isPrimitive`. -/
theorem gauss_twist {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (n : ZMod q) :
    χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ x : ZMod q, χ x * ZMod.stdAddChar (n * x) := by
  rw [← gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ, gaussSum]
  rfl

/-- Frolenkov display 13, used by Pomerance: `|τ(χ)| = √q` for χ primitive. PROVED. -/
theorem norm_gauss {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ = sqrt q := by
  rw [← LeanLab.PNTPort.LargeSieve.normSq_gaussSum_of_isPrimitive hχ,
    Real.sqrt_sq (norm_nonneg _)]

/-- Reflection used for Pomerance display 10: `∑_x χ(x) e(n x/q) = χ(-1) ∑_x χ(x) e(-n x/q)`.
PROVED. -/
theorem sum_reflect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (n : ZMod q) :
    ∑ x : ZMod q, χ x * ZMod.stdAddChar (n * x) =
      χ (-1) * ∑ x : ZMod q, χ x * ZMod.stdAddChar (-(n * x)) := by
  have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun x => ?_
  simp only [Equiv.neg_apply, mul_neg, neg_neg]
  have hx : χ (-x) = χ (-1) * χ x := by rw [← map_mul, neg_one_mul]
  rw [hx]
  linear_combination (-(χ x * ZMod.stdAddChar (n * x))) * hsq

/-- Pomerance display 10, even case, as quoted by Frolenkov display 14 with χ⁻¹ in place of χ:
for χ primitive and even, `χ⁻¹(n) τ(χ) = ∑_x χ(x) cos(2π n x/q)`, the cosine written as
`(e(nx/q) + e(-nx/q))/2`. PROVED. -/
theorem gauss_twist_even {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (heven : χ (-1) = 1) (n : ZMod q) :
    χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ x : ZMod q, χ x *
      ((ZMod.stdAddChar (n * x) + ZMod.stdAddChar (-(n * x))) / 2) := by
  have h1 := gauss_twist hχ n
  have h2 := sum_reflect χ n
  rw [heven, one_mul] at h2
  simp only [mul_div_assoc', mul_add, add_div, sum_add_distrib, ← sum_div]
  rw [← h2, ← h1]; ring

/-- Pomerance display 10, odd case, as quoted by Frolenkov display 14 with χ⁻¹ in place of χ:
for χ primitive and odd, `χ⁻¹(n) τ(χ) = i ∑_x χ(x) sin(2π n x/q)`, the term `i sin` written as
`(e(nx/q) - e(-nx/q))/2`. PROVED. -/
theorem gauss_twist_odd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hodd : χ (-1) ≠ 1) (n : ZMod q) :
    χ⁻¹ n * gaussSum χ ZMod.stdAddChar = ∑ x : ZMod q, χ x *
      ((ZMod.stdAddChar (n * x) - ZMod.stdAddChar (-(n * x))) / 2) := by
  have hm : χ (-1) = -1 := by
    have hsq : χ (-1) * χ (-1) = 1 := by rw [← map_mul]; simp
    have : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) hodd
    · exact eq_neg_of_add_eq_zero_left h
  have h1 := gauss_twist hχ n
  have h2 := sum_reflect χ n
  rw [hm] at h2
  simp only [mul_div_assoc', mul_sub, sub_div, sum_sub_distrib, ← sum_div]
  have : ∑ x : ZMod q, χ x * ZMod.stdAddChar (-(n * x)) =
      -∑ x : ZMod q, χ x * ZMod.stdAddChar (n * x) := by rw [h2]; ring
  rw [this, ← h1]; ring

end LeanLab.HelfgottMajor.PV420Split1122
