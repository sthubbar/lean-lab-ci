/-
AI wrote the Lean code. Goldbach is open.
Split of the sealed statement yamada_nonexceptional_psi_scaled into four
leaves: the Chebyshev main term error, the principal character prime divisor
correction, the imprimitive character correction, and the primitive
nonprincipal character sum estimate. The four combine into the sealed
statement by the principal character decomposition and the triangle
inequality. No existing statement is changed.
-/
import LeanLab.ChenExplicit.SmallCharacters260

open Finset Real
open scoped Classical

noncomputable section
namespace LeanLab.ChenExplicit.SmallCharacters260

/-- LEAF. Chebyshev main term error. For every real x at least
exp (exp (117 / 10)), the Chebyshev psi function differs from x by less than
(1 / 4000000000) x / log x ^ 8. This bounds the main term of the principal
character before the prime divisor correction. -/
theorem leaf_chebyshev_psi_error (x : ℝ)
    (hx : exp (exp (117 / 10)) ≤ x) :
    |Chebyshev.psi x - x| < (1 / 4000000000 : ℝ) * x / log x ^ 8 := by
  sorry

/-- LEAF. Principal character prime divisor correction. For positive q at most
log x to the tenth and x at least exp (exp (117 / 10)), the principal
character sum differs from the Chebyshev psi function by less than
(1 / 4000000000) x / log x ^ 8. This bounds the contribution of prime powers
whose prime divides the modulus. -/
theorem leaf_principal_coprime_error (q : ℕ) [NeZero q] (x : ℝ)
    (hx : exp (exp (117 / 10)) ≤ x) (hq : (q : ℝ) ≤ log x ^ 10) :
    ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ <
      (1 / 4000000000 : ℝ) * x / log x ^ 8 := by
  sorry

/-- LEAF. Imprimitive character correction. For positive q at most log x to
the tenth and x at least exp (exp (117 / 10)), the total over nonprincipal
characters of the difference between each character sum and its primitive
character sum is less than (1 / 2000000000) x / log x ^ 8. This is the prime
power loss from the modulus when passing to primitive characters. -/
theorem leaf_imprimitive_psi_correction (q : ℕ) [NeZero q] (x : ℝ)
    (hx : exp (exp (117 / 10)) ≤ x) (hq : (q : ℝ) ≤ log x ^ 10) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖LeanLab.PNTPort.BV.psiChi x χ -
        LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖ <
      (1 / 2000000000 : ℝ) * x / log x ^ 8 := by
  sorry

/-- LEAF. Primitive nonprincipal character sum. For positive q at most log x
to the tenth, x at least exp (exp (117 / 10)), and no real zero of any
nonprincipal character L function strictly between 1 / 2 and 1, the total
primitive nonprincipal character sum is less than
(11999 / 1000000000) x / log x ^ 8. This is the zero density and explicit
formula estimate at the scaled cutoff. -/
theorem leaf_primitive_nonprincipal_sum (q : ℕ) [NeZero q] (x : ℝ)
    (hx : exp (exp (117 / 10)) ≤ x) (hq : (q : ℝ) ≤ log x ^ 10)
    (hfree : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ β : ℝ,
      1 / 2 < β → β < 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0) :
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
      ‖LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖ <
      (11999 / 1000000000 : ℝ) * x / log x ^ 8 := by
  sorry

/-- The split assembly: bound the principal character through the Chebyshev
main term and its prime divisor correction, bound the remaining characters
through the imprimitive correction and the primitive nonprincipal sum, add
the four estimates, and divide by x. -/
theorem yamada_nonexceptional_psi_scaled_split (q : ℕ) [NeZero q] (x : ℝ)
    (hx : exp (exp (117 / 10)) ≤ x) (hq : (q : ℝ) ≤ log x ^ 10)
    (hfree : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ β : ℝ,
      1 / 2 < β → β < 1 → DirichletCharacter.LFunction χ (β : ℂ) ≠ 0) :
    -1 + (1 / x) * ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.PNTPort.BV.psiChi x χ‖ <
      (12 / 1000000 : ℝ) / log x ^ 8 := by
  have hx0 : 0 < x := (exp_pos (exp (117 / 10 : ℝ))).trans_le hx
  have hlx : 0 < log x := by
    have hlogx : exp (117 / 10 : ℝ) ≤ log x := by
      have h := Real.log_le_log (exp_pos (exp (117 / 10 : ℝ))) hx
      rwa [Real.log_exp] at h
    exact lt_of_lt_of_le (exp_pos _) hlogx
  have hlx8 : 0 < log x ^ 8 := pow_pos hlx 8
  have hcheb := leaf_chebyshev_psi_error x hx
  have hcop := leaf_principal_coprime_error q x hx hq
  have himp := leaf_imprimitive_psi_correction q x hx hq
  have hprim := leaf_primitive_nonprincipal_sum q x hx hq hfree
  have hcheb' : ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ <
      (1 / 4000000000 : ℝ) * x / log x ^ 8 := by
    have hcast : ((Chebyshev.psi x - x : ℝ) : ℂ) =
        (Chebyshev.psi x : ℂ) - (x : ℂ) := by push_cast; ring
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
    exact hcheb
  have hprincipal : ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖ <
      (1 / 2000000000 : ℝ) * x / log x ^ 8 := by
    have hdecomp : LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ) =
        (LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) -
          (Chebyshev.psi x : ℂ)) + ((Chebyshev.psi x : ℂ) - (x : ℂ)) := by ring
    calc
      ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖
          = ‖(LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) -
                (Chebyshev.psi x : ℂ)) + ((Chebyshev.psi x : ℂ) - (x : ℂ))‖ := by rw [hdecomp]
      _ ≤ ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) -
              (Chebyshev.psi x : ℂ)‖ + ‖(Chebyshev.psi x : ℂ) - (x : ℂ)‖ := norm_add_le _ _
      _ < (1 / 4000000000 : ℝ) * x / log x ^ 8 +
            (1 / 4000000000 : ℝ) * x / log x ^ 8 := add_lt_add hcop hcheb'
      _ = (1 / 2000000000 : ℝ) * x / log x ^ 8 := by ring
  have hpal : ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q)‖ <
      x + (1 / 2000000000 : ℝ) * x / log x ^ 8 := by
    have hpsi : LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) =
        (x : ℂ) + (LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ)) := by
      ring
    calc
      ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q)‖
          = ‖(x : ℂ) + (LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ))‖ :=
              congrArg norm hpsi
      _ ≤ ‖(x : ℂ)‖ + ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖ :=
              norm_add_le _ _
      _ = x + ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      _ < x + (1 / 2000000000 : ℝ) * x / log x ^ 8 := add_lt_add_right hprincipal x
  have htri : ∀ χ : DirichletCharacter ℂ q,
      ‖LeanLab.PNTPort.BV.psiChi x χ‖ ≤
        ‖LeanLab.PNTPort.BV.psiChi x χ -
          LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖ +
        ‖LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖ := by
    intro χ
    have h := norm_add_le
      (LeanLab.PNTPort.BV.psiChi x χ - LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter)
      (LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter)
    rwa [sub_add_cancel] at h
  have hnp : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
        ‖LeanLab.PNTPort.BV.psiChi x χ‖ <
      ((1 / 2000000000 : ℝ) + (11999 / 1000000000 : ℝ)) * x / log x ^ 8 := by
    have hsum := Finset.sum_le_sum
      (s := (univ : Finset (DirichletCharacter ℂ q)).erase 1) (fun χ _ => htri χ)
    have hsplit : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          (‖LeanLab.PNTPort.BV.psiChi x χ -
            LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖ +
          ‖LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖) =
        (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖LeanLab.PNTPort.BV.psiChi x χ -
            LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖LeanLab.PNTPort.BV.psiChi x χ.primitiveCharacter‖ := by
      rw [Finset.sum_add_distrib]
    rw [hsplit] at hsum
    have hadd := add_lt_add himp hprim
    exact hsum.trans_lt (hadd.trans_eq (by ring))
  have hsumall : ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.PNTPort.BV.psiChi x χ‖ =
      ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q)‖ +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
          ‖LeanLab.PNTPort.BV.psiChi x χ‖ :=
    (Finset.add_sum_erase (univ : Finset (DirichletCharacter ℂ q))
      (fun χ => ‖LeanLab.PNTPort.BV.psiChi x χ‖)
      (mem_univ (1 : DirichletCharacter ℂ q))).symm
  have htot : ∑ χ : DirichletCharacter ℂ q, ‖LeanLab.PNTPort.BV.psiChi x χ‖ <
      x + (12 / 1000000 : ℝ) * x / log x ^ 8 := by
    rw [hsumall]
    have h := add_lt_add hpal hnp
    calc
      ‖LeanLab.PNTPort.BV.psiChi x (1 : DirichletCharacter ℂ q)‖ +
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1,
            ‖LeanLab.PNTPort.BV.psiChi x χ‖
          < (x + (1 / 2000000000 : ℝ) * x / log x ^ 8) +
              ((1 / 2000000000 : ℝ) + (11999 / 1000000000 : ℝ)) * x / log x ^ 8 := h
      _ = x + (12 / 1000000 : ℝ) * x / log x ^ 8 := by ring
  have htot' : (∑ χ : DirichletCharacter ℂ q, ‖LeanLab.PNTPort.BV.psiChi x χ‖) / x <
      1 + (12 / 1000000 : ℝ) / log x ^ 8 := by
    rw [div_lt_iff₀ hx0]
    have hid : (1 + (12 / 1000000 : ℝ) / log x ^ 8) * x =
        x + (12 / 1000000 : ℝ) * x / log x ^ 8 := by ring
    rw [hid]
    exact htot
  rw [one_div_mul_eq_div]
  linarith

end LeanLab.ChenExplicit.SmallCharacters260
