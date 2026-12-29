/-
Split of the sealed statement localFactor_nonneg of Decomp570aLeavesMajorP2 into
three leaves and an assembly theorem that proves the same statement.
AI wrote this Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Hathi2021.Decomp570aLeavesMajorP2

namespace LeanLab.Hathi2021.Decomp570aLeavesMajorP2

open Decomp570a

/-- LEAF: local density identity. At a prime p, the real part of one plus the
coefficient A of r at p equals the real part of the finite count of unit triples
x, y, z with x squared plus y squared plus z congruent to r modulo p, weighted by
p, divided by the cube of the totient of p. -/
theorem local_factor_re_eq_density_re_num_r4x9 (r : ℤ) (p : ℕ) [Fact p.Prime] :
    1 + (singularCoefficient r p).re =
      (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, ∑ z : (ZMod p)ˣ,
        if (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 + (z : ZMod p) = (r : ZMod p)
        then (p : ℂ) else 0).re / (Nat.totient p : ℝ) ^ 3 := by
  sorry

/-- LEAF: nonnegativity of the finite local count. At a prime p, the real part of
the sum over unit triples x, y, z of p times the indicator of the congruence
x squared plus y squared plus z equal to r modulo p is nonnegative. -/
theorem density_numerator_re_nonneg_r4x9 (r : ℤ) (p : ℕ) [Fact p.Prime] :
    0 ≤ (∑ x : (ZMod p)ˣ, ∑ y : (ZMod p)ˣ, ∑ z : (ZMod p)ˣ,
        if (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 + (z : ZMod p) = (r : ZMod p)
        then (p : ℂ) else 0).re := by
  sorry

/-- LEAF: positivity of the denominator. At a prime p, the cube of the totient
of p is strictly positive as a real number. -/
theorem density_denominator_pos_r4x9 (p : ℕ) [Fact p.Prime] :
    0 < (Nat.totient p : ℝ) ^ 3 := by
  sorry

/-- The leaf localFactor_nonneg of Decomp570aLeavesMajorP2, with its
exact statement, from the three split leaves. -/
theorem localFactor_nonneg_split (r : ℤ) (p : Nat.Primes) :
    0 ≤ 1 + (singularCoefficient r (p : ℕ)).re := by
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  rw [local_factor_re_eq_density_re_num_r4x9 r (p : ℕ)]
  exact div_nonneg (density_numerator_re_nonneg_r4x9 r (p : ℕ))
    (le_of_lt (density_denominator_pos_r4x9 (p : ℕ)))

end LeanLab.Hathi2021.Decomp570aLeavesMajorP2
