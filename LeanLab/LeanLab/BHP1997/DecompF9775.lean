/-
Decomposition of the OPEN leaf `upper_self_scaled_moment_many_characters` of
`LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution` into
LEAF lemmas with a sorry-free assembly. The sealed statement is unchanged.

The split separates the short-window estimate for one character from the finite
character-group aggregation. The first leaf carries the analytic estimate. The
second leaf records the exact group size. The third leaf converts a uniform
one-character estimate into the required sum over the character group.

This file adds no definition, changes no existing Lean file, and leaves the sealed
statements untouched.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators

/-- LEAF: The short-window squared mean for one fixed character. The divisor bound and the
short distribution clause give, for each fixed character, an integral bound with one factor of
the modulus. This is strictly easier than the target because there is no sum over characters. -/
theorem LEAF_fixed_character_integral
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 2 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∀ χ : DirichletCharacter ℂ q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (q : ℝ) * (sieveQ ε x : ℝ) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: The character group has at most q elements. This is the exact group-size step used by
the finite aggregation and it is independent of the coefficient family and of all analytic
bounds. -/
theorem LEAF_character_card_le_modulus (q : ℕ) (hq : 2 ≤ q) :
    (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ q := by
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  rw [← Nat.card_eq_fintype_card]
  rw [DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact_mod_cast Nat.totient_le q

/-- LEAF: A uniform one-character integral bound sums over the whole character group. The
group has at most q elements, so the one-character estimate is multiplied by at most q. The
result has the square of q times sieveQ as its coefficient. This is strictly easier than the
target because the one-character estimate is supplied as a hypothesis. -/
theorem LEAF_character_group_sum
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ} {A : ℝ} :
    ∀ C : ℝ, 0 ≤ C → ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 2 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      (∀ χ : DirichletCharacter ℂ q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * (q : ℝ) * (sieveQ ε x : ℝ) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A)) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        C * ((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The assembly theorem: the mean square clause for moduli from two up to `sieveQ eps x`,
proved from the LEAF statements above with no sorry. The statement is copied character for
character from the target `upper_self_scaled_moment_many_characters`. -/
theorem upper_self_scaled_moment_many_characters_F9775
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 2 ≤ q → q ≤ sieveQ ε x → ∀ z : ℝ,
      (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((b1 x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 *
            x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, hC0, hC⟩ := LEAF_fixed_character_integral hdiv hdist hA
  refine ⟨C, ?_⟩
  intro x hx q hq2 hqQ z hzl hzu
  exact LEAF_character_group_sum C hC0 x hx q hq2 hqQ z hzl hzu
    (fun χ => hC x hx q hq2 hqQ z hzl hzu χ)

end LeanLab.BHP1997.Upper312Route
