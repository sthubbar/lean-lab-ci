/-
SPLIT of `upper_self_scaled_moment_single_character` for FREE-nv-8 task9780.

At modulus one the character group is a singleton and the principal-character marker is one.
The remaining step is the independent second-moment estimate for one centred real coefficient
over moving windows. This is condition iv on page 3 of the source argument, rather than a
consequence of squaring the prefix distribution estimate. The split isolates that estimate after
proving the two character-bookkeeping steps.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_upper_self_scaled_mean_square_of_distribution

namespace LeanLab.BHP1997.Upper312Route
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators

/-- LEAF: The character-group bookkeeping at modulus one collapses a sum over all characters to
its value at the principal character. This is one finite-sum identity with no coefficient,
interval or integral. The small case is the constant function one, whose sum is one. -/
theorem upper_self_scaled_character_sum_mod_one_F9780
    (f : DirichletCharacter ℂ 1 → ℝ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 1)), f χ = f 1 := by
  classical
  exact Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)
    (fun χ _ hχ => absurd (Subsingleton.elim χ 1) hχ)

/-- LEAF: The principal character at modulus one acts by multiplication by one, and its marker
in the centre is one. This identifies one centred summand with the real coefficient minus the
density centre. At coefficient and density both zero the identity is zero equals zero. -/
theorem upper_self_scaled_trivial_centre_F9780
    {ε v : ℝ} (b1 : ℝ → ℕ → ℝ) (x : ℝ) (m : ℕ) :
    (b1 x m : ℂ) * (1 : DirichletCharacter ℂ 1) (m : ZMod 1) -
        Thm2.delta (1 : DirichletCharacter ℂ 1) * v /
          Real.log (x ^ (11 / 20 + ε)) =
      (b1 x m : ℂ) - v / Real.log (x ^ (11 / 20 + ε)) := by
  have hd : Thm2.delta (1 : DirichletCharacter ℂ 1) = 1 := by
    unfold Thm2.delta
    exact if_pos rfl
  have hχ : (1 : DirichletCharacter ℂ 1) (m : ZMod 1) = 1 := by
    rw [Subsingleton.elim (m : ZMod 1) 1, map_one]
  rw [hd, hχ]
  ring

/-- LEAF: The modulus-one local second moment bounds the integral of the squared centred
moving-window sum for one real coefficient family. The character group and all modulus
quantifiers have been removed. The remaining estimate is the independent local-energy input;
prefix distribution alone does not supply it. The zero coefficient at zero density gives the
small instance with zero integral and constant zero. -/
theorem upper_self_scaled_local_second_moment_F9780
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ}
    (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ))
    (hdist : Task308.ShortDistribution ε v b1)
    {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ z : ℝ,
      (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
      z ≤ 6 * sieveQ ε x / x ^ (11 / 20 + ε) →
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((b1 x m : ℂ) - v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
        C * (sieveQ ε x : ℝ) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- The exact target assembled from the modulus-one character identities and the local second
moment. No prefix estimate is squared and no additional analytic hypothesis is hidden here. -/
theorem upper_self_scaled_moment_single_character_F9780
    {ε v : ℝ} {b1 : ℝ → ℕ → ℝ} (hdiv : ∃ C : ℝ, ∀ x k, |b1 x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ)) (hdist : Task308.ShortDistribution ε v b1) {A : ℝ} (hA : 0 < A) : ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ 1 → ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z → z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) → ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)), ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), ((b1 x m : ℂ) * χ (m : ZMod q) - Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤ C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C, hC⟩ := upper_self_scaled_local_second_moment_F9780 hdiv hdist hA
  refine ⟨C, fun x hx q hq hqone z hzl hzu => ?_⟩
  have hq : q = 1 := by omega
  subst q
  rw [upper_self_scaled_character_sum_mod_one_F9780]
  simp only [upper_self_scaled_trivial_centre_F9780, Nat.cast_one, one_mul]
  exact hC x hx z hzl hzu

end LeanLab.BHP1997.Upper312Route
