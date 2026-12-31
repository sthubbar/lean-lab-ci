/-
Split of kept52_prime_32 into three leaves: the principal-character value on
primes, the character-free prime sum bound, and the small divisor-prime sum.
No existing statement is changed and no new definition is introduced.
-/
import LeanLab.BHP1997.SPLIT_leaf_divisor_prime_sum

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Rewrite the principal character value at each prime in a finite set
of primes, separating the primes dividing the modulus from the remaining primes. -/
theorem leaf_principal_prime_sum {q : ℕ} (hq : 1 ≤ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (t : ℝ) :
    ∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), (1 : ℂ) / (p : ℂ) ^ Thm4.half t := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hdiv : p ∣ q
  · have hnonunit : ¬ IsUnit (p : ZMod q) :=
      fun hu => (ZMod.isUnit_prime_iff_not_dvd (hS p hp)).mp hu hdiv
    simp [hdiv, MulChar.map_nonunit _ hnonunit]
  · rw [ite_eq_left hdiv, MulChar.one_apply (ZMod.isUnit_prime_of_not_dvd (hS p hp) hdiv)]

/-- LEAF: Bound the character-free prime sum over u < p <= v by the
square-root main term with the requested logarithmic saving. -/
theorem leaf_full_prime_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  sorry

/-- LEAF: Bound the sum over primes in u < p <= v that divide the modulus
by the square-root main term with the requested logarithmic saving. -/
theorem leaf_divisor_prime_sum {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ ((Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)).filter (fun p : ℕ => p ∣ q),
            (1 : ℂ) / (p : ℂ) ^ Thm4.half t‖ ≤
          C * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  exact leaf_divisor_prime_sum_split hε hε8

/-- The exact statement of kept52_prime_32, proved from the three leaves. -/
theorem kept52_prime_32_split {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  intro A' hA'
  obtain ⟨K0, C0, hfull⟩ := leaf_full_prime_sum hε hε8 A' hA'
  obtain ⟨Cdiv, hdiv⟩ := leaf_divisor_prime_sum hε hε8 A' hA'
  refine ⟨K0 + Cdiv, max C0 Cdiv, ?_⟩
  intro x hx q hq hqQ P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have hxC0 : C0 ≤ x := le_trans (le_max_left C0 Cdiv) hx
  have hxCdiv : Cdiv ≤ x := le_trans (le_max_right C0 Cdiv) hx
  let S : Finset ℕ := (Finset.range (⌊v⌋₊ + 1)).filter
        (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)
  let f : ℕ → ℂ := fun p => (1 : ℂ) / (p : ℂ) ^ Thm4.half t
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    exact (Finset.mem_filter.mp hp).2.1
  have hid := leaf_principal_prime_sum hq S hSprime t
  have hid' : (∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
      (p : ℂ) ^ Thm4.half t) =
      ∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p := by
    simpa [f] using hid
  have hdecomp : (∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p) =
      (∑ p ∈ S, f p) - ∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p := by
    have hsum := Finset.sum_filter_add_sum_filter_not S (fun p : ℕ => p ∣ q) f
    rw [← hsum]
    abel
  have hnorm_split :
      ‖∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p‖ ≤
        ‖∑ p ∈ S, f p‖ + ‖∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p‖ := by
    rw [hdecomp]
    exact norm_sub_le _ _
  have hb_full : ‖∑ p ∈ S, f p‖ ≤
      K0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    simpa [S, f] using hfull x hxC0 P u v hPlo hPhi hPu huv hv2 t htlo hthi
  have hb_div :
      ‖∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p‖ ≤
        Cdiv * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    simpa [S, f] using hdiv x hxCdiv q hq hqQ P u v hPlo hPhi hPu huv hv2 t htlo hthi
  change ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
      (p : ℂ) ^ Thm4.half t‖ ≤
    (K0 + Cdiv) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A')
  calc
    ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) /
        (p : ℂ) ^ Thm4.half t‖
        = ‖∑ p ∈ S.filter (fun p : ℕ => ¬ p ∣ q), f p‖ := by rw [hid']
    _ ≤ ‖∑ p ∈ S, f p‖ + ‖∑ p ∈ S.filter (fun p : ℕ => p ∣ q), f p‖ := hnorm_split
    _ ≤ K0 * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') +
          Cdiv * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := add_le_add hb_full hb_div
    _ = (K0 + Cdiv) * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d
