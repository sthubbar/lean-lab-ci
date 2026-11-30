/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: the totient ratio used on page 10 after display 2.15.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S4LocalEnergy

/-- P0069 page 10, after display 2.15: for a finite set of integers each at least 2, the
product of p is at most (card + 1) times the product of p - 1, since the largest element is at
least card + 1 and m/(m-1) ≤ (k+2)/(k+1) for m ≥ k + 2. -/
theorem s4_prod_le_card_succ_mul_prod_pred :
    ∀ (k : ℕ) (s : Finset ℕ), s.card = k → (∀ p ∈ s, 2 ≤ p) →
      ∏ p ∈ s, p ≤ (k + 1) * ∏ p ∈ s, (p - 1) := by
  intro k
  induction k with
  | zero =>
    intro s hs _
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp
  | succ k ih =>
    intro s hs h2
    have hne : s.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨m, hmem, hmax⟩ : ∃ m, m ∈ s ∧ ∀ p ∈ s, p ≤ m :=
      ⟨s.max' hne, Finset.max'_mem s hne, fun p hp => Finset.le_max' s p hp⟩
    have hsub : s ⊆ Finset.Icc 2 m := by
      intro p hp
      rw [Finset.mem_Icc]
      exact ⟨h2 p hp, hmax p hp⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc, hs] at hcard
    have hm2 : 2 ≤ m := h2 m hmem
    have hmk : k + 2 ≤ m := by omega
    have hec : (s.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmem, hs]; rfl
    have ih' := ih (s.erase m) hec (fun p hp => h2 p (Finset.mem_of_mem_erase hp))
    rw [← Finset.mul_prod_erase s (fun p => p) hmem,
      ← Finset.mul_prod_erase s (fun p => p - 1) hmem]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (d + 1) * ∏ p ∈ s.erase (d + 1), p
        ≤ (d + 1) * ((k + 1) * ∏ p ∈ s.erase (d + 1), (p - 1)) :=
          Nat.mul_le_mul_left _ ih'
      _ = ((d + 1) * (k + 1)) * ∏ p ∈ s.erase (d + 1), (p - 1) := by ring
      _ ≤ ((k + 1 + 1) * d) * ∏ p ∈ s.erase (d + 1), (p - 1) := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (k + 1 + 1) * (d * ∏ p ∈ s.erase (d + 1), (p - 1)) := by ring

/-- P0069 page 10, after display 2.15, the step q/φ(q)^2 ≪ q^(-1) L: the ratio
q/φ(q) is at most 1 + log q / log 2, since the i-th prime factor of q is at least i + 1 and
q has at most log q / log 2 prime factors. Class MEDIUM. PROVED fable-20261129 S4. -/
theorem s4_totient_ratio (q : ℕ) (hq : 1 ≤ q) :
    (q : ℝ) ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
  have hkey := s4_prod_le_card_succ_mul_prod_pred q.primeFactors.card q.primeFactors rfl
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have htot := Nat.totient_mul_prod_primeFactors q
  have hPpos : 0 < ∏ p ∈ q.primeFactors, p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hnat : q ≤ q.totient * (q.primeFactors.card + 1) := by
    apply Nat.le_of_mul_le_mul_right _ hPpos
    calc q * ∏ p ∈ q.primeFactors, p
        ≤ q * ((q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ hkey
      _ = (q.primeFactors.card + 1) * (q * ∏ p ∈ q.primeFactors, (p - 1)) := by ring
      _ = (q.primeFactors.card + 1) * (q.totient * ∏ p ∈ q.primeFactors, p) := by rw [htot]
      _ = q.totient * (q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, p := by ring
  have hpow : 2 ^ q.primeFactors.card ≤ q := by
    calc 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p :=
          Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ q := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hq), Real.rpow_natCast]
    exact_mod_cast hpow
  have hnatR : (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := by
    exact_mod_cast hnat
  calc (q : ℝ) ≤ (q.totient : ℝ) * ((q.primeFactors.card : ℝ) + 1) := hnatR
    _ ≤ (q.totient : ℝ) * (1 + Real.logb 2 q) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        linarith

end LeanLab.BHP1997.S4LocalEnergy
