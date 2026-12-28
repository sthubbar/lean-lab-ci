/-
P0069 pages 1 and 50. A prime square witness for the literal display 5.15.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.Fable1129Printed515

open scoped BigOperators

/-- P0069 page 50, display 5.15. For arbitrarily large Y, a prime square in J has
prime weight zero and printed right side one. Both sums have no eligible first prime. -/
theorem printed_515_prime_square (c B : ℝ) (hc : c ≤ 1 / 2) :
    ∃ (Y : ℝ) (m : ℕ), B ≤ Y ∧ Y < m ∧ (m : ℝ) ≤ 2 * Y ∧
      (if m.Prime then (1 : ℝ) else 0) = 0 ∧
      ∀ z₁ : ℝ,
        let ψ (n : ℕ) (w : ℝ) : ℝ :=
          if ∀ p ∈ n.primeFactors, w ≤ (p : ℝ) then 1 else 0
        ψ m (Y ^ c) -
          (∑ p ∈ m.primeFactors.filter (fun p : ℕ => Y ^ c ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ (1 / 2 : ℝ)),
            ψ (m / p) z₁) +
          (∑ p ∈ m.primeFactors.filter (fun p : ℕ => Y ^ c ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ (1 / 2 : ℝ)),
            ∑ r ∈ (m / p).primeFactors.filter (fun r : ℕ => Y ^ c ≤ (r : ℝ) ∧ r < p),
              ψ (m / p / r) (r : ℝ)) = 1 := by
  classical
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max 2 ⌈B⌉₊)
  have hp₂ : (2 : ℝ) ≤ p := by
    exact_mod_cast (le_max_left 2 ⌈B⌉₊).trans hp
  have hpB : B ≤ p := (Nat.le_ceil B).trans (by
    exact_mod_cast (le_max_right 2 ⌈B⌉₊).trans hp)
  let Y : ℝ := (p : ℝ) ^ 2 * 3 / 4
  have hY₁ : 1 ≤ Y := by
    dsimp [Y]
    nlinarith
  have hYB : B ≤ Y := hpB.trans (by
    dsimp [Y]
    nlinarith)
  have hpY : Y ^ (1 / 2 : ℝ) < p := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_lt' (by linarith : (0 : ℝ) < p)).2
    dsimp [Y]
    nlinarith
  have hfac : (p ^ 2).primeFactors = {p} :=
    Nat.primeFactors_prime_pow (by decide) hprime
  refine ⟨Y, p ^ 2, hYB, ?_, ?_, ?_, ?_⟩
  · push_cast
    dsimp [Y]
    nlinarith
  · push_cast
    dsimp [Y]
    nlinarith
  · simp [Nat.Prime.not_prime_pow (le_refl 2)]
  · intro z₁
    dsimp only
    have hcY : Y ^ c ≤ (p : ℝ) := (Real.rpow_le_rpow_of_exponent_le hY₁ hc).trans hpY.le
    have hempty :
        (p ^ 2).primeFactors.filter
          (fun r : ℕ => Y ^ c ≤ (r : ℝ) ∧ (r : ℝ) < Y ^ (1 / 2 : ℝ)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro r hr hcut
      rw [hfac, Finset.mem_singleton] at hr
      subst r
      exact (not_lt_of_ge hpY.le) hcut.2
    simp only [hempty, Finset.sum_empty, sub_zero, add_zero]
    apply ite_eq_left
    rw [hfac]
    simpa using hcY

/-- P0069 pages 1 and 50. A composite in J with no prime factor below the
printed square root cutoff is exactly a product of two primes at or above that cutoff. -/
theorem composite_at_printed_515_cutoff_iff {Y : ℝ} {m : ℕ}
    (hY : 4 < Y) (hYm : Y < (m : ℝ)) (hmY : (m : ℝ) ≤ 2 * Y)
    (hm : ¬m.Prime) :
    (∀ p ∈ m.primeFactors, Real.sqrt Y ≤ (p : ℝ)) ↔
      ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ≤ r ∧ m = p * r ∧ Real.sqrt Y ≤ (p : ℝ) := by
  have hm4 : 4 < m := by exact_mod_cast hY.trans hYm
  constructor
  · intro hrough
    let p := m.minFac
    obtain ⟨r, hprod⟩ := Nat.minFac_dvd m
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpr : Real.sqrt Y ≤ (p : ℝ) :=
      hrough p (Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩)
    have hr_dvd : r ∣ m := ⟨p, by simpa only [Nat.mul_comm r p] using hprod⟩
    have hr₂ : 2 ≤ r := by
      by_contra! h
      interval_cases r
      · simp at hprod
        omega
      · have he : m = p := by simpa [p] using hprod
        exact hm (he.symm ▸ hp)
    have hpr_le : p ≤ r := Nat.minFac_le_of_dvd hr₂ hr_dvd
    refine ⟨p, r, hp, ?_, hpr_le, hprod, hpr⟩
    by_contra hrc
    have hfactor_candidate : r.minFac ∣ m := (Nat.minFac_dvd r).trans hr_dvd
    have hfactor : p ≤ r.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le hfactor_candidate
    have hsq : p ^ 2 ≤ r :=
      (Nat.pow_le_pow_left hfactor 2).trans (Nat.minFac_sq_le_self (by omega) hrc)
    have hcube : p ^ 3 ≤ m := calc
      p ^ 3 = p * p ^ 2 := pow_succ' _ _
      _ ≤ p * r := Nat.mul_le_mul_left p hsq
      _ = m := hprod.symm
    have hp_sq : Y ≤ (p : ℝ) ^ 2 := (Real.sqrt_le_iff.mp hpr).2
    have hsqrt : (2 : ℝ) < Real.sqrt Y := (Real.lt_sqrt (by norm_num)).2 (by norm_num; exact hY)
    have hp₂ : (2 : ℝ) < p := hsqrt.trans_le hpr
    have hpcube : (p : ℝ) ^ 3 ≤ m := by exact_mod_cast hcube
    have hgrowth : 2 * (p : ℝ) ^ 2 < (p : ℝ) ^ 3 := by
      rw [show (p : ℝ) ^ 3 = (p : ℝ) * (p : ℝ) ^ 2 from pow_succ' _ _]
      exact mul_lt_mul_of_pos_right hp₂ (sq_pos_of_pos (by linarith : (0 : ℝ) < p))
    linarith
  · rintro ⟨p, r, hp, hr, hpr, rfl, hs⟩ q hq
    obtain ⟨hqprime, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    rcases hqprime.dvd_mul.mp hqd with hqd | hqd
    · simpa [((Nat.dvd_prime hp).mp hqd).resolve_left hqprime.ne_one] using hs
    · rw [((Nat.dvd_prime hr).mp hqd).resolve_left hqprime.ne_one]
      exact hs.trans (by exact_mod_cast hpr)

end LeanLab.BHP1997.Fable1129Printed515
