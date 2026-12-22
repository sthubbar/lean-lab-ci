/-
Prime powers at the primes of a modulus in the character expansion on P0029 page 27.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Log

namespace LeanLab.BhowmikGrimmelt2026

open ArithmeticFunction

/-- The total von Mangoldt weight at nonunits of a fixed nonzero modulus is
at most the number of its distinct prime factors times the logarithm of the
upper limit. This bounds the prime power support omitted by a character sum
on units in the computation of display 7.10. -/
theorem sum_vonMangoldt_nonunits_le902 {q N : ℕ} (hq : q ≠ 0) (hN : N ≠ 0) :
    ∑ n ∈ (Finset.range (N + 1)).filter (fun n => ¬ n.Coprime q), vonMangoldt n ≤
      (q.primeFactors.card : ℝ) * Real.log N := by
  classical
  let D : ℕ → Finset ℕ := fun p => (p ^ Nat.log p N).divisors
  have hterm (n : ℕ) (hn : n ∈ Finset.range (N + 1)) :
      (if ¬ n.Coprime q then vonMangoldt n else 0) ≤
        ∑ p ∈ q.primeFactors, if n ∈ D p then vonMangoldt n else 0 := by
    have hnonneg : ∀ p : ℕ, 0 ≤ (if n ∈ D p then vonMangoldt n else 0) := by
      intro p
      split_ifs <;> first | exact vonMangoldt_nonneg | exact le_rfl
    by_cases hcop : n.Coprime q
    · rw [ite_eq_right (not_not_intro hcop)]
      exact Finset.sum_nonneg (fun p _ => hnonneg p)
    · rw [ite_eq_left hcop]
      by_cases hnΛ : vonMangoldt n = 0
      · simp [hnΛ]
      · obtain ⟨p, k, hp, hk, rfl⟩ :=
          (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hnΛ)
        have hdiv : p ∣ q := by
          by_contra hpd
          exact hcop ((hp.coprime_iff_not_dvd.mpr hpd).pow_left k)
        have hpq : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hq⟩
        have hkn : p ^ k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
        have hklog : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hkn
        have hmem : p ^ k ∈ D p := Nat.mem_divisors.mpr
          ⟨pow_dvd_pow p hklog, pow_ne_zero _ hp.ne_zero⟩
        simpa only [ite_eq_left hmem] using
          (Finset.single_le_sum (fun j _ => hnonneg j) hpq)
  calc
    _ = ∑ n ∈ Finset.range (N + 1), if ¬ n.Coprime q then vonMangoldt n else 0 := by
      rw [Finset.sum_filter]
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          ∑ p ∈ q.primeFactors, if n ∈ D p then vonMangoldt n else 0 :=
      Finset.sum_le_sum hterm
    _ = ∑ p ∈ q.primeFactors, ∑ n ∈ (Finset.range (N + 1)).filter (· ∈ D p),
          vonMangoldt n := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_filter]
    _ ≤ ∑ p ∈ q.primeFactors, Real.log N := by
      apply Finset.sum_le_sum
      intro p hp
      calc
        _ ≤ ∑ n ∈ D p, vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => vonMangoldt_nonneg)
        _ = Real.log ((p ^ Nat.log p N : ℕ) : ℝ) := vonMangoldt_sum
        _ ≤ Real.log N := Real.log_le_log
          (by exact_mod_cast pow_pos (Nat.mem_primeFactors.mp hp).1.pos _)
          (by exact_mod_cast Nat.pow_log_le_self p hN)
    _ = _ := by simp

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.sum_vonMangoldt_nonunits_le902
