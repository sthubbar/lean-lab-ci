import Mathlib

/-!
The elementary totient bound used in the odd frequency arc model.
Source: Hardy and Wright, An Introduction to the Theory of Numbers,
sixth edition, Theorem 327. ISBN 9780199219865.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Filter Finset

/-- For each positive exponent, the ratio of a positive integer to its
totient is bounded by a constant times that power of the integer. -/
theorem totient_lower (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ η := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually_ge_atTop 2)
  obtain ⟨M, hM⟩ := exists_nat_ge t
  refine ⟨2 ^ M, by positivity, fun q hq => ?_⟩
  let s := q.primeFactors
  let w : ℕ → ℝ := fun p => if p < M then 2 else 1
  let v : ℕ → ℝ := fun p => ((p - 1 : ℕ) : ℝ)
  have hprime (p : ℕ) (hp : p ∈ s) : 2 ≤ p :=
    (Nat.prime_of_mem_primeFactors hp).two_le
  have hv (p : ℕ) (hp : p ∈ s) : 0 < v p := by
    dsimp only [v]
    exact_mod_cast (show 0 < p - 1 by have := hprime p hp; omega)
  have hlocal (p : ℕ) (hp : p ∈ s) : (p : ℝ) ≤ w p * v p * (p : ℝ) ^ η := by
    have hp2 := hprime p hp
    have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hv_eq : v p = (p : ℝ) - 1 := by
      simp only [v, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]
    have hpv : (p : ℝ) ≤ 2 * v p := by rw [hv_eq]; linarith
    by_cases hpM : p < M
    · have hpow : (1 : ℝ) ≤ (p : ℝ) ^ η := Real.one_le_rpow (by linarith) hη.le
      simpa only [w, ite_eq_left hpM] using hpv.trans
        (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * v p) hpow)
    · have hpM' : (M : ℝ) ≤ p := by exact_mod_cast (le_of_not_gt hpM)
      have hpow := ht _ (hM.trans hpM')
      simpa only [w, ite_eq_right hpM, one_mul] using hpv.trans
        (show 2 * v p ≤ v p * (p : ℝ) ^ η by
          rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hpow (hv p hp).le)
  have hw : (∏ p ∈ s, w p) ≤ (2 : ℝ) ^ M := by
    have hsub : s.filter (fun p => p < M) ⊆ range M := by
      intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    simp only [w, ← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_right₀ (by norm_num) (by simpa using card_le_card hsub)
  have hpower : (∏ p ∈ s, (p : ℝ) ^ η) ≤ (q : ℝ) ^ η := by
    rw [Real.finsetProd_rpow s (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p) η]
    have hprod : (∏ p ∈ s, (p : ℝ)) ≤ q := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < q) (Nat.prod_primeFactors_dvd q)
    exact Real.rpow_le_rpow (by positivity) hprod hη.le
  have hvprod : 0 < ∏ p ∈ s, v p := Finset.prod_pos hv
  have hproduct : (∏ p ∈ s, (p : ℝ)) ≤ (2 : ℝ) ^ M * (∏ p ∈ s, v p) * (q : ℝ) ^ η := by
    calc
      _ ≤ ∏ p ∈ s, w p * v p * (p : ℝ) ^ η := Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p) hlocal
      _ = (∏ p ∈ s, w p) * (∏ p ∈ s, v p) * (∏ p ∈ s, (p : ℝ) ^ η) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ ≤ _ := by gcongr
  have hphi : (q.totient : ℝ) * (∏ p ∈ s, (p : ℝ)) = (q : ℝ) * ∏ p ∈ s, v p := by
    simpa [s, v] using congrArg (fun n : ℕ => (n : ℝ)) (Nat.totient_mul_prod_primeFactors q)
  apply le_of_mul_le_mul_right _ hvprod
  calc
    _ = (q.totient : ℝ) * (∏ p ∈ s, (p : ℝ)) := hphi.symm
    _ ≤ (q.totient : ℝ) * ((2 : ℝ) ^ M * (∏ p ∈ s, v p) * (q : ℝ) ^ η) :=
      mul_le_mul_of_nonneg_left hproduct (Nat.cast_nonneg _)
    _ = _ := by ring

example : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q →
    (q : ℝ) ≤ C * (q.totient : ℝ) * (q : ℝ) ^ (1 / 10 : ℝ) :=
  totient_lower (1 / 10) (by norm_num)

end LeanLab.ExceptionalSet.Task736
