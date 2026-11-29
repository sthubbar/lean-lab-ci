import LeanLab.ExceptionalSet.DivisorDensity737

/-! P0082 page 359. AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset

/-- The finite divisor sum in P0082 display 14 has an arbitrarily small power loss. -/
theorem divisor_finite :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
            (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ ε := by
  intro ε hε
  obtain ⟨C, hC, hb⟩ := divisor_weighted_bound ε hε
  refine ⟨C, hC, fun r P m hP hr _ hm hg => ?_⟩
  lift m to ℕ using (by omega : 0 ≤ m)
  simp only [Int.gcd_natCast_natCast, Int.toNat_natCast] at hg ⊢
  have hP0 : 0 < P := by linarith
  let S := (Icc 1 ⌊P⌋₊).filter fun q => r ∣ q
  have hS (q : ℕ) (hq : q ∈ S) : 1 ≤ q ∧ r ∣ q :=
    ⟨(mem_Icc.mp (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩
  have h := hb m r (by omega) hr hg S hS
  calc _ ≤ (r : ℝ) * ∑ q ∈ S, P ^ ε * ((q : ℝ) ^ (1 - ε) /
            ((q.totient : ℝ) * ((q / m.gcd q).totient : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg r)
          apply sum_le_sum
          intro q hq
          have hq0 : (0 : ℝ) < q := by exact_mod_cast (hS q hq).1
          have hqP : (q : ℝ) ≤ P := (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2 :
            (q : ℝ) ≤ ⌊P⌋₊).trans (Nat.floor_le hP0.le)
          have hpow : (q : ℝ) ^ ε * (q : ℝ) ^ (1 - ε) = q := by
            rw [← Real.rpow_add hq0, show ε + (1 - ε) = 1 by ring, Real.rpow_one]
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact hpow.symm.le.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow hq0.le hqP hε.le) (Real.rpow_nonneg hq0.le _))
       _ = P ^ ε * ((r : ℝ) * ∑ q ∈ S, (q : ℝ) ^ (1 - ε) /
             ((q.totient : ℝ) * ((q / m.gcd q).totient : ℝ))) := by rw [← mul_sum]; ring
       _ ≤ _ := by
          calc _ ≤ P ^ ε * (C * m.divisors.card) := mul_le_mul_of_nonneg_left h (by positivity)
               _ = _ := by ring

end LeanLab.ExceptionalSet.Task737
