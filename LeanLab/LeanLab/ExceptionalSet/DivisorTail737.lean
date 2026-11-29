import LeanLab.ExceptionalSet.DivisorDensity737

/-! P0082 page 359. AI wrote the Lean code. Binary Goldbach is open. -/

namespace LeanLab.ExceptionalSet.Task737

open Finset

/-- The divisor tail in P0082 display 15 saves every power below one. -/
theorem divisor_tail :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r : ℕ) (P : ℝ) (m : ℤ), 2 ≤ P → 1 ≤ r → (r : ℝ) ≤ P → 1 ≤ m → Int.gcd m r = 1 →
        (r : ℝ) * ∑' q : ℕ, (if P < (q : ℝ) ∧ r ∣ q then
            1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0)
          ≤ C * (m.toNat.divisors.card : ℝ) * P ^ (ε - 1) := by
  intro ε hε
  let s := min ε (1 / 2)
  have hs : 0 < s := lt_min hε (by norm_num)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨C, hC, hb⟩ := divisor_weighted_bound s hs
  refine ⟨C, hC, fun r P m hP hr _ hm hg => ?_⟩
  lift m to ℕ using (by omega : 0 ≤ m)
  simp only [Int.gcd_natCast_natCast, Int.toNat_natCast] at hg ⊢
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hP0 : 0 < P := by linarith
  rw [mul_comm (r : ℝ), ← le_div_iff₀ hr0]
  apply tsum_le_of_sum_le' (by positivity)
  intro U
  rw [← sum_filter]
  let S := U.filter (fun q : ℕ => P < (q : ℝ) ∧ r ∣ q)
  have hS (q : ℕ) (hq : q ∈ S) : 1 ≤ q ∧ r ∣ q := by
    have hp := (mem_filter.mp hq).2
    exact ⟨by exact_mod_cast hP0.trans hp.1, hp.2⟩
  have h := hb m r (by omega) hr hg S hS
  apply (le_div_iff₀ hr0).mpr
  rw [mul_comm _ (r : ℝ)]
  calc _ ≤ (r : ℝ) * ∑ q ∈ S, P ^ (s - 1) * ((q : ℝ) ^ (1 - s) /
              ((q.totient : ℝ) * ((q / m.gcd q).totient : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ hr0.le
          apply sum_le_sum
          intro q hq
          have hqP := (mem_filter.mp hq).2.1
          have hq0 := hP0.trans hqP
          have hpow : (q : ℝ) ^ (s - 1) * (q : ℝ) ^ (1 - s) = 1 := by
            rw [← Real.rpow_add hq0, show s - 1 + (1 - s) = 0 by ring, Real.rpow_zero]
          rw [← mul_div_assoc]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact hpow.symm.le.trans (mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hP0 hqP.le (by linarith)) (Real.rpow_nonneg hq0.le _))
       _ = P ^ (s - 1) * ((r : ℝ) * ∑ q ∈ S, (q : ℝ) ^ (1 - s) /
               ((q.totient : ℝ) * ((q / m.gcd q).totient : ℝ))) := by rw [← mul_sum]; ring
       _ ≤ P ^ (ε - 1) * (C * m.divisors.card) := by
          apply mul_le_mul _ h (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (sub_le_sub_right (min_le_left _ _) _)
       _ = _ := by ring

end LeanLab.ExceptionalSet.Task737
