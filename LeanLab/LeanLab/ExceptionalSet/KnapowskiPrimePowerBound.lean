import LeanLab.ExceptionalSet.KnapowskiRamified
import LeanLab.PNTSieve.MertensProduct

/-!
The bounded prime-power sum in Knapowski 1962 section seven.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

open Real Finset

/-- Knapowski 1962 page 176, the estimate with c₃₅ between displays 7.1 and 7.2.
Use the lab's Mertens logarithmic sum for the primes and a geometric sum for the proper powers. -/
theorem knapowski_prime_power_reciprocal_bound : ∀ a b : ℝ, 6 ≤ a → a ≤ b →
    ∃ C K : ℝ, 0 < C ∧ ∀ X : ℝ, K ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter IsPrimePow, 1 / (n : ℝ) ≤ C := by
  classical
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 ≤ b := by linarith
  refine ⟨(b + 7) / a + 4, Real.exp 1, by positivity, ?_⟩
  intro X hX
  have hX0 : 0 < X := (Real.exp_pos (1 : ℝ)).trans_le hX
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hX
  have hlog : 1 ≤ Real.log X := by simpa using Real.log_le_log (Real.exp_pos (1 : ℝ)) hX
  have hlog0 : 0 < Real.log X := by linarith
  let N := ⌊X ^ b⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_rpow hX1 hb0)
  let S := (Icc ⌈X ^ a⌉₊ N).filter IsPrimePow
  let P := S.filter Nat.Prime
  let T := S.filter fun n => ¬ n.Prime
  have hprime : ∑ n ∈ P, 1 / (n : ℝ) ≤ (b + 7) / a := by
    have hNreal : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN : Real.log N ≤ b * Real.log X := by
      have h := Real.log_le_log hNreal (Nat.floor_le (Real.rpow_nonneg hX0.le b))
      rwa [Real.log_rpow hX0] at h
    have hsub : P ⊆ Nat.primesLE N := by
      intro n hn
      obtain ⟨hnS, hnp⟩ := mem_filter.mp hn
      exact Nat.mem_primesLE.mpr ⟨(mem_Icc.mp (mem_filter.mp hnS).1).2, hnp⟩
    have hpsum : (∑ n ∈ P, 1 / (n : ℝ)) * (a * Real.log X) ≤ b * Real.log X + 7 := by
      rw [sum_mul]
      calc
        _ ≤ ∑ n ∈ P, Real.log n / n := by
          apply sum_le_sum
          intro n hn
          obtain ⟨hnS, hnp⟩ := mem_filter.mp hn
          have hceil := (mem_Icc.mp (mem_filter.mp hnS).1).1
          have hlow : X ^ a ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
          have hlogn := Real.log_le_log (Real.rpow_pos_of_pos hX0 a) hlow
          rw [Real.log_rpow hX0] at hlogn
          rw [div_mul_eq_mul_div, one_mul]
          exact div_le_div_of_nonneg_right hlogn (Nat.cast_nonneg n)
        _ ≤ ∑ n ∈ Nat.primesLE N, Real.log n / n :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = LeanLab.PNTSieve.Mertens.C N := (LeanLab.PNTSieve.Mertens.C_eq N).symm
        _ ≤ Real.log N + 7 := LeanLab.PNTSieve.Mertens.C_le N hN1
        _ ≤ _ := by linarith
    apply (le_div_iff₀ ha0).mpr
    apply le_of_mul_le_mul_right _ hlog0
    calc
      _ = (∑ n ∈ P, 1 / (n : ℝ)) * (a * Real.log X) := by ring
      _ ≤ _ := hpsum
      _ ≤ (b + 7) * Real.log X := by linarith
  have hproper : ∑ n ∈ T, 1 / (n : ℝ) ≤ 4 := by
    have hbase (n : ℕ) (hn : n ∈ T) : n.minFac ∈ Icc 2 N := by
      have hnS := (mem_filter.mp hn).1
      obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff n).mp (mem_filter.mp hnS).2
      have hpn : p ≤ n := by
        rw [← heq]
        exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos hk)
      rw [← heq, hp.pow_minFac hk.ne']
      exact mem_Icc.mpr ⟨hp.two_le, hpn.trans (mem_Icc.mp (mem_filter.mp hnS).1).2⟩
    have hfiber (p : ℕ) (hp : p ∈ Icc 2 N) :
        ∑ n ∈ T with n.minFac = p, 1 / (n : ℝ) ≤ 2 / (p : ℝ) ^ 2 := by
      have hp2 := (mem_Icc.mp hp).1
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
      apply prime_power_fiber_reciprocal_sum_le hp2 (by positivity)
      · intro n hn
        obtain ⟨hnT, hmin⟩ := mem_filter.mp hn
        exact ⟨(mem_filter.mp (mem_filter.mp hnT).1).2, hmin⟩
      · intro n hn
        obtain ⟨hnT, hmin⟩ := mem_filter.mp hn
        obtain ⟨hnS, hnot⟩ := mem_filter.mp hnT
        obtain ⟨q, k, hq, hk, heq⟩ := (isPrimePow_nat_iff n).mp (mem_filter.mp hnS).2
        have hqp : q = p := by
          rw [← heq, hq.pow_minFac hk.ne'] at hmin
          exact hmin
        have hk2 : 2 ≤ k := by
          by_contra! h
          have he : q = n := by simpa [show k = 1 by omega] using heq
          exact hnot (he ▸ hq)
        rw [← Nat.cast_pow, ← hqp, ← heq]
        exact_mod_cast Nat.pow_le_pow_right hq.pos hk2
    calc
      _ = ∑ p ∈ Icc 2 N, ∑ n ∈ T with n.minFac = p, 1 / (n : ℝ) :=
        (sum_fiberwise_of_maps_to hbase _).symm
      _ ≤ ∑ p ∈ Icc 2 N, 2 / (p : ℝ) ^ 2 := sum_le_sum hfiber
      _ ≤ ∑ p ∈ Icc 1 N, 2 / (p : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg
          (fun p hp => mem_Icc.mpr ⟨by have := (mem_Icc.mp hp).1; omega, (mem_Icc.mp hp).2⟩)
          (fun _ _ _ => by positivity)
      _ = 2 * ∑ p ∈ Icc 1 N, 1 / (p : ℝ) ^ 2 := by simp [mul_sum, div_eq_mul_inv]
      _ ≤ 4 := by linarith [LeanLab.PNTSieve.Mertens.sum_inv_sq_le_two N]
  change ∑ n ∈ S, 1 / (n : ℝ) ≤ _
  calc
    _ = (∑ n ∈ P, 1 / (n : ℝ)) + ∑ n ∈ T, 1 / (n : ℝ) :=
      (sum_filter_add_sum_filter_not S Nat.Prime _).symm
    _ ≤ _ := add_le_add hprime hproper

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
