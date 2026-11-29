import LeanLab.ExceptionalSet.TotientLower736
import LeanLab.ExceptionalSet.U1432MVNoExc

/-!
The arithmetic factor in the proof of Montgomery and Vaughan 1975,
Lemma 5.5, pages 360 to 361, display 5.5.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset Real
open LeanLab.ExceptionalSet.MV75U1432 (div_totient_eq_prod)

/-- The totient factor in the proof of Montgomery and Vaughan Lemma 5.5.
This is the statement of the lab's lem55_pi12. -/
theorem lem55_pi12_exact : ∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ), 1 ≤ r₁ → 1 ≤ r₂ → ∀ m : ℤ, m ≠ 0 →
    Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
        (((Nat.lcm r₁ r₂).totient : ℝ) *
          ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ)) ≤
      C * ∏ p ∈ (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).primeFactors, (1 - 1 / (p : ℝ))⁻¹ := by
  obtain ⟨A, hA, htot⟩ := totient_lower (1 / 4) (by norm_num)
  have hApos : 0 < A := by
    have h := htot 1 le_rfl
    norm_num at h
    linarith
  refine ⟨A ^ 2, sq_pos_of_pos hApos, fun r₁ r₂ hr₁ hr₂ m _ => ?_⟩
  let q := Nat.lcm r₁ r₂
  let d := Nat.gcd q m.natAbs
  let k := q / d
  change √((r₁ : ℝ) * r₂ * q / d) / ((q.totient : ℝ) * (k.totient : ℝ)) ≤
    A ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹
  have hq : 0 < q := Nat.lcm_pos (by omega) (by omega)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have hdq : d ∣ q := Nat.gcd_dvd_left _ _
  have hq_eq : d * k = q := Nat.mul_div_cancel' hdq
  have hk : 0 < k := by
    by_contra! h
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero h
    simp [hk0] at hq_eq
    omega
  have hqR : (q : ℝ) = (d : ℝ) * k := by exact_mod_cast hq_eq.symm
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hqφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hkφ : (0 : ℝ) < k.totient := by exact_mod_cast Nat.totient_pos.mpr hk
  have hqk : (q : ℝ) / d = k := by
    rw [hqR, mul_comm]
    exact mul_div_cancel_right₀ _ hdR.ne'
  have hφ : (d.totient : ℝ) * (k.totient : ℝ) ≤ q.totient := by
    exact_mod_cast hq_eq ▸ Nat.totient_super_multiplicative d k
  have hnum :
      √((r₁ : ℝ) * r₂ * q / d) ≤ (q : ℝ) * √(k : ℝ) := by
    have h₁ : (r₁ : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq (Nat.dvd_lcm_left r₁ r₂)
    have h₂ : (r₂ : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq (Nat.dvd_lcm_right r₁ r₂)
    rw [mul_div_assoc, hqk]
    calc
      _ ≤ √((q : ℝ) ^ 2 * k) := by
        apply Real.sqrt_le_sqrt
        rw [pow_two]
        gcongr
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg (q : ℝ)), Real.sqrt_sq (Nat.cast_nonneg _)]
  have ht := htot k hk
  have hbase : (k : ℝ) ^ (3 / 4 : ℝ) ≤ A * (k.totient : ℝ) := by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hkR (1 / 4 : ℝ))).mp
    rw [← Real.rpow_add hkR, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
    simpa only [mul_comm ((k : ℝ) ^ (1 / 4 : ℝ))] using ht
  have hpower : (k : ℝ) * √(k : ℝ) ≤ A ^ 2 * (k.totient : ℝ) ^ 2 := by
    calc
      _ = ((k : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hkR.le]
        calc
          _ = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hkR]; norm_num
      _ ≤ (A * (k.totient : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = _ := by ring
  have hE : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))⁻¹ = (d : ℝ) / (d.totient : ℝ) := by
    rw [div_totient_eq_prod hd.ne']
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpos : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one hp0]
      linarith
    field_simp [hp0.ne', hp1.ne', hpos.ne']
  rw [hE]
  calc
    _ ≤ ((q : ℝ) * √(k : ℝ)) / ((q.totient : ℝ) * (k.totient : ℝ)) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ ((q : ℝ) * √(k : ℝ)) / ((d.totient : ℝ) * (k.totient : ℝ) ^ 2) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hφ hkφ.le
    _ = ((d : ℝ) / (d.totient : ℝ)) * ((k : ℝ) * √(k : ℝ) / (k.totient : ℝ) ^ 2) := by
      rw [hqR]
      ring
    _ ≤ ((d : ℝ) / (d.totient : ℝ)) * A ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (div_le_iff₀ (sq_pos_of_pos hkφ)).mpr hpower
    _ = _ := mul_comm _ _

end LeanLab.ExceptionalSet.Task736
