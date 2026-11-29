/-
The cofactor identity in the proof of display 52, Kumchev and Liu 2007.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real LeanLab.KumchevLiu2007 Task556a

/-- Pages 4 and 15, display 10 and the cofactor before display 52.
On integers from the cutoff to its square, the rough indicator equals
the prime indicator as long as the integer is greater than one. -/
theorem roughWeight_eq_prime_below_square {z : ℝ} {k : ℕ} (hz : 0 ≤ z)
    (hk : 1 < k) (hzk : z ≤ (k : ℝ)) (hk2 : (k : ℝ) < z ^ 2) :
    roughWeight z k = (if k.Prime then (1 : ℂ) else 0) := by
  by_cases hp : k.Prime
  · rw [ite_eq_left hp, roughWeight, ite_eq_left]
    intro p hpp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hpp hp).mp hd]
  · rw [ite_eq_right hp]
    have hmf := Nat.minFac_prime (by omega : k ≠ 1)
    have hmfd := Nat.minFac_dvd k
    have hsq : ((k.minFac : ℝ) ^ 2) ≤ k := by
      exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < k) hp
    by_cases hf : (k.minFac : ℝ) < z
    · exact roughWeight_eq_zero_of_small_prime hmf hmfd hf
    · have hle := pow_le_pow_left₀ hz (le_of_not_gt hf) 2
      exact (not_lt_of_ge (hle.trans hsq) hk2).elim

/-- Page 15 before display 52. In the square window, divide by a prime
between the two cutoffs. The remaining cofactor has the same prime and
rough indicators at the prime cutoff and at the lower cutoff. -/
theorem display52_cofactor_indicators {Y P ε : ℝ} (hY : 1 ≤ Y) (hP : 2 ≤ P)
    (hε : 0 ≤ ε) {m p : ℕ} (hm : m ∈ squareWindow Y) (hp : p.Prime) (hpm : p ∣ m)
    (hlo : Y ^ (1 / 6 + ε / 2) ≤ (p : ℝ))
    (hhi : (p : ℝ) ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) :
    roughWeight (p : ℝ) (m / p) = (if (m / p).Prime then (1 : ℂ) else 0) ∧
      roughWeight (Y ^ (1 / 6 + ε / 2)) (m / p) =
        (if (m / p).Prime then (1 : ℂ) else 0) := by
  have hY0 : 0 < Y := by linarith
  have hP0 : 0 < P := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hwin := (Finset.mem_filter.mp hm).2
  have hcast : ((m / p : ℕ) : ℝ) = (m : ℝ) / p :=
    Nat.cast_div hpm (ne_of_gt hp0)
  have hpsq : (p : ℝ) ^ 2 ≤ Real.sqrt Y / 2 := by
    have hb := pow_le_pow_left₀ hp0.le hhi 2
    have hy2 : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Y := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le, Real.sqrt_eq_rpow]
      congr 1
      norm_num
    rw [mul_pow, hy2] at hb
    have hp2 : P ^ (-2 : ℤ) ≤ 1 / 2 := by
      rw [zpow_neg, zpow_ofNat]
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have hp4 : (P ^ (-2 : ℤ)) ^ 2 ≤ 1 / 2 := by
      exact (pow_le_pow_left₀ (zpow_pos hP0 _).le hp2 2).trans (by norm_num)
    exact hb.trans (by
      simpa only [div_eq_mul_inv, one_mul] using
        mul_le_mul_of_nonneg_left hp4 (Real.sqrt_nonneg Y))
  have hpk : (p : ℝ) ≤ (m / p : ℕ) := by
    rw [hcast, le_div_iff₀ hp0, ← sq]
    exact hpsq.trans hwin.1
  have hkn : 1 < m / p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    exact Nat.lt_of_succ_le (by exact_mod_cast hp2.trans hpk)
  have hz : 0 ≤ Y ^ (1 / 6 + ε / 2) := Real.rpow_nonneg hY0.le _
  have hcof : ((m / p : ℕ) : ℝ) < (Y ^ (1 / 6 + ε / 2)) ^ 2 := by
    rw [hcast]
    refine (Eq33RouteD.quotient_lt_of_window Y ε hY0 m p hwin.2 hlo).trans_le ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num; linarith)
  exact ⟨roughWeight_eq_prime_below_square hp0.le hkn hpk
      (hcof.trans_le (pow_le_pow_left₀ hz hlo 2)),
    roughWeight_eq_prime_below_square hz hkn (hlo.trans hpk) hcof⟩

end LeanLab.KumchevLiu2007.BlockSplit628
