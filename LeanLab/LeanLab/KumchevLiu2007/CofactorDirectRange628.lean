/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorParameters628
import LeanLab.KumchevLiu2007.Cofactor52

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Task556a
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 before display 52. On one prime block the rough
cofactor can be replaced by its prime indicator. -/
theorem cofactor_second_display52_primes {Y P ε M : ℝ} {n : ℕ}
    (hY : 1 ≤ Y) (hP : 2 ≤ P) (hε : 0 ≤ ε) (hn : n ∈ squareWindow Y) :
    (∑ p ∈ cofactorPrimes (Y ^ (1 / 6 + ε / 2)) (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) M n,
      roughWeight (Y ^ (1 / 6 + ε / 2)) (n / p)) =
    ∑ p ∈ cofactorPrimes (Y ^ (1 / 6 + ε / 2)) (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) M n,
      if (n / p).Prime then (1 : ℂ) else 0 := by
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨_, hprime, hlo, hhi, hpn⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  exact (display52_cofactor_indicators hY hP hε hn hprime hpn hlo hhi.le).2

/-- P0088 page 10 Lemma 3.2 and page 15 after display 52. At epsilon one
eighteenth and the lower endpoint for H, the direct type II upper bound
for M is below half the prime cutoff. -/
theorem cofactor_direct_typeII_power_gap {X P : ℝ}
    (hX : (3 : ℝ) ^ (72 : ℕ) ≤ X) (hP : 1 ≤ P) :
    X ^ (7 / 18 + 1 / 18 : ℝ) * P ^ (-4 : ℤ) /
        (Real.sqrt (windowY X (1 / 18)) * P) <
      windowY X (1 / 18) ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) / 2 := by
  have hX0 : 0 < X := (by positivity : 0 < (3 : ℝ) ^ (72 : ℕ)).trans_le hX
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  have hY : windowY X (1 / 18) = X ^ (11 / 18 : ℝ) := by
    unfold windowY
    congr 1
    norm_num
  have hs : Real.sqrt (windowY X (1 / 18)) = X ^ (11 / 36 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hY, ← Real.rpow_mul hX0.le]
    congr 1
    norm_num
  have hZ : windowY X (1 / 18) ^ (1 / 4 : ℝ) = X ^ (11 / 72 : ℝ) := by
    rw [hY, ← Real.rpow_mul hX0.le]
    congr 1
    norm_num
  have hx : 3 ≤ X ^ (1 / 72 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hX (show (0 : ℝ) ≤ 1 / 72 by norm_num)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3),
      show ((72 : ℕ) : ℝ) * (1 / 72) = 1 by norm_num, Real.rpow_one] at h
  have he : X ^ (7 / 18 + 1 / 18 : ℝ) = X ^ (5 / 36 : ℝ) * X ^ (11 / 36 : ℝ) := by
    rw [← Real.rpow_add hX0]
    congr 1
    norm_num
  rw [hs, hZ, he, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  have hEq : X ^ (5 / 36 : ℝ) * X ^ (11 / 36 : ℝ) * (P ^ 4)⁻¹ /
      (X ^ (11 / 36 : ℝ) * P) = X ^ (5 / 36 : ℝ) / P ^ (5 : ℕ) := by
    have hn := (Real.rpow_pos_of_pos hX0 (11 / 36)).ne'
    field_simp
  rw [hEq, ← div_eq_mul_inv]
  calc
    _ ≤ X ^ (5 / 36 : ℝ) / P ^ (2 : ℕ) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hP0 _)
        (pow_le_pow_right₀ hP (by norm_num))
    _ < _ := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      rw [show X ^ (5 / 36 : ℝ) / P ^ (2 : ℕ) * (P ^ (2 : ℕ) * 2) =
        X ^ (5 / 36 : ℝ) * 2 by field_simp]
      rw [show X ^ (11 / 72 : ℝ) = X ^ (5 / 36 : ℝ) * X ^ (1 / 72 : ℝ) by
        rw [← Real.rpow_add hX0]
        congr 1
        norm_num]
      exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

end LeanLab.KumchevLiu2007.BlockSplit628
