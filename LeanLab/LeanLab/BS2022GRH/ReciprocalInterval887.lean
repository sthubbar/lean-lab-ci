/- AI wrote this Lean code. The unweighted prime interval in the proof of
   Theorem 6, journal p. 1234. Goldbach is open. -/
import LeanLab.BS2022GRH.Lemma11C164
import LeanLab.AlmostPrimes.MertensRS320Link

namespace LeanLab.BS2022GRH.ReciprocalInterval887

open Finset Real
open LeanLab.AlmostPrimes
open LeanLab.Common.ThetaWindow

/-- The unweighted reciprocal prime interval uses the high range of the explicit Mertens bound. -/
theorem reciprocal_prime_interval_of_dusart (hD : DusartThm52k2) (n : ℕ)
    (hn : exp (exp 10) ≤ (n : ℝ)) :
    (∑ q ∈ U7153.Qset n, (1 : ℝ) / q) ≤ log (8 / 3) + 64 / log n ^ 2 := by
  have hn0 : (0 : ℝ) < n := (exp_pos _).trans_le hn
  have hL := Lemma11C164.log_lower n hn
  let w := U7153.zz n
  let z := U7153.yy n
  have hlogw : log w = (1 / 8 : ℝ) * log n := log_rpow hn0 _
  have hlogz : log z = (1 / 3 : ℝ) * log n := log_rpow hn0 _
  have hw0 : 0 < w := rpow_pos_of_pos hn0 _
  have hz0 : 0 < z := rpow_pos_of_pos hn0 _
  have hlogw0 : 0 < log w := by rw [hlogw]; linarith
  have hlogs : log w < log z := by rw [hlogw, hlogz]; linarith
  have hwz : w < z := (log_lt_log_iff hw0 hz0).mp hlogs
  have hwexp : exp 100 ≤ w := (le_log_iff_exp_le hw0).mp (by rw [hlogw]; linarith)
  have hexp : (2 : ℝ) ^ (100 : ℕ) ≤ exp 100 := by
    rw [← show exp 1 ^ (100 : ℕ) = exp 100 by rw [← exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1 : ℝ)]) _
  have hnum : (10 : ℝ) ^ 10 + 1 ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
  have hw : (10 : ℝ) ^ 10 + 1 ≤ w := hnum.trans (hexp.trans hwexp)
  have hsub : U7153.Qset n ⊆ DDLemma21.primesIn w z := by
    intro p hp
    obtain ⟨_, hprime, hleft, hright⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr hright), hprime, hleft, hright⟩
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => by positivity : ∀ p ∈ DDLemma21.primesIn w z, p ∉ U7153.Qset n → 0 ≤ (1 : ℝ) / p)
  have hr := MertensRS320.RSHyp_high hD hw hwz
  have hq : log z / log w = (8 / 3 : ℝ) := by
    rw [hlogw, hlogz]
    field_simp [show log (n : ℝ) ≠ 0 by linarith]
  have hez : (1 : ℝ) / log z ^ 2 ≤ 1 / log w ^ 2 :=
    one_div_le_one_div_of_le (pow_pos hlogw0 2) (pow_le_pow_left₀ hlogw0.le hlogs.le 2)
  have hew : (1 : ℝ) / log w ^ 2 = 64 / log n ^ 2 := by
    rw [hlogw]
    field_simp [show log (n : ℝ) ≠ 0 by linarith]
    ring
  rw [hq] at hr
  linarith

end LeanLab.BS2022GRH.ReciprocalInterval887

#print axioms LeanLab.BS2022GRH.ReciprocalInterval887.reciprocal_prime_interval_of_dusart
