import LeanLab.ChirreHagen2025.ValueSplit358
import LeanLab.BS2022GRH.ThetaInputs224

/-!
Chirre and Hagen page 13, Appendix A.1, uses a prime-index cutoff.
Two finite prime bands detect the error in using the cutoff as a prime value.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.PrimeTailAudit

open Finset TailIntegral297

/-- Page 13, the difference of theta sums on a finite prime-value interval. -/
private theorem theta_sub_eq_prime_band (A B : ℕ) (hAB : A ≤ B) :
    Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ) =
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, Real.log (p : ℝ) := by
  classical
  have he : (Finset.Icc 0 B).filter Nat.Prime =
      (Finset.Icc 0 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime := by
    rw [← Finset.filter_union]
    congr 1
    ext p
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have hd : Disjoint ((Finset.Icc 0 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
    Nat.floor_natCast, Nat.floor_natCast, he, Finset.sum_union hd]
  ring

/-- Page 13, bound the weighted mass from below by dividing a theta increment
by the largest denominator in its band. -/
private theorem prime_band_lower (A B : ℕ) (hAB : A ≤ B) (D : ℝ)
    (hD : Real.sqrt (B : ℝ) * ((B : ℝ) - 1) ≤ D) :
    (Chebyshev.theta (B : ℝ) - Chebyshev.theta (A : ℝ)) / D ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, weight p := by
  rw [theta_sub_eq_prime_band A B hAB, Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hp_b, hp_prime⟩ := mem_filter.mp hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp_prime.one_lt
  have hpB : (p : ℝ) ≤ B := by exact_mod_cast (mem_Ioc.mp hp_b).2
  unfold weight
  apply div_le_div_of_nonneg_left (Real.log_nonneg hp1.le) (by positivity)
  exact (mul_le_mul (Real.sqrt_le_sqrt hpB) (sub_le_sub_right hpB 1)
    (by linarith) (Real.sqrt_nonneg _)).trans hD

/-- Page 13, two finite bands force the prime-value tail above the printed
integral budget if the stated theta endpoint estimates are supplied. -/
theorem prime_value_tail_gt_of_theta
    (hA : Chebyshev.theta 26355867 ≤ 26355867)
    (hB : 52985000 ≤ Chebyshev.theta 53000000)
    (hB' : Chebyshev.theta 53000000 ≤ 53000000)
    (hC : 79981000 ≤ Chebyshev.theta 80000000) :
    (0.000104 : ℝ) < ∑' p : {p : Nat.Primes // 26355867 < (p : ℕ)}, weight (p : Nat.Primes) := by
  classical
  let A : ℕ := 26355867
  let B : ℕ := 53000000
  let C : ℕ := 80000000
  have hsAB : Real.sqrt (B : ℝ) ≤ 7281 := (Real.sqrt_le_iff).2 (by norm_num [B])
  have hsBC : Real.sqrt (C : ℝ) ≤ 8945 := (Real.sqrt_le_iff).2 (by norm_num [C])
  have h1 := prime_band_lower A B (by norm_num [A, B]) (7281 * 53000000)
    (mul_le_mul hsAB (by norm_num [B]) (by norm_num [B]) (by norm_num))
  have h2 := prime_band_lower B C (by norm_num [B, C]) (8945 * 80000000)
    (mul_le_mul hsBC (by norm_num [C]) (by norm_num [C]) (by norm_num))
  have hl1 : ((52985000 : ℝ) - 26355867) / (7281 * 53000000) ≤
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, weight p := by
    refine le_trans (div_le_div_of_nonneg_right (sub_le_sub hB hA) (by norm_num)) ?_
    exact h1
  have hl2 : ((79981000 : ℝ) - 53000000) / (8945 * 80000000) ≤
      ∑ p ∈ (Finset.Ioc B C).filter Nat.Prime, weight p := by
    refine le_trans (div_le_div_of_nonneg_right (sub_le_sub hC hB') (by norm_num)) ?_
    exact h2
  have hsplit {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
      (Finset.Icc 1 c).filter Nat.Prime =
        ((Finset.Icc 1 a).filter Nat.Prime ∪ (Finset.Ioc a b).filter Nat.Prime) ∪
        (Finset.Ioc b c).filter Nat.Prime := by
    rw [← Finset.filter_union, ← Finset.filter_union]
    congr 1
    ext p
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have he := hsplit (show A ≤ B by norm_num [A, B]) (show B ≤ C by norm_num [B, C])
  have hDisj1 : Disjoint ((Finset.Icc 1 A).filter Nat.Prime) ((Finset.Ioc A B).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (mem_Icc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  have hDisj2 : Disjoint ((Finset.Icc 1 A).filter Nat.Prime ∪ (Finset.Ioc A B).filter Nat.Prime)
      ((Finset.Ioc B C).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h := (mem_Ioc.mp (mem_filter.mp hq).1).1
    rcases mem_union.mp hp with ha | hb
    · have h' := (mem_Icc.mp (mem_filter.mp ha).1).2
      dsimp [A, B] at h h'
      omega
    · exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hb).1).2) h
  have heSum := ValueSplit358.prime_value_split C
  rw [he, Finset.sum_union hDisj2, Finset.sum_union hDisj1] at heSum
  have haSum := ValueSplit358.prime_value_split A
  have hnon : 0 ≤ ∑' p : {p : Nat.Primes // C < (p : ℕ)}, weight (p : Nat.Primes) := by
    apply tsum_nonneg
    intro p
    have h : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.1.2.one_lt.le
    unfold weight
    exact div_nonneg (Real.log_nonneg h) (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h))
  change (0.000104 : ℝ) < ∑' p : {p : Nat.Primes // A < (p : ℕ)}, weight (p : Nat.Primes)
  linarith only [hl1, hl2, heSum, haSum, hnon]


/-- Page 13, the inherited prime-value tail comparison fails at 26355867.
CONDITIONAL on the cited Büthe theta estimates at the three finite endpoints.
The paper's cutoff uses the prime index. -/
theorem not_inherited_prime_value_tail :
    ¬ ((∑' p : {p : Nat.Primes // 26355867 < (p : ℕ)}, weight (p : Nat.Primes)) ≤
      ∫ x in Set.Ioi (26355867 : ℝ), weight (x * Real.log x)) := by
  have h1 := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 26355867 (by norm_num) (by norm_num)
  have h2 := LeanLab.BS2022GRH.ThetaLeavesS63.buthe2018_display16 53000000 (by norm_num) (by norm_num)
  have h3 := LeanLab.BS2022GRH.ThetaInputs224.theta_buthe_1e19 53000000 (by norm_num) (by norm_num)
  have h4 := LeanLab.BS2022GRH.ThetaLeavesS63.buthe2018_display16 80000000 (by norm_num) (by norm_num)
  have hs2 : Real.sqrt (53000000 : ℝ) ≤ 7281 := Real.sqrt_le_iff.2 (by norm_num)
  have hs4 : Real.sqrt (80000000 : ℝ) ≤ 8945 := Real.sqrt_le_iff.2 (by norm_num)
  have htail := prime_value_tail_gt_of_theta (by linarith [Real.sqrt_nonneg (26355867 : ℝ)])
    (by linarith) (by linarith [Real.sqrt_nonneg (53000000 : ℝ)]) (by linarith)
  have hIntegral := ValueSplit358.leaf_integral_bound 26355867 rfl
  intro h
  change (∑' p : {p : Nat.Primes // 26355867 < (p : ℕ)}, weight (p : Nat.Primes)) ≤ _ at h
  exact (not_lt_of_ge (h.trans (show (∫ x in Set.Ioi (26355867 : ℝ), weight (x * Real.log x)) ≤
    0.000104 from hIntegral.le))) htail

#print axioms theta_sub_eq_prime_band
#print axioms prime_band_lower

end LeanLab.ChirreHagen2025.PrimeTailAudit
