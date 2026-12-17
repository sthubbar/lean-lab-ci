/-
P0069 pages 24 and 42. Prime counting in the interval for the last factor.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

namespace LeanLab.BHP1997.T131PrimeWindow861

open scoped BigOperators

/-- A bound for the theta error on a real interval gives a count estimate
with denominator the logarithm of the upper endpoint. -/
theorem prime_count_error_of_theta_window {u v E : ℝ} (hu : 1 < u) (huv : u ≤ v)
    (hθ : |Chebyshev.theta v - Chebyshev.theta u - (v - u)| ≤ E) :
    |(((Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime).card : ℝ) - (v - u) / Real.log v| ≤
      E / Real.log u + (v - u) * (Real.log v - Real.log u) / (Real.log u * Real.log v) := by
  classical
  let primes := (Finset.Ioc ⌊u⌋₊ ⌊v⌋₊).filter Nat.Prime
  let count : ℝ := primes.card
  let total := ∑ n ∈ primes, Real.log (n : ℝ)
  change |count - (v - u) / Real.log v| ≤ _
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have hlogu := Real.log_pos hu
  have hlogv := Real.log_pos (hu.trans_le huv)
  have hlog := Real.log_le_log hu0 huv
  have htotal : total = Chebyshev.theta v - Chebyshev.theta u := by
    simp only [total, primes, Chebyshev.theta, Finset.sum_filter]
    have hsplit := Finset.sum_Ioc_consecutive
      (fun n : ℕ => if n.Prime then Real.log (n : ℝ) else 0)
      (Nat.zero_le ⌊u⌋₊) (Nat.floor_mono huv)
    linarith
  have herr : |total - (v - u)| ≤ E := by simpa only [htotal] using hθ
  have hlo : count * Real.log u ≤ total := by
    calc
      count * Real.log u = ∑ _n ∈ primes, Real.log u := by simp [count, nsmul_eq_mul]
      _ ≤ total := Finset.sum_le_sum fun n hn =>
        Real.log_le_log hu0 (Nat.lt_of_floor_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1).le
  have hhi : total ≤ count * Real.log v := by
    calc
      total ≤ ∑ _n ∈ primes, Real.log v := by
        apply Finset.sum_le_sum
        intro n hn
        have hn' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
        have hnu : u < (n : ℝ) := Nat.lt_of_floor_lt hn'.1
        exact Real.log_le_log (hu0.trans hnu) ((Nat.cast_le.mpr hn'.2).trans (Nat.floor_le hv0.le))
      _ = count * Real.log v := by simp [count, nsmul_eq_mul]
  have hE : 0 ≤ E := (abs_nonneg _).trans herr
  obtain ⟨herrorLo, herrorHi⟩ := abs_le.mp herr
  have hcountLo : (v - u - E) / Real.log v ≤ count := by
    apply (div_le_iff₀ hlogv).2
    linarith
  have hcountHi : count ≤ (v - u + E) / Real.log u := by
    apply (le_div_iff₀ hlogu).2
    linarith
  have hvariation : 0 ≤ (v - u) * (Real.log v - Real.log u) / (Real.log u * Real.log v) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hlog)) (mul_nonneg hlogu.le hlogv.le)
  rw [abs_le]
  constructor
  · have hcompare := div_le_div_of_nonneg_left hE hlogu hlog
    rw [sub_div] at hcountLo
    linarith
  · calc
      count - (v - u) / Real.log v ≤
          (v - u + E) / Real.log u - (v - u) / Real.log v :=
        sub_le_sub_right hcountHi _
      _ = E / Real.log u + (v - u) * (Real.log v - Real.log u) / (Real.log u * Real.log v) := by
        field_simp [hlogu.ne', hlogv.ne'] <;> ring

end LeanLab.BHP1997.T131PrimeWindow861
