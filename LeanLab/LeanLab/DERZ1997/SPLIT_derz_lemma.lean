import LeanLab.DERZ1997.Statements

namespace LeanLab.DERZ1997

/-- LEAF: GRH gives the explicit pointwise bound on the Chebyshev theta function,
namely absolute value of theta x minus x below sqrt x times (log x - 2) log x divided by 8 pi
for every real x at least 23 times 10 to the 8. -/
theorem leaf_schoenfeld_theta (hG : GRH) :
    ∀ x : ℝ, 23 * 10 ^ 8 ≤ x →
      |Chebyshev.theta x - x| <
        Real.sqrt x * (Real.log x - 2) * Real.log x / (8 * Real.pi) := by
  sorry

/-- LEAF: numerical uniformisation of the theta error bound, namely on the interval from
10 to the 11 up to 10 to the 20 the formula sqrt x times (log x - 2) log x divided by 8 pi
is at most 807195 times 10 to the 6. -/
theorem leaf_schoenfeld_numeric :
    ∀ x : ℝ, 10 ^ 11 ≤ x → x ≤ 10 ^ 20 →
      Real.sqrt x * (Real.log x - 2) * Real.log x / (8 * Real.pi) ≤
        807195 * 10 ^ 6 := by
  sorry

/-- LEAF: elementary prime gap estimate for theta: if there is no prime strictly between p
and m, with p at most m and m at least 2, then theta at m + 4 is at most theta at p plus
twice the logarithm of m + 4, since among the last four integers at most two are prime. -/
theorem leaf_theta_gap {p m : ℕ} (hpm : p ≤ m) (h2 : 2 ≤ m)
    (hnp : ∀ k, p < k → k ≤ m → ¬ k.Prime) :
    Chebyshev.theta ((m + 4 : ℕ) : ℝ) ≤
      Chebyshev.theta (p : ℝ) + 2 * Real.log ((m + 4 : ℕ) : ℝ) := by
  sorry

/-- LEAF: numerical comparison of the doubled theta error budget plus twice the logarithm
of 10 to the 20 against the claimed gap bound 1615 times 10 to the 9. -/
theorem leaf_numeric_gap :
    2 * (807195 * 10 ^ 6 : ℝ) + 2 * Real.log (10 ^ 20) <
      ((1615 * 10 ^ 9 : ℕ) : ℝ) := by
  sorry

/-- The uniform theta error bound on the interval from 10 to the 11 to 10 to the 20,
combining the pointwise GRH estimate with its numerical majorant. -/
private theorem theta_uniform_from_leaves (hG : GRH) :
    ∀ x : ℝ, 10 ^ 11 ≤ x → x ≤ 10 ^ 20 →
      |Chebyshev.theta x - x| ≤ 807195 * 10 ^ 6 := by
  intro x h1 h2
  exact (leaf_schoenfeld_theta hG x (by linarith)).le.trans
    (leaf_schoenfeld_numeric x h1 h2)

/-- The counting argument: if a uniform theta error bound C holds on the range from 10 to
the 11 to 10 to the 20, and twice C plus twice log of 10 to the 20 is less than H, with
H at least 10 to the 12, then every n between 6 and 10 to the 20 has a prime p with
4 at most n - p at most H. -/
private theorem gap_of_theta_uniform (C : ℝ) (H : ℕ)
    (hθ : ∀ x : ℝ, 10 ^ 11 ≤ x → x ≤ 10 ^ 20 → |Chebyshev.theta x - x| ≤ C)
    (hH : 2 * C + 2 * Real.log (10 ^ 20) < (H : ℝ)) (hH1 : 10 ^ 12 ≤ H) :
    ∀ n : ℕ, 6 ≤ n → n ≤ 10 ^ 20 →
      ∃ p : ℕ, p.Prime ∧ 4 ≤ n - p ∧ n - p ≤ H := by
  intro n h6 hn
  rcases Nat.lt_or_ge n (H + 4) with hsmall | hbig
  · rcases Nat.lt_or_ge n 7 with h7 | h7
    · exact ⟨2, Nat.prime_two, by omega, by omega⟩
    · exact ⟨3, Nat.prime_three, by omega, by omega⟩
  set m := n - 4 with hm
  have hm12 : 10 ^ 12 ≤ m := by omega
  obtain ⟨q, hq, hq1, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hqm : q ≤ m := by omega
  set p := Nat.findGreatest Nat.Prime m with hpdef
  have hqp : q ≤ p := Nat.le_findGreatest hqm hq
  have hp : p.Prime := Nat.findGreatest_spec hqm hq
  have hpm : p ≤ m := Nat.findGreatest_le m
  have hnp : ∀ k, p < k → k ≤ m → ¬ k.Prime := fun k h1 h2 =>
    Nat.findGreatest_is_greatest h1 h2
  have hp11 : 10 ^ 11 ≤ p := by omega
  refine ⟨p, hp, by omega, ?_⟩
  have hθg := leaf_theta_gap hpm (by omega) hnp
  have hn4 : m + 4 = n := by omega
  rw [hn4] at hθg
  have hpR : (10 : ℝ) ^ 11 ≤ (p : ℝ) := by exact_mod_cast hp11
  have hnR : (n : ℝ) ≤ 10 ^ 20 := by exact_mod_cast hn
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast (by omega : p ≤ n)
  have h1 := hθ n (by linarith) hnR
  have h2 := hθ p (by linarith) (by linarith)
  have hlog : Real.log n ≤ Real.log (10 ^ 20) :=
    Real.log_le_log (by linarith) hnR
  have hreal : (n : ℝ) - p < (H : ℝ) := by
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    linarith
  have : ((n - p : ℕ) : ℝ) < (H : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    exact hreal
  exact_mod_cast this.le

theorem derz_lemma_split : GRH → ∀ n : ℕ, 6 ≤ n → n ≤ 10 ^ 20 →
    ∃ p : ℕ, p.Prime ∧ 4 ≤ n - p ∧ n - p ≤ 1615 * 10 ^ 9 := by
  intro hG
  exact gap_of_theta_uniform (807195 * 10 ^ 6) (1615 * 10 ^ 9)
    (theta_uniform_from_leaves hG) leaf_numeric_gap (by norm_num)

end LeanLab.DERZ1997
