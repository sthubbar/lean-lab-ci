import LeanLab.ChebyshevExplicit.Feed1122_Novelty1615_chebyshev_pi_bounds_from_96098

/-!
# Split of the upper prime counting inequality

The statement that the prime count at `n` is below `n / log n` times
`1 + 3 / (2 * log n)` is decomposed here into six leaves, one identity and five estimates,
each strictly weaker than the statement. The assembly theorem at the bottom proves the same
statement from the leaves and does not use the statement being split.

Leaves:
* `rs_pi_eq_theta_div_log_add_integral_nat`: opening identity, prime count from theta.
* `rs_theta_le_self_add_self_div_log_sq`: theta at most the identity plus a log squared defect.
* `rs_integral_one_div_log_sq_le`: explicit bound for the log squared reciprocal integral.
* `rs_integral_one_div_log_pow_four_le`: explicit bound for the log fourth power reciprocal integral.
* `rs_pi_lt_div_log_mul_finite`: the base range `2 ≤ n ≤ 60000`.
* `rs_div_log_margin_algebra`: the closing real inequality once `log n ≥ 11`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- LEAF: opening identity of the argument, Abel summation specialized to natural
arguments: it rewrites the prime count at `n` as theta at `n` divided by `log n` plus
the first integral moment of theta. One identity, `n ≥ 2`. -/
theorem rs_pi_eq_theta_div_log_add_integral_nat (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) =
      Chebyshev.theta (n : ℝ) / Real.log (n : ℝ) +
        ∫ t in (2 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) := by
  sorry

/-- LEAF: the theta estimate feeding the identity above: theta at `t` is at most `t`
plus `t` divided by `log t` squared, for `t ≥ 2`. One estimate, the whole analytic
content of the upper bound. -/
theorem rs_theta_le_self_add_self_div_log_sq {t : ℝ} (ht : 2 ≤ t) :
    Chebyshev.theta t ≤ t + t / Real.log t ^ 2 := by
  sorry

/-- LEAF: explicit bound for the reciprocal log squared integral: its value from `2` to
`x` is at most `x / log x ^ 2 + 2 * x / log x ^ 3 + 12 * x / log x ^ 4 + 8`, for `x ≥ 2`.
One estimate on a single integral. -/
theorem rs_integral_one_div_log_sq_le {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 2 ≤
      x / Real.log x ^ 2 + 2 * x / Real.log x ^ 3 + 12 * x / Real.log x ^ 4 + 8 := by
  sorry

/-- LEAF: explicit bound for the reciprocal log fourth power integral: its value from `2`
to `x` is at most `x / log x ^ 4 + 4 * x / log x ^ 5 + 40 * x / log x ^ 6 + 6`, for
`x ≥ 2`. One estimate on a single integral. -/
theorem rs_integral_one_div_log_pow_four_le {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, 1 / Real.log t ^ 4 ≤
      x / Real.log x ^ 4 + 4 * x / Real.log x ^ 5 + 40 * x / Real.log x ^ 6 + 6 := by
  sorry

/-- LEAF: the base range of the proof: for `2 ≤ n ≤ 60000` the inequality holds by a
direct finite verification. One inequality on a bounded range. -/
theorem rs_pi_lt_div_log_mul_finite (n : ℕ) (hn : 2 ≤ n) (hn60000 : n ≤ 60000) :
    (Nat.primeCounting n : ℝ) <
      (n : ℝ) / Real.log n * (1 + 3 / (2 * Real.log n)) := by
  sorry

/-- LEAF: the closing algebra of the proof: once `log x ≥ 11`, the assembled sum
`x / log x + x / log x ^ 2 + 3 * x / log x ^ 3 + 13 * x / log x ^ 4 + 4 * x / log x ^ 5
+ 40 * x / log x ^ 6 + 14` is strictly below `x / log x * (1 + 3 / (2 * log x))`.
One inequality, pure real algebra, no primes. -/
theorem rs_div_log_margin_algebra {x : ℝ} (hx : (11 : ℝ) ≤ Real.log x) :
    x / Real.log x + x / Real.log x ^ 2 + 3 * x / Real.log x ^ 3 +
        13 * x / Real.log x ^ 4 + 4 * x / Real.log x ^ 5 + 40 * x / Real.log x ^ 6 + 14 <
      x / Real.log x * (1 + 3 / (2 * Real.log x)) := by
  sorry

/-- PROVED: `exp 11 ≤ 60000`. -/
private theorem rs_exp11_le : Real.exp 11 ≤ (60000 : ℝ) := by
  have h : Real.exp 11 = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h]
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h11 : (2.7182818286 : ℝ) ^ 11 ≤ 60000 := by norm_num
  exact (pow_le_pow_left₀ (Real.exp_pos 1).le he.le 11).trans h11

/-- PROVED: integrability of the reciprocal log fourth power on `[a, b]` with `1 < a`. -/
private theorem rs_intervalIntegrable_one_div_log_pow_four {a b : ℝ} (ha : 1 < a) (hb : 1 < b) :
    IntervalIntegrable (fun x ↦ 1 / Real.log x ^ 4) MeasureTheory.volume a b := by
  refine ContinuousOn.intervalIntegrable fun x hx ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.mem_uIcc] at hx
  have hx0 : (0 : ℝ) < x := by rcases hx with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  have hlogne : Real.log x ≠ 0 := ne_of_gt (Real.log_pos (by linarith))
  have h4 : Real.log x ^ 4 ≠ 0 := pow_ne_zero _ hlogne
  fun_prop

theorem rs_pi_lt_div_log_mul_split (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) < (n : ℝ) / Real.log n * (1 + 3 / (2 * Real.log n)) := by
  by_cases hs : n ≤ 60000
  · exact rs_pi_lt_div_log_mul_finite n hn hs
  · push_neg at hs
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn60000 : (60000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs.le
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hlog
    have hl11 : (11 : ℝ) ≤ Real.log (n : ℝ) := by
      rw [Real.le_log_iff_exp_le hn0]
      exact rs_exp11_le.trans hn60000
    have hπ := rs_pi_eq_theta_div_log_add_integral_nat n hn
    have hθ := rs_theta_le_self_add_self_div_log_sq (t := (n : ℝ)) hnR
    have hterm1 : Chebyshev.theta (n : ℝ) / Real.log (n : ℝ) ≤
        (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) ^ 3 := by
      have h1 : Chebyshev.theta (n : ℝ) / Real.log (n : ℝ) ≤
          ((n : ℝ) + (n : ℝ) / Real.log (n : ℝ) ^ 2) / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hθ hlog.le
      have h2 : ((n : ℝ) + (n : ℝ) / Real.log (n : ℝ) ^ 2) / Real.log (n : ℝ) =
          (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) ^ 3 := by
        field_simp
        ring
      exact h1.trans_eq h2
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) (n : ℝ),
        Chebyshev.theta t / (t * Real.log t ^ 2) ≤
          1 / Real.log t ^ 2 + 1 / Real.log t ^ 4 := by
      intro t ht
      have ht0 : (0 : ℝ) < t := by linarith [ht.1]
      have htne : t ≠ 0 := ne_of_gt ht0
      have hlt : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      have hlogne : Real.log t ≠ 0 := ne_of_gt hlt
      have hθt := rs_theta_le_self_add_self_div_log_sq (t := t) (by linarith [ht.1])
      calc Chebyshev.theta t / (t * Real.log t ^ 2)
          ≤ (t + t / Real.log t ^ 2) / (t * Real.log t ^ 2) :=
            div_le_div_of_nonneg_right hθt (mul_nonneg ht0.le (pow_nonneg hlt.le 2))
        _ = 1 / Real.log t ^ 2 + 1 / Real.log t ^ 4 := by
            field_simp
            ring
    have hθI : IntervalIntegrable (fun t ↦ Chebyshev.theta t / (t * Real.log t ^ 2))
        MeasureTheory.volume (2 : ℝ) (n : ℝ) := by
      rw [intervalIntegrable_iff, Set.uIoc_of_le (by linarith : (2 : ℝ) ≤ (n : ℝ)),
        ← integrableOn_Icc_iff_integrableOn_Ioc]
      exact Chebyshev.integrableOn_theta_div_id_mul_log_sq _
    have h2i := Chebyshev.intervalIntegrable_one_div_log_sq (show (1 : ℝ) < 2 by norm_num)
      (show (1 : ℝ) < (n : ℝ) by linarith)
    have h4i := rs_intervalIntegrable_one_div_log_pow_four (show (1 : ℝ) < 2 by norm_num)
      (show (1 : ℝ) < (n : ℝ) by linarith)
    have hIeq : ∫ t in (2 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        (∫ t in (2 : ℝ)..(n : ℝ), 1 / Real.log t ^ 2) +
          ∫ t in (2 : ℝ)..(n : ℝ), 1 / Real.log t ^ 4 := by
      rw [← intervalIntegral.integral_add h2i h4i]
      exact intervalIntegral.integral_mono_on (by linarith : (2 : ℝ) ≤ (n : ℝ)) hθI
        (h2i.add h4i) fun t ht ↦ hpt t ht
    have hI2 := rs_integral_one_div_log_sq_le (x := (n : ℝ)) (by linarith : (2 : ℝ) ≤ (n : ℝ))
    have hI4 := rs_integral_one_div_log_pow_four_le (x := (n : ℝ)) (by linarith : (2 : ℝ) ≤ (n : ℝ))
    have hθi : ∫ t in (2 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        (n : ℝ) / Real.log (n : ℝ) ^ 2 + 2 * (n : ℝ) / Real.log (n : ℝ) ^ 3 +
          12 * (n : ℝ) / Real.log (n : ℝ) ^ 4 + 8 +
          ((n : ℝ) / Real.log (n : ℝ) ^ 4 + 4 * (n : ℝ) / Real.log (n : ℝ) ^ 5 +
            40 * (n : ℝ) / Real.log (n : ℝ) ^ 6 + 6) :=
      hIeq.trans (add_le_add hI2 hI4)
    have hbound : Chebyshev.theta (n : ℝ) / Real.log (n : ℝ) +
        ∫ t in (2 : ℝ)..(n : ℝ), Chebyshev.theta t / (t * Real.log t ^ 2) ≤
        (n : ℝ) / Real.log (n : ℝ) + (n : ℝ) / Real.log (n : ℝ) ^ 2 +
          3 * (n : ℝ) / Real.log (n : ℝ) ^ 3 + 13 * (n : ℝ) / Real.log (n : ℝ) ^ 4 +
          4 * (n : ℝ) / Real.log (n : ℝ) ^ 5 + 40 * (n : ℝ) / Real.log (n : ℝ) ^ 6 + 14 := by
      have h := add_le_add hterm1 hθi
      linarith [h]
    have hfinal := lt_of_le_of_lt hbound (rs_div_log_margin_algebra (x := (n : ℝ)) hl11)
    rw [← hπ] at hfinal
    exact hfinal

end LeanLab.ChebyshevExplicit.Novelty1615
