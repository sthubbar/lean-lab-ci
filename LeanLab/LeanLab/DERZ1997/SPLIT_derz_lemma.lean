import LeanLab.DERZ1997.Statements

namespace LeanLab.DERZ1997

/-- `θ b = θ a + Σ_{a < k ≤ b, k prime} log k` for `a ≤ b`. -/
private lemma theta_nat_add_k7q2 {a b : ℕ} (hab : a ≤ b) :
    Chebyshev.theta (b : ℝ) =
      Chebyshev.theta (a : ℝ) +
        ∑ k ∈ Finset.Ioc a b, if k.Prime then Real.log k else 0 := by
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  rw [Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]

set_option exponentiation.threshold 3000 in
private lemma log_ten_lt_k7q2 : Real.log 10 < 2.30261 := by
  have hn : (10 : ℕ) ^ 643 < 2 ^ 2136 := by norm_num
  have h : (10 : ℝ) ^ 643 < 2 ^ 2136 := by exact_mod_cast hn
  have h' := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h'
  push_cast at h'
  have := Real.log_two_lt_d9
  linarith

private lemma log_1e20_lt_k7q2 : Real.log (10 ^ 20) < 46.0522 := by
  rw [Real.log_pow]; have := log_ten_lt_k7q2; push_cast; linarith

private lemma log_ge_two_k7q2 {x : ℝ} (hx : 10 ^ 9 ≤ x) : 2 ≤ Real.log x := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have : Real.exp 2 < 8 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  linarith

private lemma sqrt_le_1e10_k7q2 {x : ℝ} (hx : x ≤ 10 ^ 20) : √x ≤ 10 ^ 10 := by
  rw [Real.sqrt_le_left (by norm_num)]; norm_num at hx ⊢; linarith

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
  intro x h1 h2
  have hL := Real.log_le_log (by linarith) h2
  have hL2 := log_1e20_lt_k7q2
  have hg := log_ge_two_k7q2 (x := x) (by linarith)
  have hs := sqrt_le_1e10_k7q2 h2
  have hs0 := Real.sqrt_nonneg x
  have hpi := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]
  have hprod : √x * (Real.log x - 2) * Real.log x ≤ 10 ^ 10 * (46.0522 - 2) * 46.0522 := by
    have hlx : Real.log x ≤ 46.0522 := hL.trans hL2.le
    have a : (Real.log x - 2) * Real.log x ≤ (46.0522 - 2) * 46.0522 :=
      mul_le_mul (by linarith) hlx (by linarith) (by norm_num)
    calc √x * (Real.log x - 2) * Real.log x = √x * ((Real.log x - 2) * Real.log x) := by ring
      _ ≤ 10 ^ 10 * ((46.0522 - 2) * 46.0522) := by
          apply mul_le_mul hs a (by nlinarith) (by norm_num)
      _ = _ := by ring
  nlinarith

/-- LEAF: elementary prime gap estimate for theta: if there is no prime strictly between p
and m, with p at most m and m at least 2, then theta at m + 4 is at most theta at p plus
twice the logarithm of m + 4, since among the last four integers at most two are prime. -/
theorem leaf_theta_gap {p m : ℕ} (hpm : p ≤ m) (h2 : 2 ≤ m)
    (hnp : ∀ k, p < k → k ≤ m → ¬ k.Prime) :
    Chebyshev.theta ((m + 4 : ℕ) : ℝ) ≤
      Chebyshev.theta (p : ℝ) + 2 * Real.log ((m + 4 : ℕ) : ℝ) := by
  have hsplit := theta_nat_add_k7q2 (a := p) (b := m + 4) (by omega)
  rw [← Finset.sum_Ioc_consecutive _ hpm (by omega : m ≤ m + 4)] at hsplit
  have hzero : ∑ k ∈ Finset.Ioc p m,
      (if k.Prime then Real.log k else 0) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [Finset.mem_Ioc] at hk
      simp [hnp k hk.1 hk.2]
  rw [hzero, zero_add] at hsplit
  set f : ℕ → ℝ := fun k => if k.Prime then Real.log k else 0 with hf
  have hIoc : Finset.Ioc m (m + 4) = {m + 1, m + 2, m + 3, m + 4} := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_singleton]; omega
  have hsum : ∑ k ∈ Finset.Ioc m (m + 4), f k =
      f (m + 1) + f (m + 2) + f (m + 3) + f (m + 4) := by
    rw [hIoc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  have hle : ∀ j, j ≤ 4 → f (m + j) ≤ Real.log ((m + 4 : ℕ) : ℝ) := by
    intro j hj
    simp only [hf]
    split_ifs with hp
    · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (by omega))
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m + 4))
  have hev : ∀ j, Even (m + j) → 2 < m + j → f (m + j) = 0 := by
    intro j he hj
    simp only [hf]
    rw [if_neg]
    intro hp
    exact absurd (hp.even_iff.mp he) (by omega)
  have key : f (m + 1) + f (m + 2) + f (m + 3) + f (m + 4) ≤
      2 * Real.log ((m + 4 : ℕ) : ℝ) := by
    rcases Nat.even_or_odd m with he | ho
    · have e2 := hev 2 (he.add (by decide)) (by omega)
      have e4 := hev 4 (he.add (by decide)) (by omega)
      have := hle 1 (by norm_num); have := hle 3 (by norm_num)
      rw [e2, e4]; linarith
    · have e1 := hev 1 ho.add_one (by omega)
      have e3 := hev 3 (ho.add_odd (by decide)) (by omega)
      have := hle 2 (by norm_num); have := hle 4 (by norm_num)
      rw [e1, e3]; linarith
  have hk := hsum.trans_le key
  rw [hsplit]; linarith

/-- LEAF: numerical comparison of the doubled theta error budget plus twice the logarithm
of 10 to the 20 against the claimed gap bound 1615 times 10 to the 9. -/
theorem leaf_numeric_gap :
    2 * (807195 * 10 ^ 6 : ℝ) + 2 * Real.log (10 ^ 20) <
      ((1615 * 10 ^ 9 : ℕ) : ℝ) := by
  have hlog : Real.log (10 ^ 20) ≤ 180 := by
    rw [Real.log_pow]
    push_cast
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    nlinarith
  push_cast
  linarith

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
