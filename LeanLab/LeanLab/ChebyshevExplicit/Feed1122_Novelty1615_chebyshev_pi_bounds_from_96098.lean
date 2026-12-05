import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 400000

/-!
# ChebyshevExplicit, feed 1122 split of `chebyshev_pi_bounds_from_96098`

AI wrote this Lean code. Binary Goldbach is open.

The two sided bound with the constants 0.92129 and 1.10555 from 96098 on is split into
three leaves. The lower half follows from Rosser and Schoenfeld 1962, Corollary 1, display (3.5):
`π x > x / log x` for `x ≥ 17`. The upper half follows, once `log n ≥ 15`, from Rosser and
Schoenfeld 1962, Theorem 1, display (3.2): `π x < x / log x * (1 + 3 / (2 log x))` for `x > 1`,
since `1 + 3/30 = 1.1 ≤ 1.10555`. The remaining range `96098 ≤ n < 3300000` is a finite check,
which the numerics of unit U-1615 cover, tested to 4e6. The assembly below is complete.
-/

namespace LeanLab.ChebyshevExplicit.Novelty1615

/-- LEAF: Rosser and Schoenfeld 1962, Approximate formulas for some functions of prime numbers,
Corollary 1, display (3.5): `x / log x < π x` for `x ≥ 17`, at natural arguments. CITED-LEFT, HARD. -/
theorem rs_pi_gt_div_log (n : ℕ) (hn : 17 ≤ n) :
    (n : ℝ) / Real.log n < (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: Rosser and Schoenfeld 1962, Theorem 1, display (3.2): `π x < x / log x * (1 + 3 / (2 log x))`
for `x > 1`, at natural arguments. CITED-LEFT, HARD. -/
theorem rs_pi_lt_div_log_mul (n : ℕ) (hn : 2 ≤ n) :
    (Nat.primeCounting n : ℝ) < (n : ℝ) / Real.log n * (1 + 3 / (2 * Real.log n)) := by
  sorry


private theorem prime_iff_gcd_fact (N m : ℕ) (h0 : 2 ≤ N) (h1 : N < m) (h2 : m ≤ N * N) :
    Nat.Prime m ↔ Nat.gcd m (Nat.factorial N) = 1 := by
  constructor
  · intro hm
    by_contra hne
    obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne
    have hqm : q ∣ m := hqg.trans (Nat.gcd_dvd_left m (Nat.factorial N))
    have hqW : q ∣ Nat.factorial N := hqg.trans (Nat.gcd_dvd_right m (Nat.factorial N))
    have hqle : q ≤ N := (Nat.Prime.dvd_factorial hq).mp hqW
    rcases hm.eq_one_or_self_of_dvd q hqm with h | h
    · exact hq.ne_one h
    · omega
  · intro h
    by_contra np
    have hm2 : 2 ≤ m := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := (Nat.not_prime_iff_exists_mul_eq hm2).mp np
    have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; omega
    have ha1 : a ≠ 1 := by rintro rfl; rw [one_mul] at hab; omega
    have ha2 : 2 ≤ a := by omega
    have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; omega
    have hb1 : b ≠ 1 := by rintro rfl; rw [mul_one] at hab; omega
    have hb2 : 2 ≤ b := by omega
    set s := min a b with hs
    have hs2 : 2 ≤ s := le_min ha2 hb2
    have hss : s * s ≤ m := by
      rcases le_total a b with h' | h'
      · rw [hs, min_eq_left h', ← hab]; exact Nat.mul_le_mul_left a h'
      · rw [hs, min_eq_right h', ← hab]; exact Nat.mul_le_mul_right b h'
    have hsle : s ≤ N := by
      by_contra hc
      push_neg at hc
      have h3 : (N + 1) * (N + 1) ≤ s * s := Nat.mul_le_mul hc hc
      nlinarith
    have hsm : s ∣ m := by
      rcases le_total a b with h' | h'
      · rw [hs, min_eq_left h', ← hab]; exact dvd_mul_right a b
      · rw [hs, min_eq_right h', ← hab]; exact dvd_mul_left b a
    have hq : Nat.Prime (Nat.minFac s) := Nat.minFac_prime (by omega)
    have hqm : Nat.minFac s ∣ m := (Nat.minFac_dvd s).trans hsm
    have hqW : Nat.minFac s ∣ Nat.factorial N :=
      (Nat.Prime.dvd_factorial hq).mpr (le_trans (Nat.minFac_le (by omega)) hsle)
    have hqg : Nat.minFac s ∣ Nat.gcd m (Nat.factorial N) := Nat.dvd_gcd hqm hqW
    rw [h] at hqg
    have h1' : Nat.minFac s = 1 := Nat.dvd_one.mp hqg
    have := hq.two_le
    omega

private theorem block_step (N : ℕ) (W : ℕ) (hW : W = Nat.factorial N)
    (a w c K : ℕ) (hN : 2 ≤ N) (ha : N < a) (hb : a + w ≤ N * N)
    (hc : ((List.range w).filter (fun i => decide (Nat.gcd (a + i) W = 1))).length = c)
    (hK : Nat.primeCounting (a - 1) ≤ K) :
    Nat.primeCounting (a + w - 1) ≤ K + c := by
  subst hW
  have hcongr : ∀ i ∈ List.range w,
      decide (Nat.Prime (a + i)) = decide (Nat.gcd (a + i) (Nat.factorial N) = 1) := by
    intro i hi
    rw [List.mem_range] at hi
    have hb' : a + i ≤ N * N := by omega
    have hiff : Nat.Prime (a + i) ↔ Nat.gcd (a + i) (Nat.factorial N) = 1 :=
      prime_iff_gcd_fact N (a + i) (by omega) (by omega) hb'
    simp only [hiff]
  have hcount : Nat.count (fun k => Nat.Prime (a + k)) w = c := by
    show (List.range w).countP (fun k => Nat.Prime (a + k)) = c
    rw [List.countP_eq_length_filter]
    rw [List.filter_congr hcongr]
    exact hc
  have h1 : Nat.count Nat.Prime (a + w) = Nat.count Nat.Prime a + Nat.count (fun k => Nat.Prime (a + k)) w :=
    Nat.count_add (p := Nat.Prime) a w
  have hpc : Nat.primeCounting (a + w - 1) = Nat.count Nat.Prime (a + w) :=
    Nat.primeCounting_sub_one (a + w)
  have hpa : Nat.count Nat.Prime a = Nat.primeCounting (a - 1) :=
    (Nat.primeCounting_sub_one a).symm
  rw [hpc, h1, hpa, hcount]
  exact Nat.add_le_add hK le_rfl

private theorem log_step_lin (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Real.log b ≤ Real.log a + (b - a) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hu : 0 ≤ (b - a) / a := div_nonneg (by linarith) ha.le
  have hpos : 0 < 1 + (b - a) / a := by linarith
  have hlogb : Real.log b = Real.log a + Real.log (1 + (b - a) / a) := by
    have hthis : b = a * (1 + (b - a) / a) := by field_simp; ring
    conv_lhs => rw [hthis]
    rw [Real.log_mul ha.ne' hpos.ne']
  have h4 := Real.log_le_sub_one_of_pos (x := 1 + (b - a) / a) hpos
  linarith

private theorem log_anchor : Real.log (96098 : ℝ) ≤ 11.473124 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsplit : (11.473124 : ℝ) = 11 + 0.473124 := by norm_num
  rw [hsplit, Real.exp_add]
  have hexp11 : Real.exp (11 : ℝ) = Real.exp 1 ^ 11 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he1 : (2.7182818283 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_d9.le
  have hp11 : (2.7182818283 : ℝ) ^ 11 ≤ Real.exp 11 := by
    rw [hexp11]; exact pow_le_pow_left₀ (by norm_num) he1 11
  have hsum : (1.6050002 : ℝ) ≤ ∑ i ∈ Finset.range 10, (0.473124 : ℝ) ^ i / (Nat.factorial i : ℝ) := by
    norm_num [Finset.sum_range_succ]
  have hlexp : (1.6050002 : ℝ) ≤ Real.exp 0.473124 :=
    le_trans hsum (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hprod : (96098 : ℝ) ≤ 2.7182818283 ^ 11 * 1.6050002 := by norm_num
  have h2 : (2.7182818283 : ℝ) ^ 11 * 1.6050002 ≤ Real.exp 11 * Real.exp 0.473124 :=
    mul_le_mul hp11 hlexp (by norm_num) (by positivity)
  linarith

private theorem blk (n A P K : ℕ) (LUB : ℝ) (hn1 : 1 < n) (h1 : A ≤ n) (h2 : n ≤ P)
    (hK : Nat.primeCounting n ≤ K) (hlog : Real.log (P : ℝ) ≤ LUB)
    (hnum : (K : ℝ) * LUB ≤ 1.10555 * A) :
    (Nat.primeCounting n : ℝ) ≤ 1.10555 * n / Real.log n := by
  have hn1' : (1:ℝ) < (n:ℝ) := by exact_mod_cast hn1
  have hn0 : (0:ℝ) < n := by linarith
  have hlogpos : 0 < Real.log (n : ℝ) := Real.log_pos hn1'
  have hlogn : Real.log (n : ℝ) ≤ LUB :=
    le_trans (Real.log_le_log hn0 (by exact_mod_cast h2)) hlog
  have hK' : (Nat.primeCounting n : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h3 : (Nat.primeCounting n : ℝ) * Real.log n ≤ (K : ℝ) * LUB :=
    mul_le_mul hK' hlogn (Real.log_nonneg hn1'.le) (by positivity)
  have h4 : (1.10555 : ℝ) * (A : ℝ) ≤ 1.10555 * n := by
    have : (A : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith
  rw [le_div_iff₀ hlogpos]
  linarith


private theorem Lg_0 : Real.log (96098 : ℝ) ≤ 11.473124 := log_anchor

private theorem Lg_1 : Real.log (96109 : ℝ) ≤ 11.473238467 := by
  have h := log_step_lin (a := (96098 : ℝ)) (b := (96109 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_0]

private theorem Lg_2 : Real.log (96136 : ℝ) ≤ 11.473519399 := by
  have h := log_step_lin (a := (96109 : ℝ)) (b := (96136 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_1]

private theorem Lg_3 : Real.log (96166 : ℝ) ≤ 11.473831457 := by
  have h := log_step_lin (a := (96136 : ℝ)) (b := (96166 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_2]

private theorem Lg_4 : Real.log (96180 : ℝ) ≤ 11.473977039 := by
  have h := log_step_lin (a := (96166 : ℝ)) (b := (96180 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_3]

private theorem Lg_5 : Real.log (96210 : ℝ) ≤ 11.474288955 := by
  have h := log_step_lin (a := (96180 : ℝ)) (b := (96210 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_4]

private theorem Lg_6 : Real.log (96222 : ℝ) ≤ 11.474413683 := by
  have h := log_step_lin (a := (96210 : ℝ)) (b := (96222 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_5]

private theorem Lg_7 : Real.log (96232 : ℝ) ≤ 11.47451761 := by
  have h := log_step_lin (a := (96222 : ℝ)) (b := (96232 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_6]

private theorem Lg_8 : Real.log (96258 : ℝ) ≤ 11.474787791 := by
  have h := log_step_lin (a := (96232 : ℝ)) (b := (96258 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_7]

private theorem Lg_9 : Real.log (96278 : ℝ) ≤ 11.474995566 := by
  have h := log_step_lin (a := (96258 : ℝ)) (b := (96278 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_8]

private theorem Lg_10 : Real.log (96288 : ℝ) ≤ 11.475099432 := by
  have h := log_step_lin (a := (96278 : ℝ)) (b := (96288 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_9]

private theorem Lg_11 : Real.log (96292 : ℝ) ≤ 11.475140975 := by
  have h := log_step_lin (a := (96288 : ℝ)) (b := (96292 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_10]

private theorem Lg_12 : Real.log (96311 : ℝ) ≤ 11.475338292 := by
  have h := log_step_lin (a := (96292 : ℝ)) (b := (96311 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_11]

private theorem Lg_13 : Real.log (96328 : ℝ) ≤ 11.475514804 := by
  have h := log_step_lin (a := (96311 : ℝ)) (b := (96328 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_12]

private theorem Lg_14 : Real.log (96336 : ℝ) ≤ 11.475597854 := by
  have h := log_step_lin (a := (96328 : ℝ)) (b := (96336 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_13]

private theorem Lg_15 : Real.log (96339 : ℝ) ≤ 11.475628996 := by
  have h := log_step_lin (a := (96336 : ℝ)) (b := (96339 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_14]

private theorem Lg_16 : Real.log (96352 : ℝ) ≤ 11.475763937 := by
  have h := log_step_lin (a := (96339 : ℝ)) (b := (96352 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_15]

private theorem Lg_17 : Real.log (96376 : ℝ) ≤ 11.476013024 := by
  have h := log_step_lin (a := (96352 : ℝ)) (b := (96376 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_16]

private theorem Lg_18 : Real.log (96418 : ℝ) ≤ 11.476448818 := by
  have h := log_step_lin (a := (96376 : ℝ)) (b := (96418 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_17]

private theorem Lg_19 : Real.log (96450 : ℝ) ≤ 11.476780707 := by
  have h := log_step_lin (a := (96418 : ℝ)) (b := (96450 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_18]

private theorem Lg_20 : Real.log (96468 : ℝ) ≤ 11.476967333 := by
  have h := log_step_lin (a := (96450 : ℝ)) (b := (96468 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_19]

private theorem Lg_21 : Real.log (96486 : ℝ) ≤ 11.477153924 := by
  have h := log_step_lin (a := (96468 : ℝ)) (b := (96486 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_20]

private theorem Lg_22 : Real.log (96496 : ℝ) ≤ 11.477257566 := by
  have h := log_step_lin (a := (96486 : ℝ)) (b := (96496 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_21]

private theorem Lg_23 : Real.log (96507 : ℝ) ≤ 11.477371561 := by
  have h := log_step_lin (a := (96496 : ℝ)) (b := (96507 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_22]

private theorem Lg_24 : Real.log (96516 : ℝ) ≤ 11.477464819 := by
  have h := log_step_lin (a := (96507 : ℝ)) (b := (96516 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_23]

private theorem Lg_25 : Real.log (96526 : ℝ) ≤ 11.477568429 := by
  have h := log_step_lin (a := (96516 : ℝ)) (b := (96526 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_24]

private theorem Lg_26 : Real.log (96552 : ℝ) ≤ 11.477837787 := by
  have h := log_step_lin (a := (96526 : ℝ)) (b := (96552 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_25]

private theorem Lg_27 : Real.log (96580 : ℝ) ≤ 11.478127787 := by
  have h := log_step_lin (a := (96552 : ℝ)) (b := (96580 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_26]

private theorem Lg_28 : Real.log (96600 : ℝ) ≤ 11.47833487 := by
  have h := log_step_lin (a := (96580 : ℝ)) (b := (96600 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_27]

private theorem Lg_29 : Real.log (96642 : ℝ) ≤ 11.478769653 := by
  have h := log_step_lin (a := (96600 : ℝ)) (b := (96642 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_28]

private theorem Lg_30 : Real.log (96696 : ℝ) ≤ 11.479328417 := by
  have h := log_step_lin (a := (96642 : ℝ)) (b := (96696 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_29]

private theorem Lg_31 : Real.log (96748 : ℝ) ≤ 11.479866185 := by
  have h := log_step_lin (a := (96696 : ℝ)) (b := (96748 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_30]

private theorem Lg_32 : Real.log (96778 : ℝ) ≤ 11.480176269 := by
  have h := log_step_lin (a := (96748 : ℝ)) (b := (96778 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_31]

private theorem Lg_33 : Real.log (96798 : ℝ) ≤ 11.480382928 := by
  have h := log_step_lin (a := (96778 : ℝ)) (b := (96798 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_32]

private theorem Lg_34 : Real.log (96822 : ℝ) ≤ 11.480630868 := by
  have h := log_step_lin (a := (96798 : ℝ)) (b := (96822 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_33]

private theorem Lg_35 : Real.log (96846 : ℝ) ≤ 11.480878746 := by
  have h := log_step_lin (a := (96822 : ℝ)) (b := (96846 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_34]

private theorem Lg_36 : Real.log (96856 : ℝ) ≤ 11.480982003 := by
  have h := log_step_lin (a := (96846 : ℝ)) (b := (96856 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_35]

private theorem Lg_37 : Real.log (96892 : ℝ) ≤ 11.481353689 := by
  have h := log_step_lin (a := (96856 : ℝ)) (b := (96892 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_36]

private theorem Lg_38 : Real.log (96930 : ℝ) ≤ 11.481745879 := by
  have h := log_step_lin (a := (96892 : ℝ)) (b := (96930 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_37]

private theorem Lg_39 : Real.log (96972 : ℝ) ≤ 11.482179182 := by
  have h := log_step_lin (a := (96930 : ℝ)) (b := (96972 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_38]

private theorem Lg_40 : Real.log (97000 : ℝ) ≤ 11.482467926 := by
  have h := log_step_lin (a := (96972 : ℝ)) (b := (97000 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_39]

private theorem Lg_41 : Real.log (97020 : ℝ) ≤ 11.482674112 := by
  have h := log_step_lin (a := (97000 : ℝ)) (b := (97020 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_40]

private theorem Lg_42 : Real.log (97039 : ℝ) ≤ 11.482869948 := by
  have h := log_step_lin (a := (97020 : ℝ)) (b := (97039 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_41]

private theorem Lg_43 : Real.log (97080 : ℝ) ≤ 11.483292459 := by
  have h := log_step_lin (a := (97039 : ℝ)) (b := (97080 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_42]

private theorem Lg_44 : Real.log (97132 : ℝ) ≤ 11.4838281 := by
  have h := log_step_lin (a := (97080 : ℝ)) (b := (97132 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_43]

private theorem Lg_45 : Real.log (97170 : ℝ) ≤ 11.484219321 := by
  have h := log_step_lin (a := (97132 : ℝ)) (b := (97170 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_44]

private theorem Lg_46 : Real.log (97212 : ℝ) ≤ 11.484651554 := by
  have h := log_step_lin (a := (97170 : ℝ)) (b := (97212 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_45]

private theorem Lg_47 : Real.log (97282 : ℝ) ≤ 11.48537163 := by
  have h := log_step_lin (a := (97212 : ℝ)) (b := (97282 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_46]

private theorem Lg_48 : Real.log (97372 : ℝ) ≤ 11.486296776 := by
  have h := log_step_lin (a := (97282 : ℝ)) (b := (97372 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_47]

private theorem Lg_49 : Real.log (97452 : ℝ) ≤ 11.487118368 := by
  have h := log_step_lin (a := (97372 : ℝ)) (b := (97452 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_48]

private theorem Lg_50 : Real.log (97546 : ℝ) ≤ 11.488082946 := by
  have h := log_step_lin (a := (97452 : ℝ)) (b := (97546 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_49]

private theorem Lg_51 : Real.log (97606 : ℝ) ≤ 11.488698041 := by
  have h := log_step_lin (a := (97546 : ℝ)) (b := (97606 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_50]

private theorem Lg_52 : Real.log (97684 : ℝ) ≤ 11.489497173 := by
  have h := log_step_lin (a := (97606 : ℝ)) (b := (97684 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_51]

private theorem Lg_53 : Real.log (97788 : ℝ) ≤ 11.490561831 := by
  have h := log_step_lin (a := (97684 : ℝ)) (b := (97788 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_52]

private theorem Lg_54 : Real.log (97870 : ℝ) ≤ 11.49140038 := by
  have h := log_step_lin (a := (97788 : ℝ)) (b := (97870 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_53]

private theorem Lg_55 : Real.log (97966 : ℝ) ≤ 11.492381274 := by
  have h := log_step_lin (a := (97870 : ℝ)) (b := (97966 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_54]

private theorem Lg_56 : Real.log (98056 : ℝ) ≤ 11.493299961 := by
  have h := log_step_lin (a := (97966 : ℝ)) (b := (98056 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_55]

private theorem Lg_57 : Real.log (98206 : ℝ) ≤ 11.4948297 := by
  have h := log_step_lin (a := (98056 : ℝ)) (b := (98206 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_56]

private theorem Lg_58 : Real.log (98367 : ℝ) ≤ 11.496469112 := by
  have h := log_step_lin (a := (98206 : ℝ)) (b := (98367 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_57]

private theorem Lg_59 : Real.log (98490 : ℝ) ≤ 11.497719532 := by
  have h := log_step_lin (a := (98367 : ℝ)) (b := (98490 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_58]

private theorem Lg_60 : Real.log (98638 : ℝ) ≤ 11.499222223 := by
  have h := log_step_lin (a := (98490 : ℝ)) (b := (98638 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_59]

private theorem Lg_61 : Real.log (98791 : ℝ) ≤ 11.50077335 := by
  have h := log_step_lin (a := (98638 : ℝ)) (b := (98791 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_60]

private theorem Lg_62 : Real.log (98910 : ℝ) ≤ 11.501977914 := by
  have h := log_step_lin (a := (98791 : ℝ)) (b := (98910 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_61]

private theorem Lg_63 : Real.log (99016 : ℝ) ≤ 11.503049596 := by
  have h := log_step_lin (a := (98910 : ℝ)) (b := (99016 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_62]

private theorem Lg_64 : Real.log (99118 : ℝ) ≤ 11.504079733 := by
  have h := log_step_lin (a := (99016 : ℝ)) (b := (99118 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_63]

private theorem Lg_65 : Real.log (99222 : ℝ) ≤ 11.505128988 := by
  have h := log_step_lin (a := (99118 : ℝ)) (b := (99222 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_64]

private theorem Lg_66 : Real.log (99346 : ℝ) ≤ 11.506378711 := by
  have h := log_step_lin (a := (99222 : ℝ)) (b := (99346 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_65]

private theorem Lg_67 : Real.log (99468 : ℝ) ≤ 11.507606743 := by
  have h := log_step_lin (a := (99346 : ℝ)) (b := (99468 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_66]

private theorem Lg_68 : Real.log (99580 : ℝ) ≤ 11.508732734 := by
  have h := log_step_lin (a := (99468 : ℝ)) (b := (99580 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_67]

private theorem Lg_69 : Real.log (99706 : ℝ) ≤ 11.509998049 := by
  have h := log_step_lin (a := (99580 : ℝ)) (b := (99706 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_68]

private theorem Lg_70 : Real.log (99822 : ℝ) ≤ 11.51116147 := by
  have h := log_step_lin (a := (99706 : ℝ)) (b := (99822 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_69]

private theorem Lg_71 : Real.log (99922 : ℝ) ≤ 11.512163254 := by
  have h := log_step_lin (a := (99822 : ℝ)) (b := (99922 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_70]

private theorem Lg_72 : Real.log (100042 : ℝ) ≤ 11.513364191 := by
  have h := log_step_lin (a := (99922 : ℝ)) (b := (100042 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_71]

private theorem Lg_73 : Real.log (100188 : ℝ) ≤ 11.514823579 := by
  have h := log_step_lin (a := (100042 : ℝ)) (b := (100188 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_72]

private theorem Lg_74 : Real.log (100342 : ℝ) ≤ 11.51636069 := by
  have h := log_step_lin (a := (100188 : ℝ)) (b := (100342 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_73]

private theorem Lg_75 : Real.log (100492 : ℝ) ≤ 11.517855578 := by
  have h := log_step_lin (a := (100342 : ℝ)) (b := (100492 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_74]

private theorem Lg_76 : Real.log (100620 : ℝ) ≤ 11.519129312 := by
  have h := log_step_lin (a := (100492 : ℝ)) (b := (100620 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_75]

private theorem Lg_77 : Real.log (100786 : ℝ) ≤ 11.520779084 := by
  have h := log_step_lin (a := (100620 : ℝ)) (b := (100786 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_76]

private theorem Lg_78 : Real.log (100980 : ℝ) ≤ 11.522703955 := by
  have h := log_step_lin (a := (100786 : ℝ)) (b := (100980 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_77]

private theorem Lg_79 : Real.log (101158 : ℝ) ≤ 11.524466681 := by
  have h := log_step_lin (a := (100980 : ℝ)) (b := (101158 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_78]

private theorem Lg_80 : Real.log (101322 : ℝ) ≤ 11.526087908 := by
  have h := log_step_lin (a := (101158 : ℝ)) (b := (101322 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_79]

private theorem Lg_81 : Real.log (101482 : ℝ) ≤ 11.527667032 := by
  have h := log_step_lin (a := (101322 : ℝ)) (b := (101482 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_80]

private theorem Lg_82 : Real.log (101610 : ℝ) ≤ 11.52892834 := by
  have h := log_step_lin (a := (101482 : ℝ)) (b := (101610 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_81]

private theorem Lg_83 : Real.log (101740 : ℝ) ≤ 11.530207742 := by
  have h := log_step_lin (a := (101610 : ℝ)) (b := (101740 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_82]

private theorem Lg_84 : Real.log (101872 : ℝ) ≤ 11.531505167 := by
  have h := log_step_lin (a := (101740 : ℝ)) (b := (101872 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_83]

private theorem Lg_85 : Real.log (101998 : ℝ) ≤ 11.532742014 := by
  have h := log_step_lin (a := (101872 : ℝ)) (b := (101998 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_84]

private theorem Lg_86 : Real.log (102095 : ℝ) ≤ 11.533693014 := by
  have h := log_step_lin (a := (101998 : ℝ)) (b := (102095 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_85]

private theorem Lg_87 : Real.log (102190 : ℝ) ≤ 11.53462352 := by
  have h := log_step_lin (a := (102095 : ℝ)) (b := (102190 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_86]

private theorem Lg_88 : Real.log (102252 : ℝ) ≤ 11.535230233 := by
  have h := log_step_lin (a := (102190 : ℝ)) (b := (102252 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_87]

private theorem Lg_89 : Real.log (102316 : ℝ) ≤ 11.535856138 := by
  have h := log_step_lin (a := (102252 : ℝ)) (b := (102316 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_88]

private theorem Lg_90 : Real.log (102396 : ℝ) ≤ 11.53663803 := by
  have h := log_step_lin (a := (102316 : ℝ)) (b := (102396 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_89]

private theorem Lg_91 : Real.log (102480 : ℝ) ≤ 11.537458375 := by
  have h := log_step_lin (a := (102396 : ℝ)) (b := (102480 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_90]

private theorem Lg_92 : Real.log (102550 : ℝ) ≤ 11.538141436 := by
  have h := log_step_lin (a := (102480 : ℝ)) (b := (102550 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_91]

private theorem Lg_93 : Real.log (102610 : ℝ) ≤ 11.538726517 := by
  have h := log_step_lin (a := (102550 : ℝ)) (b := (102610 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_92]

private theorem Lg_94 : Real.log (102672 : ℝ) ≤ 11.539330747 := by
  have h := log_step_lin (a := (102610 : ℝ)) (b := (102672 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_93]

private theorem Lg_95 : Real.log (102768 : ℝ) ≤ 11.540265764 := by
  have h := log_step_lin (a := (102672 : ℝ)) (b := (102768 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_94]

private theorem Lg_96 : Real.log (102876 : ℝ) ≤ 11.541316675 := by
  have h := log_step_lin (a := (102768 : ℝ)) (b := (102876 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_95]

private theorem Lg_97 : Real.log (103000 : ℝ) ≤ 11.54252201 := by
  have h := log_step_lin (a := (102876 : ℝ)) (b := (103000 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_96]

private theorem Lg_98 : Real.log (103122 : ℝ) ≤ 11.543706477 := by
  have h := log_step_lin (a := (103000 : ℝ)) (b := (103122 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_97]

private theorem Lg_99 : Real.log (103306 : ℝ) ≤ 11.545490772 := by
  have h := log_step_lin (a := (103122 : ℝ)) (b := (103306 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_98]

private theorem Lg_100 : Real.log (103510 : ℝ) ≤ 11.547465488 := by
  have h := log_step_lin (a := (103306 : ℝ)) (b := (103510 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_99]

private theorem Lg_101 : Real.log (103698 : ℝ) ≤ 11.549281738 := by
  have h := log_step_lin (a := (103510 : ℝ)) (b := (103698 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_100]

private theorem Lg_102 : Real.log (103950 : ℝ) ≤ 11.551711872 := by
  have h := log_step_lin (a := (103698 : ℝ)) (b := (103950 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_101]

private theorem Lg_103 : Real.log (104146 : ℝ) ≤ 11.553597394 := by
  have h := log_step_lin (a := (103950 : ℝ)) (b := (104146 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_102]

private theorem Lg_104 : Real.log (104346 : ℝ) ≤ 11.555517776 := by
  have h := log_step_lin (a := (104146 : ℝ)) (b := (104346 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_103]

private theorem Lg_105 : Real.log (104550 : ℝ) ≤ 11.557472811 := by
  have h := log_step_lin (a := (104346 : ℝ)) (b := (104550 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_104]

private theorem Lg_106 : Real.log (104728 : ℝ) ≤ 11.559175346 := by
  have h := log_step_lin (a := (104550 : ℝ)) (b := (104728 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_105]

private theorem Lg_107 : Real.log (104910 : ℝ) ≤ 11.560913182 := by
  have h := log_step_lin (a := (104728 : ℝ)) (b := (104910 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_106]

private theorem Lg_108 : Real.log (105106 : ℝ) ≤ 11.562781451 := by
  have h := log_step_lin (a := (104910 : ℝ)) (b := (105106 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_107]

private theorem Lg_109 : Real.log (105330 : ℝ) ≤ 11.564912633 := by
  have h := log_step_lin (a := (105106 : ℝ)) (b := (105330 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_108]

private theorem Lg_110 : Real.log (105526 : ℝ) ≤ 11.566773452 := by
  have h := log_step_lin (a := (105330 : ℝ)) (b := (105526 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_109]

private theorem Lg_111 : Real.log (105726 : ℝ) ≤ 11.56866872 := by
  have h := log_step_lin (a := (105526 : ℝ)) (b := (105726 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_110]

private theorem Lg_112 : Real.log (105966 : ℝ) ≤ 11.570938739 := by
  have h := log_step_lin (a := (105726 : ℝ)) (b := (105966 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_111]

private theorem Lg_113 : Real.log (106216 : ℝ) ≤ 11.573297987 := by
  have h := log_step_lin (a := (105966 : ℝ)) (b := (106216 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_112]

private theorem Lg_114 : Real.log (106416 : ℝ) ≤ 11.575180943 := by
  have h := log_step_lin (a := (106216 : ℝ)) (b := (106416 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_113]

private theorem Lg_115 : Real.log (106649 : ℝ) ≤ 11.577370464 := by
  have h := log_step_lin (a := (106416 : ℝ)) (b := (106649 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_114]

private theorem Lg_116 : Real.log (106852 : ℝ) ≤ 11.579273905 := by
  have h := log_step_lin (a := (106649 : ℝ)) (b := (106852 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_115]

private theorem Lg_117 : Real.log (107052 : ℝ) ≤ 11.581145653 := by
  have h := log_step_lin (a := (106852 : ℝ)) (b := (107052 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_116]

private theorem Lg_118 : Real.log (107242 : ℝ) ≤ 11.582920492 := by
  have h := log_step_lin (a := (107052 : ℝ)) (b := (107242 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_117]

private theorem Lg_119 : Real.log (107481 : ℝ) ≤ 11.585149097 := by
  have h := log_step_lin (a := (107242 : ℝ)) (b := (107481 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_118]

private theorem Lg_120 : Real.log (107772 : ℝ) ≤ 11.587856553 := by
  have h := log_step_lin (a := (107481 : ℝ)) (b := (107772 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_119]

private theorem Lg_121 : Real.log (108040 : ℝ) ≤ 11.590343285 := by
  have h := log_step_lin (a := (107772 : ℝ)) (b := (108040 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_120]

private theorem Lg_122 : Real.log (108292 : ℝ) ≤ 11.592675755 := by
  have h := log_step_lin (a := (108040 : ℝ)) (b := (108292 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_121]

private theorem Lg_123 : Real.log (108556 : ℝ) ≤ 11.595113609 := by
  have h := log_step_lin (a := (108292 : ℝ)) (b := (108556 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_122]

private theorem Lg_124 : Real.log (108868 : ℝ) ≤ 11.597987702 := by
  have h := log_step_lin (a := (108556 : ℝ)) (b := (108868 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_123]

private theorem Lg_125 : Real.log (109132 : ℝ) ≤ 11.600412657 := by
  have h := log_step_lin (a := (108868 : ℝ)) (b := (109132 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_124]

private theorem Lg_126 : Real.log (109386 : ℝ) ≤ 11.602740114 := by
  have h := log_step_lin (a := (109132 : ℝ)) (b := (109386 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_125]

private theorem Lg_127 : Real.log (109608 : ℝ) ≤ 11.604769625 := by
  have h := log_step_lin (a := (109386 : ℝ)) (b := (109608 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_126]

private theorem Lg_128 : Real.log (109848 : ℝ) ≤ 11.606959247 := by
  have h := log_step_lin (a := (109608 : ℝ)) (b := (109848 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_127]

private theorem Lg_129 : Real.log (110091 : ℝ) ≤ 11.609171395 := by
  have h := log_step_lin (a := (109848 : ℝ)) (b := (110091 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_128]

private theorem Lg_130 : Real.log (110436 : ℝ) ≤ 11.612305167 := by
  have h := log_step_lin (a := (110091 : ℝ)) (b := (110436 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_129]

private theorem Lg_131 : Real.log (110748 : ℝ) ≤ 11.615130333 := by
  have h := log_step_lin (a := (110436 : ℝ)) (b := (110748 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_130]

private theorem Lg_132 : Real.log (111042 : ℝ) ≤ 11.617785009 := by
  have h := log_step_lin (a := (110748 : ℝ)) (b := (111042 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_131]

private theorem Lg_133 : Real.log (111346 : ℝ) ≤ 11.620522712 := by
  have h := log_step_lin (a := (111042 : ℝ)) (b := (111346 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_132]

private theorem Lg_134 : Real.log (111666 : ℝ) ≤ 11.623396637 := by
  have h := log_step_lin (a := (111346 : ℝ)) (b := (111666 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_133]

private theorem Lg_135 : Real.log (111976 : ℝ) ≤ 11.626172773 := by
  have h := log_step_lin (a := (111666 : ℝ)) (b := (111976 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_134]

private theorem Lg_136 : Real.log (112278 : ℝ) ≤ 11.62886978 := by
  have h := log_step_lin (a := (111976 : ℝ)) (b := (112278 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_135]

private theorem Lg_137 : Real.log (112600 : ℝ) ≤ 11.631737662 := by
  have h := log_step_lin (a := (112278 : ℝ)) (b := (112600 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_136]

private theorem Lg_138 : Real.log (112978 : ℝ) ≤ 11.635094678 := by
  have h := log_step_lin (a := (112600 : ℝ)) (b := (112978 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_137]

private theorem Lg_139 : Real.log (113235 : ℝ) ≤ 11.637369458 := by
  have h := log_step_lin (a := (112978 : ℝ)) (b := (113235 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_138]

private theorem Lg_140 : Real.log (113556 : ℝ) ≤ 11.640204271 := by
  have h := log_step_lin (a := (113235 : ℝ)) (b := (113556 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_139]

private theorem Lg_141 : Real.log (113932 : ℝ) ≤ 11.643515413 := by
  have h := log_step_lin (a := (113556 : ℝ)) (b := (113932 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_140]

private theorem Lg_142 : Real.log (114290 : ℝ) ≤ 11.646657639 := by
  have h := log_step_lin (a := (113932 : ℝ)) (b := (114290 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_141]

private theorem Lg_143 : Real.log (114678 : ℝ) ≤ 11.650052512 := by
  have h := log_step_lin (a := (114290 : ℝ)) (b := (114678 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_142]

private theorem Lg_144 : Real.log (115098 : ℝ) ≤ 11.653714941 := by
  have h := log_step_lin (a := (114678 : ℝ)) (b := (115098 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_143]

private theorem Lg_145 : Real.log (115546 : ℝ) ≤ 11.657607277 := by
  have h := log_step_lin (a := (115098 : ℝ)) (b := (115546 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_144]

private theorem Lg_146 : Real.log (115890 : ℝ) ≤ 11.660584447 := by
  have h := log_step_lin (a := (115546 : ℝ)) (b := (115890 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_145]

private theorem Lg_147 : Real.log (116268 : ℝ) ≤ 11.663846161 := by
  have h := log_step_lin (a := (115890 : ℝ)) (b := (116268 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_146]

private theorem Lg_148 : Real.log (116688 : ℝ) ≤ 11.667458505 := by
  have h := log_step_lin (a := (116268 : ℝ)) (b := (116688 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_147]

private theorem Lg_149 : Real.log (117108 : ℝ) ≤ 11.671057847 := by
  have h := log_step_lin (a := (116688 : ℝ)) (b := (117108 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_148]

private theorem Lg_150 : Real.log (117528 : ℝ) ≤ 11.674644281 := by
  have h := log_step_lin (a := (117108 : ℝ)) (b := (117528 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_149]

private theorem Lg_151 : Real.log (117910 : ℝ) ≤ 11.677894571 := by
  have h := log_step_lin (a := (117528 : ℝ)) (b := (117910 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_150]

private theorem Lg_152 : Real.log (118342 : ℝ) ≤ 11.681558383 := by
  have h := log_step_lin (a := (117910 : ℝ)) (b := (118342 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_151]

private theorem Lg_153 : Real.log (118786 : ℝ) ≤ 11.685310221 := by
  have h := log_step_lin (a := (118342 : ℝ)) (b := (118786 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_152]

private theorem Lg_154 : Real.log (119232 : ℝ) ≤ 11.689064873 := by
  have h := log_step_lin (a := (118786 : ℝ)) (b := (119232 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_153]

private theorem Lg_155 : Real.log (119700 : ℝ) ≤ 11.692989994 := by
  have h := log_step_lin (a := (119232 : ℝ)) (b := (119700 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_154]

private theorem Lg_156 : Real.log (120156 : ℝ) ≤ 11.696799518 := by
  have h := log_step_lin (a := (119700 : ℝ)) (b := (120156 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_155]

private theorem Lg_157 : Real.log (120646 : ℝ) ≤ 11.70087755 := by
  have h := log_step_lin (a := (120156 : ℝ)) (b := (120646 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_156]

private theorem Lg_158 : Real.log (121060 : ℝ) ≤ 11.704309077 := by
  have h := log_step_lin (a := (120646 : ℝ)) (b := (121060 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_157]

private theorem Lg_159 : Real.log (121468 : ℝ) ≤ 11.707679307 := by
  have h := log_step_lin (a := (121060 : ℝ)) (b := (121468 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_158]

private theorem Lg_160 : Real.log (121920 : ℝ) ≤ 11.711400452 := by
  have h := log_step_lin (a := (121468 : ℝ)) (b := (121920 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_159]

private theorem Lg_161 : Real.log (122322 : ℝ) ≤ 11.714697697 := by
  have h := log_step_lin (a := (121920 : ℝ)) (b := (122322 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_160]

private theorem Lg_162 : Real.log (122740 : ℝ) ≤ 11.718114908 := by
  have h := log_step_lin (a := (122322 : ℝ)) (b := (122740 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_161]

private theorem Lg_163 : Real.log (123168 : ℝ) ≤ 11.721601954 := by
  have h := log_step_lin (a := (122740 : ℝ)) (b := (123168 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_162]

private theorem Lg_164 : Real.log (123582 : ℝ) ≤ 11.724963217 := by
  have h := log_step_lin (a := (123168 : ℝ)) (b := (123582 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_163]

private theorem Lg_165 : Real.log (123988 : ℝ) ≤ 11.728248486 := by
  have h := log_step_lin (a := (123582 : ℝ)) (b := (123988 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_164]

private theorem Lg_166 : Real.log (124426 : ℝ) ≤ 11.731781086 := by
  have h := log_step_lin (a := (123988 : ℝ)) (b := (124426 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_165]

private theorem Lg_167 : Real.log (124822 : ℝ) ≤ 11.734963701 := by
  have h := log_step_lin (a := (124426 : ℝ)) (b := (124822 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_166]

private theorem Lg_168 : Real.log (125260 : ℝ) ≤ 11.738472698 := by
  have h := log_step_lin (a := (124822 : ℝ)) (b := (125260 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_167]

private theorem Lg_169 : Real.log (125692 : ℝ) ≤ 11.741921525 := by
  have h := log_step_lin (a := (125260 : ℝ)) (b := (125692 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_168]

private theorem Lg_170 : Real.log (126126 : ℝ) ≤ 11.74537441 := by
  have h := log_step_lin (a := (125692 : ℝ)) (b := (126126 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_169]

private theorem Lg_171 : Real.log (126550 : ℝ) ≤ 11.748736128 := by
  have h := log_step_lin (a := (126126 : ℝ)) (b := (126550 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_170]

private theorem Lg_172 : Real.log (127050 : ℝ) ≤ 11.752687136 := by
  have h := log_step_lin (a := (126550 : ℝ)) (b := (127050 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_171]

private theorem Lg_173 : Real.log (127596 : ℝ) ≤ 11.756984657 := by
  have h := log_step_lin (a := (127050 : ℝ)) (b := (127596 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_172]

private theorem Lg_174 : Real.log (128118 : ℝ) ≤ 11.761075695 := by
  have h := log_step_lin (a := (127596 : ℝ)) (b := (128118 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_173]

private theorem Lg_175 : Real.log (128598 : ℝ) ≤ 11.764822242 := by
  have h := log_step_lin (a := (128118 : ℝ)) (b := (128598 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_174]

private theorem Lg_176 : Real.log (129048 : ℝ) ≤ 11.768321519 := by
  have h := log_step_lin (a := (128598 : ℝ)) (b := (129048 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_175]

private theorem Lg_177 : Real.log (129498 : ℝ) ≤ 11.771808594 := by
  have h := log_step_lin (a := (129048 : ℝ)) (b := (129498 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_176]

private theorem Lg_178 : Real.log (129970 : ℝ) ≤ 11.775453438 := by
  have h := log_step_lin (a := (129498 : ℝ)) (b := (129970 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_177]

private theorem Lg_179 : Real.log (130438 : ℝ) ≤ 11.779054269 := by
  have h := log_step_lin (a := (129970 : ℝ)) (b := (130438 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_178]

private theorem Lg_180 : Real.log (130926 : ℝ) ≤ 11.782795511 := by
  have h := log_step_lin (a := (130438 : ℝ)) (b := (130926 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_179]

private theorem Lg_181 : Real.log (131448 : ℝ) ≤ 11.786782497 := by
  have h := log_step_lin (a := (130926 : ℝ)) (b := (131448 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_180]

private theorem Lg_182 : Real.log (131958 : ℝ) ≤ 11.790662359 := by
  have h := log_step_lin (a := (131448 : ℝ)) (b := (131958 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_181]

private theorem Lg_183 : Real.log (132522 : ℝ) ≤ 11.794936447 := by
  have h := log_step_lin (a := (131958 : ℝ)) (b := (132522 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_182]

private theorem Lg_184 : Real.log (133050 : ℝ) ≤ 11.798920692 := by
  have h := log_step_lin (a := (132522 : ℝ)) (b := (133050 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_183]

private theorem Lg_185 : Real.log (133570 : ℝ) ≤ 11.802828998 := by
  have h := log_step_lin (a := (133050 : ℝ)) (b := (133570 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_184]

private theorem Lg_186 : Real.log (134128 : ℝ) ≤ 11.807006583 := by
  have h := log_step_lin (a := (133570 : ℝ)) (b := (134128 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_185]

private theorem Lg_187 : Real.log (134706 : ℝ) ≤ 11.8113159 := by
  have h := log_step_lin (a := (134128 : ℝ)) (b := (134706 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_186]

private theorem Lg_188 : Real.log (135318 : ℝ) ≤ 11.815859128 := by
  have h := log_step_lin (a := (134706 : ℝ)) (b := (135318 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_187]

private theorem Lg_189 : Real.log (135886 : ℝ) ≤ 11.820056648 := by
  have h := log_step_lin (a := (135318 : ℝ)) (b := (135886 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_188]

private theorem Lg_190 : Real.log (136420 : ℝ) ≤ 11.823986413 := by
  have h := log_step_lin (a := (135886 : ℝ)) (b := (136420 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_189]

private theorem Lg_191 : Real.log (136942 : ℝ) ≤ 11.827812832 := by
  have h := log_step_lin (a := (136420 : ℝ)) (b := (136942 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_190]

private theorem Lg_192 : Real.log (137442 : ℝ) ≤ 11.831464013 := by
  have h := log_step_lin (a := (136942 : ℝ)) (b := (137442 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_191]

private theorem Lg_193 : Real.log (137982 : ℝ) ≤ 11.835392944 := by
  have h := log_step_lin (a := (137442 : ℝ)) (b := (137982 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_192]

private theorem Lg_194 : Real.log (138496 : ℝ) ≤ 11.839118068 := by
  have h := log_step_lin (a := (137982 : ℝ)) (b := (138496 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_193]

private theorem Lg_195 : Real.log (139066 : ℝ) ≤ 11.843233711 := by
  have h := log_step_lin (a := (138496 : ℝ)) (b := (139066 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_194]

private theorem Lg_196 : Real.log (139626 : ℝ) ≤ 11.847260576 := by
  have h := log_step_lin (a := (139066 : ℝ)) (b := (139626 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_195]

private theorem Lg_197 : Real.log (140206 : ℝ) ≤ 11.851414531 := by
  have h := log_step_lin (a := (139626 : ℝ)) (b := (140206 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_196]

private theorem Lg_198 : Real.log (140740 : ℝ) ≤ 11.855223213 := by
  have h := log_step_lin (a := (140206 : ℝ)) (b := (140740 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_197]

private theorem Lg_199 : Real.log (141276 : ℝ) ≤ 11.859031655 := by
  have h := log_step_lin (a := (140740 : ℝ)) (b := (141276 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_198]

private theorem Lg_200 : Real.log (141792 : ℝ) ≤ 11.862684081 := by
  have h := log_step_lin (a := (141276 : ℝ)) (b := (141792 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_199]

private theorem Lg_201 : Real.log (142318 : ℝ) ≤ 11.866393741 := by
  have h := log_step_lin (a := (141792 : ℝ)) (b := (142318 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_200]

private theorem Lg_202 : Real.log (142873 : ℝ) ≤ 11.870293459 := by
  have h := log_step_lin (a := (142318 : ℝ)) (b := (142873 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_201]

private theorem Lg_203 : Real.log (143508 : ℝ) ≤ 11.874737966 := by
  have h := log_step_lin (a := (142873 : ℝ)) (b := (143508 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_202]

private theorem Lg_204 : Real.log (144172 : ℝ) ≤ 11.879364886 := by
  have h := log_step_lin (a := (143508 : ℝ)) (b := (144172 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_203]

private theorem Lg_205 : Real.log (144882 : ℝ) ≤ 11.88428956 := by
  have h := log_step_lin (a := (144172 : ℝ)) (b := (144882 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_204]

private theorem Lg_206 : Real.log (145600 : ℝ) ≤ 11.889245318 := by
  have h := log_step_lin (a := (144882 : ℝ)) (b := (145600 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_205]

private theorem Lg_207 : Real.log (146298 : ℝ) ≤ 11.894039275 := by
  have h := log_step_lin (a := (145600 : ℝ)) (b := (146298 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_206]

private theorem Lg_208 : Real.log (147028 : ℝ) ≤ 11.899029091 := by
  have h := log_step_lin (a := (146298 : ℝ)) (b := (147028 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_207]

private theorem Lg_209 : Real.log (147742 : ℝ) ≤ 11.903885309 := by
  have h := log_step_lin (a := (147028 : ℝ)) (b := (147742 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_208]

private theorem Lg_210 : Real.log (148516 : ℝ) ≤ 11.909124172 := by
  have h := log_step_lin (a := (147742 : ℝ)) (b := (148516 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_209]

private theorem Lg_211 : Real.log (149248 : ℝ) ≤ 11.914052934 := by
  have h := log_step_lin (a := (148516 : ℝ)) (b := (149248 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_210]

private theorem Lg_212 : Real.log (149938 : ℝ) ≤ 11.918676112 := by
  have h := log_step_lin (a := (149248 : ℝ)) (b := (149938 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_211]

private theorem Lg_213 : Real.log (150610 : ℝ) ≤ 11.923157965 := by
  have h := log_step_lin (a := (149938 : ℝ)) (b := (150610 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_212]

private theorem Lg_214 : Real.log (151302 : ℝ) ≤ 11.927752614 := by
  have h := log_step_lin (a := (150610 : ℝ)) (b := (151302 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_213]

private theorem Lg_215 : Real.log (151926 : ℝ) ≤ 11.931876816 := by
  have h := log_step_lin (a := (151302 : ℝ)) (b := (151926 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_214]

private theorem Lg_216 : Real.log (152566 : ℝ) ≤ 11.936089394 := by
  have h := log_step_lin (a := (151926 : ℝ)) (b := (152566 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_215]

private theorem Lg_217 : Real.log (153258 : ℝ) ≤ 11.940625136 := by
  have h := log_step_lin (a := (152566 : ℝ)) (b := (153258 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_216]

private theorem Lg_218 : Real.log (153948 : ℝ) ≤ 11.945127348 := by
  have h := log_step_lin (a := (153258 : ℝ)) (b := (153948 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_217]

private theorem Lg_219 : Real.log (154642 : ℝ) ≤ 11.949635364 := by
  have h := log_step_lin (a := (153948 : ℝ)) (b := (154642 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_218]

private theorem Lg_220 : Real.log (155370 : ℝ) ≤ 11.954343012 := by
  have h := log_step_lin (a := (154642 : ℝ)) (b := (155370 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_219]

private theorem Lg_221 : Real.log (156070 : ℝ) ≤ 11.958848387 := by
  have h := log_step_lin (a := (155370 : ℝ)) (b := (156070 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_220]

private theorem Lg_222 : Real.log (156832 : ℝ) ≤ 11.963730812 := by
  have h := log_step_lin (a := (156070 : ℝ)) (b := (156832 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_221]

private theorem Lg_223 : Real.log (157560 : ℝ) ≤ 11.968372722 := by
  have h := log_step_lin (a := (156832 : ℝ)) (b := (157560 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_222]

private theorem Lg_224 : Real.log (158358 : ℝ) ≤ 11.97343746 := by
  have h := log_step_lin (a := (157560 : ℝ)) (b := (158358 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_223]

private theorem Lg_225 : Real.log (159208 : ℝ) ≤ 11.978805045 := by
  have h := log_step_lin (a := (158358 : ℝ)) (b := (159208 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_224]

private theorem Lg_226 : Real.log (160032 : ℝ) ≤ 11.983980665 := by
  have h := log_step_lin (a := (159208 : ℝ)) (b := (160032 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_225]

private theorem Lg_227 : Real.log (160860 : ℝ) ≤ 11.989154631 := by
  have h := log_step_lin (a := (160032 : ℝ)) (b := (160860 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_226]

private theorem Lg_228 : Real.log (161730 : ℝ) ≤ 11.994563061 := by
  have h := log_step_lin (a := (160860 : ℝ)) (b := (161730 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_227]

private theorem Lg_229 : Real.log (162648 : ℝ) ≤ 12.000239188 := by
  have h := log_step_lin (a := (161730 : ℝ)) (b := (162648 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_228]

private theorem Lg_230 : Real.log (163566 : ℝ) ≤ 12.005883279 := by
  have h := log_step_lin (a := (162648 : ℝ)) (b := (163566 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_229]

private theorem Lg_231 : Real.log (164446 : ℝ) ≤ 12.011263371 := by
  have h := log_step_lin (a := (163566 : ℝ)) (b := (164446 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_230]

private theorem Lg_232 : Real.log (165456 : ℝ) ≤ 12.017405205 := by
  have h := log_step_lin (a := (164446 : ℝ)) (b := (165456 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_231]

private theorem Lg_233 : Real.log (166560 : ℝ) ≤ 12.024077674 := by
  have h := log_step_lin (a := (165456 : ℝ)) (b := (166560 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_232]

private theorem Lg_234 : Real.log (167596 : ℝ) ≤ 12.030297655 := by
  have h := log_step_lin (a := (166560 : ℝ)) (b := (167596 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_233]

private theorem Lg_235 : Real.log (168736 : ℝ) ≤ 12.037099727 := by
  have h := log_step_lin (a := (167596 : ℝ)) (b := (168736 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_234]

private theorem Lg_236 : Real.log (169912 : ℝ) ≤ 12.044069195 := by
  have h := log_step_lin (a := (168736 : ℝ)) (b := (169912 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_235]

private theorem Lg_237 : Real.log (171046 : ℝ) ≤ 12.050743239 := by
  have h := log_step_lin (a := (169912 : ℝ)) (b := (171046 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_236]

private theorem Lg_238 : Real.log (172212 : ℝ) ≤ 12.057560119 := by
  have h := log_step_lin (a := (171046 : ℝ)) (b := (172212 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_237]

private theorem Lg_239 : Real.log (173356 : ℝ) ≤ 12.064203094 := by
  have h := log_step_lin (a := (172212 : ℝ)) (b := (173356 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_238]

private theorem Lg_240 : Real.log (174526 : ℝ) ≤ 12.070952212 := by
  have h := log_step_lin (a := (173356 : ℝ)) (b := (174526 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_239]

private theorem Lg_241 : Real.log (175836 : ℝ) ≤ 12.078458257 := by
  have h := log_step_lin (a := (174526 : ℝ)) (b := (175836 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_240]

private theorem Lg_242 : Real.log (176988 : ℝ) ≤ 12.085009817 := by
  have h := log_step_lin (a := (175836 : ℝ)) (b := (176988 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_241]

private theorem Lg_243 : Real.log (178260 : ℝ) ≤ 12.092196745 := by
  have h := log_step_lin (a := (176988 : ℝ)) (b := (178260 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_242]

private theorem Lg_244 : Real.log (179460 : ℝ) ≤ 12.098928486 := by
  have h := log_step_lin (a := (178260 : ℝ)) (b := (179460 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_243]

private theorem Lg_245 : Real.log (180568 : ℝ) ≤ 12.105102564 := by
  have h := log_step_lin (a := (179460 : ℝ)) (b := (180568 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_244]

private theorem Lg_246 : Real.log (181890 : ℝ) ≤ 12.112423906 := by
  have h := log_step_lin (a := (180568 : ℝ)) (b := (181890 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_245]

private theorem Lg_247 : Real.log (183150 : ℝ) ≤ 12.11935117 := by
  have h := log_step_lin (a := (181890 : ℝ)) (b := (183150 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_246]

private theorem Lg_248 : Real.log (184440 : ℝ) ≤ 12.126394578 := by
  have h := log_step_lin (a := (183150 : ℝ)) (b := (184440 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_247]

private theorem Lg_249 : Real.log (185698 : ℝ) ≤ 12.133215225 := by
  have h := log_step_lin (a := (184440 : ℝ)) (b := (185698 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_248]

private theorem Lg_250 : Real.log (186888 : ℝ) ≤ 12.13962348 := by
  have h := log_step_lin (a := (185698 : ℝ)) (b := (186888 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_249]

private theorem Lg_251 : Real.log (188158 : ℝ) ≤ 12.146418994 := by
  have h := log_step_lin (a := (186888 : ℝ)) (b := (188158 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_250]

private theorem Lg_252 : Real.log (189432 : ℝ) ≤ 12.1531899 := by
  have h := log_step_lin (a := (188158 : ℝ)) (b := (189432 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_251]

private theorem Lg_253 : Real.log (190716 : ℝ) ≤ 12.159968058 := by
  have h := log_step_lin (a := (189432 : ℝ)) (b := (190716 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_252]

private theorem Lg_254 : Real.log (192036 : ℝ) ≤ 12.166889345 := by
  have h := log_step_lin (a := (190716 : ℝ)) (b := (192036 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_253]

private theorem Lg_255 : Real.log (193336 : ℝ) ≤ 12.17365891 := by
  have h := log_step_lin (a := (192036 : ℝ)) (b := (193336 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_254]

private theorem Lg_256 : Real.log (194706 : ℝ) ≤ 12.18074502 := by
  have h := log_step_lin (a := (193336 : ℝ)) (b := (194706 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_255]

private theorem Lg_257 : Real.log (196050 : ℝ) ≤ 12.187647735 := by
  have h := log_step_lin (a := (194706 : ℝ)) (b := (196050 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_256]

private theorem Lg_258 : Real.log (197418 : ℝ) ≤ 12.194625547 := by
  have h := log_step_lin (a := (196050 : ℝ)) (b := (197418 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_257]

private theorem Lg_259 : Real.log (198822 : ℝ) ≤ 12.201737361 := by
  have h := log_step_lin (a := (197418 : ℝ)) (b := (198822 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_258]

private theorem Lg_260 : Real.log (200236 : ℝ) ≤ 12.208849251 := by
  have h := log_step_lin (a := (198822 : ℝ)) (b := (200236 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_259]

private theorem Lg_261 : Real.log (201756 : ℝ) ≤ 12.216440294 := by
  have h := log_step_lin (a := (200236 : ℝ)) (b := (201756 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_260]

private theorem Lg_262 : Real.log (203310 : ℝ) ≤ 12.224142668 := by
  have h := log_step_lin (a := (201756 : ℝ)) (b := (203310 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_261]

private theorem Lg_263 : Real.log (204922 : ℝ) ≤ 12.232071447 := by
  have h := log_step_lin (a := (203310 : ℝ)) (b := (204922 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_262]

private theorem Lg_264 : Real.log (206476 : ℝ) ≤ 12.239654821 := by
  have h := log_step_lin (a := (204922 : ℝ)) (b := (206476 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_263]

private theorem Lg_265 : Real.log (208048 : ℝ) ≤ 12.247268297 := by
  have h := log_step_lin (a := (206476 : ℝ)) (b := (208048 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_264]

private theorem Lg_266 : Real.log (209578 : ℝ) ≤ 12.25462237 := by
  have h := log_step_lin (a := (208048 : ℝ)) (b := (209578 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_265]

private theorem Lg_267 : Real.log (211062 : ℝ) ≤ 12.261703266 := by
  have h := log_step_lin (a := (209578 : ℝ)) (b := (211062 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_266]

private theorem Lg_268 : Real.log (212626 : ℝ) ≤ 12.269113411 := by
  have h := log_step_lin (a := (211062 : ℝ)) (b := (212626 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_267]

private theorem Lg_269 : Real.log (214212 : ℝ) ≤ 12.276572518 := by
  have h := log_step_lin (a := (212626 : ℝ)) (b := (214212 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_268]

private theorem Lg_270 : Real.log (215898 : ℝ) ≤ 12.284443226 := by
  have h := log_step_lin (a := (214212 : ℝ)) (b := (215898 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_269]

private theorem Lg_271 : Real.log (217660 : ℝ) ≤ 12.292604488 := by
  have h := log_step_lin (a := (215898 : ℝ)) (b := (217660 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_270]

private theorem Lg_272 : Real.log (219450 : ℝ) ≤ 12.300828324 := by
  have h := log_step_lin (a := (217660 : ℝ)) (b := (219450 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_271]

private theorem Lg_273 : Real.log (221200 : ℝ) ≤ 12.308802806 := by
  have h := log_step_lin (a := (219450 : ℝ)) (b := (221200 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_272]

private theorem Lg_274 : Real.log (222976 : ℝ) ≤ 12.31683174 := by
  have h := log_step_lin (a := (221200 : ℝ)) (b := (222976 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_273]

private theorem Lg_275 : Real.log (224758 : ℝ) ≤ 12.324823632 := by
  have h := log_step_lin (a := (222976 : ℝ)) (b := (224758 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_274]

private theorem Lg_276 : Real.log (226570 : ℝ) ≤ 12.332885637 := by
  have h := log_step_lin (a := (224758 : ℝ)) (b := (226570 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_275]

private theorem Lg_277 : Real.log (228450 : ℝ) ≤ 12.341183294 := by
  have h := log_step_lin (a := (226570 : ℝ)) (b := (228450 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_276]

private theorem Lg_278 : Real.log (230188 : ℝ) ≤ 12.348791086 := by
  have h := log_step_lin (a := (228450 : ℝ)) (b := (230188 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_277]

private theorem Lg_279 : Real.log (231942 : ℝ) ≤ 12.356410945 := by
  have h := log_step_lin (a := (230188 : ℝ)) (b := (231942 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_278]

private theorem Lg_280 : Real.log (233916 : ℝ) ≤ 12.364921694 := by
  have h := log_step_lin (a := (231942 : ℝ)) (b := (233916 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_279]

private theorem Lg_281 : Real.log (235918 : ℝ) ≤ 12.373480322 := by
  have h := log_step_lin (a := (233916 : ℝ)) (b := (235918 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_280]

private theorem Lg_282 : Real.log (238092 : ℝ) ≤ 12.382695389 := by
  have h := log_step_lin (a := (235918 : ℝ)) (b := (238092 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_281]

private theorem Lg_283 : Real.log (240227 : ℝ) ≤ 12.391662511 := by
  have h := log_step_lin (a := (238092 : ℝ)) (b := (240227 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_282]

private theorem Lg_284 : Real.log (242376 : ℝ) ≤ 12.400608217 := by
  have h := log_step_lin (a := (240227 : ℝ)) (b := (242376 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_283]

private theorem Lg_285 : Real.log (244546 : ℝ) ≤ 12.409561249 := by
  have h := log_step_lin (a := (242376 : ℝ)) (b := (244546 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_284]

private theorem Lg_286 : Real.log (246712 : ℝ) ≤ 12.418418479 := by
  have h := log_step_lin (a := (244546 : ℝ)) (b := (246712 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_285]

private theorem Lg_287 : Real.log (248820 : ℝ) ≤ 12.426962855 := by
  have h := log_step_lin (a := (246712 : ℝ)) (b := (248820 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_286]

private theorem Lg_288 : Real.log (251062 : ℝ) ≤ 12.435973385 := by
  have h := log_step_lin (a := (248820 : ℝ)) (b := (251062 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_287]

private theorem Lg_289 : Real.log (253368 : ℝ) ≤ 12.445158368 := by
  have h := log_step_lin (a := (251062 : ℝ)) (b := (253368 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_288]

private theorem Lg_290 : Real.log (255616 : ℝ) ≤ 12.454030839 := by
  have h := log_step_lin (a := (253368 : ℝ)) (b := (255616 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_289]

private theorem Lg_291 : Real.log (257992 : ℝ) ≤ 12.463326032 := by
  have h := log_step_lin (a := (255616 : ℝ)) (b := (257992 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_290]

private theorem Lg_292 : Real.log (260418 : ℝ) ≤ 12.472729425 := by
  have h := log_step_lin (a := (257992 : ℝ)) (b := (260418 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_291]

private theorem Lg_293 : Real.log (262956 : ℝ) ≤ 12.482475296 := by
  have h := log_step_lin (a := (260418 : ℝ)) (b := (262956 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_292]

private theorem Lg_294 : Real.log (265512 : ℝ) ≤ 12.492195554 := by
  have h := log_step_lin (a := (262956 : ℝ)) (b := (265512 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_293]

private theorem Lg_295 : Real.log (267892 : ℝ) ≤ 12.501159368 := by
  have h := log_step_lin (a := (265512 : ℝ)) (b := (267892 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_294]

private theorem Lg_296 : Real.log (270343 : ℝ) ≤ 12.510308578 := by
  have h := log_step_lin (a := (267892 : ℝ)) (b := (270343 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_295]

private theorem Lg_297 : Real.log (272836 : ℝ) ≤ 12.519530197 := by
  have h := log_step_lin (a := (270343 : ℝ)) (b := (272836 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_296]

private theorem Lg_298 : Real.log (275452 : ℝ) ≤ 12.529118375 := by
  have h := log_step_lin (a := (272836 : ℝ)) (b := (275452 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_297]

private theorem Lg_299 : Real.log (278118 : ℝ) ≤ 12.538797013 := by
  have h := log_step_lin (a := (275452 : ℝ)) (b := (278118 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_298]

private theorem Lg_300 : Real.log (280858 : ℝ) ≤ 12.548648947 := by
  have h := log_step_lin (a := (278118 : ℝ)) (b := (280858 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_299]

private theorem Lg_301 : Real.log (283606 : ℝ) ≤ 12.558433251 := by
  have h := log_step_lin (a := (280858 : ℝ)) (b := (283606 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_300]

private theorem Lg_302 : Real.log (286452 : ℝ) ≤ 12.5684683 := by
  have h := log_step_lin (a := (283606 : ℝ)) (b := (286452 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_301]

private theorem Lg_303 : Real.log (289368 : ℝ) ≤ 12.578648016 := by
  have h := log_step_lin (a := (286452 : ℝ)) (b := (289368 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_302]

private theorem Lg_304 : Real.log (292366 : ℝ) ≤ 12.589008526 := by
  have h := log_step_lin (a := (289368 : ℝ)) (b := (292366 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_303]

private theorem Lg_305 : Real.log (295516 : ℝ) ≤ 12.599782693 := by
  have h := log_step_lin (a := (292366 : ℝ)) (b := (295516 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_304]

private theorem Lg_306 : Real.log (298798 : ℝ) ≤ 12.610888691 := by
  have h := log_step_lin (a := (295516 : ℝ)) (b := (298798 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_305]

private theorem Lg_307 : Real.log (302170 : ℝ) ≤ 12.622173908 := by
  have h := log_step_lin (a := (298798 : ℝ)) (b := (302170 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_306]

private theorem Lg_308 : Real.log (305419 : ℝ) ≤ 12.632926134 := by
  have h := log_step_lin (a := (302170 : ℝ)) (b := (305419 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_307]

private theorem Lg_309 : Real.log (308808 : ℝ) ≤ 12.644022366 := by
  have h := log_step_lin (a := (305419 : ℝ)) (b := (308808 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_308]

private theorem Lg_310 : Real.log (312310 : ℝ) ≤ 12.655362746 := by
  have h := log_step_lin (a := (308808 : ℝ)) (b := (312310 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_309]

private theorem Lg_311 : Real.log (315802 : ℝ) ≤ 12.666543945 := by
  have h := log_step_lin (a := (312310 : ℝ)) (b := (315802 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_310]

private theorem Lg_312 : Real.log (319200 : ℝ) ≤ 12.677303852 := by
  have h := log_step_lin (a := (315802 : ℝ)) (b := (319200 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_311]

private theorem Lg_313 : Real.log (322570 : ℝ) ≤ 12.687861497 := by
  have h := log_step_lin (a := (319200 : ℝ)) (b := (322570 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_312]

private theorem Lg_314 : Real.log (325929 : ℝ) ≤ 12.698274741 := by
  have h := log_step_lin (a := (322570 : ℝ)) (b := (325929 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_313]

private theorem Lg_315 : Real.log (329346 : ℝ) ≤ 12.70875862 := by
  have h := log_step_lin (a := (325929 : ℝ)) (b := (329346 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_314]

private theorem Lg_316 : Real.log (332850 : ℝ) ≤ 12.719397887 := by
  have h := log_step_lin (a := (329346 : ℝ)) (b := (332850 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_315]

private theorem Lg_317 : Real.log (336436 : ℝ) ≤ 12.730171509 := by
  have h := log_step_lin (a := (332850 : ℝ)) (b := (336436 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_316]

private theorem Lg_318 : Real.log (340102 : ℝ) ≤ 12.741068084 := by
  have h := log_step_lin (a := (336436 : ℝ)) (b := (340102 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_317]

private theorem Lg_319 : Real.log (343812 : ℝ) ≤ 12.751976577 := by
  have h := log_step_lin (a := (340102 : ℝ)) (b := (343812 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_318]

private theorem Lg_320 : Real.log (347562 : ℝ) ≤ 12.762883701 := by
  have h := log_step_lin (a := (343812 : ℝ)) (b := (347562 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_319]

private theorem Lg_321 : Real.log (351346 : ℝ) ≤ 12.773770968 := by
  have h := log_step_lin (a := (347562 : ℝ)) (b := (351346 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_320]

private theorem Lg_322 : Real.log (355048 : ℝ) ≤ 12.784307591 := by
  have h := log_step_lin (a := (351346 : ℝ)) (b := (355048 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_321]

private theorem Lg_323 : Real.log (358906 : ℝ) ≤ 12.795173728 := by
  have h := log_step_lin (a := (355048 : ℝ)) (b := (358906 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_322]

private theorem Lg_324 : Real.log (363038 : ℝ) ≤ 12.806686492 := by
  have h := log_step_lin (a := (358906 : ℝ)) (b := (363038 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_323]

private theorem Lg_325 : Real.log (367120 : ℝ) ≤ 12.817930495 := by
  have h := log_step_lin (a := (363038 : ℝ)) (b := (367120 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_324]

private theorem Lg_326 : Real.log (371508 : ℝ) ≤ 12.829882991 := by
  have h := log_step_lin (a := (367120 : ℝ)) (b := (371508 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_325]

private theorem Lg_327 : Real.log (375930 : ℝ) ≤ 12.841785831 := by
  have h := log_step_lin (a := (371508 : ℝ)) (b := (375930 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_326]

private theorem Lg_328 : Real.log (380446 : ℝ) ≤ 12.853798706 := by
  have h := log_step_lin (a := (375930 : ℝ)) (b := (380446 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_327]

private theorem Lg_329 : Real.log (385108 : ℝ) ≤ 12.866052745 := by
  have h := log_step_lin (a := (380446 : ℝ)) (b := (385108 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_328]

private theorem Lg_330 : Real.log (389940 : ℝ) ≤ 12.878599875 := by
  have h := log_step_lin (a := (385108 : ℝ)) (b := (389940 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_329]

private theorem Lg_331 : Real.log (394618 : ℝ) ≤ 12.890596593 := by
  have h := log_step_lin (a := (389940 : ℝ)) (b := (394618 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_330]

private theorem Lg_332 : Real.log (399408 : ℝ) ≤ 12.902734915 := by
  have h := log_step_lin (a := (394618 : ℝ)) (b := (399408 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_331]

private theorem Lg_333 : Real.log (404448 : ℝ) ≤ 12.915353591 := by
  have h := log_step_lin (a := (399408 : ℝ)) (b := (404448 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_332]

private theorem Lg_334 : Real.log (409710 : ℝ) ≤ 12.928363917 := by
  have h := log_step_lin (a := (404448 : ℝ)) (b := (409710 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_333]

private theorem Lg_335 : Real.log (414990 : ℝ) ≤ 12.941251082 := by
  have h := log_step_lin (a := (409710 : ℝ)) (b := (414990 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_334]

private theorem Lg_336 : Real.log (420348 : ℝ) ≤ 12.954162237 := by
  have h := log_step_lin (a := (414990 : ℝ)) (b := (420348 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_335]

private theorem Lg_337 : Real.log (425818 : ℝ) ≤ 12.967175265 := by
  have h := log_step_lin (a := (420348 : ℝ)) (b := (425818 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_336]

private theorem Lg_338 : Real.log (431368 : ℝ) ≤ 12.980209003 := by
  have h := log_step_lin (a := (425818 : ℝ)) (b := (431368 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_337]

private theorem Lg_339 : Real.log (436790 : ℝ) ≤ 12.992778318 := by
  have h := log_step_lin (a := (431368 : ℝ)) (b := (436790 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_338]

private theorem Lg_340 : Real.log (442446 : ℝ) ≤ 13.005727333 := by
  have h := log_step_lin (a := (436790 : ℝ)) (b := (442446 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_339]

private theorem Lg_341 : Real.log (448186 : ℝ) ≤ 13.018700668 := by
  have h := log_step_lin (a := (442446 : ℝ)) (b := (448186 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_340]

private theorem Lg_342 : Real.log (454182 : ℝ) ≤ 13.032079043 := by
  have h := log_step_lin (a := (448186 : ℝ)) (b := (454182 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_341]

private theorem Lg_343 : Real.log (460402 : ℝ) ≤ 13.045773994 := by
  have h := log_step_lin (a := (454182 : ℝ)) (b := (460402 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_342]

private theorem Lg_344 : Real.log (466852 : ℝ) ≤ 13.059783491 := by
  have h := log_step_lin (a := (460402 : ℝ)) (b := (466852 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_343]

private theorem Lg_345 : Real.log (473263 : ℝ) ≤ 13.073515895 := by
  have h := log_step_lin (a := (466852 : ℝ)) (b := (473263 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_344]

private theorem Lg_346 : Real.log (479628 : ℝ) ≤ 13.086965077 := by
  have h := log_step_lin (a := (473263 : ℝ)) (b := (479628 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_345]

private theorem Lg_347 : Real.log (486376 : ℝ) ≤ 13.101034314 := by
  have h := log_step_lin (a := (479628 : ℝ)) (b := (486376 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_346]

private theorem Lg_348 : Real.log (493132 : ℝ) ≤ 13.114924803 := by
  have h := log_step_lin (a := (486376 : ℝ)) (b := (493132 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_347]

private theorem Lg_349 : Real.log (499818 : ℝ) ≤ 13.128483039 := by
  have h := log_step_lin (a := (493132 : ℝ)) (b := (499818 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_348]

private theorem Lg_350 : Real.log (506698 : ℝ) ≤ 13.14224805 := by
  have h := log_step_lin (a := (499818 : ℝ)) (b := (506698 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_349]

private theorem Lg_351 : Real.log (513780 : ℝ) ≤ 13.156224818 := by
  have h := log_step_lin (a := (506698 : ℝ)) (b := (513780 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_350]

private theorem Lg_352 : Real.log (520942 : ℝ) ≤ 13.170164637 := by
  have h := log_step_lin (a := (513780 : ℝ)) (b := (520942 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_351]

private theorem Lg_353 : Real.log (528106 : ℝ) ≤ 13.183916648 := by
  have h := log_step_lin (a := (520942 : ℝ)) (b := (528106 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_352]

private theorem Lg_354 : Real.log (535588 : ℝ) ≤ 13.198084259 := by
  have h := log_step_lin (a := (528106 : ℝ)) (b := (535588 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_353]

private theorem Lg_355 : Real.log (543216 : ℝ) ≤ 13.21232655 := by
  have h := log_step_lin (a := (535588 : ℝ)) (b := (543216 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_354]

private theorem Lg_356 : Real.log (551038 : ℝ) ≤ 13.226725979 := by
  have h := log_step_lin (a := (543216 : ℝ)) (b := (551038 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_355]

private theorem Lg_357 : Real.log (559182 : ℝ) ≤ 13.24150536 := by
  have h := log_step_lin (a := (551038 : ℝ)) (b := (559182 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_356]

private theorem Lg_358 : Real.log (567600 : ℝ) ≤ 13.256559493 := by
  have h := log_step_lin (a := (559182 : ℝ)) (b := (567600 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_357]

private theorem Lg_359 : Real.log (576019 : ℝ) ≤ 13.271392122 := by
  have h := log_step_lin (a := (567600 : ℝ)) (b := (576019 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_358]

private theorem Lg_360 : Real.log (584608 : ℝ) ≤ 13.286303089 := by
  have h := log_step_lin (a := (576019 : ℝ)) (b := (584608 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_359]

private theorem Lg_361 : Real.log (593250 : ℝ) ≤ 13.301085645 := by
  have h := log_step_lin (a := (584608 : ℝ)) (b := (593250 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_360]

private theorem Lg_362 : Real.log (602086 : ℝ) ≤ 13.315979872 := by
  have h := log_step_lin (a := (593250 : ℝ)) (b := (602086 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_361]

private theorem Lg_363 : Real.log (610968 : ℝ) ≤ 13.330731918 := by
  have h := log_step_lin (a := (602086 : ℝ)) (b := (610968 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_362]

private theorem Lg_364 : Real.log (620002 : ℝ) ≤ 13.34551829 := by
  have h := log_step_lin (a := (610968 : ℝ)) (b := (620002 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_363]

private theorem Lg_365 : Real.log (629568 : ℝ) ≤ 13.360947273 := by
  have h := log_step_lin (a := (620002 : ℝ)) (b := (629568 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_364]

private theorem Lg_366 : Real.log (639450 : ℝ) ≤ 13.376643751 := by
  have h := log_step_lin (a := (629568 : ℝ)) (b := (639450 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_365]

private theorem Lg_367 : Real.log (649510 : ℝ) ≤ 13.392376021 := by
  have h := log_step_lin (a := (639450 : ℝ)) (b := (649510 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_366]

private theorem Lg_368 : Real.log (659862 : ℝ) ≤ 13.40831419 := by
  have h := log_step_lin (a := (649510 : ℝ)) (b := (659862 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_367]

private theorem Lg_369 : Real.log (670456 : ℝ) ≤ 13.424369063 := by
  have h := log_step_lin (a := (659862 : ℝ)) (b := (670456 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_368]

private theorem Lg_370 : Real.log (681126 : ℝ) ≤ 13.440283605 := by
  have h := log_step_lin (a := (670456 : ℝ)) (b := (681126 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_369]

private theorem Lg_371 : Real.log (692088 : ℝ) ≤ 13.456377544 := by
  have h := log_step_lin (a := (681126 : ℝ)) (b := (692088 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_370]

private theorem Lg_372 : Real.log (703308 : ℝ) ≤ 13.472589356 := by
  have h := log_step_lin (a := (692088 : ℝ)) (b := (703308 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_371]

private theorem Lg_373 : Real.log (714672 : ℝ) ≤ 13.488747284 := by
  have h := log_step_lin (a := (703308 : ℝ)) (b := (714672 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_372]

private theorem Lg_374 : Real.log (726220 : ℝ) ≤ 13.504905746 := by
  have h := log_step_lin (a := (714672 : ℝ)) (b := (726220 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_373]

private theorem Lg_375 : Real.log (737998 : ℝ) ≤ 13.521123972 := by
  have h := log_step_lin (a := (726220 : ℝ)) (b := (737998 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_374]

private theorem Lg_376 : Real.log (750436 : ℝ) ≤ 13.537977677 := by
  have h := log_step_lin (a := (737998 : ℝ)) (b := (750436 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_375]

private theorem Lg_377 : Real.log (763030 : ℝ) ≤ 13.554759921 := by
  have h := log_step_lin (a := (750436 : ℝ)) (b := (763030 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_376]

private theorem Lg_378 : Real.log (775806 : ℝ) ≤ 13.571503693 := by
  have h := log_step_lin (a := (763030 : ℝ)) (b := (775806 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_377]

private theorem Lg_379 : Real.log (788812 : ℝ) ≤ 13.588268194 := by
  have h := log_step_lin (a := (775806 : ℝ)) (b := (788812 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_378]

private theorem Lg_380 : Real.log (801958 : ℝ) ≤ 13.604933762 := by
  have h := log_step_lin (a := (788812 : ℝ)) (b := (801958 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_379]

private theorem Lg_381 : Real.log (815526 : ℝ) ≤ 13.621852354 := by
  have h := log_step_lin (a := (801958 : ℝ)) (b := (815526 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_380]

private theorem Lg_382 : Real.log (829186 : ℝ) ≤ 13.63860228 := by
  have h := log_step_lin (a := (815526 : ℝ)) (b := (829186 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_381]

private theorem Lg_383 : Real.log (843298 : ℝ) ≤ 13.655621381 := by
  have h := log_step_lin (a := (829186 : ℝ)) (b := (843298 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_382]

private theorem Lg_384 : Real.log (857820 : ℝ) ≤ 13.672841866 := by
  have h := log_step_lin (a := (843298 : ℝ)) (b := (857820 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_383]

private theorem Lg_385 : Real.log (872452 : ℝ) ≤ 13.689899058 := by
  have h := log_step_lin (a := (857820 : ℝ)) (b := (872452 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_384]

private theorem Lg_386 : Real.log (887449 : ℝ) ≤ 13.707088543 := by
  have h := log_step_lin (a := (872452 : ℝ)) (b := (887449 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_385]

private theorem Lg_387 : Real.log (902962 : ℝ) ≤ 13.724568985 := by
  have h := log_step_lin (a := (887449 : ℝ)) (b := (902962 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_386]

private theorem Lg_388 : Real.log (918750 : ℝ) ≤ 13.742053664 := by
  have h := log_step_lin (a := (902962 : ℝ)) (b := (918750 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_387]

private theorem Lg_389 : Real.log (934810 : ℝ) ≤ 13.759533937 := by
  have h := log_step_lin (a := (918750 : ℝ)) (b := (934810 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_388]

private theorem Lg_390 : Real.log (951388 : ℝ) ≤ 13.777268023 := by
  have h := log_step_lin (a := (934810 : ℝ)) (b := (951388 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_389]

private theorem Lg_391 : Real.log (968502 : ℝ) ≤ 13.795256478 := by
  have h := log_step_lin (a := (951388 : ℝ)) (b := (968502 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_390]

private theorem Lg_392 : Real.log (986238 : ℝ) ≤ 13.813569296 := by
  have h := log_step_lin (a := (968502 : ℝ)) (b := (986238 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_391]

private theorem Lg_393 : Real.log (1004370 : ℝ) ≤ 13.831954311 := by
  have h := log_step_lin (a := (986238 : ℝ)) (b := (1004370 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_392]

private theorem Lg_394 : Real.log (1022652 : ℝ) ≤ 13.850156767 := by
  have h := log_step_lin (a := (1004370 : ℝ)) (b := (1022652 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_393]

private theorem Lg_395 : Real.log (1041558 : ℝ) ≤ 13.868643995 := by
  have h := log_step_lin (a := (1022652 : ℝ)) (b := (1041558 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_394]

private theorem Lg_396 : Real.log (1061226 : ℝ) ≤ 13.887527245 := by
  have h := log_step_lin (a := (1041558 : ℝ)) (b := (1061226 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_395]

private theorem Lg_397 : Real.log (1081228 : ℝ) ≤ 13.906375257 := by
  have h := log_step_lin (a := (1061226 : ℝ)) (b := (1081228 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_396]

private theorem Lg_398 : Real.log (1101752 : ℝ) ≤ 13.925357378 := by
  have h := log_step_lin (a := (1081228 : ℝ)) (b := (1101752 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_397]

private theorem Lg_399 : Real.log (1122550 : ℝ) ≤ 13.944234585 := by
  have h := log_step_lin (a := (1101752 : ℝ)) (b := (1122550 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_398]

private theorem Lg_400 : Real.log (1144006 : ℝ) ≤ 13.963348211 := by
  have h := log_step_lin (a := (1122550 : ℝ)) (b := (1144006 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_399]

private theorem Lg_401 : Real.log (1165666 : ℝ) ≤ 13.982281679 := by
  have h := log_step_lin (a := (1144006 : ℝ)) (b := (1165666 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_400]

private theorem Lg_402 : Real.log (1187560 : ℝ) ≤ 14.001064075 := by
  have h := log_step_lin (a := (1165666 : ℝ)) (b := (1187560 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_401]

private theorem Lg_403 : Real.log (1210398 : ℝ) ≤ 14.020295104 := by
  have h := log_step_lin (a := (1187560 : ℝ)) (b := (1210398 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_402]

private theorem Lg_404 : Real.log (1233760 : ℝ) ≤ 14.039596194 := by
  have h := log_step_lin (a := (1210398 : ℝ)) (b := (1233760 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_403]

private theorem Lg_405 : Real.log (1257826 : ℝ) ≤ 14.059102419 := by
  have h := log_step_lin (a := (1233760 : ℝ)) (b := (1257826 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_404]

private theorem Lg_406 : Real.log (1282348 : ℝ) ≤ 14.078597962 := by
  have h := log_step_lin (a := (1257826 : ℝ)) (b := (1282348 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_405]

private theorem Lg_407 : Real.log (1307538 : ℝ) ≤ 14.098241616 := by
  have h := log_step_lin (a := (1282348 : ℝ)) (b := (1307538 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_406]

private theorem Lg_408 : Real.log (1333488 : ℝ) ≤ 14.118088076 := by
  have h := log_step_lin (a := (1307538 : ℝ)) (b := (1333488 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_407]

private theorem Lg_409 : Real.log (1360212 : ℝ) ≤ 14.138128752 := by
  have h := log_step_lin (a := (1333488 : ℝ)) (b := (1360212 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_408]

private theorem Lg_410 : Real.log (1387500 : ℝ) ≤ 14.158190331 := by
  have h := log_step_lin (a := (1360212 : ℝ)) (b := (1387500 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_409]

private theorem Lg_411 : Real.log (1415590 : ℝ) ≤ 14.178435377 := by
  have h := log_step_lin (a := (1387500 : ℝ)) (b := (1415590 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_410]

private theorem Lg_412 : Real.log (1444278 : ℝ) ≤ 14.198701132 := by
  have h := log_step_lin (a := (1415590 : ℝ)) (b := (1444278 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_411]

private theorem Lg_413 : Real.log (1473568 : ℝ) ≤ 14.218981162 := by
  have h := log_step_lin (a := (1444278 : ℝ)) (b := (1473568 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_412]

private theorem Lg_414 : Real.log (1503460 : ℝ) ≤ 14.239266619 := by
  have h := log_step_lin (a := (1473568 : ℝ)) (b := (1503460 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_413]

private theorem Lg_415 : Real.log (1534288 : ℝ) ≤ 14.259771322 := by
  have h := log_step_lin (a := (1503460 : ℝ)) (b := (1534288 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_414]

private theorem Lg_416 : Real.log (1565890 : ℝ) ≤ 14.280368499 := by
  have h := log_step_lin (a := (1534288 : ℝ)) (b := (1565890 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_415]

private theorem Lg_417 : Real.log (1598766 : ℝ) ≤ 14.301363589 := by
  have h := log_step_lin (a := (1565890 : ℝ)) (b := (1598766 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_416]

private theorem Lg_418 : Real.log (1632310 : ℝ) ≤ 14.322344771 := by
  have h := log_step_lin (a := (1598766 : ℝ)) (b := (1632310 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_417]

private theorem Lg_419 : Real.log (1666896 : ℝ) ≤ 14.343533149 := by
  have h := log_step_lin (a := (1632310 : ℝ)) (b := (1666896 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_418]

private theorem Lg_420 : Real.log (1702008 : ℝ) ≤ 14.364597451 := by
  have h := log_step_lin (a := (1666896 : ℝ)) (b := (1702008 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_419]

private theorem Lg_421 : Real.log (1738650 : ℝ) ≤ 14.38612614 := by
  have h := log_step_lin (a := (1702008 : ℝ)) (b := (1738650 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_420]

private theorem Lg_422 : Real.log (1776250 : ℝ) ≤ 14.407752115 := by
  have h := log_step_lin (a := (1738650 : ℝ)) (b := (1776250 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_421]

private theorem Lg_423 : Real.log (1814650 : ℝ) ≤ 14.429370694 := by
  have h := log_step_lin (a := (1776250 : ℝ)) (b := (1814650 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_422]

private theorem Lg_424 : Real.log (1854112 : ℝ) ≤ 14.451117037 := by
  have h := log_step_lin (a := (1814650 : ℝ)) (b := (1854112 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_423]

private theorem Lg_425 : Real.log (1894062 : ℝ) ≤ 14.47266374 := by
  have h := log_step_lin (a := (1854112 : ℝ)) (b := (1894062 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_424]

private theorem Lg_426 : Real.log (1935120 : ℝ) ≤ 14.494340961 := by
  have h := log_step_lin (a := (1894062 : ℝ)) (b := (1935120 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_425]

private theorem Lg_427 : Real.log (1977756 : ℝ) ≤ 14.516373704 := by
  have h := log_step_lin (a := (1935120 : ℝ)) (b := (1977756 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_426]

private theorem Lg_428 : Real.log (2020978 : ℝ) ≤ 14.538227765 := by
  have h := log_step_lin (a := (1977756 : ℝ)) (b := (2020978 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_427]

private theorem Lg_429 : Real.log (2065403 : ℝ) ≤ 14.560209697 := by
  have h := log_step_lin (a := (2020978 : ℝ)) (b := (2065403 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_428]

private theorem Lg_430 : Real.log (2111166 : ℝ) ≤ 14.582366632 := by
  have h := log_step_lin (a := (2065403 : ℝ)) (b := (2111166 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_429]

private theorem Lg_431 : Real.log (2157988 : ℝ) ≤ 14.604544898 := by
  have h := log_step_lin (a := (2111166 : ℝ)) (b := (2157988 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_430]

private theorem Lg_432 : Real.log (2206498 : ℝ) ≤ 14.627024171 := by
  have h := log_step_lin (a := (2157988 : ℝ)) (b := (2206498 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_431]

private theorem Lg_433 : Real.log (2256376 : ℝ) ≤ 14.649629223 := by
  have h := log_step_lin (a := (2206498 : ℝ)) (b := (2256376 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_432]

private theorem Lg_434 : Real.log (2307478 : ℝ) ≤ 14.672277045 := by
  have h := log_step_lin (a := (2256376 : ℝ)) (b := (2307478 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_433]

private theorem Lg_435 : Real.log (2360496 : ℝ) ≤ 14.695253646 := by
  have h := log_step_lin (a := (2307478 : ℝ)) (b := (2360496 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_434]

private theorem Lg_436 : Real.log (2414980 : ℝ) ≤ 14.718335236 := by
  have h := log_step_lin (a := (2360496 : ℝ)) (b := (2414980 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_435]

private theorem Lg_437 : Real.log (2471058 : ℝ) ≤ 14.741556133 := by
  have h := log_step_lin (a := (2414980 : ℝ)) (b := (2471058 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_436]

private theorem Lg_438 : Real.log (2528808 : ℝ) ≤ 14.76492669 := by
  have h := log_step_lin (a := (2471058 : ℝ)) (b := (2528808 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_437]

private theorem Lg_439 : Real.log (2587840 : ℝ) ≤ 14.788270495 := by
  have h := log_step_lin (a := (2528808 : ℝ)) (b := (2587840 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_438]

private theorem Lg_440 : Real.log (2648506 : ℝ) ≤ 14.811713212 := by
  have h := log_step_lin (a := (2587840 : ℝ)) (b := (2648506 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_439]

private theorem Lg_441 : Real.log (2710758 : ℝ) ≤ 14.835217785 := by
  have h := log_step_lin (a := (2648506 : ℝ)) (b := (2710758 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_440]

private theorem Lg_442 : Real.log (2775010 : ℝ) ≤ 14.858920381 := by
  have h := log_step_lin (a := (2710758 : ℝ)) (b := (2775010 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_441]

private theorem Lg_443 : Real.log (2840280 : ℝ) ≤ 14.882441017 := by
  have h := log_step_lin (a := (2775010 : ℝ)) (b := (2840280 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_442]

private theorem Lg_444 : Real.log (2908026 : ℝ) ≤ 14.906292891 := by
  have h := log_step_lin (a := (2840280 : ℝ)) (b := (2908026 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_443]

private theorem Lg_445 : Real.log (2978112 : ℝ) ≤ 14.930393776 := by
  have h := log_step_lin (a := (2908026 : ℝ)) (b := (2978112 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_444]

private theorem Lg_446 : Real.log (3050380 : ℝ) ≤ 14.954660157 := by
  have h := log_step_lin (a := (2978112 : ℝ)) (b := (3050380 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_445]

private theorem Lg_447 : Real.log (3124398 : ℝ) ≤ 14.978925331 := by
  have h := log_step_lin (a := (3050380 : ℝ)) (b := (3124398 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_446]

private theorem Lg_448 : Real.log (3200212 : ℝ) ≤ 15.003190486 := by
  have h := log_step_lin (a := (3124398 : ℝ)) (b := (3200212 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_447]

private theorem Lg_449 : Real.log (3277656 : ℝ) ≤ 15.027390133 := by
  have h := log_step_lin (a := (3200212 : ℝ)) (b := (3277656 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_448]

private theorem Lg_450 : Real.log (3299999 : ℝ) ≤ 15.034206895 := by
  have h := log_step_lin (a := (3277656 : ℝ)) (b := (3299999 : ℝ)) (by norm_num) (by norm_num)
  linarith [Lg_449]

/-- LEAF: the finite check of the upper half on `96098 ≤ n < 3300000`, the range below the point
where `log n ≥ 15` makes display (3.2) of Rosser and Schoenfeld sufficient. Numerics of unit U-1615:
the last integer with `π n > 1.10555 n / log n` is 96097. HARD, a large verified computation. -/
theorem pi_upper_finite_96098_3300000 (n : ℕ) (h1 : 96098 ≤ n) (h2 : n < 3300000) :
    (Nat.primeCounting n : ℝ) ≤ 1.10555 * n / Real.log n := by

  let W : ℕ := 6142199012788874563842601327586833111768871310096117662469299698224288143625482060179770178880849381269161204299781095079033165980991965098188302517783886053182696071815054146596341645555702880293132920060662081891421841452172926579578617725425540410950427723805195459382896450474252317692335043706139205783568950693121478830291633538004949306328496697124051040128494181467202701325595901980038272813363414081317546030653233853643457978735430171582242343028507937754608461948553279276572496193236148337011748518274810506805346365484133074030189858899003226773436267600505557522589616662771315262787460447237602926699653798386990219638638530430236801559534341614519530398057850554359613661977050781753588502847333285782618843116817908082806442108817750689661286341408883447058562666139096904616962412434617961395242537602935359018410075263648185927586357651343863343141211543563829273370320711111106894402448612623178111670111905930861083096629387727615284126983930824854712549095689200860857160940518237714749112867446532041632499851623656282506838136818713497054832989201613648341139624043715639554531168642598116830019652980872015277749980113167264997919256832341823712021247440050259027677200396403294781796773702509945477278382559442054902217337841547921882330314844044736719106220682460615291908653933150065439446980805075205682661249751454966799006714679310506577775702183607779177505448230373838564552343847386811198041163863754805830932362945648317090741250593953479448228656810624391453558200636492459582430623922184582816642413875885380571510826797337222151661975758911240478965034454540022455222905162308583468050283339418916382445556951726028835089536803977189393013413469681231071087670729198502811546207631520839030924510973195105706965101701688362211941552810803908294180400890473741483148384956426181768370067236344372390640579249766545652376942873756397845297098357420904900210747556407943326462976429699954051675131463925346277619003007929181357362655661441503358406345730686152761468346424201097528629395489696830851667627272770959497785648259060450215330178836884130739935473492460403517662714026567287792688591789051697040800518955702394181341111752045422855935022002251190012818842898393361349493573304929414710067687468694186310327280976556031221008848943988995904534693645674951255459539051145572667620872551807634160116495047598159303877784075429240678128830593890804407841860183485306999695043275286449844450345543861343731956824301722552811974035945887250934425789920569527494789890527762939806053995842357564111988811175271119454649861206231280161998199039800848327183167909699929028205693858975018173155810968062489608574435441769903918919564077051356136791431576963321884471996725870279915090709972261395947948342906960043147544831811367825388455379611858513090133862125199010009462903261379221828388575738053576907768304263895652476621879850516162291584839026584680891960541755263081606481788917582446950316140076444272094260352450254809296698015801335398447068524287430250757643314247975273206634769236161545525302296262467837599974572895292557525639845338183442384069953439167601060338277638128681349275414456258976881754719413228625654099737648933360536230492756501471627321011988047394609494658730383868500656278106689907681316524968832860717732896176328271568085232851698794958529279135110066094327185336564646418413419662592188719714277653991643391055837177376247446248429232308931007886408122238261036126620629466087864896093456295767040704190550175518569808341039556407110705471745258192172187221991372478302375050494497697341126658910407907152852129142373310576435778525767138611633491785643291552658659903107503108490533266335540197430492507861425460672331455120929356518587808551705520189717055819623126346255342447801445623639836505743173317173984228754821745351224266261287282883628551454413752824523127609091076695580228513608745304228260105411397274958250014152866003002350788362395950388181038699566170951735553974981151072017949115118878664736000940145553056495176252958687845374881640108851009819494192849173546368463102372565456241923075622428353532224523591970544682416369269720622149723454924194816668997004508758149548903133227222479065001810082181171941811718951253065910799287973359211365015905131284031453324439251290095429142396524360933903810517230564221469939992395495028593855930447351230094761477207558260661464836820931507685033482423260819236021199922662440454062709119207792055060098059348418523259775308359064456069413877259314533187593771480417994369671604687468808406444645090753848371895634540565404022903234484396632918746364782018988253607834084397773957422868316098088876119986415815262148578389301059960363670929834801478866464339229638345643957466875452491064466274402889087129733367080484420242636800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have K0 : Nat.primeCounting 1846 ≤ 282 := by
    have h := block_step 43 (Nat.factorial 43) rfl 44 1803 268 14
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
    have e : 44 + 1803 - 1 = 1846 := by norm_num
    rw [e] at h
    exact h
  have Kb : Nat.primeCounting 96097 ≤ 9260 := by
    have h := block_step 1846 W (by decide +kernel) 1847 94251 8978 282
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) K0
    have e : 1847 + 94251 - 1 = 96097 := by norm_num
    rw [e] at h
    exact h
  have KK0 : Nat.primeCounting 96098 ≤ 9260 := by
    have h := block_step 1846 W (by decide +kernel) 96098 1 0 9260
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) Kb
    
    exact h
  have KK1 : Nat.primeCounting 96109 ≤ 9260 := by
    have h := block_step 1846 W (by decide +kernel) 96099 11 0 9260
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK0
    have e : 96099 + 11 - 1 = 96109 := by norm_num
    rw [e] at h
    exact h
  have KK2 : Nat.primeCounting 96136 ≤ 9260 := by
    have h := block_step 1846 W (by decide +kernel) 96110 27 0 9260
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK1
    have e : 96110 + 27 - 1 = 96136 := by norm_num
    rw [e] at h
    exact h
  have KK3 : Nat.primeCounting 96166 ≤ 9263 := by
    have h := block_step 1846 W (by decide +kernel) 96137 30 3 9260
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK2
    have e : 96137 + 30 - 1 = 96166 := by norm_num
    rw [e] at h
    exact h
  have KK4 : Nat.primeCounting 96180 ≤ 9265 := by
    have h := block_step 1846 W (by decide +kernel) 96167 14 2 9263
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK3
    have e : 96167 + 14 - 1 = 96180 := by norm_num
    rw [e] at h
    exact h
  have KK5 : Nat.primeCounting 96210 ≤ 9267 := by
    have h := block_step 1846 W (by decide +kernel) 96181 30 2 9265
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK4
    have e : 96181 + 30 - 1 = 96210 := by norm_num
    rw [e] at h
    exact h
  have KK6 : Nat.primeCounting 96222 ≤ 9269 := by
    have h := block_step 1846 W (by decide +kernel) 96211 12 2 9267
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK5
    have e : 96211 + 12 - 1 = 96222 := by norm_num
    rw [e] at h
    exact h
  have KK7 : Nat.primeCounting 96232 ≤ 9270 := by
    have h := block_step 1846 W (by decide +kernel) 96223 10 1 9269
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK6
    have e : 96223 + 10 - 1 = 96232 := by norm_num
    rw [e] at h
    exact h
  have KK8 : Nat.primeCounting 96258 ≤ 9271 := by
    have h := block_step 1846 W (by decide +kernel) 96233 26 1 9270
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK7
    have e : 96233 + 26 - 1 = 96258 := by norm_num
    rw [e] at h
    exact h
  have KK9 : Nat.primeCounting 96278 ≤ 9274 := by
    have h := block_step 1846 W (by decide +kernel) 96259 20 3 9271
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK8
    have e : 96259 + 20 - 1 = 96278 := by norm_num
    rw [e] at h
    exact h
  have KK10 : Nat.primeCounting 96288 ≤ 9275 := by
    have h := block_step 1846 W (by decide +kernel) 96279 10 1 9274
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK9
    have e : 96279 + 10 - 1 = 96288 := by norm_num
    rw [e] at h
    exact h
  have KK11 : Nat.primeCounting 96292 ≤ 9276 := by
    have h := block_step 1846 W (by decide +kernel) 96289 4 1 9275
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK10
    have e : 96289 + 4 - 1 = 96292 := by norm_num
    rw [e] at h
    exact h
  have KK12 : Nat.primeCounting 96311 ≤ 9277 := by
    have h := block_step 1846 W (by decide +kernel) 96293 19 1 9276
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK11
    have e : 96293 + 19 - 1 = 96311 := by norm_num
    rw [e] at h
    exact h
  have KK13 : Nat.primeCounting 96328 ≤ 9278 := by
    have h := block_step 1846 W (by decide +kernel) 96312 17 1 9277
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK12
    have e : 96312 + 17 - 1 = 96328 := by norm_num
    rw [e] at h
    exact h
  have KK14 : Nat.primeCounting 96336 ≤ 9280 := by
    have h := block_step 1846 W (by decide +kernel) 96329 8 2 9278
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK13
    have e : 96329 + 8 - 1 = 96336 := by norm_num
    rw [e] at h
    exact h
  have KK15 : Nat.primeCounting 96339 ≤ 9281 := by
    have h := block_step 1846 W (by decide +kernel) 96337 3 1 9280
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK14
    have e : 96337 + 3 - 1 = 96339 := by norm_num
    rw [e] at h
    exact h
  have KK16 : Nat.primeCounting 96352 ≤ 9281 := by
    have h := block_step 1846 W (by decide +kernel) 96340 13 0 9281
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK15
    have e : 96340 + 13 - 1 = 96352 := by norm_num
    rw [e] at h
    exact h
  have KK17 : Nat.primeCounting 96376 ≤ 9282 := by
    have h := block_step 1846 W (by decide +kernel) 96353 24 1 9281
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK16
    have e : 96353 + 24 - 1 = 96376 := by norm_num
    rw [e] at h
    exact h
  have KK18 : Nat.primeCounting 96418 ≤ 9284 := by
    have h := block_step 1846 W (by decide +kernel) 96377 42 2 9282
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK17
    have e : 96377 + 42 - 1 = 96418 := by norm_num
    rw [e] at h
    exact h
  have KK19 : Nat.primeCounting 96450 ≤ 9287 := by
    have h := block_step 1846 W (by decide +kernel) 96419 32 3 9284
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK18
    have e : 96419 + 32 - 1 = 96450 := by norm_num
    rw [e] at h
    exact h
  have KK20 : Nat.primeCounting 96468 ≤ 9290 := by
    have h := block_step 1846 W (by decide +kernel) 96451 18 3 9287
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK19
    have e : 96451 + 18 - 1 = 96468 := by norm_num
    rw [e] at h
    exact h
  have KK21 : Nat.primeCounting 96486 ≤ 9292 := by
    have h := block_step 1846 W (by decide +kernel) 96469 18 2 9290
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK20
    have e : 96469 + 18 - 1 = 96486 := by norm_num
    rw [e] at h
    exact h
  have KK22 : Nat.primeCounting 96496 ≤ 9294 := by
    have h := block_step 1846 W (by decide +kernel) 96487 10 2 9292
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK21
    have e : 96487 + 10 - 1 = 96496 := by norm_num
    rw [e] at h
    exact h
  have KK23 : Nat.primeCounting 96507 ≤ 9295 := by
    have h := block_step 1846 W (by decide +kernel) 96497 11 1 9294
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK22
    have e : 96497 + 11 - 1 = 96507 := by norm_num
    rw [e] at h
    exact h
  have KK24 : Nat.primeCounting 96516 ≤ 9295 := by
    have h := block_step 1846 W (by decide +kernel) 96508 9 0 9295
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK23
    have e : 96508 + 9 - 1 = 96516 := by norm_num
    rw [e] at h
    exact h
  have KK25 : Nat.primeCounting 96526 ≤ 9296 := by
    have h := block_step 1846 W (by decide +kernel) 96517 10 1 9295
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK24
    have e : 96517 + 10 - 1 = 96526 := by norm_num
    rw [e] at h
    exact h
  have KK26 : Nat.primeCounting 96552 ≤ 9297 := by
    have h := block_step 1846 W (by decide +kernel) 96527 26 1 9296
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK25
    have e : 96527 + 26 - 1 = 96552 := by norm_num
    rw [e] at h
    exact h
  have KK27 : Nat.primeCounting 96580 ≤ 9299 := by
    have h := block_step 1846 W (by decide +kernel) 96553 28 2 9297
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK26
    have e : 96553 + 28 - 1 = 96580 := by norm_num
    rw [e] at h
    exact h
  have KK28 : Nat.primeCounting 96600 ≤ 9302 := by
    have h := block_step 1846 W (by decide +kernel) 96581 20 3 9299
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK27
    have e : 96581 + 20 - 1 = 96600 := by norm_num
    rw [e] at h
    exact h
  have KK29 : Nat.primeCounting 96642 ≤ 9303 := by
    have h := block_step 1846 W (by decide +kernel) 96601 42 1 9302
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK28
    have e : 96601 + 42 - 1 = 96642 := by norm_num
    rw [e] at h
    exact h
  have KK30 : Nat.primeCounting 96696 ≤ 9307 := by
    have h := block_step 1846 W (by decide +kernel) 96643 54 4 9303
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK29
    have e : 96643 + 54 - 1 = 96696 := by norm_num
    rw [e] at h
    exact h
  have KK31 : Nat.primeCounting 96748 ≤ 9312 := by
    have h := block_step 1846 W (by decide +kernel) 96697 52 5 9307
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK30
    have e : 96697 + 52 - 1 = 96748 := by norm_num
    rw [e] at h
    exact h
  have KK32 : Nat.primeCounting 96778 ≤ 9316 := by
    have h := block_step 1846 W (by decide +kernel) 96749 30 4 9312
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK31
    have e : 96749 + 30 - 1 = 96778 := by norm_num
    rw [e] at h
    exact h
  have KK33 : Nat.primeCounting 96798 ≤ 9319 := by
    have h := block_step 1846 W (by decide +kernel) 96779 20 3 9316
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK32
    have e : 96779 + 20 - 1 = 96798 := by norm_num
    rw [e] at h
    exact h
  have KK34 : Nat.primeCounting 96822 ≤ 9321 := by
    have h := block_step 1846 W (by decide +kernel) 96799 24 2 9319
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK33
    have e : 96799 + 24 - 1 = 96822 := by norm_num
    rw [e] at h
    exact h
  have KK35 : Nat.primeCounting 96846 ≤ 9323 := by
    have h := block_step 1846 W (by decide +kernel) 96823 24 2 9321
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK34
    have e : 96823 + 24 - 1 = 96846 := by norm_num
    rw [e] at h
    exact h
  have KK36 : Nat.primeCounting 96856 ≤ 9325 := by
    have h := block_step 1846 W (by decide +kernel) 96847 10 2 9323
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK35
    have e : 96847 + 10 - 1 = 96856 := by norm_num
    rw [e] at h
    exact h
  have KK37 : Nat.primeCounting 96892 ≤ 9326 := by
    have h := block_step 1846 W (by decide +kernel) 96857 36 1 9325
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK36
    have e : 96857 + 36 - 1 = 96892 := by norm_num
    rw [e] at h
    exact h
  have KK38 : Nat.primeCounting 96930 ≤ 9329 := by
    have h := block_step 1846 W (by decide +kernel) 96893 38 3 9326
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK37
    have e : 96893 + 38 - 1 = 96930 := by norm_num
    rw [e] at h
    exact h
  have KK39 : Nat.primeCounting 96972 ≤ 9332 := by
    have h := block_step 1846 W (by decide +kernel) 96931 42 3 9329
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK38
    have e : 96931 + 42 - 1 = 96972 := by norm_num
    rw [e] at h
    exact h
  have KK40 : Nat.primeCounting 97000 ≤ 9336 := by
    have h := block_step 1846 W (by decide +kernel) 96973 28 4 9332
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK39
    have e : 96973 + 28 - 1 = 97000 := by norm_num
    rw [e] at h
    exact h
  have KK41 : Nat.primeCounting 97020 ≤ 9339 := by
    have h := block_step 1846 W (by decide +kernel) 97001 20 3 9336
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK40
    have e : 97001 + 20 - 1 = 97020 := by norm_num
    rw [e] at h
    exact h
  have KK42 : Nat.primeCounting 97039 ≤ 9341 := by
    have h := block_step 1846 W (by decide +kernel) 97021 19 2 9339
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK41
    have e : 97021 + 19 - 1 = 97039 := by norm_num
    rw [e] at h
    exact h
  have KK43 : Nat.primeCounting 97080 ≤ 9342 := by
    have h := block_step 1846 W (by decide +kernel) 97040 41 1 9341
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK42
    have e : 97040 + 41 - 1 = 97080 := by norm_num
    rw [e] at h
    exact h
  have KK44 : Nat.primeCounting 97132 ≤ 9346 := by
    have h := block_step 1846 W (by decide +kernel) 97081 52 4 9342
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK43
    have e : 97081 + 52 - 1 = 97132 := by norm_num
    rw [e] at h
    exact h
  have KK45 : Nat.primeCounting 97170 ≤ 9350 := by
    have h := block_step 1846 W (by decide +kernel) 97133 38 4 9346
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK44
    have e : 97133 + 38 - 1 = 97170 := by norm_num
    rw [e] at h
    exact h
  have KK46 : Nat.primeCounting 97212 ≤ 9353 := by
    have h := block_step 1846 W (by decide +kernel) 97171 42 3 9350
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK45
    have e : 97171 + 42 - 1 = 97212 := by norm_num
    rw [e] at h
    exact h
  have KK47 : Nat.primeCounting 97282 ≤ 9357 := by
    have h := block_step 1846 W (by decide +kernel) 97213 70 4 9353
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK46
    have e : 97213 + 70 - 1 = 97282 := by norm_num
    rw [e] at h
    exact h
  have KK48 : Nat.primeCounting 97372 ≤ 9363 := by
    have h := block_step 1846 W (by decide +kernel) 97283 90 6 9357
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK47
    have e : 97283 + 90 - 1 = 97372 := by norm_num
    rw [e] at h
    exact h
  have KK49 : Nat.primeCounting 97452 ≤ 9371 := by
    have h := block_step 1846 W (by decide +kernel) 97373 80 8 9363
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK48
    have e : 97373 + 80 - 1 = 97452 := by norm_num
    rw [e] at h
    exact h
  have KK50 : Nat.primeCounting 97546 ≤ 9378 := by
    have h := block_step 1846 W (by decide +kernel) 97453 94 7 9371
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK49
    have e : 97453 + 94 - 1 = 97546 := by norm_num
    rw [e] at h
    exact h
  have KK51 : Nat.primeCounting 97606 ≤ 9386 := by
    have h := block_step 1846 W (by decide +kernel) 97547 60 8 9378
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK50
    have e : 97547 + 60 - 1 = 97606 := by norm_num
    rw [e] at h
    exact h
  have KK52 : Nat.primeCounting 97684 ≤ 9392 := by
    have h := block_step 1846 W (by decide +kernel) 97607 78 6 9386
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK51
    have e : 97607 + 78 - 1 = 97684 := by norm_num
    rw [e] at h
    exact h
  have KK53 : Nat.primeCounting 97788 ≤ 9398 := by
    have h := block_step 1846 W (by decide +kernel) 97685 104 6 9392
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK52
    have e : 97685 + 104 - 1 = 97788 := by norm_num
    rw [e] at h
    exact h
  have KK54 : Nat.primeCounting 97870 ≤ 9407 := by
    have h := block_step 1846 W (by decide +kernel) 97789 82 9 9398
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK53
    have e : 97789 + 82 - 1 = 97870 := by norm_num
    rw [e] at h
    exact h
  have KK55 : Nat.primeCounting 97966 ≤ 9415 := by
    have h := block_step 1846 W (by decide +kernel) 97871 96 8 9407
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK54
    have e : 97871 + 96 - 1 = 97966 := by norm_num
    rw [e] at h
    exact h
  have KK56 : Nat.primeCounting 98056 ≤ 9423 := by
    have h := block_step 1846 W (by decide +kernel) 97967 90 8 9415
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK55
    have e : 97967 + 90 - 1 = 98056 := by norm_num
    rw [e] at h
    exact h
  have KK57 : Nat.primeCounting 98206 ≤ 9430 := by
    have h := block_step 1846 W (by decide +kernel) 98057 150 7 9423
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK56
    have e : 98057 + 150 - 1 = 98206 := by norm_num
    rw [e] at h
    exact h
  have KK58 : Nat.primeCounting 98367 ≤ 9444 := by
    have h := block_step 1846 W (by decide +kernel) 98207 161 14 9430
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK57
    have e : 98207 + 161 - 1 = 98367 := by norm_num
    rw [e] at h
    exact h
  have KK59 : Nat.primeCounting 98490 ≤ 9458 := by
    have h := block_step 1846 W (by decide +kernel) 98368 123 14 9444
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK58
    have e : 98368 + 123 - 1 = 98490 := by norm_num
    rw [e] at h
    exact h
  have KK60 : Nat.primeCounting 98638 ≤ 9469 := by
    have h := block_step 1846 W (by decide +kernel) 98491 148 11 9458
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK59
    have e : 98491 + 148 - 1 = 98638 := by norm_num
    rw [e] at h
    exact h
  have KK61 : Nat.primeCounting 98791 ≤ 9482 := by
    have h := block_step 1846 W (by decide +kernel) 98639 153 13 9469
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK60
    have e : 98639 + 153 - 1 = 98791 := by norm_num
    rw [e] at h
    exact h
  have KK62 : Nat.primeCounting 98910 ≤ 9495 := by
    have h := block_step 1846 W (by decide +kernel) 98792 119 13 9482
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK61
    have e : 98792 + 119 - 1 = 98910 := by norm_num
    rw [e] at h
    exact h
  have KK63 : Nat.primeCounting 99016 ≤ 9506 := by
    have h := block_step 1846 W (by decide +kernel) 98911 106 11 9495
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK62
    have e : 98911 + 106 - 1 = 99016 := by norm_num
    rw [e] at h
    exact h
  have KK64 : Nat.primeCounting 99118 ≤ 9515 := by
    have h := block_step 1846 W (by decide +kernel) 99017 102 9 9506
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK63
    have e : 99017 + 102 - 1 = 99118 := by norm_num
    rw [e] at h
    exact h
  have KK65 : Nat.primeCounting 99222 ≤ 9524 := by
    have h := block_step 1846 W (by decide +kernel) 99119 104 9 9515
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK64
    have e : 99119 + 104 - 1 = 99222 := by norm_num
    rw [e] at h
    exact h
  have KK66 : Nat.primeCounting 99346 ≤ 9533 := by
    have h := block_step 1846 W (by decide +kernel) 99223 124 9 9524
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK65
    have e : 99223 + 124 - 1 = 99346 := by norm_num
    rw [e] at h
    exact h
  have KK67 : Nat.primeCounting 99468 ≤ 9544 := by
    have h := block_step 1846 W (by decide +kernel) 99347 122 11 9533
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK66
    have e : 99347 + 122 - 1 = 99468 := by norm_num
    rw [e] at h
    exact h
  have KK68 : Nat.primeCounting 99580 ≤ 9555 := by
    have h := block_step 1846 W (by decide +kernel) 99469 112 11 9544
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK67
    have e : 99469 + 112 - 1 = 99580 := by norm_num
    rw [e] at h
    exact h
  have KK69 : Nat.primeCounting 99706 ≤ 9564 := by
    have h := block_step 1846 W (by decide +kernel) 99581 126 9 9555
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK68
    have e : 99581 + 126 - 1 = 99706 := by norm_num
    rw [e] at h
    exact h
  have KK70 : Nat.primeCounting 99822 ≤ 9576 := by
    have h := block_step 1846 W (by decide +kernel) 99707 116 12 9564
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK69
    have e : 99707 + 116 - 1 = 99822 := by norm_num
    rw [e] at h
    exact h
  have KK71 : Nat.primeCounting 99922 ≤ 9586 := by
    have h := block_step 1846 W (by decide +kernel) 99823 100 10 9576
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK70
    have e : 99823 + 100 - 1 = 99922 := by norm_num
    rw [e] at h
    exact h
  have KK72 : Nat.primeCounting 100042 ≤ 9594 := by
    have h := block_step 1846 W (by decide +kernel) 99923 120 8 9586
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK71
    have e : 99923 + 120 - 1 = 100042 := by norm_num
    rw [e] at h
    exact h
  have KK73 : Nat.primeCounting 100188 ≤ 9605 := by
    have h := block_step 1846 W (by decide +kernel) 100043 146 11 9594
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK72
    have e : 100043 + 146 - 1 = 100188 := by norm_num
    rw [e] at h
    exact h
  have KK74 : Nat.primeCounting 100342 ≤ 9617 := by
    have h := block_step 1846 W (by decide +kernel) 100189 154 12 9605
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK73
    have e : 100189 + 154 - 1 = 100342 := by norm_num
    rw [e] at h
    exact h
  have KK75 : Nat.primeCounting 100492 ≤ 9631 := by
    have h := block_step 1846 W (by decide +kernel) 100343 150 14 9617
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK74
    have e : 100343 + 150 - 1 = 100492 := by norm_num
    rw [e] at h
    exact h
  have KK76 : Nat.primeCounting 100620 ≤ 9644 := by
    have h := block_step 1846 W (by decide +kernel) 100493 128 13 9631
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK75
    have e : 100493 + 128 - 1 = 100620 := by norm_num
    rw [e] at h
    exact h
  have KK77 : Nat.primeCounting 100786 ≤ 9655 := by
    have h := block_step 1846 W (by decide +kernel) 100621 166 11 9644
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK76
    have e : 100621 + 166 - 1 = 100786 := by norm_num
    rw [e] at h
    exact h
  have KK78 : Nat.primeCounting 100980 ≤ 9670 := by
    have h := block_step 1846 W (by decide +kernel) 100787 194 15 9655
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK77
    have e : 100787 + 194 - 1 = 100980 := by norm_num
    rw [e] at h
    exact h
  have KK79 : Nat.primeCounting 101158 ≤ 9687 := by
    have h := block_step 1846 W (by decide +kernel) 100981 178 17 9670
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK78
    have e : 100981 + 178 - 1 = 101158 := by norm_num
    rw [e] at h
    exact h
  have KK80 : Nat.primeCounting 101322 ≤ 9702 := by
    have h := block_step 1846 W (by decide +kernel) 101159 164 15 9687
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK79
    have e : 101159 + 164 - 1 = 101322 := by norm_num
    rw [e] at h
    exact h
  have KK81 : Nat.primeCounting 101482 ≤ 9717 := by
    have h := block_step 1846 W (by decide +kernel) 101323 160 15 9702
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK80
    have e : 101323 + 160 - 1 = 101482 := by norm_num
    rw [e] at h
    exact h
  have KK82 : Nat.primeCounting 101610 ≤ 9731 := by
    have h := block_step 1846 W (by decide +kernel) 101483 128 14 9717
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK81
    have e : 101483 + 128 - 1 = 101610 := by norm_num
    rw [e] at h
    exact h
  have KK83 : Nat.primeCounting 101740 ≤ 9742 := by
    have h := block_step 1846 W (by decide +kernel) 101611 130 11 9731
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK82
    have e : 101611 + 130 - 1 = 101740 := by norm_num
    rw [e] at h
    exact h
  have KK84 : Nat.primeCounting 101872 ≤ 9754 := by
    have h := block_step 1846 W (by decide +kernel) 101741 132 12 9742
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK83
    have e : 101741 + 132 - 1 = 101872 := by norm_num
    rw [e] at h
    exact h
  have KK85 : Nat.primeCounting 101998 ≤ 9765 := by
    have h := block_step 1846 W (by decide +kernel) 101873 126 11 9754
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK84
    have e : 101873 + 126 - 1 = 101998 := by norm_num
    rw [e] at h
    exact h
  have KK86 : Nat.primeCounting 102095 ≤ 9777 := by
    have h := block_step 1846 W (by decide +kernel) 101999 97 12 9765
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK85
    have e : 101999 + 97 - 1 = 102095 := by norm_num
    rw [e] at h
    exact h
  have KK87 : Nat.primeCounting 102190 ≤ 9785 := by
    have h := block_step 1846 W (by decide +kernel) 102096 95 8 9777
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK86
    have e : 102096 + 95 - 1 = 102190 := by norm_num
    rw [e] at h
    exact h
  have KK88 : Nat.primeCounting 102252 ≤ 9794 := by
    have h := block_step 1846 W (by decide +kernel) 102191 62 9 9785
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK87
    have e : 102191 + 62 - 1 = 102252 := by norm_num
    rw [e] at h
    exact h
  have KK89 : Nat.primeCounting 102316 ≤ 9799 := by
    have h := block_step 1846 W (by decide +kernel) 102253 64 5 9794
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK88
    have e : 102253 + 64 - 1 = 102316 := by norm_num
    rw [e] at h
    exact h
  have KK90 : Nat.primeCounting 102396 ≤ 9804 := by
    have h := block_step 1846 W (by decide +kernel) 102317 80 5 9799
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK89
    have e : 102317 + 80 - 1 = 102396 := by norm_num
    rw [e] at h
    exact h
  have KK91 : Nat.primeCounting 102480 ≤ 9811 := by
    have h := block_step 1846 W (by decide +kernel) 102397 84 7 9804
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK90
    have e : 102397 + 84 - 1 = 102480 := by norm_num
    rw [e] at h
    exact h
  have KK92 : Nat.primeCounting 102550 ≤ 9819 := by
    have h := block_step 1846 W (by decide +kernel) 102481 70 8 9811
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK91
    have e : 102481 + 70 - 1 = 102550 := by norm_num
    rw [e] at h
    exact h
  have KK93 : Nat.primeCounting 102610 ≤ 9825 := by
    have h := block_step 1846 W (by decide +kernel) 102551 60 6 9819
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK92
    have e : 102551 + 60 - 1 = 102610 := by norm_num
    rw [e] at h
    exact h
  have KK94 : Nat.primeCounting 102672 ≤ 9830 := by
    have h := block_step 1846 W (by decide +kernel) 102611 62 5 9825
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK93
    have e : 102611 + 62 - 1 = 102672 := by norm_num
    rw [e] at h
    exact h
  have KK95 : Nat.primeCounting 102768 ≤ 9836 := by
    have h := block_step 1846 W (by decide +kernel) 102673 96 6 9830
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK94
    have e : 102673 + 96 - 1 = 102768 := by norm_num
    rw [e] at h
    exact h
  have KK96 : Nat.primeCounting 102876 ≤ 9844 := by
    have h := block_step 1846 W (by decide +kernel) 102769 108 8 9836
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK95
    have e : 102769 + 108 - 1 = 102876 := by norm_num
    rw [e] at h
    exact h
  have KK97 : Nat.primeCounting 103000 ≤ 9853 := by
    have h := block_step 1846 W (by decide +kernel) 102877 124 9 9844
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK96
    have e : 102877 + 124 - 1 = 103000 := by norm_num
    rw [e] at h
    exact h
  have KK98 : Nat.primeCounting 103122 ≤ 9864 := by
    have h := block_step 1846 W (by decide +kernel) 103001 122 11 9853
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK97
    have e : 103001 + 122 - 1 = 103122 := by norm_num
    rw [e] at h
    exact h
  have KK99 : Nat.primeCounting 103306 ≤ 9874 := by
    have h := block_step 1846 W (by decide +kernel) 103123 184 10 9864
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK98
    have e : 103123 + 184 - 1 = 103306 := by norm_num
    rw [e] at h
    exact h
  have KK100 : Nat.primeCounting 103510 ≤ 9890 := by
    have h := block_step 1846 W (by decide +kernel) 103307 204 16 9874
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK99
    have e : 103307 + 204 - 1 = 103510 := by norm_num
    rw [e] at h
    exact h
  have KK101 : Nat.primeCounting 103698 ≤ 9908 := by
    have h := block_step 1846 W (by decide +kernel) 103511 188 18 9890
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK100
    have e : 103511 + 188 - 1 = 103698 := by norm_num
    rw [e] at h
    exact h
  have KK102 : Nat.primeCounting 103950 ≤ 9924 := by
    have h := block_step 1846 W (by decide +kernel) 103699 252 16 9908
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK101
    have e : 103699 + 252 - 1 = 103950 := by norm_num
    rw [e] at h
    exact h
  have KK103 : Nat.primeCounting 104146 ≤ 9946 := by
    have h := block_step 1846 W (by decide +kernel) 103951 196 22 9924
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK102
    have e : 103951 + 196 - 1 = 104146 := by norm_num
    rw [e] at h
    exact h
  have KK104 : Nat.primeCounting 104346 ≤ 9964 := by
    have h := block_step 1846 W (by decide +kernel) 104147 200 18 9946
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK103
    have e : 104147 + 200 - 1 = 104346 := by norm_num
    rw [e] at h
    exact h
  have KK105 : Nat.primeCounting 104550 ≤ 9981 := by
    have h := block_step 1846 W (by decide +kernel) 104347 204 17 9964
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK104
    have e : 104347 + 204 - 1 = 104550 := by norm_num
    rw [e] at h
    exact h
  have KK106 : Nat.primeCounting 104728 ≤ 9999 := by
    have h := block_step 1846 W (by decide +kernel) 104551 178 18 9981
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK105
    have e : 104551 + 178 - 1 = 104728 := by norm_num
    rw [e] at h
    exact h
  have KK107 : Nat.primeCounting 104910 ≤ 10015 := by
    have h := block_step 1846 W (by decide +kernel) 104729 182 16 9999
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK106
    have e : 104729 + 182 - 1 = 104910 := by norm_num
    rw [e] at h
    exact h
  have KK108 : Nat.primeCounting 105106 ≤ 10030 := by
    have h := block_step 1846 W (by decide +kernel) 104911 196 15 10015
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK107
    have e : 104911 + 196 - 1 = 105106 := by norm_num
    rw [e] at h
    exact h
  have KK109 : Nat.primeCounting 105330 ≤ 10047 := by
    have h := block_step 1846 W (by decide +kernel) 105107 224 17 10030
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK108
    have e : 105107 + 224 - 1 = 105330 := by norm_num
    rw [e] at h
    exact h
  have KK110 : Nat.primeCounting 105526 ≤ 10067 := by
    have h := block_step 1846 W (by decide +kernel) 105331 196 20 10047
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK109
    have e : 105331 + 196 - 1 = 105526 := by norm_num
    rw [e] at h
    exact h
  have KK111 : Nat.primeCounting 105726 ≤ 10084 := by
    have h := block_step 1846 W (by decide +kernel) 105527 200 17 10067
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK110
    have e : 105527 + 200 - 1 = 105726 := by norm_num
    rw [e] at h
    exact h
  have KK112 : Nat.primeCounting 105966 ≤ 10101 := by
    have h := block_step 1846 W (by decide +kernel) 105727 240 17 10084
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK111
    have e : 105727 + 240 - 1 = 105966 := by norm_num
    rw [e] at h
    exact h
  have KK113 : Nat.primeCounting 106216 ≤ 10122 := by
    have h := block_step 1846 W (by decide +kernel) 105967 250 21 10101
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK112
    have e : 105967 + 250 - 1 = 106216 := by norm_num
    rw [e] at h
    exact h
  have KK114 : Nat.primeCounting 106416 ≤ 10144 := by
    have h := block_step 1846 W (by decide +kernel) 106217 200 22 10122
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK113
    have e : 106217 + 200 - 1 = 106416 := by norm_num
    rw [e] at h
    exact h
  have KK115 : Nat.primeCounting 106649 ≤ 10162 := by
    have h := block_step 1846 W (by decide +kernel) 106417 233 18 10144
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK114
    have e : 106417 + 233 - 1 = 106649 := by norm_num
    rw [e] at h
    exact h
  have KK116 : Nat.primeCounting 106852 ≤ 10182 := by
    have h := block_step 1846 W (by decide +kernel) 106650 203 20 10162
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK115
    have e : 106650 + 203 - 1 = 106852 := by norm_num
    rw [e] at h
    exact h
  have KK117 : Nat.primeCounting 107052 ≤ 10200 := by
    have h := block_step 1846 W (by decide +kernel) 106853 200 18 10182
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK116
    have e : 106853 + 200 - 1 = 107052 := by norm_num
    rw [e] at h
    exact h
  have KK118 : Nat.primeCounting 107242 ≤ 10217 := by
    have h := block_step 1846 W (by decide +kernel) 107053 190 17 10200
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK117
    have e : 107053 + 190 - 1 = 107242 := by norm_num
    rw [e] at h
    exact h
  have KK119 : Nat.primeCounting 107481 ≤ 10234 := by
    have h := block_step 1846 W (by decide +kernel) 107243 239 17 10217
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK118
    have e : 107243 + 239 - 1 = 107481 := by norm_num
    rw [e] at h
    exact h
  have KK120 : Nat.primeCounting 107772 ≤ 10254 := by
    have h := block_step 1846 W (by decide +kernel) 107482 291 20 10234
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK119
    have e : 107482 + 291 - 1 = 107772 := by norm_num
    rw [e] at h
    exact h
  have KK121 : Nat.primeCounting 108040 ≤ 10279 := by
    have h := block_step 1846 W (by decide +kernel) 107773 268 25 10254
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK120
    have e : 107773 + 268 - 1 = 108040 := by norm_num
    rw [e] at h
    exact h
  have KK122 : Nat.primeCounting 108292 ≤ 10303 := by
    have h := block_step 1846 W (by decide +kernel) 108041 252 24 10279
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK121
    have e : 108041 + 252 - 1 = 108292 := by norm_num
    rw [e] at h
    exact h
  have KK123 : Nat.primeCounting 108556 ≤ 10325 := by
    have h := block_step 1846 W (by decide +kernel) 108293 264 22 10303
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK122
    have e : 108293 + 264 - 1 = 108556 := by norm_num
    rw [e] at h
    exact h
  have KK124 : Nat.primeCounting 108868 ≤ 10347 := by
    have h := block_step 1846 W (by decide +kernel) 108557 312 22 10325
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK123
    have e : 108557 + 312 - 1 = 108868 := by norm_num
    rw [e] at h
    exact h
  have KK125 : Nat.primeCounting 109132 ≤ 10375 := by
    have h := block_step 1846 W (by decide +kernel) 108869 264 28 10347
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK124
    have e : 108869 + 264 - 1 = 109132 := by norm_num
    rw [e] at h
    exact h
  have KK126 : Nat.primeCounting 109386 ≤ 10398 := by
    have h := block_step 1846 W (by decide +kernel) 109133 254 23 10375
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK125
    have e : 109133 + 254 - 1 = 109386 := by norm_num
    rw [e] at h
    exact h
  have KK127 : Nat.primeCounting 109608 ≤ 10420 := by
    have h := block_step 1846 W (by decide +kernel) 109387 222 22 10398
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK126
    have e : 109387 + 222 - 1 = 109608 := by norm_num
    rw [e] at h
    exact h
  have KK128 : Nat.primeCounting 109848 ≤ 10440 := by
    have h := block_step 1846 W (by decide +kernel) 109609 240 20 10420
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK127
    have e : 109609 + 240 - 1 = 109848 := by norm_num
    rw [e] at h
    exact h
  have KK129 : Nat.primeCounting 110091 ≤ 10461 := by
    have h := block_step 1846 W (by decide +kernel) 109849 243 21 10440
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK128
    have e : 109849 + 243 - 1 = 110091 := by norm_num
    rw [e] at h
    exact h
  have KK130 : Nat.primeCounting 110436 ≤ 10481 := by
    have h := block_step 1846 W (by decide +kernel) 110092 345 20 10461
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK129
    have e : 110092 + 345 - 1 = 110436 := by norm_num
    rw [e] at h
    exact h
  have KK131 : Nat.primeCounting 110748 ≤ 10511 := by
    have h := block_step 1846 W (by decide +kernel) 110437 312 30 10481
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK130
    have e : 110437 + 312 - 1 = 110748 := by norm_num
    rw [e] at h
    exact h
  have KK132 : Nat.primeCounting 111042 ≤ 10538 := by
    have h := block_step 1846 W (by decide +kernel) 110749 294 27 10511
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK131
    have e : 110749 + 294 - 1 = 111042 := by norm_num
    rw [e] at h
    exact h
  have KK133 : Nat.primeCounting 111346 ≤ 10564 := by
    have h := block_step 1846 W (by decide +kernel) 111043 304 26 10538
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK132
    have e : 111043 + 304 - 1 = 111346 := by norm_num
    rw [e] at h
    exact h
  have KK134 : Nat.primeCounting 111666 ≤ 10590 := by
    have h := block_step 1846 W (by decide +kernel) 111347 320 26 10564
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK133
    have e : 111347 + 320 - 1 = 111666 := by norm_num
    rw [e] at h
    exact h
  have KK135 : Nat.primeCounting 111976 ≤ 10618 := by
    have h := block_step 1846 W (by decide +kernel) 111667 310 28 10590
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK134
    have e : 111667 + 310 - 1 = 111976 := by norm_num
    rw [e] at h
    exact h
  have KK136 : Nat.primeCounting 112278 ≤ 10645 := by
    have h := block_step 1846 W (by decide +kernel) 111977 302 27 10618
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK135
    have e : 111977 + 302 - 1 = 112278 := by norm_num
    rw [e] at h
    exact h
  have KK137 : Nat.primeCounting 112600 ≤ 10671 := by
    have h := block_step 1846 W (by decide +kernel) 112279 322 26 10645
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK136
    have e : 112279 + 322 - 1 = 112600 := by norm_num
    rw [e] at h
    exact h
  have KK138 : Nat.primeCounting 112978 ≤ 10699 := by
    have h := block_step 1846 W (by decide +kernel) 112601 378 28 10671
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK137
    have e : 112601 + 378 - 1 = 112978 := by norm_num
    rw [e] at h
    exact h
  have KK139 : Nat.primeCounting 113235 ≤ 10733 := by
    have h := block_step 1846 W (by decide +kernel) 112979 257 34 10699
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK138
    have e : 112979 + 257 - 1 = 113235 := by norm_num
    rw [e] at h
    exact h
  have KK140 : Nat.primeCounting 113556 ≤ 10754 := by
    have h := block_step 1846 W (by decide +kernel) 113236 321 21 10733
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK139
    have e : 113236 + 321 - 1 = 113556 := by norm_num
    rw [e] at h
    exact h
  have KK141 : Nat.primeCounting 113932 ≤ 10782 := by
    have h := block_step 1846 W (by decide +kernel) 113557 376 28 10754
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK140
    have e : 113557 + 376 - 1 = 113932 := by norm_num
    rw [e] at h
    exact h
  have KK142 : Nat.primeCounting 114290 ≤ 10815 := by
    have h := block_step 1846 W (by decide +kernel) 113933 358 33 10782
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK141
    have e : 113933 + 358 - 1 = 114290 := by norm_num
    rw [e] at h
    exact h
  have KK143 : Nat.primeCounting 114678 ≤ 10845 := by
    have h := block_step 1846 W (by decide +kernel) 114291 388 30 10815
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK142
    have e : 114291 + 388 - 1 = 114678 := by norm_num
    rw [e] at h
    exact h
  have KK144 : Nat.primeCounting 115098 ≤ 10879 := by
    have h := block_step 1846 W (by decide +kernel) 114679 420 34 10845
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK143
    have e : 114679 + 420 - 1 = 115098 := by norm_num
    rw [e] at h
    exact h
  have KK145 : Nat.primeCounting 115546 ≤ 10915 := by
    have h := block_step 1846 W (by decide +kernel) 115099 448 36 10879
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK144
    have e : 115099 + 448 - 1 = 115546 := by norm_num
    rw [e] at h
    exact h
  have KK146 : Nat.primeCounting 115890 ≤ 10955 := by
    have h := block_step 1846 W (by decide +kernel) 115547 344 40 10915
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK145
    have e : 115547 + 344 - 1 = 115890 := by norm_num
    rw [e] at h
    exact h
  have KK147 : Nat.primeCounting 116268 ≤ 10984 := by
    have h := block_step 1846 W (by decide +kernel) 115891 378 29 10955
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK146
    have e : 115891 + 378 - 1 = 116268 := by norm_num
    rw [e] at h
    exact h
  have KK148 : Nat.primeCounting 116688 ≤ 11017 := by
    have h := block_step 1846 W (by decide +kernel) 116269 420 33 10984
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK147
    have e : 116269 + 420 - 1 = 116688 := by norm_num
    rw [e] at h
    exact h
  have KK149 : Nat.primeCounting 117108 ≤ 11053 := by
    have h := block_step 1846 W (by decide +kernel) 116689 420 36 11017
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK148
    have e : 116689 + 420 - 1 = 117108 := by norm_num
    rw [e] at h
    exact h
  have KK150 : Nat.primeCounting 117528 ≤ 11089 := by
    have h := block_step 1846 W (by decide +kernel) 117109 420 36 11053
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK149
    have e : 117109 + 420 - 1 = 117528 := by norm_num
    rw [e] at h
    exact h
  have KK151 : Nat.primeCounting 117910 ≤ 11126 := by
    have h := block_step 1846 W (by decide +kernel) 117529 382 37 11089
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK150
    have e : 117529 + 382 - 1 = 117910 := by norm_num
    rw [e] at h
    exact h
  have KK152 : Nat.primeCounting 118342 ≤ 11159 := by
    have h := block_step 1846 W (by decide +kernel) 117911 432 33 11126
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK151
    have e : 117911 + 432 - 1 = 118342 := by norm_num
    rw [e] at h
    exact h
  have KK153 : Nat.primeCounting 118786 ≤ 11196 := by
    have h := block_step 1846 W (by decide +kernel) 118343 444 37 11159
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK152
    have e : 118343 + 444 - 1 = 118786 := by norm_num
    rw [e] at h
    exact h
  have KK154 : Nat.primeCounting 119232 ≤ 11234 := by
    have h := block_step 1846 W (by decide +kernel) 118787 446 38 11196
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK153
    have e : 118787 + 446 - 1 = 119232 := by norm_num
    rw [e] at h
    exact h
  have KK155 : Nat.primeCounting 119700 ≤ 11273 := by
    have h := block_step 1846 W (by decide +kernel) 119233 468 39 11234
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK154
    have e : 119233 + 468 - 1 = 119700 := by norm_num
    rw [e] at h
    exact h
  have KK156 : Nat.primeCounting 120156 ≤ 11313 := by
    have h := block_step 1846 W (by decide +kernel) 119701 456 40 11273
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK155
    have e : 119701 + 456 - 1 = 120156 := by norm_num
    rw [e] at h
    exact h
  have KK157 : Nat.primeCounting 120646 ≤ 11352 := by
    have h := block_step 1846 W (by decide +kernel) 120157 490 39 11313
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK156
    have e : 120157 + 490 - 1 = 120646 := by norm_num
    rw [e] at h
    exact h
  have KK158 : Nat.primeCounting 121060 ≤ 11395 := by
    have h := block_step 1846 W (by decide +kernel) 120647 414 43 11352
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK157
    have e : 120647 + 414 - 1 = 121060 := by norm_num
    rw [e] at h
    exact h
  have KK159 : Nat.primeCounting 121468 ≤ 11431 := by
    have h := block_step 1846 W (by decide +kernel) 121061 408 36 11395
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK158
    have e : 121061 + 408 - 1 = 121468 := by norm_num
    rw [e] at h
    exact h
  have KK160 : Nat.primeCounting 121920 ≤ 11466 := by
    have h := block_step 1846 W (by decide +kernel) 121469 452 35 11431
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK159
    have e : 121469 + 452 - 1 = 121920 := by norm_num
    rw [e] at h
    exact h
  have KK161 : Nat.primeCounting 122322 ≤ 11506 := by
    have h := block_step 1846 W (by decide +kernel) 121921 402 40 11466
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK160
    have e : 121921 + 402 - 1 = 122322 := by norm_num
    rw [e] at h
    exact h
  have KK162 : Nat.primeCounting 122740 ≤ 11540 := by
    have h := block_step 1846 W (by decide +kernel) 122323 418 34 11506
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK161
    have e : 122323 + 418 - 1 = 122740 := by norm_num
    rw [e] at h
    exact h
  have KK163 : Nat.primeCounting 123168 ≤ 11576 := by
    have h := block_step 1846 W (by decide +kernel) 122741 428 36 11540
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK162
    have e : 122741 + 428 - 1 = 123168 := by norm_num
    rw [e] at h
    exact h
  have KK164 : Nat.primeCounting 123582 ≤ 11613 := by
    have h := block_step 1846 W (by decide +kernel) 123169 414 37 11576
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK163
    have e : 123169 + 414 - 1 = 123582 := by norm_num
    rw [e] at h
    exact h
  have KK165 : Nat.primeCounting 123988 ≤ 11649 := by
    have h := block_step 1846 W (by decide +kernel) 123583 406 36 11613
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK164
    have e : 123583 + 406 - 1 = 123988 := by norm_num
    rw [e] at h
    exact h
  have KK166 : Nat.primeCounting 124426 ≤ 11684 := by
    have h := block_step 1846 W (by decide +kernel) 123989 438 35 11649
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK165
    have e : 123989 + 438 - 1 = 124426 := by norm_num
    rw [e] at h
    exact h
  have KK167 : Nat.primeCounting 124822 ≤ 11722 := by
    have h := block_step 1846 W (by decide +kernel) 124427 396 38 11684
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK166
    have e : 124427 + 396 - 1 = 124822 := by norm_num
    rw [e] at h
    exact h
  have KK168 : Nat.primeCounting 125260 ≤ 11756 := by
    have h := block_step 1846 W (by decide +kernel) 124823 438 34 11722
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK167
    have e : 124823 + 438 - 1 = 125260 := by norm_num
    rw [e] at h
    exact h
  have KK169 : Nat.primeCounting 125692 ≤ 11793 := by
    have h := block_step 1846 W (by decide +kernel) 125261 432 37 11756
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK168
    have e : 125261 + 432 - 1 = 125692 := by norm_num
    rw [e] at h
    exact h
  have KK170 : Nat.primeCounting 126126 ≤ 11831 := by
    have h := block_step 1846 W (by decide +kernel) 125693 434 38 11793
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK169
    have e : 125693 + 434 - 1 = 126126 := by norm_num
    rw [e] at h
    exact h
  have KK171 : Nat.primeCounting 126550 ≤ 11868 := by
    have h := block_step 1846 W (by decide +kernel) 126127 424 37 11831
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK170
    have e : 126127 + 424 - 1 = 126550 := by norm_num
    rw [e] at h
    exact h
  have KK172 : Nat.primeCounting 127050 ≤ 11904 := by
    have h := block_step 1846 W (by decide +kernel) 126551 500 36 11868
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK171
    have e : 126551 + 500 - 1 = 127050 := by norm_num
    rw [e] at h
    exact h
  have KK173 : Nat.primeCounting 127596 ≤ 11947 := by
    have h := block_step 1846 W (by decide +kernel) 127051 546 43 11904
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK172
    have e : 127051 + 546 - 1 = 127596 := by norm_num
    rw [e] at h
    exact h
  have KK174 : Nat.primeCounting 128118 ≤ 11994 := by
    have h := block_step 1846 W (by decide +kernel) 127597 522 47 11947
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK173
    have e : 127597 + 522 - 1 = 128118 := by norm_num
    rw [e] at h
    exact h
  have KK175 : Nat.primeCounting 128598 ≤ 12039 := by
    have h := block_step 1846 W (by decide +kernel) 128119 480 45 11994
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK174
    have e : 128119 + 480 - 1 = 128598 := by norm_num
    rw [e] at h
    exact h
  have KK176 : Nat.primeCounting 129048 ≤ 12080 := by
    have h := block_step 1846 W (by decide +kernel) 128599 450 41 12039
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK175
    have e : 128599 + 450 - 1 = 129048 := by norm_num
    rw [e] at h
    exact h
  have KK177 : Nat.primeCounting 129498 ≤ 12119 := by
    have h := block_step 1846 W (by decide +kernel) 129049 450 39 12080
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK176
    have e : 129049 + 450 - 1 = 129498 := by norm_num
    rw [e] at h
    exact h
  have KK178 : Nat.primeCounting 129970 ≤ 12158 := by
    have h := block_step 1846 W (by decide +kernel) 129499 472 39 12119
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK177
    have e : 129499 + 472 - 1 = 129970 := by norm_num
    rw [e] at h
    exact h
  have KK179 : Nat.primeCounting 130438 ≤ 12198 := by
    have h := block_step 1846 W (by decide +kernel) 129971 468 40 12158
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK178
    have e : 129971 + 468 - 1 = 130438 := by norm_num
    rw [e] at h
    exact h
  have KK180 : Nat.primeCounting 130926 ≤ 12238 := by
    have h := block_step 1846 W (by decide +kernel) 130439 488 40 12198
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK179
    have e : 130439 + 488 - 1 = 130926 := by norm_num
    rw [e] at h
    exact h
  have KK181 : Nat.primeCounting 131448 ≤ 12280 := by
    have h := block_step 1846 W (by decide +kernel) 130927 522 42 12238
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK180
    have e : 130927 + 522 - 1 = 131448 := by norm_num
    rw [e] at h
    exact h
  have KK182 : Nat.primeCounting 131958 ≤ 12325 := by
    have h := block_step 1846 W (by decide +kernel) 131449 510 45 12280
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK181
    have e : 131449 + 510 - 1 = 131958 := by norm_num
    rw [e] at h
    exact h
  have KK183 : Nat.primeCounting 132522 ≤ 12368 := by
    have h := block_step 1846 W (by decide +kernel) 131959 564 43 12325
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK182
    have e : 131959 + 564 - 1 = 132522 := by norm_num
    rw [e] at h
    exact h
  have KK184 : Nat.primeCounting 133050 ≤ 12417 := by
    have h := block_step 1846 W (by decide +kernel) 132523 528 49 12368
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK183
    have e : 132523 + 528 - 1 = 133050 := by norm_num
    rw [e] at h
    exact h
  have KK185 : Nat.primeCounting 133570 ≤ 12462 := by
    have h := block_step 1846 W (by decide +kernel) 133051 520 45 12417
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK184
    have e : 133051 + 520 - 1 = 133570 := by norm_num
    rw [e] at h
    exact h
  have KK186 : Nat.primeCounting 134128 ≤ 12506 := by
    have h := block_step 1846 W (by decide +kernel) 133571 558 44 12462
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK185
    have e : 133571 + 558 - 1 = 134128 := by norm_num
    rw [e] at h
    exact h
  have KK187 : Nat.primeCounting 134706 ≤ 12554 := by
    have h := block_step 1846 W (by decide +kernel) 134129 578 48 12506
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK186
    have e : 134129 + 578 - 1 = 134706 := by norm_num
    rw [e] at h
    exact h
  have KK188 : Nat.primeCounting 135318 ≤ 12603 := by
    have h := block_step 1846 W (by decide +kernel) 134707 612 49 12554
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK187
    have e : 134707 + 612 - 1 = 135318 := by norm_num
    rw [e] at h
    exact h
  have KK189 : Nat.primeCounting 135886 ≤ 12656 := by
    have h := block_step 1846 W (by decide +kernel) 135319 568 53 12603
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK188
    have e : 135319 + 568 - 1 = 135886 := by norm_num
    rw [e] at h
    exact h
  have KK190 : Nat.primeCounting 136420 ≤ 12705 := by
    have h := block_step 1846 W (by decide +kernel) 135887 534 49 12656
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK189
    have e : 135887 + 534 - 1 = 136420 := by norm_num
    rw [e] at h
    exact h
  have KK191 : Nat.primeCounting 136942 ≤ 12751 := by
    have h := block_step 1846 W (by decide +kernel) 136421 522 46 12705
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK190
    have e : 136421 + 522 - 1 = 136942 := by norm_num
    rw [e] at h
    exact h
  have KK192 : Nat.primeCounting 137442 ≤ 12796 := by
    have h := block_step 1846 W (by decide +kernel) 136943 500 45 12751
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK191
    have e : 136943 + 500 - 1 = 137442 := by norm_num
    rw [e] at h
    exact h
  have KK193 : Nat.primeCounting 137982 ≤ 12838 := by
    have h := block_step 1846 W (by decide +kernel) 137443 540 42 12796
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK192
    have e : 137443 + 540 - 1 = 137982 := by norm_num
    rw [e] at h
    exact h
  have KK194 : Nat.primeCounting 138496 ≤ 12884 := by
    have h := block_step 1846 W (by decide +kernel) 137983 514 46 12838
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK193
    have e : 137983 + 514 - 1 = 138496 := by norm_num
    rw [e] at h
    exact h
  have KK195 : Nat.primeCounting 139066 ≤ 12928 := by
    have h := block_step 1846 W (by decide +kernel) 138497 570 44 12884
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK194
    have e : 138497 + 570 - 1 = 139066 := by norm_num
    rw [e] at h
    exact h
  have KK196 : Nat.primeCounting 139626 ≤ 12977 := by
    have h := block_step 1846 W (by decide +kernel) 139067 560 49 12928
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK195
    have e : 139067 + 560 - 1 = 139626 := by norm_num
    rw [e] at h
    exact h
  have KK197 : Nat.primeCounting 140206 ≤ 13024 := by
    have h := block_step 1846 W (by decide +kernel) 139627 580 47 12977
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK196
    have e : 139627 + 580 - 1 = 140206 := by norm_num
    rw [e] at h
    exact h
  have KK198 : Nat.primeCounting 140740 ≤ 13074 := by
    have h := block_step 1846 W (by decide +kernel) 140207 534 50 13024
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK197
    have e : 140207 + 534 - 1 = 140740 := by norm_num
    rw [e] at h
    exact h
  have KK199 : Nat.primeCounting 141276 ≤ 13120 := by
    have h := block_step 1846 W (by decide +kernel) 140741 536 46 13074
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK198
    have e : 140741 + 536 - 1 = 141276 := by norm_num
    rw [e] at h
    exact h
  have KK200 : Nat.primeCounting 141792 ≤ 13166 := by
    have h := block_step 1846 W (by decide +kernel) 141277 516 46 13120
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK199
    have e : 141277 + 516 - 1 = 141792 := by norm_num
    rw [e] at h
    exact h
  have KK201 : Nat.primeCounting 142318 ≤ 13210 := by
    have h := block_step 1846 W (by decide +kernel) 141793 526 44 13166
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK200
    have e : 141793 + 526 - 1 = 142318 := by norm_num
    rw [e] at h
    exact h
  have KK202 : Nat.primeCounting 142873 ≤ 13255 := by
    have h := block_step 1846 W (by decide +kernel) 142319 555 45 13210
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK201
    have e : 142319 + 555 - 1 = 142873 := by norm_num
    rw [e] at h
    exact h
  have KK203 : Nat.primeCounting 143508 ≤ 13301 := by
    have h := block_step 1846 W (by decide +kernel) 142874 635 46 13255
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK202
    have e : 142874 + 635 - 1 = 143508 := by norm_num
    rw [e] at h
    exact h
  have KK204 : Nat.primeCounting 144172 ≤ 13355 := by
    have h := block_step 1846 W (by decide +kernel) 143509 664 54 13301
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK203
    have e : 143509 + 664 - 1 = 144172 := by norm_num
    rw [e] at h
    exact h
  have KK205 : Nat.primeCounting 144882 ≤ 13411 := by
    have h := block_step 1846 W (by decide +kernel) 144173 710 56 13355
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK204
    have e : 144173 + 710 - 1 = 144882 := by norm_num
    rw [e] at h
    exact h
  have KK206 : Nat.primeCounting 145600 ≤ 13472 := by
    have h := block_step 1846 W (by decide +kernel) 144883 718 61 13411
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK205
    have e : 144883 + 718 - 1 = 145600 := by norm_num
    rw [e] at h
    exact h
  have KK207 : Nat.primeCounting 146298 ≤ 13533 := by
    have h := block_step 1846 W (by decide +kernel) 145601 698 61 13472
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK206
    have e : 145601 + 698 - 1 = 146298 := by norm_num
    rw [e] at h
    exact h
  have KK208 : Nat.primeCounting 147028 ≤ 13592 := by
    have h := block_step 1846 W (by decide +kernel) 146299 730 59 13533
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK207
    have e : 146299 + 730 - 1 = 147028 := by norm_num
    rw [e] at h
    exact h
  have KK209 : Nat.primeCounting 147742 ≤ 13655 := by
    have h := block_step 1846 W (by decide +kernel) 147029 714 63 13592
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK208
    have e : 147029 + 714 - 1 = 147742 := by norm_num
    rw [e] at h
    exact h
  have KK210 : Nat.primeCounting 148516 ≤ 13715 := by
    have h := block_step 1846 W (by decide +kernel) 147743 774 60 13655
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK209
    have e : 147743 + 774 - 1 = 148516 := by norm_num
    rw [e] at h
    exact h
  have KK211 : Nat.primeCounting 149248 ≤ 13781 := by
    have h := block_step 1846 W (by decide +kernel) 148517 732 66 13715
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK210
    have e : 148517 + 732 - 1 = 149248 := by norm_num
    rw [e] at h
    exact h
  have KK212 : Nat.primeCounting 149938 ≤ 13843 := by
    have h := block_step 1846 W (by decide +kernel) 149249 690 62 13781
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK211
    have e : 149249 + 690 - 1 = 149938 := by norm_num
    rw [e] at h
    exact h
  have KK213 : Nat.primeCounting 150610 ≤ 13902 := by
    have h := block_step 1846 W (by decide +kernel) 149939 672 59 13843
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK212
    have e : 149939 + 672 - 1 = 150610 := by norm_num
    rw [e] at h
    exact h
  have KK214 : Nat.primeCounting 151302 ≤ 13959 := by
    have h := block_step 1846 W (by decide +kernel) 150611 692 57 13902
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK213
    have e : 150611 + 692 - 1 = 151302 := by norm_num
    rw [e] at h
    exact h
  have KK215 : Nat.primeCounting 151926 ≤ 14019 := by
    have h := block_step 1846 W (by decide +kernel) 151303 624 60 13959
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK214
    have e : 151303 + 624 - 1 = 151926 := by norm_num
    rw [e] at h
    exact h
  have KK216 : Nat.primeCounting 152566 ≤ 14071 := by
    have h := block_step 1846 W (by decide +kernel) 151927 640 52 14019
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK215
    have e : 151927 + 640 - 1 = 152566 := by norm_num
    rw [e] at h
    exact h
  have KK217 : Nat.primeCounting 153258 ≤ 14125 := by
    have h := block_step 1846 W (by decide +kernel) 152567 692 54 14071
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK216
    have e : 152567 + 692 - 1 = 153258 := by norm_num
    rw [e] at h
    exact h
  have KK218 : Nat.primeCounting 153948 ≤ 14184 := by
    have h := block_step 1846 W (by decide +kernel) 153259 690 59 14125
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK217
    have e : 153259 + 690 - 1 = 153948 := by norm_num
    rw [e] at h
    exact h
  have KK219 : Nat.primeCounting 154642 ≤ 14242 := by
    have h := block_step 1846 W (by decide +kernel) 153949 694 58 14184
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK218
    have e : 153949 + 694 - 1 = 154642 := by norm_num
    rw [e] at h
    exact h
  have KK220 : Nat.primeCounting 155370 ≤ 14301 := by
    have h := block_step 1846 W (by decide +kernel) 154643 728 59 14242
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK219
    have e : 154643 + 728 - 1 = 155370 := by norm_num
    rw [e] at h
    exact h
  have KK221 : Nat.primeCounting 156070 ≤ 14363 := by
    have h := block_step 1846 W (by decide +kernel) 155371 700 62 14301
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK220
    have e : 155371 + 700 - 1 = 156070 := by norm_num
    rw [e] at h
    exact h
  have KK222 : Nat.primeCounting 156832 ≤ 14422 := by
    have h := block_step 1846 W (by decide +kernel) 156071 762 59 14363
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK221
    have e : 156071 + 762 - 1 = 156832 := by norm_num
    rw [e] at h
    exact h
  have KK223 : Nat.primeCounting 157560 ≤ 14487 := by
    have h := block_step 1846 W (by decide +kernel) 156833 728 65 14422
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK222
    have e : 156833 + 728 - 1 = 157560 := by norm_num
    rw [e] at h
    exact h
  have KK224 : Nat.primeCounting 158358 ≤ 14548 := by
    have h := block_step 1846 W (by decide +kernel) 157561 798 61 14487
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK223
    have e : 157561 + 798 - 1 = 158358 := by norm_num
    rw [e] at h
    exact h
  have KK225 : Nat.primeCounting 159208 ≤ 14615 := by
    have h := block_step 1846 W (by decide +kernel) 158359 850 67 14548
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK224
    have e : 158359 + 850 - 1 = 159208 := by norm_num
    rw [e] at h
    exact h
  have KK226 : Nat.primeCounting 160032 ≤ 14687 := by
    have h := block_step 1846 W (by decide +kernel) 159209 824 72 14615
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK225
    have e : 159209 + 824 - 1 = 160032 := by norm_num
    rw [e] at h
    exact h
  have KK227 : Nat.primeCounting 160860 ≤ 14757 := by
    have h := block_step 1846 W (by decide +kernel) 160033 828 70 14687
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK226
    have e : 160033 + 828 - 1 = 160860 := by norm_num
    rw [e] at h
    exact h
  have KK228 : Nat.primeCounting 161730 ≤ 14826 := by
    have h := block_step 1846 W (by decide +kernel) 160861 870 69 14757
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK227
    have e : 160861 + 870 - 1 = 161730 := by norm_num
    rw [e] at h
    exact h
  have KK229 : Nat.primeCounting 162648 ≤ 14899 := by
    have h := block_step 1846 W (by decide +kernel) 161731 918 73 14826
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK228
    have e : 161731 + 918 - 1 = 162648 := by norm_num
    rw [e] at h
    exact h
  have KK230 : Nat.primeCounting 163566 ≤ 14977 := by
    have h := block_step 1846 W (by decide +kernel) 162649 918 78 14899
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK229
    have e : 162649 + 918 - 1 = 163566 := by norm_num
    rw [e] at h
    exact h
  have KK231 : Nat.primeCounting 164446 ≤ 15055 := by
    have h := block_step 1846 W (by decide +kernel) 163567 880 78 14977
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK230
    have e : 163567 + 880 - 1 = 164446 := by norm_num
    rw [e] at h
    exact h
  have KK232 : Nat.primeCounting 165456 ≤ 15128 := by
    have h := block_step 1846 W (by decide +kernel) 164447 1010 73 15055
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK231
    have e : 164447 + 1010 - 1 = 165456 := by norm_num
    rw [e] at h
    exact h
  have KK233 : Nat.primeCounting 166560 ≤ 15212 := by
    have h := block_step 1846 W (by decide +kernel) 165457 1104 84 15128
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK232
    have e : 165457 + 1104 - 1 = 166560 := by norm_num
    rw [e] at h
    exact h
  have KK234 : Nat.primeCounting 167596 ≤ 15306 := by
    have h := block_step 1846 W (by decide +kernel) 166561 1036 94 15212
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK233
    have e : 166561 + 1036 - 1 = 167596 := by norm_num
    rw [e] at h
    exact h
  have KK235 : Nat.primeCounting 168736 ≤ 15392 := by
    have h := block_step 1846 W (by decide +kernel) 167597 1140 86 15306
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK234
    have e : 167597 + 1140 - 1 = 168736 := by norm_num
    rw [e] at h
    exact h
  have KK236 : Nat.primeCounting 169912 ≤ 15488 := by
    have h := block_step 1846 W (by decide +kernel) 168737 1176 96 15392
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK235
    have e : 168737 + 1176 - 1 = 169912 := by norm_num
    rw [e] at h
    exact h
  have KK237 : Nat.primeCounting 171046 ≤ 15588 := by
    have h := block_step 1846 W (by decide +kernel) 169913 1134 100 15488
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK236
    have e : 169913 + 1134 - 1 = 171046 := by norm_num
    rw [e] at h
    exact h
  have KK238 : Nat.primeCounting 172212 ≤ 15683 := by
    have h := block_step 1846 W (by decide +kernel) 171047 1166 95 15588
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK237
    have e : 171047 + 1166 - 1 = 172212 := by norm_num
    rw [e] at h
    exact h
  have KK239 : Nat.primeCounting 173356 ≤ 15781 := by
    have h := block_step 1846 W (by decide +kernel) 172213 1144 98 15683
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK238
    have e : 172213 + 1144 - 1 = 173356 := by norm_num
    rw [e] at h
    exact h
  have KK240 : Nat.primeCounting 174526 ≤ 15877 := by
    have h := block_step 1846 W (by decide +kernel) 173357 1170 96 15781
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK239
    have e : 173357 + 1170 - 1 = 174526 := by norm_num
    rw [e] at h
    exact h
  have KK241 : Nat.primeCounting 175836 ≤ 15974 := by
    have h := block_step 1846 W (by decide +kernel) 174527 1310 97 15877
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK240
    have e : 174527 + 1310 - 1 = 175836 := by norm_num
    rw [e] at h
    exact h
  have KK242 : Nat.primeCounting 176988 ≤ 16085 := by
    have h := block_step 1846 W (by decide +kernel) 175837 1152 111 15974
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK241
    have e : 175837 + 1152 - 1 = 176988 := by norm_num
    rw [e] at h
    exact h
  have KK243 : Nat.primeCounting 178260 ≤ 16181 := by
    have h := block_step 1846 W (by decide +kernel) 176989 1272 96 16085
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK242
    have e : 176989 + 1272 - 1 = 178260 := by norm_num
    rw [e] at h
    exact h
  have KK244 : Nat.primeCounting 179460 ≤ 16288 := by
    have h := block_step 1846 W (by decide +kernel) 178261 1200 107 16181
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK243
    have e : 178261 + 1200 - 1 = 179460 := by norm_num
    rw [e] at h
    exact h
  have KK245 : Nat.primeCounting 180568 ≤ 16390 := by
    have h := block_step 1846 W (by decide +kernel) 179461 1108 102 16288
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK244
    have e : 179461 + 1108 - 1 = 180568 := by norm_num
    rw [e] at h
    exact h
  have KK246 : Nat.primeCounting 181890 ≤ 16481 := by
    have h := block_step 1846 W (by decide +kernel) 180569 1322 91 16390
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK245
    have e : 180569 + 1322 - 1 = 181890 := by norm_num
    rw [e] at h
    exact h
  have KK247 : Nat.primeCounting 183150 ≤ 16592 := by
    have h := block_step 1846 W (by decide +kernel) 181891 1260 111 16481
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK246
    have e : 181891 + 1260 - 1 = 183150 := by norm_num
    rw [e] at h
    exact h
  have KK248 : Nat.primeCounting 184440 ≤ 16697 := by
    have h := block_step 1846 W (by decide +kernel) 183151 1290 105 16592
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK247
    have e : 183151 + 1290 - 1 = 184440 := by norm_num
    rw [e] at h
    exact h
  have KK249 : Nat.primeCounting 185698 ≤ 16805 := by
    have h := block_step 1846 W (by decide +kernel) 184441 1258 108 16697
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK248
    have e : 184441 + 1258 - 1 = 185698 := by norm_num
    rw [e] at h
    exact h
  have KK250 : Nat.primeCounting 186888 ≤ 16911 := by
    have h := block_step 1846 W (by decide +kernel) 185699 1190 106 16805
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK249
    have e : 185699 + 1190 - 1 = 186888 := by norm_num
    rw [e] at h
    exact h
  have KK251 : Nat.primeCounting 188158 ≤ 17010 := by
    have h := block_step 1846 W (by decide +kernel) 186889 1270 99 16911
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK250
    have e : 186889 + 1270 - 1 = 188158 := by norm_num
    rw [e] at h
    exact h
  have KK252 : Nat.primeCounting 189432 ≤ 17116 := by
    have h := block_step 1846 W (by decide +kernel) 188159 1274 106 17010
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK251
    have e : 188159 + 1274 - 1 = 189432 := by norm_num
    rw [e] at h
    exact h
  have KK253 : Nat.primeCounting 190716 ≤ 17222 := by
    have h := block_step 1846 W (by decide +kernel) 189433 1284 106 17116
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK252
    have e : 189433 + 1284 - 1 = 190716 := by norm_num
    rw [e] at h
    exact h
  have KK254 : Nat.primeCounting 192036 ≤ 17329 := by
    have h := block_step 1846 W (by decide +kernel) 190717 1320 107 17222
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK253
    have e : 190717 + 1320 - 1 = 192036 := by norm_num
    rw [e] at h
    exact h
  have KK255 : Nat.primeCounting 193336 ≤ 17439 := by
    have h := block_step 1846 W (by decide +kernel) 192037 1300 110 17329
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK254
    have e : 192037 + 1300 - 1 = 193336 := by norm_num
    rw [e] at h
    exact h
  have KK256 : Nat.primeCounting 194706 ≤ 17547 := by
    have h := block_step 1846 W (by decide +kernel) 193337 1370 108 17439
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK255
    have e : 193337 + 1370 - 1 = 194706 := by norm_num
    rw [e] at h
    exact h
  have KK257 : Nat.primeCounting 196050 ≤ 17662 := by
    have h := block_step 1846 W (by decide +kernel) 194707 1344 115 17547
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK256
    have e : 194707 + 1344 - 1 = 196050 := by norm_num
    rw [e] at h
    exact h
  have KK258 : Nat.primeCounting 197418 ≤ 17773 := by
    have h := block_step 1846 W (by decide +kernel) 196051 1368 111 17662
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK257
    have e : 196051 + 1368 - 1 = 197418 := by norm_num
    rw [e] at h
    exact h
  have KK259 : Nat.primeCounting 198822 ≤ 17887 := by
    have h := block_step 1846 W (by decide +kernel) 197419 1404 114 17773
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK258
    have e : 197419 + 1404 - 1 = 198822 := by norm_num
    rw [e] at h
    exact h
  have KK260 : Nat.primeCounting 200236 ≤ 18004 := by
    have h := block_step 1846 W (by decide +kernel) 198823 1414 117 17887
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK259
    have e : 198823 + 1414 - 1 = 200236 := by norm_num
    rw [e] at h
    exact h
  have KK261 : Nat.primeCounting 201756 ≤ 18120 := by
    have h := block_step 1846 W (by decide +kernel) 200237 1520 116 18004
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK260
    have e : 200237 + 1520 - 1 = 201756 := by norm_num
    rw [e] at h
    exact h
  have KK262 : Nat.primeCounting 203310 ≤ 18246 := by
    have h := block_step 1846 W (by decide +kernel) 201757 1554 126 18120
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK261
    have e : 201757 + 1554 - 1 = 203310 := by norm_num
    rw [e] at h
    exact h
  have KK263 : Nat.primeCounting 204922 ≤ 18375 := by
    have h := block_step 1846 W (by decide +kernel) 203311 1612 129 18246
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK262
    have e : 203311 + 1612 - 1 = 204922 := by norm_num
    rw [e] at h
    exact h
  have KK264 : Nat.primeCounting 206476 ≤ 18509 := by
    have h := block_step 1846 W (by decide +kernel) 204923 1554 134 18375
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK263
    have e : 204923 + 1554 - 1 = 206476 := by norm_num
    rw [e] at h
    exact h
  have KK265 : Nat.primeCounting 208048 ≤ 18638 := by
    have h := block_step 1846 W (by decide +kernel) 206477 1572 129 18509
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK264
    have e : 206477 + 1572 - 1 = 208048 := by norm_num
    rw [e] at h
    exact h
  have KK266 : Nat.primeCounting 209578 ≤ 18769 := by
    have h := block_step 1846 W (by decide +kernel) 208049 1530 131 18638
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK265
    have e : 208049 + 1530 - 1 = 209578 := by norm_num
    rw [e] at h
    exact h
  have KK267 : Nat.primeCounting 211062 ≤ 18896 := by
    have h := block_step 1846 W (by decide +kernel) 209579 1484 127 18769
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK266
    have e : 209579 + 1484 - 1 = 211062 := by norm_num
    rw [e] at h
    exact h
  have KK268 : Nat.primeCounting 212626 ≤ 19018 := by
    have h := block_step 1846 W (by decide +kernel) 211063 1564 122 18896
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK267
    have e : 211063 + 1564 - 1 = 212626 := by norm_num
    rw [e] at h
    exact h
  have KK269 : Nat.primeCounting 214212 ≤ 19147 := by
    have h := block_step 1846 W (by decide +kernel) 212627 1586 129 19018
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK268
    have e : 212627 + 1586 - 1 = 214212 := by norm_num
    rw [e] at h
    exact h
  have KK270 : Nat.primeCounting 215898 ≤ 19278 := by
    have h := block_step 1846 W (by decide +kernel) 214213 1686 131 19147
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK269
    have e : 214213 + 1686 - 1 = 215898 := by norm_num
    rw [e] at h
    exact h
  have KK271 : Nat.primeCounting 217660 ≤ 19417 := by
    have h := block_step 1846 W (by decide +kernel) 215899 1762 139 19278
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK270
    have e : 215899 + 1762 - 1 = 217660 := by norm_num
    rw [e] at h
    exact h
  have KK272 : Nat.primeCounting 219450 ≤ 19562 := by
    have h := block_step 1846 W (by decide +kernel) 217661 1790 145 19417
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK271
    have e : 217661 + 1790 - 1 = 219450 := by norm_num
    rw [e] at h
    exact h
  have KK273 : Nat.primeCounting 221200 ≤ 19710 := by
    have h := block_step 1846 W (by decide +kernel) 219451 1750 148 19562
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK272
    have e : 219451 + 1750 - 1 = 221200 := by norm_num
    rw [e] at h
    exact h
  have KK274 : Nat.primeCounting 222976 ≤ 19854 := by
    have h := block_step 1846 W (by decide +kernel) 221201 1776 144 19710
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK273
    have e : 221201 + 1776 - 1 = 222976 := by norm_num
    rw [e] at h
    exact h
  have KK275 : Nat.primeCounting 224758 ≤ 20001 := by
    have h := block_step 1846 W (by decide +kernel) 222977 1782 147 19854
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK274
    have e : 222977 + 1782 - 1 = 224758 := by norm_num
    rw [e] at h
    exact h
  have KK276 : Nat.primeCounting 226570 ≤ 20147 := by
    have h := block_step 1846 W (by decide +kernel) 224759 1812 146 20001
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK275
    have e : 224759 + 1812 - 1 = 226570 := by norm_num
    rw [e] at h
    exact h
  have KK277 : Nat.primeCounting 228450 ≤ 20296 := by
    have h := block_step 1846 W (by decide +kernel) 226571 1880 149 20147
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK276
    have e : 226571 + 1880 - 1 = 228450 := by norm_num
    rw [e] at h
    exact h
  have KK278 : Nat.primeCounting 230188 ≤ 20452 := by
    have h := block_step 1846 W (by decide +kernel) 228451 1738 156 20296
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK277
    have e : 228451 + 1738 - 1 = 230188 := by norm_num
    rw [e] at h
    exact h
  have KK279 : Nat.primeCounting 231942 ≤ 20595 := by
    have h := block_step 1846 W (by decide +kernel) 230189 1754 143 20452
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK278
    have e : 230189 + 1754 - 1 = 231942 := by norm_num
    rw [e] at h
    exact h
  have KK280 : Nat.primeCounting 233916 ≤ 20738 := by
    have h := block_step 1846 W (by decide +kernel) 231943 1974 143 20595
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK279
    have e : 231943 + 1974 - 1 = 233916 := by norm_num
    rw [e] at h
    exact h
  have KK281 : Nat.primeCounting 235918 ≤ 20900 := by
    have h := block_step 1846 W (by decide +kernel) 233917 2002 162 20738
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK280
    have e : 233917 + 2002 - 1 = 235918 := by norm_num
    rw [e] at h
    exact h
  have KK282 : Nat.primeCounting 238092 ≤ 21063 := by
    have h := block_step 1846 W (by decide +kernel) 235919 2174 163 20900
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK281
    have e : 235919 + 2174 - 1 = 238092 := by norm_num
    rw [e] at h
    exact h
  have KK283 : Nat.primeCounting 240227 ≤ 21242 := by
    have h := block_step 1846 W (by decide +kernel) 238093 2135 179 21063
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK282
    have e : 238093 + 2135 - 1 = 240227 := by norm_num
    rw [e] at h
    exact h
  have KK284 : Nat.primeCounting 242376 ≤ 21417 := by
    have h := block_step 1846 W (by decide +kernel) 240228 2149 175 21242
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK283
    have e : 240228 + 2149 - 1 = 242376 := by norm_num
    rw [e] at h
    exact h
  have KK285 : Nat.primeCounting 244546 ≤ 21593 := by
    have h := block_step 1846 W (by decide +kernel) 242377 2170 176 21417
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK284
    have e : 242377 + 2170 - 1 = 244546 := by norm_num
    rw [e] at h
    exact h
  have KK286 : Nat.primeCounting 246712 ≤ 21770 := by
    have h := block_step 1846 W (by decide +kernel) 244547 2166 177 21593
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK285
    have e : 244547 + 2166 - 1 = 246712 := by norm_num
    rw [e] at h
    exact h
  have KK287 : Nat.primeCounting 248820 ≤ 21948 := by
    have h := block_step 1846 W (by decide +kernel) 246713 2108 178 21770
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK286
    have e : 246713 + 2108 - 1 = 248820 := by norm_num
    rw [e] at h
    exact h
  have KK288 : Nat.primeCounting 251062 ≤ 22120 := by
    have h := block_step 1846 W (by decide +kernel) 248821 2242 172 21948
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK287
    have e : 248821 + 2242 - 1 = 251062 := by norm_num
    rw [e] at h
    exact h
  have KK289 : Nat.primeCounting 253368 ≤ 22302 := by
    have h := block_step 1846 W (by decide +kernel) 251063 2306 182 22120
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK288
    have e : 251063 + 2306 - 1 = 253368 := by norm_num
    rw [e] at h
    exact h
  have KK290 : Nat.primeCounting 255616 ≤ 22491 := by
    have h := block_step 1846 W (by decide +kernel) 253369 2248 189 22302
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK289
    have e : 253369 + 2248 - 1 = 255616 := by norm_num
    rw [e] at h
    exact h
  have KK291 : Nat.primeCounting 257992 ≤ 22674 := by
    have h := block_step 1846 W (by decide +kernel) 255617 2376 183 22491
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK290
    have e : 255617 + 2376 - 1 = 257992 := by norm_num
    rw [e] at h
    exact h
  have KK292 : Nat.primeCounting 260418 ≤ 22867 := by
    have h := block_step 1846 W (by decide +kernel) 257993 2426 193 22674
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK291
    have e : 257993 + 2426 - 1 = 260418 := by norm_num
    rw [e] at h
    exact h
  have KK293 : Nat.primeCounting 262956 ≤ 23064 := by
    have h := block_step 1846 W (by decide +kernel) 260419 2538 197 22867
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK292
    have e : 260419 + 2538 - 1 = 262956 := by norm_num
    rw [e] at h
    exact h
  have KK294 : Nat.primeCounting 265512 ≤ 23271 := by
    have h := block_step 1846 W (by decide +kernel) 262957 2556 207 23064
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK293
    have e : 262957 + 2556 - 1 = 265512 := by norm_num
    rw [e] at h
    exact h
  have KK295 : Nat.primeCounting 267892 ≤ 23480 := by
    have h := block_step 1846 W (by decide +kernel) 265513 2380 209 23271
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK294
    have e : 265513 + 2380 - 1 = 267892 := by norm_num
    rw [e] at h
    exact h
  have KK296 : Nat.primeCounting 270343 ≤ 23674 := by
    have h := block_step 1846 W (by decide +kernel) 267893 2451 194 23480
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK295
    have e : 267893 + 2451 - 1 = 270343 := by norm_num
    rw [e] at h
    exact h
  have KK297 : Nat.primeCounting 272836 ≤ 23873 := by
    have h := block_step 1846 W (by decide +kernel) 270344 2493 199 23674
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK296
    have e : 270344 + 2493 - 1 = 272836 := by norm_num
    rw [e] at h
    exact h
  have KK298 : Nat.primeCounting 275452 ≤ 24074 := by
    have h := block_step 1846 W (by decide +kernel) 272837 2616 201 23873
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK297
    have e : 272837 + 2616 - 1 = 275452 := by norm_num
    rw [e] at h
    exact h
  have KK299 : Nat.primeCounting 278118 ≤ 24286 := by
    have h := block_step 1846 W (by decide +kernel) 275453 2666 212 24074
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK298
    have e : 275453 + 2666 - 1 = 278118 := by norm_num
    rw [e] at h
    exact h
  have KK300 : Nat.primeCounting 280858 ≤ 24502 := by
    have h := block_step 1846 W (by decide +kernel) 278119 2740 216 24286
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK299
    have e : 278119 + 2740 - 1 = 280858 := by norm_num
    rw [e] at h
    exact h
  have KK301 : Nat.primeCounting 283606 ≤ 24724 := by
    have h := block_step 1846 W (by decide +kernel) 280859 2748 222 24502
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK300
    have e : 280859 + 2748 - 1 = 283606 := by norm_num
    rw [e] at h
    exact h
  have KK302 : Nat.primeCounting 286452 ≤ 24946 := by
    have h := block_step 1846 W (by decide +kernel) 283607 2846 222 24724
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK301
    have e : 283607 + 2846 - 1 = 286452 := by norm_num
    rw [e] at h
    exact h
  have KK303 : Nat.primeCounting 289368 ≤ 25176 := by
    have h := block_step 1846 W (by decide +kernel) 286453 2916 230 24946
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK302
    have e : 286453 + 2916 - 1 = 289368 := by norm_num
    rw [e] at h
    exact h
  have KK304 : Nat.primeCounting 292366 ≤ 25412 := by
    have h := block_step 1846 W (by decide +kernel) 289369 2998 236 25176
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK303
    have e : 289369 + 2998 - 1 = 292366 := by norm_num
    rw [e] at h
    exact h
  have KK305 : Nat.primeCounting 295516 ≤ 25653 := by
    have h := block_step 1846 W (by decide +kernel) 292367 3150 241 25412
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK304
    have e : 292367 + 3150 - 1 = 295516 := by norm_num
    rw [e] at h
    exact h
  have KK306 : Nat.primeCounting 298798 ≤ 25906 := by
    have h := block_step 1846 W (by decide +kernel) 295517 3282 253 25653
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK305
    have e : 295517 + 3282 - 1 = 298798 := by norm_num
    rw [e] at h
    exact h
  have KK307 : Nat.primeCounting 302170 ≤ 26171 := by
    have h := block_step 1846 W (by decide +kernel) 298799 3372 265 25906
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK306
    have e : 298799 + 3372 - 1 = 302170 := by norm_num
    rw [e] at h
    exact h
  have KK308 : Nat.primeCounting 305419 ≤ 26444 := by
    have h := block_step 1846 W (by decide +kernel) 302171 3249 273 26171
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK307
    have e : 302171 + 3249 - 1 = 305419 := by norm_num
    rw [e] at h
    exact h
  have KK309 : Nat.primeCounting 308808 ≤ 26704 := by
    have h := block_step 1846 W (by decide +kernel) 305420 3389 260 26444
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK308
    have e : 305420 + 3389 - 1 = 308808 := by norm_num
    rw [e] at h
    exact h
  have KK310 : Nat.primeCounting 312310 ≤ 26977 := by
    have h := block_step 1846 W (by decide +kernel) 308809 3502 273 26704
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK309
    have e : 308809 + 3502 - 1 = 312310 := by norm_num
    rw [e] at h
    exact h
  have KK311 : Nat.primeCounting 315802 ≤ 27258 := by
    have h := block_step 1846 W (by decide +kernel) 312311 3492 281 26977
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK310
    have e : 312311 + 3492 - 1 = 315802 := by norm_num
    rw [e] at h
    exact h
  have KK312 : Nat.primeCounting 319200 ≤ 27540 := by
    have h := block_step 1846 W (by decide +kernel) 315803 3398 282 27258
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK311
    have e : 315803 + 3398 - 1 = 319200 := by norm_num
    rw [e] at h
    exact h
  have KK313 : Nat.primeCounting 322570 ≤ 27813 := by
    have h := block_step 1846 W (by decide +kernel) 319201 3370 273 27540
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK312
    have e : 319201 + 3370 - 1 = 322570 := by norm_num
    rw [e] at h
    exact h
  have KK314 : Nat.primeCounting 325929 ≤ 28084 := by
    have h := block_step 1846 W (by decide +kernel) 322571 3359 271 27813
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK313
    have e : 322571 + 3359 - 1 = 325929 := by norm_num
    rw [e] at h
    exact h
  have KK315 : Nat.primeCounting 329346 ≤ 28353 := by
    have h := block_step 1846 W (by decide +kernel) 325930 3417 269 28084
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK314
    have e : 325930 + 3417 - 1 = 329346 := by norm_num
    rw [e] at h
    exact h
  have KK316 : Nat.primeCounting 332850 ≤ 28626 := by
    have h := block_step 1846 W (by decide +kernel) 329347 3504 273 28353
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK315
    have e : 329347 + 3504 - 1 = 332850 := by norm_num
    rw [e] at h
    exact h
  have KK317 : Nat.primeCounting 336436 ≤ 28906 := by
    have h := block_step 1846 W (by decide +kernel) 332851 3586 280 28626
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK316
    have e : 332851 + 3586 - 1 = 336436 := by norm_num
    rw [e] at h
    exact h
  have KK318 : Nat.primeCounting 340102 ≤ 29192 := by
    have h := block_step 1846 W (by decide +kernel) 336437 3666 286 28906
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK317
    have e : 336437 + 3666 - 1 = 340102 := by norm_num
    rw [e] at h
    exact h
  have KK319 : Nat.primeCounting 343812 ≤ 29485 := by
    have h := block_step 1846 W (by decide +kernel) 340103 3710 293 29192
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK318
    have e : 340103 + 3710 - 1 = 343812 := by norm_num
    rw [e] at h
    exact h
  have KK320 : Nat.primeCounting 347562 ≤ 29781 := by
    have h := block_step 1846 W (by decide +kernel) 343813 3750 296 29485
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK319
    have e : 343813 + 3750 - 1 = 347562 := by norm_num
    rw [e] at h
    exact h
  have KK321 : Nat.primeCounting 351346 ≤ 30081 := by
    have h := block_step 1846 W (by decide +kernel) 347563 3784 300 29781
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK320
    have e : 347563 + 3784 - 1 = 351346 := by norm_num
    rw [e] at h
    exact h
  have KK322 : Nat.primeCounting 355048 ≤ 30383 := by
    have h := block_step 1846 W (by decide +kernel) 351347 3702 302 30081
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK321
    have e : 351347 + 3702 - 1 = 355048 := by norm_num
    rw [e] at h
    exact h
  have KK323 : Nat.primeCounting 358906 ≤ 30677 := by
    have h := block_step 1846 W (by decide +kernel) 355049 3858 294 30383
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK322
    have e : 355049 + 3858 - 1 = 358906 := by norm_num
    rw [e] at h
    exact h
  have KK324 : Nat.primeCounting 363038 ≤ 30983 := by
    have h := block_step 1846 W (by decide +kernel) 358907 4132 306 30677
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK323
    have e : 358907 + 4132 - 1 = 363038 := by norm_num
    rw [e] at h
    exact h
  have KK325 : Nat.primeCounting 367120 ≤ 31312 := by
    have h := block_step 1846 W (by decide +kernel) 363039 4082 329 30983
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK324
    have e : 363039 + 4082 - 1 = 367120 := by norm_num
    rw [e] at h
    exact h
  have KK326 : Nat.primeCounting 371508 ≤ 31634 := by
    have h := block_step 1846 W (by decide +kernel) 367121 4388 322 31312
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK325
    have e : 367121 + 4388 - 1 = 371508 := by norm_num
    rw [e] at h
    exact h
  have KK327 : Nat.primeCounting 375930 ≤ 31983 := by
    have h := block_step 1846 W (by decide +kernel) 371509 4422 349 31634
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK326
    have e : 371509 + 4422 - 1 = 375930 := by norm_num
    rw [e] at h
    exact h
  have KK328 : Nat.primeCounting 380446 ≤ 32333 := by
    have h := block_step 1846 W (by decide +kernel) 375931 4516 350 31983
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK327
    have e : 375931 + 4516 - 1 = 380446 := by norm_num
    rw [e] at h
    exact h
  have KK329 : Nat.primeCounting 385108 ≤ 32690 := by
    have h := block_step 1846 W (by decide +kernel) 380447 4662 357 32333
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK328
    have e : 380447 + 4662 - 1 = 385108 := by norm_num
    rw [e] at h
    exact h
  have KK330 : Nat.primeCounting 389940 ≤ 33059 := by
    have h := block_step 1846 W (by decide +kernel) 385109 4832 369 32690
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK329
    have e : 385109 + 4832 - 1 = 389940 := by norm_num
    rw [e] at h
    exact h
  have KK331 : Nat.primeCounting 394618 ≤ 33442 := by
    have h := block_step 1846 W (by decide +kernel) 389941 4678 383 33059
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK330
    have e : 389941 + 4678 - 1 = 394618 := by norm_num
    rw [e] at h
    exact h
  have KK332 : Nat.primeCounting 399408 ≤ 33812 := by
    have h := block_step 1846 W (by decide +kernel) 394619 4790 370 33442
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK331
    have e : 394619 + 4790 - 1 = 399408 := by norm_num
    rw [e] at h
    exact h
  have KK333 : Nat.primeCounting 404448 ≤ 34189 := by
    have h := block_step 1846 W (by decide +kernel) 399409 5040 377 33812
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK332
    have e : 399409 + 5040 - 1 = 404448 := by norm_num
    rw [e] at h
    exact h
  have KK334 : Nat.primeCounting 409710 ≤ 34585 := by
    have h := block_step 1846 W (by decide +kernel) 404449 5262 396 34189
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK333
    have e : 404449 + 5262 - 1 = 409710 := by norm_num
    rw [e] at h
    exact h
  have KK335 : Nat.primeCounting 414990 ≤ 35000 := by
    have h := block_step 1846 W (by decide +kernel) 409711 5280 415 34585
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK334
    have e : 409711 + 5280 - 1 = 414990 := by norm_num
    rw [e] at h
    exact h
  have KK336 : Nat.primeCounting 420348 ≤ 35416 := by
    have h := block_step 1846 W (by decide +kernel) 414991 5358 416 35000
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK335
    have e : 414991 + 5358 - 1 = 420348 := by norm_num
    rw [e] at h
    exact h
  have KK337 : Nat.primeCounting 425818 ≤ 35837 := by
    have h := block_step 1846 W (by decide +kernel) 420349 5470 421 35416
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK336
    have e : 420349 + 5470 - 1 = 425818 := by norm_num
    rw [e] at h
    exact h
  have KK338 : Nat.primeCounting 431368 ≤ 36267 := by
    have h := block_step 1846 W (by decide +kernel) 425819 5550 430 35837
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK337
    have e : 425819 + 5550 - 1 = 431368 := by norm_num
    rw [e] at h
    exact h
  have KK339 : Nat.primeCounting 436790 ≤ 36705 := by
    have h := block_step 1846 W (by decide +kernel) 431369 5422 438 36267
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK338
    have e : 431369 + 5422 - 1 = 436790 := by norm_num
    rw [e] at h
    exact h
  have KK340 : Nat.primeCounting 442446 ≤ 37129 := by
    have h := block_step 1846 W (by decide +kernel) 436791 5656 424 36705
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK339
    have e : 436791 + 5656 - 1 = 442446 := by norm_num
    rw [e] at h
    exact h
  have KK341 : Nat.primeCounting 448186 ≤ 37572 := by
    have h := block_step 1846 W (by decide +kernel) 442447 5740 443 37129
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK340
    have e : 442447 + 5740 - 1 = 448186 := by norm_num
    rw [e] at h
    exact h
  have KK342 : Nat.primeCounting 454182 ≤ 38021 := by
    have h := block_step 1846 W (by decide +kernel) 448187 5996 449 37572
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK341
    have e : 448187 + 5996 - 1 = 454182 := by norm_num
    rw [e] at h
    exact h
  have KK343 : Nat.primeCounting 460402 ≤ 38489 := by
    have h := block_step 1846 W (by decide +kernel) 454183 6220 468 38021
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK342
    have e : 454183 + 6220 - 1 = 460402 := by norm_num
    rw [e] at h
    exact h
  have KK344 : Nat.primeCounting 466852 ≤ 38974 := by
    have h := block_step 1846 W (by decide +kernel) 460403 6450 485 38489
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK343
    have e : 460403 + 6450 - 1 = 466852 := by norm_num
    rw [e] at h
    exact h
  have KK345 : Nat.primeCounting 473263 ≤ 39479 := by
    have h := block_step 1846 W (by decide +kernel) 466853 6411 505 38974
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK344
    have e : 466853 + 6411 - 1 = 473263 := by norm_num
    rw [e] at h
    exact h
  have KK346 : Nat.primeCounting 479628 ≤ 39980 := by
    have h := block_step 1846 W (by decide +kernel) 473264 6365 501 39479
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK345
    have e : 473264 + 6365 - 1 = 479628 := by norm_num
    rw [e] at h
    exact h
  have KK347 : Nat.primeCounting 486376 ≤ 40474 := by
    have h := block_step 1846 W (by decide +kernel) 479629 6748 494 39980
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK346
    have e : 479629 + 6748 - 1 = 486376 := by norm_num
    rw [e] at h
    exact h
  have KK348 : Nat.primeCounting 493132 ≤ 41000 := by
    have h := block_step 1846 W (by decide +kernel) 486377 6756 526 40474
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK347
    have e : 486377 + 6756 - 1 = 493132 := by norm_num
    rw [e] at h
    exact h
  have KK349 : Nat.primeCounting 499818 ≤ 41526 := by
    have h := block_step 1846 W (by decide +kernel) 493133 6686 526 41000
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK348
    have e : 493133 + 6686 - 1 = 499818 := by norm_num
    rw [e] at h
    exact h
  have KK350 : Nat.primeCounting 506698 ≤ 42045 := by
    have h := block_step 1846 W (by decide +kernel) 499819 6880 519 41526
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK349
    have e : 499819 + 6880 - 1 = 506698 := by norm_num
    rw [e] at h
    exact h
  have KK351 : Nat.primeCounting 513780 ≤ 42579 := by
    have h := block_step 1846 W (by decide +kernel) 506699 7082 534 42045
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK350
    have e : 506699 + 7082 - 1 = 513780 := by norm_num
    rw [e] at h
    exact h
  have KK352 : Nat.primeCounting 520942 ≤ 43128 := by
    have h := block_step 1846 W (by decide +kernel) 513781 7162 549 42579
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK351
    have e : 513781 + 7162 - 1 = 520942 := by norm_num
    rw [e] at h
    exact h
  have KK353 : Nat.primeCounting 528106 ≤ 43684 := by
    have h := block_step 1846 W (by decide +kernel) 520943 7164 556 43128
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK352
    have e : 520943 + 7164 - 1 = 528106 := by norm_num
    rw [e] at h
    exact h
  have KK354 : Nat.primeCounting 535588 ≤ 44237 := by
    have h := block_step 1846 W (by decide +kernel) 528107 7482 553 43684
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK353
    have e : 528107 + 7482 - 1 = 535588 := by norm_num
    rw [e] at h
    exact h
  have KK355 : Nat.primeCounting 543216 ≤ 44815 := by
    have h := block_step 1846 W (by decide +kernel) 535589 7628 578 44237
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK354
    have e : 535589 + 7628 - 1 = 543216 := by norm_num
    rw [e] at h
    exact h
  have KK356 : Nat.primeCounting 551038 ≤ 45404 := by
    have h := block_step 1846 W (by decide +kernel) 543217 7822 589 44815
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK355
    have e : 543217 + 7822 - 1 = 551038 := by norm_num
    rw [e] at h
    exact h
  have KK357 : Nat.primeCounting 559182 ≤ 46006 := by
    have h := block_step 1846 W (by decide +kernel) 551039 8144 602 45404
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK356
    have e : 551039 + 8144 - 1 = 559182 := by norm_num
    rw [e] at h
    exact h
  have KK358 : Nat.primeCounting 567600 ≤ 46633 := by
    have h := block_step 1846 W (by decide +kernel) 559183 8418 627 46006
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK357
    have e : 559183 + 8418 - 1 = 567600 := by norm_num
    rw [e] at h
    exact h
  have KK359 : Nat.primeCounting 576019 ≤ 47283 := by
    have h := block_step 1846 W (by decide +kernel) 567601 8419 650 46633
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK358
    have e : 567601 + 8419 - 1 = 576019 := by norm_num
    rw [e] at h
    exact h
  have KK360 : Nat.primeCounting 584608 ≤ 47930 := by
    have h := block_step 1846 W (by decide +kernel) 576020 8589 647 47283
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK359
    have e : 576020 + 8589 - 1 = 584608 := by norm_num
    rw [e] at h
    exact h
  have KK361 : Nat.primeCounting 593250 ≤ 48591 := by
    have h := block_step 1846 W (by decide +kernel) 584609 8642 661 47930
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK360
    have e : 584609 + 8642 - 1 = 593250 := by norm_num
    rw [e] at h
    exact h
  have KK362 : Nat.primeCounting 602086 ≤ 49254 := by
    have h := block_step 1846 W (by decide +kernel) 593251 8836 663 48591
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK361
    have e : 593251 + 8836 - 1 = 602086 := by norm_num
    rw [e] at h
    exact h
  have KK363 : Nat.primeCounting 610968 ≤ 49932 := by
    have h := block_step 1846 W (by decide +kernel) 602087 8882 678 49254
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK362
    have e : 602087 + 8882 - 1 = 610968 := by norm_num
    rw [e] at h
    exact h
  have KK364 : Nat.primeCounting 620002 ≤ 50612 := by
    have h := block_step 1846 W (by decide +kernel) 610969 9034 680 49932
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK363
    have e : 610969 + 9034 - 1 = 620002 := by norm_num
    rw [e] at h
    exact h
  have KK365 : Nat.primeCounting 629568 ≤ 51302 := by
    have h := block_step 1846 W (by decide +kernel) 620003 9566 690 50612
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK364
    have e : 620003 + 9566 - 1 = 629568 := by norm_num
    rw [e] at h
    exact h
  have KK366 : Nat.primeCounting 639450 ≤ 52032 := by
    have h := block_step 1846 W (by decide +kernel) 629569 9882 730 51302
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK365
    have e : 629569 + 9882 - 1 = 639450 := by norm_num
    rw [e] at h
    exact h
  have KK367 : Nat.primeCounting 649510 ≤ 52787 := by
    have h := block_step 1846 W (by decide +kernel) 639451 10060 755 52032
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK366
    have e : 639451 + 10060 - 1 = 649510 := by norm_num
    rw [e] at h
    exact h
  have KK368 : Nat.primeCounting 659862 ≤ 53553 := by
    have h := block_step 1846 W (by decide +kernel) 649511 10352 766 52787
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK367
    have e : 649511 + 10352 - 1 = 659862 := by norm_num
    rw [e] at h
    exact h
  have KK369 : Nat.primeCounting 670456 ≤ 54342 := by
    have h := block_step 1846 W (by decide +kernel) 659863 10594 789 53553
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK368
    have e : 659863 + 10594 - 1 = 670456 := by norm_num
    rw [e] at h
    exact h
  have KK370 : Nat.primeCounting 681126 ≤ 55149 := by
    have h := block_step 1846 W (by decide +kernel) 670457 10670 807 54342
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK369
    have e : 670457 + 10670 - 1 = 681126 := by norm_num
    rw [e] at h
    exact h
  have KK371 : Nat.primeCounting 692088 ≤ 55960 := by
    have h := block_step 1846 W (by decide +kernel) 681127 10962 811 55149
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK370
    have e : 681127 + 10962 - 1 = 692088 := by norm_num
    rw [e] at h
    exact h
  have KK372 : Nat.primeCounting 703308 ≤ 56792 := by
    have h := block_step 1846 W (by decide +kernel) 692089 11220 832 55960
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK371
    have e : 692089 + 11220 - 1 = 703308 := by norm_num
    rw [e] at h
    exact h
  have KK373 : Nat.primeCounting 714672 ≤ 57643 := by
    have h := block_step 1846 W (by decide +kernel) 703309 11364 851 56792
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK372
    have e : 703309 + 11364 - 1 = 714672 := by norm_num
    rw [e] at h
    exact h
  have KK374 : Nat.primeCounting 726220 ≤ 58505 := by
    have h := block_step 1846 W (by decide +kernel) 714673 11548 862 57643
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK373
    have e : 714673 + 11548 - 1 = 726220 := by norm_num
    rw [e] at h
    exact h
  have KK375 : Nat.primeCounting 737998 ≤ 59379 := by
    have h := block_step 1846 W (by decide +kernel) 726221 11778 874 58505
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK374
    have e : 726221 + 11778 - 1 = 737998 := by norm_num
    rw [e] at h
    exact h
  have KK376 : Nat.primeCounting 750436 ≤ 60267 := by
    have h := block_step 1846 W (by decide +kernel) 737999 12438 888 59379
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK375
    have e : 737999 + 12438 - 1 = 750436 := by norm_num
    rw [e] at h
    exact h
  have KK377 : Nat.primeCounting 763030 ≤ 61206 := by
    have h := block_step 1846 W (by decide +kernel) 750437 12594 939 60267
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK376
    have e : 750437 + 12594 - 1 = 763030 := by norm_num
    rw [e] at h
    exact h
  have KK378 : Nat.primeCounting 775806 ≤ 62157 := by
    have h := block_step 1846 W (by decide +kernel) 763031 12776 951 61206
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK377
    have e : 763031 + 12776 - 1 = 775806 := by norm_num
    rw [e] at h
    exact h
  have KK379 : Nat.primeCounting 788812 ≤ 63120 := by
    have h := block_step 1846 W (by decide +kernel) 775807 13006 963 62157
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK378
    have e : 775807 + 13006 - 1 = 788812 := by norm_num
    rw [e] at h
    exact h
  have KK380 : Nat.primeCounting 801958 ≤ 64099 := by
    have h := block_step 1846 W (by decide +kernel) 788813 13146 979 63120
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK379
    have e : 788813 + 13146 - 1 = 801958 := by norm_num
    rw [e] at h
    exact h
  have KK381 : Nat.primeCounting 815526 ≤ 65087 := by
    have h := block_step 1846 W (by decide +kernel) 801959 13568 988 64099
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK380
    have e : 801959 + 13568 - 1 = 815526 := by norm_num
    rw [e] at h
    exact h
  have KK382 : Nat.primeCounting 829186 ≤ 66106 := by
    have h := block_step 1846 W (by decide +kernel) 815527 13660 1019 65087
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK381
    have e : 815527 + 13660 - 1 = 829186 := by norm_num
    rw [e] at h
    exact h
  have KK383 : Nat.primeCounting 843298 ≤ 67130 := by
    have h := block_step 1846 W (by decide +kernel) 829187 14112 1024 66106
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK382
    have e : 829187 + 14112 - 1 = 843298 := by norm_num
    rw [e] at h
    exact h
  have KK384 : Nat.primeCounting 857820 ≤ 68186 := by
    have h := block_step 1846 W (by decide +kernel) 843299 14522 1056 67130
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK383
    have e : 843299 + 14522 - 1 = 857820 := by norm_num
    rw [e] at h
    exact h
  have KK385 : Nat.primeCounting 872452 ≤ 69274 := by
    have h := block_step 1846 W (by decide +kernel) 857821 14632 1088 68186
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK384
    have e : 857821 + 14632 - 1 = 872452 := by norm_num
    rw [e] at h
    exact h
  have KK386 : Nat.primeCounting 887449 ≤ 70368 := by
    have h := block_step 1846 W (by decide +kernel) 872453 14997 1094 69274
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK385
    have e : 872453 + 14997 - 1 = 887449 := by norm_num
    rw [e] at h
    exact h
  have KK387 : Nat.primeCounting 902962 ≤ 71486 := by
    have h := block_step 1846 W (by decide +kernel) 887450 15513 1118 70368
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK386
    have e : 887450 + 15513 - 1 = 902962 := by norm_num
    rw [e] at h
    exact h
  have KK388 : Nat.primeCounting 918750 ≤ 72643 := by
    have h := block_step 1846 W (by decide +kernel) 902963 15788 1157 71486
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK387
    have e : 902963 + 15788 - 1 = 918750 := by norm_num
    rw [e] at h
    exact h
  have KK389 : Nat.primeCounting 934810 ≤ 73819 := by
    have h := block_step 1846 W (by decide +kernel) 918751 16060 1176 72643
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK388
    have e : 918751 + 16060 - 1 = 934810 := by norm_num
    rw [e] at h
    exact h
  have KK390 : Nat.primeCounting 951388 ≤ 75013 := by
    have h := block_step 1846 W (by decide +kernel) 934811 16578 1194 73819
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK389
    have e : 934811 + 16578 - 1 = 951388 := by norm_num
    rw [e] at h
    exact h
  have KK391 : Nat.primeCounting 968502 ≤ 76244 := by
    have h := block_step 1846 W (by decide +kernel) 951389 17114 1231 75013
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK390
    have e : 951389 + 17114 - 1 = 968502 := by norm_num
    rw [e] at h
    exact h
  have KK392 : Nat.primeCounting 986238 ≤ 77512 := by
    have h := block_step 1846 W (by decide +kernel) 968503 17736 1268 76244
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK391
    have e : 968503 + 17736 - 1 = 986238 := by norm_num
    rw [e] at h
    exact h
  have KK393 : Nat.primeCounting 1004370 ≤ 78827 := by
    have h := block_step 1846 W (by decide +kernel) 986239 18132 1315 77512
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK392
    have e : 986239 + 18132 - 1 = 1004370 := by norm_num
    rw [e] at h
    exact h
  have KK394 : Nat.primeCounting 1022652 ≤ 80171 := by
    have h := block_step 1846 W (by decide +kernel) 1004371 18282 1344 78827
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK393
    have e : 1004371 + 18282 - 1 = 1022652 := by norm_num
    rw [e] at h
    exact h
  have KK395 : Nat.primeCounting 1041558 ≤ 81521 := by
    have h := block_step 1846 W (by decide +kernel) 1022653 18906 1350 80171
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK394
    have e : 1022653 + 18906 - 1 = 1041558 := by norm_num
    rw [e] at h
    exact h
  have KK396 : Nat.primeCounting 1061226 ≤ 82915 := by
    have h := block_step 1846 W (by decide +kernel) 1041559 19668 1394 81521
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK395
    have e : 1041559 + 19668 - 1 = 1061226 := by norm_num
    rw [e] at h
    exact h
  have KK397 : Nat.primeCounting 1081228 ≤ 84367 := by
    have h := block_step 1846 W (by decide +kernel) 1061227 20002 1452 82915
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK396
    have e : 1061227 + 20002 - 1 = 1081228 := by norm_num
    rw [e] at h
    exact h
  have KK398 : Nat.primeCounting 1101752 ≤ 85840 := by
    have h := block_step 1846 W (by decide +kernel) 1081229 20524 1473 84367
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK397
    have e : 1081229 + 20524 - 1 = 1101752 := by norm_num
    rw [e] at h
    exact h
  have KK399 : Nat.primeCounting 1122550 ≤ 87351 := by
    have h := block_step 1846 W (by decide +kernel) 1101753 20798 1511 85840
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK398
    have e : 1101753 + 20798 - 1 = 1122550 := by norm_num
    rw [e] at h
    exact h
  have KK400 : Nat.primeCounting 1144006 ≤ 88878 := by
    have h := block_step 1846 W (by decide +kernel) 1122551 21456 1527 87351
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK399
    have e : 1122551 + 21456 - 1 = 1144006 := by norm_num
    rw [e] at h
    exact h
  have KK401 : Nat.primeCounting 1165666 ≤ 90454 := by
    have h := block_step 1846 W (by decide +kernel) 1144007 21660 1576 88878
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK400
    have e : 1144007 + 21660 - 1 = 1165666 := by norm_num
    rw [e] at h
    exact h
  have KK402 : Nat.primeCounting 1187560 ≤ 92043 := by
    have h := block_step 1846 W (by decide +kernel) 1165667 21894 1589 90454
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK401
    have e : 1165667 + 21894 - 1 = 1187560 := by norm_num
    rw [e] at h
    exact h
  have KK403 : Nat.primeCounting 1210398 ≤ 93643 := by
    have h := block_step 1846 W (by decide +kernel) 1187561 22838 1600 92043
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK402
    have e : 1187561 + 22838 - 1 = 1210398 := by norm_num
    rw [e] at h
    exact h
  have KK404 : Nat.primeCounting 1233760 ≤ 95313 := by
    have h := block_step 1846 W (by decide +kernel) 1210399 23362 1670 93643
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK403
    have e : 1210399 + 23362 - 1 = 1233760 := by norm_num
    rw [e] at h
    exact h
  have KK405 : Nat.primeCounting 1257826 ≤ 97017 := by
    have h := block_step 1846 W (by decide +kernel) 1233761 24066 1704 95313
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK404
    have e : 1233761 + 24066 - 1 = 1257826 := by norm_num
    rw [e] at h
    exact h
  have KK406 : Nat.primeCounting 1282348 ≤ 98773 := by
    have h := block_step 1846 W (by decide +kernel) 1257827 24522 1756 97017
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK405
    have e : 1257827 + 24522 - 1 = 1282348 := by norm_num
    rw [e] at h
    exact h
  have KK407 : Nat.primeCounting 1307538 ≤ 100558 := by
    have h := block_step 1846 W (by decide +kernel) 1282349 25190 1785 98773
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK406
    have e : 1282349 + 25190 - 1 = 1307538 := by norm_num
    rw [e] at h
    exact h
  have KK408 : Nat.primeCounting 1333488 ≤ 102389 := by
    have h := block_step 1846 W (by decide +kernel) 1307539 25950 1831 100558
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK407
    have e : 1307539 + 25950 - 1 = 1333488 := by norm_num
    rw [e] at h
    exact h
  have KK409 : Nat.primeCounting 1360212 ≤ 104273 := by
    have h := block_step 1846 W (by decide +kernel) 1333489 26724 1884 102389
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK408
    have e : 1333489 + 26724 - 1 = 1360212 := by norm_num
    rw [e] at h
    exact h
  have KK410 : Nat.primeCounting 1387500 ≤ 106212 := by
    have h := block_step 1846 W (by decide +kernel) 1360213 27288 1939 104273
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK409
    have e : 1360213 + 27288 - 1 = 1387500 := by norm_num
    rw [e] at h
    exact h
  have KK411 : Nat.primeCounting 1415590 ≤ 108189 := by
    have h := block_step 1846 W (by decide +kernel) 1387501 28090 1977 106212
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK410
    have e : 1387501 + 28090 - 1 = 1415590 := by norm_num
    rw [e] at h
    exact h
  have KK412 : Nat.primeCounting 1444278 ≤ 110221 := by
    have h := block_step 1846 W (by decide +kernel) 1415591 28688 2032 108189
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK411
    have e : 1415591 + 28688 - 1 = 1444278 := by norm_num
    rw [e] at h
    exact h
  have KK413 : Nat.primeCounting 1473568 ≤ 112295 := by
    have h := block_step 1846 W (by decide +kernel) 1444279 29290 2074 110221
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK412
    have e : 1444279 + 29290 - 1 = 1473568 := by norm_num
    rw [e] at h
    exact h
  have KK414 : Nat.primeCounting 1503460 ≤ 114409 := by
    have h := block_step 1846 W (by decide +kernel) 1473569 29892 2114 112295
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK413
    have e : 1473569 + 29892 - 1 = 1503460 := by norm_num
    rw [e] at h
    exact h
  have KK415 : Nat.primeCounting 1534288 ≤ 116562 := by
    have h := block_step 1846 W (by decide +kernel) 1503461 30828 2153 114409
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK414
    have e : 1503461 + 30828 - 1 = 1534288 := by norm_num
    rw [e] at h
    exact h
  have KK416 : Nat.primeCounting 1565890 ≤ 118780 := by
    have h := block_step 1846 W (by decide +kernel) 1534289 31602 2218 116562
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK415
    have e : 1534289 + 31602 - 1 = 1565890 := by norm_num
    rw [e] at h
    exact h
  have KK417 : Nat.primeCounting 1598766 ≤ 121049 := by
    have h := block_step 1846 W (by decide +kernel) 1565891 32876 2269 118780
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK416
    have e : 1565891 + 32876 - 1 = 1598766 := by norm_num
    rw [e] at h
    exact h
  have KK418 : Nat.primeCounting 1632310 ≤ 123409 := by
    have h := block_step 1846 W (by decide +kernel) 1598767 33544 2360 121049
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK417
    have e : 1598767 + 33544 - 1 = 1632310 := by norm_num
    rw [e] at h
    exact h
  have KK419 : Nat.primeCounting 1666896 ≤ 125812 := by
    have h := block_step 1846 W (by decide +kernel) 1632311 34586 2403 123409
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK418
    have e : 1632311 + 34586 - 1 = 1666896 := by norm_num
    rw [e] at h
    exact h
  have KK420 : Nat.primeCounting 1702008 ≤ 128290 := by
    have h := block_step 1846 W (by decide +kernel) 1666897 35112 2478 125812
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK419
    have e : 1666897 + 35112 - 1 = 1702008 := by norm_num
    rw [e] at h
    exact h
  have KK421 : Nat.primeCounting 1738650 ≤ 130796 := by
    have h := block_step 1846 W (by decide +kernel) 1702009 36642 2506 128290
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK420
    have e : 1702009 + 36642 - 1 = 1738650 := by norm_num
    rw [e] at h
    exact h
  have KK422 : Nat.primeCounting 1776250 ≤ 133411 := by
    have h := block_step 1846 W (by decide +kernel) 1738651 37600 2615 130796
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK421
    have e : 1738651 + 37600 - 1 = 1776250 := by norm_num
    rw [e] at h
    exact h
  have KK423 : Nat.primeCounting 1814650 ≤ 136092 := by
    have h := block_step 1846 W (by decide +kernel) 1776251 38400 2681 133411
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK422
    have e : 1776251 + 38400 - 1 = 1814650 := by norm_num
    rw [e] at h
    exact h
  have KK424 : Nat.primeCounting 1854112 ≤ 138825 := by
    have h := block_step 1846 W (by decide +kernel) 1814651 39462 2733 136092
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK423
    have e : 1814651 + 39462 - 1 = 1854112 := by norm_num
    rw [e] at h
    exact h
  have KK425 : Nat.primeCounting 1894062 ≤ 141633 := by
    have h := block_step 1846 W (by decide +kernel) 1854113 39950 2808 138825
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK424
    have e : 1854113 + 39950 - 1 = 1894062 := by norm_num
    rw [e] at h
    exact h
  have KK426 : Nat.primeCounting 1935120 ≤ 144468 := by
    have h := block_step 1846 W (by decide +kernel) 1894063 41058 2835 141633
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK425
    have e : 1894063 + 41058 - 1 = 1935120 := by norm_num
    rw [e] at h
    exact h
  have KK427 : Nat.primeCounting 1977756 ≤ 147376 := by
    have h := block_step 1846 W (by decide +kernel) 1935121 42636 2908 144468
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK426
    have e : 1935121 + 42636 - 1 = 1977756 := by norm_num
    rw [e] at h
    exact h
  have KK428 : Nat.primeCounting 2020978 ≤ 150397 := by
    have h := block_step 1846 W (by decide +kernel) 1977757 43222 3021 147376
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK427
    have e : 1977757 + 43222 - 1 = 2020978 := by norm_num
    rw [e] at h
    exact h
  have KK429 : Nat.primeCounting 2065403 ≤ 153452 := by
    have h := block_step 1846 W (by decide +kernel) 2020979 44425 3055 150397
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK428
    have e : 2020979 + 44425 - 1 = 2065403 := by norm_num
    rw [e] at h
    exact h
  have KK430 : Nat.primeCounting 2111166 ≤ 156586 := by
    have h := block_step 1846 W (by decide +kernel) 2065404 45763 3134 153452
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK429
    have e : 2065404 + 45763 - 1 = 2111166 := by norm_num
    rw [e] at h
    exact h
  have KK431 : Nat.primeCounting 2157988 ≤ 159813 := by
    have h := block_step 1846 W (by decide +kernel) 2111167 46822 3227 156586
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK430
    have e : 2111167 + 46822 - 1 = 2157988 := by norm_num
    rw [e] at h
    exact h
  have KK432 : Nat.primeCounting 2206498 ≤ 163106 := by
    have h := block_step 1846 W (by decide +kernel) 2157989 48510 3293 159813
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK431
    have e : 2157989 + 48510 - 1 = 2206498 := by norm_num
    rw [e] at h
    exact h
  have KK433 : Nat.primeCounting 2256376 ≤ 166515 := by
    have h := block_step 1846 W (by decide +kernel) 2206499 49878 3409 163106
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK432
    have e : 2206499 + 49878 - 1 = 2256376 := by norm_num
    rw [e] at h
    exact h
  have KK434 : Nat.primeCounting 2307478 ≤ 170017 := by
    have h := block_step 1846 W (by decide +kernel) 2256377 51102 3502 166515
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK433
    have e : 2256377 + 51102 - 1 = 2307478 := by norm_num
    rw [e] at h
    exact h
  have KK435 : Nat.primeCounting 2360496 ≤ 173595 := by
    have h := block_step 1846 W (by decide +kernel) 2307479 53018 3578 170017
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK434
    have e : 2307479 + 53018 - 1 = 2360496 := by norm_num
    rw [e] at h
    exact h
  have KK436 : Nat.primeCounting 2414980 ≤ 177305 := by
    have h := block_step 1846 W (by decide +kernel) 2360497 54484 3710 173595
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK435
    have e : 2360497 + 54484 - 1 = 2414980 := by norm_num
    rw [e] at h
    exact h
  have KK437 : Nat.primeCounting 2471058 ≤ 181112 := by
    have h := block_step 1846 W (by decide +kernel) 2414981 56078 3807 177305
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK436
    have e : 2414981 + 56078 - 1 = 2471058 := by norm_num
    rw [e] at h
    exact h
  have KK438 : Nat.primeCounting 2528808 ≤ 185024 := by
    have h := block_step 1846 W (by decide +kernel) 2471059 57750 3912 181112
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK437
    have e : 2471059 + 57750 - 1 = 2528808 := by norm_num
    rw [e] at h
    exact h
  have KK439 : Nat.primeCounting 2587840 ≤ 189050 := by
    have h := block_step 1846 W (by decide +kernel) 2528809 59032 4026 185024
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK438
    have e : 2528809 + 59032 - 1 = 2587840 := by norm_num
    rw [e] at h
    exact h
  have KK440 : Nat.primeCounting 2648506 ≤ 193157 := by
    have h := block_step 1846 W (by decide +kernel) 2587841 60666 4107 189050
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK439
    have e : 2587841 + 60666 - 1 = 2648506 := by norm_num
    rw [e] at h
    exact h
  have KK441 : Nat.primeCounting 2710758 ≤ 197372 := by
    have h := block_step 1846 W (by decide +kernel) 2648507 62252 4215 193157
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK440
    have e : 2648507 + 62252 - 1 = 2710758 := by norm_num
    rw [e] at h
    exact h
  have KK442 : Nat.primeCounting 2775010 ≤ 201688 := by
    have h := block_step 1846 W (by decide +kernel) 2710759 64252 4316 197372
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK441
    have e : 2710759 + 64252 - 1 = 2775010 := by norm_num
    rw [e] at h
    exact h
  have KK443 : Nat.primeCounting 2840280 ≤ 206143 := by
    have h := block_step 1846 W (by decide +kernel) 2775011 65270 4455 201688
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK442
    have e : 2775011 + 65270 - 1 = 2840280 := by norm_num
    rw [e] at h
    exact h
  have KK444 : Nat.primeCounting 2908026 ≤ 210654 := by
    have h := block_step 1846 W (by decide +kernel) 2840281 67746 4511 206143
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK443
    have e : 2840281 + 67746 - 1 = 2908026 := by norm_num
    rw [e] at h
    exact h
  have KK445 : Nat.primeCounting 2978112 ≤ 215330 := by
    have h := block_step 1846 W (by decide +kernel) 2908027 70086 4676 210654
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK444
    have e : 2908027 + 70086 - 1 = 2978112 := by norm_num
    rw [e] at h
    exact h
  have KK446 : Nat.primeCounting 3050380 ≤ 220162 := by
    have h := block_step 1846 W (by decide +kernel) 2978113 72268 4832 215330
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK445
    have e : 2978113 + 72268 - 1 = 3050380 := by norm_num
    rw [e] at h
    exact h
  have KK447 : Nat.primeCounting 3124398 ≤ 225139 := by
    have h := block_step 1846 W (by decide +kernel) 3050381 74018 4977 220162
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK446
    have e : 3050381 + 74018 - 1 = 3124398 := by norm_num
    rw [e] at h
    exact h
  have KK448 : Nat.primeCounting 3200212 ≤ 230229 := by
    have h := block_step 1846 W (by decide +kernel) 3124399 75814 5090 225139
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK447
    have e : 3124399 + 75814 - 1 = 3200212 := by norm_num
    rw [e] at h
    exact h
  have KK449 : Nat.primeCounting 3277656 ≤ 235436 := by
    have h := block_step 1846 W (by decide +kernel) 3200213 77444 5207 230229
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK448
    have e : 3200213 + 77444 - 1 = 3277656 := by norm_num
    rw [e] at h
    exact h
  have KK450 : Nat.primeCounting 3299999 ≤ 236900 := by
    have h := block_step 1846 W (by decide +kernel) 3277657 22343 1464 235436
      (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) KK449
    have e : 3277657 + 22343 - 1 = 3299999 := by norm_num
    rw [e] at h
    exact h
  by_cases hb0 : n ≤ 159208
  · by_cases hb1 : n ≤ 105966
    · by_cases hb2 : n ≤ 98056
      · by_cases hb3 : n ≤ 96600
        · by_cases hb4 : n ≤ 96336
          · by_cases hb5 : n ≤ 96232
            · by_cases hb6 : n ≤ 96166
              · by_cases hb7 : n ≤ 96109
                · by_cases hb8 : n ≤ 96098
                  · exact blk n 96098 96098 9260 11.473124 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK0) (Lg_0) (by norm_num)
                  · have hb8' : 96098 + 1 ≤ n := by omega
                    exact blk n 96099 96109 9260 11.473238467 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK1) (Lg_1) (by norm_num)
                · have hb7' : 96109 + 1 ≤ n := by omega
                  by_cases hb9 : n ≤ 96136
                  · exact blk n 96110 96136 9260 11.473519399 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK2) (Lg_2) (by norm_num)
                  · have hb9' : 96136 + 1 ≤ n := by omega
                    exact blk n 96137 96166 9263 11.473831457 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK3) (Lg_3) (by norm_num)
              · have hb6' : 96166 + 1 ≤ n := by omega
                by_cases hb10 : n ≤ 96210
                · by_cases hb11 : n ≤ 96180
                  · exact blk n 96167 96180 9265 11.473977039 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK4) (Lg_4) (by norm_num)
                  · have hb11' : 96180 + 1 ≤ n := by omega
                    exact blk n 96181 96210 9267 11.474288955 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK5) (Lg_5) (by norm_num)
                · have hb10' : 96210 + 1 ≤ n := by omega
                  by_cases hb12 : n ≤ 96222
                  · exact blk n 96211 96222 9269 11.474413683 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK6) (Lg_6) (by norm_num)
                  · have hb12' : 96222 + 1 ≤ n := by omega
                    exact blk n 96223 96232 9270 11.47451761 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK7) (Lg_7) (by norm_num)
            · have hb5' : 96232 + 1 ≤ n := by omega
              by_cases hb13 : n ≤ 96292
              · by_cases hb14 : n ≤ 96278
                · by_cases hb15 : n ≤ 96258
                  · exact blk n 96233 96258 9271 11.474787791 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK8) (Lg_8) (by norm_num)
                  · have hb15' : 96258 + 1 ≤ n := by omega
                    exact blk n 96259 96278 9274 11.474995566 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK9) (Lg_9) (by norm_num)
                · have hb14' : 96278 + 1 ≤ n := by omega
                  by_cases hb16 : n ≤ 96288
                  · exact blk n 96279 96288 9275 11.475099432 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK10) (Lg_10) (by norm_num)
                  · have hb16' : 96288 + 1 ≤ n := by omega
                    exact blk n 96289 96292 9276 11.475140975 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK11) (Lg_11) (by norm_num)
              · have hb13' : 96292 + 1 ≤ n := by omega
                by_cases hb17 : n ≤ 96328
                · by_cases hb18 : n ≤ 96311
                  · exact blk n 96293 96311 9277 11.475338292 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK12) (Lg_12) (by norm_num)
                  · have hb18' : 96311 + 1 ≤ n := by omega
                    exact blk n 96312 96328 9278 11.475514804 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK13) (Lg_13) (by norm_num)
                · have hb17' : 96328 + 1 ≤ n := by omega
                  exact blk n 96329 96336 9280 11.475597854 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK14) (Lg_14) (by norm_num)
          · have hb4' : 96336 + 1 ≤ n := by omega
            by_cases hb19 : n ≤ 96486
            · by_cases hb20 : n ≤ 96418
              · by_cases hb21 : n ≤ 96352
                · by_cases hb22 : n ≤ 96339
                  · exact blk n 96337 96339 9281 11.475628996 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK15) (Lg_15) (by norm_num)
                  · have hb22' : 96339 + 1 ≤ n := by omega
                    exact blk n 96340 96352 9281 11.475763937 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK16) (Lg_16) (by norm_num)
                · have hb21' : 96352 + 1 ≤ n := by omega
                  by_cases hb23 : n ≤ 96376
                  · exact blk n 96353 96376 9282 11.476013024 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK17) (Lg_17) (by norm_num)
                  · have hb23' : 96376 + 1 ≤ n := by omega
                    exact blk n 96377 96418 9284 11.476448818 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK18) (Lg_18) (by norm_num)
              · have hb20' : 96418 + 1 ≤ n := by omega
                by_cases hb24 : n ≤ 96468
                · by_cases hb25 : n ≤ 96450
                  · exact blk n 96419 96450 9287 11.476780707 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK19) (Lg_19) (by norm_num)
                  · have hb25' : 96450 + 1 ≤ n := by omega
                    exact blk n 96451 96468 9290 11.476967333 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK20) (Lg_20) (by norm_num)
                · have hb24' : 96468 + 1 ≤ n := by omega
                  exact blk n 96469 96486 9292 11.477153924 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK21) (Lg_21) (by norm_num)
            · have hb19' : 96486 + 1 ≤ n := by omega
              by_cases hb26 : n ≤ 96526
              · by_cases hb27 : n ≤ 96507
                · by_cases hb28 : n ≤ 96496
                  · exact blk n 96487 96496 9294 11.477257566 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK22) (Lg_22) (by norm_num)
                  · have hb28' : 96496 + 1 ≤ n := by omega
                    exact blk n 96497 96507 9295 11.477371561 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK23) (Lg_23) (by norm_num)
                · have hb27' : 96507 + 1 ≤ n := by omega
                  by_cases hb29 : n ≤ 96516
                  · exact blk n 96508 96516 9295 11.477464819 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK24) (Lg_24) (by norm_num)
                  · have hb29' : 96516 + 1 ≤ n := by omega
                    exact blk n 96517 96526 9296 11.477568429 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK25) (Lg_25) (by norm_num)
              · have hb26' : 96526 + 1 ≤ n := by omega
                by_cases hb30 : n ≤ 96580
                · by_cases hb31 : n ≤ 96552
                  · exact blk n 96527 96552 9297 11.477837787 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK26) (Lg_26) (by norm_num)
                  · have hb31' : 96552 + 1 ≤ n := by omega
                    exact blk n 96553 96580 9299 11.478127787 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK27) (Lg_27) (by norm_num)
                · have hb30' : 96580 + 1 ≤ n := by omega
                  exact blk n 96581 96600 9302 11.47833487 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK28) (Lg_28) (by norm_num)
        · have hb3' : 96600 + 1 ≤ n := by omega
          by_cases hb32 : n ≤ 97039
          · by_cases hb33 : n ≤ 96846
            · by_cases hb34 : n ≤ 96778
              · by_cases hb35 : n ≤ 96696
                · by_cases hb36 : n ≤ 96642
                  · exact blk n 96601 96642 9303 11.478769653 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK29) (Lg_29) (by norm_num)
                  · have hb36' : 96642 + 1 ≤ n := by omega
                    exact blk n 96643 96696 9307 11.479328417 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK30) (Lg_30) (by norm_num)
                · have hb35' : 96696 + 1 ≤ n := by omega
                  by_cases hb37 : n ≤ 96748
                  · exact blk n 96697 96748 9312 11.479866185 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK31) (Lg_31) (by norm_num)
                  · have hb37' : 96748 + 1 ≤ n := by omega
                    exact blk n 96749 96778 9316 11.480176269 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK32) (Lg_32) (by norm_num)
              · have hb34' : 96778 + 1 ≤ n := by omega
                by_cases hb38 : n ≤ 96822
                · by_cases hb39 : n ≤ 96798
                  · exact blk n 96779 96798 9319 11.480382928 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK33) (Lg_33) (by norm_num)
                  · have hb39' : 96798 + 1 ≤ n := by omega
                    exact blk n 96799 96822 9321 11.480630868 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK34) (Lg_34) (by norm_num)
                · have hb38' : 96822 + 1 ≤ n := by omega
                  exact blk n 96823 96846 9323 11.480878746 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK35) (Lg_35) (by norm_num)
            · have hb33' : 96846 + 1 ≤ n := by omega
              by_cases hb40 : n ≤ 96972
              · by_cases hb41 : n ≤ 96892
                · by_cases hb42 : n ≤ 96856
                  · exact blk n 96847 96856 9325 11.480982003 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK36) (Lg_36) (by norm_num)
                  · have hb42' : 96856 + 1 ≤ n := by omega
                    exact blk n 96857 96892 9326 11.481353689 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK37) (Lg_37) (by norm_num)
                · have hb41' : 96892 + 1 ≤ n := by omega
                  by_cases hb43 : n ≤ 96930
                  · exact blk n 96893 96930 9329 11.481745879 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK38) (Lg_38) (by norm_num)
                  · have hb43' : 96930 + 1 ≤ n := by omega
                    exact blk n 96931 96972 9332 11.482179182 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK39) (Lg_39) (by norm_num)
              · have hb40' : 96972 + 1 ≤ n := by omega
                by_cases hb44 : n ≤ 97020
                · by_cases hb45 : n ≤ 97000
                  · exact blk n 96973 97000 9336 11.482467926 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK40) (Lg_40) (by norm_num)
                  · have hb45' : 97000 + 1 ≤ n := by omega
                    exact blk n 97001 97020 9339 11.482674112 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK41) (Lg_41) (by norm_num)
                · have hb44' : 97020 + 1 ≤ n := by omega
                  exact blk n 97021 97039 9341 11.482869948 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK42) (Lg_42) (by norm_num)
          · have hb32' : 97039 + 1 ≤ n := by omega
            by_cases hb46 : n ≤ 97452
            · by_cases hb47 : n ≤ 97212
              · by_cases hb48 : n ≤ 97132
                · by_cases hb49 : n ≤ 97080
                  · exact blk n 97040 97080 9342 11.483292459 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK43) (Lg_43) (by norm_num)
                  · have hb49' : 97080 + 1 ≤ n := by omega
                    exact blk n 97081 97132 9346 11.4838281 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK44) (Lg_44) (by norm_num)
                · have hb48' : 97132 + 1 ≤ n := by omega
                  by_cases hb50 : n ≤ 97170
                  · exact blk n 97133 97170 9350 11.484219321 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK45) (Lg_45) (by norm_num)
                  · have hb50' : 97170 + 1 ≤ n := by omega
                    exact blk n 97171 97212 9353 11.484651554 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK46) (Lg_46) (by norm_num)
              · have hb47' : 97212 + 1 ≤ n := by omega
                by_cases hb51 : n ≤ 97372
                · by_cases hb52 : n ≤ 97282
                  · exact blk n 97213 97282 9357 11.48537163 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK47) (Lg_47) (by norm_num)
                  · have hb52' : 97282 + 1 ≤ n := by omega
                    exact blk n 97283 97372 9363 11.486296776 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK48) (Lg_48) (by norm_num)
                · have hb51' : 97372 + 1 ≤ n := by omega
                  exact blk n 97373 97452 9371 11.487118368 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK49) (Lg_49) (by norm_num)
            · have hb46' : 97452 + 1 ≤ n := by omega
              by_cases hb53 : n ≤ 97788
              · by_cases hb54 : n ≤ 97606
                · by_cases hb55 : n ≤ 97546
                  · exact blk n 97453 97546 9378 11.488082946 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK50) (Lg_50) (by norm_num)
                  · have hb55' : 97546 + 1 ≤ n := by omega
                    exact blk n 97547 97606 9386 11.488698041 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK51) (Lg_51) (by norm_num)
                · have hb54' : 97606 + 1 ≤ n := by omega
                  by_cases hb56 : n ≤ 97684
                  · exact blk n 97607 97684 9392 11.489497173 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK52) (Lg_52) (by norm_num)
                  · have hb56' : 97684 + 1 ≤ n := by omega
                    exact blk n 97685 97788 9398 11.490561831 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK53) (Lg_53) (by norm_num)
              · have hb53' : 97788 + 1 ≤ n := by omega
                by_cases hb57 : n ≤ 97966
                · by_cases hb58 : n ≤ 97870
                  · exact blk n 97789 97870 9407 11.49140038 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK54) (Lg_54) (by norm_num)
                  · have hb58' : 97870 + 1 ≤ n := by omega
                    exact blk n 97871 97966 9415 11.492381274 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK55) (Lg_55) (by norm_num)
                · have hb57' : 97966 + 1 ≤ n := by omega
                  exact blk n 97967 98056 9423 11.493299961 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK56) (Lg_56) (by norm_num)
      · have hb2' : 98056 + 1 ≤ n := by omega
        by_cases hb59 : n ≤ 101872
        · by_cases hb60 : n ≤ 99822
          · by_cases hb61 : n ≤ 99016
            · by_cases hb62 : n ≤ 98638
              · by_cases hb63 : n ≤ 98367
                · by_cases hb64 : n ≤ 98206
                  · exact blk n 98057 98206 9430 11.4948297 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK57) (Lg_57) (by norm_num)
                  · have hb64' : 98206 + 1 ≤ n := by omega
                    exact blk n 98207 98367 9444 11.496469112 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK58) (Lg_58) (by norm_num)
                · have hb63' : 98367 + 1 ≤ n := by omega
                  by_cases hb65 : n ≤ 98490
                  · exact blk n 98368 98490 9458 11.497719532 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK59) (Lg_59) (by norm_num)
                  · have hb65' : 98490 + 1 ≤ n := by omega
                    exact blk n 98491 98638 9469 11.499222223 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK60) (Lg_60) (by norm_num)
              · have hb62' : 98638 + 1 ≤ n := by omega
                by_cases hb66 : n ≤ 98910
                · by_cases hb67 : n ≤ 98791
                  · exact blk n 98639 98791 9482 11.50077335 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK61) (Lg_61) (by norm_num)
                  · have hb67' : 98791 + 1 ≤ n := by omega
                    exact blk n 98792 98910 9495 11.501977914 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK62) (Lg_62) (by norm_num)
                · have hb66' : 98910 + 1 ≤ n := by omega
                  exact blk n 98911 99016 9506 11.503049596 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK63) (Lg_63) (by norm_num)
            · have hb61' : 99016 + 1 ≤ n := by omega
              by_cases hb68 : n ≤ 99468
              · by_cases hb69 : n ≤ 99222
                · by_cases hb70 : n ≤ 99118
                  · exact blk n 99017 99118 9515 11.504079733 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK64) (Lg_64) (by norm_num)
                  · have hb70' : 99118 + 1 ≤ n := by omega
                    exact blk n 99119 99222 9524 11.505128988 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK65) (Lg_65) (by norm_num)
                · have hb69' : 99222 + 1 ≤ n := by omega
                  by_cases hb71 : n ≤ 99346
                  · exact blk n 99223 99346 9533 11.506378711 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK66) (Lg_66) (by norm_num)
                  · have hb71' : 99346 + 1 ≤ n := by omega
                    exact blk n 99347 99468 9544 11.507606743 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK67) (Lg_67) (by norm_num)
              · have hb68' : 99468 + 1 ≤ n := by omega
                by_cases hb72 : n ≤ 99706
                · by_cases hb73 : n ≤ 99580
                  · exact blk n 99469 99580 9555 11.508732734 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK68) (Lg_68) (by norm_num)
                  · have hb73' : 99580 + 1 ≤ n := by omega
                    exact blk n 99581 99706 9564 11.509998049 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK69) (Lg_69) (by norm_num)
                · have hb72' : 99706 + 1 ≤ n := by omega
                  exact blk n 99707 99822 9576 11.51116147 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK70) (Lg_70) (by norm_num)
          · have hb60' : 99822 + 1 ≤ n := by omega
            by_cases hb74 : n ≤ 100786
            · by_cases hb75 : n ≤ 100342
              · by_cases hb76 : n ≤ 100042
                · by_cases hb77 : n ≤ 99922
                  · exact blk n 99823 99922 9586 11.512163254 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK71) (Lg_71) (by norm_num)
                  · have hb77' : 99922 + 1 ≤ n := by omega
                    exact blk n 99923 100042 9594 11.513364191 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK72) (Lg_72) (by norm_num)
                · have hb76' : 100042 + 1 ≤ n := by omega
                  by_cases hb78 : n ≤ 100188
                  · exact blk n 100043 100188 9605 11.514823579 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK73) (Lg_73) (by norm_num)
                  · have hb78' : 100188 + 1 ≤ n := by omega
                    exact blk n 100189 100342 9617 11.51636069 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK74) (Lg_74) (by norm_num)
              · have hb75' : 100342 + 1 ≤ n := by omega
                by_cases hb79 : n ≤ 100620
                · by_cases hb80 : n ≤ 100492
                  · exact blk n 100343 100492 9631 11.517855578 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK75) (Lg_75) (by norm_num)
                  · have hb80' : 100492 + 1 ≤ n := by omega
                    exact blk n 100493 100620 9644 11.519129312 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK76) (Lg_76) (by norm_num)
                · have hb79' : 100620 + 1 ≤ n := by omega
                  exact blk n 100621 100786 9655 11.520779084 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK77) (Lg_77) (by norm_num)
            · have hb74' : 100786 + 1 ≤ n := by omega
              by_cases hb81 : n ≤ 101482
              · by_cases hb82 : n ≤ 101158
                · by_cases hb83 : n ≤ 100980
                  · exact blk n 100787 100980 9670 11.522703955 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK78) (Lg_78) (by norm_num)
                  · have hb83' : 100980 + 1 ≤ n := by omega
                    exact blk n 100981 101158 9687 11.524466681 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK79) (Lg_79) (by norm_num)
                · have hb82' : 101158 + 1 ≤ n := by omega
                  by_cases hb84 : n ≤ 101322
                  · exact blk n 101159 101322 9702 11.526087908 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK80) (Lg_80) (by norm_num)
                  · have hb84' : 101322 + 1 ≤ n := by omega
                    exact blk n 101323 101482 9717 11.527667032 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK81) (Lg_81) (by norm_num)
              · have hb81' : 101482 + 1 ≤ n := by omega
                by_cases hb85 : n ≤ 101740
                · by_cases hb86 : n ≤ 101610
                  · exact blk n 101483 101610 9731 11.52892834 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK82) (Lg_82) (by norm_num)
                  · have hb86' : 101610 + 1 ≤ n := by omega
                    exact blk n 101611 101740 9742 11.530207742 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK83) (Lg_83) (by norm_num)
                · have hb85' : 101740 + 1 ≤ n := by omega
                  exact blk n 101741 101872 9754 11.531505167 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK84) (Lg_84) (by norm_num)
        · have hb59' : 101872 + 1 ≤ n := by omega
          by_cases hb87 : n ≤ 103122
          · by_cases hb88 : n ≤ 102480
            · by_cases hb89 : n ≤ 102252
              · by_cases hb90 : n ≤ 102095
                · by_cases hb91 : n ≤ 101998
                  · exact blk n 101873 101998 9765 11.532742014 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK85) (Lg_85) (by norm_num)
                  · have hb91' : 101998 + 1 ≤ n := by omega
                    exact blk n 101999 102095 9777 11.533693014 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK86) (Lg_86) (by norm_num)
                · have hb90' : 102095 + 1 ≤ n := by omega
                  by_cases hb92 : n ≤ 102190
                  · exact blk n 102096 102190 9785 11.53462352 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK87) (Lg_87) (by norm_num)
                  · have hb92' : 102190 + 1 ≤ n := by omega
                    exact blk n 102191 102252 9794 11.535230233 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK88) (Lg_88) (by norm_num)
              · have hb89' : 102252 + 1 ≤ n := by omega
                by_cases hb93 : n ≤ 102396
                · by_cases hb94 : n ≤ 102316
                  · exact blk n 102253 102316 9799 11.535856138 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK89) (Lg_89) (by norm_num)
                  · have hb94' : 102316 + 1 ≤ n := by omega
                    exact blk n 102317 102396 9804 11.53663803 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK90) (Lg_90) (by norm_num)
                · have hb93' : 102396 + 1 ≤ n := by omega
                  exact blk n 102397 102480 9811 11.537458375 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK91) (Lg_91) (by norm_num)
            · have hb88' : 102480 + 1 ≤ n := by omega
              by_cases hb95 : n ≤ 102768
              · by_cases hb96 : n ≤ 102610
                · by_cases hb97 : n ≤ 102550
                  · exact blk n 102481 102550 9819 11.538141436 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK92) (Lg_92) (by norm_num)
                  · have hb97' : 102550 + 1 ≤ n := by omega
                    exact blk n 102551 102610 9825 11.538726517 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK93) (Lg_93) (by norm_num)
                · have hb96' : 102610 + 1 ≤ n := by omega
                  by_cases hb98 : n ≤ 102672
                  · exact blk n 102611 102672 9830 11.539330747 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK94) (Lg_94) (by norm_num)
                  · have hb98' : 102672 + 1 ≤ n := by omega
                    exact blk n 102673 102768 9836 11.540265764 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK95) (Lg_95) (by norm_num)
              · have hb95' : 102768 + 1 ≤ n := by omega
                by_cases hb99 : n ≤ 103000
                · by_cases hb100 : n ≤ 102876
                  · exact blk n 102769 102876 9844 11.541316675 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK96) (Lg_96) (by norm_num)
                  · have hb100' : 102876 + 1 ≤ n := by omega
                    exact blk n 102877 103000 9853 11.54252201 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK97) (Lg_97) (by norm_num)
                · have hb99' : 103000 + 1 ≤ n := by omega
                  exact blk n 103001 103122 9864 11.543706477 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK98) (Lg_98) (by norm_num)
          · have hb87' : 103122 + 1 ≤ n := by omega
            by_cases hb101 : n ≤ 104550
            · by_cases hb102 : n ≤ 103950
              · by_cases hb103 : n ≤ 103510
                · by_cases hb104 : n ≤ 103306
                  · exact blk n 103123 103306 9874 11.545490772 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK99) (Lg_99) (by norm_num)
                  · have hb104' : 103306 + 1 ≤ n := by omega
                    exact blk n 103307 103510 9890 11.547465488 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK100) (Lg_100) (by norm_num)
                · have hb103' : 103510 + 1 ≤ n := by omega
                  by_cases hb105 : n ≤ 103698
                  · exact blk n 103511 103698 9908 11.549281738 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK101) (Lg_101) (by norm_num)
                  · have hb105' : 103698 + 1 ≤ n := by omega
                    exact blk n 103699 103950 9924 11.551711872 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK102) (Lg_102) (by norm_num)
              · have hb102' : 103950 + 1 ≤ n := by omega
                by_cases hb106 : n ≤ 104346
                · by_cases hb107 : n ≤ 104146
                  · exact blk n 103951 104146 9946 11.553597394 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK103) (Lg_103) (by norm_num)
                  · have hb107' : 104146 + 1 ≤ n := by omega
                    exact blk n 104147 104346 9964 11.555517776 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK104) (Lg_104) (by norm_num)
                · have hb106' : 104346 + 1 ≤ n := by omega
                  exact blk n 104347 104550 9981 11.557472811 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK105) (Lg_105) (by norm_num)
            · have hb101' : 104550 + 1 ≤ n := by omega
              by_cases hb108 : n ≤ 105330
              · by_cases hb109 : n ≤ 104910
                · by_cases hb110 : n ≤ 104728
                  · exact blk n 104551 104728 9999 11.559175346 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK106) (Lg_106) (by norm_num)
                  · have hb110' : 104728 + 1 ≤ n := by omega
                    exact blk n 104729 104910 10015 11.560913182 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK107) (Lg_107) (by norm_num)
                · have hb109' : 104910 + 1 ≤ n := by omega
                  by_cases hb111 : n ≤ 105106
                  · exact blk n 104911 105106 10030 11.562781451 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK108) (Lg_108) (by norm_num)
                  · have hb111' : 105106 + 1 ≤ n := by omega
                    exact blk n 105107 105330 10047 11.564912633 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK109) (Lg_109) (by norm_num)
              · have hb108' : 105330 + 1 ≤ n := by omega
                by_cases hb112 : n ≤ 105726
                · by_cases hb113 : n ≤ 105526
                  · exact blk n 105331 105526 10067 11.566773452 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK110) (Lg_110) (by norm_num)
                  · have hb113' : 105526 + 1 ≤ n := by omega
                    exact blk n 105527 105726 10084 11.56866872 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK111) (Lg_111) (by norm_num)
                · have hb112' : 105726 + 1 ≤ n := by omega
                  exact blk n 105727 105966 10101 11.570938739 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK112) (Lg_112) (by norm_num)
    · have hb1' : 105966 + 1 ≤ n := by omega
      by_cases hb114 : n ≤ 125692
      · by_cases hb115 : n ≤ 113932
        · by_cases hb116 : n ≤ 109608
          · by_cases hb117 : n ≤ 107772
            · by_cases hb118 : n ≤ 106852
              · by_cases hb119 : n ≤ 106416
                · by_cases hb120 : n ≤ 106216
                  · exact blk n 105967 106216 10122 11.573297987 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK113) (Lg_113) (by norm_num)
                  · have hb120' : 106216 + 1 ≤ n := by omega
                    exact blk n 106217 106416 10144 11.575180943 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK114) (Lg_114) (by norm_num)
                · have hb119' : 106416 + 1 ≤ n := by omega
                  by_cases hb121 : n ≤ 106649
                  · exact blk n 106417 106649 10162 11.577370464 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK115) (Lg_115) (by norm_num)
                  · have hb121' : 106649 + 1 ≤ n := by omega
                    exact blk n 106650 106852 10182 11.579273905 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK116) (Lg_116) (by norm_num)
              · have hb118' : 106852 + 1 ≤ n := by omega
                by_cases hb122 : n ≤ 107242
                · by_cases hb123 : n ≤ 107052
                  · exact blk n 106853 107052 10200 11.581145653 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK117) (Lg_117) (by norm_num)
                  · have hb123' : 107052 + 1 ≤ n := by omega
                    exact blk n 107053 107242 10217 11.582920492 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK118) (Lg_118) (by norm_num)
                · have hb122' : 107242 + 1 ≤ n := by omega
                  by_cases hb124 : n ≤ 107481
                  · exact blk n 107243 107481 10234 11.585149097 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK119) (Lg_119) (by norm_num)
                  · have hb124' : 107481 + 1 ≤ n := by omega
                    exact blk n 107482 107772 10254 11.587856553 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK120) (Lg_120) (by norm_num)
            · have hb117' : 107772 + 1 ≤ n := by omega
              by_cases hb125 : n ≤ 108868
              · by_cases hb126 : n ≤ 108292
                · by_cases hb127 : n ≤ 108040
                  · exact blk n 107773 108040 10279 11.590343285 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK121) (Lg_121) (by norm_num)
                  · have hb127' : 108040 + 1 ≤ n := by omega
                    exact blk n 108041 108292 10303 11.592675755 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK122) (Lg_122) (by norm_num)
                · have hb126' : 108292 + 1 ≤ n := by omega
                  by_cases hb128 : n ≤ 108556
                  · exact blk n 108293 108556 10325 11.595113609 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK123) (Lg_123) (by norm_num)
                  · have hb128' : 108556 + 1 ≤ n := by omega
                    exact blk n 108557 108868 10347 11.597987702 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK124) (Lg_124) (by norm_num)
              · have hb125' : 108868 + 1 ≤ n := by omega
                by_cases hb129 : n ≤ 109386
                · by_cases hb130 : n ≤ 109132
                  · exact blk n 108869 109132 10375 11.600412657 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK125) (Lg_125) (by norm_num)
                  · have hb130' : 109132 + 1 ≤ n := by omega
                    exact blk n 109133 109386 10398 11.602740114 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK126) (Lg_126) (by norm_num)
                · have hb129' : 109386 + 1 ≤ n := by omega
                  exact blk n 109387 109608 10420 11.604769625 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK127) (Lg_127) (by norm_num)
          · have hb116' : 109608 + 1 ≤ n := by omega
            by_cases hb131 : n ≤ 111666
            · by_cases hb132 : n ≤ 110748
              · by_cases hb133 : n ≤ 110091
                · by_cases hb134 : n ≤ 109848
                  · exact blk n 109609 109848 10440 11.606959247 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK128) (Lg_128) (by norm_num)
                  · have hb134' : 109848 + 1 ≤ n := by omega
                    exact blk n 109849 110091 10461 11.609171395 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK129) (Lg_129) (by norm_num)
                · have hb133' : 110091 + 1 ≤ n := by omega
                  by_cases hb135 : n ≤ 110436
                  · exact blk n 110092 110436 10481 11.612305167 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK130) (Lg_130) (by norm_num)
                  · have hb135' : 110436 + 1 ≤ n := by omega
                    exact blk n 110437 110748 10511 11.615130333 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK131) (Lg_131) (by norm_num)
              · have hb132' : 110748 + 1 ≤ n := by omega
                by_cases hb136 : n ≤ 111346
                · by_cases hb137 : n ≤ 111042
                  · exact blk n 110749 111042 10538 11.617785009 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK132) (Lg_132) (by norm_num)
                  · have hb137' : 111042 + 1 ≤ n := by omega
                    exact blk n 111043 111346 10564 11.620522712 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK133) (Lg_133) (by norm_num)
                · have hb136' : 111346 + 1 ≤ n := by omega
                  exact blk n 111347 111666 10590 11.623396637 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK134) (Lg_134) (by norm_num)
            · have hb131' : 111666 + 1 ≤ n := by omega
              by_cases hb138 : n ≤ 112978
              · by_cases hb139 : n ≤ 112278
                · by_cases hb140 : n ≤ 111976
                  · exact blk n 111667 111976 10618 11.626172773 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK135) (Lg_135) (by norm_num)
                  · have hb140' : 111976 + 1 ≤ n := by omega
                    exact blk n 111977 112278 10645 11.62886978 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK136) (Lg_136) (by norm_num)
                · have hb139' : 112278 + 1 ≤ n := by omega
                  by_cases hb141 : n ≤ 112600
                  · exact blk n 112279 112600 10671 11.631737662 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK137) (Lg_137) (by norm_num)
                  · have hb141' : 112600 + 1 ≤ n := by omega
                    exact blk n 112601 112978 10699 11.635094678 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK138) (Lg_138) (by norm_num)
              · have hb138' : 112978 + 1 ≤ n := by omega
                by_cases hb142 : n ≤ 113556
                · by_cases hb143 : n ≤ 113235
                  · exact blk n 112979 113235 10733 11.637369458 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK139) (Lg_139) (by norm_num)
                  · have hb143' : 113235 + 1 ≤ n := by omega
                    exact blk n 113236 113556 10754 11.640204271 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK140) (Lg_140) (by norm_num)
                · have hb142' : 113556 + 1 ≤ n := by omega
                  exact blk n 113557 113932 10782 11.643515413 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK141) (Lg_141) (by norm_num)
        · have hb115' : 113932 + 1 ≤ n := by omega
          by_cases hb144 : n ≤ 119700
          · by_cases hb145 : n ≤ 116688
            · by_cases hb146 : n ≤ 115546
              · by_cases hb147 : n ≤ 114678
                · by_cases hb148 : n ≤ 114290
                  · exact blk n 113933 114290 10815 11.646657639 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK142) (Lg_142) (by norm_num)
                  · have hb148' : 114290 + 1 ≤ n := by omega
                    exact blk n 114291 114678 10845 11.650052512 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK143) (Lg_143) (by norm_num)
                · have hb147' : 114678 + 1 ≤ n := by omega
                  by_cases hb149 : n ≤ 115098
                  · exact blk n 114679 115098 10879 11.653714941 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK144) (Lg_144) (by norm_num)
                  · have hb149' : 115098 + 1 ≤ n := by omega
                    exact blk n 115099 115546 10915 11.657607277 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK145) (Lg_145) (by norm_num)
              · have hb146' : 115546 + 1 ≤ n := by omega
                by_cases hb150 : n ≤ 116268
                · by_cases hb151 : n ≤ 115890
                  · exact blk n 115547 115890 10955 11.660584447 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK146) (Lg_146) (by norm_num)
                  · have hb151' : 115890 + 1 ≤ n := by omega
                    exact blk n 115891 116268 10984 11.663846161 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK147) (Lg_147) (by norm_num)
                · have hb150' : 116268 + 1 ≤ n := by omega
                  exact blk n 116269 116688 11017 11.667458505 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK148) (Lg_148) (by norm_num)
            · have hb145' : 116688 + 1 ≤ n := by omega
              by_cases hb152 : n ≤ 118342
              · by_cases hb153 : n ≤ 117528
                · by_cases hb154 : n ≤ 117108
                  · exact blk n 116689 117108 11053 11.671057847 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK149) (Lg_149) (by norm_num)
                  · have hb154' : 117108 + 1 ≤ n := by omega
                    exact blk n 117109 117528 11089 11.674644281 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK150) (Lg_150) (by norm_num)
                · have hb153' : 117528 + 1 ≤ n := by omega
                  by_cases hb155 : n ≤ 117910
                  · exact blk n 117529 117910 11126 11.677894571 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK151) (Lg_151) (by norm_num)
                  · have hb155' : 117910 + 1 ≤ n := by omega
                    exact blk n 117911 118342 11159 11.681558383 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK152) (Lg_152) (by norm_num)
              · have hb152' : 118342 + 1 ≤ n := by omega
                by_cases hb156 : n ≤ 119232
                · by_cases hb157 : n ≤ 118786
                  · exact blk n 118343 118786 11196 11.685310221 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK153) (Lg_153) (by norm_num)
                  · have hb157' : 118786 + 1 ≤ n := by omega
                    exact blk n 118787 119232 11234 11.689064873 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK154) (Lg_154) (by norm_num)
                · have hb156' : 119232 + 1 ≤ n := by omega
                  exact blk n 119233 119700 11273 11.692989994 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK155) (Lg_155) (by norm_num)
          · have hb144' : 119700 + 1 ≤ n := by omega
            by_cases hb158 : n ≤ 122740
            · by_cases hb159 : n ≤ 121468
              · by_cases hb160 : n ≤ 120646
                · by_cases hb161 : n ≤ 120156
                  · exact blk n 119701 120156 11313 11.696799518 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK156) (Lg_156) (by norm_num)
                  · have hb161' : 120156 + 1 ≤ n := by omega
                    exact blk n 120157 120646 11352 11.70087755 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK157) (Lg_157) (by norm_num)
                · have hb160' : 120646 + 1 ≤ n := by omega
                  by_cases hb162 : n ≤ 121060
                  · exact blk n 120647 121060 11395 11.704309077 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK158) (Lg_158) (by norm_num)
                  · have hb162' : 121060 + 1 ≤ n := by omega
                    exact blk n 121061 121468 11431 11.707679307 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK159) (Lg_159) (by norm_num)
              · have hb159' : 121468 + 1 ≤ n := by omega
                by_cases hb163 : n ≤ 122322
                · by_cases hb164 : n ≤ 121920
                  · exact blk n 121469 121920 11466 11.711400452 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK160) (Lg_160) (by norm_num)
                  · have hb164' : 121920 + 1 ≤ n := by omega
                    exact blk n 121921 122322 11506 11.714697697 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK161) (Lg_161) (by norm_num)
                · have hb163' : 122322 + 1 ≤ n := by omega
                  exact blk n 122323 122740 11540 11.718114908 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK162) (Lg_162) (by norm_num)
            · have hb158' : 122740 + 1 ≤ n := by omega
              by_cases hb165 : n ≤ 124426
              · by_cases hb166 : n ≤ 123582
                · by_cases hb167 : n ≤ 123168
                  · exact blk n 122741 123168 11576 11.721601954 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK163) (Lg_163) (by norm_num)
                  · have hb167' : 123168 + 1 ≤ n := by omega
                    exact blk n 123169 123582 11613 11.724963217 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK164) (Lg_164) (by norm_num)
                · have hb166' : 123582 + 1 ≤ n := by omega
                  by_cases hb168 : n ≤ 123988
                  · exact blk n 123583 123988 11649 11.728248486 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK165) (Lg_165) (by norm_num)
                  · have hb168' : 123988 + 1 ≤ n := by omega
                    exact blk n 123989 124426 11684 11.731781086 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK166) (Lg_166) (by norm_num)
              · have hb165' : 124426 + 1 ≤ n := by omega
                by_cases hb169 : n ≤ 125260
                · by_cases hb170 : n ≤ 124822
                  · exact blk n 124427 124822 11722 11.734963701 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK167) (Lg_167) (by norm_num)
                  · have hb170' : 124822 + 1 ≤ n := by omega
                    exact blk n 124823 125260 11756 11.738472698 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK168) (Lg_168) (by norm_num)
                · have hb169' : 125260 + 1 ≤ n := by omega
                  exact blk n 125261 125692 11793 11.741921525 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK169) (Lg_169) (by norm_num)
      · have hb114' : 125692 + 1 ≤ n := by omega
        by_cases hb171 : n ≤ 140206
        · by_cases hb172 : n ≤ 132522
          · by_cases hb173 : n ≤ 129048
            · by_cases hb174 : n ≤ 127596
              · by_cases hb175 : n ≤ 126550
                · by_cases hb176 : n ≤ 126126
                  · exact blk n 125693 126126 11831 11.74537441 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK170) (Lg_170) (by norm_num)
                  · have hb176' : 126126 + 1 ≤ n := by omega
                    exact blk n 126127 126550 11868 11.748736128 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK171) (Lg_171) (by norm_num)
                · have hb175' : 126550 + 1 ≤ n := by omega
                  by_cases hb177 : n ≤ 127050
                  · exact blk n 126551 127050 11904 11.752687136 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK172) (Lg_172) (by norm_num)
                  · have hb177' : 127050 + 1 ≤ n := by omega
                    exact blk n 127051 127596 11947 11.756984657 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK173) (Lg_173) (by norm_num)
              · have hb174' : 127596 + 1 ≤ n := by omega
                by_cases hb178 : n ≤ 128598
                · by_cases hb179 : n ≤ 128118
                  · exact blk n 127597 128118 11994 11.761075695 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK174) (Lg_174) (by norm_num)
                  · have hb179' : 128118 + 1 ≤ n := by omega
                    exact blk n 128119 128598 12039 11.764822242 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK175) (Lg_175) (by norm_num)
                · have hb178' : 128598 + 1 ≤ n := by omega
                  exact blk n 128599 129048 12080 11.768321519 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK176) (Lg_176) (by norm_num)
            · have hb173' : 129048 + 1 ≤ n := by omega
              by_cases hb180 : n ≤ 130926
              · by_cases hb181 : n ≤ 129970
                · by_cases hb182 : n ≤ 129498
                  · exact blk n 129049 129498 12119 11.771808594 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK177) (Lg_177) (by norm_num)
                  · have hb182' : 129498 + 1 ≤ n := by omega
                    exact blk n 129499 129970 12158 11.775453438 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK178) (Lg_178) (by norm_num)
                · have hb181' : 129970 + 1 ≤ n := by omega
                  by_cases hb183 : n ≤ 130438
                  · exact blk n 129971 130438 12198 11.779054269 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK179) (Lg_179) (by norm_num)
                  · have hb183' : 130438 + 1 ≤ n := by omega
                    exact blk n 130439 130926 12238 11.782795511 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK180) (Lg_180) (by norm_num)
              · have hb180' : 130926 + 1 ≤ n := by omega
                by_cases hb184 : n ≤ 131958
                · by_cases hb185 : n ≤ 131448
                  · exact blk n 130927 131448 12280 11.786782497 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK181) (Lg_181) (by norm_num)
                  · have hb185' : 131448 + 1 ≤ n := by omega
                    exact blk n 131449 131958 12325 11.790662359 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK182) (Lg_182) (by norm_num)
                · have hb184' : 131958 + 1 ≤ n := by omega
                  exact blk n 131959 132522 12368 11.794936447 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK183) (Lg_183) (by norm_num)
          · have hb172' : 132522 + 1 ≤ n := by omega
            by_cases hb186 : n ≤ 136420
            · by_cases hb187 : n ≤ 134706
              · by_cases hb188 : n ≤ 133570
                · by_cases hb189 : n ≤ 133050
                  · exact blk n 132523 133050 12417 11.798920692 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK184) (Lg_184) (by norm_num)
                  · have hb189' : 133050 + 1 ≤ n := by omega
                    exact blk n 133051 133570 12462 11.802828998 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK185) (Lg_185) (by norm_num)
                · have hb188' : 133570 + 1 ≤ n := by omega
                  by_cases hb190 : n ≤ 134128
                  · exact blk n 133571 134128 12506 11.807006583 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK186) (Lg_186) (by norm_num)
                  · have hb190' : 134128 + 1 ≤ n := by omega
                    exact blk n 134129 134706 12554 11.8113159 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK187) (Lg_187) (by norm_num)
              · have hb187' : 134706 + 1 ≤ n := by omega
                by_cases hb191 : n ≤ 135886
                · by_cases hb192 : n ≤ 135318
                  · exact blk n 134707 135318 12603 11.815859128 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK188) (Lg_188) (by norm_num)
                  · have hb192' : 135318 + 1 ≤ n := by omega
                    exact blk n 135319 135886 12656 11.820056648 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK189) (Lg_189) (by norm_num)
                · have hb191' : 135886 + 1 ≤ n := by omega
                  exact blk n 135887 136420 12705 11.823986413 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK190) (Lg_190) (by norm_num)
            · have hb186' : 136420 + 1 ≤ n := by omega
              by_cases hb193 : n ≤ 138496
              · by_cases hb194 : n ≤ 137442
                · by_cases hb195 : n ≤ 136942
                  · exact blk n 136421 136942 12751 11.827812832 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK191) (Lg_191) (by norm_num)
                  · have hb195' : 136942 + 1 ≤ n := by omega
                    exact blk n 136943 137442 12796 11.831464013 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK192) (Lg_192) (by norm_num)
                · have hb194' : 137442 + 1 ≤ n := by omega
                  by_cases hb196 : n ≤ 137982
                  · exact blk n 137443 137982 12838 11.835392944 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK193) (Lg_193) (by norm_num)
                  · have hb196' : 137982 + 1 ≤ n := by omega
                    exact blk n 137983 138496 12884 11.839118068 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK194) (Lg_194) (by norm_num)
              · have hb193' : 138496 + 1 ≤ n := by omega
                by_cases hb197 : n ≤ 139626
                · by_cases hb198 : n ≤ 139066
                  · exact blk n 138497 139066 12928 11.843233711 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK195) (Lg_195) (by norm_num)
                  · have hb198' : 139066 + 1 ≤ n := by omega
                    exact blk n 139067 139626 12977 11.847260576 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK196) (Lg_196) (by norm_num)
                · have hb197' : 139626 + 1 ≤ n := by omega
                  exact blk n 139627 140206 13024 11.851414531 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK197) (Lg_197) (by norm_num)
        · have hb171' : 140206 + 1 ≤ n := by omega
          by_cases hb199 : n ≤ 149248
          · by_cases hb200 : n ≤ 144172
            · by_cases hb201 : n ≤ 142318
              · by_cases hb202 : n ≤ 141276
                · by_cases hb203 : n ≤ 140740
                  · exact blk n 140207 140740 13074 11.855223213 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK198) (Lg_198) (by norm_num)
                  · have hb203' : 140740 + 1 ≤ n := by omega
                    exact blk n 140741 141276 13120 11.859031655 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK199) (Lg_199) (by norm_num)
                · have hb202' : 141276 + 1 ≤ n := by omega
                  by_cases hb204 : n ≤ 141792
                  · exact blk n 141277 141792 13166 11.862684081 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK200) (Lg_200) (by norm_num)
                  · have hb204' : 141792 + 1 ≤ n := by omega
                    exact blk n 141793 142318 13210 11.866393741 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK201) (Lg_201) (by norm_num)
              · have hb201' : 142318 + 1 ≤ n := by omega
                by_cases hb205 : n ≤ 143508
                · by_cases hb206 : n ≤ 142873
                  · exact blk n 142319 142873 13255 11.870293459 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK202) (Lg_202) (by norm_num)
                  · have hb206' : 142873 + 1 ≤ n := by omega
                    exact blk n 142874 143508 13301 11.874737966 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK203) (Lg_203) (by norm_num)
                · have hb205' : 143508 + 1 ≤ n := by omega
                  exact blk n 143509 144172 13355 11.879364886 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK204) (Lg_204) (by norm_num)
            · have hb200' : 144172 + 1 ≤ n := by omega
              by_cases hb207 : n ≤ 147028
              · by_cases hb208 : n ≤ 145600
                · by_cases hb209 : n ≤ 144882
                  · exact blk n 144173 144882 13411 11.88428956 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK205) (Lg_205) (by norm_num)
                  · have hb209' : 144882 + 1 ≤ n := by omega
                    exact blk n 144883 145600 13472 11.889245318 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK206) (Lg_206) (by norm_num)
                · have hb208' : 145600 + 1 ≤ n := by omega
                  by_cases hb210 : n ≤ 146298
                  · exact blk n 145601 146298 13533 11.894039275 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK207) (Lg_207) (by norm_num)
                  · have hb210' : 146298 + 1 ≤ n := by omega
                    exact blk n 146299 147028 13592 11.899029091 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK208) (Lg_208) (by norm_num)
              · have hb207' : 147028 + 1 ≤ n := by omega
                by_cases hb211 : n ≤ 148516
                · by_cases hb212 : n ≤ 147742
                  · exact blk n 147029 147742 13655 11.903885309 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK209) (Lg_209) (by norm_num)
                  · have hb212' : 147742 + 1 ≤ n := by omega
                    exact blk n 147743 148516 13715 11.909124172 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK210) (Lg_210) (by norm_num)
                · have hb211' : 148516 + 1 ≤ n := by omega
                  exact blk n 148517 149248 13781 11.914052934 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK211) (Lg_211) (by norm_num)
          · have hb199' : 149248 + 1 ≤ n := by omega
            by_cases hb213 : n ≤ 153948
            · by_cases hb214 : n ≤ 151926
              · by_cases hb215 : n ≤ 150610
                · by_cases hb216 : n ≤ 149938
                  · exact blk n 149249 149938 13843 11.918676112 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK212) (Lg_212) (by norm_num)
                  · have hb216' : 149938 + 1 ≤ n := by omega
                    exact blk n 149939 150610 13902 11.923157965 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK213) (Lg_213) (by norm_num)
                · have hb215' : 150610 + 1 ≤ n := by omega
                  by_cases hb217 : n ≤ 151302
                  · exact blk n 150611 151302 13959 11.927752614 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK214) (Lg_214) (by norm_num)
                  · have hb217' : 151302 + 1 ≤ n := by omega
                    exact blk n 151303 151926 14019 11.931876816 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK215) (Lg_215) (by norm_num)
              · have hb214' : 151926 + 1 ≤ n := by omega
                by_cases hb218 : n ≤ 153258
                · by_cases hb219 : n ≤ 152566
                  · exact blk n 151927 152566 14071 11.936089394 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK216) (Lg_216) (by norm_num)
                  · have hb219' : 152566 + 1 ≤ n := by omega
                    exact blk n 152567 153258 14125 11.940625136 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK217) (Lg_217) (by norm_num)
                · have hb218' : 153258 + 1 ≤ n := by omega
                  exact blk n 153259 153948 14184 11.945127348 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK218) (Lg_218) (by norm_num)
            · have hb213' : 153948 + 1 ≤ n := by omega
              by_cases hb220 : n ≤ 156832
              · by_cases hb221 : n ≤ 155370
                · by_cases hb222 : n ≤ 154642
                  · exact blk n 153949 154642 14242 11.949635364 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK219) (Lg_219) (by norm_num)
                  · have hb222' : 154642 + 1 ≤ n := by omega
                    exact blk n 154643 155370 14301 11.954343012 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK220) (Lg_220) (by norm_num)
                · have hb221' : 155370 + 1 ≤ n := by omega
                  by_cases hb223 : n ≤ 156070
                  · exact blk n 155371 156070 14363 11.958848387 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK221) (Lg_221) (by norm_num)
                  · have hb223' : 156070 + 1 ≤ n := by omega
                    exact blk n 156071 156832 14422 11.963730812 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK222) (Lg_222) (by norm_num)
              · have hb220' : 156832 + 1 ≤ n := by omega
                by_cases hb224 : n ≤ 158358
                · by_cases hb225 : n ≤ 157560
                  · exact blk n 156833 157560 14487 11.968372722 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK223) (Lg_223) (by norm_num)
                  · have hb225' : 157560 + 1 ≤ n := by omega
                    exact blk n 157561 158358 14548 11.97343746 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK224) (Lg_224) (by norm_num)
                · have hb224' : 158358 + 1 ≤ n := by omega
                  exact blk n 158359 159208 14615 11.978805045 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK225) (Lg_225) (by norm_num)
  · have hb0' : 159208 + 1 ≤ n := by omega
    by_cases hb226 : n ≤ 431368
    · by_cases hb227 : n ≤ 238092
      · by_cases hb228 : n ≤ 192036
        · by_cases hb229 : n ≤ 174526
          · by_cases hb230 : n ≤ 166560
            · by_cases hb231 : n ≤ 162648
              · by_cases hb232 : n ≤ 160860
                · by_cases hb233 : n ≤ 160032
                  · exact blk n 159209 160032 14687 11.983980665 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK226) (Lg_226) (by norm_num)
                  · have hb233' : 160032 + 1 ≤ n := by omega
                    exact blk n 160033 160860 14757 11.989154631 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK227) (Lg_227) (by norm_num)
                · have hb232' : 160860 + 1 ≤ n := by omega
                  by_cases hb234 : n ≤ 161730
                  · exact blk n 160861 161730 14826 11.994563061 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK228) (Lg_228) (by norm_num)
                  · have hb234' : 161730 + 1 ≤ n := by omega
                    exact blk n 161731 162648 14899 12.000239188 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK229) (Lg_229) (by norm_num)
              · have hb231' : 162648 + 1 ≤ n := by omega
                by_cases hb235 : n ≤ 164446
                · by_cases hb236 : n ≤ 163566
                  · exact blk n 162649 163566 14977 12.005883279 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK230) (Lg_230) (by norm_num)
                  · have hb236' : 163566 + 1 ≤ n := by omega
                    exact blk n 163567 164446 15055 12.011263371 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK231) (Lg_231) (by norm_num)
                · have hb235' : 164446 + 1 ≤ n := by omega
                  by_cases hb237 : n ≤ 165456
                  · exact blk n 164447 165456 15128 12.017405205 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK232) (Lg_232) (by norm_num)
                  · have hb237' : 165456 + 1 ≤ n := by omega
                    exact blk n 165457 166560 15212 12.024077674 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK233) (Lg_233) (by norm_num)
            · have hb230' : 166560 + 1 ≤ n := by omega
              by_cases hb238 : n ≤ 171046
              · by_cases hb239 : n ≤ 168736
                · by_cases hb240 : n ≤ 167596
                  · exact blk n 166561 167596 15306 12.030297655 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK234) (Lg_234) (by norm_num)
                  · have hb240' : 167596 + 1 ≤ n := by omega
                    exact blk n 167597 168736 15392 12.037099727 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK235) (Lg_235) (by norm_num)
                · have hb239' : 168736 + 1 ≤ n := by omega
                  by_cases hb241 : n ≤ 169912
                  · exact blk n 168737 169912 15488 12.044069195 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK236) (Lg_236) (by norm_num)
                  · have hb241' : 169912 + 1 ≤ n := by omega
                    exact blk n 169913 171046 15588 12.050743239 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK237) (Lg_237) (by norm_num)
              · have hb238' : 171046 + 1 ≤ n := by omega
                by_cases hb242 : n ≤ 173356
                · by_cases hb243 : n ≤ 172212
                  · exact blk n 171047 172212 15683 12.057560119 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK238) (Lg_238) (by norm_num)
                  · have hb243' : 172212 + 1 ≤ n := by omega
                    exact blk n 172213 173356 15781 12.064203094 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK239) (Lg_239) (by norm_num)
                · have hb242' : 173356 + 1 ≤ n := by omega
                  exact blk n 173357 174526 15877 12.070952212 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK240) (Lg_240) (by norm_num)
          · have hb229' : 174526 + 1 ≤ n := by omega
            by_cases hb244 : n ≤ 183150
            · by_cases hb245 : n ≤ 179460
              · by_cases hb246 : n ≤ 176988
                · by_cases hb247 : n ≤ 175836
                  · exact blk n 174527 175836 15974 12.078458257 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK241) (Lg_241) (by norm_num)
                  · have hb247' : 175836 + 1 ≤ n := by omega
                    exact blk n 175837 176988 16085 12.085009817 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK242) (Lg_242) (by norm_num)
                · have hb246' : 176988 + 1 ≤ n := by omega
                  by_cases hb248 : n ≤ 178260
                  · exact blk n 176989 178260 16181 12.092196745 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK243) (Lg_243) (by norm_num)
                  · have hb248' : 178260 + 1 ≤ n := by omega
                    exact blk n 178261 179460 16288 12.098928486 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK244) (Lg_244) (by norm_num)
              · have hb245' : 179460 + 1 ≤ n := by omega
                by_cases hb249 : n ≤ 181890
                · by_cases hb250 : n ≤ 180568
                  · exact blk n 179461 180568 16390 12.105102564 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK245) (Lg_245) (by norm_num)
                  · have hb250' : 180568 + 1 ≤ n := by omega
                    exact blk n 180569 181890 16481 12.112423906 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK246) (Lg_246) (by norm_num)
                · have hb249' : 181890 + 1 ≤ n := by omega
                  exact blk n 181891 183150 16592 12.11935117 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK247) (Lg_247) (by norm_num)
            · have hb244' : 183150 + 1 ≤ n := by omega
              by_cases hb251 : n ≤ 188158
              · by_cases hb252 : n ≤ 185698
                · by_cases hb253 : n ≤ 184440
                  · exact blk n 183151 184440 16697 12.126394578 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK248) (Lg_248) (by norm_num)
                  · have hb253' : 184440 + 1 ≤ n := by omega
                    exact blk n 184441 185698 16805 12.133215225 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK249) (Lg_249) (by norm_num)
                · have hb252' : 185698 + 1 ≤ n := by omega
                  by_cases hb254 : n ≤ 186888
                  · exact blk n 185699 186888 16911 12.13962348 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK250) (Lg_250) (by norm_num)
                  · have hb254' : 186888 + 1 ≤ n := by omega
                    exact blk n 186889 188158 17010 12.146418994 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK251) (Lg_251) (by norm_num)
              · have hb251' : 188158 + 1 ≤ n := by omega
                by_cases hb255 : n ≤ 190716
                · by_cases hb256 : n ≤ 189432
                  · exact blk n 188159 189432 17116 12.1531899 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK252) (Lg_252) (by norm_num)
                  · have hb256' : 189432 + 1 ≤ n := by omega
                    exact blk n 189433 190716 17222 12.159968058 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK253) (Lg_253) (by norm_num)
                · have hb255' : 190716 + 1 ≤ n := by omega
                  exact blk n 190717 192036 17329 12.166889345 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK254) (Lg_254) (by norm_num)
        · have hb228' : 192036 + 1 ≤ n := by omega
          by_cases hb257 : n ≤ 212626
          · by_cases hb258 : n ≤ 201756
            · by_cases hb259 : n ≤ 197418
              · by_cases hb260 : n ≤ 194706
                · by_cases hb261 : n ≤ 193336
                  · exact blk n 192037 193336 17439 12.17365891 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK255) (Lg_255) (by norm_num)
                  · have hb261' : 193336 + 1 ≤ n := by omega
                    exact blk n 193337 194706 17547 12.18074502 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK256) (Lg_256) (by norm_num)
                · have hb260' : 194706 + 1 ≤ n := by omega
                  by_cases hb262 : n ≤ 196050
                  · exact blk n 194707 196050 17662 12.187647735 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK257) (Lg_257) (by norm_num)
                  · have hb262' : 196050 + 1 ≤ n := by omega
                    exact blk n 196051 197418 17773 12.194625547 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK258) (Lg_258) (by norm_num)
              · have hb259' : 197418 + 1 ≤ n := by omega
                by_cases hb263 : n ≤ 200236
                · by_cases hb264 : n ≤ 198822
                  · exact blk n 197419 198822 17887 12.201737361 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK259) (Lg_259) (by norm_num)
                  · have hb264' : 198822 + 1 ≤ n := by omega
                    exact blk n 198823 200236 18004 12.208849251 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK260) (Lg_260) (by norm_num)
                · have hb263' : 200236 + 1 ≤ n := by omega
                  exact blk n 200237 201756 18120 12.216440294 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK261) (Lg_261) (by norm_num)
            · have hb258' : 201756 + 1 ≤ n := by omega
              by_cases hb265 : n ≤ 208048
              · by_cases hb266 : n ≤ 204922
                · by_cases hb267 : n ≤ 203310
                  · exact blk n 201757 203310 18246 12.224142668 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK262) (Lg_262) (by norm_num)
                  · have hb267' : 203310 + 1 ≤ n := by omega
                    exact blk n 203311 204922 18375 12.232071447 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK263) (Lg_263) (by norm_num)
                · have hb266' : 204922 + 1 ≤ n := by omega
                  by_cases hb268 : n ≤ 206476
                  · exact blk n 204923 206476 18509 12.239654821 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK264) (Lg_264) (by norm_num)
                  · have hb268' : 206476 + 1 ≤ n := by omega
                    exact blk n 206477 208048 18638 12.247268297 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK265) (Lg_265) (by norm_num)
              · have hb265' : 208048 + 1 ≤ n := by omega
                by_cases hb269 : n ≤ 211062
                · by_cases hb270 : n ≤ 209578
                  · exact blk n 208049 209578 18769 12.25462237 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK266) (Lg_266) (by norm_num)
                  · have hb270' : 209578 + 1 ≤ n := by omega
                    exact blk n 209579 211062 18896 12.261703266 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK267) (Lg_267) (by norm_num)
                · have hb269' : 211062 + 1 ≤ n := by omega
                  exact blk n 211063 212626 19018 12.269113411 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK268) (Lg_268) (by norm_num)
          · have hb257' : 212626 + 1 ≤ n := by omega
            by_cases hb271 : n ≤ 224758
            · by_cases hb272 : n ≤ 219450
              · by_cases hb273 : n ≤ 215898
                · by_cases hb274 : n ≤ 214212
                  · exact blk n 212627 214212 19147 12.276572518 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK269) (Lg_269) (by norm_num)
                  · have hb274' : 214212 + 1 ≤ n := by omega
                    exact blk n 214213 215898 19278 12.284443226 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK270) (Lg_270) (by norm_num)
                · have hb273' : 215898 + 1 ≤ n := by omega
                  by_cases hb275 : n ≤ 217660
                  · exact blk n 215899 217660 19417 12.292604488 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK271) (Lg_271) (by norm_num)
                  · have hb275' : 217660 + 1 ≤ n := by omega
                    exact blk n 217661 219450 19562 12.300828324 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK272) (Lg_272) (by norm_num)
              · have hb272' : 219450 + 1 ≤ n := by omega
                by_cases hb276 : n ≤ 222976
                · by_cases hb277 : n ≤ 221200
                  · exact blk n 219451 221200 19710 12.308802806 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK273) (Lg_273) (by norm_num)
                  · have hb277' : 221200 + 1 ≤ n := by omega
                    exact blk n 221201 222976 19854 12.31683174 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK274) (Lg_274) (by norm_num)
                · have hb276' : 222976 + 1 ≤ n := by omega
                  exact blk n 222977 224758 20001 12.324823632 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK275) (Lg_275) (by norm_num)
            · have hb271' : 224758 + 1 ≤ n := by omega
              by_cases hb278 : n ≤ 231942
              · by_cases hb279 : n ≤ 228450
                · by_cases hb280 : n ≤ 226570
                  · exact blk n 224759 226570 20147 12.332885637 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK276) (Lg_276) (by norm_num)
                  · have hb280' : 226570 + 1 ≤ n := by omega
                    exact blk n 226571 228450 20296 12.341183294 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK277) (Lg_277) (by norm_num)
                · have hb279' : 228450 + 1 ≤ n := by omega
                  by_cases hb281 : n ≤ 230188
                  · exact blk n 228451 230188 20452 12.348791086 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK278) (Lg_278) (by norm_num)
                  · have hb281' : 230188 + 1 ≤ n := by omega
                    exact blk n 230189 231942 20595 12.356410945 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK279) (Lg_279) (by norm_num)
              · have hb278' : 231942 + 1 ≤ n := by omega
                by_cases hb282 : n ≤ 235918
                · by_cases hb283 : n ≤ 233916
                  · exact blk n 231943 233916 20738 12.364921694 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK280) (Lg_280) (by norm_num)
                  · have hb283' : 233916 + 1 ≤ n := by omega
                    exact blk n 233917 235918 20900 12.373480322 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK281) (Lg_281) (by norm_num)
                · have hb282' : 235918 + 1 ≤ n := by omega
                  exact blk n 235919 238092 21063 12.382695389 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK282) (Lg_282) (by norm_num)
      · have hb227' : 238092 + 1 ≤ n := by omega
        by_cases hb284 : n ≤ 312310
        · by_cases hb285 : n ≤ 270343
          · by_cases hb286 : n ≤ 253368
            · by_cases hb287 : n ≤ 246712
              · by_cases hb288 : n ≤ 242376
                · by_cases hb289 : n ≤ 240227
                  · exact blk n 238093 240227 21242 12.391662511 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK283) (Lg_283) (by norm_num)
                  · have hb289' : 240227 + 1 ≤ n := by omega
                    exact blk n 240228 242376 21417 12.400608217 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK284) (Lg_284) (by norm_num)
                · have hb288' : 242376 + 1 ≤ n := by omega
                  by_cases hb290 : n ≤ 244546
                  · exact blk n 242377 244546 21593 12.409561249 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK285) (Lg_285) (by norm_num)
                  · have hb290' : 244546 + 1 ≤ n := by omega
                    exact blk n 244547 246712 21770 12.418418479 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK286) (Lg_286) (by norm_num)
              · have hb287' : 246712 + 1 ≤ n := by omega
                by_cases hb291 : n ≤ 251062
                · by_cases hb292 : n ≤ 248820
                  · exact blk n 246713 248820 21948 12.426962855 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK287) (Lg_287) (by norm_num)
                  · have hb292' : 248820 + 1 ≤ n := by omega
                    exact blk n 248821 251062 22120 12.435973385 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK288) (Lg_288) (by norm_num)
                · have hb291' : 251062 + 1 ≤ n := by omega
                  exact blk n 251063 253368 22302 12.445158368 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK289) (Lg_289) (by norm_num)
            · have hb286' : 253368 + 1 ≤ n := by omega
              by_cases hb293 : n ≤ 262956
              · by_cases hb294 : n ≤ 257992
                · by_cases hb295 : n ≤ 255616
                  · exact blk n 253369 255616 22491 12.454030839 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK290) (Lg_290) (by norm_num)
                  · have hb295' : 255616 + 1 ≤ n := by omega
                    exact blk n 255617 257992 22674 12.463326032 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK291) (Lg_291) (by norm_num)
                · have hb294' : 257992 + 1 ≤ n := by omega
                  by_cases hb296 : n ≤ 260418
                  · exact blk n 257993 260418 22867 12.472729425 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK292) (Lg_292) (by norm_num)
                  · have hb296' : 260418 + 1 ≤ n := by omega
                    exact blk n 260419 262956 23064 12.482475296 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK293) (Lg_293) (by norm_num)
              · have hb293' : 262956 + 1 ≤ n := by omega
                by_cases hb297 : n ≤ 267892
                · by_cases hb298 : n ≤ 265512
                  · exact blk n 262957 265512 23271 12.492195554 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK294) (Lg_294) (by norm_num)
                  · have hb298' : 265512 + 1 ≤ n := by omega
                    exact blk n 265513 267892 23480 12.501159368 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK295) (Lg_295) (by norm_num)
                · have hb297' : 267892 + 1 ≤ n := by omega
                  exact blk n 267893 270343 23674 12.510308578 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK296) (Lg_296) (by norm_num)
          · have hb285' : 270343 + 1 ≤ n := by omega
            by_cases hb299 : n ≤ 289368
            · by_cases hb300 : n ≤ 280858
              · by_cases hb301 : n ≤ 275452
                · by_cases hb302 : n ≤ 272836
                  · exact blk n 270344 272836 23873 12.519530197 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK297) (Lg_297) (by norm_num)
                  · have hb302' : 272836 + 1 ≤ n := by omega
                    exact blk n 272837 275452 24074 12.529118375 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK298) (Lg_298) (by norm_num)
                · have hb301' : 275452 + 1 ≤ n := by omega
                  by_cases hb303 : n ≤ 278118
                  · exact blk n 275453 278118 24286 12.538797013 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK299) (Lg_299) (by norm_num)
                  · have hb303' : 278118 + 1 ≤ n := by omega
                    exact blk n 278119 280858 24502 12.548648947 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK300) (Lg_300) (by norm_num)
              · have hb300' : 280858 + 1 ≤ n := by omega
                by_cases hb304 : n ≤ 286452
                · by_cases hb305 : n ≤ 283606
                  · exact blk n 280859 283606 24724 12.558433251 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK301) (Lg_301) (by norm_num)
                  · have hb305' : 283606 + 1 ≤ n := by omega
                    exact blk n 283607 286452 24946 12.5684683 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK302) (Lg_302) (by norm_num)
                · have hb304' : 286452 + 1 ≤ n := by omega
                  exact blk n 286453 289368 25176 12.578648016 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK303) (Lg_303) (by norm_num)
            · have hb299' : 289368 + 1 ≤ n := by omega
              by_cases hb306 : n ≤ 302170
              · by_cases hb307 : n ≤ 295516
                · by_cases hb308 : n ≤ 292366
                  · exact blk n 289369 292366 25412 12.589008526 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK304) (Lg_304) (by norm_num)
                  · have hb308' : 292366 + 1 ≤ n := by omega
                    exact blk n 292367 295516 25653 12.599782693 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK305) (Lg_305) (by norm_num)
                · have hb307' : 295516 + 1 ≤ n := by omega
                  by_cases hb309 : n ≤ 298798
                  · exact blk n 295517 298798 25906 12.610888691 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK306) (Lg_306) (by norm_num)
                  · have hb309' : 298798 + 1 ≤ n := by omega
                    exact blk n 298799 302170 26171 12.622173908 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK307) (Lg_307) (by norm_num)
              · have hb306' : 302170 + 1 ≤ n := by omega
                by_cases hb310 : n ≤ 308808
                · by_cases hb311 : n ≤ 305419
                  · exact blk n 302171 305419 26444 12.632926134 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK308) (Lg_308) (by norm_num)
                  · have hb311' : 305419 + 1 ≤ n := by omega
                    exact blk n 305420 308808 26704 12.644022366 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK309) (Lg_309) (by norm_num)
                · have hb310' : 308808 + 1 ≤ n := by omega
                  exact blk n 308809 312310 26977 12.655362746 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK310) (Lg_310) (by norm_num)
        · have hb284' : 312310 + 1 ≤ n := by omega
          by_cases hb312 : n ≤ 363038
          · by_cases hb313 : n ≤ 336436
            · by_cases hb314 : n ≤ 325929
              · by_cases hb315 : n ≤ 319200
                · by_cases hb316 : n ≤ 315802
                  · exact blk n 312311 315802 27258 12.666543945 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK311) (Lg_311) (by norm_num)
                  · have hb316' : 315802 + 1 ≤ n := by omega
                    exact blk n 315803 319200 27540 12.677303852 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK312) (Lg_312) (by norm_num)
                · have hb315' : 319200 + 1 ≤ n := by omega
                  by_cases hb317 : n ≤ 322570
                  · exact blk n 319201 322570 27813 12.687861497 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK313) (Lg_313) (by norm_num)
                  · have hb317' : 322570 + 1 ≤ n := by omega
                    exact blk n 322571 325929 28084 12.698274741 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK314) (Lg_314) (by norm_num)
              · have hb314' : 325929 + 1 ≤ n := by omega
                by_cases hb318 : n ≤ 332850
                · by_cases hb319 : n ≤ 329346
                  · exact blk n 325930 329346 28353 12.70875862 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK315) (Lg_315) (by norm_num)
                  · have hb319' : 329346 + 1 ≤ n := by omega
                    exact blk n 329347 332850 28626 12.719397887 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK316) (Lg_316) (by norm_num)
                · have hb318' : 332850 + 1 ≤ n := by omega
                  exact blk n 332851 336436 28906 12.730171509 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK317) (Lg_317) (by norm_num)
            · have hb313' : 336436 + 1 ≤ n := by omega
              by_cases hb320 : n ≤ 351346
              · by_cases hb321 : n ≤ 343812
                · by_cases hb322 : n ≤ 340102
                  · exact blk n 336437 340102 29192 12.741068084 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK318) (Lg_318) (by norm_num)
                  · have hb322' : 340102 + 1 ≤ n := by omega
                    exact blk n 340103 343812 29485 12.751976577 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK319) (Lg_319) (by norm_num)
                · have hb321' : 343812 + 1 ≤ n := by omega
                  by_cases hb323 : n ≤ 347562
                  · exact blk n 343813 347562 29781 12.762883701 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK320) (Lg_320) (by norm_num)
                  · have hb323' : 347562 + 1 ≤ n := by omega
                    exact blk n 347563 351346 30081 12.773770968 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK321) (Lg_321) (by norm_num)
              · have hb320' : 351346 + 1 ≤ n := by omega
                by_cases hb324 : n ≤ 358906
                · by_cases hb325 : n ≤ 355048
                  · exact blk n 351347 355048 30383 12.784307591 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK322) (Lg_322) (by norm_num)
                  · have hb325' : 355048 + 1 ≤ n := by omega
                    exact blk n 355049 358906 30677 12.795173728 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK323) (Lg_323) (by norm_num)
                · have hb324' : 358906 + 1 ≤ n := by omega
                  exact blk n 358907 363038 30983 12.806686492 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK324) (Lg_324) (by norm_num)
          · have hb312' : 363038 + 1 ≤ n := by omega
            by_cases hb326 : n ≤ 394618
            · by_cases hb327 : n ≤ 380446
              · by_cases hb328 : n ≤ 371508
                · by_cases hb329 : n ≤ 367120
                  · exact blk n 363039 367120 31312 12.817930495 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK325) (Lg_325) (by norm_num)
                  · have hb329' : 367120 + 1 ≤ n := by omega
                    exact blk n 367121 371508 31634 12.829882991 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK326) (Lg_326) (by norm_num)
                · have hb328' : 371508 + 1 ≤ n := by omega
                  by_cases hb330 : n ≤ 375930
                  · exact blk n 371509 375930 31983 12.841785831 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK327) (Lg_327) (by norm_num)
                  · have hb330' : 375930 + 1 ≤ n := by omega
                    exact blk n 375931 380446 32333 12.853798706 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK328) (Lg_328) (by norm_num)
              · have hb327' : 380446 + 1 ≤ n := by omega
                by_cases hb331 : n ≤ 389940
                · by_cases hb332 : n ≤ 385108
                  · exact blk n 380447 385108 32690 12.866052745 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK329) (Lg_329) (by norm_num)
                  · have hb332' : 385108 + 1 ≤ n := by omega
                    exact blk n 385109 389940 33059 12.878599875 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK330) (Lg_330) (by norm_num)
                · have hb331' : 389940 + 1 ≤ n := by omega
                  exact blk n 389941 394618 33442 12.890596593 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK331) (Lg_331) (by norm_num)
            · have hb326' : 394618 + 1 ≤ n := by omega
              by_cases hb333 : n ≤ 414990
              · by_cases hb334 : n ≤ 404448
                · by_cases hb335 : n ≤ 399408
                  · exact blk n 394619 399408 33812 12.902734915 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK332) (Lg_332) (by norm_num)
                  · have hb335' : 399408 + 1 ≤ n := by omega
                    exact blk n 399409 404448 34189 12.915353591 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK333) (Lg_333) (by norm_num)
                · have hb334' : 404448 + 1 ≤ n := by omega
                  by_cases hb336 : n ≤ 409710
                  · exact blk n 404449 409710 34585 12.928363917 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK334) (Lg_334) (by norm_num)
                  · have hb336' : 409710 + 1 ≤ n := by omega
                    exact blk n 409711 414990 35000 12.941251082 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK335) (Lg_335) (by norm_num)
              · have hb333' : 414990 + 1 ≤ n := by omega
                by_cases hb337 : n ≤ 425818
                · by_cases hb338 : n ≤ 420348
                  · exact blk n 414991 420348 35416 12.954162237 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK336) (Lg_336) (by norm_num)
                  · have hb338' : 420348 + 1 ≤ n := by omega
                    exact blk n 420349 425818 35837 12.967175265 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK337) (Lg_337) (by norm_num)
                · have hb337' : 425818 + 1 ≤ n := by omega
                  exact blk n 425819 431368 36267 12.980209003 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK338) (Lg_338) (by norm_num)
    · have hb226' : 431368 + 1 ≤ n := by omega
      by_cases hb339 : n ≤ 1022652
      · by_cases hb340 : n ≤ 639450
        · by_cases hb341 : n ≤ 520942
          · by_cases hb342 : n ≤ 473263
            · by_cases hb343 : n ≤ 454182
              · by_cases hb344 : n ≤ 442446
                · by_cases hb345 : n ≤ 436790
                  · exact blk n 431369 436790 36705 12.992778318 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK339) (Lg_339) (by norm_num)
                  · have hb345' : 436790 + 1 ≤ n := by omega
                    exact blk n 436791 442446 37129 13.005727333 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK340) (Lg_340) (by norm_num)
                · have hb344' : 442446 + 1 ≤ n := by omega
                  by_cases hb346 : n ≤ 448186
                  · exact blk n 442447 448186 37572 13.018700668 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK341) (Lg_341) (by norm_num)
                  · have hb346' : 448186 + 1 ≤ n := by omega
                    exact blk n 448187 454182 38021 13.032079043 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK342) (Lg_342) (by norm_num)
              · have hb343' : 454182 + 1 ≤ n := by omega
                by_cases hb347 : n ≤ 466852
                · by_cases hb348 : n ≤ 460402
                  · exact blk n 454183 460402 38489 13.045773994 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK343) (Lg_343) (by norm_num)
                  · have hb348' : 460402 + 1 ≤ n := by omega
                    exact blk n 460403 466852 38974 13.059783491 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK344) (Lg_344) (by norm_num)
                · have hb347' : 466852 + 1 ≤ n := by omega
                  exact blk n 466853 473263 39479 13.073515895 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK345) (Lg_345) (by norm_num)
            · have hb342' : 473263 + 1 ≤ n := by omega
              by_cases hb349 : n ≤ 499818
              · by_cases hb350 : n ≤ 486376
                · by_cases hb351 : n ≤ 479628
                  · exact blk n 473264 479628 39980 13.086965077 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK346) (Lg_346) (by norm_num)
                  · have hb351' : 479628 + 1 ≤ n := by omega
                    exact blk n 479629 486376 40474 13.101034314 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK347) (Lg_347) (by norm_num)
                · have hb350' : 486376 + 1 ≤ n := by omega
                  by_cases hb352 : n ≤ 493132
                  · exact blk n 486377 493132 41000 13.114924803 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK348) (Lg_348) (by norm_num)
                  · have hb352' : 493132 + 1 ≤ n := by omega
                    exact blk n 493133 499818 41526 13.128483039 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK349) (Lg_349) (by norm_num)
              · have hb349' : 499818 + 1 ≤ n := by omega
                by_cases hb353 : n ≤ 513780
                · by_cases hb354 : n ≤ 506698
                  · exact blk n 499819 506698 42045 13.14224805 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK350) (Lg_350) (by norm_num)
                  · have hb354' : 506698 + 1 ≤ n := by omega
                    exact blk n 506699 513780 42579 13.156224818 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK351) (Lg_351) (by norm_num)
                · have hb353' : 513780 + 1 ≤ n := by omega
                  exact blk n 513781 520942 43128 13.170164637 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK352) (Lg_352) (by norm_num)
          · have hb341' : 520942 + 1 ≤ n := by omega
            by_cases hb355 : n ≤ 576019
            · by_cases hb356 : n ≤ 551038
              · by_cases hb357 : n ≤ 535588
                · by_cases hb358 : n ≤ 528106
                  · exact blk n 520943 528106 43684 13.183916648 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK353) (Lg_353) (by norm_num)
                  · have hb358' : 528106 + 1 ≤ n := by omega
                    exact blk n 528107 535588 44237 13.198084259 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK354) (Lg_354) (by norm_num)
                · have hb357' : 535588 + 1 ≤ n := by omega
                  by_cases hb359 : n ≤ 543216
                  · exact blk n 535589 543216 44815 13.21232655 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK355) (Lg_355) (by norm_num)
                  · have hb359' : 543216 + 1 ≤ n := by omega
                    exact blk n 543217 551038 45404 13.226725979 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK356) (Lg_356) (by norm_num)
              · have hb356' : 551038 + 1 ≤ n := by omega
                by_cases hb360 : n ≤ 567600
                · by_cases hb361 : n ≤ 559182
                  · exact blk n 551039 559182 46006 13.24150536 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK357) (Lg_357) (by norm_num)
                  · have hb361' : 559182 + 1 ≤ n := by omega
                    exact blk n 559183 567600 46633 13.256559493 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK358) (Lg_358) (by norm_num)
                · have hb360' : 567600 + 1 ≤ n := by omega
                  exact blk n 567601 576019 47283 13.271392122 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK359) (Lg_359) (by norm_num)
            · have hb355' : 576019 + 1 ≤ n := by omega
              by_cases hb362 : n ≤ 610968
              · by_cases hb363 : n ≤ 593250
                · by_cases hb364 : n ≤ 584608
                  · exact blk n 576020 584608 47930 13.286303089 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK360) (Lg_360) (by norm_num)
                  · have hb364' : 584608 + 1 ≤ n := by omega
                    exact blk n 584609 593250 48591 13.301085645 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK361) (Lg_361) (by norm_num)
                · have hb363' : 593250 + 1 ≤ n := by omega
                  by_cases hb365 : n ≤ 602086
                  · exact blk n 593251 602086 49254 13.315979872 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK362) (Lg_362) (by norm_num)
                  · have hb365' : 602086 + 1 ≤ n := by omega
                    exact blk n 602087 610968 49932 13.330731918 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK363) (Lg_363) (by norm_num)
              · have hb362' : 610968 + 1 ≤ n := by omega
                by_cases hb366 : n ≤ 629568
                · by_cases hb367 : n ≤ 620002
                  · exact blk n 610969 620002 50612 13.34551829 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK364) (Lg_364) (by norm_num)
                  · have hb367' : 620002 + 1 ≤ n := by omega
                    exact blk n 620003 629568 51302 13.360947273 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK365) (Lg_365) (by norm_num)
                · have hb366' : 629568 + 1 ≤ n := by omega
                  exact blk n 629569 639450 52032 13.376643751 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK366) (Lg_366) (by norm_num)
        · have hb340' : 639450 + 1 ≤ n := by omega
          by_cases hb368 : n ≤ 801958
          · by_cases hb369 : n ≤ 714672
            · by_cases hb370 : n ≤ 681126
              · by_cases hb371 : n ≤ 659862
                · by_cases hb372 : n ≤ 649510
                  · exact blk n 639451 649510 52787 13.392376021 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK367) (Lg_367) (by norm_num)
                  · have hb372' : 649510 + 1 ≤ n := by omega
                    exact blk n 649511 659862 53553 13.40831419 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK368) (Lg_368) (by norm_num)
                · have hb371' : 659862 + 1 ≤ n := by omega
                  by_cases hb373 : n ≤ 670456
                  · exact blk n 659863 670456 54342 13.424369063 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK369) (Lg_369) (by norm_num)
                  · have hb373' : 670456 + 1 ≤ n := by omega
                    exact blk n 670457 681126 55149 13.440283605 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK370) (Lg_370) (by norm_num)
              · have hb370' : 681126 + 1 ≤ n := by omega
                by_cases hb374 : n ≤ 703308
                · by_cases hb375 : n ≤ 692088
                  · exact blk n 681127 692088 55960 13.456377544 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK371) (Lg_371) (by norm_num)
                  · have hb375' : 692088 + 1 ≤ n := by omega
                    exact blk n 692089 703308 56792 13.472589356 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK372) (Lg_372) (by norm_num)
                · have hb374' : 703308 + 1 ≤ n := by omega
                  exact blk n 703309 714672 57643 13.488747284 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK373) (Lg_373) (by norm_num)
            · have hb369' : 714672 + 1 ≤ n := by omega
              by_cases hb376 : n ≤ 763030
              · by_cases hb377 : n ≤ 737998
                · by_cases hb378 : n ≤ 726220
                  · exact blk n 714673 726220 58505 13.504905746 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK374) (Lg_374) (by norm_num)
                  · have hb378' : 726220 + 1 ≤ n := by omega
                    exact blk n 726221 737998 59379 13.521123972 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK375) (Lg_375) (by norm_num)
                · have hb377' : 737998 + 1 ≤ n := by omega
                  by_cases hb379 : n ≤ 750436
                  · exact blk n 737999 750436 60267 13.537977677 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK376) (Lg_376) (by norm_num)
                  · have hb379' : 750436 + 1 ≤ n := by omega
                    exact blk n 750437 763030 61206 13.554759921 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK377) (Lg_377) (by norm_num)
              · have hb376' : 763030 + 1 ≤ n := by omega
                by_cases hb380 : n ≤ 788812
                · by_cases hb381 : n ≤ 775806
                  · exact blk n 763031 775806 62157 13.571503693 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK378) (Lg_378) (by norm_num)
                  · have hb381' : 775806 + 1 ≤ n := by omega
                    exact blk n 775807 788812 63120 13.588268194 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK379) (Lg_379) (by norm_num)
                · have hb380' : 788812 + 1 ≤ n := by omega
                  exact blk n 788813 801958 64099 13.604933762 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK380) (Lg_380) (by norm_num)
          · have hb368' : 801958 + 1 ≤ n := by omega
            by_cases hb382 : n ≤ 902962
            · by_cases hb383 : n ≤ 857820
              · by_cases hb384 : n ≤ 829186
                · by_cases hb385 : n ≤ 815526
                  · exact blk n 801959 815526 65087 13.621852354 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK381) (Lg_381) (by norm_num)
                  · have hb385' : 815526 + 1 ≤ n := by omega
                    exact blk n 815527 829186 66106 13.63860228 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK382) (Lg_382) (by norm_num)
                · have hb384' : 829186 + 1 ≤ n := by omega
                  by_cases hb386 : n ≤ 843298
                  · exact blk n 829187 843298 67130 13.655621381 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK383) (Lg_383) (by norm_num)
                  · have hb386' : 843298 + 1 ≤ n := by omega
                    exact blk n 843299 857820 68186 13.672841866 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK384) (Lg_384) (by norm_num)
              · have hb383' : 857820 + 1 ≤ n := by omega
                by_cases hb387 : n ≤ 887449
                · by_cases hb388 : n ≤ 872452
                  · exact blk n 857821 872452 69274 13.689899058 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK385) (Lg_385) (by norm_num)
                  · have hb388' : 872452 + 1 ≤ n := by omega
                    exact blk n 872453 887449 70368 13.707088543 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK386) (Lg_386) (by norm_num)
                · have hb387' : 887449 + 1 ≤ n := by omega
                  exact blk n 887450 902962 71486 13.724568985 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK387) (Lg_387) (by norm_num)
            · have hb382' : 902962 + 1 ≤ n := by omega
              by_cases hb389 : n ≤ 968502
              · by_cases hb390 : n ≤ 934810
                · by_cases hb391 : n ≤ 918750
                  · exact blk n 902963 918750 72643 13.742053664 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK388) (Lg_388) (by norm_num)
                  · have hb391' : 918750 + 1 ≤ n := by omega
                    exact blk n 918751 934810 73819 13.759533937 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK389) (Lg_389) (by norm_num)
                · have hb390' : 934810 + 1 ≤ n := by omega
                  by_cases hb392 : n ≤ 951388
                  · exact blk n 934811 951388 75013 13.777268023 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK390) (Lg_390) (by norm_num)
                  · have hb392' : 951388 + 1 ≤ n := by omega
                    exact blk n 951389 968502 76244 13.795256478 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK391) (Lg_391) (by norm_num)
              · have hb389' : 968502 + 1 ≤ n := by omega
                by_cases hb393 : n ≤ 1004370
                · by_cases hb394 : n ≤ 986238
                  · exact blk n 968503 986238 77512 13.813569296 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK392) (Lg_392) (by norm_num)
                  · have hb394' : 986238 + 1 ≤ n := by omega
                    exact blk n 986239 1004370 78827 13.831954311 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK393) (Lg_393) (by norm_num)
                · have hb393' : 1004370 + 1 ≤ n := by omega
                  exact blk n 1004371 1022652 80171 13.850156767 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK394) (Lg_394) (by norm_num)
      · have hb339' : 1022652 + 1 ≤ n := by omega
        by_cases hb395 : n ≤ 1776250
        · by_cases hb396 : n ≤ 1333488
          · by_cases hb397 : n ≤ 1165666
            · by_cases hb398 : n ≤ 1101752
              · by_cases hb399 : n ≤ 1061226
                · by_cases hb400 : n ≤ 1041558
                  · exact blk n 1022653 1041558 81521 13.868643995 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK395) (Lg_395) (by norm_num)
                  · have hb400' : 1041558 + 1 ≤ n := by omega
                    exact blk n 1041559 1061226 82915 13.887527245 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK396) (Lg_396) (by norm_num)
                · have hb399' : 1061226 + 1 ≤ n := by omega
                  by_cases hb401 : n ≤ 1081228
                  · exact blk n 1061227 1081228 84367 13.906375257 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK397) (Lg_397) (by norm_num)
                  · have hb401' : 1081228 + 1 ≤ n := by omega
                    exact blk n 1081229 1101752 85840 13.925357378 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK398) (Lg_398) (by norm_num)
              · have hb398' : 1101752 + 1 ≤ n := by omega
                by_cases hb402 : n ≤ 1144006
                · by_cases hb403 : n ≤ 1122550
                  · exact blk n 1101753 1122550 87351 13.944234585 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK399) (Lg_399) (by norm_num)
                  · have hb403' : 1122550 + 1 ≤ n := by omega
                    exact blk n 1122551 1144006 88878 13.963348211 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK400) (Lg_400) (by norm_num)
                · have hb402' : 1144006 + 1 ≤ n := by omega
                  exact blk n 1144007 1165666 90454 13.982281679 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK401) (Lg_401) (by norm_num)
            · have hb397' : 1165666 + 1 ≤ n := by omega
              by_cases hb404 : n ≤ 1257826
              · by_cases hb405 : n ≤ 1210398
                · by_cases hb406 : n ≤ 1187560
                  · exact blk n 1165667 1187560 92043 14.001064075 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK402) (Lg_402) (by norm_num)
                  · have hb406' : 1187560 + 1 ≤ n := by omega
                    exact blk n 1187561 1210398 93643 14.020295104 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK403) (Lg_403) (by norm_num)
                · have hb405' : 1210398 + 1 ≤ n := by omega
                  by_cases hb407 : n ≤ 1233760
                  · exact blk n 1210399 1233760 95313 14.039596194 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK404) (Lg_404) (by norm_num)
                  · have hb407' : 1233760 + 1 ≤ n := by omega
                    exact blk n 1233761 1257826 97017 14.059102419 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK405) (Lg_405) (by norm_num)
              · have hb404' : 1257826 + 1 ≤ n := by omega
                by_cases hb408 : n ≤ 1307538
                · by_cases hb409 : n ≤ 1282348
                  · exact blk n 1257827 1282348 98773 14.078597962 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK406) (Lg_406) (by norm_num)
                  · have hb409' : 1282348 + 1 ≤ n := by omega
                    exact blk n 1282349 1307538 100558 14.098241616 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK407) (Lg_407) (by norm_num)
                · have hb408' : 1307538 + 1 ≤ n := by omega
                  exact blk n 1307539 1333488 102389 14.118088076 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK408) (Lg_408) (by norm_num)
          · have hb396' : 1333488 + 1 ≤ n := by omega
            by_cases hb410 : n ≤ 1534288
            · by_cases hb411 : n ≤ 1444278
              · by_cases hb412 : n ≤ 1387500
                · by_cases hb413 : n ≤ 1360212
                  · exact blk n 1333489 1360212 104273 14.138128752 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK409) (Lg_409) (by norm_num)
                  · have hb413' : 1360212 + 1 ≤ n := by omega
                    exact blk n 1360213 1387500 106212 14.158190331 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK410) (Lg_410) (by norm_num)
                · have hb412' : 1387500 + 1 ≤ n := by omega
                  by_cases hb414 : n ≤ 1415590
                  · exact blk n 1387501 1415590 108189 14.178435377 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK411) (Lg_411) (by norm_num)
                  · have hb414' : 1415590 + 1 ≤ n := by omega
                    exact blk n 1415591 1444278 110221 14.198701132 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK412) (Lg_412) (by norm_num)
              · have hb411' : 1444278 + 1 ≤ n := by omega
                by_cases hb415 : n ≤ 1503460
                · by_cases hb416 : n ≤ 1473568
                  · exact blk n 1444279 1473568 112295 14.218981162 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK413) (Lg_413) (by norm_num)
                  · have hb416' : 1473568 + 1 ≤ n := by omega
                    exact blk n 1473569 1503460 114409 14.239266619 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK414) (Lg_414) (by norm_num)
                · have hb415' : 1503460 + 1 ≤ n := by omega
                  exact blk n 1503461 1534288 116562 14.259771322 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK415) (Lg_415) (by norm_num)
            · have hb410' : 1534288 + 1 ≤ n := by omega
              by_cases hb417 : n ≤ 1666896
              · by_cases hb418 : n ≤ 1598766
                · by_cases hb419 : n ≤ 1565890
                  · exact blk n 1534289 1565890 118780 14.280368499 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK416) (Lg_416) (by norm_num)
                  · have hb419' : 1565890 + 1 ≤ n := by omega
                    exact blk n 1565891 1598766 121049 14.301363589 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK417) (Lg_417) (by norm_num)
                · have hb418' : 1598766 + 1 ≤ n := by omega
                  by_cases hb420 : n ≤ 1632310
                  · exact blk n 1598767 1632310 123409 14.322344771 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK418) (Lg_418) (by norm_num)
                  · have hb420' : 1632310 + 1 ≤ n := by omega
                    exact blk n 1632311 1666896 125812 14.343533149 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK419) (Lg_419) (by norm_num)
              · have hb417' : 1666896 + 1 ≤ n := by omega
                by_cases hb421 : n ≤ 1738650
                · by_cases hb422 : n ≤ 1702008
                  · exact blk n 1666897 1702008 128290 14.364597451 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK420) (Lg_420) (by norm_num)
                  · have hb422' : 1702008 + 1 ≤ n := by omega
                    exact blk n 1702009 1738650 130796 14.38612614 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK421) (Lg_421) (by norm_num)
                · have hb421' : 1738650 + 1 ≤ n := by omega
                  exact blk n 1738651 1776250 133411 14.407752115 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK422) (Lg_422) (by norm_num)
        · have hb395' : 1776250 + 1 ≤ n := by omega
          by_cases hb423 : n ≤ 2414980
          · by_cases hb424 : n ≤ 2065403
            · by_cases hb425 : n ≤ 1935120
              · by_cases hb426 : n ≤ 1854112
                · by_cases hb427 : n ≤ 1814650
                  · exact blk n 1776251 1814650 136092 14.429370694 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK423) (Lg_423) (by norm_num)
                  · have hb427' : 1814650 + 1 ≤ n := by omega
                    exact blk n 1814651 1854112 138825 14.451117037 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK424) (Lg_424) (by norm_num)
                · have hb426' : 1854112 + 1 ≤ n := by omega
                  by_cases hb428 : n ≤ 1894062
                  · exact blk n 1854113 1894062 141633 14.47266374 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK425) (Lg_425) (by norm_num)
                  · have hb428' : 1894062 + 1 ≤ n := by omega
                    exact blk n 1894063 1935120 144468 14.494340961 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK426) (Lg_426) (by norm_num)
              · have hb425' : 1935120 + 1 ≤ n := by omega
                by_cases hb429 : n ≤ 2020978
                · by_cases hb430 : n ≤ 1977756
                  · exact blk n 1935121 1977756 147376 14.516373704 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK427) (Lg_427) (by norm_num)
                  · have hb430' : 1977756 + 1 ≤ n := by omega
                    exact blk n 1977757 2020978 150397 14.538227765 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK428) (Lg_428) (by norm_num)
                · have hb429' : 2020978 + 1 ≤ n := by omega
                  exact blk n 2020979 2065403 153452 14.560209697 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK429) (Lg_429) (by norm_num)
            · have hb424' : 2065403 + 1 ≤ n := by omega
              by_cases hb431 : n ≤ 2256376
              · by_cases hb432 : n ≤ 2157988
                · by_cases hb433 : n ≤ 2111166
                  · exact blk n 2065404 2111166 156586 14.582366632 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK430) (Lg_430) (by norm_num)
                  · have hb433' : 2111166 + 1 ≤ n := by omega
                    exact blk n 2111167 2157988 159813 14.604544898 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK431) (Lg_431) (by norm_num)
                · have hb432' : 2157988 + 1 ≤ n := by omega
                  by_cases hb434 : n ≤ 2206498
                  · exact blk n 2157989 2206498 163106 14.627024171 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK432) (Lg_432) (by norm_num)
                  · have hb434' : 2206498 + 1 ≤ n := by omega
                    exact blk n 2206499 2256376 166515 14.649629223 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK433) (Lg_433) (by norm_num)
              · have hb431' : 2256376 + 1 ≤ n := by omega
                by_cases hb435 : n ≤ 2360496
                · by_cases hb436 : n ≤ 2307478
                  · exact blk n 2256377 2307478 170017 14.672277045 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK434) (Lg_434) (by norm_num)
                  · have hb436' : 2307478 + 1 ≤ n := by omega
                    exact blk n 2307479 2360496 173595 14.695253646 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK435) (Lg_435) (by norm_num)
                · have hb435' : 2360496 + 1 ≤ n := by omega
                  exact blk n 2360497 2414980 177305 14.718335236 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK436) (Lg_436) (by norm_num)
          · have hb423' : 2414980 + 1 ≤ n := by omega
            by_cases hb437 : n ≤ 2840280
            · by_cases hb438 : n ≤ 2648506
              · by_cases hb439 : n ≤ 2528808
                · by_cases hb440 : n ≤ 2471058
                  · exact blk n 2414981 2471058 181112 14.741556133 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK437) (Lg_437) (by norm_num)
                  · have hb440' : 2471058 + 1 ≤ n := by omega
                    exact blk n 2471059 2528808 185024 14.76492669 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK438) (Lg_438) (by norm_num)
                · have hb439' : 2528808 + 1 ≤ n := by omega
                  by_cases hb441 : n ≤ 2587840
                  · exact blk n 2528809 2587840 189050 14.788270495 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK439) (Lg_439) (by norm_num)
                  · have hb441' : 2587840 + 1 ≤ n := by omega
                    exact blk n 2587841 2648506 193157 14.811713212 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK440) (Lg_440) (by norm_num)
              · have hb438' : 2648506 + 1 ≤ n := by omega
                by_cases hb442 : n ≤ 2775010
                · by_cases hb443 : n ≤ 2710758
                  · exact blk n 2648507 2710758 197372 14.835217785 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK441) (Lg_441) (by norm_num)
                  · have hb443' : 2710758 + 1 ≤ n := by omega
                    exact blk n 2710759 2775010 201688 14.858920381 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK442) (Lg_442) (by norm_num)
                · have hb442' : 2775010 + 1 ≤ n := by omega
                  exact blk n 2775011 2840280 206143 14.882441017 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK443) (Lg_443) (by norm_num)
            · have hb437' : 2840280 + 1 ≤ n := by omega
              by_cases hb444 : n ≤ 3124398
              · by_cases hb445 : n ≤ 2978112
                · by_cases hb446 : n ≤ 2908026
                  · exact blk n 2840281 2908026 210654 14.906292891 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK444) (Lg_444) (by norm_num)
                  · have hb446' : 2908026 + 1 ≤ n := by omega
                    exact blk n 2908027 2978112 215330 14.930393776 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK445) (Lg_445) (by norm_num)
                · have hb445' : 2978112 + 1 ≤ n := by omega
                  by_cases hb447 : n ≤ 3050380
                  · exact blk n 2978113 3050380 220162 14.954660157 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK446) (Lg_446) (by norm_num)
                  · have hb447' : 3050380 + 1 ≤ n := by omega
                    exact blk n 3050381 3124398 225139 14.978925331 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK447) (Lg_447) (by norm_num)
              · have hb444' : 3124398 + 1 ≤ n := by omega
                by_cases hb448 : n ≤ 3277656
                · by_cases hb449 : n ≤ 3200212
                  · exact blk n 3124399 3200212 230229 15.003190486 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK448) (Lg_448) (by norm_num)
                  · have hb449' : 3200212 + 1 ≤ n := by omega
                    exact blk n 3200213 3277656 235436 15.027390133 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK449) (Lg_449) (by norm_num)
                · have hb448' : 3277656 + 1 ≤ n := by omega
                  exact blk n 3277657 3299999 236900 15.034206895 (by omega) (by omega) (by omega) (le_trans (Nat.monotone_primeCounting (by omega)) KK450) (Lg_450) (by norm_num)

/-- PROVED from the leaves: `exp 15 < 3300000`. -/
private theorem exp15_lt : Real.exp 15 < 3300000 := by
  have h : Real.exp 15 = Real.exp 1 ^ 15 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have he := Real.exp_one_lt_d9
  calc Real.exp 1 ^ 15 < (2.7182818286 : ℝ) ^ 15 :=
        pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    _ < 3300000 := by norm_num

/-- PROVED from the leaves, with exactly the statement `ChebyshevBoundsFrom 96098` unfolded. -/
theorem chebyshev_pi_bounds_from_96098_of_leaves :
    ∀ n : ℕ, 96098 ≤ n →
      (0.92129 : ℝ) * n / Real.log n ≤ (Nat.primeCounting n : ℝ) ∧
        (Nat.primeCounting n : ℝ) ≤ 1.10555 * n / Real.log n := by
  intro n hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlog : 0 < Real.log n := Real.log_pos hn1
  have hn0 : (0 : ℝ) < n := by linarith
  constructor
  · have h := rs_pi_gt_div_log n (by omega)
    have h2 : (0.92129 : ℝ) * n / Real.log n ≤ (n : ℝ) / Real.log n := by
      apply div_le_div_of_nonneg_right _ hlog.le
      nlinarith
    linarith
  · by_cases hs : n < 3300000
    · exact pi_upper_finite_96098_3300000 n hn hs
    · have hbig : (3300000 : ℝ) ≤ n := by exact_mod_cast (by omega : 3300000 ≤ n)
      have h15 : 15 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le hn0]
        linarith [exp15_lt]
      have h := rs_pi_lt_div_log_mul n (by omega)
      have hq : 3 / (2 * Real.log n) ≤ 1 / 10 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hd : 0 ≤ (n : ℝ) / Real.log n := by positivity
      have h3 : (n : ℝ) / Real.log n * (1 + 3 / (2 * Real.log n)) ≤ 1.10555 * n / Real.log n := by
        rw [mul_div_assoc]
        have : (1 + 3 / (2 * Real.log n)) ≤ 1.10555 := by linarith
        nlinarith
      linarith

end LeanLab.ChebyshevExplicit.Novelty1615
