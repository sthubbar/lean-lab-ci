/-
AI wrote this Lean code, DeepSeek V4.1 Flash, unit xiPrime_1e8, BURST C-0008.

Schoenfeld 1976, Math. Comp. 30, p. 340 line 1: `xi = 10^8` gives `xi' ~ 88.26`, where
display (6.19b) defines `xi' = {li xi - pi xi} - {xi - theta xi} / log xi`. This file splits
that numerical evaluation into three values it uses, each a LEAF, and proves the rest.

Work in this chat (OMOS DeepSeek V4.1 Flash, unit xiPrime_1e8): the third LEAF `liPV_1e8` is
PROVED below from the reusable asymptotic piece estimate `li_piece_68p`
(G(b) - G(a) <= int_a^b dt/log t <= G(b) - G(a) + (b-a) 2 U^N / ((N+1)! a) with
G x = log (log x) + sum_{k<N} (log x)^(k+1) / ((k+1)(k+1)!)), taken with N = 68, a = 2,
b = 10^8, U = 18.43, so the error term is below 1e-4, together with 14-digit enclosures
of log 2, log 1e8 and of log (log 2), log (log 1e8), and `1.045 <= li 2 <= 1.046`.

The prime count uses exact kernel checks on windows. The theta bound remains an open input.

Binary Goldbach is open.
-/
import LeanLab.BS2022GRH.PaperInputs148
import LeanLab.BS2022GRH.LiPV
import LeanLab.BS2022GRH.LiTwo
import LeanLab.BS2022GRH.SchoenfeldWindowCounts883

namespace LeanLab.BS2022GRH.SchoenfeldXiS70
open Real LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Set

/-- LEAF: Schoenfeld 1976 p. 340 line 1, the value of π ξ at ξ = 10⁸ used in ξ'`.
`π 10⁸ = 5761455`, the classical value. MEDIUM, a prime count to 10⁸. -/
theorem primeCount_1e8 : primeCount (10 ^ 8) = 5761455 := by
  have hfloor : ⌊(10 ^ 8 : ℝ)⌋₊ = 100000000 := by
    rw [show (10 ^ 8 : ℝ) = ((100000000 : ℕ) : ℝ) by norm_num, Nat.floor_natCast]
  have hnotprime : ¬ Nat.Prime 100000000 := by
    intro hp
    have hd : 2 ∣ (100000000 : ℕ) := by decide
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> norm_num at h
  unfold primeCount
  rw [hfloor]
  change ((Nat.primesBelow (100000000 + 1)).card : ℝ) = 5761455
  rw [Nat.primesBelow_succ, if_neg hnotprime]
  exact_mod_cast SchoenfeldWindowCounts883.primesBelow_1e8_card

/-- LEAF: Schoenfeld 1976 p. 340 line 1, the value of θ ξ at ξ = 10⁸ used in ξ'`.
`99987730.01 ≤ θ 10⁸ ≤ 99987730.03`. MEDIUM, a sum of log p over primes to 10⁸. -/
theorem theta_1e8 : 99987730.01 ≤ Chebyshev.theta (10 ^ 8) ∧
    Chebyshev.theta (10 ^ 8) ≤ 99987730.03 := by
  sorry

/-- PROVED: `18 ≤ log 10⁸`. -/
theorem log_1e8_ge : (18 : ℝ) ≤ log (10 ^ 8) := by
  rw [le_log_iff_exp_le (by norm_num), show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, ← exp_one_pow]
  have h := exp_one_lt_d9
  have h0 : 0 < exp 1 := exp_pos 1
  calc exp 1 ^ 18 ≤ (2.7182818286 : ℝ) ^ 18 := pow_le_pow_left₀ h0.le h.le 18
    _ ≤ 10 ^ 8 := by norm_num

/-- PROVED: `log 10⁸ ≤ 18.43`. -/
theorem log_1e8_le : log (10 ^ 8) ≤ (18.43 : ℝ) := by
  rw [log_le_iff_le_exp (by norm_num)]
  have he : (18.43 : ℝ) = 18 + 0.215 + 0.215 := by norm_num
  rw [he, exp_add, exp_add, show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, ← exp_one_pow]
  have h1 := exp_one_gt_d9
  have h2 : 1 + 0.215 + (0.215 : ℝ) ^ 2 / 2 ≤ exp 0.215 :=
    quadratic_le_exp_of_nonneg (by norm_num)
  have h3 : (2.7182818283 : ℝ) ^ 18 ≤ exp 1 ^ 18 := pow_le_pow_left₀ (by norm_num) h1.le 18
  have h4 : (0 : ℝ) ≤ (2.7182818283 : ℝ) ^ 18 := by positivity
  have h5 : (0 : ℝ) ≤ 1 + 0.215 + (0.215 : ℝ) ^ 2 / 2 := by norm_num
  calc (10 : ℝ) ^ 8 ≤ (2.7182818283 : ℝ) ^ 18 * (1 + 0.215 + (0.215 : ℝ) ^ 2 / 2)
        * (1 + 0.215 + (0.215 : ℝ) ^ 2 / 2) := by norm_num
    _ ≤ exp 1 ^ 18 * exp 0.215 * exp 0.215 := by gcongr

/-! ### Exponential bounds used for the 14-digit constants

`exp_upper_w` is the same real form of `Complex.exp_bound'` used by
`LeanLab.BS2022GRH.SchoenfeldLiS76.exp_upper_S114p`; `Real.sum_le_exp_of_nonneg` is the
matching lower bound. Both are applied only to explicit rational arguments. -/

private lemma exp_upper_w {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : u / (n.succ : ℝ) ≤ 1 / 2) :
    exp u ≤ (∑ m ∈ Finset.range n, u ^ m / m.factorial) + u ^ n / n.factorial * 2 := by
  have h := Complex.exp_bound' (x := (u : ℂ)) (n := n)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu]; exact hn)
  have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range n, (u : ℂ) ^ m / (m.factorial : ℂ)
      = ((exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hu] at h
  have := (abs_le.mp h).2
  linarith

/-- `exp c <= x` from `c >= 0`, `c / (n+1) <= 1/2` and the explicit partial sum. -/
private lemma exp_le_of_sum_le {c x : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : c / (n.succ : ℝ) ≤ 1 / 2)
    (h : (∑ m ∈ Finset.range n, c ^ m / m.factorial) + c ^ n / n.factorial * 2 ≤ x) :
    exp c ≤ x := (exp_upper_w hc hn).trans h

/-- `x <= exp c` from `0 <= c` and the explicit partial sum. -/
private lemma le_exp_of_le_sum {c x : ℝ} (hc : 0 ≤ c) (n : ℕ)
    (h : x ≤ ∑ m ∈ Finset.range n, c ^ m / m.factorial) : x ≤ exp c :=
  h.trans (Real.sum_le_exp_of_nonneg hc n)

/-- `log 2` to 14 digits. -/
private lemma log_two_encl : (0.69314718055994 : ℝ) ≤ log 2 ∧ log 2 ≤ 0.69314718055995 := by
  have hpos : (0 : ℝ) < 2 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hpos]
    refine exp_le_of_sum_le (c := (0.69314718055994 : ℝ)) (by norm_num) (n := 24) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp hpos]
    refine le_exp_of_le_sum (c := (0.69314718055995 : ℝ)) (by norm_num) 24 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log (5/4)` to 13 digits. -/
private lemma log_five_four_encl :
    (0.2231435513142 : ℝ) ≤ log (5 / 4) ∧ log (5 / 4) ≤ 0.2231435513143 := by
  have hpos : (0 : ℝ) < 5 / 4 := by norm_num
  constructor
  · rw [Real.le_log_iff_exp_le hpos]
    refine exp_le_of_sum_le (c := (0.2231435513142 : ℝ)) (by norm_num) (n := 20) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [Real.log_le_iff_le_exp hpos]
    refine le_exp_of_le_sum (c := (0.2231435513143 : ℝ)) (by norm_num) 20 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log 10^8 = 24 log 2 + 8 log (5/4)`, since `10^8 = 2^24 (5/4)^8`. -/
private lemma log_1e8_eq : log (10 ^ 8) = 24 * log 2 + 8 * log (5 / 4) := by
  rw [show (10 : ℝ) ^ 8 = 2 ^ 24 * (5 / 4) ^ 8 by norm_num,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num

/-- `log 10^8` to 11 digits, from `log 2` and `log (5/4)`. -/
private lemma log_1e8_encl : (18.4206807439521 : ℝ) ≤ log (10 ^ 8) ∧
    log (10 ^ 8) ≤ 18.4206807439533 := by
  obtain ⟨h1, h2⟩ := log_two_encl
  obtain ⟨h3, h4⟩ := log_five_four_encl
  rw [log_1e8_eq]
  constructor <;> linarith

/-! ### `1.041 <= li 2`

The upper bound `li 2 <= 1.046` is `LeanLab.BS2022GRH.LiTwo.liPV_two_le_1046`. For the lower
bound the chat needs `li 2 >= 1.041`. The route is `LeanLab.BS2022GRH.SchoenfeldLiS76`'s:
`li 2 = ∫₀¹ gli + ∫₁² gli`, with `∫₀¹ gli >= H_63 - log 64 + c/64` for any `c <= gli` on
`(0,1)` and `∫₁² gli` bounded below by the integral of an explicit polynomial minorant of
`exp s * gli (exp s)` on `(0, log 2]`. The constant here is `c = 1/4`, which is what
`log t <= 2 (sqrt t - 1)` gives, so no monotonicity argument is needed. -/

/-- `log t ≤ 2 (√t - 1)` for `0 < t ≤ 1`. -/
private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    log t ≤ 2 * (sqrt t - 1) := by
  have h0 : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have hsp : sqrt t * sqrt t = t := Real.mul_self_sqrt ht.le
  have h : log (sqrt t) ≤ sqrt t - 1 := Real.log_le_sub_one_of_pos h0
  have hlog : log t = 2 * log (sqrt t) := by
    conv_lhs => rw [← hsp]
    rw [Real.log_mul h0.ne' h0.ne']
    ring
  rw [hlog]
  linarith

/-- `1/4 <= gli t` on `(0,1)`, from `log t ≤ 2 (√t - 1)`. -/
private lemma gli_ge_quarter_w {t : ℝ} (ht : 0 < t) (ht1 : t < 1) : 1 / 4 ≤ gli t := by
  have h0 : 0 < sqrt t := Real.sqrt_pos.mpr ht
  have hsp : sqrt t * sqrt t = t := Real.mul_self_sqrt ht.le
  have hL := log_le_two_sqrt ht ht1.le
  have hc : 2 * (sqrt t - 1) < 0 := by
    have : sqrt t < 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt ht.le ht1
    linarith
  have h1 : 1 / (2 * (sqrt t - 1)) ≤ 1 / log t := one_div_le_one_div_of_neg_of_le hc hL
  have hs : sqrt t - 1 ≠ 0 := by linarith
  have hp : 0 < sqrt t + 1 := by linarith
  have hsq : (sqrt t) ^ 2 = t := by rw [sq]; exact hsp
  have e : t - 1 = (sqrt t - 1) * (sqrt t + 1) := by
    conv_lhs => rw [← hsq]
    ring
  have h2 : (1 : ℝ) / 4 ≤ 1 / (2 * (sqrt t + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [h0]
  have h3 : 1 / (2 * (sqrt t - 1)) - 1 / (t - 1) = 1 / (2 * (sqrt t + 1)) := by
    have hne : t - 1 ≠ 0 := by rw [e]; exact mul_ne_zero hs hp.ne'
    field_simp
    nlinarith [hsq]
  unfold gli
  linarith

/-- `g t = Σ_{k<N} t^k + mfun t + t^N g t`. -/
private lemma gli_decomp_eq {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    gli t = (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * gli t := by
  have hgeom : (∑ k ∈ Finset.range 63, t ^ k) = (t ^ 63 - 1) / (t - 1) :=
    geom_sum_eq (by linarith : t ≠ 1) 63
  have hlog : log t ≠ 0 := (log_neg ht ht1).ne
  have hs : t - 1 ≠ 0 := by linarith
  rw [hgeom]
  unfold LiTwo.mfun gli
  field_simp
  ring

/-- `(Σ t^k) + mfun t + t^63/4 ≤ gli t` on `(0,1)`. -/
private lemma gli_ge_decomp_w {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * (1 / 4) ≤ gli t := by
  have hg := gli_ge_quarter_w ht ht1
  have hid := gli_decomp_eq ht ht1
  have hp : 0 ≤ t ^ 63 := by positivity
  have hm := mul_le_mul_of_nonneg_left hg hp
  linarith

/-- `∫₀¹ t^63 = 1/64`. -/
private lemma integral_pow63_w : ∫ t in (0 : ℝ)..1, t ^ 63 = 1 / 64 := by
  rw [integral_pow]
  norm_num

/-- `H_63 - log 64 + 1/256 ≤ ∫₀¹ g`. -/
private lemma integral_left_ge_w :
    (∑ k ∈ Finset.range 63, (1 : ℝ) / (k + 1)) - log 64 + 1 / 256
      ≤ ∫ t in (0 : ℝ)..1, gli t := by
  have hP : IntervalIntegrable (fun t : ℝ => ∑ k ∈ Finset.range 63, t ^ k) volume 0 1 :=
    (continuous_finsetSum _ (fun k _ => continuous_pow k)).intervalIntegrable 0 1
  have hT : IntervalIntegrable (fun t : ℝ => t ^ 63 * (1 / 4)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ 63 * (1 / 4))).intervalIntegrable 0 1
  have hR : IntervalIntegrable
      (fun t : ℝ => (∑ k ∈ Finset.range 63, t ^ k) + LiTwo.mfun t + t ^ 63 * (1 / 4))
      volume 0 1 := (hP.add LiTwo.mfun_ii).add hT
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hR
    (gli_ii le_rfl zero_le_one) (fun t ht => gli_ge_decomp_w ht.1 ht.2)
  have htail : ∫ t in (0 : ℝ)..1, t ^ 63 * (1 / 4) = 1 / 256 := by
    rw [intervalIntegral.integral_mul_const, integral_pow63_w]
    norm_num
  rw [intervalIntegral.integral_add (hP.add LiTwo.mfun_ii) hT,
    intervalIntegral.integral_add hP LiTwo.mfun_ii, LiTwo.integral_geom, LiTwo.integral_mfun,
    htail] at hmono
  linarith

/-- `H_63 ≥ 4.7282659`. -/
private lemma harmonic63_ge_w : (4.7282659 : ℝ) ≤ ∑ k ∈ Finset.range 63, (1 : ℝ) / (k + 1) := by
  norm_num [Finset.sum_range_succ]

/-- Polynomial minorant of `exp s * gli (exp s)` on `(0, log 2]`. -/
private lemma Pmin_le_w {s : ℝ} (hs : 0 < s) :
    (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12
      ≤ exp s * gli (exp s) := by
  have hE := Real.sum_le_exp_of_nonneg hs.le 9
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hE
  push_cast at hE
  set Q : ℝ := s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 + s ^ 6 / 720
    + s ^ 7 / 5040 + s ^ 8 / 40320 with hQ
  set E : ℝ := exp s - 1 with hEdef
  have hQE : Q ≤ E := by rw [hQ, hEdef]; nlinarith [hE]
  have hQpos : 0 < Q := by positivity
  have hEpos : 0 < E := lt_of_lt_of_le hQpos hQE
  have hd : 0 < 12 - 6 * s + s ^ 2 := by nlinarith [sq_nonneg (s - 3)]
  have hpoly : 12 * s ≤ (12 - 6 * s + s ^ 2) * Q := by
    have h : (12 - 6 * s + s ^ 2) * Q - 12 * s = s ^ 4 * (s / 60 + s ^ 2 / 120 + s ^ 3 / 420
      + s ^ 4 / 2016 + s ^ 5 / 20160 + s ^ 6 / 40320) := by rw [hQ]; ring
    have : 0 ≤ s ^ 4 * (s / 60 + s ^ 2 / 120 + s ^ 3 / 420
      + s ^ 4 / 2016 + s ^ 5 / 20160 + s ^ 6 / 40320) := by positivity
    linarith
  have h2 : 1 / E ≤ (12 - 6 * s + s ^ 2) / (12 * s) := by
    rw [div_le_div_iff₀ hEpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQE hd.le]
  have h1 : Q / s ≤ E / s := div_le_div_of_nonneg_right hQE hs.le
  have e1 : Q / s = ∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    rw [hQ]; field_simp; ring
  have e2 : (12 - 6 * s + s ^ 2) / (12 * s) = 1 / s - 1 / 2 + s / 12 := by
    field_simp; ring
  have e3 : exp s * gli (exp s) = E / s + 1 / s - 1 - 1 / E := by
    unfold gli
    rw [Real.log_exp, ← hEdef]
    have : exp s = E + 1 := by rw [hEdef]; ring
    rw [this]
    field_simp
    ring
  rw [e3]
  have h1' : (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) ≤ E / s := by
    rw [← e1]; exact h1
  have h2' : 1 / E ≤ 1 / s - 1 / 2 + s / 12 := by rw [← e2]; exact h2
  linarith

/-- The integral of the polynomial minorant over `[0, L]`. -/
private lemma integral_Pmin_w (L : ℝ) :
    ∫ s in (0 : ℝ)..L, ((∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12)
    = L / 2 + 5 * L ^ 2 / 24 + L ^ 3 / 18 + L ^ 4 / 96 + L ^ 5 / 600 + L ^ 6 / 4320
      + L ^ 7 / 35280 + L ^ 8 / 322560 := by
  have hc : ∀ s : ℝ, (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12
      = 1 / 2 + 5 / 12 * s + 1 / 6 * s ^ 2 + 1 / 24 * s ^ 3
      + 1 / 120 * s ^ 4 + 1 / 720 * s ^ 5 + 1 / 5040 * s ^ 6 + 1 / 40320 * s ^ 7 := by
    intro s
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  simp only [hc]
  rw [intervalIntegral.integral_deriv_eq_sub' (fun x : ℝ => (1/2 : ℝ) * x ^ 1 + (5/24 : ℝ) * x ^ 2 + (1/18 : ℝ) * x ^ 3 + (1/96 : ℝ) * x ^ 4 + (1/600 : ℝ) * x ^ 5 + (1/4320 : ℝ) * x ^ 6 + (1/35280 : ℝ) * x ^ 7 + (1/322560 : ℝ) * x ^ 8)]
  · ring
  · funext x
    have h := (((((((((hasDerivAt_pow 1 x).const_mul (1/2 : ℝ)).add ((hasDerivAt_pow 2 x).const_mul (5/24 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (1/18 : ℝ))).add ((hasDerivAt_pow 4 x).const_mul (1/96 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (1/600 : ℝ))).add ((hasDerivAt_pow 6 x).const_mul (1/4320 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (1/35280 : ℝ))).add ((hasDerivAt_pow 8 x).const_mul (1/322560 : ℝ)))
    exact h.deriv.trans (by push_cast; ring)
  · intro x _
    fun_prop
  · exact (by fun_prop : Continuous (fun s : ℝ => 1 / 2 + 5 / 12 * s + 1 / 6 * s ^ 2
      + 1 / 24 * s ^ 3 + 1 / 120 * s ^ 4 + 1 / 720 * s ^ 5 + 1 / 5040 * s ^ 6
      + 1 / 40320 * s ^ 7)).continuousOn

/-- Change of variables `t = exp s`. -/
private lemma integral_right_eq_w :
    ∫ t in (1 : ℝ)..2, gli t = ∫ s in Ioc 0 (log 2), exp s * gli (exp s) := by
  have himg : exp '' Ioc 0 (log 2) = Ioc 1 2 := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      refine ⟨by simpa using Real.exp_lt_exp.mpr hx0, ?_⟩
      calc exp x ≤ exp (log 2) := Real.exp_le_exp.mpr hx1
        _ = 2 := Real.exp_log (by norm_num)
    · rintro ⟨hy1, hy2⟩
      have hy0 : 0 < y := by linarith
      refine ⟨log y, ⟨Real.log_pos hy1, Real.log_le_log hy0 hy2⟩, Real.exp_log hy0⟩
  rw [intervalIntegral.integral_of_le (by norm_num), ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc (fun x _ => ?_)
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]

/-- Integrability of the substituted integrand on `(0, log 2]`. -/
private lemma integrableOn_right_w :
    IntegrableOn (fun s => exp s * gli (exp s)) (Ioc 0 (log 2)) := by
  have himg : exp '' Ioc 0 (log 2) ⊆ Icc 0 2 := by
    rintro _ ⟨x, ⟨_, hx1⟩, rfl⟩
    refine ⟨(Real.exp_pos x).le, ?_⟩
    calc exp x ≤ exp (log 2) := Real.exp_le_exp.mpr hx1
      _ = 2 := Real.exp_log (by norm_num)
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn gli).mp
    (gli_integrableOn.mono_set himg)
  refine h.congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]

/-- Lower bound for `∫₁² g`, true `0.4679481`; the bound is `0.4678685`. -/
private lemma integral_right_ge_w :
    log 2 / 2 + 5 * log 2 ^ 2 / 24 + log 2 ^ 3 / 18 + log 2 ^ 4 / 96 + log 2 ^ 5 / 600
      + log 2 ^ 6 / 4320 + log 2 ^ 7 / 35280 + log 2 ^ 8 / 322560
      ≤ ∫ t in (1 : ℝ)..2, gli t := by
  rw [integral_right_eq_w, ← integral_Pmin_w,
    intervalIntegral.integral_of_le (Real.log_nonneg (by norm_num))]
  refine setIntegral_mono_on ?_ integrableOn_right_w measurableSet_Ioc
    (fun s hs => Pmin_le_w hs.1)
  exact (by fun_prop : Continuous (fun s : ℝ =>
    (∑ i ∈ Finset.range 8, s ^ i / ((i + 1).factorial : ℝ)) - 1 / 2 - s / 12)).integrableOn_Ioc

/-- `1.0411 ≤ li 2`. True value `1.0451638`; the lower bound is `1.0411576`. -/
private theorem liPV_two_ge_w : (1.0411 : ℝ) ≤ liPV 2 := by
  rw [liPV_two, ← intervalIntegral.integral_add_adjacent_intervals
    (gli_ii (a := 0) (b := 1) le_rfl zero_le_one) (gli_ii (a := 1) (b := 2) zero_le_one
    (by norm_num))]
  have hL := integral_left_ge_w
  have hR := integral_right_ge_w
  have h64 : log 64 = 6 * log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hH := harmonic63_ge_w
  rw [h64] at hL
  have l0 : (0 : ℝ) ≤ 0.6931471803 := by norm_num
  have p2 := pow_le_pow_left₀ l0 hl.le 2
  have p3 := pow_le_pow_left₀ l0 hl.le 3
  have p4 := pow_le_pow_left₀ l0 hl.le 4
  have p5 := pow_le_pow_left₀ l0 hl.le 5
  have p6 := pow_le_pow_left₀ l0 hl.le 6
  have p7 := pow_le_pow_left₀ l0 hl.le 7
  have p8 := pow_le_pow_left₀ l0 hl.le 8
  norm_num at p2 p3 p4 p5 p6 p7 p8 hu hl
  linarith

/-! ### The asymptotic piece estimate for `∫ dt / log t`

`li_piece_w` is `LeanLab.BS2022GRH.SchoenfeldLiS76.li_piece_S114p`, with `G x` written out;
the only cosmetic change is the name of the exponential upper bound. -/

private lemma G_hasDerivAt_w (N : ℕ) {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x => log (log x) +
        ∑ k ∈ Finset.range N, (log x) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      ((∑ m ∈ Finset.range (N + 1), (log t) ^ m / m.factorial) / (t * log t)) t := by
  have ht0 : t ≠ 0 := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have hL : HasDerivAt log t⁻¹ t := Real.hasDerivAt_log ht0
  have h1 : HasDerivAt (fun x => log (log x)) ((log t)⁻¹ * t⁻¹) t :=
    (Real.hasDerivAt_log hl.ne').comp t hL
  have h2 : HasDerivAt (fun x => ∑ k ∈ Finset.range N,
      (log x) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      (∑ k ∈ Finset.range N, ((↑(k + 1) : ℝ) * (log t) ^ k * t⁻¹) /
        ((k + 1) * ((k + 1).factorial : ℝ))) t := by
    apply HasDerivAt.fun_sum
    intro k _
    have := (hL.pow (k + 1)).div_const ((k + 1) * ((k + 1).factorial : ℝ))
    simpa using this
  refine (h1.add h2).congr_deriv ?_
  rw [Finset.sum_range_succ', add_div, Finset.sum_div]
  have hs : ∀ k ∈ Finset.range N, ((↑(k + 1) : ℝ) * (log t) ^ k * t⁻¹) /
        ((k + 1) * ((k + 1).factorial : ℝ)) =
      (log t) ^ (k + 1) / ((k + 1).factorial : ℝ) / (t * log t) := by
    intro k _
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl hs]
  field_simp
  ring

/-- Reusable: for `1 < a ≤ b`, `log b ≤ U`, `U / (N + 2) ≤ 1 / 2`, with
`G x = log (log x) + ∑_{k < N} (log x)^(k+1) / ((k+1) (k+1)!)`:
`G b - G a ≤ ∫_a^b dt / log t ≤ G b - G a + (b - a) * (2 U^N / ((N+1)! a))`. -/
private lemma li_piece_w (N : ℕ) {a b U : ℝ} (ha : 1 < a) (hab : a ≤ b) (hU : log b ≤ U)
    (hUN : U / ((N + 1 : ℕ).succ : ℝ) ≤ 1 / 2) :
    ((log (log b) + ∑ k ∈ Finset.range N, (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))))
      ≤ ∫ t in a..b, 1 / log t ∧
    ∫ t in a..b, 1 / log t ≤
    ((log (log b) + ∑ k ∈ Finset.range N, (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))))
      + (b - a) * (2 * U ^ N / (((N + 1).factorial : ℝ) * a)) := by
  set g : ℝ → ℝ := fun t => (∑ m ∈ Finset.range (N + 1), (log t) ^ m / m.factorial) / (t * log t)
    with hg
  have hpos : ∀ t ∈ Icc a b, 1 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hcont : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.div
    · apply continuousOn_finsetSum
      intro m _
      apply ContinuousOn.div_const
      apply ContinuousOn.pow
      exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · apply ContinuousOn.mul continuousOn_id
      exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht
      have h1 := hpos t ht
      exact (mul_pos (by linarith) (Real.log_pos h1)).ne'
  have hgi : IntervalIntegrable g volume a b :=
    (hcont.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hFTC : ∫ t in a..b, g t =
      ((log (log b) + ∑ k ∈ Finset.range N,
          (log b) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))
      - (log (log a) + ∑ k ∈ Finset.range N,
          (log a) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)))) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hgi
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact G_hasDerivAt_w N (hpos t ht)
  have hfi : IntervalIntegrable (fun t => 1 / log t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    apply ContinuousOn.div continuousOn_const
    · exact Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hpos t ht])
    · intro t ht; exact (Real.log_pos (hpos t ht)).ne'
  have hpt : ∀ t ∈ Icc a b, g t ≤ 1 / log t ∧
      1 / log t ≤ g t + 2 * U ^ N / (((N + 1).factorial : ℝ) * a) := by
    intro t ht
    have h1 := hpos t ht
    have ht0 : 0 < t := by linarith
    have hu : 0 < log t := Real.log_pos h1
    have hub : log t ≤ U := (Real.log_le_log ht0 ht.2).trans hU
    have het : exp (log t) = t := Real.exp_log ht0
    set u := log t
    set S := ∑ m ∈ Finset.range (N + 1), u ^ m / m.factorial
    have hS : S ≤ t := het ▸ Real.sum_le_exp_of_nonneg hu.le (N + 1)
    have hS2 : t ≤ S + u ^ (N + 1) / ((N + 1).factorial : ℝ) * 2 :=
      het ▸ exp_upper_w hu.le (le_trans (by gcongr) hUN)
    have htu : 0 < t * u := mul_pos ht0 hu
    have hgt : g t = S / (t * u) := rfl
    have hf : 0 < ((N + 1).factorial : ℝ) := by positivity
    rw [hgt]
    constructor
    · rw [div_le_div_iff₀ htu hu]; nlinarith
    · have hUu : u ^ N ≤ U ^ N := pow_le_pow_left₀ hu.le hub N
      have hU0 : 0 ≤ U := hu.le.trans hub
      have key : 1 / u ≤ S / (t * u) + 2 * u ^ N / (((N + 1).factorial : ℝ) * t) := by
        rw [show S / (t * u) + 2 * u ^ N / (((N + 1).factorial : ℝ) * t)
            = (S + u ^ (N + 1) / ((N + 1).factorial : ℝ) * 2) / (t * u) by
              field_simp; ring]
        rw [div_le_div_iff₀ hu htu]; nlinarith
      have h3 : 2 * u ^ N / (((N + 1).factorial : ℝ) * t) ≤
          2 * U ^ N / (((N + 1).factorial : ℝ) * a) := by
        apply div_le_div₀ (by positivity) (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left ht.1 hf.le
      linarith
  constructor
  · rw [← hFTC]
    exact intervalIntegral.integral_mono_on hab hgi hfi (fun t ht => (hpt t ht).1)
  · have hci : IntervalIntegrable (fun t => g t + 2 * U ^ N / (((N + 1).factorial : ℝ) * a))
        volume a b := hgi.add intervalIntegrable_const
    have := intervalIntegral.integral_mono_on hab hfi hci (fun t ht => (hpt t ht).2)
    rw [intervalIntegral.integral_add hgi intervalIntegrable_const, hFTC,
      intervalIntegral.integral_const, smul_eq_mul] at this
    exact this

/-- Monotonicity in `x ≥ 0` of the degree-`68` expansion `∑_{k<68} x^(k+1)/((k+1)(k+1)!)`. -/
private lemma S68_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ∑ k ∈ Finset.range 68, x ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))
      ≤ ∑ k ∈ Finset.range 68, y ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  apply Finset.sum_le_sum
  intro k _
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ hx hxy _

/-- The degree-68 expansion at `log 10^8`'s lower endpoint, lower bound. -/
private lemma S68_b_lo : (5762205.88475 : ℝ) ≤
    ∑ k ∈ Finset.range 68, (18.4206807439521 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-68 expansion at `log 10^8`'s upper endpoint, upper bound. -/
private lemma S68_b_hi :
    ∑ k ∈ Finset.range 68, (18.4206807439533 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))
      ≤ (5762205.88477 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-68 expansion at `log 2`'s lower endpoint, lower bound. -/
private lemma S68_a_lo : (0.834460 : ℝ) ≤
    ∑ k ∈ Finset.range 68, (0.69314718055994 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- The degree-68 expansion at `log 2`'s upper endpoint, upper bound. -/
private lemma S68_a_hi :
    ∑ k ∈ Finset.range 68, (0.69314718055995 : ℝ) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ))
      ≤ (0.834462 : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `log (log 10^8)` to 8 digits. -/
private lemma loglog_1e8_encl : (2.9134739 : ℝ) ≤ log (log (10 ^ 8)) ∧
    log (log (10 ^ 8)) ≤ 2.9134740 := by
  obtain ⟨hb1, hb2⟩ := log_1e8_encl
  have hp1 : (0 : ℝ) < 18.4206807439521 := by norm_num
  have hp2 : (0 : ℝ) < 18.4206807439533 := by norm_num
  have hp3 : (0 : ℝ) < log (10 ^ 8) := lt_of_lt_of_le (by norm_num) hb1
  constructor
  · have h1 : log (18.4206807439521 : ℝ) ≤ log (log (10 ^ 8)) := Real.log_le_log hp1 hb1
    have h2 : (2.9134739 : ℝ) ≤ log (18.4206807439521 : ℝ) := by
      rw [Real.le_log_iff_exp_le hp1]
      refine exp_le_of_sum_le (c := (2.9134739 : ℝ)) (by norm_num) (n := 20) (by norm_num) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  · have h1 : log (log (10 ^ 8)) ≤ log (18.4206807439533 : ℝ) :=
      Real.log_le_log (by linarith) hb2
    have h2 : log (18.4206807439533 : ℝ) ≤ (2.9134740 : ℝ) := by
      rw [Real.log_le_iff_le_exp hp2]
      refine le_exp_of_le_sum (c := (2.9134740 : ℝ)) (by norm_num) 20 ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith

/-- `log (log 2)` to 7 digits. -/
private lemma loglog_2_encl : (-0.3665130 : ℝ) ≤ log (log 2) ∧
    log (log 2) ≤ -0.3665129 := by
  obtain ⟨ha1, ha2⟩ := log_two_encl
  have hp1 : (0 : ℝ) < 0.69314718055994 := by norm_num
  have hp2 : (0 : ℝ) < 0.69314718055995 := by norm_num
  constructor
  · have h1 : log (0.69314718055994 : ℝ) ≤ log (log 2) := Real.log_le_log hp1 ha1
    have h2 : (-0.3665130 : ℝ) ≤ log (0.69314718055994 : ℝ) := by
      rw [Real.le_log_iff_exp_le hp1, Real.exp_neg, ← one_div,
        div_le_iff₀ (Real.exp_pos (0.3665130 : ℝ))]
      have hExp : (∑ m ∈ Finset.range 20, (0.3665130 : ℝ) ^ m / m.factorial)
          ≤ exp (0.3665130 : ℝ) := Real.sum_le_exp_of_nonneg (by norm_num) 20
      have h3 : (1 : ℝ) ≤ 0.69314718055994 *
          ∑ m ∈ Finset.range 20, (0.3665130 : ℝ) ^ m / m.factorial := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      nlinarith [h3, hExp, Real.exp_pos (0.3665130 : ℝ), hp1]
    linarith
  · have hp4 : (0 : ℝ) < log 2 := lt_of_lt_of_le (by norm_num) ha1
    have h1 : log (log 2) ≤ log (0.69314718055995 : ℝ) := Real.log_le_log hp4 ha2
    have h2 : log (0.69314718055995 : ℝ) ≤ (-0.3665129 : ℝ) := by
      rw [Real.log_le_iff_le_exp hp2, Real.exp_neg, ← one_div,
        le_div_iff₀ (Real.exp_pos (0.3665129 : ℝ))]
      have hExp : exp (0.3665129 : ℝ) ≤ (∑ m ∈ Finset.range 20, (0.3665129 : ℝ) ^ m / m.factorial)
          + (0.3665129 : ℝ) ^ 20 / ((Nat.factorial 20 : ℕ) : ℝ) * 2 :=
        exp_upper_w (by norm_num) (by norm_num)
      have h3 : 0.69314718055995 * ((∑ m ∈ Finset.range 20, (0.3665129 : ℝ) ^ m / m.factorial)
          + (0.3665129 : ℝ) ^ 20 / ((Nat.factorial 20 : ℕ) : ℝ) * 2) ≤ 1 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      nlinarith [hExp, h3, Real.exp_pos (0.3665129 : ℝ), hp2]
    linarith

/-- The piece error `(10^8 - 2) * (2 U^68 / (69! * 2))` at `U = 18.43` is below `10⁻⁴`. -/
private lemma piece_error_w :
    ((10 : ℝ) ^ 8 - 2) * (2 * (18.43 : ℝ) ^ 68 / (((68 + 1).factorial : ℝ) * 2)) ≤ 0.0001 := by
  norm_num [Nat.factorial]

/-- **PROVED here**: Schoenfeld 1976 p. 340 line 1, `li xi` at `xi = 10^8`:
`5762209.37 ≤ li 10^8 ≤ 5762209.38`. True value `5762209.3754480`. -/
theorem liPV_1e8 : 5762209.37 ≤ liPV (10 ^ 8) ∧ liPV (10 ^ 8) ≤ 5762209.38 := by
  obtain ⟨hb1, hb2⟩ := log_1e8_encl
  obtain ⟨ha1, ha2⟩ := log_two_encl
  obtain ⟨hL1, hL2⟩ := loglog_1e8_encl
  obtain ⟨hM1, hM2⟩ := loglog_2_encl
  have hp3 : (0 : ℝ) < log ((10 : ℝ) ^ 8) := lt_of_lt_of_le (by norm_num) hb1
  have hp4 : (0 : ℝ) < log 2 := lt_of_lt_of_le (by norm_num) ha1
  have h2le : (2 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
  rw [liPV_eq_add h2le]
  have hU : log ((10 : ℝ) ^ 8) ≤ 18.43 := le_trans hb2 (by norm_num)
  have hUN : (18.43 : ℝ) / (((68 + 1 : ℕ).succ : ℕ) : ℝ) ≤ 1 / 2 := by norm_num
  obtain ⟨hp1, hp2⟩ := li_piece_w 68 (a := (2 : ℝ)) (b := (10 : ℝ) ^ 8) (U := 18.43)
    (by norm_num) (by norm_num) hU hUN
  have hSb1 := S68_mono (x := (18.4206807439521 : ℝ)) (y := log ((10 : ℝ) ^ 8))
    (by norm_num) hb1
  have hSb2 := S68_mono (x := log ((10 : ℝ) ^ 8)) (y := (18.4206807439533 : ℝ))
    hp3.le hb2
  have hSa1 := S68_mono (x := (0.69314718055994 : ℝ)) (y := log 2) (by norm_num) ha1
  have hSa2 := S68_mono (x := log 2) (y := (0.69314718055995 : ℝ)) hp4.le ha2
  -- abbreviations, so that no step below has to look inside `log (10^8)`
  set Lb := log (log ((10 : ℝ) ^ 8)) with hLb
  set La := log (log 2) with hLa
  set Sb := ∑ k ∈ Finset.range 68,
    (log ((10 : ℝ) ^ 8)) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSb
  set Sa := ∑ k ∈ Finset.range 68, (log 2) ^ (k + 1) / ((k + 1) * ((k + 1).factorial : ℝ)) with hSa
  set Eb := ((10 : ℝ) ^ 8 - 2) * (2 * (18.43 : ℝ) ^ 68 / (((68 + 1).factorial : ℝ) * 2)) with hEb
  set I : ℝ := ∫ t in (2 : ℝ)..(10 : ℝ) ^ 8, 1 / log t with hI
  have hSbl : (5762205.88475 : ℝ) ≤ Sb := le_trans S68_b_lo hSb1
  have hSbh : Sb ≤ (5762205.88477 : ℝ) := le_trans hSb2 S68_b_hi
  have hSal : (0.834460 : ℝ) ≤ Sa := le_trans S68_a_lo hSa1
  have hSah : Sa ≤ (0.834462 : ℝ) := le_trans hSa2 S68_a_hi
  have hE : Eb ≤ 0.0001 := piece_error_w
  have hGl : (5762208.330268 : ℝ) ≤ (Lb + Sb) - (La + Sa) := by
    have h1 : (2.9134739 : ℝ) + 5762205.88475 ≤ Lb + Sb := add_le_add hL1 hSbl
    have h2 : La + Sa ≤ (-0.3665129 : ℝ) + 0.834462 := add_le_add hM2 hSah
    linarith
  have hGu : (Lb + Sb) - (La + Sa) + Eb ≤ (5762208.3304 : ℝ) := by
    have h1 : Lb + Sb ≤ (2.9134740 : ℝ) + 5762205.88477 := add_le_add hL2 hSbh
    have h2 : (-0.3665130 : ℝ) + 0.834460 ≤ La + Sa := add_le_add hM1 hSal
    linarith
  have hIlow : (5762208.330268 : ℝ) ≤ I := le_trans hGl hp1
  have hIhigh : I ≤ (5762208.3304 : ℝ) := le_trans hp2 hGu
  have hl : (1.0411 : ℝ) ≤ liPV 2 := liPV_two_ge_w
  have hu : liPV 2 ≤ 1.046 := LiTwo.liPV_two_le_1046
  constructor <;> linarith

/-- PROVED from the three LEAFs: `|ξ'| < 89` at `ξ = 10⁸`, with
`ξ' = {li ξ - π ξ} - {ξ - θ ξ} / log ξ`, Schoenfeld 1976 display (6.19b). -/
theorem xiPrime_1e8_of_values :
    |(liPV (10 ^ 8) - primeCount (10 ^ 8)) - ((10 ^ 8 : ℝ) - Chebyshev.theta (10 ^ 8)) / log (10 ^ 8)|
      < 89 := by
  have hP := primeCount_1e8
  obtain ⟨hT1, hT2⟩ := theta_1e8
  obtain ⟨hL1, hL2⟩ := liPV_1e8
  have hl1 := log_1e8_ge
  have hl2 := log_1e8_le
  have hl0 : 0 < log ((10 : ℝ) ^ 8) := by linarith
  have hq1 : ((10 ^ 8 : ℝ) - Chebyshev.theta (10 ^ 8)) / log (10 ^ 8) ≤ 682 := by
    rw [div_le_iff₀ hl0]; norm_num at hT1 hl1 ⊢; linarith
  have hq2 : 665.7 ≤ ((10 ^ 8 : ℝ) - Chebyshev.theta (10 ^ 8)) / log (10 ^ 8) := by
    rw [le_div_iff₀ hl0]; norm_num at hT2 hl2 ⊢; linarith
  rw [hP, abs_lt]
  constructor <;> linarith

end LeanLab.BS2022GRH.SchoenfeldXiS70

#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.log_1e8_ge
#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.log_1e8_le
#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.xiPrime_1e8_of_values
#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.liPV_1e8

#print axioms LeanLab.BS2022GRH.SchoenfeldXiS70.primeCount_1e8
