import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_pole1129

/-!
S18 sing_series, 2026-11-29. Proof of the cited statement `pintz_sing_pole_series1129` of
SPLIT_elaz_sing_pole1129.lean: for even n >= 1 the series over q of c_q(-n) c_q(1)^2 / phi(q)^2,
with the Ramanujan sums written as explicit sums of `phase131`, is the Euler product `Sing n`.
Every step is proved in this file.

Source: H. Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7)
and the Euler product below them, read on the page image of papers/Davenport-MNT-ch26.pdf;
Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to Main-Lemma-1.

Steps, all proved here:
* `ramanujan_kluyver1129`: the Kluyver formula c_q(m) = sum over d | gcd(q, m) of d mu(q/d) for
  the explicit sums, display (6); `ramanujan_one_eq_moebius1129`: c_q(1) = mu(q);
* `pintz_pole_term_moebius1129`: the q-th term is mu(q)^2 c_q(n) / phi(q)^2 with c_q(n) in
  divisor form, for every q including q = 0; `kluyver_prime_val1129`, the value of c_p(n) at
  primes; `pintz_pole_term_not_squarefree1129`, vanishing at non squarefree q;
  `pintz_pole_factor_prime1129`, the local factor 1 + mu(p)^2 c_p(n) / phi(p)^2 is the factor of
  `Sing` at p; `pintz_pole_term_one1129`, the term at q = 1 is 1; `kluyver_mul1129` and
  `pintz_pole_term_mul1129`, multiplicativity in q of c_q(n) and of the term;
* `sing_series_of_summable1129`: the Euler product step through Mathlib's
  `EulerProduct.eulerProduct_hasProd`;
* `pintz_pole_series_summable1129`: absolute convergence for n >= 1, through the Euler product
  over smooth numbers; `sing_series_moebius1129`: the arithmetic series is `Sing n`;
* `pintz_sing_pole_series1129_proved`, the statement of `pintz_sing_pole_series1129`, and
  `pintz_sing_pole1129_closed`, the statement of `pintz_sing_pole1129`.

Tested numerically before the proof: for n = 2, 4, 6, 30 the partial sums of the arithmetic
series over q < 3000 are 1.32033, 1.32033, 2.64063, 3.52103 and the products over p < 200000
are 1.32032, 1.32032, 2.64065, 3.52086.

The proofs of the Kluyver formula and its helpers are adapted from the lab's private results in
BhowmikGrimmelt2026/DecompJ249.lean, from the range form to the interval form with `phase131`.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

private lemma phase_zero : phase131 0 = 1 := by simp [phase131]

private lemma phase_add (x y : ℝ) : phase131 (x + y) = phase131 x * phase131 y := by
  unfold phase131
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma phase_nat_mul (x : ℝ) (n : ℕ) : phase131 (n * x) = phase131 x ^ n := by
  unfold phase131
  rw [show ((2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) * x : ℝ)) =
    (n : ℂ) * (2 * Real.pi * Complex.I * (x : ℝ)) by push_cast; ring]
  rw [Complex.exp_nat_mul]

private lemma phase_int (n : ℤ) : phase131 (n : ℝ) = 1 := by
  unfold phase131
  rw [show ((2 : ℂ) * Real.pi * Complex.I * ((n : ℝ) : ℂ)) =
    (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma phase_eq_one_iff {x : ℝ} : phase131 x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold phase131
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hne : ((2 : ℂ) * Real.pi * Complex.I) ≠ 0 := by
      simp [Complex.ext_iff, Real.pi_ne_zero]
    have h2 : ((2 : ℂ) * Real.pi * Complex.I) * (x : ℂ) =
        ((2 : ℂ) * Real.pi * Complex.I) * (n : ℂ) := by
      rw [hn]
      push_cast
      ring
    have := mul_left_cancel₀ hne h2
    push_cast at this ⊢
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

private lemma phase_div_eq_one_iff_dvd (k : ℤ) {q : ℕ} (hq : 0 < q) :
    phase131 ((k : ℝ) / q) = 1 ↔ (q : ℤ) ∣ k := by
  rw [phase_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
    rw [div_eq_iff hq'] at hn
    refine ⟨n, ?_⟩
    have h2 : (k : ℝ) = (q : ℝ) * (n : ℝ) := by rw [mul_comm]; exact hn
    exact_mod_cast h2
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    push_cast
    field_simp

/-! ### Orthogonality of the exponential over a full residue system -/

private lemma sum_phase_mul_div (k : ℤ) {q : ℕ} (hq : 0 < q) :
    ∑ c ∈ Finset.range q, phase131 ((k : ℝ) * (c : ℝ) / q) =
      if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨t, rfl⟩ := hdvd
    have h1 : ∀ c ∈ Finset.range q, phase131 ((((q : ℤ) * t : ℤ) : ℝ) * (c : ℝ) / q) = 1 := by
      intro c _
      have : (((q : ℤ) * t : ℤ) : ℝ) * (c : ℝ) / q = ((t * c : ℤ) : ℝ) := by
        have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
        push_cast
        field_simp
      rw [this]
      exact phase_int _
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hne : phase131 ((k : ℝ) / q) ≠ 1 := fun h => hdvd ((phase_div_eq_one_iff_dvd k hq).mp h)
    have hpow : ∀ c ∈ Finset.range q, phase131 ((k : ℝ) * (c : ℝ) / q) = phase131 ((k : ℝ) / q) ^ c := by
      intro c _
      rw [← phase_nat_mul]
      congr 1
      have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
      push_cast
      field_simp
    rw [Finset.sum_congr rfl hpow]
    have hqpow : phase131 ((k : ℝ) / q) ^ q = 1 := by
      rw [← phase_nat_mul]
      have : ((q : ℝ)) * ((k : ℝ) / q) = ((k : ℝ)) := by
        have hq' : ((q : ℝ)) ≠ 0 := by exact_mod_cast hq.ne'
        field_simp
      rw [this]
      exact phase_int k
    have hg := geom_sum_eq hne q
    rw [hqpow, sub_self, zero_div] at hg
    exact hg

/-! ### Möbius inversion over the divisors -/

private lemma sum_moebius_divisors (n : ℕ) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-! ### The divisor formula for the Ramanujan sum -/

private lemma ramanujan_range_eq_divisor_sum {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase131 ((a : ℝ) * (n : ℝ) / (q : ℝ)) = ∑ d ∈ (Nat.gcd q n.natAbs).divisors,
      (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rw [Nat.gcd_comm q n.natAbs]
  rw [Finset.sum_filter]
  have step1 : ∀ r ∈ Finset.range q,
      (if Nat.Coprime r q then phase131 ((r : ℝ) * (n : ℝ) / q) else 0) =
      ∑ d ∈ (Nat.gcd r q).divisors, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * phase131 ((r : ℝ) * (n : ℝ) / q)) := by
    intro r _
    rw [← Finset.sum_mul, sum_moebius_divisors]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl step1]
  rw [Finset.sum_comm' (t' := q.divisors)
    (s' := fun d => (Finset.range q).filter (fun r => d ∣ r))]
  · have step2 : ∀ d ∈ q.divisors, ∑ r ∈ (Finset.range q).filter (fun r => d ∣ r),
        (((ArithmeticFunction.moebius d : ℤ) : ℂ) * phase131 ((r : ℝ) * (n : ℝ) / q)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (if (((q / d : ℕ) : ℤ)) ∣ n then ((q / d : ℕ) : ℂ) else 0) := by
      intro d hd
      have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
      have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
      have hqd : 0 < q / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdq) hd0
      rw [← Finset.mul_sum, ← sum_phase_mul_div n hqd]
      congr 1
      refine Finset.sum_nbij' (fun r => r / d) (fun s => d * s) ?_ ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_filter, Finset.mem_range] at hr
        rw [Finset.mem_range]
        exact Nat.div_lt_div_of_lt_of_dvd hdq hr.1
      · intro s hs
        rw [Finset.mem_range] at hs
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_right d s⟩
        have := Nat.mul_lt_mul_of_pos_left hs hd0
        rwa [Nat.mul_div_cancel' hdq] at this
      · intro r hr
        rw [Finset.mem_filter] at hr
        exact Nat.mul_div_cancel' hr.2
      · intro s _; exact Nat.mul_div_cancel_left s hd0
      · intro r hr
        rw [Finset.mem_filter] at hr
        obtain ⟨s, rfl⟩ := hr.2
        rw [Nat.mul_div_cancel_left s hd0, Nat.cast_div hdq (by exact_mod_cast hd0.ne')]
        congr 1
        push_cast
        field_simp
    rw [Finset.sum_congr rfl step2]
    rw [← Finset.sum_filter_add_sum_filter_not q.divisors (fun d => (((q / d : ℕ) : ℤ)) ∣ n)]
    rw [Finset.sum_eq_zero (s := q.divisors.filter (fun d => ¬ (((q / d : ℕ) : ℤ)) ∣ n))
      (fun d hd => by rw [Finset.mem_filter] at hd; rw [if_neg hd.2, mul_zero]), add_zero]
    refine Finset.sum_nbij' (fun d => q / d) (fun e => q / e) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [Nat.mem_divisors]
      refine ⟨Nat.dvd_gcd (Int.natCast_dvd.mp hd.2) (Nat.div_dvd_of_dvd hd.1.1), ?_⟩
      exact (Nat.gcd_pos_of_pos_right n.natAbs (by omega)).ne'
    · intro e he
      rw [Nat.mem_divisors] at he
      have heq : e ∣ q := (Nat.dvd_gcd_iff.1 he.1).2
      have hen : e ∣ n.natAbs := (Nat.dvd_gcd_iff.1 he.1).1
      have he0 : 0 < e := Nat.pos_of_dvd_of_pos heq (by omega)
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨Nat.div_dvd_of_dvd heq, by omega⟩, ?_⟩
      rw [Nat.div_div_self heq (by omega)]; exact Int.natCast_dvd.mpr hen
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 (by omega)
    · intro e he
      rw [Nat.mem_divisors] at he
      exact Nat.div_div_self (Nat.dvd_gcd_iff.1 he.1).2 (by omega)
    · intro d hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [if_pos hd.2, Nat.div_div_self hd.1.1 (by omega)]
      ring
  · intro r d
    simp only [Finset.mem_range, Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff]
    constructor
    · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨⟨h1, h2⟩, h3, by omega⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, ⟨h2, h3⟩, by omega⟩


/-- The Ramanujan sum over h in [1, q] equals the one over residues in [0, q): the terms at
h = q and h = 0 agree. Davenport, chapter 26, page 149, the definition above display (6). -/
private lemma ramanujan_Icc_eq_range (q : ℕ) (m : ℤ) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
      ∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        phase131 ((a : ℝ) * (m : ℝ) / (q : ℝ)) := by
  rw [Finset.sum_filter, Finset.sum_filter]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hI : Icc 1 q = Finset.Ico 1 (q + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [hI, Finset.sum_Ico_succ_top hq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq,
    add_comm]
  congr 1
  by_cases h1 : q = 1
  · subst h1
    have e1 : ((0 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) = ((0 : ℤ) : ℝ) := by simp
    have e2 : ((1 : ℕ) : ℝ) * (m : ℝ) / ((1 : ℕ) : ℝ) = ((m : ℤ) : ℝ) := by simp
    rw [e1, e2, phase_int, phase_int]
    simp
  · rw [if_neg (fun h => h1 ((Nat.coprime_self q).mp h)),
      if_neg (fun h => h1 ((Nat.coprime_zero_left q).mp h))]

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (7), in Kluyver's
form: the Ramanujan sum c_q(m) over h in [1, q] coprime to q is the sum over d dividing
gcd(q, |m|) of d mu(q/d). -/
theorem ramanujan_kluyver1129 {q : ℕ} (hq : 1 ≤ q) (m : ℤ) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * (m : ℝ) / (q : ℝ)) =
      ∑ d ∈ (Nat.gcd q m.natAbs).divisors,
        (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rw [ramanujan_Icc_eq_range, ramanujan_range_eq_divisor_sum hq m]

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (6) at m = 1:
c_q(1) = mu(q). -/
theorem ramanujan_one_eq_moebius1129 {q : ℕ} (hq : 1 ≤ q) :
    ∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
        phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ)) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) := by
  rw [ramanujan_kluyver1129 hq 1, Int.natAbs_one, Nat.gcd_one_right, Nat.divisors_one,
    Finset.sum_singleton, Nat.div_one, Nat.cast_one, one_mul]

/-- Pintz, arXiv 1804.05561 version 1, page 8, display 2.3 at the pole pair, after Davenport
chapter 26 page 149 displays (6) and (7): the q-th term c_q(-n) c_q(1)^2 / phi(q)^2 equals
mu(q)^2 c_q(n) / phi(q)^2 with c_q(n) in divisor form. Holds for every q; at q = 0 both sides
are 0. -/
theorem pintz_pole_term_moebius1129 (q n : ℕ) :
    ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) =
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rw [ramanujan_kluyver1129 hq (-(n : ℤ)), ramanujan_one_eq_moebius1129 hq, Int.natAbs_neg,
    Int.natAbs_natCast]
  ring

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (7) at a prime
modulus: c_p(n) is p - 1 when p divides n and -1 otherwise. -/
theorem kluyver_prime_val1129 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∑ d ∈ (Nat.gcd p n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (p / d) : ℤ) : ℂ) =
      if p ∣ n then (p : ℂ) - 1 else -1 := by
  by_cases h : p ∣ n
  · rw [if_pos h, Nat.gcd_eq_left h, hp.divisors, Finset.sum_pair hp.one_lt.ne,
      Nat.div_one, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp,
      ArithmeticFunction.moebius_apply_one]
    push_cast
    ring
  · have hc : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr h
    rw [if_neg h, Nat.coprime_iff_gcd_eq_one.mp hc, Nat.divisors_one, Finset.sum_singleton,
      Nat.div_one, ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (6): since
c_q(1) = mu(q), the q-th term of the pole series vanishes at every non squarefree q. -/
theorem pintz_pole_term_not_squarefree1129 (q n : ℕ) (hq : ¬ Squarefree q) :
    ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) = 0 := by
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]
  simp

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7) at a
prime modulus: the local factor 1 + mu(p)^2 c_p(n) / phi(p)^2 of the pole series is the factor
of the lab's `Sing` at p, namely p/(p - 1) when p divides n and 1 - 1/(p - 1)^2 otherwise. -/
theorem pintz_pole_factor_prime1129 {p : ℕ} (hp : p.Prime) (n : ℕ) :
    1 + ((ArithmeticFunction.moebius p : ℤ) : ℂ) ^ 2 * ((Nat.totient p : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd p n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (p / d) : ℤ) : ℂ) =
      ((if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
  have hne : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
  rw [kluyver_prime_val1129 hp n, ArithmeticFunction.moebius_apply_prime hp,
    Nat.totient_prime hp, Nat.cast_pred hp.pos]
  by_cases h : p ∣ n
  · rw [if_pos h, if_pos h]
    push_cast
    field_simp
    try ring
  · rw [if_neg h, if_neg h]
    push_cast
    field_simp
    try ring

/-- The term of the pole series at q = 1 is 1. Davenport, chapter 26, page 149, display (6). -/
theorem pintz_pole_term_one1129 (n : ℕ) :
    ((ArithmeticFunction.moebius 1 : ℤ) : ℂ) ^ 2 * ((Nat.totient 1 : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd 1 n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (1 / d) : ℤ) : ℂ) = 1 := by
  simp

private lemma divisors_filter_dvd_gcd {q N : ℕ} (hq : 1 ≤ q) :
    q.divisors.filter (fun d => d ∣ N) = (Nat.gcd q N).divisors := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left q N) (by omega)).ne'⟩
  · rintro ⟨⟨h1, h2⟩, _⟩
    exact ⟨⟨h1, by omega⟩, h2⟩

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, display (7): c_q(n) in
Kluyver's divisor form is multiplicative in q, being the Dirichlet convolution of mu with the
multiplicative function d times the indicator of d dividing n. -/
theorem kluyver_mul1129 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : Nat.Coprime a b) (n : ℕ) :
    ∑ d ∈ (Nat.gcd (a * b) n).divisors,
        (d : ℂ) * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) =
      (∑ d ∈ (Nat.gcd a n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℂ)) *
        ∑ d ∈ (Nat.gcd b n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (b / d) : ℤ) : ℂ) := by
  obtain ⟨h, hh⟩ : ∃ h : ArithmeticFunction ℂ, ∀ d, h d = if d ∣ n then (d : ℂ) else 0 :=
    ⟨⟨fun d => if d ∣ n then (d : ℂ) else 0, by simp⟩, fun d => rfl⟩
  have hmul : h.IsMultiplicative := by
    refine ⟨by rw [hh]; simp, ?_⟩
    intro x y hxy
    rw [hh, hh, hh]
    by_cases hx : x ∣ n
    · by_cases hy : y ∣ n
      · rw [if_pos hx, if_pos hy, if_pos (hxy.mul_dvd_of_dvd_of_dvd hx hy)]
        push_cast
        ring
      · rw [if_neg hy, if_neg (fun hd => hy (dvd_trans (dvd_mul_left y x) hd)), mul_zero]
    · rw [if_neg hx, if_neg (fun hd => hx (dvd_trans (dvd_mul_right x y) hd)), zero_mul]
  have key : ∀ q : ℕ, 1 ≤ q →
      ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) =
        (h * (ArithmeticFunction.moebius : ArithmeticFunction ℂ)) q := by
    intro q hq
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun i j => h i * (ArithmeticFunction.moebius : ArithmeticFunction ℂ) j),
      ← divisors_filter_dvd_gcd hq, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [hh]
    split_ifs <;> simp [ArithmeticFunction.intCoe_apply]
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha hb
  rw [key _ hab1, key a ha, key b hb]
  exact (hmul.mul ArithmeticFunction.isMultiplicative_moebius.intCast).map_mul_of_coprime hab

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7): the
q-th term mu(q)^2 c_q(n) / phi(q)^2 of the pole series is multiplicative in q. Holds for
every coprime pair, including a zero entry, where both sides are 0. -/
theorem pintz_pole_term_mul1129 {a b : ℕ} (hab : Nat.Coprime a b) (n : ℕ) :
    ((ArithmeticFunction.moebius (a * b) : ℤ) : ℂ) ^ 2 * ((Nat.totient (a * b) : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd (a * b) n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (a * b / d) : ℤ) : ℂ) =
      (((ArithmeticFunction.moebius a : ℤ) : ℂ) ^ 2 * ((Nat.totient a : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd a n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (a / d) : ℤ) : ℂ)) *
      (((ArithmeticFunction.moebius b : ℤ) : ℂ) ^ 2 * ((Nat.totient b : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd b n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (b / d) : ℤ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  rw [kluyver_mul1129 ha hb hab n, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
    Nat.totient_mul hab]
  push_cast
  ring

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, the passage from the series
to the Euler product: if the series over q of mu(q)^2 c_q(n) / phi(q)^2 converges absolutely,
then its sum is the Euler product S(n), the lab's `Sing`. Uses Mathlib's
`EulerProduct.eulerProduct_hasProd`, multiplicativity and the local factor at primes. -/
theorem sing_series_of_summable1129 (n : ℕ)
    (hs : Summable (fun q : ℕ => ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖)) :
    ∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) = (Sing n : ℂ) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, ∀ q, f q = ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := ⟨_, fun _ => rfl⟩
  have hs' : Summable (fun q => ‖f q‖) := by
    simp only [hf]
    exact hs
  have f0 : f 0 = 0 := by rw [hf]; simp
  have f1 : f 1 = 1 := by rw [hf]; exact pintz_pole_term_one1129 n
  have fm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    rw [hf, hf, hf]
    exact pintz_pole_term_mul1129 hab n
  have hp := EulerProduct.eulerProduct_hasProd f1 fm hs' f0
  have hloc : ∀ p : Nat.Primes, ∑' e : ℕ, f ((p : ℕ) ^ e) = (((if (p : ℕ) ∣ n then ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 : ℝ) : ℝ) : ℂ) := by
    intro p
    rw [tsum_eq_sum (s := {0, 1}) ?_, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero,
      pow_one, f1, hf, pintz_pole_factor_prime1129 p.2 n]
    intro e he
    have he2 : 2 ≤ e := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      omega
    rw [hf, ArithmeticFunction.moebius_apply_prime_pow p.2 (by omega), if_neg (by omega)]
    simp
  simp only [hloc] at hp
  have hS : (∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)) = ∑' q, f q := tsum_congr (fun q => (hf q).symm)
  rw [hS]
  have hre : HasProd (fun p : Nat.Primes => (if (p : ℕ) ∣ n then ((p : ℕ) : ℝ) / (((p : ℕ) : ℝ) - 1) else 1 - 1 / (((p : ℕ) : ℝ) - 1) ^ 2 : ℝ)) (∑' q, f q).re := by
    have h1 := (Complex.continuous_re.tendsto (∑' q, f q)).comp hp
    unfold HasProd
    refine h1.congr (fun s => ?_)
    simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
  have hc := hre.map Complex.ofRealHom Complex.continuous_ofReal
  have hSre : (∑' q, f q) = (((∑' q, f q).re : ℝ) : ℂ) := hp.unique hc
  have hSing : Sing n = (∑' q, f q).re := hre.tprod_eq
  rw [hSre, hSing]

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7) and the
absolute convergence step below them, in the binary case used by Pintz, arXiv 1804.05561
version 1, page 19, the Remark after the Corollary to Main-Lemma-1: for n >= 1 the series over
q of mu(q)^2 c_q(n) / phi(q)^2, with c_q(n) in Kluyver's divisor form, converges absolutely.
Proof: the term is multiplicative and vanishes at prime powers p^e with e >= 2, its modulus at
a prime p is 1/(p - 1) when p divides n and 1/(p - 1)^2 otherwise, so by Mathlib's
`EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum` every sum over smooth q
is at most exp(n + 1 + 4 zeta(2)). False at n = 0, where the term is mu(q)^2 / phi(q). -/
theorem pintz_pole_series_summable1129 (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun q : ℕ => ‖((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ)‖) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, ∀ q, f q = ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) := ⟨_, fun _ => rfl⟩
  have f0 : f 0 = 0 := by rw [hf]; simp
  have f1 : f 1 = 1 := by rw [hf]; exact pintz_pole_term_one1129 n
  have fm : ∀ {a b : ℕ}, Nat.Coprime a b → f (a * b) = f a * f b := by
    intro a b hab
    rw [hf, hf, hf]
    exact pintz_pole_term_mul1129 hab n
  suffices h : Summable (fun q => ‖f q‖) by
    simp only [hf] at h
    exact h
  have hprime : ∀ p : ℕ, p.Prime →
      ‖f p‖ ≤ (if p ∣ n then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2 := by
    intro p hp
    have h1 := pintz_pole_factor_prime1129 hp n
    rw [← hf p] at h1
    have hfp : f p = (((if p ∣ n then (p : ℝ) / ((p : ℝ) - 1)
        else 1 - 1 / ((p : ℝ) - 1) ^ 2) - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, ← h1, Complex.ofReal_one]
      ring
    have hx : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [hfp, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : p ∣ n
    · rw [if_pos h, if_pos h]
      have e : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
        rw [div_sub_one hne]
        ring
      rw [e, abs_of_nonneg (div_nonneg zero_le_one (by linarith))]
      have h2 : 1 / ((p : ℝ) - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have h3 : (0 : ℝ) ≤ 4 / (p : ℝ) ^ 2 := by positivity
      linarith
    · rw [if_neg h, if_neg h, zero_add]
      have e : (1 - 1 / ((p : ℝ) - 1) ^ 2 - 1) = -(1 / ((p : ℝ) - 1) ^ 2) := by ring
      rw [e, abs_neg, abs_of_nonneg (by positivity),
        div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
      nlinarith
  have hpow : ∀ p : ℕ, p.Prime → ∀ e : ℕ, 2 ≤ e → f (p ^ e) = 0 := by
    intro p hp e he2
    rw [hf, ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
    simp
  have hmem : ∀ e : ℕ, e ∉ ({0, 1} : Finset ℕ) → 2 ≤ e := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
    omega
  have hloc : ∀ p : ℕ, p.Prime → ∑' e : ℕ, ‖f (p ^ e)‖ = 1 + ‖f p‖ := by
    intro p hp
    rw [tsum_eq_sum (s := {0, 1}) ?_, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero,
      pow_one, f1, norm_one]
    intro e he
    rw [hpow p hp e (hmem e he), norm_zero]
  have hsumm : ∀ p : ℕ, p.Prime → Summable (fun e : ℕ => ‖‖f (p ^ e)‖‖) := by
    intro p hp
    refine summable_of_ne_finset_zero (s := {0, 1}) (fun e he => ?_)
    rw [hpow p hp e (hmem e he)]
    simp
  have key : ∀ N : ℕ, HasSum (fun m : N.smoothNumbers => ‖f m‖)
      (∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖) := fun N =>
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := fun q : ℕ => ‖f q‖) (by simp [f1])
      (fun {a b} hab => by
        show ‖f (a * b)‖ = ‖f a‖ * ‖f b‖
        rw [fm hab, norm_mul])
      (fun {p} hp => hsumm p hp) N).2
  have hsum2 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Real.exp ((n + 1 : ℝ) + 4 * ∑' k : ℕ, 1 / (k : ℝ) ^ 2) :=
    ⟨_, rfl⟩
  have hprod : ∀ N : ℕ, ∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖ ≤ B := by
    intro N
    calc ∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖
        = ∏ p ∈ N.primesBelow, (1 + ‖f p‖) :=
          Finset.prod_congr rfl (fun p hp => hloc p (Nat.prime_of_mem_primesBelow hp))
      _ ≤ ∏ p ∈ N.primesBelow, Real.exp (‖f p‖) := by
          gcongr with p hp
          rw [add_comm]
          exact Real.add_one_le_exp _
      _ = Real.exp (∑ p ∈ N.primesBelow, ‖f p‖) := (Real.exp_sum _ _).symm
      _ ≤ B := by
        rw [hB]
        apply Real.exp_le_exp.mpr
        calc ∑ p ∈ N.primesBelow, ‖f p‖
            ≤ ∑ p ∈ N.primesBelow, ((if p ∣ n then (1 : ℝ) else 0) + 4 / (p : ℝ) ^ 2) :=
              Finset.sum_le_sum (fun p hp => hprime p (Nat.prime_of_mem_primesBelow hp))
          _ = (∑ p ∈ N.primesBelow, (if p ∣ n then (1 : ℝ) else 0)) +
                4 * ∑ p ∈ N.primesBelow, 1 / (p : ℝ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              exact Finset.sum_congr rfl (fun p _ => by ring)
          _ ≤ (n + 1 : ℝ) + 4 * ∑' k : ℕ, 1 / (k : ℝ) ^ 2 := by
              refine add_le_add ?_ (mul_le_mul_of_nonneg_left
                (hsum2.sum_le_tsum _ (fun k _ => by positivity)) (by norm_num))
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
              have hsub : N.primesBelow.filter (fun p => p ∣ n) ⊆ Finset.range (n + 1) := by
                intro p hp
                rw [Finset.mem_filter] at hp
                rw [Finset.mem_range]
                exact Nat.lt_succ_of_le (Nat.le_of_dvd hn hp.2)
              have hc := Finset.card_le_card hsub
              rw [Finset.card_range] at hc
              exact_mod_cast hc
  refine summable_of_sum_le (c := B) (fun q => norm_nonneg _) (fun u => ?_)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ m ∈ u, m < N :=
    ⟨u.sup id + 1, fun m hm => Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
  have hind := (hasSum_subtype_iff_indicator (s := (N.smoothNumbers : Set ℕ))
    (f := fun q : ℕ => ‖f q‖)).mp (key N)
  calc ∑ m ∈ u, ‖f m‖
      ≤ ∑ m ∈ u, (N.smoothNumbers : Set ℕ).indicator (fun q : ℕ => ‖f q‖) m := by
        refine Finset.sum_le_sum (fun m hm => ?_)
        by_cases hm0 : m = 0
        · subst hm0
          rw [f0, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
        · rw [Set.indicator_of_mem
            (Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero hm0) (hN m hm))]
    _ ≤ ∏ p ∈ N.primesBelow, ∑' e : ℕ, ‖f (p ^ e)‖ :=
        sum_le_hasSum u (fun i _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) i) hind
    _ ≤ B := hprod N

/-- Davenport, Multiplicative Number Theory, chapter 26, page 149, displays (6) and (7), the
same argument as for the ternary series there: for n >= 1 the series over q of
mu(q)^2 c_q(n) / phi(q)^2, with c_q(n) in Kluyver's divisor form, is the Euler product S(n),
the lab's `Sing`. Proved from the Euler product step and the one statement of absolute
convergence `pintz_pole_series_summable1129`. -/
theorem sing_series_moebius1129 (n : ℕ) (hn : 1 ≤ n) :
    ∑' q : ℕ, ((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 * ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q n).divisors,
          (d : ℂ) * ((ArithmeticFunction.moebius (q / d) : ℤ) : ℂ) = (Sing n : ℂ) :=
  sing_series_of_summable1129 n (pintz_pole_series_summable1129 n hn)

/-- Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to Main-Lemma-1,
in Ramanujan sum form: for even n >= 1 the series over q of c_q(-n) c_q(1)^2 / phi(q)^2 is the
Euler product S(n). Same statement as the cited `pintz_sing_pole_series1129`, proved in full
from the Kluyver formula, c_q(1) = mu(q), absolute convergence and the Euler product
step. The evenness hypothesis is kept to match the cited statement and is not used. -/
theorem pintz_sing_pole_series1129_proved (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    ∑' q : ℕ, ((Nat.totient q : ℂ) ^ 2)⁻¹ *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((-(n : ℤ) : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) *
        (∑ h ∈ (Icc 1 q).filter (fun h => Nat.Coprime h q),
          phase131 ((h : ℝ) * ((1 : ℤ) : ℝ) / (q : ℝ))) = (Sing n : ℂ) := by
  have _ := hev
  rw [← sing_series_moebius1129 n hn]
  exact tsum_congr (fun q => pintz_pole_term_moebius1129 q n)

/-- Pintz, arXiv 1804.05561 version 1, page 19, the Remark after the Corollary to Main-Lemma-1:
S(chi_0, chi_0, n) = S(n) for even n >= 1. Same statement as the cited `pintz_sing_pole1129` of
SPLIT_elaz_relative1129.lean, now proved in full. -/
theorem pintz_sing_pole1129_closed (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    pintzSing1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) n = (Sing n : ℂ) := by
  unfold pintzSing1129
  rw [← pintz_sing_pole_series1129_proved n hev hn]
  exact tsum_congr (fun q => pintzCterm_pole_ramanujan1129 q (n : ℤ))

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.ramanujan_kluyver1129
#print axioms LeanLab.LPZ2007.ramanujan_one_eq_moebius1129
#print axioms LeanLab.LPZ2007.pintz_pole_term_moebius1129
#print axioms LeanLab.LPZ2007.kluyver_prime_val1129
#print axioms LeanLab.LPZ2007.pintz_pole_term_not_squarefree1129
#print axioms LeanLab.LPZ2007.pintz_pole_factor_prime1129
#print axioms LeanLab.LPZ2007.pintz_pole_term_one1129
#print axioms LeanLab.LPZ2007.kluyver_mul1129
#print axioms LeanLab.LPZ2007.pintz_pole_term_mul1129
#print axioms LeanLab.LPZ2007.sing_series_of_summable1129
#print axioms LeanLab.LPZ2007.pintz_pole_series_summable1129
#print axioms LeanLab.LPZ2007.sing_series_moebius1129
#print axioms LeanLab.LPZ2007.pintz_sing_pole_series1129_proved
#print axioms LeanLab.LPZ2007.pintz_sing_pole1129_closed
