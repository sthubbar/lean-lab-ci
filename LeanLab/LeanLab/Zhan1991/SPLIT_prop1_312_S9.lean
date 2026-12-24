/-
P0068 Zhan 1991, Proposition 1 for (3.12), page 269 last paragraph with pages 266 and 267,
split into one new cited LEAF plus the two LEAFs of SPLIT_prop3_312_S9.lean. Burst 20261124,
session S9, unit S9-06. Source: papers/P0068.pdf, journal pages 266, 267 and 269, pdf pages 8,
9 and 11. AI-written Lean code, Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.

Page 266: by (3.5), `1 ≤ j₀ ≤ 10`; Perron's formula for `f_{j₀}`, the line shift with Lemma 7
and, by page 269, the usual second power moment of `L(s, χ)` over `[T₂, 2T₂]` in place of
Lemma 2 give `Σ_{χ≠χ₀} ∫_{T₂}^{2T₂} |f_{j₀}(1/2+it, χ)|² dt ≪ q|T₂| L^c`. Page 266 bottom and
page 267 top: Cauchy, Lemma 6 and (3.13) give
`Σ_χ ∫ |F| ≪ (q|T₂|)^{1/2} (q|T₂| + N N_{j₀}⁻¹)^{1/2} L^{c}
≪ (qN)^{1/2} (|T₂| A / N) L^{-B-c₀}` if `N_{j₀} ≥ N A⁻¹ L^{c₅}`, `|T₂| ≥ N A⁻¹` and `c₁, c₅`
are large. The `f_{j₀}` bound is the new LEAF; Cauchy and the mean value bound are the LEAFs
of Proposition 3 for (3.12); the rest is PROVED.
-/
import LeanLab.Zhan1991.SPLIT_prop3_312_S9
import LeanLab.BHP1997.Gallagher605

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

private theorem two_pow_card_sq_le_four_mul_prod_k7q2 (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    (2 : ℕ) ^ (2 * s.card) ≤ 4 * ∏ p ∈ s, p := by
  classical
  have aux : ∀ n, ∀ s : Finset ℕ, s.card = n → (∀ p ∈ s, p.Prime) →
      (2 : ℕ) ^ (2 * s.card) ≤ 4 * ∏ p ∈ s, p := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hs hp
      by_cases hsmall : s.card ≤ 2
      · have hcard0 : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
        rcases hcard0 with h0 | h1 | h2
        · have hs0 : s = ∅ := Finset.card_eq_zero.mp h0
          subst hs0; simp
        · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have hx := hp x (Finset.mem_singleton_self x)
          have hx2 : 2 ≤ x := hx.two_le
          simp only [Finset.card_singleton, Finset.prod_singleton]
          have hpow : (2 : ℕ) ^ (2 * 1) = 4 := by norm_num
          rw [hpow]
          nlinarith
        · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
          have hx := hp x (by simp)
          have hy := hp y (by simp)
          have hx2 : 2 ≤ x := hx.two_le
          have hy2 : 2 ≤ y := hy.two_le
          have hne : x ≠ y := hxy
          have hprod : 6 ≤ x * y := by
            by_cases hx2' : x = 2
            · subst hx2'
              have hy3 : 3 ≤ y := by
                have := hy.two_le
                omega
              nlinarith
            · have hx3 : 3 ≤ x := by omega
              nlinarith
          simp only [Finset.card_pair hxy, Finset.prod_pair hxy]
          norm_num
          nlinarith
      · push Not at hsmall
        have hex : ∃ p ∈ s, 5 ≤ p := by
          by_contra h
          push Not at h
          have hsub : s ⊆ ({2, 3} : Finset ℕ) := by
            intro q hq
            have hqp := hp q hq
            have hq5 := h q hq
            have hq2 := hqp.two_le
            have hq4 : q < 5 := by omega
            interval_cases q
            · simp
            · simp
            · norm_num at hqp
          have hc := Finset.card_le_card hsub
          simp at hc
          omega
        obtain ⟨p, hps, hp5⟩ := hex
        have hcard_erase : (s.erase p).card = n - 1 := by
          rw [Finset.card_erase_of_mem hps, hs]
        have hsub : ∀ q ∈ s.erase p, q.Prime := fun q hq => hp q (Finset.mem_of_mem_erase hq)
        have hih := ih (n - 1) (by omega) (s.erase p) hcard_erase hsub
        have hprod : ∏ q ∈ s, q = p * ∏ q ∈ s.erase p, q := by
          conv_lhs => rw [← Finset.insert_erase hps]
          rw [Finset.prod_insert (Finset.notMem_erase p s)]
        have hcard_eq : s.card = (s.erase p).card + 1 := by
          rw [Finset.card_erase_of_mem hps]; omega
        rw [hprod, hcard_eq]
        -- 2 ^ (2 * ((s.erase p).card + 1)) = 4 * 2 ^ (2 * (s.erase p).card)
        have hpow : (2 : ℕ) ^ (2 * ((s.erase p).card + 1)) =
            4 * (2 : ℕ) ^ (2 * (s.erase p).card) := by
          rw [mul_add, mul_one, pow_add]; ring
        rw [hpow]
        have h4 : 4 * (2 : ℕ) ^ (2 * (s.erase p).card) ≤
            4 * (4 * ∏ q ∈ s.erase p, q) := Nat.mul_le_mul_left 4 hih
        have hstep : 4 * (4 * ∏ q ∈ s.erase p, q) ≤
            4 * (p * ∏ q ∈ s.erase p, q) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right _ (by omega)
        exact le_trans h4 hstep
  exact aux s.card s rfl hp

private theorem two_pow_card_le_two_mul_sqrt_prod_k7q2 (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    (2 : ℝ) ^ s.card ≤ 2 * Real.sqrt (∏ p ∈ s, p) := by
  have hnat := two_pow_card_sq_le_four_mul_prod_k7q2 s hp
  have hcast : (2 : ℝ) ^ (2 * s.card) ≤ 4 * ((∏ p ∈ s, p : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hcast' : ((∏ p ∈ s, p : ℕ) : ℝ) = ∏ p ∈ s, (p : ℝ) := by push_cast; simp
  rw [hcast'] at hcast
  have hP0 : 0 ≤ ∏ p ∈ s, (p : ℝ) := Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)
  have hsq : ((2 : ℝ) ^ s.card) ^ 2 ≤ (2 * Real.sqrt (∏ p ∈ s, (p : ℝ))) ^ 2 := by
    have hpow : ((2 : ℝ) ^ s.card) ^ 2 = (2 : ℝ) ^ (2 * s.card) := by
      rw [← pow_mul]; congr 1; ring
    rw [hpow, mul_pow, Real.sq_sqrt hP0]
    norm_num
    linarith
  have hR : 0 ≤ 2 * Real.sqrt (∏ p ∈ s, (p : ℝ)) := by positivity
  have hL : 0 ≤ (2 : ℝ) ^ s.card := by positivity
  have habs := (sq_le_sq.mp hsq)
  simpa only [abs_of_nonneg hL, abs_of_nonneg hR] using habs

private theorem card_divisors_prod_primes_k7q2 (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).divisors.card = 2 ^ s.card := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert p s hpnot ih =>
    have hps : ∀ q ∈ s, q.Prime := fun q hq => hp q (Finset.mem_insert_of_mem hq)
    have hpprime : p.Prime := hp p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      rw [Nat.coprime_prod_right_iff]
      intro q hq
      have hqprime := hps q hq
      refine hpprime.coprime_iff_not_dvd.mpr ?_
      intro hpq
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp hpq
      exact hpnot (heq ▸ hq)
    rw [Finset.prod_insert hpnot, Finset.card_insert_of_notMem hpnot]
    rw [Nat.Coprime.card_divisors_mul hcop, ih hps]
    have hpcard : p.divisors.card = 2 := by
      rw [hpprime.divisors]
      exact Finset.card_pair (Ne.symm hpprime.ne_one)
    rw [hpcard, pow_succ]
    ring


private theorem sum_mu_divisors_eq_indicator_k7q2 (m n : ℕ) (hm : 0 < m) :
    (∑ e ∈ m.divisors,
        if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
      = if Nat.Coprime n m then (1 : ℂ) else 0 := by
  classical
  have hfilt : m.divisors.filter (fun e => e ∣ n) = (Nat.gcd n m).divisors := by
    have h1 := Nat.divisors_filter_dvd_of_dvd (n := m) (m := Nat.gcd n m) hm.ne'
      (Nat.gcd_dvd_right n m)
    rw [← h1]
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hem, hmne⟩, hen⟩
      exact ⟨⟨hem, hmne⟩, Nat.dvd_gcd hen hem⟩
    · rintro ⟨⟨hem, hmne⟩, hgcd⟩
      exact ⟨⟨hem, hmne⟩, hgcd.trans (Nat.gcd_dvd_left n m)⟩
  have hsum : (∑ e ∈ m.divisors,
      if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
      = ∑ e ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    rw [← hfilt, Finset.sum_filter]
  rw [hsum]
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      ArithmeticFunction.zeta) (Nat.gcd n m)
      = ∑ e ∈ (Nat.gcd n m).divisors, (ArithmeticFunction.moebius e : ℂ) := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [← hmul]
  have hone : ((ArithmeticFunction.moebius : ArithmeticFunction ℂ) *
      ArithmeticFunction.zeta) = (1 : ArithmeticFunction ℂ) :=
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  rw [hone, ArithmeticFunction.one_apply]

private theorem coprime_prod_primes_iff_k7q2 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (n : ℕ) :
    (∀ p ∈ S, ¬ p ∣ n) ↔ Nat.Coprime n (∏ p ∈ S, p) := by
  constructor
  · intro h
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    exact ((hS p hp).coprime_iff_not_dvd.mpr (h p hp)).symm
  · intro h p hp hpn
    have hpp := hS p hp
    have hpm : p ∣ ∏ q ∈ S, q := Finset.dvd_prod_of_mem (fun q => q) hp
    have hgd : p ∣ Nat.gcd n (∏ q ∈ S, q) := Nat.dvd_gcd hpn hpm
    rw [Nat.Coprime] at h
    rw [h] at hgd
    exact hpp.not_dvd_one hgd

private theorem apply_eq_primitive_mul_indicator_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    χ (n : ZMod q) =
      χ.primitiveCharacter (n : ZMod χ.conductor) *
        (if ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)),
            ¬ p ∣ n then (1 : ℂ) else 0) := by
  classical
  set d := χ.conductor with hddef
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdne0 : d ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero d := ⟨hdne0⟩
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d) with hSdef
  by_cases hdiv : ∀ p ∈ S, ¬ p ∣ n
  · rw [if_pos hdiv]
    by_cases hχ0 : χ.primitiveCharacter (n : ZMod d) = 0
    · rw [hχ0, zero_mul]
      have hnotd : ¬ Nat.Coprime n d := by
        intro hc
        have hcZ : IsCoprime (n : ℤ) d := Nat.isCoprime_iff_coprime.mpr hc
        have hz : χ.primitiveCharacter (n : ℤ) = 0 := by simpa using hχ0
        exact (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mp hz hcZ
      have hnotq : ¬ Nat.Coprime n q := fun hc => hnotd (hc.of_dvd_right hdvd)
      have hz := (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
        (fun h => hnotq (Nat.isCoprime_iff_coprime.mp h))
      simpa using hz
    · have hcopd : IsCoprime (n : ℤ) d := by
        by_contra h
        apply hχ0
        have hz := (DirichletCharacter.apply_eq_zero_iff χ.primitiveCharacter (n : ℤ)).mpr h
        simpa using hz
      have hcopdNat : Nat.Coprime n d := Nat.isCoprime_iff_coprime.mp hcopd
      have hcopqNat : Nat.Coprime n q := by
        by_contra hnot
        obtain ⟨p, hpprime, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
        by_cases hpd : p ∣ d
        · have hpdvd : p ∣ Nat.gcd n d := Nat.dvd_gcd hpn hpd
          rw [hcopdNat] at hpdvd
          exact hpprime.not_dvd_one hpdvd
        · have hpS : p ∈ S := by
            rw [hSdef]
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hpprime, hpq, NeZero.ne q⟩, hpd⟩
          exact hdiv p hpS hpn
      have hcopq : IsCoprime (n : ℤ) q := Nat.isCoprime_iff_coprime.mpr hcopqNat
      have h := χ.primitiveCharacter_apply_of_isCoprime (a := (n : ℤ)) hcopq
      simpa using h.symm
  · rw [if_neg hdiv, mul_zero]
    push Not at hdiv
    obtain ⟨p, hpqmem, hpn⟩ := hdiv
    rw [hSdef] at hpqmem
    obtain ⟨hpqmem, hpd⟩ := Finset.mem_filter.mp hpqmem
    have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hpqmem
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpqmem
    have hnotq : ¬ Nat.Coprime n q :=
      Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hpprime, hpn, hpq⟩
    have hz := (DirichletCharacter.apply_eq_zero_iff χ (n : ℤ)).mpr
      (fun h => hnotq (Nat.isCoprime_iff_coprime.mp h))
    simpa using hz

private theorem norm_sum_Icc_all_char_le_k7q2 (q : ℕ) [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (y : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q)‖ ≤
      2 * Real.sqrt q * (1 + Real.log q) := by
  classical
  set d := χ.conductor with hddef
  have hdvd : d ∣ q := χ.conductor_dvd_level
  have hdne0 : d ≠ 0 := χ.conductor_ne_zero
  haveI : NeZero d := ⟨hdne0⟩
  have hdpos : 0 < d := Nat.pos_of_ne_zero hdne0
  have hd1 : 1 < d := by
    by_contra hnot
    have hd_eq1 : d = 1 := by omega
    exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hd_eq1)
  have hχ0prim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  set S : Finset ℕ := q.primeFactors.filter (fun p => ¬ p ∣ d) with hSdef
  have hpS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [hSdef] at hp
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  set m : ℕ := ∏ p ∈ S, p with hmdef
  have hm_ne0 : m ≠ 0 := by
    rw [hmdef]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp => (hpS p hp).ne_zero)
  have hm_dvd_q : m ∣ q := by
    have hsub : S ⊆ q.primeFactors := by
      intro p hp
      rw [hSdef] at hp
      exact (Finset.mem_filter.mp hp).1
    have h1 : m ∣ ∏ p ∈ q.primeFactors, p := by
      rw [hmdef]
      exact Finset.prod_dvd_prod_of_subset S q.primeFactors id hsub
    exact h1.trans (Nat.prod_primeFactors_dvd q)
  have hcop_md : Nat.Coprime m d := by
    rw [Nat.coprime_prod_left_iff]
    intro p hp
    have hpp := hpS p hp
    have hn : ¬ p ∣ d := by
      rw [hSdef] at hp
      exact (Finset.mem_filter.mp hp).2
    exact hpp.coprime_iff_not_dvd.mpr hn
  have hq_eq : q = d * (q / d) := (Nat.mul_div_cancel' hdvd).symm
  have hm_dvd_qd : m ∣ q / d := by
    have hmul : m ∣ d * (q / d) := by
      rw [← hq_eq]
      exact hm_dvd_q
    rw [mul_comm] at hmul
    exact (Nat.Coprime.dvd_mul_right hcop_md).mp hmul
  have hdm_le_q : d * m ≤ q := by
    have hle : m ≤ q / d := Nat.le_of_dvd
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd) hdpos) hm_dvd_qd
    calc d * m ≤ d * (q / d) := Nat.mul_le_mul_left d hle
      _ = q := hq_eq.symm
  have hcard : m.divisors.card = 2 ^ S.card := by
    rw [hmdef]
    exact card_divisors_prod_primes_k7q2 S hpS
  have hbound0 : ∀ r : ℕ,
      ‖∑ n ∈ Finset.Icc 1 r, χ.primitiveCharacter (n : ZMod d)‖ ≤
        Real.sqrt d * (1 + Real.log d) := by
    intro r
    exact LeanLab.PNTPort.BV.polya_vinogradov_Icc hd1 hχ0prim r
  have hpoint : ∀ n : ℕ,
      χ (n : ZMod q) =
        χ.primitiveCharacter (n : ZMod d) *
          (∑ e ∈ m.divisors,
            if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) := by
    intro n
    rw [apply_eq_primitive_mul_indicator_k7q2 χ hχ n]
    congr 1
    have hmu := sum_mu_divisors_eq_indicator_k7q2 m n (Nat.pos_of_ne_zero hm_ne0)
    rw [hmu]
    have hiff : (∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n)
        ↔ Nat.Coprime n m := by
      simpa [hmdef, hSdef, hddef] using coprime_prod_primes_iff_k7q2 S hpS n
    by_cases hC : Nat.Coprime n m
    · have hP : ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n :=
        hiff.mpr hC
      rw [if_pos hP, if_pos hC]
    · have hP : ¬ ∀ p ∈ (q.primeFactors.filter (fun p => ¬ p ∣ χ.conductor)), ¬ p ∣ n :=
        fun hh => hC (hiff.mp hh)
      rw [if_neg hP, if_neg hC]
  have hreindex : ∀ e ∈ m.divisors,
      ∑ n ∈ (Finset.Icc 1 y).filter (fun n => e ∣ n), χ.primitiveCharacter (n : ZMod d)
        = χ.primitiveCharacter (e : ZMod d) *
          ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d) := by
    intro e he
    have hepos : 0 < e := Nat.pos_of_mem_divisors he
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (s := (Finset.Icc 1 y).filter (fun n => e ∣ n))
      (t := Finset.Icc 1 (y / e)) (fun n => n / e) (fun r => e * r)
      (f := fun n => χ.primitiveCharacter (n : ZMod d))
      (g := fun r => χ.primitiveCharacter (e : ZMod d) * χ.primitiveCharacter (r : ZMod d))
      ?_ ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hny⟩, hen⟩ := hn
      rw [Finset.mem_Icc]
      constructor
      · have hele : e ≤ n := Nat.le_of_dvd (by omega) hen
        exact Nat.div_pos hele hepos
      · exact Nat.div_le_div_right hny
    · intro r hr
      rw [Finset.mem_Icc] at hr
      rw [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · constructor
        · exact Nat.mul_pos hepos (by omega)
        · have hmul : e * r ≤ e * (y / e) := Nat.mul_le_mul_left e hr.2
          have hdivle : e * (y / e) ≤ y := Nat.mul_div_le y e
          exact hmul.trans hdivle
      · exact dvd_mul_right e r
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact Nat.mul_div_cancel' hn.2
    · intro r _
      exact Nat.mul_div_cancel_left r hepos
    · intro n hn
      rw [Finset.mem_filter] at hn
      have hcast : (n : ZMod d) = (e : ZMod d) * ((n / e : ℕ) : ZMod d) := by
        rw [← Nat.cast_mul, Nat.mul_div_cancel' hn.2]
      rw [hcast, map_mul]
  have hsum_rewrite :
      ‖∑ n ∈ Finset.Icc 1 y, χ (n : ZMod q)‖
        = ‖∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (χ.primitiveCharacter (e : ZMod d) *
              ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖ := by
    congr 1
    rw [Finset.sum_congr rfl (fun n _ => hpoint n)]
    have hLsum : ∑ n ∈ Finset.Icc 1 y,
        χ.primitiveCharacter (n : ZMod d) *
          ∑ e ∈ m.divisors,
            (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
        = ∑ n ∈ Finset.Icc 1 y, ∑ e ∈ m.divisors,
            χ.primitiveCharacter (n : ZMod d) *
              (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
    rw [hLsum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have hL : ∑ n ∈ Finset.Icc 1 y,
        χ.primitiveCharacter (n : ZMod d) *
          (if e ∣ n then (ArithmeticFunction.moebius e : ℂ) else 0)
        = ∑ n ∈ (Finset.Icc 1 y).filter (fun n => e ∣ n),
            χ.primitiveCharacter (n : ZMod d) * (ArithmeticFunction.moebius e : ℂ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n hn
      by_cases h : e ∣ n <;> simp [h]
    rw [hL, ← hreindex e he, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [hsum_rewrite]
  have hnorm_sum : ‖∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℂ) *
            (χ.primitiveCharacter (e : ZMod d) *
              ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖
      ≤ ∑ e ∈ m.divisors, Real.sqrt d * (1 + Real.log d) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun e he => ?_))
    have hμ : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
      have h1 : |ArithmeticFunction.moebius e| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      rw [show (ArithmeticFunction.moebius e : ℂ) =
        ((ArithmeticFunction.moebius e : ℤ) : ℂ) by simp, Complex.norm_intCast]
      have h2 : ((|ArithmeticFunction.moebius e| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h1
      simpa [Int.cast_abs] using h2
    have hχ0e : ‖χ.primitiveCharacter (e : ZMod d)‖ ≤ 1 :=
      DirichletCharacter.norm_le_one χ.primitiveCharacter _
    have hA := hbound0 (y / e)
    calc
      ‖(ArithmeticFunction.moebius e : ℂ) *
          (χ.primitiveCharacter (e : ZMod d) *
            ∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d))‖
          = ‖(ArithmeticFunction.moebius e : ℂ)‖ *
              ‖χ.primitiveCharacter (e : ZMod d)‖ *
              ‖∑ r ∈ Finset.Icc 1 (y / e), χ.primitiveCharacter (r : ZMod d)‖ := by
            rw [norm_mul, norm_mul, mul_assoc]
      _ ≤ 1 * 1 * (Real.sqrt d * (1 + Real.log d)) := by
            apply mul_le_mul
            · exact mul_le_mul hμ hχ0e (norm_nonneg _) (by positivity)
            · exact hA
            · positivity
            · positivity
      _ = Real.sqrt d * (1 + Real.log d) := by ring
  refine hnorm_sum.trans ?_
  have hcard' : ∑ e ∈ m.divisors, Real.sqrt d * (1 + Real.log d)
      = (m.divisors.card : ℝ) * (Real.sqrt d * (1 + Real.log d)) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard', hcard]
  push_cast
  have h2m : (2 : ℝ) ^ S.card ≤ 2 * Real.sqrt m := by
    simpa [hmdef] using two_pow_card_le_two_mul_sqrt_prod_k7q2 S hpS
  have hlogd : 0 ≤ 1 + Real.log d := by
    have : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd1.le)
    linarith
  have hmain : (2 : ℝ) ^ S.card * (Real.sqrt d * (1 + Real.log d))
      ≤ (2 * Real.sqrt m) * (Real.sqrt d * (1 + Real.log d)) := by
    apply mul_le_mul_of_nonneg_right h2m
    positivity
  refine hmain.trans ?_
  have hsqrt_eq : 2 * Real.sqrt m * (Real.sqrt d * (1 + Real.log d))
      = 2 * (Real.sqrt m * Real.sqrt d) * (1 + Real.log d) := by ring
  rw [hsqrt_eq]
  have hsqrtmd : Real.sqrt m * Real.sqrt d = Real.sqrt ((d * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg d)]
    ring
  rw [hsqrtmd]
  have hdm : Real.sqrt ((d * m : ℕ) : ℝ) ≤ Real.sqrt q := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hdm_le_q
  have hdq : d ≤ q := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd
  have hlog_le : Real.log d ≤ Real.log q := by
    apply Real.log_le_log (by exact_mod_cast hdpos)
    exact_mod_cast hdq
  have h1log : 0 ≤ 1 + Real.log d := hlogd
  calc
    2 * Real.sqrt ((d * m : ℕ) : ℝ) * (1 + Real.log d)
        = 2 * (Real.sqrt ((d * m : ℕ) : ℝ) * (1 + Real.log d)) := by ring
    _ ≤ 2 * (Real.sqrt q * (1 + Real.log q)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul hdm (by linarith [hlog_le]) h1log (Real.sqrt_nonneg q)
    _ = 2 * Real.sqrt q * (1 + Real.log q) := by ring



private theorem prod_ge_pow_card_k7q2 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : ∀ x ∈ s, c ≤ f x) (hc : 0 ≤ c) : c ^ s.card ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
      have hfa := h a (Finset.mem_insert_self a s)
      have hih := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      have hp0 : 0 ≤ c ^ s.card := pow_nonneg hc _
      calc c ^ s.card * c = c * c ^ s.card := by ring
        _ ≤ f a * ∏ x ∈ s, f x := mul_le_mul hfa hih hp0 (le_trans hc hfa)

private theorem cond35_x_le_k7q2 {N : ℕ} {Nv : Fin 20 → ℝ} {j : Fin 20}
    (hC : Cond35 N Nv) : Nv j ≤ (2 : ℝ) ^ 19 * (N : ℝ) := by
  classical
  have hprod := hC.2.2.1
  have hsplit := Finset.prod_mul_prod_compl ({j} : Finset (Fin 20)) Nv
  rw [Finset.prod_singleton] at hsplit
  have hcard : (({j} : Finset (Fin 20))ᶜ).card = 19 := by
    rw [Finset.compl_singleton, Finset.card_erase_of_mem (Finset.mem_univ j)]
    norm_num
  have hrest0 := prod_ge_pow_card_k7q2 (({j} : Finset (Fin 20))ᶜ) Nv (1 / 2)
    (fun i _ => hC.1 i) (by norm_num)
  rw [hcard] at hrest0
  have hx0 : 0 ≤ Nv j := le_trans (by norm_num) (hC.1 j)
  have h1 : Nv j * (1 / 2 : ℝ) ^ 19 ≤ (N : ℝ) := by
    calc Nv j * (1 / 2 : ℝ) ^ 19
        ≤ Nv j * ∏ i ∈ ({j} : Finset (Fin 20))ᶜ, Nv i :=
          mul_le_mul_of_nonneg_left hrest0 hx0
      _ = ∏ i : Fin 20, Nv i := hsplit
      _ ≤ (N : ℝ) := hprod
  have h2 : ((1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ 19 = 1 := by norm_num
  calc Nv j = Nv j * (((1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ 19) := by rw [h2, mul_one]
    _ = (Nv j * (1 / 2 : ℝ) ^ 19) * (2 : ℝ) ^ 19 := by ring
    _ ≤ (N : ℝ) * (2 : ℝ) ^ 19 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 : ℝ) ^ 19 * (N : ℝ) := by ring

private theorem abel_Icc_k7q2 (w c : ℕ → ℂ) {lo : ℕ} (hlo : 1 ≤ lo) :
    ∀ n : ℕ,
      ∑ x ∈ Finset.Icc lo (lo + n), w x * c x =
        w (lo + n) * (∑ x ∈ Finset.Icc lo (lo + n), c x) -
        ∑ x ∈ Finset.Icc lo (lo + n - 1),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, c y) := by
  intro n
  induction n with
  | zero =>
      have hempty : Finset.Icc lo (lo - 1) = ∅ := Finset.Icc_eq_empty (by omega)
      simp only [add_zero]
      rw [hempty, Finset.sum_empty, sub_zero]
      simp [Finset.Icc_self]
  | succ n ih =>
      have hle : lo ≤ lo + n := by omega
      have hstep : lo + (n + 1) = lo + n + 1 := by omega
      have hlast : lo + n + 1 - 1 = lo + n := by omega
      rw [hstep, hlast]
      have hs1 : ∑ x ∈ Finset.Icc lo (lo + n + 1), w x * c x =
          (∑ x ∈ Finset.Icc lo (lo + n), w x * c x) + w (lo + n + 1) * c (lo + n + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : lo ≤ lo + n + 1)]
      have hs2 : ∑ x ∈ Finset.Icc lo (lo + n + 1), c x =
          (∑ x ∈ Finset.Icc lo (lo + n), c x) + c (lo + n + 1) := by
        rw [Finset.sum_Icc_succ_top (by omega : lo ≤ lo + n + 1)]
      have hs3 : ∑ x ∈ Finset.Icc lo (lo + n),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, c y)
          = (∑ x ∈ Finset.Icc lo (lo + n - 1),
              (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, c y)) +
            (w (lo + n + 1) - w (lo + n)) *
              (∑ y ∈ Finset.Icc lo (lo + n), c y) := by
        have hrew : (lo + n) = (lo + n - 1) + 1 := by omega
        conv_lhs => rw [hrew]
        rw [Finset.sum_Icc_succ_top (by omega : lo ≤ (lo + n - 1) + 1)]
        rw [show lo + n - 1 + 1 = lo + n by omega]
      rw [hs1, hs2, hs3, ih]
      ring

private lemma norm_exp_sub_one_min_k7q2 (z : ℂ) (hz : |z.re| ≤ Real.log 2 / 2) :
    ‖Complex.exp z - 1‖ ≤ 3 * min 1 ‖z‖ := by
  by_cases hz1 : ‖z‖ ≤ 1
  · have h := Complex.norm_exp_sub_one_le hz1
    have hmin : min (1 : ℝ) ‖z‖ = ‖z‖ := min_eq_right hz1
    rw [hmin]
    linarith [norm_nonneg z]
  · have h1 : 1 ≤ ‖z‖ := le_of_lt (lt_of_not_ge hz1)
    rw [min_eq_left h1]
    have hre : z.re ≤ Real.log 2 / 2 := le_trans (le_abs_self _) hz
    have he : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
    have hle : ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    have hExp : ‖Complex.exp z‖ ≤ 2 := by
      rw [he]
      refine le_trans (Real.exp_le_exp.mpr hre) ?_
      have hl2 : Real.log 2 / 2 ≤ Real.log 2 := by
        have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
        linarith
      refine le_trans (Real.exp_le_exp.mpr hl2) ?_
      rw [Real.exp_log (by norm_num)]
    rw [norm_one] at hle
    linarith

private theorem norm_cpow_step_k7q2 (n : ℕ) (hn : 1 ≤ n) (c T : ℝ)
    (hT : 1 ≤ T) (hc : |c| ≤ 2 * T) :
    ‖(((n + 1 : ℕ) : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)) -
      ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))‖
    ≤ 9 / Real.sqrt (n : ℝ) * min 1 (T / (n : ℝ)) := by
  let s : ℂ := (1 / 2 : ℂ) + (c : ℂ) * Complex.I
  have hTpos : 0 < T := by linarith
  have hs_re : s.re = 1 / 2 := by
    dsimp only [s]
    simp [Complex.add_re, Complex.mul_re, Complex.ofReal_re]
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1c : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 by omega)
  have hlogpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlogpos_n1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + 1 by omega)
  set Δ : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) with hΔdef
  have hpow (m : ℕ) (hm : 1 ≤ m) :
      ((m : ℂ) ^ (-s)) = Complex.exp ((-s) * (Real.log m : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show m ≠ 0 by omega)),
      ← Complex.natCast_log]
    congr 1
    ring
  have hdiff : ((n + 1 : ℕ) : ℂ) ^ (-s) - (n : ℂ) ^ (-s)
      = Complex.exp (-s * (Real.log (n : ℝ) : ℂ)) *
        (Complex.exp ((-s) * ((Δ : ℝ) : ℂ)) - 1) := by
    rw [hpow (n + 1) (by omega), hpow n hn]
    have harg : (-s) * (Real.log ((n + 1 : ℕ) : ℝ) : ℂ)
        = (-s) * (Real.log (n : ℝ) : ℂ) + (-s) * ((Δ : ℝ) : ℂ) := by
      rw [hΔdef]; push_cast; ring
    rw [harg, Complex.exp_add]
    ring
  rw [hdiff, norm_mul, ← hpow n hn, Complex.norm_natCast_cpow_of_pos (show 0 < n by omega)]
  have hnormpref : ((n : ℝ) ^ (-s).re) = 1 / Real.sqrt (n : ℝ) := by
    have hre : (-s).re = -(1 / 2 : ℝ) := by
      rw [Complex.neg_re, hs_re]
    rw [hre, Real.rpow_neg hlogpos_n.le, Real.sqrt_eq_rpow]
    ring
  rw [hnormpref]
  set z : ℂ := (-s) * ((Δ : ℝ) : ℂ) with hzdef
  have hΔge : 0 ≤ Δ := by
    rw [hΔdef]
    exact sub_nonneg.mpr (Real.log_le_log hlogpos_n (by exact_mod_cast (by omega : n ≤ n + 1)))
  have hΔle_log2 : Δ ≤ Real.log 2 := by
    rw [hΔdef, ← Real.log_div hlogpos_n1.ne' hlogpos_n.ne']
    apply Real.log_le_log (div_pos hlogpos_n1 hlogpos_n)
    rw [div_le_iff₀ hlogpos_n]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  have hΔle_inv : Δ ≤ 1 / (n : ℝ) := by
    rw [hΔdef, ← Real.log_div hlogpos_n1.ne' hlogpos_n.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hlogpos_n1 hlogpos_n)
    rw [div_sub_one hlogpos_n.ne'] at h
    have he : (((n + 1 : ℕ) : ℝ) - (n : ℝ)) / (n : ℝ) = 1 / (n : ℝ) := by
      push_cast
      field_simp [hlogpos_n.ne']
      ring
    linarith [h, he]
  have hzre : |z.re| ≤ Real.log 2 / 2 := by
    have hz_re : z.re = -(1 / 2 : ℝ) * Δ := by
      rw [hzdef, Complex.mul_re]
      simp [Complex.neg_re, hs_re]
    rw [hz_re, abs_mul, abs_neg, abs_of_nonneg hΔge, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith
  have hnorm12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have hnormcI : ‖(c : ℂ) * Complex.I‖ = |c| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsnorm : ‖s‖ ≤ 1 + |c| := by
    change ‖((1 / 2 : ℂ) + (c : ℂ) * Complex.I)‖ ≤ 1 + |c|
    calc ‖((1 / 2 : ℂ) + (c : ℂ) * Complex.I)‖
        ≤ ‖(1 / 2 : ℂ)‖ + ‖(c : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = 1 / 2 + |c| := by rw [hnorm12, hnormcI]
      _ ≤ 1 + |c| := by linarith [abs_nonneg c]
  have hsT : ‖s‖ ≤ 3 * T := by
    calc ‖s‖ ≤ 1 + |c| := hsnorm
      _ ≤ 1 + 2 * T := by linarith
      _ ≤ 3 * T := by linarith
  have hznorm : ‖z‖ ≤ 3 * T / (n : ℝ) := by
    have : ‖z‖ = ‖s‖ * Δ := by
      rw [hzdef, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔge]
    rw [this]
    calc ‖s‖ * Δ ≤ (3 * T) * (1 / (n : ℝ)) := by
          apply mul_le_mul hsT hΔle_inv hΔge (by linarith : 0 ≤ 3 * T)
      _ = 3 * T / (n : ℝ) := by ring
  have hminle : min 1 ‖z‖ ≤ 3 * min 1 (T / (n : ℝ)) := by
    have hmn : min (1 : ℝ) (3 * T / (n : ℝ)) ≤ 3 * min 1 (T / (n : ℝ)) := by
      by_cases hle : T / (n : ℝ) ≤ 1
      · have hR : min (1 : ℝ) (T / (n : ℝ)) = T / (n : ℝ) := min_eq_right hle
        rw [hR]
        have hmin3 : min (1 : ℝ) (3 * T / (n : ℝ)) ≤ 3 * T / (n : ℝ) := min_le_right _ _
        have he : 3 * T / (n : ℝ) = 3 * (T / (n : ℝ)) := by ring
        linarith [hmin3, he]
      · have hR : min (1 : ℝ) (T / (n : ℝ)) = 1 := min_eq_left (le_of_not_ge hle)
        rw [hR]
        exact le_trans (min_le_left _ _) (by norm_num)
    have hfirst : min 1 ‖z‖ ≤ min 1 (3 * T / (n : ℝ)) := by
      exact min_le_min le_rfl hznorm
    exact le_trans hfirst hmn
  have hexp := norm_exp_sub_one_min_k7q2 z hzre
  calc (1 / Real.sqrt (n : ℝ)) * ‖Complex.exp z - 1‖
      ≤ (1 / Real.sqrt (n : ℝ)) * (3 * min 1 ‖z‖) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ (1 / Real.sqrt (n : ℝ)) * (3 * (3 * min 1 (T / (n : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [hminle]
    _ = 9 / Real.sqrt (n : ℝ) * min 1 (T / (n : ℝ)) := by ring



private theorem norm_aj_le_k7q2 {j n : ℕ} (hj1 : 1 ≤ j) (hj10 : j ≤ 10) (hn : 1 ≤ n) :
    ‖aj j n‖ ≤ 1 + Real.log (n : ℝ) := by
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  by_cases h1 : j = 1
  · unfold aj
    rw [if_pos h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlog0]
    linarith
  · unfold aj
    rw [if_neg h1, if_pos hj10, norm_one]
    linarith

private theorem norm_aj_step_k7q2 {j : ℕ} (hj10 : j ≤ 10) (n : ℕ) (hn : 1 ≤ n) :
    ‖aj j (n + 1) - aj j n‖ ≤ 1 / (n : ℝ) := by
  rcases eq_or_ne j 1 with rfl | hjne
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn10 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hlogdiff : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hn10 hn0)
      rw [Real.log_div hn10.ne' hn0.ne'] at h
      have he : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
        rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
        field_simp [hn0.ne']
        ring
      linarith
    have hlogdiff0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) := by
      apply sub_nonneg.mpr (Real.log_le_log hn0 ?_)
      push_cast
      linarith
    simp only [aj, if_true]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogdiff0]
    exact hlogdiff
  · have h1 : ¬ j = 1 := hjne
    have h10 : j ≤ 10 := hj10
    simp [aj, h1, h10]

private theorem norm_w_step_k7q2 (j0 : ℕ) (hj0 : 1 ≤ j0 ∧ j0 ≤ 10)
    (n : ℕ) (hn : 1 ≤ n) (c T x : ℝ) (hT : 1 ≤ T) (hc : |c| ≤ 2 * T)
    (hx : 1 ≤ x) (hnx : x ≤ (n : ℝ)) (hnx2 : (n : ℝ) + 1 ≤ 2 * x) :
    ‖aj j0 (n + 1) * (((n + 1 : ℕ) : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
      aj j0 n * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
    ≤ 9 * (1 + Real.log (2 * x)) / Real.sqrt x * min 1 (T / x) +
        1 / (x * Real.sqrt x) := by
  set m : ℕ := n + 1 with hmdef
  have hxpos : 0 < x := by linarith
  have hm1 : 1 ≤ m := by omega
  have hpow := norm_cpow_step_k7q2 n hn c T hT hc
  have hpow' : ‖((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)) -
      (n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
      ≤ 9 / Real.sqrt x * min 1 (T / x) := by
    refine le_trans hpow ?_
    have hsq : Real.sqrt (n : ℝ) ≥ Real.sqrt x := Real.sqrt_le_sqrt hnx
    have hdiv : T / (n : ℝ) ≤ T / x := by
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) hnx
    have hmin : min 1 (T / (n : ℝ)) ≤ min 1 (T / x) := min_le_min le_rfl hdiv
    have hpos : 0 ≤ min 1 (T / x) := le_min (by norm_num) (by positivity)
    calc 9 / Real.sqrt (n : ℝ) * min 1 (T / (n : ℝ))
        ≤ 9 / Real.sqrt x * min 1 (T / (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (le_min (by norm_num) (by positivity))
          apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) hsq
      _ ≤ 9 / Real.sqrt x * min 1 (T / x) :=
          mul_le_mul_of_nonneg_left hmin (by positivity)
  have hdecomp : aj j0 (n + 1) * ((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
      aj j0 n * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))
      = aj j0 (n + 1) * (((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))) +
        (aj j0 (n + 1) - aj j0 n) * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) := by
    ring
  rw [hdecomp]
  refine le_trans (norm_add_le _ _) ?_
  have haj1 : ‖aj j0 (n + 1)‖ ≤ 1 + Real.log ((n : ℝ) + 1) := by
    have h := norm_aj_le_k7q2 hj0.1 hj0.2 hm1
    rw [hmdef] at h
    simpa using h
  have hlogle : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * x) := by
    apply Real.log_le_log (by linarith)
    linarith
  have haj1' : ‖aj j0 (n + 1)‖ ≤ 1 + Real.log (2 * x) := by linarith
  have h1 : ‖aj j0 (n + 1) * (((m : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) -
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))‖
      ≤ (1 + Real.log (2 * x)) * (9 / Real.sqrt x * min 1 (T / x)) := by
    rw [norm_mul]
    have hnonneg : 0 ≤ 1 + Real.log (2 * x) := by
      have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
      linarith
    exact mul_le_mul haj1' hpow' (norm_nonneg _) hnonneg
  have h2 : ‖(aj j0 (n + 1) - aj j0 n) * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
      ≤ 1 / (x * Real.sqrt x) := by
    have hnstep := norm_aj_step_k7q2 hj0.2 n hn
    have hnorm : ‖(n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))‖ = 1 / Real.sqrt (n : ℝ) := by
      rw [Complex.norm_natCast_cpow_of_pos (show 0 < n by omega)]
      have hre : (-(1 / 2 + (c : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
        simp [Complex.mul_re, Complex.add_re]
      rw [hre, Real.rpow_neg (Nat.cast_nonneg n), Real.sqrt_eq_rpow]
      ring
    rw [norm_mul, hnorm]
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsqrtpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnpos
    have hnx_sqrt : Real.sqrt x ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hnx
    calc ‖aj j0 (n + 1) - aj j0 n‖ * (1 / Real.sqrt (n : ℝ))
        ≤ (1 / (n : ℝ)) * (1 / Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hnstep (by positivity)
      _ = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by field_simp [hnpos.ne']
      _ ≤ 1 / (x * Real.sqrt x) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul hnx hnx_sqrt (by positivity) (by positivity)
  have hsum := add_le_add h1 h2
  have heq : (1 + Real.log (2 * x)) * (9 / Real.sqrt x * min 1 (T / x)) +
      1 / (x * Real.sqrt x) =
      9 * (1 + Real.log (2 * x)) / Real.sqrt x * min 1 (T / x) + 1 / (x * Real.sqrt x) := by
    ring
  linarith [hsum, heq]



private theorem sum_Icc_char_weight_k7q2 {q : ℕ} [NeZero q] (hq : 1 < q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {lo hi : ℕ} (hlo : 1 ≤ lo) (hlohi : lo ≤ hi)
    (w : ℕ → ℂ) {B0 Bstep : ℝ} (hB0 : 0 ≤ B0) (hBstep : 0 ≤ Bstep)
    (hsup : ‖w hi‖ ≤ B0)
    (hstep : ∀ n, lo ≤ n → n < hi → ‖w (n + 1) - w n‖ ≤ Bstep) :
    ‖∑ n ∈ Finset.Icc lo hi, w n * χ (n : ZMod q)‖
      ≤ 2 * (2 * Real.sqrt q * (1 + Real.log q)) *
          (B0 + ((hi - lo : ℕ) : ℝ) * Bstep) := by
  classical
  set P : ℝ := 2 * Real.sqrt q * (1 + Real.log q) with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    have hlogq0 : 0 ≤ 1 + Real.log q := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have := Real.log_nonneg hq1
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg q)) hlogq0
  have hpart : ∀ x : ℕ, lo ≤ x →
      ‖∑ y ∈ Finset.Icc lo x, χ (y : ZMod q)‖ ≤ 2 * P := by
    intro x hx
    have h1 := norm_sum_Icc_all_char_le_k7q2 q hq χ hχ x
    have h0 := norm_sum_Icc_all_char_le_k7q2 q hq χ hχ (lo - 1)
    have hu : Finset.Icc 1 (lo - 1) ∪ Finset.Icc lo x = Finset.Icc 1 x := by
      ext y
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
    have hd : Disjoint (Finset.Icc 1 (lo - 1)) (Finset.Icc lo x) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_Icc] at hy1 hy2
      omega
    have hsplit := Finset.sum_union (f := fun y : ℕ => χ (y : ZMod q)) hd
    rw [hu] at hsplit
    have hcur : ∑ y ∈ Finset.Icc lo x, χ (y : ZMod q)
        = (∑ y ∈ Finset.Icc 1 x, χ (y : ZMod q)) -
          (∑ y ∈ Finset.Icc 1 (lo - 1), χ (y : ZMod q)) := by
      rw [eq_sub_iff_add_eq]
      simpa [add_comm] using hsplit.symm
    rw [hcur]
    refine le_trans (norm_sub_le _ _) ?_
    linarith [h1, h0]
  have hform := abel_Icc_k7q2 w (fun y => χ (y : ZMod q)) hlo (hi - lo)
  have hlo_eq : lo + (hi - lo) = hi := Nat.add_sub_of_le hlohi
  have hlast_eq : lo + (hi - lo) - 1 = hi - 1 := by omega
  rw [hlast_eq, hlo_eq] at hform
  rw [hform]
  have hSbound : ‖∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q)‖ ≤ 2 * P := by
    simpa using hpart hi hlohi
  have hb1 : ‖w hi * (∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q))‖ ≤ B0 * (2 * P) := by
    rw [norm_mul]
    exact mul_le_mul hsup hSbound (norm_nonneg _) hB0
  have hb2 : ‖∑ x ∈ Finset.Icc lo (hi - 1),
        (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
      ≤ (((hi - lo : ℕ) : ℝ) * Bstep) * (2 * P) := by
    have hcard : (Finset.Icc lo (hi - 1)).card = hi - lo := by
      rw [Nat.card_Icc]
      omega
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ x ∈ Finset.Icc lo (hi - 1),
        ‖(w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
          ≤ Bstep * (2 * P) := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [norm_mul]
      have hxle : lo ≤ x := hx.1
      have hxlt : x < hi := by omega
      have hs := hpart x hxle
      exact mul_le_mul (hstep x hxle hxlt) hs (norm_nonneg _) hBstep
    calc ∑ x ∈ Finset.Icc lo (hi - 1),
          ‖(w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
        ≤ ∑ x ∈ Finset.Icc lo (hi - 1), (Bstep * (2 * P)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc lo (hi - 1)).card : ℝ) * (Bstep * (2 * P)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((hi - lo : ℕ) : ℝ) * Bstep) * (2 * P) := by
          rw [hcard]; ring
  calc ‖w hi * (∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q)) -
        ∑ x ∈ Finset.Icc lo (hi - 1),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖
      ≤ ‖w hi * (∑ x ∈ Finset.Icc lo hi, χ (x : ZMod q))‖ +
        ‖∑ x ∈ Finset.Icc lo (hi - 1),
          (w (x + 1) - w x) * (∑ y ∈ Finset.Icc lo x, χ (y : ZMod q))‖ := norm_sub_le _ _
    _ ≤ B0 * (2 * P) + (((hi - lo : ℕ) : ℝ) * Bstep) * (2 * P) := add_le_add hb1 hb2
    _ = 2 * P * (B0 + ((hi - lo : ℕ) : ℝ) * Bstep) := by ring



private theorem mem_window_iff_k7q2 {x u T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (n : ℕ) :
    (n ∈ dyad x ∧
      u ∈ Set.Icc (-Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T))
                  (-Real.log (n : ℝ) / (2 * Real.pi)))
    ↔ max (Nat.floor x + 1) (Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T)))) ≤ n ∧
      n ≤ min (Nat.floor (2 * x)) (Nat.floor (Real.exp (-2 * Real.pi * u))) := by
  constructor
  · rintro ⟨hdy, hu⟩
    simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hdy
    obtain ⟨⟨hn1, hn2⟩, hnx⟩ := hdy
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hx0 : 0 ≤ x := by linarith
    have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    simp only [Set.mem_Icc] at hu
    obtain ⟨hu1, hu2⟩ := hu
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hTne : T ≠ 0 := by linarith
    have hTpos : (0 : ℝ) < T := by linarith
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have hlog_upper : Real.log (n : ℝ) ≤ -2 * Real.pi * u := by
      have hm := mul_le_mul_of_nonneg_right hu2 (le_of_lt hpi2)
      have he : (-Real.log (n : ℝ) / (2 * Real.pi)) * (2 * Real.pi) = -Real.log (n : ℝ) := by
        field_simp [hpi_ne]
      nlinarith [hm, he]
    have hlog_lower : -(2 * Real.pi * u + 1 / T) ≤ Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hu1 (le_of_lt hpi2)
      have he : (-Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T)) * (2 * Real.pi)
          = -Real.log (n : ℝ) - 1 / T := by
        have hden : (2 * Real.pi * T) ≠ 0 := by positivity
        field_simp [hpi_ne, hden]
      nlinarith [hm, he]
    have hlefloor : Nat.floor x < n := (Nat.floor_lt hx0).mpr hnx
    have hfloorx : Nat.floor x + 1 ≤ n := by omega
    have hexpule : (n : ℝ) ≤ Real.exp (-2 * Real.pi * u) :=
      (Real.log_le_iff_le_exp hnpos).mp hlog_upper
    have hfloorB : n ≤ Nat.floor (Real.exp (-2 * Real.pi * u)) := Nat.le_floor hexpule
    have hexplow : Real.exp (-(2 * Real.pi * u + 1 / T)) ≤ (n : ℝ) :=
      (Real.le_log_iff_exp_le hnpos).mp hlog_lower
    have hceilA : Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T))) ≤ n :=
      (Nat.ceil_le).mpr hexplow
    exact ⟨max_le hfloorx hceilA, le_min hn2 hfloorB⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : Nat.floor x + 1 ≤ n := le_trans (le_max_left _ _) hlo
    have h2 : Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T))) ≤ n :=
      le_trans (le_max_right _ _) hlo
    have h3 : n ≤ Nat.floor (2 * x) := le_trans hhi (min_le_left _ _)
    have h4 : n ≤ Nat.floor (Real.exp (-2 * Real.pi * u)) :=
      le_trans hhi (min_le_right _ _)
    have hn2 : 1 ≤ n := by
      have hfx : 1 ≤ Nat.floor x := by
        apply Nat.le_floor
        simpa using hx
      omega
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnx : x < (n : ℝ) := by
      have hx0 : 0 ≤ x := by linarith
      exact (Nat.floor_lt hx0).mp (by omega : Nat.floor x < n)
    have hdy : n ∈ dyad x := by
      simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hn2, h3⟩, hnx⟩
    have hA : Real.exp (-(2 * Real.pi * u + 1 / T)) ≤ (n : ℝ) := (Nat.ceil_le).mp h2
    have hB : (n : ℝ) ≤ Real.exp (-2 * Real.pi * u) :=
      (Nat.le_floor_iff (le_of_lt (Real.exp_pos _))).mp h4
    have hlog_upper : Real.log (n : ℝ) ≤ -2 * Real.pi * u :=
      (Real.log_le_iff_le_exp hnpos).mpr hB
    have hlog_lower : -(2 * Real.pi * u + 1 / T) ≤ Real.log (n : ℝ) :=
      (Real.le_log_iff_exp_le hnpos).mpr hA
    have hpi2 : 0 < 2 * Real.pi := by positivity
    have hTne : T ≠ 0 := by linarith
    have hTpos : (0 : ℝ) < T := by linarith
    have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
    have hu2 : u ≤ -Real.log (n : ℝ) / (2 * Real.pi) := by
      have hdiv : Real.log (n : ℝ) / (2 * Real.pi) ≤ -u := by
        rw [div_le_iff₀ hpi2]
        nlinarith [hlog_upper]
      have := neg_le_neg hdiv
      simpa [neg_div] using this
    have hu1 : -Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T) ≤ u := by
      have hneglog : -Real.log (n : ℝ) ≤ 2 * Real.pi * u + 1 / T := by linarith [hlog_lower]
      have hdiv : (-Real.log (n : ℝ) - 1 / T) / (2 * Real.pi) ≤ u := by
        rw [div_le_iff₀ hpi2]
        nlinarith [hneglog]
      have hsplit : (-Real.log (n : ℝ) - 1 / T) / (2 * Real.pi) =
          -Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T) := by
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        have hden : (2 * Real.pi * T) ≠ 0 := by positivity
        field_simp [hpi0, hden]
      rw [hsplit] at hdiv
      exact hdiv
    exact ⟨hdy, ⟨hu1, hu2⟩⟩

private theorem window_filter_eq_Icc_k7q2 {x u T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) :
    (dyad x).filter (fun n : ℕ =>
        u ∈ Set.Icc (-Real.log (n : ℝ) / (2 * Real.pi) - 1 / (2 * Real.pi * T))
                    (-Real.log (n : ℝ) / (2 * Real.pi))) =
      Finset.Icc
        (max (Nat.floor x + 1) (Nat.ceil (Real.exp (-(2 * Real.pi * u + 1 / T)))))
        (min (Nat.floor (2 * x)) (Nat.floor (Real.exp (-2 * Real.pi * u)))) := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc]
  exact mem_window_iff_k7q2 hx hT n



private theorem log_two_x_le_k7q2 {N : ℕ} {x : ℝ} (hN3 : (3 : ℝ) ≤ N)
    (hx1 : 1 ≤ x) (hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ)) :
    Real.log (2 * x) ≤ 15 * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ Real.log (N : ℝ) := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hle : Real.log (2 * x) ≤ Real.log (2 * ((2 : ℝ) ^ 19 * (N : ℝ))) := by
    apply Real.log_le_log (by positivity)
    linarith
  have hprod : 2 * ((2 : ℝ) ^ 19 * (N : ℝ)) = (2 : ℝ) ^ 20 * (N : ℝ) := by
    have h2 : (2 : ℝ) ^ 20 = 2 * (2 : ℝ) ^ 19 := by norm_num
    rw [h2]; ring
  rw [hprod, Real.log_mul (by positivity) hNpos.ne', Real.log_pow] at hle
  have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hcast : ((20 : ℕ) : ℝ) = 20 := by norm_num
  rw [hcast] at hle
  nlinarith [hle, hL1, hlog2]

private theorem window_single_le_k7q2 {N : ℕ} {q : ℕ} [NeZero q] (hq : 1 < q)
    {x : ℝ} (hx1 : 1 ≤ x) (hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ)) (hN3 : (3 : ℝ) ≤ N)
    (j0 : ℕ) (hj0 : 1 ≤ j0 ∧ j0 ≤ 10)
    (T : ℝ) (hT : 1 ≤ T) (c : ℝ) (hc : |c| ≤ 2 * T)
    (hlogq : 1 + Real.log q ≤ 2 * Real.log N) (u : ℝ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
        (fun n => aj j0 n * χ (n : ZMod q) *
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
        (fun n : ℕ => -Real.log (n : ℝ) / (2 * Real.pi))
        (1 / (2 * Real.pi * T)) u‖
      ≤ 3000 * Real.sqrt q * (1 + Real.log q) * Real.log N / Real.sqrt x := by
  classical
  set L : ℝ := Real.log N with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < N)]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  have hTpos : 0 < T := by linarith
  have hx0 : 0 < x := by linarith
  have hlog2x := log_two_x_le_k7q2 hN3 hx1 hxN
  have hlog2x' : Real.log (2 * x) ≤ 15 * L := by simpa [hLdef] using hlog2x
  have hlog2x16 : 1 + Real.log (2 * x) ≤ 16 * L := by linarith
  set freq : ℕ → ℝ := fun n => -Real.log (n : ℝ) / (2 * Real.pi) with hfreqdef
  set δ : ℝ := 1 / (2 * Real.pi * T) with hδdef
  set A : ℝ := Real.exp (-(2 * Real.pi * u + 1 / T)) with hAdef
  set B : ℝ := Real.exp (-2 * Real.pi * u) with hBdef
  set lo : ℕ := max (Nat.floor x + 1) (Nat.ceil A) with hldef
  set hi : ℕ := min (Nat.floor (2 * x)) (Nat.floor B) with hhidef
  have hfilter : (dyad x).filter (fun n : ℕ =>
        u ∈ Set.Icc (freq n - δ) (freq n)) = Finset.Icc lo hi := by
    have h := window_filter_eq_Icc_k7q2 (x := x) (u := u) (T := T) hx1 hT
    simpa [hfreqdef, hδdef, hAdef, hBdef, hldef, hhidef] using h
  have hP0 : 0 ≤ 2 * Real.sqrt q * (1 + Real.log q) := by
    have hlogq0 : 0 ≤ 1 + Real.log q := by
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
      have := Real.log_nonneg hq1
      linarith
    positivity
  set P : ℝ := 2 * Real.sqrt q * (1 + Real.log q) with hPdef
  -- pointwise bound for each nonprincipal character
  have hchi : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
          (fun n => aj j0 n * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
          (fun n : ℕ => -Real.log (n : ℝ) / (2 * Real.pi))
          (1 / (2 * Real.pi * T)) u‖
        ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
    intro χ hχ
    set w : ℕ → ℂ := fun n => aj j0 n * ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))
      with hwdef
    have hwin : LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
        (fun n => aj j0 n * χ (n : ZMod q) *
          ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
        freq δ u
        = ∑ n ∈ Finset.Icc lo hi, w n * χ (n : ZMod q) := by
      unfold LeanLab.BHP1997.Gallagher605.frequencyWindow
      have h1 : (∑ i ∈ dyad x,
          (Set.Icc (freq i - δ) (freq i)).indicator
            (fun _ => aj j0 i * χ (i : ZMod q) *
              ((i : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))) u)
          = ∑ i ∈ (dyad x).filter (fun n : ℕ => u ∈ Set.Icc (freq n - δ) (freq n)),
              aj j0 i * χ (i : ZMod q) *
                ((i : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hmem : u ∈ Set.Icc (freq i - δ) (freq i)
        · rw [Set.indicator_of_mem hmem, if_pos hmem]
        · rw [Set.indicator_of_notMem hmem, if_neg hmem]
      rw [h1, hfilter]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [hwdef]
      ring
    rw [hwin]
    by_cases hlohi : lo ≤ hi
    · have hdy_mem : ∀ n : ℕ, lo ≤ n → n ≤ hi → n ∈ dyad x ∧ x < (n : ℝ) ∧
          (n : ℝ) ≤ 2 * x := by
        intro n hln hnh
        have hlo_le : max (Nat.floor x + 1) (Nat.ceil A) ≤ n := by
          simpa [hldef] using hln
        have hhi_le : n ≤ min (Nat.floor (2 * x)) (Nat.floor B) := by
          simpa [hhidef] using hnh
        have h1n : Nat.floor x + 1 ≤ n := le_trans (le_max_left _ _) hlo_le
        have h2n : n ≤ Nat.floor (2 * x) := le_trans hhi_le (min_le_left _ _)
        have hxlt : x < (n : ℝ) := (Nat.floor_lt (by linarith : 0 ≤ x)).mp (by omega)
        have hnle : (n : ℝ) ≤ 2 * x :=
          le_trans (by exact_mod_cast h2n) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
        have hn1 : 1 ≤ n := by
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          omega
        have hdy : n ∈ dyad x := by
          simp only [dyad, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨hn1, h2n⟩, hxlt⟩
        exact ⟨hdy, hxlt, hnle⟩
      have hlength : ((hi - lo : ℕ) : ℝ) ≤ 4 * x / T := by
        have hAc : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
        have hloA : A ≤ (lo : ℝ) := by
          have : (Nat.ceil A : ℝ) ≤ (lo : ℝ) := by
            norm_cast
            exact le_max_right _ _
          linarith
        have hhiB : (hi : ℝ) ≤ B := by
          have h1 : hi ≤ Nat.floor B := by rw [hhidef]; exact min_le_right _ _
          exact le_trans (by exact_mod_cast h1) (Nat.floor_le (le_of_lt (Real.exp_pos _)))
        have hA2x : A ≤ 2 * x := by
          have hlo_hi : (lo : ℝ) ≤ hi := by exact_mod_cast hlohi
          have hhi2x : (hi : ℝ) ≤ 2 * x := by
            have h1 : hi ≤ Nat.floor (2 * x) := by
              rw [hhidef]; exact min_le_left _ _
            exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
          linarith
        have hBA : B - A = A * (Real.exp (1 / T) - 1) := by
          have hBeq : B = A * Real.exp (1 / T) := by
            rw [hAdef, hBdef, ← Real.exp_add]
            congr 1
            ring
          rw [hBeq]
          ring
        have hexp : Real.exp (1 / T) - 1 ≤ 2 / T := by
          have hy0 : 0 < 1 / T := by positivity
          have hyle : |1 / T| ≤ 1 := by
            rw [abs_of_pos hy0]
            rw [div_le_one (by linarith : 0 < T)]
            exact hT
          have h := Real.abs_exp_sub_one_le hyle
          have hone : 0 < Real.exp (1 / T) - 1 := by
            have := Real.one_lt_exp_iff.mpr hy0
            linarith
          rw [abs_of_pos hone] at h
          rw [abs_of_pos hy0] at h
          have he2 : 2 * (1 / T) = 2 / T := by ring
          linarith [h, he2]
        have hBAle : B - A ≤ 4 * x / T := by
          have hA0 : 0 ≤ A := by rw [hAdef]; positivity
          have hmul := mul_le_mul_of_nonneg_left hexp hA0
          have hAe : A * Real.exp (1 / T) - A = A * (Real.exp (1 / T) - 1) := by ring
          rw [hBA]
          calc A * (Real.exp (1 / T) - 1) ≤ A * (2 / T) := hmul
            _ ≤ (2 * x) * (2 / T) := by
                apply mul_le_mul_of_nonneg_right hA2x (by positivity)
            _ = 4 * x / T := by ring
        have hcastsub : ((hi - lo : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
          rw [Nat.cast_sub hlohi]
        rw [hcastsub]
        calc (hi : ℝ) - (lo : ℝ) ≤ B - A := by linarith
          _ ≤ 4 * x / T := hBAle
      have hsup_w : ‖w hi‖ ≤ 16 * L / Real.sqrt x := by
        have hhi_dy := hdy_mem hi hlohi le_rfl
        have hhi1 : 1 ≤ hi := by
          have hx0 : 0 ≤ x := by linarith
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          have hlo1 : Nat.floor x + 1 ≤ lo := by
            have : Nat.floor x + 1 ≤ max (Nat.floor x + 1) (Nat.ceil A) := le_max_left _ _
            simpa [hldef] using this
          omega
        have hhi_le2x : (hi : ℝ) ≤ 2 * x := hhi_dy.2.2
        have hlogn_le : Real.log (hi : ℝ) ≤ Real.log (2 * x) := by
          apply Real.log_le_log (by exact_mod_cast (by omega : 0 < hi)) hhi_le2x
        have haj_bound := norm_aj_le_k7q2 hj0.1 hj0.2 hhi1
        have hpow_norm : ‖((hi : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I)))‖
            = 1 / Real.sqrt (hi : ℝ) := by
          rw [Complex.norm_natCast_cpow_of_pos (by omega)]
          have hre : (-(1 / 2 + (c : ℂ) * Complex.I)).re = -(1 / 2 : ℝ) := by
            simp [Complex.mul_re, Complex.add_re]
          rw [hre, Real.rpow_neg (Nat.cast_nonneg hi), Real.sqrt_eq_rpow]
          ring
        rw [hwdef]
        simp only
        rw [norm_mul, hpow_norm]
        have hsqrt_hi : Real.sqrt x ≤ Real.sqrt (hi : ℝ) :=
          Real.sqrt_le_sqrt hhi_dy.2.1.le
        have h1 : ‖aj j0 hi‖ ≤ 16 * L := by
          linarith [haj_bound, hlogn_le, hlog2x']
        calc ‖aj j0 hi‖ * (1 / Real.sqrt (hi : ℝ))
            ≤ (16 * L) * (1 / Real.sqrt x) := by
              apply mul_le_mul h1 _ (by positivity) (by positivity)
              exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hx0) hsqrt_hi
          _ = 16 * L / Real.sqrt x := by ring
      have hstep_w : ∀ n : ℕ, lo ≤ n → n < hi →
          ‖w (n + 1) - w n‖ ≤
            9 * (16 * L) / Real.sqrt x * min 1 (T / x) + 1 / (x * Real.sqrt x) := by
        intro n hln hnh
        have hn_dy := hdy_mem n hln (le_of_lt hnh)
        have hn1_eq : 1 ≤ n := by
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          have hlo1 : Nat.floor x + 1 ≤ lo := by
            have : Nat.floor x + 1 ≤ max (Nat.floor x + 1) (Nat.ceil A) := le_max_left _ _
            simpa [hldef] using this
          omega
        have hn_x : x ≤ (n : ℝ) := le_of_lt hn_dy.2.1
        have hn2x : (n : ℝ) + 1 ≤ 2 * x := by
          have hn1_le_hi : n + 1 ≤ hi := by omega
          have hnh2 : n + 1 ≤ Nat.floor (2 * x) := by
            have hhi_le : hi ≤ Nat.floor (2 * x) := by
              have : min (Nat.floor (2 * x)) (Nat.floor B) ≤ Nat.floor (2 * x) := min_le_left _ _
              simpa [hhidef] using this
            omega
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [← hcast]
          exact le_trans (by exact_mod_cast hnh2) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
        have hstep := norm_w_step_k7q2 j0 hj0 n hn1_eq c T x hT hc hx1 hn_x hn2x
        have hmono : (1 + Real.log (2 * x)) * 9 / Real.sqrt x * min 1 (T / x)
            ≤ 9 * (16 * L) / Real.sqrt x * min 1 (T / x) := by
          have hmin0 : 0 ≤ min 1 (T / x) := le_min (by norm_num) (by positivity)
          have hA : 1 + Real.log (2 * x) ≤ 16 * L := hlog2x16
          have hcoef : (1 + Real.log (2 * x)) * 9 / Real.sqrt x
              ≤ 9 * (16 * L) / Real.sqrt x := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr hx0).le
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef hmin0
        have hrew : 9 * (1 + Real.log (2 * x)) / Real.sqrt x * min 1 (T / x) +
            1 / (x * Real.sqrt x) =
            (1 + Real.log (2 * x)) * 9 / Real.sqrt x * min 1 (T / x) +
            1 / (x * Real.sqrt x) := by ring
        rw [hwdef]
        simp only
        rw [hrew] at hstep
        exact le_trans hstep (add_le_add_left hmono (1 / (x * Real.sqrt x)))
      have habel := sum_Icc_char_weight_k7q2 hq χ hχ (lo := lo) (hi := hi)
        (by
          have hx0 : 0 ≤ x := by linarith
          have hfx : 1 ≤ Nat.floor x := by
            apply Nat.le_floor
            simpa using hx1
          have : Nat.floor x + 1 ≤ lo := by
            have := le_max_left (Nat.floor x + 1) (Nat.ceil A)
            simpa [hldef] using this
          omega)
        hlohi w (by positivity : 0 ≤ 16 * L / Real.sqrt x)
        (by positivity : 0 ≤ 9 * (16 * L) / Real.sqrt x * min 1 (T / x) + 1 / (x * Real.sqrt x))
        hsup_w hstep_w
      have hlenT : ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
          1 / (x * Real.sqrt x)) ≤
          576 * L / Real.sqrt x + 4 / Real.sqrt x := by
        have h1 : ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x))
            ≤ (4 * x / T) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x)) := by
          apply mul_le_mul_of_nonneg_right hlength
          have hmin0 : 0 ≤ min 1 (T / x) := le_min (by norm_num) (by positivity)
          exact mul_nonneg (by positivity) hmin0
        have h2 : ((hi - lo : ℕ) : ℝ) * (1 / (x * Real.sqrt x))
            ≤ (4 * x / T) * (1 / (x * Real.sqrt x)) := by
          apply mul_le_mul_of_nonneg_right hlength
          positivity
        have h3 : (4 * x / T) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x))
            = 576 * L / Real.sqrt x * ((x / T) * min 1 (T / x)) := by ring
        have h4 : (x / T) * min 1 (T / x) ≤ 1 := by
          by_cases hab : T / x ≤ 1
          · have hmin : min 1 (T / x) = T / x := min_eq_right hab
            rw [hmin]
            field_simp [hx0.ne', (by linarith : T ≠ 0)]
            norm_num
          · push_neg at hab
            have hmin : min 1 (T / x) = 1 := min_eq_left (le_of_lt hab)
            rw [hmin]
            have hxT : x ≤ T := by
              have hxT' : x < T := by
                have hxpos : 0 < x := hx0
                rwa [lt_div_iff₀ hxpos, one_mul] at hab
              linarith
            have : x / T ≤ 1 := by
              rw [div_le_one (by linarith : 0 < T)]
              exact hxT
            linarith
        have h5 : (4 * x / T) * (1 / (x * Real.sqrt x)) = 4 / (T * Real.sqrt x) := by
          field_simp [hx0.ne', (by linarith : T ≠ 0)]
        have h6 : 4 / (T * Real.sqrt x) ≤ 4 / Real.sqrt x := by
          have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
          apply div_le_div_of_nonneg_left (by norm_num) hs
          nlinarith
        calc ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
              1 / (x * Real.sqrt x))
            = ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x)) +
              ((hi - lo : ℕ) : ℝ) * (1 / (x * Real.sqrt x)) := by ring
          _ ≤ (4 * x / T) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x)) +
              (4 * x / T) * (1 / (x * Real.sqrt x)) := add_le_add h1 h2
          _ = 576 * L / Real.sqrt x * ((x / T) * min 1 (T / x)) +
              4 / (T * Real.sqrt x) := by rw [h3, h5]
          _ ≤ 576 * L / Real.sqrt x * 1 + 4 / Real.sqrt x := by
              have hbase : 0 ≤ 576 * L / Real.sqrt x := by positivity
              exact add_le_add (mul_le_mul_of_nonneg_left h4 hbase) h6
          _ ≤ 576 * L / Real.sqrt x + 4 / Real.sqrt x := by simp
      refine le_trans habel ?_
      have hinside : 16 * L / Real.sqrt x +
          ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
            1 / (x * Real.sqrt x)) ≤ 600 * L / Real.sqrt x := by
        have hstepA : 16 * L / Real.sqrt x +
            ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
              1 / (x * Real.sqrt x)) ≤
            16 * L / Real.sqrt x + (576 * L / Real.sqrt x + 4 / Real.sqrt x) := by
          linarith [hlenT]
        have hcomb : 16 * L / Real.sqrt x + (576 * L / Real.sqrt x + 4 / Real.sqrt x)
            = (16 * L + (576 * L + 4)) / Real.sqrt x := by
          field_simp [(Real.sqrt_pos.mpr hx0).ne']
        refine le_trans hstepA ?_
        rw [hcomb]
        apply div_le_div_of_nonneg_right _ (Real.sqrt_pos.mpr hx0).le
        linarith [hL1]
      have hfin := mul_le_mul_of_nonneg_left hinside (by positivity : 0 ≤ 2 * P)
      have heqP : 2 * P = 4 * Real.sqrt q * (1 + Real.log q) := by rw [hPdef]; ring
      calc 2 * (2 * Real.sqrt q * (1 + Real.log q)) *
            (16 * L / Real.sqrt x +
              ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
                1 / (x * Real.sqrt x)))
          = 2 * P * (16 * L / Real.sqrt x +
              ((hi - lo : ℕ) : ℝ) * (9 * (16 * L) / Real.sqrt x * min 1 (T / x) +
                1 / (x * Real.sqrt x))) := by rw [hPdef]
        _ ≤ 2 * P * (600 * L / Real.sqrt x) := hfin
        _ = 2400 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
            rw [hPdef]; ring
        _ ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
            have hfac : 0 ≤ Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
              have hlogq0 : 0 ≤ 1 + Real.log q := by
                have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
                have := Real.log_nonneg hq1; linarith
              positivity
            have hthis : 2400 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ≤
                3000 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) := by
              exact mul_le_mul_of_nonneg_right (by norm_num) hfac
            calc 2400 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x
                = 2400 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) := by ring
              _ ≤ 3000 * (Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) := hthis
              _ = 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by ring
    · have hempty : Finset.Icc lo hi = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hempty, Finset.sum_empty, norm_zero]
      have hpos : 0 ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
        have hlogq0 : 0 ≤ 1 + Real.log q := by
          have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
          have := Real.log_nonneg hq1; linarith
        positivity
      exact hpos
  exact hchi χ hχ


private theorem uIoc_integral_shift_k7q2 (f : ℝ → ℝ) (T2 : ℝ) :
    ∫ t in Set.uIoc T2 (2 * T2), f t =
      ∫ s in (-(|T2| / 2))..(|T2| / 2), f (3 * T2 / 2 + s) := by
  set T : ℝ := |T2| with hTdef
  have habs : 0 ≤ T := abs_nonneg T2
  have h1 : Set.uIoc T2 (2 * T2) = Set.Ioc (3 * T2 / 2 - T / 2) (3 * T2 / 2 + T / 2) := by
    rcases le_total 0 T2 with h | h
    · rw [Set.uIoc_of_le (by linarith : T2 ≤ 2 * T2), hTdef, abs_of_nonneg h]
      congr 1 <;> ring
    · rw [Set.uIoc_of_ge (by linarith : 2 * T2 ≤ T2), hTdef, abs_of_nonpos h]
      congr 1 <;> ring
  rw [h1, ← intervalIntegral.integral_of_le (by linarith : 3 * T2 / 2 - T / 2 ≤ 3 * T2 / 2 + T / 2)]
  rw [show (3 * T2 / 2 - T / 2 : ℝ) = 3 * T2 / 2 + (-(T / 2)) by ring]
  rw [show (3 * T2 / 2 + T / 2 : ℝ) = 3 * T2 / 2 + (T / 2) by ring]
  rw [← intervalIntegral.integral_comp_add_left (f := f) (a := -(T / 2)) (b := T / 2)
    (d := 3 * T2 / 2)]

set_option maxHeartbeats 800000 in
private theorem fj_window_moment_le_k7q2 {N : ℕ} {A lam c1 c2 c3 : ℝ} {q : ℕ} [NeZero q]
    {Nv : Fin 20 → ℝ} {T2 : ℝ} {j : Fin 20}
    (hN3 : (3 : ℝ) ≤ N) (hc1 : 0 ≤ c1)
    (hH : Hyp2 c1 c2 c3 N A lam q) (hC : Cond35 N Nv)
    (hq_gt1 : 1 < q) (hj : j.val < 10) (hx1 : 1 ≤ Nv j) (hT1 : 1 ≤ |T2|) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
        ∫ t in Set.uIoc T2 (2 * T2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
      ≤ (10 : ℝ) ^ 12 * (Real.log N) ^ 6 * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j := by
  classical
  set L : ℝ := Real.log N with hLdef
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hL0 : 0 < L := by linarith
  let x : ℝ := Nv j
  have hx0 : 0 < x := by linarith
  have hsqrtx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hxN : x ≤ (2 : ℝ) ^ 19 * (N : ℝ) := cond35_x_le_k7q2 hC
  have hx1' : 1 ≤ x := hx1
  have hTpos : 0 < |T2| := by linarith
  set T : ℝ := |T2| with hTdef
  have hT1' : 1 ≤ T := by rw [hTdef]; exact hT1
  set c : ℝ := 3 * T2 / 2 with hcdef
  have hc_bound : |c| ≤ 2 * T := by
    rw [hcdef, hTdef]
    rw [show 3 * T2 / 2 = (3 / 2 : ℝ) * T2 by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    nlinarith [abs_nonneg T2]
  have hqpos : 1 ≤ q := by
    have := NeZero.pos q
    omega
  -- q ≤ N, hence log q ≤ log N
  have hqN : (q : ℝ) ≤ (N : ℝ) := by
    obtain ⟨hA1, hA2, _, _, hqle, _⟩ := hH
    have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hA1
    have hA_le_N : A ≤ (N : ℝ) := by
      calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
        _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = N := Real.rpow_one _
    have hbase : 1 ≤ Real.log N := by rw [← hLdef]; exact hL1
    have hLneg : Real.log N ^ (-c1) ≤ 1 := by
      calc Real.log N ^ (-c1) ≤ Real.log N ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
        _ = 1 := Real.rpow_zero _
    have htau_le : A ^ 2 / (N : ℝ) * Real.log N ^ (-c1) ≤ (N : ℝ) := by
      have hA2N : A ^ 2 / (N : ℝ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ hNpos]
        have : A ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ hA0.le hA_le_N 2
        nlinarith
      have hfac0 : 0 ≤ A ^ 2 / (N : ℝ) := by positivity
      calc A ^ 2 / (N : ℝ) * Real.log N ^ (-c1)
          ≤ A ^ 2 / (N : ℝ) * 1 := by
            apply mul_le_mul_of_nonneg_left hLneg hfac0
        _ = A ^ 2 / (N : ℝ) := mul_one _
        _ ≤ (N : ℝ) := hA2N
    exact le_trans hqle htau_le
  have hlogq_le : Real.log q ≤ Real.log N := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < q))
    exact hqN
  have hlogq : 1 + Real.log q ≤ 2 * L := by
    rw [hLdef]; linarith [hlogq_le, hL1]
  have hlogqN : 1 + Real.log q ≤ 2 * Real.log N := by
    rw [← hLdef]; exact hlogq
  -- support interval for the frequency window
  set aa : ℝ := -Real.log (2 * x) / (2 * Real.pi) - 1 / (2 * Real.pi * T) with haadef
  set bb : ℝ := -Real.log x / (2 * Real.pi) with hbbdef
  set J : Set ℝ := Set.Icc aa bb with hJdef
  have hvolJ : MeasureTheory.volume.real J ≤ 1 := by
    rw [hJdef, Real.volume_real_Icc, max_le_iff]
    constructor
    · have hle : bb - aa = Real.log 2 / (2 * Real.pi) + 1 / (2 * Real.pi * T) := by
        rw [haadef, hbbdef]
        have hlogmul : Real.log (2 * x) = Real.log 2 + Real.log x :=
          Real.log_mul (by norm_num) hx0.ne'
        rw [hlogmul]
        have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
        have hT0 : 0 < T := by linarith
        have hden : (2 * Real.pi * T) ≠ 0 := by positivity
        field_simp [hpi_ne, hden]
        ring
      rw [hle]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
      have hT0 : 0 < T := by linarith
      have h1 : Real.log 2 / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have h2 : 1 / (2 * Real.pi * T) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · positivity
  -- the pointwise single-character window bound
  set freq : ℕ → ℝ := fun n => -Real.log (n : ℝ) / (2 * Real.pi) with hfreqdef
  set δ : ℝ := 1 / (2 * Real.pi * T) with hδdef
  have hδpos : 0 < δ := by rw [hδdef]; positivity
  have hpoint_win : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ,
      ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
          (fun n => aj (j.val + 1) n * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
          freq δ u‖
        ≤ 3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x := by
    intro χ hχ u
    have h := window_single_le_k7q2 hq_gt1 hx1' hxN hN3 (j.val + 1) ⟨by omega, by omega⟩
      T hT1' c hc_bound hlogqN u χ hχ
    simpa [hLdef, hfreqdef, hδdef] using h
  have hzero_out : ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 → ∀ u : ℝ, u ∉ J →
      LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x)
          (fun n => aj (j.val + 1) n * χ (n : ZMod q) *
            ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))))
          freq δ u = 0 := by
    intro χ hχ u hu
    unfold LeanLab.BHP1997.Gallagher605.frequencyWindow
    apply Finset.sum_eq_zero
    intro n hn
    have hnot : u ∉ Set.Icc (freq n - δ) (freq n) := by
      intro huI
      apply hu
      simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨hn1, hn2⟩, hnx⟩ := hn
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnle2x : (n : ℝ) ≤ 2 * x :=
        le_trans (by exact_mod_cast hn2) (Nat.floor_le (by linarith : 0 ≤ 2 * x))
      simp only [Set.mem_Icc] at huI
      simp only [hfreqdef, hδdef] at huI
      obtain ⟨hu1, hu2⟩ := huI
      have hpi2 : 0 < 2 * Real.pi := by positivity
      have hlogn_le : Real.log (n : ℝ) ≤ Real.log (2 * x) :=
        Real.log_le_log hnpos hnle2x
      have hlogx_le : Real.log x ≤ Real.log (n : ℝ) :=
        Real.log_le_log hx0 (le_of_lt hnx)
      have hfreq_ge : -Real.log (2 * x) / (2 * Real.pi) ≤ -Real.log (n : ℝ) / (2 * Real.pi) := by
        have := div_le_div_of_nonneg_right (neg_le_neg hlogn_le) (le_of_lt hpi2)
        simpa [neg_div] using this
      have hfreq_le : -Real.log (n : ℝ) / (2 * Real.pi) ≤ -Real.log x / (2 * Real.pi) := by
        have := div_le_div_of_nonneg_right (neg_le_neg hlogx_le) (le_of_lt hpi2)
        simpa [neg_div] using this
      simp only [hJdef, Set.mem_Icc, haadef, hbbdef, hδdef, hfreqdef] at hu ⊢
      constructor
      · have := hfreq_ge
        linarith [hu1]
      · have := hfreq_le
        linarith [hu2]
    rw [Set.indicator_of_notMem hnot]
  -- bound each character's time integral
  have hchar : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ∫ t in Set.uIoc T2 (2 * T2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ Real.pi ^ 4 * T ^ 2 *
            (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
    intro χ hχmem
    have hχ : χ ≠ 1 := (Finset.mem_filter.mp hχmem).2
    set aχ : ℕ → ℂ := fun n => aj (j.val + 1) n * χ (n : ZMod q) *
      ((n : ℂ) ^ (-(1 / 2 + (c : ℂ) * Complex.I))) with haχdef
    set gχ : ℝ → ℝ := fun u => ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x) aχ freq δ u‖ ^ 2
      with hgχdef
    -- pointwise bound and support of gχ
    have hg_bound : ∀ u : ℝ, gχ u ≤
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
      intro u
      have hb := hpoint_win χ hχ u
      have h0 := norm_nonneg (LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x) aχ freq δ u)
      have h1 := pow_le_pow_left₀ h0 hb 2
      simpa [hgχdef, haχdef] using h1
    have hg_zero : ∀ u : ℝ, u ∉ J → gχ u = 0 := by
      intro u hu
      have hz := hzero_out χ hχ u hu
      simp only [hgχdef, haχdef]
      rw [hz]
      norm_num
    -- integral over R equals integral over J and is bounded
    have hint_eq : ∫ u : ℝ, gχ u = ∫ u in J, gχ u :=
      (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun u hu => hg_zero u hu)).symm
    have hint_nonneg : 0 ≤ ∫ u in J, gχ u :=
      MeasureTheory.setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (fun u => by
        simp only [hgχdef]
        positivity))
    have hJmeas : MeasureTheory.volume J < ⊤ := by
      rw [hJdef, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    have hint_bound : ‖∫ u in J, gχ u‖ ≤
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 *
          MeasureTheory.volume.real J := by
      apply MeasureTheory.norm_setIntegral_le_of_norm_le_const hJmeas
      intro u huJ
      have hb := hg_bound u
      have hnn : 0 ≤ gχ u := by simp [hgχdef]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hb
    have hint_le : ∫ u : ℝ, gχ u ≤
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
      rw [hint_eq]
      have h1 : ∫ u in J, gχ u ≤
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 *
            MeasureTheory.volume.real J := by
        have := hint_bound
        rw [Real.norm_eq_abs, abs_of_nonneg hint_nonneg] at this
        exact this
      have hC0 : 0 ≤ (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
        positivity
      calc ∫ u in J, gχ u
          ≤ (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 *
              MeasureTheory.volume.real J := h1
        _ ≤ (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 * 1 := by
            apply mul_le_mul_of_nonneg_left hvolJ hC0
        _ = (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := mul_one _
    -- shift the time interval and compare with the frequency polynomial
    have htime_shift : ∫ t in Set.uIoc T2 (2 * T2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        = ∫ s in (-(T / 2))..(T / 2),
            ‖fj (j.val + 1) (Nv j) χ (1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      have h := uIoc_integral_shift_k7q2
        (fun t : ℝ => ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2) T2
      have hT2 : |T2| = T := hTdef.symm
      have hc3 : 3 * T2 / 2 = c := hcdef.symm
      simpa [hT2, hc3] using h
    have hpoly : ∀ s : ℝ,
        fj (j.val + 1) (Nv j) χ (1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I)
          = ∑ n ∈ dyad x, aχ n * LeanLab.PNTPort.LargeSieve.e (freq n * s) := by
      intro s
      unfold fj
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmem := Finset.mem_filter.mp hn
      have hnIcc := Finset.mem_Icc.mp hmem.1
      have hn1 : 1 ≤ n := hnIcc.1
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      rw [haχdef]
      simp only
      have hsplit : (-(1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I))
          = (-(1 / 2 + (c : ℂ) * Complex.I)) + (-(((s : ℝ) : ℂ) * Complex.I)) := by
        push_cast; ring
      rw [hsplit, Complex.cpow_add _ _ hn0]
      have he : ((n : ℂ) ^ (-(((s : ℝ) : ℂ) * Complex.I)))
          = LeanLab.PNTPort.LargeSieve.e (freq n * s) := by
        rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.natCast_log]
        unfold LeanLab.PNTPort.LargeSieve.e
        rw [hfreqdef]
        congr 1
        push_cast
        have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
        field_simp [hpi0]
      rw [he]
      ring
    have htime_poly : ∫ s in (-(T / 2))..(T / 2),
          ‖fj (j.val + 1) (Nv j) χ (1 / 2 + ((c + s : ℝ) : ℂ) * Complex.I)‖ ^ 2
        = ∫ s in (-(T / 2))..(T / 2),
            ‖∑ n ∈ dyad x, aχ n * LeanLab.PNTPort.LargeSieve.e (freq n * s)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [hpoly s]
    have hδT : δ * (T / 2) ≤ 1 / 2 := by
      rw [hδdef]
      have hTpos : 0 < T := by linarith
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hTpos.ne', hpi0]
      linarith [Real.pi_gt_three]
    have hgall := LeanLab.BHP1997.Gallagher605.gallagher_window_smoothing
      (dyad x) aχ freq hδpos (by linarith : 0 ≤ T / 2) hδT
    have hcoef : Real.pi ^ 2 / (4 * δ ^ 2) = Real.pi ^ 4 * T ^ 2 := by
      rw [hδdef]
      have hT0 : T ≠ 0 := by linarith
      have hpi0 : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
      field_simp [hpi0, hT0]
      ring
    rw [htime_shift, htime_poly]
    calc ∫ s in (-(T / 2))..(T / 2),
          ‖∑ n ∈ dyad x, aχ n * LeanLab.PNTPort.LargeSieve.e (freq n * s)‖ ^ 2
        ≤ Real.pi ^ 2 / (4 * δ ^ 2) * ∫ u : ℝ, ‖LeanLab.BHP1997.Gallagher605.frequencyWindow (dyad x) aχ freq δ u‖ ^ 2 := hgall
      _ = Real.pi ^ 4 * T ^ 2 * ∫ u : ℝ, gχ u := by
          rw [hcoef]
      _ ≤ Real.pi ^ 4 * T ^ 2 *
            (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2 := by
          apply mul_le_mul_of_nonneg_left hint_le
          positivity
  -- sum over the characters
  have hsum := Finset.sum_le_sum hchar
  have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) ≤ q := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card ≤
        Fintype.card (DirichletCharacter ℂ q) := by
      rw [← Finset.card_univ]; exact Finset.card_filter_le _ _
    have h2 : Fintype.card (DirichletCharacter ℂ q) = Nat.totient q := by
      simpa only [Nat.card_eq_fintype_card] using
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    have h3 : Nat.totient q ≤ q := Nat.totient_le q
    exact_mod_cast le_trans h1 (h2 ▸ h3)
  have hsum_const : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      Real.pi ^ 4 * T ^ 2 *
        (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2
      = (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) *
        (Real.pi ^ 4 * T ^ 2 *
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hsum ?_
  rw [hsum_const]
  have hstep1 : (((Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1)).card : ℝ) *
        (Real.pi ^ 4 * T ^ 2 *
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2)
      ≤ (q : ℝ) * (Real.pi ^ 4 * T ^ 2 *
          (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2) := by
    apply mul_le_mul_of_nonneg_right hcard
    positivity
  refine le_trans hstep1 ?_
  have hsqx : (3000 * Real.sqrt q * (1 + Real.log q) * L / Real.sqrt x) ^ 2
      = (3000 : ℝ) ^ 2 * (q : ℝ) * (1 + Real.log q) ^ 2 * L ^ 2 / x := by
    have hsq : (Real.sqrt q) ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    have hsx : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsq, hsx]
  have hlogq_sq : (1 + Real.log q) ^ 2 ≤ 4 * L ^ 2 := by
    have h0 : 0 ≤ 1 + Real.log q := by
      have hlogq0 : 0 ≤ Real.log q :=
        Real.log_nonneg (by exact_mod_cast (le_of_lt hq_gt1))
      linarith
    have hle := pow_le_pow_left₀ h0 hlogq 2
    have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
    rwa [h4] at hle
  have hLle6 : L ^ 4 ≤ L ^ 6 := by
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have hL4 : 0 ≤ L ^ 4 := pow_nonneg hL0.le 4
    calc L ^ 4 = L ^ 4 * 1 := by ring
      _ ≤ L ^ 4 * L ^ 2 := mul_le_mul_of_nonneg_left hL2 hL4
      _ = L ^ 6 := by ring
  have hconst : Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4 ≤ (10 : ℝ) ^ 12 := by
    have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
    have hpi4pow : Real.pi ^ 4 ≤ 256 := by
      calc Real.pi ^ 4 ≤ (4 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (le_of_lt Real.pi_pos) hpi4 4
        _ = 256 := by norm_num
    nlinarith [hpi4pow]
  rw [hsqx]
  calc (q : ℝ) * (Real.pi ^ 4 * T ^ 2 *
          ((3000 : ℝ) ^ 2 * (q : ℝ) * (1 + Real.log q) ^ 2 * L ^ 2 / x))
      = Real.pi ^ 4 * (3000 : ℝ) ^ 2 * ((1 + Real.log q) ^ 2) *
          (q : ℝ) ^ 2 * T ^ 2 * L ^ 2 / x := by ring
    _ ≤ Real.pi ^ 4 * (3000 : ℝ) ^ 2 * (4 * L ^ 2) *
          (q : ℝ) ^ 2 * T ^ 2 * L ^ 2 / x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hT2 : 0 ≤ T ^ 2 := sq_nonneg T
        have hq2 : 0 ≤ (q : ℝ) ^ 2 := sq_nonneg _
        have hbase : 0 ≤ Real.pi ^ 4 * (3000 : ℝ) ^ 2 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 2 := by
          positivity
        have hmul := mul_le_mul_of_nonneg_left hlogq_sq hbase
        nlinarith [hmul]
    _ = (Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4) * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 / x := by ring
    _ ≤ (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 / x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hbase : 0 ≤ (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 := by positivity
        calc (Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4) * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4
            = (Real.pi ^ 4 * (3000 : ℝ) ^ 2 * 4) * ((q : ℝ) ^ 2 * T ^ 2 * L ^ 4) := by ring
          _ ≤ (10 : ℝ) ^ 12 * ((q : ℝ) ^ 2 * T ^ 2 * L ^ 4) :=
                mul_le_mul_of_nonneg_right hconst hbase
          _ = (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 4 := by ring
    _ ≤ (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 * L ^ 6 / x := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hbase : 0 ≤ (10 : ℝ) ^ 12 * (q : ℝ) ^ 2 * T ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left hLle6 hbase
    _ = (10 : ℝ) ^ 12 * L ^ 6 * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j := by
        rw [hTdef]; ring


/-- LEAF: Proposition 1 for (3.12), page 269 last paragraph with page 266: for `j₀ ≤ 10` in the
paper's numbering, here `j.val < 10`, and `N_{j₀} ≥ N A⁻¹ L^{c₅}`, Perron's formula for `f_{j₀}`
with `c = 1/2 + L⁻¹`, the shift to the line `Re w = 0` with Lemma 7, Cauchy in `v` and the usual
second power moment `Σ_χ ∫_{T₂}^{2T₂} |L'(1/2+it, χ)|² dt ≪ q|T₂| L^c` in place of Lemma 2 give
`Σ_{χ≠χ₀} ∫_{T₂}^{2T₂} |f_{j₀}(1/2+it, χ)|² dt ≪ q|T₂| L^{c₈}` for `T₀ ≤ |T₂| ≤ 2T`. The power
`c₈` is fixed before `ε` and `c₅`; for (3.11) the paper has `L⁵`. Class HARD. -/
theorem f_j0_moment_312_leaf_S9 : ∃ c8 : ℝ, 0 ≤ c8 ∧ ∀ ε : ℝ, 0 < ε → ∃ c5m : ℝ, 0 < c5m ∧
    ∀ c5 ≥ c5m, ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∃ c2m : ℝ, ∀ c2 ≥ c2m, ∃ c3 : ℝ, 0 < c3 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (A lam : ℝ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (T2 : ℝ) (j : Fin 20),
      N₀ ≤ N → Hyp2 c1 c2 c3 N A lam q → Cond35 N Nv → T0cut N A lam ≤ |T2| →
      |T2| ≤ 2 * Tcut q N A lam ε → j.val < 10 → (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.uIoc T2 (2 * T2), ‖fj (j.val + 1) (Nv j) χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * Real.log N ^ c8 * q * |T2| := by
  -- Two complementary bounds for the single-block moment: the proved mean value LEAF
  -- `mv_FJ_312_leaf_S9` gives `K_B (q|T2| + Nv j) L^{c7}`, while the frequency-window
  -- argument `fj_window_moment_le_k7q2` gives `Cw L^6 q^2 |T2|^2 / Nv j`.  If
  -- `Nv j ≤ q|T2|` the first bound is `≤ 2 K_B L^{c7} q|T2|`; if `q|T2| < Nv j` the
  -- second is `≤ Cw L^6 q|T2|`.  The two cases cover all parameters.
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9
  refine ⟨max c7 6 + 1, by linarith [le_max_right c7 6], fun ε _ => ⟨1, one_pos, fun c5 hc5 =>
    ⟨0, fun c1 hc1 => ⟨0, fun c2 hc2 => ⟨1, one_pos,
      max (2 * max KB 0) ((10 : ℝ) ^ 12), max N0B 3, ?_⟩⟩⟩⟩⟩
  intro N A lam q _ Nv T2 j hN0 hH hC hT0 hT' hj hjN
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_max_left _ _) hN0
  set L := Real.log N with hLdef
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hH' := hH
  obtain ⟨hA1, hA2, _, _, _, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hNgeA : A ≤ (N : ℝ) := by
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9 hA hNpos.le) hT0
  have hT1 : (1 : ℝ) ≤ |T2| := by
    have h1 : (1 : ℝ) * A ≤ (N : ℝ) := by rw [one_mul]; exact hNgeA
    exact le_trans ((le_div_iff₀ hA).mpr h1) hTH
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    exact hNgeA
  have hLc5 : 1 ≤ L ^ c5 := Real.one_le_rpow hL (by linarith : 0 ≤ c5)
  have hx1 : 1 ≤ Nv j := by
    have hmul : 1 ≤ (N : ℝ) / A * L ^ c5 := one_le_mul_of_one_le_of_one_le hHge hLc5
    exact le_trans hmul hjN
  have hc1' : 0 ≤ c1 := hc1
  have hc8ge7 : c7 ≤ max c7 6 + 1 := by linarith [le_max_left c7 6]
  have hc8ge6 : (6 : ℝ) ≤ max c7 6 + 1 := by linarith [le_max_right c7 6]
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hTabs : 0 ≤ |T2| := abs_nonneg T2
  by_cases hq1 : q = 1
  · subst q
    have hempty : (Finset.univ : Finset (DirichletCharacter ℂ 1)).filter (· ≠ 1) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro χ _
      intro h
      exact h (Subsingleton.elim χ 1)
    have hK0 : 0 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) :=
      le_trans (by norm_num) (le_max_right _ _)
    have hLp : 0 ≤ L ^ (max c7 6 + 1) := Real.rpow_nonneg hL0.le _
    have hRHS : 0 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) *
        ((1 : ℕ) : ℝ) * |T2| := by
      have h1 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) := by norm_num
      exact mul_nonneg (mul_nonneg (mul_nonneg hK0 hLp) h1) hTabs
    rw [hempty, Finset.sum_empty]
    simpa using hRHS
  have hq_gt1 : 1 < q := by
    have := NeZero.pos q
    omega
  by_cases hcase : Nv j ≤ (q : ℝ) * |T2|
  · have hmv := hMV N q Nv {j} T2 hNB hC hT1
    simp only [Finset.prod_singleton] at hmv
    rw [← hLdef] at hmv
    refine le_trans hmv ?_
    have hLc7le : L ^ c7 ≤ L ^ (max c7 6 + 1) :=
      Real.rpow_le_rpow_of_exponent_le hL hc8ge7
    have hLc0 : 0 ≤ L ^ c7 := Real.rpow_nonneg hL0.le _
    have hsum0 : 0 ≤ (q : ℝ) * |T2| + Nv j := by positivity
    have hKBle : KB ≤ max KB 0 := le_max_left _ _
    have h1 : KB * ((q : ℝ) * |T2| + Nv j) * L ^ c7
        ≤ (max KB 0) * ((q : ℝ) * |T2| + Nv j) * L ^ c7 := by
      apply mul_le_mul_of_nonneg_right _ hLc0
      exact mul_le_mul_of_nonneg_right hKBle hsum0
    have h2 : (max KB 0) * ((q : ℝ) * |T2| + Nv j) * L ^ c7
        ≤ (max KB 0) * (2 * ((q : ℝ) * |T2|)) * L ^ c7 := by
      apply mul_le_mul_of_nonneg_right ?_ hLc0
      exact mul_le_mul_of_nonneg_left (by linarith [hcase]) (le_max_right KB 0)
    have h3 : (max KB 0) * (2 * ((q : ℝ) * |T2|)) * L ^ c7
        = (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ c7 := by ring
    have h4 : (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ c7
        ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
          L ^ (max c7 6 + 1) := by
      have hKle : 2 * max KB 0 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) := le_max_left _ _
      have hfac0 : 0 ≤ ((q : ℝ) * |T2|) := by positivity
      have hLc0' : 0 ≤ L ^ (max c7 6 + 1) := Real.rpow_nonneg hL0.le _
      have hstep1 : (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ c7
          ≤ (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1) := by
        apply mul_le_mul_of_nonneg_left hLc7le
        exact mul_nonneg (mul_nonneg (by norm_num) (le_max_right KB 0)) (by positivity)
      have hstep2 : (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)
          ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
            L ^ (max c7 6 + 1) := by
        have hnonneg : 0 ≤ (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1) := by positivity
        have hstep2a := mul_le_mul_of_nonneg_right hKle hnonneg
        calc (2 * max KB 0) * (((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)
            = (2 * max KB 0) * ((((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)) := by ring
          _ ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) *
              ((((q : ℝ) * |T2|)) * L ^ (max c7 6 + 1)) := hstep2a
          _ = max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
              L ^ (max c7 6 + 1) := by ring
      exact le_trans hstep1 hstep2
    calc KB * ((q : ℝ) * |T2| + Nv j) * L ^ c7
        ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) * (((q : ℝ) * |T2|)) *
            L ^ (max c7 6 + 1) := le_trans h1 (le_trans h2 (le_trans (le_of_eq h3) h4))
      _ = max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) * q * |T2| := by
          ring
  · push_neg at hcase
    have hwin := fj_window_moment_le_k7q2 hN3 hc1' hH hC hq_gt1 hj hx1 hT1
    rw [← hLdef] at hwin
    rw [← Real.rpow_natCast L 6] at hwin
    refine le_trans hwin ?_
    have hL6le8 : L ^ (6 : ℝ) ≤ L ^ (max c7 6 + 1) := by
      apply Real.rpow_le_rpow_of_exponent_le hL hc8ge6
    -- since q|T2| < Nv j, q²|T2|²/Nv j ≤ q|T2|
    have hratio : (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j ≤ (q : ℝ) * |T2| := by
      have hx0 : 0 < Nv j := by linarith
      rw [div_le_iff₀ hx0]
      have hqT : (q : ℝ) * |T2| ≤ Nv j := le_of_lt hcase
      have hnonneg : 0 ≤ (q : ℝ) * |T2| := by positivity
      have hsq : ((q : ℝ) * |T2|) ^ 2 ≤ ((q : ℝ) * |T2|) * Nv j := by
        nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hqT)]
      calc (q : ℝ) ^ 2 * |T2| ^ 2 = ((q : ℝ) * |T2|) ^ 2 := by ring
        _ ≤ ((q : ℝ) * |T2|) * Nv j := hsq
    have hstep : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j
        ≤ (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by
      have hC0 : 0 ≤ (10 : ℝ) ^ 12 * L ^ (6 : ℝ) := by positivity
      have h := mul_le_mul_of_nonneg_left hratio hC0
      have heq1 : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * ((q : ℝ) ^ 2 * |T2| ^ 2 / Nv j)
          = (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) ^ 2 * |T2| ^ 2 / Nv j := by ring
      have heq2 : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * ((q : ℝ) * |T2|)
          = (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) * |T2| := by ring
      rw [heq1, heq2] at h
      have h2 : (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) * |T2| ≤
          (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by
        have hC := mul_le_mul_of_nonneg_left hL6le8 (by norm_num : (0 : ℝ) ≤ (10 : ℝ) ^ 12)
        have hmul := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ (q : ℝ) * |T2|)
        calc (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * (q : ℝ) * |T2|
            = (10 : ℝ) ^ 12 * L ^ (6 : ℝ) * ((q : ℝ) * |T2|) := by ring
          _ ≤ (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * ((q : ℝ) * |T2|) := hmul
          _ = (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by ring
      exact le_trans h h2
    refine le_trans hstep ?_
    have hKle : (10 : ℝ) ^ 12 ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) := le_max_right _ _
    have hnonneg : 0 ≤ L ^ (max c7 6 + 1) * (q : ℝ) * |T2| := by positivity
    have hmul := mul_le_mul_of_nonneg_right hKle hnonneg
    have hrew : max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) *
        (q : ℝ) * |T2|
        = max (2 * max KB 0) ((10 : ℝ) ^ 12) * (L ^ (max c7 6 + 1) *
          (q : ℝ) * |T2|) := by ring
    calc (10 : ℝ) ^ 12 * L ^ (max c7 6 + 1) * (q : ℝ) * |T2|
        = (10 : ℝ) ^ 12 * (L ^ (max c7 6 + 1) * (q : ℝ) * |T2|) := by ring
      _ ≤ max (2 * max KB 0) ((10 : ℝ) ^ 12) *
            (L ^ (max c7 6 + 1) * (q : ℝ) * |T2|) := hmul
      _ = max (2 * max KB 0) ((10 : ℝ) ^ 12) * L ^ (max c7 6 + 1) *
            (q : ℝ) * |T2| := by ring

/-- PROVED, page 266: by (3.5), an `N_{j₀} ≥ N A⁻¹ L^{c₅}` has `j₀ ≤ 10`, since
`N_j ≤ N^{1/10}` for `j > 10` while `N A⁻¹ ≥ N^{1/3}` for `A ≤ N^{2/3}`. -/
theorem j0_le_ten_312_S9 {N : ℕ} {A c5 : ℝ} {Nv : Fin 20 → ℝ} {j : Fin 20} (hN : 1 < (N : ℝ))
    (hA : 0 < A) (hA2 : A ≤ (N : ℝ) ^ (2 / 3 : ℝ)) (hc5 : 1 ≤ Real.log N ^ c5)
    (hC : Cond35 N Nv) (hj : (N : ℝ) / A * Real.log N ^ c5 ≤ Nv j) : j.val < 10 := by
  by_contra h
  push_neg at h
  have h1 := hC.2.2.2 j h
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have h3 : (N : ℝ) ^ (1 / 3 : ℝ) ≤ N / A := by
    rw [le_div_iff₀ hA]
    calc (N : ℝ) ^ (1 / 3 : ℝ) * A ≤ (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hA2 (by positivity)
      _ = N := by rw [← Real.rpow_add (by linarith)]; norm_num
  have h4 : (N : ℝ) ^ (1 / 10 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hN (by norm_num)
  have h5 : (N : ℝ) / A ≤ (N : ℝ) / A * Real.log N ^ c5 :=
    le_mul_of_one_le_right (by positivity) hc5
  linarith

/-- PROVED, page 267 top, read for (3.12): with `a = qT`, `T ≥ N/A` and `M ≤ A L^{-c₅}`,
`a (a + M) ≤ 2 q N (T A / N)² L^{-E}` once `c₁, c₅ ≥ E`. -/
theorem prop1_312_arith_S9 {N : ℕ} {A q L E c1 c5 M T : ℝ} (hL : 1 ≤ L) (hA : 0 < A)
    (hN : 0 < (N : ℝ)) (hq0 : 0 < q) (hc1 : E ≤ c1) (hc5 : E ≤ c5)
    (hq2 : q ≤ A ^ 2 / N * L ^ (-c1)) (hT : N / A ≤ T) (hM : 0 ≤ M)
    (hMA : M ≤ A * L ^ (-c5)) :
    (q * T) * (q * T + M) ≤ 2 * (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e1 : L ^ (-c1) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have e5 : L ^ (-c5) ≤ L ^ (-E) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hR : (q * N) * (T * A / N) ^ 2 = q * T ^ 2 * A ^ 2 / N := by field_simp
  have hTA : (N : ℝ) ≤ T * A := by rw [div_le_iff₀ hA] at hT; linarith
  have hTA1 : 1 ≤ T * A / N := by rw [le_div_iff₀ hN]; linarith
  have t1 : (q * T) * (q * T) ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    rw [hR]
    have h := mul_le_mul_of_nonneg_right hq2 (by positivity : (0 : ℝ) ≤ q * T ^ 2)
    have h' : A ^ 2 / N * L ^ (-c1) * (q * T ^ 2) = q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := by
      ring
    rw [h'] at h
    calc (q * T) * (q * T) = q * (q * T ^ 2) := by ring
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-c1) := h
      _ ≤ q * T ^ 2 * A ^ 2 / N * L ^ (-E) := mul_le_mul_of_nonneg_left e1 (by positivity)
  have t2 : q * T * M ≤ (q * N) * (T * A / N) ^ 2 * L ^ (-E) := by
    rw [hR]
    calc q * T * M ≤ q * T * (A * L ^ (-c5)) := mul_le_mul_of_nonneg_left hMA (by positivity)
      _ ≤ q * T * A * L ^ (-E) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left e5 (by positivity)
      _ = q * T * A * 1 * L ^ (-E) := by ring
      _ ≤ q * T * A * (T * A / N) * L ^ (-E) := by gcongr
      _ = q * T ^ 2 * A ^ 2 / N * L ^ (-E) := by ring
  nlinarith

/-- PROVED from the LEAFs `f_j0_moment_312_leaf_S9`, `cauchy_312_leaf_S9` and
`mv_FJ_312_leaf_S9`: Proposition 1 for (3.12), `Prop1_312`. Constants:
`E = 2 (B + c₀) + c₈ + c₇`, `c₅ = max(c₅', E)`, `c₁ ≥ max(c₁', E)`, the rest from the `f_{j₀}`
LEAF, `K = (2 max(K₁, 0) max(K₆, 0))^{1/2}`. -/
theorem prop1_312_of_leaves_S9 : Prop1_312 := by
  intro B _ c0 _ ε hε
  obtain ⟨c7, hc7, KB, N0B, hMV⟩ := mv_FJ_312_leaf_S9
  obtain ⟨c8, hc8, hF⟩ := f_j0_moment_312_leaf_S9
  obtain ⟨c5m, hc5m, hF⟩ := hF ε hε
  set E : ℝ := 2 * (B + c0) + c8 + c7 with hEdef
  set c5 := max c5m E with hc5def
  have hc5pos : 0 < c5 := lt_of_lt_of_le hc5m (le_max_left _ _)
  obtain ⟨c1m', hF1⟩ := hF c5 (le_max_left _ _)
  refine ⟨c5, hc5pos, max c1m' E, fun c1 hc1 => ?_⟩
  obtain ⟨c2m', hF2⟩ := hF1 c1 (le_trans (le_max_left _ _) hc1)
  refine ⟨c2m', fun c2 hc2 => ?_⟩
  obtain ⟨c3, hc3, KC, N0C, hFC⟩ := hF2 c2 hc2
  refine ⟨c3, hc3, Real.sqrt (2 * max KC 0 * max KB 0), max (max N0B N0C) 3, ?_⟩
  intro N A lam q _ Nv T2 hN0 hH hC hT0 hT' hj
  obtain ⟨j, hj⟩ := hj
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right _ _) hN0
  have hNB : N0B ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN0
  have hNC : N0C ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN0
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hH' := hH
  obtain ⟨hA1, hA2, _, _, hq3, _⟩ := hH'
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hA1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hHge : 1 ≤ (N : ℝ) / A := by
    rw [le_div_iff₀ hA, one_mul]
    calc A ≤ (N : ℝ) ^ (2 / 3 : ℝ) := hA2
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = N := Real.rpow_one _
  have hTH : (N : ℝ) / A ≤ |T2| := le_trans (T0cut_ge_H_S9 hA hNpos.le) hT0
  have hT1 : 1 ≤ |T2| := le_trans hHge hTH
  have hLc5 : 1 ≤ L ^ c5 := Real.one_le_rpow hL hc5pos.le
  have hj10 : j.val < 10 := j0_le_ten_312_S9 (by linarith) hA hA2 hLc5 hC hj
  have hfC := hFC N A lam q Nv T2 j hNC hH hC hT0 hT' hj10 hj
  have hmv := hMV N q Nv {j}ᶜ T2 hNB hC hT1
  have hcs := cauchy_312_leaf_S9 Nv q {j} T2
  simp only [Finset.prod_singleton] at hcs
  set M := ∏ i ∈ ({j} : Finset (Fin 20))ᶜ, Nv i with hMdef
  have hM0 : 0 ≤ M := Finset.prod_nonneg (fun i _ => le_trans (by norm_num) (hC.1 i))
  have hMN : Nv j * M ≤ N := by
    have := Finset.prod_mul_prod_compl ({j} : Finset (Fin 20)) Nv
    rw [Finset.prod_singleton] at this
    rw [this]; exact hC.2.2.1
  have hMA : M ≤ A * L ^ (-c5) := by
    have hpos : 0 < (N : ℝ) / A * L ^ c5 := by positivity
    have h1 : (N : ℝ) / A * L ^ c5 * M ≤ N := le_trans (mul_le_mul_of_nonneg_right hj hM0) hMN
    rw [Real.rpow_neg hL0.le]
    rw [← le_div_iff₀' hpos] at h1
    calc M ≤ N / ((N : ℝ) / A * L ^ c5) := h1
      _ = A * (L ^ c5)⁻¹ := by field_simp
  have har := prop1_312_arith_S9 (N := N) (q := (q : ℝ)) (L := L) (E := E) (T := |T2|) hL hA
    hNpos hq0 (le_trans (le_max_right _ _) hc1) (le_max_right _ _) hq3 hTH hM0 hMA
  set KC' := max KC 0
  set KB' := max KB 0
  have hKC : 0 ≤ KC' := le_max_right _ _
  have hKB : 0 ≤ KB' := le_max_right _ _
  have hX : 0 ≤ (q : ℝ) * |T2| + M := by positivity
  have hL8 : 0 ≤ L ^ c8 := by positivity
  have hLc7 : 0 ≤ L ^ c7 := by positivity
  have hW : 0 ≤ |T2| * A / N := by positivity
  have b1 : KC * L ^ c8 * q * |T2| ≤ KC' * L ^ c8 * q * |T2| := by
    gcongr; exact le_max_left _ _
  have b2 : KB * ((q : ℝ) * |T2| + M) * L ^ c7 ≤ KB' * ((q : ℝ) * |T2| + M) * L ^ c7 := by
    gcongr; exact le_max_left _ _
  rw [show ∀ x : ℝ, Real.sqrt (2 * KC' * KB') * x * A * |T2| * L ^ (-B - c0)
      = Real.sqrt (2 * KC' * KB') * (x * A * |T2| * L ^ (-B - c0)) from fun x => by ring,
    eq312_rhs_S9 hNpos hq0.le]
  refine le_trans hcs ?_
  calc _ ≤ Real.sqrt (KC' * L ^ c8 * q * |T2|) *
        Real.sqrt (KB' * ((q : ℝ) * |T2| + M) * L ^ c7) := by
        gcongr
        · exact le_trans hfC b1
        · exact le_trans hmv b2
    _ = Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (((q : ℝ) * |T2|) * ((q : ℝ) * |T2| + M))) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1; ring
    _ ≤ Real.sqrt ((KC' * KB' * (L ^ c8 * L ^ c7)) *
          (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))) := by
        gcongr
    _ = Real.sqrt (2 * KC' * KB') *
          (((q : ℝ) * N) ^ (1 / 2 : ℝ) * (|T2| * A / N) * L ^ (-B - c0)) := by
        have hqN : (0 : ℝ) ≤ (q : ℝ) * N := by positivity
        have hpow : L ^ c8 * L ^ c7 * L ^ (-E) = (L ^ (-B - c0)) ^ 2 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_natCast,
            ← Real.rpow_mul hL0.le]
          congr 1; rw [hEdef]; push_cast; ring
        have : (KC' * KB' * (L ^ c8 * L ^ c7)) *
              (2 * ((q : ℝ) * N) * (|T2| * A / N) ^ 2 * L ^ (-E))
            = (2 * KC' * KB') * ((q : ℝ) * N) * ((|T2| * A / N) * L ^ (-B - c0)) ^ 2 := by
          rw [mul_pow, ← hpow]; ring
        rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow ((q : ℝ) * N)]
        ring

/-- The LEAF `prop1_312_leaf` of SPLIT_eq312_1122d.lean, wired through the split. -/
theorem prop1_312_split_S9 : Prop1_312 := prop1_312_of_leaves_S9

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.j0_le_ten_312_S9
#print axioms LeanLab.Zhan1991.prop1_312_arith_S9
#print axioms LeanLab.Zhan1991.prop1_312_of_leaves_S9

