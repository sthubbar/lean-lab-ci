import LeanLab.Routes.U1554LinnikGRH

/-!
# Split of `pintzRuzsa_C2_le` into five obligations

The sealed statement `pintzRuzsa_C2_le` claims `C2 ≤ 194 / 100`, where `C2` is the
rearrangement constant `∑' d, (k d : ℝ) / eps d` used for the powers-of-two sum in the
Linnik-Goldbach scheme. This module splits that single inequality into five smaller
obligations, each one an identity or a single estimate, and proves the statement from
them without using the target theorem.

The argument is the standard graded one for this constant: regroup the series by the
order of `2` modulo `d`, evaluate the finite initial segment exactly, and bound the
regrouped terms grade by grade. The first obligation is the regrouping itself. The
second identifies the regrouped summands on `e ≤ 24` with the Möbius formula values
already computed in the constant file. The third bounds the grades below `24`, the
fourth the grades from `25` to `48`, and the fifth the grades past `48`. The assembly
splits the regrouped series twice at `24` and adds the pieces; the two constant
comparisons are exact rational arithmetic.
-/

namespace LeanLab.Routes.U1554LinnikGRH

open Filter Real LeanLab.Linnik
open LeanLab.HeathBrownPuchta.Assembly (C9 small_of_rpow)
open LeanLab.HeathBrownPuchta.Decomp1530a (F)
open LeanLab.HeathBrownPuchta.Decomp1530c (Fzero Emodel Emodel_anti F_eq_Fzero)
open LeanLab.HeathBrownPuchta.Lemma8Const

/-- LEAF. Step 1 of the argument: regroup the series defining `C2` by the order of
`2` modulo `d`. Every `d ≥ 1` lands in exactly one grade `e = eps d`, and all terms
are nonnegative, so the rearrangement is legitimate. This is the identity that lets
the bound be proved grade by grade instead of on the original `d`-series. -/
theorem pintzRuzsa_split_grouping :
    LeanLab.HeathBrownPuchta.Lemma8Const.C2 =
      ∑' e : ℕ, LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) := by
  exact LeanLab.HeathBrownPuchta.C2Inputs.grouping

/-- LEAF. Step 2 of the argument: on the finite initial segment `e ≤ 24` the graded
multiplicity `kappaTrue e` agrees with the Möbius formula value `kappa e`, namely
`kappa e = ∑_{d ∣ e} μ(e/d) h(2^d − 1)`. This is what turns the finite part of the
regrouped series into an exactly checkable rational number. -/
theorem pintzRuzsa_split_kappa_mobius_24 :
    ∀ e, 1 ≤ e → e ≤ 24 →
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue e =
        (LeanLab.HeathBrownPuchta.Lemma8Const.kappa e : ℝ) := by
  intro e h1 _
  exact LeanLab.HeathBrownPuchta.C2Inputs.kappaTrue_eq_kappa e h1

/-- LEAF. Step 3 of the argument: the finite head of the regrouped series, the terms
of grade below `24`, is at most `18967 / 10000`. The exact value is
`1.8966358…`, obtained from the values `kappa 1 … kappa 24` through the previous
step. -/
theorem pintzRuzsa_split_head_le :
    ∑ e ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1)
      ≤ 18967 / 10000 := by
  have hrw : ∀ e ∈ Finset.range 24,
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) =
        (LeanLab.HeathBrownPuchta.Lemma8Const.kappa (e + 1) : ℝ) / ((e : ℝ) + 1) := by
    intro e he
    rw [LeanLab.HeathBrownPuchta.C2Inputs.kappaTrue_eq_kappa (e + 1) (by simp at he; omega)]
  rw [Finset.sum_congr rfl hrw]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  simp only [Nat.reduceAdd, LeanLab.HeathBrownPuchta.Lemma8Const.kappa1,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa2,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa3,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa4,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa5,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa6,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa7,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa8,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa9,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa10,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa11,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa12,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa13,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa14,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa15,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa16,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa17,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa18,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa19,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa20,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa21,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa22,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa23,
    LeanLab.HeathBrownPuchta.Lemma8Const.kappa24]
  norm_num

/-- LEAF. Step 4 of the argument: the middle block of the regrouped series, the terms
of grade from `25` to `48`, is at most `1 / 50`. The exact value is `0.0195022…`. -/
private theorem h_mul_of_coprime_p4xz9 {a b : ℕ} (hc : Nat.Coprime a b) :
    h (a * b) = h a * h b := by
  unfold h
  have hdisj : Disjoint (a.primeFactors.filter (fun x => x ≠ 2))
      (b.primeFactors.filter (fun x => x ≠ 2)) :=
    (Nat.Coprime.disjoint_primeFactors hc).mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
  rw [Nat.Coprime.primeFactors_mul hc, Finset.filter_union, Finset.prod_union hdisj]

private theorem h_prime_value_p4xz9 {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) :
    h p = ((p : ℚ) - 1) / ((p : ℚ) - 2) := by
  unfold h
  rw [hp.primeFactors]
  have hf : ({p} : Finset ℕ).filter (fun x => x ≠ 2) = {p} := by
    apply Finset.filter_true_of_mem
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst x
    exact hp2
  rw [hf, Finset.prod_singleton]

private theorem h_eq_prod_one_add_p4xz9 (n : ℕ) (hodd : Odd n) :
    h n = ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) - 2)) := by
  unfold h
  have hfilt : n.primeFactors.filter (fun p => p ≠ 2) = n.primeFactors := by
    apply Finset.filter_true_of_mem
    intro p hp h2
    have hdvd : 2 ∣ n := by
      rw [← h2]
      exact Nat.dvd_of_mem_primeFactors hp
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)
  rw [hfilt]
  apply Finset.prod_congr rfl
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h
    have hdvd : 2 ∣ n := by
      rw [← h]
      exact Nat.dvd_of_mem_primeFactors hp
    exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have h3q : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have hne : (p : ℚ) - 2 ≠ 0 := by linarith
  field_simp
  ring

private theorem h_le_pow_of_pf_ge_p4xz9 (n B r : ℕ) (hodd : Odd n) (hB : 3 ≤ B)
    (hge : ∀ p ∈ n.primeFactors, B ≤ p)
    (hr : n.primeFactors.card ≤ r) :
    h n ≤ (1 + 1 / ((B : ℚ) - 2)) ^ r := by
  rw [h_eq_prod_one_add_p4xz9 n hodd]
  have hB3q : (3 : ℚ) ≤ B := by exact_mod_cast hB
  have hBne : (B : ℚ) - 2 ≠ 0 := by linarith
  have hBpos : (0 : ℚ) < (B : ℚ) - 2 := by linarith
  have hbase : 1 ≤ 1 + 1 / ((B : ℚ) - 2) := by
    have : 0 ≤ 1 / ((B : ℚ) - 2) := div_nonneg zero_le_one hBpos.le
    linarith
  calc ∏ p ∈ n.primeFactors, (1 + 1 / ((p : ℚ) - 2))
      ≤ ∏ _p ∈ n.primeFactors, (1 + 1 / ((B : ℚ) - 2)) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          have hBp : (B : ℚ) ≤ p := by exact_mod_cast hge p hp
          have hp3 : (3 : ℚ) ≤ p := by linarith
          have hpos : (0 : ℚ) < (p : ℚ) - 2 := by linarith
          have := div_nonneg zero_le_one hpos.le
          linarith
        · intro p hp
          have hBp : (B : ℚ) ≤ p := by exact_mod_cast hge p hp
          have hp3 : (3 : ℚ) ≤ p := by linarith
          have hpos : (0 : ℚ) < (p : ℚ) - 2 := by linarith
          have hBpos' : (0 : ℚ) < (B : ℚ) - 2 := by linarith
          have hinv : 1 / ((p : ℚ) - 2) ≤ 1 / ((B : ℚ) - 2) :=
            one_div_le_one_div_of_le hBpos' (by linarith)
          linarith
    _ = (1 + 1 / ((B : ℚ) - 2)) ^ n.primeFactors.card := by
        rw [Finset.prod_const]
    _ ≤ (1 + 1 / ((B : ℚ) - 2)) ^ r :=
        pow_le_pow_right₀ hbase hr

private theorem card_pf_le_of_ge_p4xz9 (n B r : ℕ) (hn : n ≠ 0) (hB : 1 ≤ B)
    (hge : ∀ p ∈ n.primeFactors, B ≤ p) (hpow : n < B ^ (r + 1)) :
    n.primeFactors.card ≤ r := by
  by_contra h
  have hcard : r + 1 ≤ n.primeFactors.card := by omega
  have hprod_ge : B ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    calc B ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, B := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ n.primeFactors, p :=
          Finset.prod_le_prod (fun p hp => hge p hp)
  have hprod_le : ∏ p ∈ n.primeFactors, p ≤ n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
  have hmono : B ^ (r + 1) ≤ B ^ n.primeFactors.card :=
    Nat.pow_le_pow_right (by omega) hcard
  omega

private theorem p_ge_311_of_mem_pf_31_p4xz9 (p : ℕ)
    (hp : p ∈ (2147483647).primeFactors) : 311 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 2147483647 := (Nat.mem_primeFactors.mp hp).2.1
  have hdvd2 : p ∣ 2 ^ 31 - 1 := by
    have hpow : (2 : ℕ) ^ 31 - 1 = 2147483647 := by norm_num
    rwa [hpow]
  have heps_dvd : LeanLab.HeathBrownPuchta.Lemma8Const.eps p ∣ 31 :=
    (LeanLab.HeathBrownPuchta.C2Inputs.dvd_iff_eps_dvd p 31).mp hdvd2
  have hp2 : p ≠ 2 := by
    intro h; subst p; norm_num at hdvd
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have heps_ne1 : LeanLab.HeathBrownPuchta.Lemma8Const.eps p ≠ 1 := by
    intro h1
    have hd1 : p ∣ 2 ^ 1 - 1 :=
      (LeanLab.HeathBrownPuchta.C2Inputs.dvd_iff_eps_dvd p 1).mpr (by rw [h1])
    norm_num at hd1
    exact hpr.ne_one hd1
  have heps_eq : LeanLab.HeathBrownPuchta.Lemma8Const.eps p = 31 := by
    have h31p : Nat.Prime 31 := by norm_num
    have hcases := (Nat.dvd_prime h31p).mp heps_dvd
    rcases hcases with h | h
    · exact absurd h heps_ne1
    · exact h
  haveI : Fact p.Prime := ⟨hpr⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    omega
  have hord : orderOf (2 : ZMod p) = 31 := heps_eq
  have h31dvd : 31 ∣ p - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one h2ne
  have hodd : Odd p := hpr.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  have h2dvd : 2 ∣ p - 1 := ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 31 := by norm_num
  have hmul : 2 * 31 ∣ p - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd h31dvd
  have hmul62 : 62 ∣ p - 1 := by simpa using hmul
  obtain ⟨m, hm⟩ := hmul62
  rcases Nat.lt_or_ge p 311 with hlt | hge
  · exfalso
    have hmle : m ≤ 4 := by omega
    have hp_eq : p = 62 * m + 1 := by omega
    interval_cases m
    all_goals norm_num [hp_eq] at hpr
  · exact hge

private theorem p_ge_500_of_mem_pf_37_p4xz9 (p : ℕ)
    (hp : p ∈ (616318177).primeFactors) : 500 ≤ p := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ 616318177 := (Nat.mem_primeFactors.mp hp).2.1
  have hdvd2 : p ∣ 2 ^ 37 - 1 := by
    have hprod : (2 : ℕ) ^ 37 - 1 = 223 * 616318177 := by norm_num
    rw [hprod]
    exact dvd_mul_of_dvd_right hdvd 223
  have heps_dvd : LeanLab.HeathBrownPuchta.Lemma8Const.eps p ∣ 37 :=
    (LeanLab.HeathBrownPuchta.C2Inputs.dvd_iff_eps_dvd p 37).mp hdvd2
  have hp2 : p ≠ 2 := by
    intro h; subst p; norm_num at hdvd
  have hp3 : 3 ≤ p := by have := hpr.two_le; omega
  have heps_ne1 : LeanLab.HeathBrownPuchta.Lemma8Const.eps p ≠ 1 := by
    intro h1
    have hd1 : p ∣ 2 ^ 1 - 1 :=
      (LeanLab.HeathBrownPuchta.C2Inputs.dvd_iff_eps_dvd p 1).mpr (by rw [h1])
    norm_num at hd1
    exact hpr.ne_one hd1
  have heps_eq : LeanLab.HeathBrownPuchta.Lemma8Const.eps p = 37 := by
    have h37p : Nat.Prime 37 := by norm_num
    have hcases := (Nat.dvd_prime h37p).mp heps_dvd
    rcases hcases with h | h
    · exact absurd h heps_ne1
    · exact h
  haveI : Fact p.Prime := ⟨hpr⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd2
    omega
  have hord : orderOf (2 : ZMod p) = 37 := heps_eq
  have h37dvd : 37 ∣ p - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one h2ne
  have hodd : Odd p := hpr.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  have h2dvd : 2 ∣ p - 1 := ⟨t, by omega⟩
  have hcop : Nat.Coprime 2 37 := by norm_num
  have hmul : 2 * 37 ∣ p - 1 := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2dvd h37dvd
  have hmul74 : 74 ∣ p - 1 := by simpa using hmul
  obtain ⟨m, hm⟩ := hmul74
  rcases Nat.lt_or_ge p 500 with hlt | hge
  · exfalso
    have hmle : m ≤ 6 := by omega
    have hp_eq : p = 74 * m + 1 := by omega
    interval_cases m
    all_goals first | (norm_num [hp_eq] at hpr; done) | (norm_num [hp_eq] at hdvd; done)
  · exact hge

private theorem kappa31_bound_p4xz9 :
    kappa 31 ≤ (310 / 309 : ℚ) ^ 3 - 1 := by
  have hk : kappa 31 = h (2 ^ 31 - 1) - 1 := by
    rw [kappa]
    simp only [Nat.divisors_ofNat]
    have hmu : (ArithmeticFunction.moebius 31 : ℚ) = -1 := by
      have := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 31)
      exact_mod_cast this
    simp [Finset.sum_insert, hmu, h1]
    ring
  rw [hk]
  have hpow : (2 : ℕ) ^ 31 - 1 = 2147483647 := by norm_num
  rw [hpow]
  have hbound : h 2147483647 ≤ (1 + 1 / ((311 : ℚ) - 2)) ^ 3 := by
    apply h_le_pow_of_pf_ge_p4xz9 2147483647 311 3 (by norm_num) (by norm_num)
    · intro p hp; exact p_ge_311_of_mem_pf_31_p4xz9 p hp
    · apply card_pf_le_of_ge_p4xz9 2147483647 311 3 (by norm_num) (by norm_num)
      · intro p hp; exact p_ge_311_of_mem_pf_31_p4xz9 p hp
      · norm_num
  norm_num at hbound ⊢
  linarith

private theorem kappa37_bound_p4xz9 :
    kappa 37 ≤ (222 / 221 : ℚ) * (499 / 498 : ℚ) ^ 3 - 1 := by
  have hk : kappa 37 = h (2 ^ 37 - 1) - 1 := by
    rw [kappa]
    simp only [Nat.divisors_ofNat]
    have hmu : (ArithmeticFunction.moebius 37 : ℚ) = -1 := by
      have := ArithmeticFunction.moebius_apply_prime (by norm_num : Nat.Prime 37)
      exact_mod_cast this
    simp [Finset.sum_insert, hmu, h1]
    ring
  rw [hk]
  have hprod : (2 : ℕ) ^ 37 - 1 = 223 * 616318177 := by norm_num
  rw [hprod]
  have hcop : Nat.Coprime 223 616318177 := by
    rw [Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 223)]
    norm_num
  have hmul : h (223 * 616318177) = h 223 * h 616318177 :=
    h_mul_of_coprime_p4xz9 hcop
  have h223 : h 223 = (222 : ℚ) / 221 := by
    rw [h_prime_value_p4xz9 (by norm_num : Nat.Prime 223) (by norm_num)]
    norm_num
  have hcof : h 616318177 ≤ (499 / 498 : ℚ) ^ 3 := by
    have hb := h_le_pow_of_pf_ge_p4xz9 616318177 500 3 (by norm_num) (by norm_num)
      (fun p hp => p_ge_500_of_mem_pf_37_p4xz9 p hp)
      (card_pf_le_of_ge_p4xz9 616318177 500 3 (by norm_num) (by norm_num)
        (fun p hp => p_ge_500_of_mem_pf_37_p4xz9 p hp) (by norm_num))
    norm_num at hb ⊢
    exact hb
  rw [hmul, h223]
  norm_num at hcof ⊢
  nlinarith [hcof, (show (0:ℚ) ≤ 222/221 by norm_num)]
private theorem h25_p4xz9 : h 33554431 = 32400000 / 31250429 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h26_p4xz9 : h 67108863 = 44717400 / 22347781 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h27_p4xz9 : h 134217727 = 113467392 / 93242525 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h28_p4xz9 : h 268435455 = 4917248 / 1706625 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h29_p4xz9 : h 536870911 = 59314048 / 58976533 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h30_p4xz9 : h 1073741823 = 3960000 / 1421609 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h32_p4xz9 : h 4294967295 = 2147483648 / 752014125 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h33_p4xz9 : h 8589934591 = 773726272 / 608469155 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h34_p4xz9 : h 17179869183 = 3817632200 / 1908757847 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h35_p4xz9 : h 34359738367 = 28910784 / 27328991 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h36_p4xz9 : h 68719476735 = 967458816 / 248611825 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h38_p4xz9 : h 274877906943 = 183250539864 / 91624570885 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h39_p4xz9 : h 549755813887 = 13291252416 / 10932617993 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h40_p4xz9 : h 1099511627775 = 2105344000 / 627830541 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h41_p4xz9 : h 2199023255551 = 2198858730832 / 2198694206115 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h42_p4xz9 : h 4398046511103 = 115605729792 / 46501559375 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h43_p4xz9 : h 8796093022207 = 974975259320 / 972607318397 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h44_p4xz9 : h 17592186044415 = 327193788416 / 115273234335 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h45_p4xz9 : h 35184372088831 = 154314720000 / 121566854123 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h46_p4xz9 : h 70368744177663 = 9182816846464 / 4491568424511 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h47_p4xz9 : h 140737488355327 = 46882147763200 / 46851808255551 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem h48_p4xz9 : h 281474976710655 = 270582939648 / 71223882125 := by
  simp [h, Nat.primeFactors, Nat.primeFactorsList_ofNat, Finset.filter_insert, Finset.filter_singleton, Nat.reducePow] <;> norm_num

private theorem mu25_p4xz9 : (ArithmeticFunction.moebius 25 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 5 ⟨1, by norm_num⟩; norm_num at this

private theorem mu26_p4xz9 : (ArithmeticFunction.moebius 26 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu27_p4xz9 : (ArithmeticFunction.moebius 27 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 3 ⟨3, by norm_num⟩; norm_num at this

private theorem mu28_p4xz9 : (ArithmeticFunction.moebius 28 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 2 ⟨7, by norm_num⟩; norm_num at this

private theorem mu29_p4xz9 : (ArithmeticFunction.moebius 29 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu30_p4xz9 : (ArithmeticFunction.moebius 30 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu31_p4xz9 : (ArithmeticFunction.moebius 31 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu32_p4xz9 : (ArithmeticFunction.moebius 32 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 2 ⟨8, by norm_num⟩; norm_num at this

private theorem mu33_p4xz9 : (ArithmeticFunction.moebius 33 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu34_p4xz9 : (ArithmeticFunction.moebius 34 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu35_p4xz9 : (ArithmeticFunction.moebius 35 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu36_p4xz9 : (ArithmeticFunction.moebius 36 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 2 ⟨9, by norm_num⟩; norm_num at this

private theorem mu37_p4xz9 : (ArithmeticFunction.moebius 37 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu38_p4xz9 : (ArithmeticFunction.moebius 38 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu39_p4xz9 : (ArithmeticFunction.moebius 39 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu40_p4xz9 : (ArithmeticFunction.moebius 40 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 2 ⟨10, by norm_num⟩; norm_num at this

private theorem mu41_p4xz9 : (ArithmeticFunction.moebius 41 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu42_p4xz9 : (ArithmeticFunction.moebius 42 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu43_p4xz9 : (ArithmeticFunction.moebius 43 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu44_p4xz9 : (ArithmeticFunction.moebius 44 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 2 ⟨11, by norm_num⟩; norm_num at this

private theorem mu45_p4xz9 : (ArithmeticFunction.moebius 45 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 3 ⟨5, by norm_num⟩; norm_num at this

private theorem mu46_p4xz9 : (ArithmeticFunction.moebius 46 : ℤ) = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu47_p4xz9 : (ArithmeticFunction.moebius 47 : ℤ) = -1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree (Nat.squarefree_iff_nodup_primeFactorsList (by norm_num) |>.2 (by simp [Nat.primeFactorsList_ofNat]))]
  simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

private theorem mu48_p4xz9 : (ArithmeticFunction.moebius 48 : ℤ) = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree fun hs => by
    have := hs 2 ⟨12, by norm_num⟩; norm_num at this

private theorem kappa25_p4xz9 : kappa 25 = 71970 / 31250429 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu5, mu25_p4xz9, h1, h5, h25_p4xz9] <;> norm_num

private theorem kappa26_p4xz9 : kappa 26 = 19109 / 22347781 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu13, mu26_p4xz9, h1, h2, h13, h26_p4xz9] <;> norm_num

private theorem kappa27_p4xz9 : kappa 27 = 432 / 93242525 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu3, mu9, mu27_p4xz9, h1, h3, h9, h27_p4xz9] <;> norm_num

private theorem kappa28_p4xz9 : kappa 28 = 255026 / 1706625 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu4, mu7, mu14, mu28_p4xz9, h1, h2, h4, h7, h14, h28_p4xz9] <;> norm_num

private theorem kappa29_p4xz9 : kappa 29 = 337515 / 58976533 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu29_p4xz9, h1, h29_p4xz9] <;> norm_num

private theorem kappa30_p4xz9 : kappa 30 = 1524623 / 21324135 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu3, mu5, mu6, mu10, mu15, mu30_p4xz9, h1, h2, h3, h5, h6, h10, h15, h30_p4xz9] <;> norm_num

private theorem kappa32_p4xz9 : kappa 32 = 32768 / 752014125 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu4, mu8, mu16, mu32_p4xz9, h1, h2, h4, h8, h16, h32_p4xz9] <;> norm_num

private theorem kappa33_p4xz9 : kappa 33 = 65354609 / 5476222395 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu3, mu11, mu33_p4xz9, h1, h3, h11, h33_p4xz9] <;> norm_num

private theorem kappa34_p4xz9 : kappa 34 = 101943 / 1908757847 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu17, mu34_p4xz9, h1, h2, h17, h34_p4xz9] <;> norm_num

private theorem kappa35_p4xz9 : kappa 35 = 52597759 / 3416123875 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu5, mu7, mu35_p4xz9, h1, h5, h7, h35_p4xz9] <;> norm_num

private theorem kappa36_p4xz9 : kappa 36 = 55581276 / 248611825 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu3, mu4, mu6, mu9, mu12, mu18, mu36_p4xz9, h1, h2, h3, h4, h6, h9, h12, h18, h36_p4xz9] <;> norm_num

private theorem kappa38_p4xz9 : kappa 38 = 1223333 / 91624570885 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu19, mu38_p4xz9, h1, h2, h19, h38_p4xz9] <;> norm_num

private theorem kappa39_p4xz9 : kappa 39 = 853878937 / 54663089965 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu3, mu13, mu39_p4xz9, h1, h3, h13, h39_p4xz9] <;> norm_num

private theorem kappa40_p4xz9 : kappa 40 = 33336136 / 1046384235 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu4, mu5, mu8, mu10, mu20, mu40_p4xz9, h1, h2, h4, h5, h8, h10, h20, h40_p4xz9] <;> norm_num

private theorem kappa41_p4xz9 : kappa 41 = 164524717 / 2198694206115 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu41_p4xz9, h1, h41_p4xz9] <;> norm_num

private theorem kappa42_p4xz9 : kappa 42 = 145827763 / 9300311875 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu3, mu6, mu7, mu14, mu21, mu42_p4xz9, h1, h2, h3, h6, h7, h14, h21, h42_p4xz9] <;> norm_num

private theorem kappa43_p4xz9 : kappa 43 = 2367940923 / 972607318397 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu43_p4xz9, h1, h43_p4xz9] <;> norm_num

private theorem kappa44_p4xz9 : kappa 44 = 51166862854 / 1037459109015 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu4, mu11, mu22, mu44_p4xz9, h1, h2, h4, h11, h22, h44_p4xz9] <;> norm_num

private theorem kappa45_p4xz9 : kappa 45 = 1683343722 / 607834270615 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu3, mu5, mu9, mu15, mu45_p4xz9, h1, h3, h5, h9, h15, h45_p4xz9] <;> norm_num

private theorem kappa46_p4xz9 : kappa 46 = 99841640737 / 4491568424511 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu23, mu46_p4xz9, h1, h2, h23, h46_p4xz9] <;> norm_num

private theorem kappa47_p4xz9 : kappa 47 = 30339507649 / 46851808255551 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu47_p4xz9, h1, h47_p4xz9] <;> norm_num

private theorem kappa48_p4xz9 : kappa 48 = 93607632256 / 1923044817375 := by
  rw [kappa]
  simp only [Nat.divisors_ofNat]
  simp [Finset.sum_insert, mu1, mu2, mu3, mu4, mu6, mu8, mu12, mu16, mu24, mu48_p4xz9, h1, h2, h3, h4, h6, h8, h12, h16, h24, h48_p4xz9] <;> norm_num

theorem pintzRuzsa_split_mid_le :
    ∑ e ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 25) / ((e : ℝ) + 25)
      ≤ 1 / 50 := by
  have hrw : ∀ e ∈ Finset.range 24,
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 25) / ((e : ℝ) + 25) =
        (kappa (e + 25) : ℝ) / ((e : ℝ) + 25) := by
    intro e he
    rw [LeanLab.HeathBrownPuchta.C2Inputs.kappaTrue_eq_kappa (e + 25) (by simp at he; omega)]
  rw [Finset.sum_congr rfl hrw]
  have h31 : (kappa 31 : ℝ) / (31 : ℝ) ≤ (((310 / 309 : ℚ) ^ 3 - 1 : ℚ) : ℝ) / 31 := by
    have hc : (kappa 31 : ℝ) ≤ (((310 / 309 : ℚ) ^ 3 - 1 : ℚ) : ℝ) := by
      exact_mod_cast kappa31_bound_p4xz9
    exact div_le_div_of_nonneg_right hc (by norm_num)
  have h37 : (kappa 37 : ℝ) / (37 : ℝ) ≤
      (((222 / 221 : ℚ) * (499 / 498 : ℚ) ^ 3 - 1 : ℚ) : ℝ) / 37 := by
    have hc : (kappa 37 : ℝ) ≤
        (((222 / 221 : ℚ) * (499 / 498 : ℚ) ^ 3 - 1 : ℚ) : ℝ) := by
      exact_mod_cast kappa37_bound_p4xz9
    exact div_le_div_of_nonneg_right hc (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd,
    kappa25_p4xz9,
    kappa26_p4xz9,
    kappa27_p4xz9,
    kappa28_p4xz9,
    kappa29_p4xz9,
    kappa30_p4xz9,
    kappa32_p4xz9,
    kappa33_p4xz9,
    kappa34_p4xz9,
    kappa35_p4xz9,
    kappa36_p4xz9,
    kappa38_p4xz9,
    kappa39_p4xz9,
    kappa40_p4xz9,
    kappa41_p4xz9,
    kappa42_p4xz9,
    kappa43_p4xz9,
    kappa44_p4xz9,
    kappa45_p4xz9,
    kappa46_p4xz9,
    kappa47_p4xz9,
    kappa48_p4xz9]
  norm_num at h31 h37 ⊢
  linarith [h31, h37]

/-- LEAF. Step 5 of the argument: the far tail of the regrouped series, the terms of
grade `≥ 49`, is at most `233 / 10000`. -/
theorem pintzRuzsa_split_far_le :
    ∑' e : ℕ,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 49) / ((e : ℝ) + 49)
      ≤ 233 / 10000 := by
  sorry

/-- Auxiliary estimate behind the regrouped series: `C2 ≥ 1`, since the `d = 1`
term alone contributes `1` and all terms are nonnegative. -/
private theorem one_le_C2 :
    (1 : ℝ) ≤ LeanLab.HeathBrownPuchta.Lemma8Const.C2 := by
  have hsum := C2_summable
  have hterm := hsum.sum_le_tsum ({1} : Finset ℕ) (fun i _ =>
    div_nonneg
      (by exact_mod_cast LeanLab.HeathBrownPuchta.Lemma8Const.k_nonneg i)
      (Nat.cast_nonneg _))
  rw [Finset.sum_singleton] at hterm
  have hk1 : LeanLab.HeathBrownPuchta.Lemma8Const.k 1 = 1 := by
    unfold LeanLab.HeathBrownPuchta.Lemma8Const.k
    have hcond : Odd 1 ∧ Squarefree 1 := ⟨odd_one, squarefree_one⟩
    simp [hcond]
  have he1 : LeanLab.HeathBrownPuchta.Lemma8Const.eps 1 = 1 := by
    unfold LeanLab.HeathBrownPuchta.Lemma8Const.eps
    have h : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [h, orderOf_one]
  rw [hk1, he1] at hterm
  unfold LeanLab.HeathBrownPuchta.Lemma8Const.C2
  norm_num at hterm
  exact hterm

/-- Auxiliary fact behind the assembly: the regrouped series is summable. Given the
regrouping step, its `tsum` equals `C2`, which is at least `1`; a non-summable family
of extended-real terms has `tsum` `0` by `tsum_eq_zero_of_not_summable`, so the family
is summable. -/
private theorem summable_kappaTrue_div :
    Summable fun e : ℕ =>
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) := by
  by_contra h
  have ht : ∑' e : ℕ, LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
      ((e : ℝ) + 1) = 0 := tsum_eq_zero_of_not_summable h
  have hg := pintzRuzsa_split_grouping
  rw [← hg] at ht
  linarith [one_le_C2, ht]

/-- Pointwise shift of the regrouped summand at offset `24`. -/
private theorem shift_f_24 (i : ℕ) :
    LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 24 + 1) /
        (((i + 24 : ℕ) : ℝ) + 1) =
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 25) / ((i : ℝ) + 25) := by
  have harg : i + 24 + 1 = i + 25 := by omega
  rw [harg]
  congr 1
  push_cast
  ring

/-- Pointwise shift of the regrouped summand at offset `48`. -/
private theorem shift_f_48 (i : ℕ) :
    LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 24 + 24 + 1) /
        (((i + 24 + 24 : ℕ) : ℝ) + 1) =
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 49) / ((i : ℝ) + 49) := by
  have harg : i + 24 + 24 + 1 = i + 49 := by omega
  rw [harg]
  congr 1
  push_cast
  ring

/-- The head of the regrouped series, in the leaf's form. -/
private theorem head_eq :
    ∑ e ∈ Finset.range 24,
        (fun e : ℕ => LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
          ((e : ℝ) + 1)) e =
      ∑ e ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) :=
  Finset.sum_congr rfl fun _ _ => rfl

/-- The middle block of the regrouped series, shifted by `24`. -/
private theorem mid_eq :
    ∑ i ∈ Finset.range 24,
        (fun e : ℕ => LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
          ((e : ℝ) + 1)) (i + 24) =
      ∑ i ∈ Finset.range 24,
        LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 25) / ((i : ℝ) + 25) :=
  Finset.sum_congr rfl fun i _ => shift_f_24 i

/-- The far tail of the regrouped series as a `tsum`, shifted by `48`. -/
private theorem tsum_shift_48 :
    (∑' i : ℕ,
        (fun e : ℕ => LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) /
          ((e : ℝ) + 1)) (i + 24 + 24)) =
      ∑' i : ℕ, LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 49) /
        ((i : ℝ) + 49) :=
  tsum_congr fun i => shift_f_48 i

/-- ASSEMBLY. From the five leaves above: split the regrouped series twice at `24`,
identify the pieces with the three bound lemmas, and add. No sorry, and the sealed
target theorem is not used. -/
theorem pintzRuzsa_C2_le_split : LeanLab.HeathBrownPuchta.Lemma8Const.C2 ≤ 194 / 100 := by
  have hsum : Summable fun e : ℕ =>
      LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1) :=
    summable_kappaTrue_div
  have hf24 := (summable_nat_add_iff 24).2 hsum
  have hsplit1 := Summable.sum_add_tsum_nat_add 24 hsum
  have hsplit2 := Summable.sum_add_tsum_nat_add 24 hf24
  have h3 := pintzRuzsa_split_head_le
  have h4 := pintzRuzsa_split_mid_le
  have h5 := pintzRuzsa_split_far_le
  have hC : LeanLab.HeathBrownPuchta.Lemma8Const.C2 =
      (∑ e ∈ Finset.range 24,
          LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (e + 1) / ((e : ℝ) + 1)) +
        ((∑ i ∈ Finset.range 24,
            LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 25) / ((i : ℝ) + 25)) +
          ∑' i : ℕ,
            LeanLab.HeathBrownPuchta.Lemma8Const.kappaTrue (i + 49) / ((i : ℝ) + 49)) := by
    rw [pintzRuzsa_split_grouping, ← hsplit1, ← hsplit2, mid_eq, tsum_shift_48, head_eq]
  rw [hC]
  linarith [h3, h4, h5]

end LeanLab.Routes.U1554LinnikGRH
