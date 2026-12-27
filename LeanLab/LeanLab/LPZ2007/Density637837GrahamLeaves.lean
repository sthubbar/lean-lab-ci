import Mathlib
import LeanLab.LPZ2007.Density637837GrahamSubleaves_t351

/-!
Leaves of SplitDensity837.graham_sieve_energy, moved out of SPLIT_Density637_837.lean.
Dress, Iwaniec and Tenenbaum 1983, and Graham 1978.
Split into subleaves in Density637837GrahamSubleaves_t351.lean.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset
open scoped BigOperators

private lemma abs_moebius_le_one_t351 (d : ℕ) :
    |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
  by_cases h : Squarefree d
  · rw [ArithmeticFunction.moebius_apply_of_squarefree h]
    push_cast
    simp [abs_pow]
  · simp [ArithmeticFunction.moebius, h]

private lemma moebius_mul_of_not_coprime_t351 {r k : ℕ} (h : ¬ Nat.Coprime r k) :
    ArithmeticFunction.moebius (k * r) = 0 := by
  have hgcd : Nat.gcd r k ≠ 1 := h
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgcd
  have hpr : p ∣ r := hpdvd.trans (Nat.gcd_dvd_left r k)
  have hpk : p ∣ k := hpdvd.trans (Nat.gcd_dvd_right r k)
  have hnsqf : ¬ Squarefree (k * r) := by
    intro hsq
    exact hp.not_isUnit (hsq p (mul_dvd_mul hpk hpr))
  simp [ArithmeticFunction.moebius, hnsqf]

private lemma sum_moebius_divisors_eq_zero_t351 {n : ℕ} (hn : 2 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by
  have h1 : (ArithmeticFunction.moebius *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp [show n ≠ 1 by omega]
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (f := fun d e =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at h1
  have h2 : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hnd : n / d ≠ 0 :=
      Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne',
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
    simp [ArithmeticFunction.zeta_apply, hnd]
  exact_mod_cast h2

private lemma sum_moebius_filter_le_eq_neg_gt_t351 {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    ∑ d ∈ n.divisors.filter (fun d => d ≤ t), (ArithmeticFunction.moebius d : ℝ) =
      -(∑ d ∈ n.divisors.filter (fun d => t < d), (ArithmeticFunction.moebius d : ℝ)) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d ≤ t)
    (fun d => (ArithmeticFunction.moebius d : ℝ))
  have hzero := sum_moebius_divisors_eq_zero_t351 hn
  have hnot : n.divisors.filter (fun d => ¬ d ≤ t) = n.divisors.filter (fun d => t < d) := by
    ext d; simp [not_le]
  rw [hnot, hzero] at hsplit
  linarith

private lemma sum_moebius_filter_gt_eq_compl_t351 {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    ∑ d ∈ n.divisors.filter (fun d => t < d), (ArithmeticFunction.moebius d : ℝ) =
      ∑ e ∈ n.divisors.filter (fun e => e * t < n),
        (ArithmeticFunction.moebius (n / e) : ℝ) := by
  refine Finset.sum_nbij (fun d => n / d) ?_ ?_ ?_ ?_
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd ⊢
    obtain ⟨⟨hdvd, hne⟩, htd⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hepos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hne⟩, ?_⟩
    have hmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
    nlinarith
  · intro d1 hd1 d2 hd2 heq
    simp only [Finset.mem_coe, mem_filter, Nat.mem_divisors] at hd1 hd2
    have h1 := Nat.div_div_self hd1.1.1 hd1.1.2
    have h2 := Nat.div_div_self hd2.1.1 hd2.1.2
    rw [← h1, ← h2, heq]
  · intro e he
    simp only [Finset.mem_coe, mem_filter, Nat.mem_divisors] at he
    obtain ⟨⟨hedvd, hne⟩, het⟩ := he
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos hedvd (by omega)
    refine ⟨n / e, ?_, Nat.div_div_self hedvd hne⟩
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨Nat.div_dvd_of_dvd hedvd, hne⟩, ?_⟩
    have hmul : e * (n / e) = n := Nat.mul_div_cancel' hedvd
    nlinarith
  · intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    rw [Nat.div_div_self hd.1.1 hd.1.2]

private lemma card_Icc_multiples_t351 (m L : ℕ) (hL : 0 < L) :
    ((Icc 1 m).filter (fun n => L ∣ n)).card = m / L := by
  have hbij : ((Icc 1 m).filter (fun n => L ∣ n)).card = (Icc 1 (m / L)).card := by
    refine Finset.card_bij (fun n _ => n / L) ?_ ?_ ?_
    · intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      obtain ⟨⟨hn1, hnm⟩, hLn⟩ := hn
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hLn) hL, Nat.div_le_div_right hnm⟩
    · intro n1 hn1 n2 hn2 heq
      simp only [mem_filter, mem_Icc] at hn1 hn2
      have h1 := Nat.mul_div_cancel' hn1.2
      have h2 := Nat.mul_div_cancel' hn2.2
      rw [← h1, ← h2, heq]
    · intro k hk
      simp only [mem_Icc] at hk
      refine ⟨L * k, ?_, Nat.mul_div_right k hL⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right L k⟩
      calc L * k ≤ L * (m / L) := Nat.mul_le_mul_left L hk.2
        _ ≤ m := Nat.mul_div_le m L
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_Icc_mul_divisors_eq_lcm_t351 (m N1 N2 : ℕ) (f g : ℕ → ℝ) :
    ∑ n ∈ Icc 1 m,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ N1), f d) *
      (∑ e ∈ n.divisors.filter (fun e => e ≤ N2), g e) =
    ∑ d ∈ Icc 1 N1, ∑ e ∈ Icc 1 N2,
      f d * g e * ((m / Nat.lcm d e : ℕ) : ℝ) := by
  have hstep1 :
      ∑ n ∈ Icc 1 m,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ N1), f d) *
        (∑ e ∈ n.divisors.filter (fun e => e ≤ N2), g e) =
      ∑ n ∈ Icc 1 m,
        ∑ d ∈ Icc 1 N1, ∑ e ∈ Icc 1 N2,
          if Nat.lcm d e ∣ n then f d * g e else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      simp only [mem_Icc] at hn
      omega
    rw [Finset.sum_mul_sum]
    have h1 : n.divisors.filter (fun d => d ≤ N1) = (Icc 1 N1).filter (fun d => d ∣ n) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdN⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), hdN⟩, hdvd⟩
      · rintro ⟨⟨_, hdN⟩, hdvd⟩
        exact ⟨⟨hdvd, hn0⟩, hdN⟩
    have h2 : n.divisors.filter (fun e => e ≤ N2) = (Icc 1 N2).filter (fun e => e ∣ n) := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, heN⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), heN⟩, hdvd⟩
      · rintro ⟨⟨_, heN⟩, hdvd⟩
        exact ⟨⟨hdvd, hn0⟩, heN⟩
    rw [h1, h2]
    rw [← Finset.sum_product']
    have hprod :
        ((Icc 1 N1).filter (fun d => d ∣ n)) ×ˢ ((Icc 1 N2).filter (fun e => e ∣ n)) =
          ((Icc 1 N1) ×ˢ (Icc 1 N2)).filter (fun p => Nat.lcm p.1 p.2 ∣ n) := by
      ext ⟨d, e⟩
      simp only [mem_product, mem_filter, Nat.lcm_dvd_iff]
      tauto
    rw [hprod, Finset.sum_filter, Finset.sum_product]
  rw [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  simp only [mem_Icc] at hd he
  have hLpos : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
    card_Icc_multiples_t351 m (Nat.lcm d e) hLpos]

private lemma cast_nat_div_eq_sub_mod_t351 (m L : ℕ) (hL : 0 < L) :
    ((m / L : ℕ) : ℝ) = (m : ℝ) / (L : ℝ) - ((m % L : ℕ) : ℝ) / (L : ℝ) := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hdiv : (L : ℝ) * ((m / L : ℕ) : ℝ) + ((m % L : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.div_add_mod m L
  field_simp [hL0]
  linarith

private lemma mod_div_lt_one_t351 (m L : ℕ) (hL : 0 < L) :
    0 ≤ ((m % L : ℕ) : ℝ) / (L : ℝ) ∧ ((m % L : ℕ) : ℝ) / (L : ℝ) ≤ 1 := by
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    exact_mod_cast le_of_lt (Nat.mod_lt m hL)

private lemma prod_Icc_cast_eq_factorial_t351 (N : ℕ) :
    ∏ d ∈ Icc 1 N, (d : ℝ) = (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : (N + 1) ∉ Icc 1 N := by simp
    rw [hIcc, Finset.prod_insert hnot, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma sum_log_div_le_t351 {z : ℝ} (hz : 1 ≤ z) :
    ∑ d ∈ Icc 1 ⌊z⌋₊, Real.log (z / (d : ℝ)) ≤ z := by
  set N := ⌊z⌋₊
  have hzpos : 0 < z := by linarith
  have hprod_ne : ∀ d ∈ Icc 1 N, z / (d : ℝ) ≠ 0 := by
    intro d hd
    simp only [mem_Icc] at hd
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact div_ne_zero hzpos.ne' hdpos.ne'
  rw [← Real.log_prod hprod_ne]
  rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc]
  have hcard : N + 1 - 1 = N := by omega
  rw [hcard, prod_Icc_cast_eq_factorial_t351 N]
  have hexp : z ^ N / (N.factorial : ℝ) ≤ Real.exp z := by
    have hsum := Real.sum_le_exp_of_nonneg hzpos.le (N + 1)
    have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
    have hle : z ^ N / (N.factorial : ℝ) ≤ ∑ i ∈ Finset.range (N + 1), z ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => z ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
    exact hle.trans hsum
  have hpos : 0 < z ^ N / (N.factorial : ℝ) := by positivity
  calc Real.log (z ^ N / (N.factorial : ℝ))
      ≤ Real.log (Real.exp z) := Real.log_le_log hpos hexp
    _ = z := Real.log_exp z

private lemma selberg_inner_sum_t351 {z : ℝ} (hz : 1 ≤ z) {k : ℕ} (hk : 1 ≤ k) :
    ∑ d ∈ (Icc 1 ⌊z⌋₊).filter (fun d => k ∣ d),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) / (d : ℝ) =
    ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
      ∑ r ∈ (Icc 1 ⌊z / (k : ℝ)⌋₊).filter (fun r => Nat.Coprime r k),
        (ArithmeticFunction.moebius r : ℝ) * Real.log ((z / (k : ℝ)) / (r : ℝ)) / (r : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hz0 : 0 ≤ z := by linarith
  have hbij :
      ∑ d ∈ (Icc 1 ⌊z⌋₊).filter (fun d => k ∣ d),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) / (d : ℝ) =
      ∑ r ∈ Icc 1 ⌊z / (k : ℝ)⌋₊,
        (ArithmeticFunction.moebius (k * r) : ℝ) * Real.log (z / ((k * r : ℕ) : ℝ)) / ((k * r : ℕ) : ℝ) := by
    refine Finset.sum_nbij (fun d => d / k) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd ⊢
      obtain ⟨⟨hd1, hdz⟩, hkd⟩ := hd
      refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hkd) hk, ?_⟩
      rw [Nat.le_floor_iff (by positivity)]
      have hdz' : (d : ℝ) ≤ z := (Nat.le_floor_iff hz0).mp hdz
      rw [le_div_iff₀ hkpos]
      have hmul : ((d / k : ℕ) : ℝ) * (k : ℝ) = (d : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hkd
      linarith
    · intro d1 hd1 d2 hd2 heq
      simp only [Finset.mem_coe, mem_filter, mem_Icc] at hd1 hd2
      have h1 := Nat.mul_div_cancel' hd1.2
      have h2 := Nat.mul_div_cancel' hd2.2
      rw [← h1, ← h2, heq]
    · intro r hr
      simp only [Finset.mem_coe, mem_Icc] at hr
      refine ⟨k * r, ?_, Nat.mul_div_right r hk⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right k r⟩
      rw [Nat.le_floor_iff hz0]
      have hr' : (r : ℝ) ≤ z / (k : ℝ) := (Nat.le_floor_iff (by positivity)).mp hr.2
      have hmul : (k : ℝ) * (r : ℝ) ≤ z := by rwa [le_div_iff₀ hkpos, mul_comm] at hr'
      exact_mod_cast hmul
    · intro d hd
      simp only [mem_filter, mem_Icc] at hd
      rw [Nat.mul_div_cancel' hd.2]
  rw [hbij]
  have hfilt :
      ∑ r ∈ Icc 1 ⌊z / (k : ℝ)⌋₊,
        (ArithmeticFunction.moebius (k * r) : ℝ) * Real.log (z / ((k * r : ℕ) : ℝ)) / ((k * r : ℕ) : ℝ) =
      ∑ r ∈ (Icc 1 ⌊z / (k : ℝ)⌋₊).filter (fun r => Nat.Coprime r k),
        ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
          ((ArithmeticFunction.moebius r : ℝ) * Real.log ((z / (k : ℝ)) / (r : ℝ)) / (r : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hcop
    · have hmu : ArithmeticFunction.moebius (k * r) =
          ArithmeticFunction.moebius k * ArithmeticFunction.moebius r :=
        ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm
      rw [hmu]
      push_cast
      rw [← div_div z (k : ℝ) (r : ℝ)]
      ring
    · rw [moebius_mul_of_not_coprime_t351 hcop]
      simp
  rw [hfilt, ← Finset.mul_sum]

private lemma selberg_diag_identity_t351 {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 ≤ z2) :
    ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) *
      ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) /
      (Nat.lcm d e : ℝ) =
    ∑ k ∈ Icc 1 ⌊z1⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) ^ 2 * (Nat.totient k : ℝ) / ((k : ℝ) ^ 2)) *
        (∑ r ∈ (Icc 1 ⌊z1 / (k : ℝ)⌋₊).filter (fun r => Nat.Coprime r k),
          (ArithmeticFunction.moebius r : ℝ) * Real.log ((z1 / (k : ℝ)) / (r : ℝ)) / (r : ℝ)) *
        (∑ s ∈ (Icc 1 ⌊z2 / (k : ℝ)⌋₊).filter (fun s => Nat.Coprime s k),
          (ArithmeticFunction.moebius s : ℝ) * Real.log ((z2 / (k : ℝ)) / (s : ℝ)) / (s : ℝ)) := by
  have hz2 : 1 ≤ z2 := hz1.trans hz12
  have hlhs :
      ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) /
        (Nat.lcm d e : ℝ) =
      ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊, ∑ k ∈ Icc 1 ⌊z1⌋₊,
        if k ∣ d ∧ k ∣ e then
          (Nat.totient k : ℝ) *
            ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
            ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
    simp only [mem_Icc] at hd he
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
    have hgl : (Nat.gcd d e : ℝ) * (Nat.lcm d e : ℝ) = (d : ℝ) * (e : ℝ) := by
      exact_mod_cast Nat.gcd_mul_lcm d e
    have hLpos : (0 : ℝ) < (Nat.lcm d e : ℝ) := by
      exact_mod_cast Nat.lcm_pos (by omega) (by omega)
    have hlcm_inv : (1 : ℝ) / (Nat.lcm d e : ℝ) = (Nat.gcd d e : ℝ) / ((d : ℝ) * (e : ℝ)) := by
      field_simp [hLpos.ne', hdpos.ne', hepos.ne']
      linarith
    have htot : (Nat.gcd d e : ℝ) = ∑ k ∈ (Nat.gcd d e).divisors, (Nat.totient k : ℝ) := by
      exact_mod_cast (Nat.sum_totient (Nat.gcd d e)).symm
    have hdiv_eq : (Nat.gcd d e).divisors = (Icc 1 ⌊z1⌋₊).filter (fun k => k ∣ d ∧ k ∣ e) := by
      ext k
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hkd, hke⟩, _⟩
        have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd (by omega)
        have hkle : k ≤ d := Nat.le_of_dvd (by omega) hkd
        exact ⟨⟨hkpos, hkle.trans hd.2⟩, hkd, hke⟩
      · rintro ⟨_, hkd, hke⟩
        exact ⟨⟨hkd, hke⟩, Nat.ne_of_gt (Nat.gcd_pos_of_pos_left e (by omega))⟩
    rw [← Finset.sum_filter, ← hdiv_eq]
    have hfactor :
        ∑ k ∈ (Nat.gcd d e).divisors,
          (Nat.totient k : ℝ) *
            ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
            ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ)) =
        (∑ k ∈ (Nat.gcd d e).divisors, (Nat.totient k : ℝ)) *
          (((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
           ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfactor, ← htot]
    have hrew :
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) /
        (Nat.lcm d e : ℝ) =
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) *
        ((1 : ℝ) / (Nat.lcm d e : ℝ)) := by ring
    rw [hrew, hlcm_inv]
    ring
  rw [hlhs]
  -- Swap k to the outermost sum
  calc ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊, ∑ k ∈ Icc 1 ⌊z1⌋₊,
        (if k ∣ d ∧ k ∣ e then
          (Nat.totient k : ℝ) *
            ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
            ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ))
        else 0)
      = ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ k ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
          (if k ∣ d ∧ k ∣ e then
            (Nat.totient k : ℝ) *
              ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
              ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ))
          else 0) := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ k ∈ Icc 1 ⌊z1⌋₊, ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
          (if k ∣ d ∧ k ∣ e then
            (Nat.totient k : ℝ) *
              ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
              ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ))
          else 0) := Finset.sum_comm
    _ = ∑ k ∈ Icc 1 ⌊z1⌋₊,
          ((ArithmeticFunction.moebius k : ℝ) ^ 2 * (Nat.totient k : ℝ) / ((k : ℝ) ^ 2)) *
            (∑ r ∈ (Icc 1 ⌊z1 / (k : ℝ)⌋₊).filter (fun r => Nat.Coprime r k),
              (ArithmeticFunction.moebius r : ℝ) * Real.log ((z1 / (k : ℝ)) / (r : ℝ)) / (r : ℝ)) *
            (∑ s ∈ (Icc 1 ⌊z2 / (k : ℝ)⌋₊).filter (fun s => Nat.Coprime s k),
              (ArithmeticFunction.moebius s : ℝ) * Real.log ((z2 / (k : ℝ)) / (s : ℝ)) / (s : ℝ)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [mem_Icc] at hk
        have hinner :
            ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
              (if k ∣ d ∧ k ∣ e then
                (Nat.totient k : ℝ) *
                  ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
                  ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ))
              else 0) =
            (Nat.totient k : ℝ) *
              (∑ d ∈ (Icc 1 ⌊z1⌋₊).filter (fun d => k ∣ d),
                (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) / (d : ℝ)) *
              (∑ e ∈ (Icc 1 ⌊z2⌋₊).filter (fun e => k ∣ e),
                (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ)) / (e : ℝ)) := by
          rw [Finset.mul_sum (a := (Nat.totient k : ℝ)), Finset.sum_mul, Finset.sum_filter]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs with hkd
          · rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs with hke
            · simp [hkd, hke]; ring
            · simp [hkd, hke]
          · simp [hkd]
        rw [hinner, selberg_inner_sum_t351 hz1 hk.1, selberg_inner_sum_t351 hz2 hk.1]
        ring

private lemma sum_moebius_log_div_eq_vonMangoldt_t351 {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) =
      ArithmeticFunction.vonMangoldt n := by
  have hlog :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) =
        Real.log z * (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) -
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_divisors hd
    rw [Real.log_div hz.ne' hdpos.ne']
    ring
  rw [hlog, sum_moebius_divisors_eq_zero_t351 hn, mul_zero, zero_sub]
  have hmz : ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) = 1 := by
    ext m
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun d e =>
        (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d *
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) e)]
    rcases m with _ | _ | m
    · simp
    · simp
    · have hge2 : 2 ≤ m + 2 := by omega
      have hsum : ∑ d ∈ (m + 2).divisors,
          (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d *
            (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ((m + 2) / d) =
          ∑ d ∈ (m + 2).divisors, (ArithmeticFunction.moebius d : ℝ) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hnd : (m + 2) / d ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne',
            Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩
        simp [ArithmeticFunction.zeta_apply, hnd]
      rw [hsum, sum_moebius_divisors_eq_zero_t351 hge2]
      simp [show m + 2 ≠ 1 by omega]
  have hvm :
      ((ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
        ArithmeticFunction.log) n = ArithmeticFunction.vonMangoldt n := by
    rw [← ArithmeticFunction.vonMangoldt_mul_zeta, mul_left_comm, hmz, mul_one]
  rw [← hvm, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal' (f := fun d e =>
    (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d * ArithmeticFunction.log e)]
  have hcast :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d *
        ArithmeticFunction.log (n / d) =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log (n / d) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hcast]
  have hlogn :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log (n / d) =
        Real.log (n : ℝ) * (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) -
        ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    simp only [ArithmeticFunction.log_apply]
    rw [Nat.cast_div hdvd hdpos.ne', Real.log_div hnpos.ne' hdpos.ne']
    ring
  rw [hlogn, sum_moebius_divisors_eq_zero_t351 hn, mul_zero, zero_sub]

private lemma moebius_log_split_t351 {n : ℕ} (hn : 2 ≤ n) {z : ℝ} (hz : 0 < z) :
    ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) =
    ArithmeticFunction.vonMangoldt n +
    ∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z) := by
  have hsplit := Finset.sum_filter_add_sum_filter_not n.divisors
    (fun d : ℕ => (d : ℝ) ≤ z)
    (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)))
  rw [sum_moebius_log_div_eq_vonMangoldt_t351 hn hz] at hsplit
  have hnot : n.divisors.filter (fun d : ℕ => ¬ (d : ℝ) ≤ z) =
      n.divisors.filter (fun d : ℕ => z < (d : ℝ)) := by
    ext d; simp [not_le]
  rw [hnot] at hsplit
  have hneg :
      ∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z / (d : ℝ)) =
      -(∑ d ∈ n.divisors.filter (fun d : ℕ => z < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    rw [Real.log_div hz.ne' hdpos.ne', Real.log_div hdpos.ne' hz.ne']
    ring
  rw [hneg] at hsplit
  linarith

/-- CONDITIONAL on mobius_lcm_quad_form_bound_t351 and
mobius_cutoff_energy_large_t_t351. Dress, Iwaniec and Tenenbaum 1983, second
moment of the sharp Moebius divisor cutoff. Step 1 of graham_sieve_energy. -/
theorem mobius_cutoff_energy_t348 :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 1 ≤ t → ∀ m : ℕ,
      (∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
          (ArithmeticFunction.moebius d : ℝ)) ^ 2) ≤ C * (m : ℝ) := by
  obtain ⟨C1, hC1, hquad⟩ := mobius_lcm_quad_form_bound_t351
  obtain ⟨C2, hC2, hlarge⟩ := mobius_cutoff_energy_large_t_t351
  refine ⟨max (C1 + 1) C2, lt_of_lt_of_le hC2 (le_max_right _ _), ?_⟩
  intro t ht m
  by_cases htm : m ≤ t
  · -- Every divisor d of n ≤ m satisfies d ≤ t, so the inner sum is ∑_{d ∣ n} μ(d) = 0.
    have hzero :
        ∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
            (ArithmeticFunction.moebius d : ℝ)) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [mem_Icc] at hn
      have hfilt : n.divisors.filter (fun d => d ≤ t) = n.divisors := by
        refine Finset.filter_true_of_mem fun d hd => ?_
        exact (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)).trans (hn.2.trans htm)
      rw [hfilt, sum_moebius_divisors_eq_zero_t351 hn.1]
      norm_num
    rw [hzero]
    have hCpos : (0 : ℝ) ≤ max (C1 + 1) C2 := le_of_lt (lt_of_lt_of_le hC2 (le_max_right _ _))
    positivity
  · push Not at htm
    by_cases ht2 : t * t ≤ m
    · -- Small-cutoff regime t^2 ≤ m: extend to Icc 1 m, interchange divisors, bound floor remainder.
      have hsub : Icc 2 m ⊆ Icc 1 m := Finset.Icc_subset_Icc_left (by omega)
      have hle1 :
          ∑ n ∈ Icc 2 m,
            (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
              (ArithmeticFunction.moebius d : ℝ)) ^ 2 ≤
          ∑ n ∈ Icc 1 m,
            (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
              (ArithmeticFunction.moebius d : ℝ)) *
            (∑ e ∈ n.divisors.filter (fun e => e ≤ t),
              (ArithmeticFunction.moebius e : ℝ)) := by
        calc ∑ n ∈ Icc 2 m,
              (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
                (ArithmeticFunction.moebius d : ℝ)) ^ 2
            ≤ ∑ n ∈ Icc 1 m,
              (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
                (ArithmeticFunction.moebius d : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          _ = _ := Finset.sum_congr rfl fun _ _ => sq _
      rw [sum_Icc_mul_divisors_eq_lcm_t351] at hle1
      have hsplit :
          ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              ((m / Nat.lcm d e : ℕ) : ℝ) =
          (m : ℝ) * (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) /
              (Nat.lcm d e : ℝ)) -
          ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [mem_Icc] at hd he
        have hLpos : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
        rw [cast_nat_div_eq_sub_mod_t351 m (Nat.lcm d e) hLpos]
        ring
      have hrem :
          |∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))| ≤ (m : ℝ) := by
        calc |∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
              (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
                (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))|
            ≤ ∑ d ∈ Icc 1 t, |∑ e ∈ Icc 1 t,
                (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
                  (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
                |(ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
                  (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))| :=
              Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t, (1 : ℝ) := by
              refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => ?_
              simp only [mem_Icc] at hd he
              have hLpos : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
              have hmod := mod_div_lt_one_t351 m (Nat.lcm d e) hLpos
              rw [abs_mul, abs_mul, abs_of_nonneg hmod.1]
              have hd1 := abs_moebius_le_one_t351 d
              have he1 := abs_moebius_le_one_t351 e
              have h1 : |(ArithmeticFunction.moebius d : ℝ)| * |(ArithmeticFunction.moebius e : ℝ)| ≤ 1 := by
                have := mul_le_mul hd1 he1 (abs_nonneg _) zero_le_one
                simpa using this
              have h2 := mul_le_mul h1 hmod.2 hmod.1 zero_le_one
              simpa using h2
          _ = ((t * t : ℕ) : ℝ) := by
              simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
              have hcard : t + 1 - 1 = t := by omega
              rw [hcard]
              push_cast
              ring
          _ ≤ (m : ℝ) := by exact_mod_cast ht2
      have hrem_neg :
          -(∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
              (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))) ≤ (m : ℝ) :=
        (neg_le_abs _).trans hrem
      have hq := hquad t ht
      have hmain :
          (m : ℝ) * (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 t,
            (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) /
              (Nat.lcm d e : ℝ)) ≤ C1 * (m : ℝ) := by
        rw [mul_comm C1 (m : ℝ)]
        exact mul_le_mul_of_nonneg_left hq (by positivity)
      have hle_max : (C1 + 1) * (m : ℝ) ≤ max (C1 + 1) C2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      linarith
    · -- Large-cutoff regime t < m < t^2: switch to complementary divisors e = n / d.
      push Not at ht2
      have hrew :
          ∑ n ∈ Icc 2 m,
            (∑ d ∈ n.divisors.filter (fun d => d ≤ t),
              (ArithmeticFunction.moebius d : ℝ)) ^ 2 =
          ∑ n ∈ Icc 2 m,
            (∑ e ∈ n.divisors.filter (fun e => e * t < n),
              (ArithmeticFunction.moebius (n / e) : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [mem_Icc] at hn
        rw [sum_moebius_filter_le_eq_neg_gt_t351 hn.1 t, neg_sq,
          sum_moebius_filter_gt_eq_compl_t351 (by omega) t]
      rw [hrew]
      have hbd := hlarge t m ht htm ht2
      have hle_max : C2 * (m : ℝ) ≤ max (C1 + 1) C2 * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact hbd.trans hle_max

/-- CONDITIONAL on sum_mu_sq_div_totient_asymp_t351 and
graham_selberg_diag_error_t351. Graham 1978 Theorem, Section 3 pages 89 to 90.
Step 2 of graham_sieve_energy: bilinear asymptotic for truncated logarithmic
Moebius divisor sums when z1 * z2 <= m, proved by direct expansion and
Selberg diagonalization. -/
theorem graham_bilinear_small_prod_t348 :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z1 * z2 ≤ (m : ℝ) →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  obtain ⟨C1, hC1, hmain⟩ := sum_mu_sq_div_totient_asymp_t351
  obtain ⟨C2, hC2, hdiag⟩ := graham_selberg_diag_error_t351
  refine ⟨C1 + C2 + 2, by linarith, ?_⟩
  intro z1 z2 hz1 hz12 m hm
  have hz2 : 1 < z2 := lt_of_lt_of_le hz1 hz12
  have hz1_0 : 0 ≤ z1 := by linarith
  have hz2_0 : 0 ≤ z2 := by linarith
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  -- Rewrite the filter (d : ℝ) ≤ z as d ≤ ⌊z⌋₊ and separate the n = 1 term.
  have hIcc1 : Icc 1 m = insert 1 (Icc 2 m) := by
    ext n; simp only [mem_Icc, mem_insert]; omega
  have h1not : (1 : ℕ) ∉ Icc 2 m := by simp
  have hterm1 :
      (∑ d ∈ (1 : ℕ).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
        (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
      (∑ e ∈ (1 : ℕ).divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
        (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) =
      Real.log z1 * Real.log z2 := by
    have hf1 : (1 : ℕ).divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1) = {1} := by
      ext d; simp only [Nat.divisors_one, mem_filter, mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h; subst h; exact ⟨rfl, by norm_num; linarith⟩
    have hf2 : (1 : ℕ).divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2) = {1} := by
      ext e; simp only [Nat.divisors_one, mem_filter, mem_singleton]
      constructor
      · exact fun h => h.1
      · intro h; subst h; exact ⟨rfl, by norm_num; linarith⟩
    rw [hf1, hf2]
    simp
  have hsum_full :
      ∑ n ∈ Icc 1 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) =
      Real.log z1 * Real.log z2 +
      ∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) := by
    rw [hIcc1, Finset.sum_insert h1not, hterm1]
  have hfloor_eq :
      ∑ n ∈ Icc 1 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) =
      ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) *
        ((m / Nat.lcm d e : ℕ) : ℝ) := by
    rw [← sum_Icc_mul_divisors_eq_lcm_t351]
    refine Finset.sum_congr rfl fun n _ => ?_
    congr 1
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d; simp [Nat.le_floor_iff hz1_0]
    · refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext e; simp [Nat.le_floor_iff hz2_0]
  -- Split ⌊m / lcm(d, e)⌋ = m / lcm(d, e) - (m % lcm(d, e)) / lcm(d, e).
  set T := ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
    (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ)) *
    ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) /
    (Nat.lcm d e : ℝ)
  set R := ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
    ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
    ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) *
    (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))
  have hTR :
      ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) *
        ((m / Nat.lcm d e : ℕ) : ℝ) = (m : ℝ) * T - R := by
    simp only [T, R]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [mem_Icc] at hd he
    have hLpos : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
    rw [cast_nat_div_eq_sub_mod_t351 m (Nat.lcm d e) hLpos]
    ring
  -- Bound the floor remainder |R| ≤ z1 * z2 ≤ m.
  have hR_bound : |R| ≤ (m : ℝ) := by
    calc |R|
        ≤ ∑ d ∈ Icc 1 ⌊z1⌋₊, |∑ e ∈ Icc 1 ⌊z2⌋₊,
            ((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
            ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) *
            (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
            |((ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / (d : ℝ))) *
            ((ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / (e : ℝ))) *
            (((m % Nat.lcm d e : ℕ) : ℝ) / (Nat.lcm d e : ℝ))| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Icc 1 ⌊z1⌋₊, ∑ e ∈ Icc 1 ⌊z2⌋₊,
            Real.log (z1 / (d : ℝ)) * Real.log (z2 / (e : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun e he => ?_
          simp only [mem_Icc] at hd he
          have hLpos : 0 < Nat.lcm d e := Nat.lcm_pos (by omega) (by omega)
          have hmod := mod_div_lt_one_t351 m (Nat.lcm d e) hLpos
          have hd_le : (d : ℝ) ≤ z1 := (Nat.le_floor_iff hz1_0).mp hd.2
          have he_le : (e : ℝ) ≤ z2 := (Nat.le_floor_iff hz2_0).mp he.2
          have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
          have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
          have hlog1 : 0 ≤ Real.log (z1 / (d : ℝ)) :=
            Real.log_nonneg ((one_le_div hdpos).mpr hd_le)
          have hlog2 : 0 ≤ Real.log (z2 / (e : ℝ)) :=
            Real.log_nonneg ((one_le_div hepos).mpr he_le)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlog1,
            abs_of_nonneg hlog2, abs_of_nonneg hmod.1]
          have hmu1 := abs_moebius_le_one_t351 d
          have hmu2 := abs_moebius_le_one_t351 e
          have hp1 : |(ArithmeticFunction.moebius d : ℝ)| * Real.log (z1 / (d : ℝ)) ≤
              Real.log (z1 / (d : ℝ)) := by
            simpa using mul_le_mul_of_nonneg_right hmu1 hlog1
          have hp2 : |(ArithmeticFunction.moebius e : ℝ)| * Real.log (z2 / (e : ℝ)) ≤
              Real.log (z2 / (e : ℝ)) := by
            simpa using mul_le_mul_of_nonneg_right hmu2 hlog2
          have hp12 :
              (|(ArithmeticFunction.moebius d : ℝ)| * Real.log (z1 / (d : ℝ))) *
              (|(ArithmeticFunction.moebius e : ℝ)| * Real.log (z2 / (e : ℝ))) ≤
              Real.log (z1 / (d : ℝ)) * Real.log (z2 / (e : ℝ)) :=
            mul_le_mul hp1 hp2 (by positivity) hlog1
          have hp123 := mul_le_mul hp12 hmod.2 hmod.1 (mul_nonneg hlog1 hlog2)
          simpa using hp123
      _ = (∑ d ∈ Icc 1 ⌊z1⌋₊, Real.log (z1 / (d : ℝ))) *
          (∑ e ∈ Icc 1 ⌊z2⌋₊, Real.log (z2 / (e : ℝ))) := by
          rw [Finset.sum_mul_sum]
      _ ≤ z1 * z2 := by
          refine mul_le_mul (sum_log_div_le_t351 hz1.le) (sum_log_div_le_t351 hz2.le) ?_ hz1_0
          refine Finset.sum_nonneg fun e he => ?_
          simp only [mem_Icc] at he
          have hepos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (show 0 < e by omega)
          exact Real.log_nonneg ((one_le_div hepos).mpr ((Nat.le_floor_iff hz2_0).mp he.2))
      _ ≤ (m : ℝ) := hm
  -- Bound the n = 1 term: 0 ≤ log z1 * log z2 ≤ z1 * z2 ≤ m.
  have h1_bound : |Real.log z1 * Real.log z2| ≤ (m : ℝ) := by
    have hl1 : 0 ≤ Real.log z1 := Real.log_nonneg hz1.le
    have hl2 : 0 ≤ Real.log z2 := Real.log_nonneg hz2.le
    rw [abs_of_nonneg (mul_nonneg hl1 hl2)]
    have hle1 : Real.log z1 ≤ z1 := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    have hle2 : Real.log z2 ≤ z2 := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
    exact (mul_le_mul hle1 hle2 hl2 hz1_0).trans hm
  -- Bound |T - log z1| ≤ C1 + C2 using Selberg diagonalization and the two leaves.
  have hT_bound : |T - Real.log z1| ≤ C1 + C2 := by
    have hT_eq : T = ∑ k ∈ Icc 1 ⌊z1⌋₊,
        ((ArithmeticFunction.moebius k : ℝ) ^ 2 * (Nat.totient k : ℝ) / ((k : ℝ) ^ 2)) *
          (∑ r ∈ (Icc 1 ⌊z1 / (k : ℝ)⌋₊).filter (fun r => Nat.Coprime r k),
            (ArithmeticFunction.moebius r : ℝ) * Real.log ((z1 / (k : ℝ)) / (r : ℝ)) / (r : ℝ)) *
          (∑ s ∈ (Icc 1 ⌊z2 / (k : ℝ)⌋₊).filter (fun s => Nat.Coprime s k),
            (ArithmeticFunction.moebius s : ℝ) * Real.log ((z2 / (k : ℝ)) / (s : ℝ)) / (s : ℝ)) :=
      selberg_diag_identity_t351 hz1.le hz12
    set M := ∑ k ∈ Icc 1 ⌊z1⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ)
    have h1 := hmain z1 hz1.le
    have h2 := hdiag z1 z2 hz1 hz12
    rw [← hT_eq] at h2
    calc |T - Real.log z1| = |(T - M) + (M - Real.log z1)| := by ring_nf
      _ ≤ |T - M| + |M - Real.log z1| := abs_add_le _ _
      _ ≤ C2 + C1 := add_le_add h2 h1
      _ = C1 + C2 := add_comm _ _
  -- Combine everything.
  have hdiff :
      (∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e))) -
        (m : ℝ) * Real.log z1 =
      (m : ℝ) * (T - Real.log z1) - R - Real.log z1 * Real.log z2 := by
    linarith [hsum_full, hfloor_eq, hTR]
  rw [hdiff]
  calc |(m : ℝ) * (T - Real.log z1) - R - Real.log z1 * Real.log z2|
      ≤ |(m : ℝ) * (T - Real.log z1) - R| + |Real.log z1 * Real.log z2| := abs_sub _ _
    _ ≤ |(m : ℝ) * (T - Real.log z1)| + |R| + |Real.log z1 * Real.log z2| := by
        linarith [abs_sub ((m : ℝ) * (T - Real.log z1)) R]
    _ = (m : ℝ) * |T - Real.log z1| + |R| + |Real.log z1 * Real.log z2| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (m : ℝ) * (C1 + C2) + (m : ℝ) + (m : ℝ) := by
        have hmT : (m : ℝ) * |T - Real.log z1| ≤ (m : ℝ) * (C1 + C2) :=
          mul_le_mul_of_nonneg_left hT_bound (by positivity)
        linarith
    _ = (C1 + C2 + 2) * (m : ℝ) := by ring

/-- CONDITIONAL on vonMangoldt_sq_sum_asymp_t351,
vonMangoldt_upper_moebius_tail_asymp_t351 and
graham_upper_tail_bilinear_asymp_t351. Graham 1978 Theorem, Section 4 pages 90
to 93. Step 3 of graham_sieve_energy: bilinear asymptotic for truncated
logarithmic Moebius divisor sums when z2 <= m < z1 * z2, proved by divisor
switching with von Mangoldt cancellation. -/
theorem graham_bilinear_large_prod_t348 :
    ∃ C : ℝ, 0 < C ∧ ∀ z1 z2 : ℝ, 1 < z1 → z1 ≤ z2 → ∀ m : ℕ,
      z2 ≤ (m : ℝ) → (m : ℝ) < z1 * z2 →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
            (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
            (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e))) -
          (m : ℝ) * Real.log z1| ≤ C * (m : ℝ) := by
  obtain ⟨C1, hC1, hvm⟩ := vonMangoldt_sq_sum_asymp_t351
  obtain ⟨C2, hC2, hcross⟩ := vonMangoldt_upper_moebius_tail_asymp_t351
  obtain ⟨C3, hC3, htail⟩ := graham_upper_tail_bilinear_asymp_t351
  refine ⟨C1 + 2 * C2 + C3, by linarith, ?_⟩
  intro z1 z2 hz1 hz12 m hzm hmlt
  have hz2 : 1 < z2 := lt_of_lt_of_le hz1 hz12
  have hz1pos : 0 < z1 := by linarith
  have hz2pos : 0 < z2 := by linarith
  have hm2 : 2 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le hz2 hzm
    exact_mod_cast this
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  -- Expand Λ_{z1}(n) * Λ_{z2}(n) = (Λ(n) + R_{z1}(n)) * (Λ(n) + R_{z2}(n)).
  set S1 := ∑ n ∈ Icc 2 m, (ArithmeticFunction.vonMangoldt n) ^ 2
  set S2 := ∑ n ∈ Icc 2 m,
    ArithmeticFunction.vonMangoldt n *
      (∑ d ∈ n.divisors.filter (fun d : ℕ => z1 < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z1))
  set S3 := ∑ n ∈ Icc 2 m,
    ArithmeticFunction.vonMangoldt n *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => z2 < (e : ℝ)),
        (ArithmeticFunction.moebius e : ℝ) * Real.log ((e : ℝ) / z2))
  set S4 := ∑ n ∈ Icc 2 m,
    (∑ d ∈ n.divisors.filter (fun d : ℕ => z1 < (d : ℝ)),
      (ArithmeticFunction.moebius d : ℝ) * Real.log ((d : ℝ) / z1)) *
    (∑ e ∈ n.divisors.filter (fun e : ℕ => z2 < (e : ℝ)),
      (ArithmeticFunction.moebius e : ℝ) * Real.log ((e : ℝ) / z2))
  have hexpand :
      ∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z1),
          (ArithmeticFunction.moebius d : ℝ) * Real.log (z1 / d)) *
        (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z2),
          (ArithmeticFunction.moebius e : ℝ) * Real.log (z2 / e)) =
      S1 + S2 + S3 + S4 := by
    simp only [S1, S2, S3, S4]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_Icc] at hn
    rw [moebius_log_split_t351 hn.1 hz1pos, moebius_log_split_t351 hn.1 hz2pos]
    ring
  rw [hexpand]
  have hlog_id :
      (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) * Real.log ((m : ℝ) / z1) -
        (m : ℝ) * Real.log ((m : ℝ) / z2) + (m : ℝ) * Real.log ((m : ℝ) / z2) =
      (m : ℝ) * Real.log z1 := by
    rw [Real.log_div hmpos.ne' hz1pos.ne']
    ring
  have hrew :
      S1 + S2 + S3 + S4 - (m : ℝ) * Real.log z1 =
        (S1 - (m : ℝ) * Real.log (m : ℝ)) +
        (S2 + (m : ℝ) * Real.log ((m : ℝ) / z1)) +
        (S3 + (m : ℝ) * Real.log ((m : ℝ) / z2)) +
        (S4 - (m : ℝ) * Real.log ((m : ℝ) / z2)) := by
    linarith [hlog_id]
  rw [hrew]
  have hb1 := hvm m hm2
  have hb2 := hcross z1 hz1 m (hz12.trans hzm)
  have hb3 := hcross z2 hz2 m hzm
  have hb4 := htail z1 z2 hz1 hz12 m hzm hmlt
  calc |(S1 - (m : ℝ) * Real.log (m : ℝ)) +
        (S2 + (m : ℝ) * Real.log ((m : ℝ) / z1)) +
        (S3 + (m : ℝ) * Real.log ((m : ℝ) / z2)) +
        (S4 - (m : ℝ) * Real.log ((m : ℝ) / z2))|
      ≤ |(S1 - (m : ℝ) * Real.log (m : ℝ)) +
        (S2 + (m : ℝ) * Real.log ((m : ℝ) / z1)) +
        (S3 + (m : ℝ) * Real.log ((m : ℝ) / z2))| +
        |S4 - (m : ℝ) * Real.log ((m : ℝ) / z2)| := abs_add_le _ _
    _ ≤ |(S1 - (m : ℝ) * Real.log (m : ℝ)) +
        (S2 + (m : ℝ) * Real.log ((m : ℝ) / z1))| +
        |S3 + (m : ℝ) * Real.log ((m : ℝ) / z2)| +
        |S4 - (m : ℝ) * Real.log ((m : ℝ) / z2)| := by
          linarith [abs_add_le ((S1 - (m : ℝ) * Real.log (m : ℝ)) +
            (S2 + (m : ℝ) * Real.log ((m : ℝ) / z1)))
            (S3 + (m : ℝ) * Real.log ((m : ℝ) / z2))]
    _ ≤ |S1 - (m : ℝ) * Real.log (m : ℝ)| +
        |S2 + (m : ℝ) * Real.log ((m : ℝ) / z1)| +
        |S3 + (m : ℝ) * Real.log ((m : ℝ) / z2)| +
        |S4 - (m : ℝ) * Real.log ((m : ℝ) / z2)| := by
          linarith [abs_add_le (S1 - (m : ℝ) * Real.log (m : ℝ))
            (S2 + (m : ℝ) * Real.log ((m : ℝ) / z1))]
    _ ≤ C1 * (m : ℝ) + C2 * (m : ℝ) + C2 * (m : ℝ) + C3 * (m : ℝ) := by linarith
    _ = (C1 + 2 * C2 + C3) * (m : ℝ) := by ring

end LeanLab.LPZ2007.SplitDensity837
