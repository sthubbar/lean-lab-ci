/-
Split of the consecutive prime gap count statement in Statements.lean.
The twenty-eight rows of the count are divided into seven consecutive blocks
of four rows each. Each block is strictly weaker than the full claim, and the
assembly selects the block containing the row index k.
-/
import LeanLab.SteinStein1965.Statements
import LeanLab.Verifications.Top50.BitSieve

namespace LeanLab.SteinStein1965

open LeanLab.Verifications.Top50
open LeanLab.Verifications.Top50.Bits


open LeanLab.Verifications.Top50
open LeanLab.Verifications.Top50.Bits

private theorem noDivFrom_true_st4v8 (n : ℕ) :
    ∀ fuel d : ℕ, 1 ≤ fuel → 2 ≤ d → d + fuel > n + 1 →
      (∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n) →
      noDivFrom n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d hf; omega
  | succ f ih =>
    intro d hf hd hgt hnd
    by_cases h : n < d * d
    · rw [noDivFrom, if_pos h]
    · have hnd' : n % d ≠ 0 := by
        intro hz
        exact hnd d (le_refl d) (le_of_not_gt h) (Nat.dvd_of_mod_eq_zero hz)
      have hf' : 1 ≤ f := by
        have hn : n ≥ d := by
          have : d ≤ d * d := by nlinarith [hd]
          omega
        omega
      rw [noDivFrom, if_neg h, if_neg hnd']
      exact ih (d + 1) hf' (by omega) (by omega)
        (fun m hm hmm hdiv => hnd m (by omega) hmm hdiv)

private theorem primeB_true_of_prime_st4v8 {n : ℕ} (hp : n.Prime) : primeB n = true := by
  have h2 : 2 ≤ n := hp.two_le
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨h2, ?_⟩
  exact noDivFrom_true_st4v8 n n 2 (by omega) (by norm_num) (by omega)
    (fun m hm hmm hdiv => by
      rcases hp.eq_one_or_self_of_dvd m hdiv with h1 | h1
      · omega
      · subst h1; nlinarith)

private theorem primeB_iff_prime_st4v8 (n : ℕ) : primeB n = true ↔ n.Prime :=
  ⟨primeB_sound, primeB_true_of_prime_st4v8⟩

private theorem P10k_prime_st4v8 : ∀ q ∈ P10k, q.Prime := by
  have h : P10k.all (fun q => primeB q) = true := by decide +kernel
  intro q hq
  exact primeB_sound (List.all_eq_true.mp h q hq)

private theorem sieve_testBit_st4v8 (L : ℕ) :
    ∀ (D : List ℕ), (∀ d ∈ D, 1 ≤ d) → ∀ m,
      (sieve L D).testBit m = true → ∃ d ∈ D, d * d ≤ m ∧ d ∣ m := by
  intro D
  induction D with
  | nil => intro hD m h; simp [sieve] at h
  | cons a t ih =>
    intro hD m h
    simp only [sieve, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨hge, hbit⟩ := h1
      have ha1 : 1 ≤ a := hD a (List.mem_cons_self ..)
      rw [testBit_rep a ha1] at hbit
      obtain ⟨_, hdvd⟩ := hbit
      refine ⟨a, List.mem_cons_self .., hge, ?_⟩
      have := Nat.dvd_add hdvd (dvd_mul_right a a)
      rwa [Nat.sub_add_cancel hge] at this
    · obtain ⟨d, hd, hdd, hdiv⟩ := ih (fun e he => hD e (List.mem_cons_of_mem _ he)) m h2
      exact ⟨d, List.mem_cons_of_mem _ hd, hdd, hdiv⟩

private theorem pm_testBit_iff_st4v8 {L m : ℕ} (hL : L ≤ 10 ^ 8) :
    (pm L).testBit m = true ↔ m < L ∧ m.Prime := by
  constructor
  · intro h
    refine ⟨?_, prime_of_pm hL h⟩
    by_contra hm
    have hfalse : (pm L).testBit m = false := by
      unfold pm
      simp [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hm]
    rw [h] at hfalse
    simp at hfalse
  · rintro ⟨hmL, hp⟩
    have h2 : 2 ≤ m := hp.two_le
    have h3 : (3 : ℕ).testBit m = false := testBit_three_eq m h2
    have hD1 : ∀ d ∈ D L, 1 ≤ d := by
      intro d hd
      have hdP : d ∈ P10k := (List.mem_filter.mp hd).1
      exact (P10k_prime_st4v8 d hdP).one_lt.le
    have hsv : (sieve L (D L)).testBit m = false := by
      by_contra hne
      have htrue : (sieve L (D L)).testBit m = true := by
        cases hb : (sieve L (D L)).testBit m <;> simp_all
      obtain ⟨d, hd, hdd, hdiv⟩ := sieve_testBit_st4v8 L (D L) hD1 m htrue
      have hdP : d ∈ P10k := (List.mem_filter.mp hd).1
      have hdp : d.Prime := P10k_prime_st4v8 d hdP
      have hd2 : 2 ≤ d := hdp.two_le
      rcases hp.eq_one_or_self_of_dvd d hdiv with h1 | h1
      · omega
      · subst h1; nlinarith
    unfold pm
    simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,
      Nat.testBit_or, hmL, decide_true, Bool.true_and, h3, hsv, Bool.or_false]
    simp



private theorem geom_mul_st4v8 (m N : ℕ) (hm : 1 ≤ m) :
    (m - 1) * (∑ i ∈ Finset.range N, m ^ i) + 1 = m ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsplit : m * m ^ N = (m - 1) * m ^ N + m ^ N := by
        have hmul : m ^ N ≤ m * m ^ N := by
          calc m ^ N = m ^ N * 1 := by ring
            _ ≤ m ^ N * m := Nat.mul_le_mul_left _ hm
            _ = m * m ^ N := by ring
        rw [Nat.sub_mul]
        simp
        exact (Nat.sub_add_cancel hmul).symm
      have hpow : m ^ (N + 1) = m * m ^ N := by rw [pow_succ']
      calc (m - 1) * (∑ i ∈ Finset.range (N + 1), m ^ i) + 1
          = (m - 1) * (∑ i ∈ Finset.range N, m ^ i + m ^ N) + 1 := by
              rw [Finset.sum_range_succ]
        _ = (m - 1) * (∑ i ∈ Finset.range N, m ^ i) + (m - 1) * m ^ N + 1 := by ring
        _ = (m - 1) * (∑ i ∈ Finset.range N, m ^ i) + 1 + (m - 1) * m ^ N := by ring
        _ = m ^ N + (m - 1) * m ^ N := by rw [ih]
        _ = m * m ^ N := by rw [add_comm]; exact hsplit.symm
        _ = m ^ (N + 1) := hpow.symm

private theorem geom_div_st4v8 (m N : ℕ) (hm : 2 ≤ m) :
    (m ^ N - 1) / (m - 1) = ∑ i ∈ Finset.range N, m ^ i := by
  have hm1 : 1 ≤ m := by omega
  have h := geom_mul_st4v8 m N hm1
  have hpos : 0 < m - 1 := by omega
  have hden : (m ^ N - 1) = (m - 1) * (∑ i ∈ Finset.range N, m ^ i) := by omega
  rw [hden]
  exact Nat.mul_div_cancel_left _ hpos

private theorem mask_eq_sum_st4v8 (a N : ℕ) (ha : 1 ≤ a) :
    (2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1) =
      ∑ i ∈ Finset.range N, 2 ^ (2 * a * i) := by
  have hm2 : 2 ≤ 2 ^ (2 * a) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := geom_div_st4v8 (2 ^ (2 * a)) N hm2
  have hpN : 2 ^ (2 * a * N) = (2 ^ (2 * a)) ^ N := pow_mul 2 (2 * a) N
  have hq : (2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1) =
      ((2 ^ (2 * a)) ^ N - 1) / ((2 ^ (2 * a)) - 1) := by rw [hpN]
  rw [hq, h]
  apply Finset.sum_congr rfl
  intro i hi
  exact (pow_mul 2 (2 * a) i).symm

private theorem digit_geom_st4v8 (B C N j : ℕ) (hB : 2 ≤ B) (hC : C < B)
    (hj : j < N) :
    (C * (∑ i ∈ Finset.range N, B ^ i) / B ^ j) % B = C := by
  have hBpos : 0 < B := by omega
  have hsplit : (∑ i ∈ Finset.range N, B ^ i)
      = (∑ i ∈ Finset.range j, B ^ i) +
          B ^ j * (∑ k ∈ Finset.range (N - j), B ^ k) := by
    have hN : N = j + (N - j) := by omega
    conv_lhs => rw [hN]
    rw [Finset.sum_range_add]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact pow_add B j k
  have hlow : C * (∑ i ∈ Finset.range j, B ^ i) < B ^ j := by
    have hgeom := geom_mul_st4v8 B j (by omega)
    have hCle : C ≤ B - 1 := by omega
    have hle : C * (∑ i ∈ Finset.range j, B ^ i) ≤
        (B - 1) * (∑ i ∈ Finset.range j, B ^ i) :=
      Nat.mul_le_mul_right _ hCle
    omega
  have hEq : C * (∑ i ∈ Finset.range N, B ^ i)
      = C * (∑ i ∈ Finset.range j, B ^ i) +
          B ^ j * (C * (∑ k ∈ Finset.range (N - j), B ^ k)) := by
    rw [hsplit]; ring
  have hdiv : C * (∑ i ∈ Finset.range N, B ^ i) / B ^ j =
      C * (∑ k ∈ Finset.range (N - j), B ^ k) := by
    rw [hEq, Nat.add_mul_div_left _ _ (Nat.pow_pos hBpos)]
    rw [Nat.div_eq_of_lt hlow, zero_add]
  rw [hdiv]
  have hM : N - j = (N - j - 1) + 1 := by omega
  have hrest : (∑ k ∈ Finset.range (N - j), B ^ k)
      = 1 + B * (∑ k ∈ Finset.range (N - j - 1), B ^ k) := by
    conv_lhs => rw [hM]
    rw [Finset.sum_range_succ', add_comm]
    simp only [pow_zero]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    exact pow_succ' B k
  rw [hrest]
  have hring : C * (1 + B * (∑ k ∈ Finset.range (N - j - 1), B ^ k))
      = C + B * (C * (∑ k ∈ Finset.range (N - j - 1), B ^ k)) := by ring
  rw [hring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC]

private theorem mask_digit_st4v8 (a N j : ℕ) (ha : 1 ≤ a) (hj : j < N) :
    (((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a) = 2 ^ a - 1 := by
  have hq := mask_eq_sum_st4v8 a N ha
  rw [hq]
  have hsum : (∑ i ∈ Finset.range N, 2 ^ (2 * a * i))
      = ∑ i ∈ Finset.range N, (2 ^ (2 * a)) ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_mul]
  have hden : 2 ^ (2 * a * j) = (2 ^ (2 * a)) ^ j := by rw [pow_mul]
  rw [hsum, hden]
  have hB : 2 ≤ 2 ^ (2 * a) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC : 2 ^ a - 1 < 2 ^ (2 * a) := by
    have h1 : 2 ^ a ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ a ≥ 1 := Nat.one_le_pow a 2 (by norm_num)
    omega
  exact digit_geom_st4v8 (2 ^ (2 * a)) (2 ^ a - 1) N j hB hC hj


private theorem mod_pow_succ_st4v8 (B U k : ℕ) (hB : 0 < B) :
    U % B ^ (k + 1) = B ^ k * ((U / B ^ k) % B) + U % B ^ k := by
  set q := U / B ^ k
  set r := U % B ^ k
  set t := q % B
  have hBk : 0 < B ^ k := Nat.pow_pos hB
  have hr : r < B ^ k := Nat.mod_lt _ hBk
  have ht : t < B := Nat.mod_lt _ hB
  have hU : U = B ^ k * q + r := (Nat.div_add_mod U (B ^ k)).symm
  have hq : q = B * (q / B) + t := (Nat.div_add_mod q B).symm
  have hdiv : U / B ^ (k + 1) = q / B := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
  have hEq : U = B ^ (k + 1) * (U / B ^ (k + 1)) + (B ^ k * t + r) := by
    calc U = B ^ k * q + r := hU
      _ = B ^ k * (B * (q / B) + t) + r := by conv_lhs => rw [hq]
      _ = B ^ k * B * (q / B) + (B ^ k * t + r) := by ring
      _ = B ^ (k + 1) * (U / B ^ (k + 1)) + (B ^ k * t + r) := by rw [hdiv, pow_succ]
  have htail : B ^ k * t + r < B ^ (k + 1) := by
    have hr1 : r + 1 ≤ B ^ k := hr
    have h1 : B ^ k * t + r + 1 ≤ B ^ k * t + B ^ k := by omega
    have h2 : B ^ k * t + B ^ k = B ^ k * (t + 1) := by ring
    have h3 : t + 1 ≤ B := by omega
    have h4 : B ^ k * (t + 1) ≤ B ^ k * B := Nat.mul_le_mul_left _ h3
    rw [pow_succ]
    omega
  rw [hEq, mul_comm (B ^ (k + 1)) (U / B ^ (k + 1))]
  exact Nat.mul_add_mod_of_lt htail

private theorem mod_mul_pow_split_st4v8 (a n : ℕ) :
    n % (2 ^ a * 2 ^ a) = n % 2 ^ a + 2 ^ a * ((n / 2 ^ a) % 2 ^ a) := by
  have hB : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
  set q := n / 2 ^ a
  set r := n % 2 ^ a
  set t := q % 2 ^ a
  set s := q / 2 ^ a
  have hr : r < 2 ^ a := Nat.mod_lt _ hB
  have ht : t < 2 ^ a := Nat.mod_lt _ hB
  have hq : q = 2 ^ a * s + t := (Nat.div_add_mod q (2 ^ a)).symm
  have hn : n = 2 ^ a * q + r := (Nat.div_add_mod n (2 ^ a)).symm
  have htail : r + 2 ^ a * t < 2 ^ a * 2 ^ a := by
    have hr1 : r + 1 ≤ 2 ^ a := hr
    have h1 : 2 ^ a * t + r + 1 ≤ 2 ^ a * t + 2 ^ a := by omega
    have h2 : 2 ^ a * t + 2 ^ a = 2 ^ a * (t + 1) := by ring
    have h3 : t + 1 ≤ 2 ^ a := by omega
    have h4 : 2 ^ a * (t + 1) ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul_left _ h3
    omega
  have hEq : n = 2 ^ a * 2 ^ a * s + (r + 2 ^ a * t) := by
    rw [hn, hq]
    ring
  rw [hEq]
  have hmod : (2 ^ a * 2 ^ a * s + (r + 2 ^ a * t)) % (2 ^ a * 2 ^ a) = r + 2 ^ a * t := by
    rw [Nat.mul_comm (2 ^ a * 2 ^ a) s]
    exact Nat.mul_add_mod_of_lt htail
  rw [hmod]

private theorem mod_mul_pow_split2_st4v8 (a n : ℕ) :
    n % 2 ^ (2 * a) = n % 2 ^ a + 2 ^ a * ((n / 2 ^ a) % 2 ^ a) := by
  have hpow : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by
    rw [show 2 * a = a + a by omega, pow_add]
  simpa [hpow] using mod_mul_pow_split_st4v8 a n

private theorem mod_add_bound_st4v8 (B C N U V j : ℕ) (hB : 2 ≤ B) (hC2 : 2 * C ≤ B)
    (hU : ∀ i < N, (U / B ^ i) % B < C)
    (hV : ∀ i < N, (V / B ^ i) % B < C) (hj : j ≤ N) :
    U % B ^ j + V % B ^ j < B ^ j := by
  have hBpos : 0 < B := by omega
  induction j with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
      have hklt : k < N := by omega
      have ihk := ih (by omega)
      rw [mod_pow_succ_st4v8 B U k hBpos, mod_pow_succ_st4v8 B V k hBpos]
      have hdu := hU k hklt
      have hdv := hV k hklt
      have hsum : ((U / B ^ k) % B) + ((V / B ^ k) % B) ≤ B - 1 := by
        have h1 : ((U / B ^ k) % B) + 1 ≤ C := hdu
        have h2 : ((V / B ^ k) % B) + 1 ≤ C := hdv
        omega
      have hmain : B ^ k * (((U / B ^ k) % B) + ((V / B ^ k) % B)) ≤
          B ^ k * (B - 1) := Nat.mul_le_mul_left _ hsum
      have hlow : U % B ^ k + V % B ^ k ≤ B ^ k - 1 := by
        have h1 : U % B ^ k + V % B ^ k + 1 ≤ B ^ k := ihk
        omega
      calc B ^ k * ((U / B ^ k) % B) + U % B ^ k +
            (B ^ k * ((V / B ^ k) % B) + V % B ^ k)
          = B ^ k * (((U / B ^ k) % B) + ((V / B ^ k) % B)) +
              (U % B ^ k + V % B ^ k) := by ring
        _ ≤ B ^ k * (B - 1) + (B ^ k - 1) := Nat.add_le_add hmain hlow
        _ < B ^ k * B := by
            have hkB : 1 ≤ B ^ k := Nat.one_le_pow k B (by omega)
            have h1 : B ^ k * (B - 1) = B ^ k * B - B ^ k := by
              rw [Nat.mul_sub_left_distrib]
              simp
            have hX : 1 ≤ B ^ k * B := by
              simpa using Nat.mul_le_mul hkB (by omega : 1 ≤ B)
            have hPX : B ^ k ≤ B ^ k * B := by
              calc B ^ k = B ^ k * 1 := by ring
                _ ≤ B ^ k * B := Nat.mul_le_mul_left _ (by omega)
            have hcalc : B ^ k * (B - 1) + (B ^ k - 1) = B ^ k * B - 1 := by omega
            rw [hcalc]
            omega

private theorem digit_add_st4v8 (B C N U V j : ℕ) (hB : 2 ≤ B) (hC2 : 2 * C ≤ B)
    (hU : ∀ i < N, (U / B ^ i) % B < C)
    (hV : ∀ i < N, (V / B ^ i) % B < C) (hj : j < N) :
    ((U + V) / B ^ j) % B =
      (U / B ^ j) % B + (V / B ^ j) % B := by
  have hlow := mod_add_bound_st4v8 B C N U V j hB hC2 hU hV (le_of_lt hj)
  have hdiv := Nat.add_div_eq_of_add_mod_lt (a := U) (b := V) (c := B ^ j) hlow
  rw [hdiv, Nat.add_mod]
  have hsumlt : (U / B ^ j) % B + (V / B ^ j) % B < B := by
    have hdu := hU j hj
    have hdv := hV j hj
    omega
  rw [Nat.mod_eq_of_lt hsumlt]

private theorem div_mod_pow_st4v8 (M a : ℕ) :
    (M / 2 ^ a) % 2 ^ a = (M % 2 ^ (2 * a)) / 2 ^ a := by
  have hB : 0 < 2 ^ a := Nat.pow_pos (by norm_num)
  have hsq : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by
    rw [show 2 * a = a + a by omega, pow_add]
  rw [hsq]
  set q := M / (2 ^ a * 2 ^ a)
  set r := M % (2 ^ a * 2 ^ a)
  have hr : r < 2 ^ a * 2 ^ a := Nat.mod_lt _ (by positivity)
  have hM : M = 2 ^ a * 2 ^ a * q + r := (Nat.div_add_mod M (2 ^ a * 2 ^ a)).symm
  rw [hM]
  have hdiv : (2 ^ a * 2 ^ a * q + r) / 2 ^ a = 2 ^ a * q + r / 2 ^ a := by
    rw [show 2 ^ a * 2 ^ a * q = 2 ^ a * (2 ^ a * q) by ring]
    exact Nat.mul_add_div hB (2 ^ a * q) r
  rw [hdiv]
  have hrdiv : r / 2 ^ a < 2 ^ a := by
    rw [Nat.div_lt_iff_lt_mul hB]
    nlinarith
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrdiv]

private theorem and_mask_low_st4v8 (a N z j : ℕ) (ha : 1 ≤ a) (hj : j < N) :
    (((z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j)) % 2 ^ a) = (z / 2 ^ (2 * a * j)) % 2 ^ a := by
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]
  have hmd := mask_digit_st4v8 a N j ha hj
  have hdvd : 2 ^ a ∣ 2 ^ (2 * a) := by
    refine ⟨2 ^ a, ?_⟩
    rw [← pow_add]
    congr 1
    omega
  have hma : (((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) /
      2 ^ (2 * a * j)) % 2 ^ a = 2 ^ a - 1 := by
    rw [← Nat.mod_mod_of_dvd _ hdvd, hmd]
    exact Nat.mod_eq_of_lt (by have := Nat.one_le_pow a 2 (by norm_num); omega)
  rw [hma, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem and_mask_high_st4v8 (a N z j : ℕ) (ha : 1 ≤ a) (hj : j < N) :
    (((z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j + a)) % 2 ^ a) = 0 := by
  rw [pow_add]
  rw [← Nat.div_div_eq_div_mul]
  rw [Nat.and_div_two_pow]
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]
  have hmd := mask_digit_st4v8 a N j ha hj
  have h0 : ((((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) /
      2 ^ (2 * a * j)) / 2 ^ a) % 2 ^ a = 0 := by
    rw [div_mod_pow_st4v8, hmd]
    have hlt : 2 ^ a - 1 < 2 ^ a := by have := Nat.one_le_pow a 2 (by norm_num); omega
    rw [Nat.div_eq_of_lt hlt]
  rw [h0, Nat.and_zero]

private theorem and_mask_block_st4v8 (a N z j : ℕ) (ha : 1 ≤ a) (hj : j < N) :
    (((z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a)) = (z / 2 ^ (2 * a * j)) % 2 ^ a := by
  have hlow := and_mask_low_st4v8 a N z j ha hj
  have hhigh := and_mask_high_st4v8 a N z j ha hj
  have hpow : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by
    rw [show 2 * a = a + a by omega, pow_add]
  have houter := mod_mul_pow_split2_st4v8 a
    (((z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) / 2 ^ (2 * a * j)))
  rw [houter]
  have hdiv : (((z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j)) / 2 ^ a) % 2 ^ a = 0 := by
    have hk : 2 ^ (2 * a * j) * 2 ^ a = 2 ^ (2 * a * j + a) := by rw [pow_add]
    rw [Nat.div_div_eq_div_mul, hk]
    exact hhigh
  rw [hdiv, hlow]
  ring


private theorem shift_div_block_st4v8 (a y j : ℕ) :
    (((y >>> a) / 2 ^ (2 * a * j)) % 2 ^ a) =
      ((y / 2 ^ (2 * a * j + a)) % 2 ^ a) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  have he : a + 2 * a * j = 2 * a * j + a := by omega
  rw [he]

private theorem and_shift_block_st4v8 (a N y j : ℕ) (ha : 1 ≤ a) (hj : j < N) :
    ((((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a)) =
      ((y / 2 ^ (2 * a * j + a)) % 2 ^ a) := by
  rw [and_mask_block_st4v8 a N (y >>> a) j ha hj]
  exact shift_div_block_st4v8 a y j

private theorem swar_step_digit_st4v8 (a N y j : ℕ) (ha : 1 ≤ a) (hj : j < N) :
    ((((y &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)))) +
        ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a)) =
      ((y / 2 ^ (2 * a * j)) % 2 ^ a) + ((y / 2 ^ (2 * a * j + a)) % 2 ^ a) := by
  set B := 2 ^ (2 * a)
  set C := 2 ^ a
  set M := (2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))
  set U := y &&& M
  set V := (y >>> a) &&& M
  have hB : 2 ≤ B := by
    have : 2 = 2 ^ 1 := by norm_num
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC2 : 2 * C ≤ B := by
    have h1 : 2 * C = 2 ^ (a + 1) := by rw [pow_succ']
    have hB' : B = 2 ^ (2 * a) := rfl
    rw [h1, hB']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hU : ∀ i < N, (U / B ^ i) % B < C := by
    intro i hi
    have h := and_mask_block_st4v8 a N y i ha hi
    have hBi : B ^ i = 2 ^ (2 * a * i) := by
      show (2 ^ (2 * a)) ^ i = 2 ^ (2 * a * i)
      exact (pow_mul 2 (2 * a) i).symm
    have hval : (U / 2 ^ (2 * a * i)) % 2 ^ (2 * a) = y / 2 ^ (2 * a * i) % 2 ^ a := by
      simpa [U, M, B] using h
    rw [hBi, show B = 2 ^ (2 * a) by rfl, show C = 2 ^ a by rfl, hval]
    exact Nat.mod_lt _ (by positivity)
  have hV : ∀ i < N, (V / B ^ i) % B < C := by
    intro i hi
    have h := and_shift_block_st4v8 a N y i ha hi
    have hBi : B ^ i = 2 ^ (2 * a * i) := by
      show (2 ^ (2 * a)) ^ i = 2 ^ (2 * a * i)
      exact (pow_mul 2 (2 * a) i).symm
    have hval : (V / 2 ^ (2 * a * i)) % 2 ^ (2 * a) = y / 2 ^ (2 * a * i + a) % 2 ^ a := by
      simpa [V, M, B] using h
    rw [hBi, show B = 2 ^ (2 * a) by rfl, show C = 2 ^ a by rfl, hval]
    exact Nat.mod_lt _ (by positivity)
  have hBj : B ^ j = 2 ^ (2 * a * j) := by
    show (2 ^ (2 * a)) ^ j = 2 ^ (2 * a * j)
    exact (pow_mul 2 (2 * a) j).symm
  have hsol : ((U + V) / 2 ^ (2 * a * j)) % 2 ^ (2 * a) =
      (U / 2 ^ (2 * a * j)) % 2 ^ (2 * a) + (V / 2 ^ (2 * a * j)) % 2 ^ (2 * a) := by
    have h := digit_add_st4v8 B C N U V j hB hC2 hU hV hj
    have hBv : B = 2 ^ (2 * a) := rfl
    rw [hBv, hBj] at h
    exact h
  rw [hsol]
  have hUj : (U / 2 ^ (2 * a * j)) % 2 ^ (2 * a) = y / 2 ^ (2 * a * j) % 2 ^ a := by
    have h := and_mask_block_st4v8 a N y j ha hj
    have hUe : U = y &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) := rfl
    rw [hUe]
    exact h
  have hVj : (V / 2 ^ (2 * a * j)) % 2 ^ (2 * a) = y / 2 ^ (2 * a * j + a) % 2 ^ a := by
    have h := and_shift_block_st4v8 a N y j ha hj
    have hVe : V = (y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) := rfl
    rw [hVe]
    exact h
  rw [hUj, hVj]


private theorem range_filter_split_st4v8 (m n : ℕ) (P : ℕ → Bool) :
    ((List.range (m + n)).filter P).length =
      ((List.range m).filter P).length +
      ((List.range n).filter (fun t => P (m + t))).length := by
  rw [List.range_add]
  rw [List.filter_append, List.length_append]
  congr 1
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  rfl

private theorem mod_two_eq_testBit_st4v8 (x i : ℕ) :
    (x / 2 ^ i) % 2 = if x.testBit i then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : x / 2 ^ i % 2 = 1
  · simp [h]
  · have hlt : x / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have h0 : x / 2 ^ i % 2 = 0 := by omega
    simp [h, h0]

private theorem mask_lt_pow_st4v8 (a N : ℕ) (ha : 1 ≤ a) :
    (2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1)) < 2 ^ (2 * a * N) := by
  have hq := mask_eq_sum_st4v8 a N ha
  rw [hq]
  have hB : 2 ^ a ≤ 2 ^ (2 * a) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2a : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by norm_num)
  have hmul : (2 ^ a - 1) * (∑ i ∈ Finset.range N, 2 ^ (2 * a * i)) ≤
      (2 ^ (2 * a) - 1) * (∑ i ∈ Finset.range N, 2 ^ (2 * a * i)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hgeom := geom_mul_st4v8 (2 ^ (2 * a)) N (by omega)
  have hpow : (2 ^ (2 * a)) ^ N = 2 ^ (2 * a * N) := (pow_mul 2 (2 * a) N).symm
  rw [hpow] at hgeom
  have hsum : (∑ i ∈ Finset.range N, (2 ^ (2 * a)) ^ i) =
      ∑ i ∈ Finset.range N, 2 ^ (2 * a * i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (pow_mul 2 (2 * a) i).symm
  rw [hsum] at hgeom
  calc (2 ^ a - 1) * (∑ i ∈ Finset.range N, 2 ^ (2 * a * i))
      ≤ (2 ^ (2 * a) - 1) * (∑ i ∈ Finset.range N, 2 ^ (2 * a * i)) := hmul
    _ < (2 ^ (2 * a) - 1) * (∑ i ∈ Finset.range N, 2 ^ (2 * a * i)) + 1 := by omega
    _ = 2 ^ (2 * a * N) := hgeom

private theorem add_lt_pow_st4v8 (B C N U V : ℕ) (hB : 2 ≤ B) (hN : 0 < N) (hC2 : 2 * C ≤ B)
    (hU : ∀ i < N, (U / B ^ i) % B < C)
    (hV : ∀ i < N, (V / B ^ i) % B < C)
    (hUle : U < B ^ N) (hVle : V < B ^ N) :
    U + V < B ^ N := by
  have hBpos : 0 < B := by omega
  have hNdec : N = (N - 1) + 1 := by omega
  have hUeq : U = B ^ (N - 1) * ((U / B ^ (N - 1)) % B) + U % B ^ (N - 1) := by
    have h := mod_pow_succ_st4v8 B U (N - 1) hBpos
    rw [show N - 1 + 1 = N by omega] at h
    rw [Nat.mod_eq_of_lt hUle] at h
    exact h
  have hVeq : V = B ^ (N - 1) * ((V / B ^ (N - 1)) % B) + V % B ^ (N - 1) := by
    have h := mod_pow_succ_st4v8 B V (N - 1) hBpos
    rw [show N - 1 + 1 = N by omega] at h
    rw [Nat.mod_eq_of_lt hVle] at h
    exact h
  have hdsum : ((U / B ^ (N - 1)) % B) + ((V / B ^ (N - 1)) % B) ≤ B - 1 := by
    have h1 := hU (N - 1) (by omega)
    have h2 := hV (N - 1) (by omega)
    omega
  have hlow := mod_add_bound_st4v8 B C N U V (N - 1) hB hC2 hU hV (by omega)
  have hlowerle : U % B ^ (N - 1) + V % B ^ (N - 1) ≤ B ^ (N - 1) - 1 := by omega
  have hmain : B ^ (N - 1) * (((U / B ^ (N - 1)) % B) + ((V / B ^ (N - 1)) % B)) ≤
      B ^ (N - 1) * (B - 1) := Nat.mul_le_mul_left _ hdsum
  have hsub : B ^ (N - 1) * (B - 1) = B ^ (N - 1) * B - B ^ (N - 1) := by
    rw [Nat.mul_sub_left_distrib]
    simp
  have hk : 1 ≤ B ^ (N - 1) := Nat.one_le_pow (N - 1) B (by omega)
  have hNpow : B ^ N = B ^ (N - 1) * B := by
    conv_lhs => rw [hNdec]
    rw [pow_succ]
  rw [hNpow]
  calc U + V = B ^ (N - 1) * (((U / B ^ (N - 1)) % B) + ((V / B ^ (N - 1)) % B)) +
        (U % B ^ (N - 1) + V % B ^ (N - 1)) := by
          conv_lhs => rw [hUeq, hVeq]
          ring_nf
    _ ≤ B ^ (N - 1) * (B - 1) + (B ^ (N - 1) - 1) := Nat.add_le_add hmain hlowerle
    _ < B ^ (N - 1) * B := by
        have hPX : B ^ (N - 1) ≤ B ^ (N - 1) * B := by
          calc B ^ (N - 1) = B ^ (N - 1) * 1 := by ring
            _ ≤ B ^ (N - 1) * B := Nat.mul_le_mul_left _ (by omega)
        have hX : 1 ≤ B ^ (N - 1) * B := by
          simpa using Nat.mul_le_mul hk (by omega : 1 ≤ B)
        have hcalc : B ^ (N - 1) * (B - 1) + (B ^ (N - 1) - 1) = B ^ (N - 1) * B - 1 := by omega
        rw [hcalc]
        omega

private theorem and_lt_pow_st4v8 (a N z : ℕ) (ha : 1 ≤ a) :
    z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) < 2 ^ (2 * a * N) := by
  have hle : z &&& ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) ≤
      ((2 ^ a - 1) * ((2 ^ (2 * a * N) - 1) / (2 ^ (2 * a) - 1))) := Nat.and_le_right
  exact lt_of_le_of_lt hle (mask_lt_pow_st4v8 a N ha)


private theorem mask_lt_pow_W_st4v8 (a N : ℕ) (ha : 1 ≤ a) (hNW : 2 * a * N = 2 ^ 20) :
    (2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)) < 2 ^ (2 ^ 20) := by
  have h := mask_lt_pow_st4v8 a N ha
  rw [hNW] at h
  exact h

private theorem and_mask_block_W_st4v8 (a N z j : ℕ) (ha : 1 ≤ a)
    (hNW : 2 * a * N = 2 ^ 20) (hj : j < N) :
    (((z &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a)) = (z / 2 ^ (2 * a * j)) % 2 ^ a := by
  have h := and_mask_block_st4v8 a N z j ha hj
  rw [hNW] at h
  exact h

private theorem and_shift_block_W_st4v8 (a N y j : ℕ) (ha : 1 ≤ a)
    (hNW : 2 * a * N = 2 ^ 20) (hj : j < N) :
    ((((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a)) =
      ((y / 2 ^ (2 * a * j + a)) % 2 ^ a) := by
  rw [and_mask_block_W_st4v8 a N (y >>> a) j ha hNW hj]
  exact shift_div_block_st4v8 a y j

private theorem swar_step_digit_W_st4v8 (a N y j : ℕ) (ha : 1 ≤ a)
    (hNW : 2 * a * N = 2 ^ 20) (hj : j < N) :
    ((((y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) +
        ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1))))) /
        2 ^ (2 * a * j)) % 2 ^ (2 * a)) =
      ((y / 2 ^ (2 * a * j)) % 2 ^ a) + ((y / 2 ^ (2 * a * j + a)) % 2 ^ a) := by
  have h := swar_step_digit_st4v8 a N y j ha hj
  rw [hNW] at h
  exact h

private theorem swar_step_inv_st4v8 (w N x y0 : ℕ)
    (hw : 1 ≤ w) (hN : 1 ≤ N) (hNW : 2 * w * N = 2 ^ 20)
    (hy0lt : y0 < 2 ^ (2 ^ 20))
    (hy0inv : ∀ i < 2 * N,
      (y0 / 2 ^ (w * i)) % 2 ^ w =
        ((List.range w).filter (fun t => x.testBit (w * i + t))).length) :
    (((y0 &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1)))) + ((y0 >>> w) &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1))))) < 2 ^ (2 ^ 20) ∧
      ∀ i < N,
        ((((y0 &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1)))) + ((y0 >>> w) &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1))))) / 2 ^ (2 * w * i)) % 2 ^ (2 * w)) =
          ((List.range (2 * w)).filter (fun t => x.testBit (2 * w * i + t))).length) := by
  set B := 2 ^ (2 * w)
  set C := 2 ^ w
  set M := ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1)))
  set U := y0 &&& M
  set V := (y0 >>> w) &&& M
  have h2w : 2 ≤ B := by
    have : 2 = 2 ^ 1 := by norm_num
    rw [this]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hC2 : 2 * C ≤ B := by
    have h1 : 2 * C = 2 ^ (w + 1) := by rw [pow_succ']
    have hB' : B = 2 ^ (2 * w) := rfl
    rw [h1, hB']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hMlt : M < 2 ^ (2 ^ 20) := by
    have := mask_lt_pow_W_st4v8 w N hw hNW
    simpa [M] using this
  have hUlt : U < 2 ^ (2 ^ 20) := Nat.and_lt_two_pow y0 hMlt
  have hVlt : V < 2 ^ (2 ^ 20) := by
    exact Nat.and_lt_two_pow (y0 >>> w) hMlt
  have hUdig : ∀ i < N, (U / B ^ i) % B < C := by
    intro i hi
    have h := and_mask_block_W_st4v8 w N y0 i hw hNW hi
    have hbi : B ^ i = 2 ^ (2 * w * i) := by
      show (2 ^ (2 * w)) ^ i = 2 ^ (2 * w * i)
      exact (pow_mul 2 (2 * w) i).symm
    have hBval : B = 2 ^ (2 * w) := rfl
    have hCval : C = 2 ^ w := rfl
    have hUdef : U = y0 &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1))) := rfl
    rw [hbi, hBval, hCval, hUdef, h]
    exact Nat.mod_lt _ (by positivity)
  have hVdig : ∀ i < N, (V / B ^ i) % B < C := by
    intro i hi
    have h := and_shift_block_W_st4v8 w N y0 i hw hNW hi
    have hbi : B ^ i = 2 ^ (2 * w * i) := by
      show (2 ^ (2 * w)) ^ i = 2 ^ (2 * w * i)
      exact (pow_mul 2 (2 * w) i).symm
    have hBval : B = 2 ^ (2 * w) := rfl
    have hCval : C = 2 ^ w := rfl
    have hVdef : V = (y0 >>> w) &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1))) := rfl
    rw [hbi, hBval, hCval, hVdef, h]
    exact Nat.mod_lt _ (by positivity)
  have hBN : B ^ N = 2 ^ (2 ^ 20) := by
    show (2 ^ (2 * w)) ^ N = 2 ^ (2 ^ 20)
    rw [show (2 ^ (2 * w)) ^ N = 2 ^ (2 * w * N) from (pow_mul 2 (2 * w) N).symm]
    rw [hNW]
  constructor
  · have hadd := add_lt_pow_st4v8 B C N U V h2w (by omega) hC2 hUdig hVdig
      (by rw [hBN]; exact hUlt) (by rw [hBN]; exact hVlt)
    rw [hBN] at hadd
    simpa [U, V, M] using hadd
  · intro i hi
    have hbi : B ^ i = 2 ^ (2 * w * i) := by
      show (2 ^ (2 * w)) ^ i = 2 ^ (2 * w * i)
      exact (pow_mul 2 (2 * w) i).symm
    have hBval : B = 2 ^ (2 * w) := rfl
    have hstep := digit_add_st4v8 B C N U V i h2w hC2 hUdig hVdig hi
    have hstep' : ((U + V) / 2 ^ (2 * w * i)) % 2 ^ (2 * w) =
        (U / 2 ^ (2 * w * i)) % 2 ^ (2 * w) + (V / 2 ^ (2 * w * i)) % 2 ^ (2 * w) := by
      rw [hBval, hbi] at hstep
      exact hstep
    rw [hstep']
    have hUeq' : (U / 2 ^ (2 * w * i)) % 2 ^ (2 * w) =
        y0 / 2 ^ (2 * w * i) % 2 ^ w := by
      have h := and_mask_block_W_st4v8 w N y0 i hw hNW hi
      rw [show U = y0 &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1))) from rfl]
      exact h
    have hVeq' : (V / 2 ^ (2 * w * i)) % 2 ^ (2 * w) =
        y0 / 2 ^ (2 * w * i + w) % 2 ^ w := by
      have h := and_shift_block_W_st4v8 w N y0 i hw hNW hi
      rw [show V = (y0 >>> w) &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1))) from rfl]
      exact h
    rw [hUeq', hVeq']
    have h2i : 2 * i < 2 * N := by omega
    have h2i1 : 2 * i + 1 < 2 * N := by omega
    have hi0 := hy0inv (2 * i) h2i
    have hi1 := hy0inv (2 * i + 1) h2i1
    have hExp0 : w * (2 * i) = 2 * w * i := by ring
    have hExp1 : w * (2 * i + 1) = 2 * w * i + w := by ring
    rw [hExp0] at hi0
    rw [hExp1] at hi1
    have hCw : C = 2 ^ w := rfl
    rw [hCw] at hi0 hi1
    rw [hi0, hi1]
    have hsplit := range_filter_split_st4v8 w w (fun t => x.testBit (2 * w * i + t))
    have hcong : (List.filter (fun t => x.testBit (2 * w * i + w + t)) (List.range w)).length =
        (List.filter (fun t => x.testBit (2 * w * i + (w + t))) (List.range w)).length := by
      apply congrArg List.length
      apply List.filter_congr
      intro t ht
      congr 1
      omega
    rw [hcong, ← hsplit]
    rw [show w + w = 2 * w by omega]

private theorem swar_inv_st4v8 (x : ℕ) (hx : x < 2 ^ (2 ^ 20))
    (F : ℕ → ℕ → ℕ)
    (hF : F = (fun y a => (y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) + ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))))) :
    ∀ k ≤ 20, ∀ y : ℕ,
      y = List.foldl F x ((List.range k).map (fun j => 2 ^ j)) →
      y < 2 ^ (2 ^ 20) ∧
      ∀ i < 2 ^ (20 - k),
        (y / 2 ^ (2 ^ k * i)) % 2 ^ (2 ^ k) =
          ((List.range (2 ^ k)).filter (fun t => x.testBit (2 ^ k * i + t))).length := by
  intro k hk
  induction k with
  | zero =>
      intro y hy
      simp only [List.range_zero, List.map_nil, List.foldl_nil] at hy ⊢
      rw [hy]
      constructor
      · exact hx
      · intro i hi
        have hmod := mod_two_eq_testBit_st4v8 x i
        simp only [Nat.sub_zero, pow_zero, one_mul] at hmod hi ⊢
        have htwo : (2 : ℕ) ^ 1 = 2 := by norm_num
        rw [htwo, hmod]
        have hlist : (List.filter (fun t => x.testBit (i + t)) [0]).length =
            (if x.testBit i = true then 1 else 0) := by
          by_cases hb : x.testBit i = true
          · simp [hb]
          · cases hval : x.testBit i <;> simp_all
        exact hlist.symm
  | succ k ih =>
      intro y hy
      have hk20 : k < 20 := by omega
      set w := 2 ^ k with hwdef
      set y0 := List.foldl F x ((List.range k).map (fun j => 2 ^ j)) with hy0
      have h0 := ih (by omega) y0 rfl
      obtain ⟨hy0lt, hy0inv⟩ := h0
      have hy_eq : y = F y0 w := by
        rw [hy, hy0]
        simp only [hwdef, List.range_succ, List.map_append, List.map_singleton,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hF] at hy_eq
      dsimp only at hy_eq
      have h2w_k : 2 * w = 2 ^ (k + 1) := by
        rw [hwdef, pow_succ']
      have hNW : 2 * w * 2 ^ (19 - k) = 2 ^ 20 := by
        rw [show 2 * w = 2 ^ (k + 1) by exact h2w_k]
        rw [← pow_add]
        congr 1
        omega
      have hw1 : 1 ≤ w := by
        rw [hwdef]
        exact Nat.one_le_pow k 2 (by norm_num)
      have h2N : 2 * 2 ^ (19 - k) = 2 ^ (20 - k) := by
        rw [← pow_succ']
        congr 1
        omega
      have hy0inv' : ∀ i < 2 * 2 ^ (19 - k),
          (y0 / 2 ^ (w * i)) % 2 ^ w =
            ((List.range w).filter (fun t => x.testBit (w * i + t))).length := by
        intro i hi
        have hi' : i < 2 ^ (20 - k) := by rw [← h2N]; exact hi
        exact hy0inv i hi'
      have hstep := swar_step_inv_st4v8 w (2 ^ (19 - k)) x y0 hw1 (Nat.one_le_pow _ 2 (by norm_num)) hNW
        hy0lt hy0inv'
      have hy_eq' : y = (y0 &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1)))) + ((y0 >>> w) &&& ((2 ^ w - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * w) - 1)))) := by
        simpa using hy_eq
      constructor
      · rw [hy_eq']; exact hstep.1
      · intro i hi
        have hi' : i < 2 ^ (19 - k) := by
          have : 20 - (k + 1) = 19 - k := by omega
          rw [this] at hi
          exact hi
        have hs := hstep.2 i hi'
        have h2w_k' : 2 ^ (k + 1) = 2 * w := h2w_k.symm
        rw [hy_eq']
        simpa [h2w_k', hwdef] using hs

private theorem swar_count_st4v8 (x : ℕ) (hx : x < 2 ^ (2 ^ 20)) :
    ((List.range (2 ^ 20)).filter (fun i => x.testBit i)).length =
      List.foldl (fun y a => (y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) + ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1))))) x ((List.range 20).map (fun j => 2 ^ j)) := by
  let F : ℕ → ℕ → ℕ := (fun y a => (y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) + ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))))
  have hF : F = (fun y a => (y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) + ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1))))) := rfl
  set y := List.foldl F x ((List.range 20).map (fun j => 2 ^ j)) with hy
  have hinv := swar_inv_st4v8 x hx F hF 20 (le_refl 20) y hy
  obtain ⟨hb, hi⟩ := hinv
  have h0 := hi 0 (by norm_num)
  have h0' : y % 2 ^ (2 ^ 20) = ((List.range (2 ^ 20)).filter (fun t => x.testBit t)).length := by
    simpa using h0
  have hye : y % 2 ^ (2 ^ 20) = y := Nat.mod_eq_of_lt hb
  rw [hye] at h0'
  exact h0'.symm



private theorem bool_eq_of_true_iff_st4v8 (a b : Bool) (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem range_filter_split_st4v8b (m n : ℕ) (P : ℕ → Bool) :
    ((List.range (m + n)).filter P).length =
      ((List.range m).filter P).length +
      ((List.range n).filter (fun t => P (m + t))).length := by
  rw [List.range_add]
  rw [List.filter_append, List.length_append]
  congr 1
  rw [List.filter_map, List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro t ht
  rfl

private theorem fold_range_or_testBit_st4v8 (P n i : ℕ) :
    ((List.range n).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0).testBit i = true ↔
      ∃ k < n, P.testBit (i + k + 1) = true := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set old := (List.range n).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0 with hold
      have hbit : ((old ||| (P >>> (n + 1))).testBit i = true) ↔
          old.testBit i = true ∨ P.testBit (i + n + 1) = true := by
        rw [Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by rwa [show n + 1 + i = i + n + 1 by omega] at h)
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by rwa [show i + n + 1 = n + 1 + i by omega] at h)
      rw [hbit, ih]
      constructor
      · rintro (⟨k, hk, hv⟩ | hv)
        · exact ⟨k, by omega, hv⟩
        · exact ⟨n, by omega, by simpa [Nat.add_assoc] using hv⟩
      · rintro ⟨k, hk, hv⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ⟨k, hlt, hv⟩
        · exact Or.inr (by simpa [Nat.add_assoc] using hv)

private theorem gapmask_testBit_st4v8 (P g i : ℕ) (hi : i < 2 ^ 20) :
    ((P &&& (P >>> g) &&& ((2 ^ (2 ^ 20) - 1) ^^^
        ((List.range (g - 1)).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0))).testBit i = true) ↔
      P.testBit i = true ∧ P.testBit (i + g) = true ∧
        ∀ k < g - 1, P.testBit (i + k + 1) = false := by
  set F := (List.range (g - 1)).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0 with hF
  have hfold := fold_range_or_testBit_st4v8 P (g - 1) i
  have hnot : (F.testBit i = false) ↔ ∀ k < g - 1, P.testBit (i + k + 1) = false := by
    constructor
    · intro hf k hk
      by_cases hb : P.testBit (i + k + 1) = true
      · have := hfold.mpr ⟨k, hk, hb⟩
        rw [this] at hf
        simp at hf
      · cases hval : P.testBit (i + k + 1) <;> simp_all
    · intro hall
      cases hb : F.testBit i
      · rfl
      · exfalso
        obtain ⟨k, hk, hv⟩ := hfold.mp hb
        have := hall k hk
        rw [this] at hv
        simp at hv
  have hdec : decide (i < 2 ^ 20) = true := decide_eq_true_eq.mpr hi
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, hdec, Bool.true_xor]
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', hnot]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by simpa [add_comm] using h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by simpa [add_comm] using h2⟩, h3⟩

private theorem gap_mask_matches_predicate_st4v8
    (hbar : ∀ m, (pm 1000001).testBit m = true ↔ m < 1000001 ∧ m.Prime)
    (hprime : ∀ n, primeB n = true ↔ n.Prime)
    (g p : ℕ) (hg : 2 ≤ g) (hp : p < 10 ^ 6 + 1) :
    (((pm 1000001) &&& ((pm 1000001) >>> g) &&& ((2 ^ (2 ^ 20) - 1) ^^^
        ((List.range (g - 1)).foldl (fun acc k => acc ||| ((pm 1000001) >>> (k + 1))) 0))).testBit p)
      = (primeB p && decide (p + g ≤ 10 ^ 6) && primeB (p + g) &&
          (List.range' (p + 1) (g - 1)).all (fun q => !primeB q)) := by
  set P := pm 1000001 with hPdef
  set M := P &&& (P >>> g) &&& ((2 ^ (2 ^ 20) - 1) ^^^
        ((List.range (g - 1)).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0)) with hMdef
  set R := primeB p && decide (p + g ≤ 10 ^ 6) && primeB (p + g) &&
          (List.range' (p + 1) (g - 1)).all (fun q => !primeB q) with hRdef
  have hall_iff : ((List.range' (p + 1) (g - 1)).all (fun q => !primeB q)) = true ↔
      ∀ k < g - 1, ¬ (p + k + 1).Prime := by
    rw [List.all_eq_true]
    constructor
    · intro h k hk hprimek
      have hmem : p + k + 1 ∈ List.range' (p + 1) (g - 1) := by
        rw [List.mem_range'_1]; omega
      have hf := h _ hmem
      have ht : primeB (p + k + 1) = true := (hprime _).mpr hprimek
      rw [ht] at hf
      simp at hf
    · intro h q hq
      rw [List.mem_range'_1] at hq
      have hk : q - (p + 1) < g - 1 := by omega
      have hqeq : p + (q - (p + 1)) + 1 = q := by omega
      have hpn : ¬ q.Prime := by
        intro hpq
        have hp2 : ¬ (p + (q - (p + 1)) + 1).Prime := h (q - (p + 1)) hk
        exact hp2 (by rwa [hqeq])
      cases hb : primeB q
      · rfl
      · exact absurd ((hprime q).mp hb) hpn
  by_cases hle : p + g ≤ 10 ^ 6
  · have hpgL : p + g < 1000001 := by omega
    have hMtrue := gapmask_testBit_st4v8 P g p (by omega : p < 2 ^ 20)
    have hPp : (P.testBit p = true) ↔ p.Prime := by
      rw [hbar p]; constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    have hPg : (P.testBit (p + g) = true) ↔ (p + g).Prime := by
      rw [hbar (p + g)]; constructor
      · intro h; exact h.2
      · intro h; exact ⟨by omega, h⟩
    have hRiff : (R = true) ↔
        (p.Prime ∧ (p + g).Prime ∧ ∀ k < g - 1, ¬ (p + k + 1).Prime) := by
      rw [hRdef]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h2⟩, h3⟩
        exact ⟨(hprime p).mp h1, (hprime (p + g)).mp h2, hall_iff.mp h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨(hprime p).mpr h1, hle⟩, (hprime (p + g)).mpr h2⟩, hall_iff.mpr h3⟩
    apply bool_eq_of_true_iff_st4v8
    rw [hMtrue, hRiff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hPp.mp h1, hPg.mp h2, ?_⟩
      intro k hk
      have hlt : p + k + 1 < 1000001 := by omega
      have hf := h3 k hk
      intro hpk
      have hbt : P.testBit (p + k + 1) = true := (hbar _).mpr ⟨hlt, hpk⟩
      rw [hbt] at hf
      simp at hf
    · rintro ⟨h1, h2, h3⟩
      refine ⟨hPp.mpr h1, hPg.mpr h2, ?_⟩
      intro k hk
      have hlt : p + k + 1 < 1000001 := by omega
      have hnot := h3 k hk
      cases hb : P.testBit (p + k + 1)
      · rfl
      · exfalso
        exact hnot ((hbar _).mp hb).2
  · have hMfalse : M.testBit p = false := by
      cases hb : M.testBit p
      · rfl
      · exfalso
        have hb' : (P &&& (P >>> g) &&& ((2 ^ (2 ^ 20) - 1) ^^^
          ((List.range (g - 1)).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0))).testBit p = true := by
          rw [← hMdef]
          exact hb
        have hMtrue := gapmask_testBit_st4v8 P g p (by omega : p < 2 ^ 20)
        have hcond := hMtrue.mp hb'
        have hpgp := (hbar (p + g)).mp hcond.2.1
        omega
    have hRfalse : R = false := by
      have hdec : decide (p + g ≤ 10 ^ 6) = false := Bool.decide_false hle
      rw [hRdef]
      simp only [hdec, Bool.and_false, Bool.false_and]
    rw [hMfalse, hRfalse]

private theorem gapCount_eq_filter_testBit_st4v8 (g M : ℕ)
    (hM : ∀ p < 10 ^ 6 + 1,
      M.testBit p = (primeB p && decide (p + g ≤ 10 ^ 6) && primeB (p + g) &&
        (List.range' (p + 1) (g - 1)).all (fun q => !primeB q)))
    (hMzero : ∀ p, 10 ^ 6 + 1 ≤ p → p < 2 ^ 20 → M.testBit p = false) :
    gapCount (10 ^ 6) g = ((List.range (2 ^ 20)).filter (fun i => M.testBit i)).length := by
  unfold gapCount
  have hfilter : (List.range (10 ^ 6 + 1)).filter
      (fun p => primeB p && decide (p + g ≤ 10 ^ 6) && primeB (p + g) &&
        (List.range' (p + 1) (g - 1)).all (fun q => !primeB q)) =
      (List.range (10 ^ 6 + 1)).filter (fun p => M.testBit p) := by
    apply List.filter_congr
    intro p hp
    have hp' : p < 10 ^ 6 + 1 := List.mem_range.mp hp
    exact (hM p hp').symm
  have hsplitM := range_filter_split_st4v8b (10 ^ 6 + 1) (2 ^ 20 - (10 ^ 6 + 1))
    (fun p => M.testBit p)
  have htot : 10 ^ 6 + 1 + (2 ^ 20 - (10 ^ 6 + 1)) = 2 ^ 20 := by norm_num
  rw [htot] at hsplitM
  rw [hsplitM]
  have hnilM : ((List.range (2 ^ 20 - (10 ^ 6 + 1))).filter
      (fun t => M.testBit (10 ^ 6 + 1 + t))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht htest
    have hlt : t < 2 ^ 20 - (10 ^ 6 + 1) := List.mem_range.mp ht
    have hz := hMzero (10 ^ 6 + 1 + t) (by omega) (by omega)
    rw [hz] at htest
    simp at htest
  rw [hnilM, List.length_nil, add_zero]
  rw [← hfilter]

private theorem pm_lt_pow_st4v8 (L : ℕ) : pm L < 2 ^ L := by
  unfold pm
  apply Nat.xor_lt_two_pow
  · exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))
  · have h : 0 < 2 ^ L := pow_pos (show 0 < 2 by norm_num) L
    omega

private theorem gapCount_eq_swar_st4v8
    (hbar : ∀ m, (pm 1000001).testBit m = true ↔ m < 1000001 ∧ m.Prime)
    (hprime : ∀ n, primeB n = true ↔ n.Prime)
    (g : ℕ) (hg : 2 ≤ g) (hg56 : g ≤ 56) :
    gapCount (10 ^ 6) g =
      List.foldl
        (fun y a => (y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) +
          ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))))
        ((pm 1000001) &&& ((pm 1000001) >>> g) &&& ((2 ^ (2 ^ 20) - 1) ^^^
          ((List.range (g - 1)).foldl (fun acc k => acc ||| ((pm 1000001) >>> (k + 1))) 0)))
        ((List.range 20).map (fun j => 2 ^ j)) := by
  set P := pm 1000001 with hPdef
  set M := P &&& (P >>> g) &&& ((2 ^ (2 ^ 20) - 1) ^^^
        ((List.range (g - 1)).foldl (fun acc k => acc ||| (P >>> (k + 1))) 0)) with hMdef
  have hMpred : ∀ p < 10 ^ 6 + 1,
      M.testBit p = (primeB p && decide (p + g ≤ 10 ^ 6) && primeB (p + g) &&
        (List.range' (p + 1) (g - 1)).all (fun q => !primeB q)) := by
    intro p hp
    rw [hMdef]
    exact gap_mask_matches_predicate_st4v8 hbar hprime g p hg hp
  have hMzero : ∀ p, 10 ^ 6 + 1 ≤ p → p < 2 ^ 20 → M.testBit p = false := by
    intro p hpL hpW
    have hPfalse : P.testBit p = false := by
      rw [hPdef]
      cases hb : (pm 1000001).testBit p
      · rfl
      · exfalso
        have := (hbar p).mp hb
        omega
    rw [hMdef]
    simp only [Nat.testBit_and, hPfalse, Bool.false_and]
  have hgap := gapCount_eq_filter_testBit_st4v8 g M hMpred hMzero
  rw [hgap]
  have hP : P < 2 ^ 1000001 := pm_lt_pow_st4v8 1000001
  have hle : 2 ^ 1000001 ≤ 2 ^ (2 ^ 20) := by
    apply Nat.pow_le_pow_right (by norm_num)
    norm_num
  have hMlt : M < 2 ^ (2 ^ 20) := by
    have hle1 : M ≤ P := by
      rw [hMdef]
      exact le_trans Nat.and_le_left Nat.and_le_left
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hP hle)
  have hswar := swar_count_st4v8 M hMlt
  rw [hswar]

private theorem swar_values_all_st4v8 :
    (let P := pm 1000001
     (List.range 28).all (fun k =>
       decide (
         List.foldl
           (fun y a => (y &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))) + ((y >>> a) &&& ((2 ^ a - 1) * ((2 ^ (2 ^ 20) - 1) / (2 ^ (2 * a) - 1)))))
           (P &&& (P >>> (2 * (k + 1))) &&& ((2 ^ (2 ^ 20) - 1) ^^^
             ((List.range (2 * (k + 1) - 1)).foldl (fun acc j => acc ||| (P >>> (j + 1))) 0)))
           ((List.range 20).map (fun j => 2 ^ j)) = tableIVPrimes.getD k 0))) = true := by
  decide +kernel

private theorem gapCount_swar_value_st4v8 (k : ℕ) (hk : k < 28) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  have hbar : ∀ m, (pm 1000001).testBit m = true ↔ m < 1000001 ∧ m.Prime := by
    intro m
    exact pm_testBit_iff_st4v8 (L := 1000001) (m := m) (by norm_num)
  have hprime := primeB_iff_prime_st4v8
  have hg0 := gapCount_eq_swar_st4v8 hbar hprime (2 * (k + 1)) (by omega) (by omega)
  rw [hg0]
  have hall := swar_values_all_st4v8
  have h := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
  simpa using of_decide_eq_true h

/-- LEAF. First row block: for every k with k < 4, the count of consecutive-prime
gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry of tableIVPrimes. -/
theorem leaf_gap_block_one (k : ℕ) (hk : k < 4) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- LEAF. Second row block: for every k with 4 ≤ k < 8, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_two (k : ℕ) (hlo : 4 ≤ k) (hk : k < 8) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- LEAF. Third row block: for every k with 8 ≤ k < 12, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_three (k : ℕ) (hlo : 8 ≤ k) (hk : k < 12) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- LEAF. Fourth row block: for every k with 12 ≤ k < 16, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_four (k : ℕ) (hlo : 12 ≤ k) (hk : k < 16) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- LEAF. Fifth row block: for every k with 16 ≤ k < 20, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_five (k : ℕ) (hlo : 16 ≤ k) (hk : k < 20) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- LEAF. Sixth row block: for every k with 20 ≤ k < 24, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_six (k : ℕ) (hlo : 20 ≤ k) (hk : k < 24) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- LEAF. Seventh row block: for every k with 24 ≤ k < 28, the count of
consecutive-prime gaps of size 2 * (k + 1) up to 10 ^ 6 equals the k-th entry
of tableIVPrimes. -/
theorem leaf_gap_block_seven (k : ℕ) (hlo : 24 ≤ k) (hk : k < 28) :
    gapCount (10 ^ 6) (2 * (k + 1)) = tableIVPrimes.getD k 0 := by
  exact gapCount_swar_value_st4v8 k (by omega)
/-- The split statement, assembled from the seven row-block leaves by a case
split on the block containing k. -/
theorem tableIV_cited_split : TableIVClaim := by
  unfold TableIVClaim
  intro k hk
  by_cases h0 : k < 4
  · exact leaf_gap_block_one k h0
  · have h0' : 4 ≤ k := by omega
    by_cases h1 : k < 8
    · exact leaf_gap_block_two k h0' h1
    · have h1' : 8 ≤ k := by omega
      by_cases h2 : k < 12
      · exact leaf_gap_block_three k h1' h2
      · have h2' : 12 ≤ k := by omega
        by_cases h3 : k < 16
        · exact leaf_gap_block_four k h2' h3
        · have h3' : 16 ≤ k := by omega
          by_cases h4 : k < 20
          · exact leaf_gap_block_five k h3' h4
          · have h4' : 20 ≤ k := by omega
            by_cases h5 : k < 24
            · exact leaf_gap_block_six k h4' h5
            · have h5' : 24 ≤ k := by omega
              exact leaf_gap_block_seven k h5' hk

end LeanLab.SteinStein1965

#print axioms LeanLab.SteinStein1965.tableIV_cited_split
