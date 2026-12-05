import LeanLab.AlmostPrimes.DudekOdd2017

/-!
# Dudek 2017, the odd case from the class bound `0.13` at modulus `12`, run 20261205T1625Z-lean

AI wrote the Lean code. KNOWN mathematics, Dudek 2017 Theorem 1, arXiv 1410.7459. Binary Goldbach
is open.

`U1504DudekOdd12` and `DudekOdd2017` need the class constant `0.21`: the small primes `5 ≤ r ≤ 17`
cost `0.0977` at modulus `12r²`, but every prime `r ≥ 19` was bounded at modulus `r²` by
`U1445DudekOdd.bad_sum_ge19`, which costs `0.11`, four times the weight of modulus `12r²`, and the
tail `Σ N/n²` beyond `Q = 80⌈log N⌉` alone costs `1/80`.

This module keeps every bad prime `p ≡ a mod 12` in one class mod `12r²` throughout:

* `card_le_sumD`: no representation forces `π(N; 12, a) ≤ Σ_r #D N a r` over the primes
  `5 ≤ r ≤ √N`, since `r² ∣ N - p` and `0 < N - p ≤ N`.
* the primes `5 ≤ r ≤ 2047` in twelve groups, each by the PROVED `brun_titchmarsh_ap_pow` through
  `U1504DudekOdd12.group12_le` with its own level `θ`, constants `C` summing to `0.119485`;
* `grpQ`: the primes `2047 < r ≤ Q`, nonempty only for `log N > 25`, at most `0.0022 N / log N`;
* `tail12`: the primes `Q < r ≤ √N` by the trivial count `N/12r² + 1` in one class mod `12r²`,
  at most `N/960 + √N`, so `0.00175 N / log N`.

The total `bad12_le` is `0.124 N / log N`, below the cited `0.13`, so `dudek_odd_from_ap12_013` needs
only `DudekOdd2017.AP12LowerFrom 0.13 (10^9)`. Below `10^9` it uses the PROVED finite chain
`U1497DudekAll.sqf_upTo_1e9_split`.
-/

open Finset Real

noncomputable section

namespace LeanLab.AlmostPrimes.DudekOdd12Rebuilt

open LeanLab.AlmostPrimes.DudekLarge LeanLab.AlmostPrimes.DudekFrom4e18
open LeanLab.AlmostPrimes.DudekGroups LeanLab.AlmostPrimes.DudekFrom1e9
open LeanLab.AlmostPrimes.U1445DudekOdd LeanLab.AlmostPrimes.U1504DudekOdd12
open LeanLab.AlmostPrimes.U1437DudekFast LeanLab.Verifications.U1437Fast

/-- A sum over a union is at most the two sums, for a nonnegative summand. -/
lemma sum_union_le_aux {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg (fun x _ => hf x)
  linarith

/-- LEAF, class EASY. `n L² ≤ c e^{a L}` for `L ≥ L₀`, from a base `E₀ ≤ e^{a L₀}`; the proof of
`DudekFrom1e9.cnt_le'` with the base `20.7` replaced by `L₀`. -/
lemma cnt_le_base (n : ℕ) {a c L L₀ E₀ : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hL : L₀ ≤ L)
    (hE : E₀ ≤ exp (a * L₀)) (hE0 : 0 ≤ E₀)
    (h0 : (n : ℝ) * L₀ ^ 2 ≤ c * E₀) (h1 : 2 * (n : ℝ) * L₀ ≤ c * E₀ * a)
    (h2 : (n : ℝ) ≤ c * E₀ * a ^ 2 / 2) :
    (n : ℝ) * L ^ 2 ≤ c * exp (a * L) := by
  set s := L - L₀ with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have hq := Real.quadratic_le_exp_of_nonneg (x := a * s) (by positivity)
  have hexp : E₀ * (1 + a * s + (a * s) ^ 2 / 2) ≤ exp (a * L) := by
    have he : exp (a * L) = exp (a * L₀) * exp (a * s) := by rw [← Real.exp_add, hs]; ring_nf
    rw [he]
    exact mul_le_mul hE hq (by positivity) (exp_pos _).le
  have hLs : L = L₀ + s := by rw [hs]; ring
  have hcE : 0 ≤ c * E₀ := by positivity
  calc (n : ℝ) * L ^ 2 = n * L₀ ^ 2 + 2 * n * L₀ * s + n * s ^ 2 := by rw [hLs]; ring
    _ ≤ c * E₀ + c * E₀ * a * s + c * E₀ * a ^ 2 / 2 * s ^ 2 := by
        have := mul_le_mul_of_nonneg_right h1 hs0
        have := mul_le_mul_of_nonneg_right h2 (sq_nonneg s)
        linarith
    _ = c * (E₀ * (1 + a * s + (a * s) ^ 2 / 2)) := by ring
    _ ≤ c * exp (a * L) := mul_le_mul_of_nonneg_left hexp hc

/-- LEAF, class EASY. **Trivial count.** For a prime `r ≥ 5` the set `D N a r` lies in one class mod
`12r²` inside `[1, N]`, so it has at most `N/12r² + 1` elements: `p ↦ p / 12r²` is injective on it. -/
theorem D_card_triv {N a r : ℕ} (hr : r.Prime) (h5 : 5 ≤ r) :
    ((D N a r).card : ℝ) ≤ (N : ℝ) / (12 * (r : ℝ) ^ 2) + 1 := by
  rcases (D N a r).eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · rw [h, card_empty, Nat.cast_zero]; positivity
  have hsub := D_sub hr h5 p₀ hp₀
  have hm0 : 0 < 12 * r ^ 2 := by positivity
  have hcard : (D N a r).card ≤ N / (12 * r ^ 2) + 1 := by
    calc (D N a r).card
        ≤ ((Icc 1 N).filter (fun p => p.Prime ∧ p % (12 * r ^ 2) = p₀ % (12 * r ^ 2))).card :=
          card_le_card hsub
      _ ≤ (range (N / (12 * r ^ 2) + 1)).card := by
          apply card_le_card_of_injOn (fun p => p / (12 * r ^ 2))
          · intro p hp
            rw [mem_coe, mem_filter, mem_Icc] at hp
            rw [mem_coe, mem_range]
            show p / (12 * r ^ 2) < N / (12 * r ^ 2) + 1
            have := Nat.div_le_div_right (c := 12 * r ^ 2) hp.1.2
            omega
          · intro p hp q hq hpq
            rw [mem_coe, mem_filter] at hp hq
            have e1 := Nat.div_add_mod p (12 * r ^ 2)
            have e2 := Nat.div_add_mod q (12 * r ^ 2)
            have hmod : p % (12 * r ^ 2) = q % (12 * r ^ 2) := by rw [hp.2.2, hq.2.2]
            have hdiv : p / (12 * r ^ 2) = q / (12 * r ^ 2) := hpq
            rw [← e1, ← e2, hmod, hdiv]
      _ = N / (12 * r ^ 2) + 1 := card_range _
  have hc : ((D N a r).card : ℝ) ≤ ((N / (12 * r ^ 2) : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
  have hd : ((N / (12 * r ^ 2) : ℕ) : ℝ) ≤ (N : ℝ) / ((12 * r ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
  push_cast at hd
  linarith

/-- LEAF, class EASY. **Counting step, modulus `12r²` throughout.** For a class `a` as in
`exists_class12`, if no prime `p < N` has `N - p` square-free, every prime `p ≤ N` with
`p ≡ a mod 12` has `r² ∣ N - p` for a prime `5 ≤ r ≤ √N`, since `N - p` is `2 mod 4`, prime to
`3` and positive. -/
theorem card_le_sumD {N a : ℕ}
    (ha : ∀ p, p ≤ N → p % 12 = a % 12 → (N - p) % 4 = 2 ∧ (N - p) % 3 ≠ 0)
    (hno : ¬ ∃ p, p.Prime ∧ p < N ∧ Squarefree (N - p)) :
    ((primesAP N 12 a).card : ℝ) ≤
      ∑ r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime, ((D N a r).card : ℝ) := by
  have hsub : primesAP N 12 a ⊆
      ((Icc 5 (Nat.sqrt N)).filter Nat.Prime).biUnion (fun r => D N a r) := by
    intro p hp
    rw [primesAP, mem_filter, mem_Icc] at hp
    obtain ⟨⟨hp1, hpN⟩, hp, h12⟩ := hp
    obtain ⟨h4, h3⟩ := ha p hpN h12
    have hpN' : p < N := by omega
    have hm : ¬ Squarefree (N - p) := fun hsq => hno ⟨p, hp, hpN', hsq⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hm
    push Not at hm
    obtain ⟨r, hr, hrr⟩ := hm
    have hr2 : r ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hrr
      omega
    have hr3 : r ≠ 3 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hrr
      omega
    have hr5 : 5 ≤ r := by
      have := hr.two_le
      by_contra hc
      have : r = 4 := by omega
      subst this; norm_num at hr
    have hpos : 0 < N - p := by omega
    have hrle : r * r ≤ N - p := Nat.le_of_dvd hpos hrr
    have hrs : r ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    rw [mem_biUnion]
    refine ⟨r, by rw [mem_filter, mem_Icc]; exact ⟨⟨hr5, hrs⟩, hr⟩, ?_⟩
    rw [D, mem_filter, mem_Icc]
    exact ⟨⟨hp1, hpN⟩, hp, h12, by rw [sq]; exact hrr⟩
  have := (card_le_card hsub).trans card_biUnion_le
  exact_mod_cast this

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 5**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 300`, `log b ≤ 5.7052`, level `θ = 398/1000`, factor `F = 1.0939`, `k = 1.3805`, weight
`w = 0.0125`, and the count term `count_term` with `n = 1`, `c = 0.001679208`. Constant
`F w k / θ + c / 20.7 ≤ 0.04751`. -/
theorem grp_5 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({5} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.04751 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 300 ≤ 5.7052 := by
    have := log_le_pow2 300 (by norm_num) 13 107 (by norm_num) (by norm_num)
    linarith [show (107 : ℝ) / 13 * 0.6931471808 ≤ 5.7052 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({5} : Finset ℕ) (b := 300) (lb := 5.7052)
    (θ := 398/1000) (F := 1.0939) (k := 1.3805) (w := 0.0125)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 14 (x := lam) (y₀ := (20.7 - 5.7052)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (398/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (398/1000 : ℝ)) * (20.7 - 5.7052)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 14 * (1 + ((20.7 - 5.7052) - (14 : ℕ)) +
          ((20.7 - 5.7052) - (14 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (398/1000 : ℝ)) * (20.7 - 5.7052) - (3 : ℕ)) +
          ((1 - 2 * (398/1000 : ℝ)) * (20.7 - 5.7052) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0939 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({5} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 398/1000) (c := 0.001679208) (E₀ := 255174) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 398/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (398/1000 : ℝ) * (N : ℝ) * 1.0939 * 0.0125 * 1.3805 ≤ (0.04751 - 0.001679208 / 20.7) * N := by
    have : 1 / (398/1000 : ℝ) * 1.0939 * 0.0125 * 1.3805 ≤ 0.04751 - 0.001679208 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 7**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 588`, `log b ≤ 6.377`, level `θ = 395/1000`, factor `F = 1.0988`, `k = 1.4453`, weight
`w = 0.005952381`, and the count term `count_term` with `n = 1`, `c = 0.001585485`. Constant
`F w k / θ + c / 20.7 ≤ 0.024009`. -/
theorem grp_7 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({7} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.024009 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 588 ≤ 6.377 := by
    have := log_le_pow2 588 (by norm_num) 5 46 (by norm_num) (by norm_num)
    linarith [show (46 : ℝ) / 5 * 0.6931471808 ≤ 6.377 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({7} : Finset ℕ) (b := 588) (lb := 6.377)
    (θ := 395/1000) (F := 1.0988) (k := 1.4453) (w := 0.005952381)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 14 (x := lam) (y₀ := (20.7 - 6.377)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (395/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (395/1000 : ℝ)) * (20.7 - 6.377)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 14 * (1 + ((20.7 - 6.377) - (14 : ℕ)) +
          ((20.7 - 6.377) - (14 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (395/1000 : ℝ)) * (20.7 - 6.377) - (3 : ℕ)) +
          ((1 - 2 * (395/1000 : ℝ)) * (20.7 - 6.377) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0988 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({7} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 395/1000) (c := 0.001585485) (E₀ := 270258) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 395/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (395/1000 : ℝ) * (N : ℝ) * 1.0988 * 0.005952381 * 1.4453 ≤ (0.024009 - 0.001585485 / 20.7) * N := by
    have : 1 / (395/1000 : ℝ) * 1.0988 * 0.005952381 * 1.4453 ≤ 0.024009 - 0.001585485 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 11**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 1452`, `log b ≤ 7.29`, level `θ = 388/1000`, factor `F = 1.0992`, `k = 1.5437`, weight
`w = 0.002272728`, and the count term `count_term` with `n = 1`, `c = 0.001391672`. Constant
`F w k / θ + c / 20.7 ≤ 0.010007`. -/
theorem grp_11 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({11} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.010007 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 1452 ≤ 7.29 := by
    have := log_le_pow2 1452 (by norm_num) 29 305 (by norm_num) (by norm_num)
    linarith [show (305 : ℝ) / 29 * 0.6931471808 ≤ 7.29 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({11} : Finset ℕ) (b := 1452) (lb := 7.29)
    (θ := 388/1000) (F := 1.0992) (k := 1.5437) (w := 0.002272728)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 13 (x := lam) (y₀ := (20.7 - 7.29)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (388/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (388/1000 : ℝ)) * (20.7 - 7.29)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 13 * (1 + ((20.7 - 7.29) - (13 : ℕ)) +
          ((20.7 - 7.29) - (13 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (388/1000 : ℝ)) * (20.7 - 7.29) - (3 : ℕ)) +
          ((1 - 2 * (388/1000 : ℝ)) * (20.7 - 7.29) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0992 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({11} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 388/1000) (c := 0.001391672) (E₀ := 307896) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 388/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (388/1000 : ℝ) * (N : ℝ) * 1.0992 * 0.002272728 * 1.5437 ≤ (0.010007 - 0.001391672 / 20.7) * N := by
    have : 1 / (388/1000 : ℝ) * 1.0992 * 0.002272728 * 1.5437 ≤ 0.010007 - 0.001391672 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 13**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 2028`, `log b ≤ 7.6247`, level `θ = 385/1000`, factor `F = 1.0989`, `k = 1.5832`, weight
`w = 0.001602565`, and the count term `count_term` with `n = 1`, `c = 0.001318139`. Constant
`F w k / θ + c / 20.7 ≤ 0.007306`. -/
theorem grp_13 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({13} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.007306 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 2028 ≤ 7.6247 := by
    have := log_le_pow2 2028 (by norm_num) 1 11 (by norm_num) (by norm_num)
    linarith [show (11 : ℝ) / 1 * 0.6931471808 ≤ 7.6247 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({13} : Finset ℕ) (b := 2028) (lb := 7.6247)
    (θ := 385/1000) (F := 1.0989) (k := 1.5832) (w := 0.001602565)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 13 (x := lam) (y₀ := (20.7 - 7.6247)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (385/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (385/1000 : ℝ)) * (20.7 - 7.6247)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 13 * (1 + ((20.7 - 7.6247) - (13 : ℕ)) +
          ((20.7 - 7.6247) - (13 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (385/1000 : ℝ)) * (20.7 - 7.6247) - (3 : ℕ)) +
          ((1 - 2 * (385/1000 : ℝ)) * (20.7 - 7.6247) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0989 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({13} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 385/1000) (c := 0.001318139) (E₀ := 325072) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 385/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (385/1000 : ℝ) * (N : ℝ) * 1.0989 * 0.001602565 * 1.5832 ≤ (0.007306 - 0.001318139 / 20.7) * N := by
    have : 1 / (385/1000 : ℝ) * 1.0989 * 0.001602565 * 1.5832 ≤ 0.007306 - 0.001318139 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 17, 19**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 4332`, `log b ≤ 8.3756`, level `θ = 378/1000`, factor `F = 1.0989`, `k = 1.6796`, weight
`w = 0.001650112`, and the count term `count_term` with `n = 2`, `c = 0.002331342`. Constant
`F w k / θ + c / 20.7 ≤ 0.00817`. -/
theorem grp_17_19 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({17, 19} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.00817 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 4332 ≤ 8.3756 := by
    have := log_le_pow2 4332 (by norm_num) 12 145 (by norm_num) (by norm_num)
    linarith [show (145 : ℝ) / 12 * 0.6931471808 ≤ 8.3756 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({17, 19} : Finset ℕ) (b := 4332) (lb := 8.3756)
    (θ := 378/1000) (F := 1.0989) (k := 1.6796) (w := 0.001650112)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 12 (x := lam) (y₀ := (20.7 - 8.3756)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (378/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (378/1000 : ℝ)) * (20.7 - 8.3756)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 12 * (1 + ((20.7 - 8.3756) - (12 : ℕ)) +
          ((20.7 - 8.3756) - (12 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (378/1000 : ℝ)) * (20.7 - 8.3756) - (3 : ℕ)) +
          ((1 - 2 * (378/1000 : ℝ)) * (20.7 - 8.3756) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0989 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({17, 19} : Finset ℕ) 2 (by decide)
    (cnt_le' 2 (a := 1 - 378/1000) (c := 0.002331342) (E₀ := 367591) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 12 (y := (1 - 378/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (378/1000 : ℝ) * (N : ℝ) * 1.0989 * 0.001650112 * 1.6796 ≤ (0.00817 - 0.002331342 / 20.7) * N := by
    have : 1 / (378/1000 : ℝ) * 1.0989 * 0.001650112 * 1.6796 ≤ 0.00817 - 0.002331342 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the prime 23**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 6348`, `log b ≤ 8.7568`, level `θ = 371/1000`, factor `F = 1.0919`, `k = 1.7333`, weight
`w = 0.000494072`, and the count term `count_term` with `n = 1`, `c = 0.000949069`. Constant
`F w k / θ + c / 20.7 ≤ 0.002567`. -/
theorem grp_23 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({23} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.002567 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 6348 ≤ 8.7568 := by
    have := log_le_pow2 6348 (by norm_num) 30 379 (by norm_num) (by norm_num)
    linarith [show (379 : ℝ) / 30 * 0.6931471808 ≤ 8.7568 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({23} : Finset ℕ) (b := 6348) (lb := 8.7568)
    (θ := 371/1000) (F := 1.0919) (k := 1.7333) (w := 0.000494072)
    (by intro r hr; simp only [mem_singleton] at hr
        subst hr;
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 11 (x := lam) (y₀ := (20.7 - 8.7568)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (371/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (371/1000 : ℝ)) * (20.7 - 8.7568)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 11 * (1 + ((20.7 - 8.7568) - (11 : ℕ)) +
          ((20.7 - 8.7568) - (11 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (371/1000 : ℝ)) * (20.7 - 8.7568) - (3 : ℕ)) +
          ((1 - 2 * (371/1000 : ℝ)) * (20.7 - 8.7568) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0919 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({23} : Finset ℕ) 1 (by decide)
    (cnt_le' 1 (a := 1 - 371/1000) (c := 0.000949069) (E₀ := 451485) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 371/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (371/1000 : ℝ) * (N : ℝ) * 1.0919 * 0.000494072 * 1.7333 ≤ (0.002567 - 0.000949069 / 20.7) * N := by
    have : 1 / (371/1000 : ℝ) * 1.0919 * 0.000494072 * 1.7333 ≤ 0.002567 - 0.000949069 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 29, 31**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 11532`, `log b ≤ 9.3575`, level `θ = 367/1000`, factor `F = 1.098`, `k = 1.825`, weight
`w = 0.000576699`, and the count term `count_term` with `n = 2`, `c = 0.001747595`. Constant
`F w k / θ + c / 20.7 ≤ 0.003234`. -/
theorem grp_29_31 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({29, 31} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.003234 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 11532 ≤ 9.3575 := by
    have := log_le_pow2 11532 (by norm_num) 2 27 (by norm_num) (by norm_num)
    linarith [show (27 : ℝ) / 2 * 0.6931471808 ≤ 9.3575 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({29, 31} : Finset ℕ) (b := 11532) (lb := 9.3575)
    (θ := 367/1000) (F := 1.098) (k := 1.825) (w := 0.000576699)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 11 (x := lam) (y₀ := (20.7 - 9.3575)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (367/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (367/1000 : ℝ)) * (20.7 - 9.3575)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 11 * (1 + ((20.7 - 9.3575) - (11 : ℕ)) +
          ((20.7 - 9.3575) - (11 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (367/1000 : ℝ)) * (20.7 - 9.3575) - (3 : ℕ)) +
          ((1 - 2 * (367/1000 : ℝ)) * (20.7 - 9.3575) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.098 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({29, 31} : Finset ℕ) 2 (by decide)
    (cnt_le' 2 (a := 1 - 367/1000) (c := 0.001747595) (E₀ := 490377) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 367/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (367/1000 : ℝ) * (N : ℝ) * 1.098 * 0.000576699 * 1.825 ≤ (0.003234 - 0.001747595 / 20.7) * N := by
    have : 1 / (367/1000 : ℝ) * 1.098 * 0.000576699 * 1.825 ≤ 0.003234 - 0.001747595 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 37, 41, 43, 47**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 26508`, `log b ≤ 10.1863`, level `θ = 357/1000`, factor `F = 1.099`, `k = 1.9689`, weight
`w = 0.000594188`, and the count term `count_term` with `n = 4`, `c = 0.002852431`. Constant
`F w k / θ + c / 20.7 ≤ 0.00374`. -/
theorem grp_37_47 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({37, 41, 43, 47} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.00374 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 26508 ≤ 10.1863 := by
    have := log_le_pow2 26508 (by norm_num) 23 338 (by norm_num) (by norm_num)
    linarith [show (338 : ℝ) / 23 * 0.6931471808 ≤ 10.1863 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({37, 41, 43, 47} : Finset ℕ) (b := 26508) (lb := 10.1863)
    (θ := 357/1000) (F := 1.099) (k := 1.9689) (w := 0.000594188)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 10 (x := lam) (y₀ := (20.7 - 10.1863)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (357/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (357/1000 : ℝ)) * (20.7 - 10.1863)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 10 * (1 + ((20.7 - 10.1863) - (10 : ℕ)) +
          ((20.7 - 10.1863) - (10 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (357/1000 : ℝ)) * (20.7 - 10.1863) - (3 : ℕ)) +
          ((1 - 2 * (357/1000 : ℝ)) * (20.7 - 10.1863) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.099 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({37, 41, 43, 47} : Finset ℕ) 4 (by decide)
    (cnt_le' 4 (a := 1 - 357/1000) (c := 0.002852431) (E₀ := 600877) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 357/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (357/1000 : ℝ) * (N : ℝ) * 1.099 * 0.000594188 * 1.9689 ≤ (0.00374 - 0.002852431 / 20.7) * N := by
    have : 1 / (357/1000 : ℝ) * 1.099 * 0.000594188 * 1.9689 ≤ 0.00374 - 0.002852431 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 53, 59, 61, 67, 71, 73**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 63948`, `log b ≤ 11.0665`, level `θ = 344/1000`, factor `F = 1.0992`, `k = 2.1488`, weight
`w = 0.000386476`, and the count term `count_term` with `n = 6`, `c = 0.003326494`. Constant
`F w k / θ + c / 20.7 ≤ 0.002815`. -/
theorem grp_53_73 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({53, 59, 61, 67, 71, 73} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.002815 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 63948 ≤ 11.0665 := by
    have := log_le_pow2 63948 (by norm_num) 29 463 (by norm_num) (by norm_num)
    linarith [show (463 : ℝ) / 29 * 0.6931471808 ≤ 11.0665 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({53, 59, 61, 67, 71, 73} : Finset ℕ) (b := 63948) (lb := 11.0665)
    (θ := 344/1000) (F := 1.0992) (k := 2.1488) (w := 0.000386476)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h | h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 9 (x := lam) (y₀ := (20.7 - 11.0665)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (344/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (344/1000 : ℝ)) * (20.7 - 11.0665)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 9 * (1 + ((20.7 - 11.0665) - (9 : ℕ)) +
          ((20.7 - 11.0665) - (9 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (344/1000 : ℝ)) * (20.7 - 11.0665) - (3 : ℕ)) +
          ((1 - 2 * (344/1000 : ℝ)) * (20.7 - 11.0665) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0992 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({53, 59, 61, 67, 71, 73} : Finset ℕ) 6 (by decide)
    (cnt_le' 6 (a := 1 - 344/1000) (c := 0.003326494) (E₀ := 772868) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 13 (y := (1 - 344/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (344/1000 : ℝ) * (N : ℝ) * 1.0992 * 0.000386476 * 2.1488 ≤ (0.002815 - 0.003326494 / 20.7) * N := by
    have : 1 / (344/1000 : ℝ) * 1.0992 * 0.000386476 * 2.1488 ≤ 0.002815 - 0.003326494 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 79, 83, 89, 97, 101, 103, 107, 109, 113, 127**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 193548`, `log b ≤ 12.1734`, level `θ = 323/1000`, factor `F = 1.0982`, `k = 2.4277`, weight
`w = 0.000263275`, and the count term `count_term` with `n = 10`, `c = 0.003513838`. Constant
`F w k / θ + c / 20.7 ≤ 0.002343`. -/
theorem grp_79_127 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ((D N a r).card : ℝ)) * Real.log N ≤ 0.002343 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 193548 ≤ 12.1734 := by
    have := log_le_pow2 193548 (by norm_num) 16 281 (by norm_num) (by norm_num)
    linarith [show (281 : ℝ) / 16 * 0.6931471808 ≤ 12.1734 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) (b := 193548) (lb := 12.1734)
    (θ := 323/1000) (F := 1.0982) (k := 2.4277) (w := 0.000263275)
    (by intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
          exact ⟨by norm_num, by norm_num, by norm_num; omega, by norm_num⟩)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 8 (x := lam) (y₀ := (20.7 - 12.1734)) (by norm_num) hlam
      have e2 := exp_neg_le2 3 (x := (1 - 2 * (323/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (323/1000 : ℝ)) * (20.7 - 12.1734)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 8 * (1 + ((20.7 - 12.1734) - (8 : ℕ)) +
          ((20.7 - 12.1734) - (8 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 3 * (1 + ((1 - 2 * (323/1000 : ℝ)) * (20.7 - 12.1734) - (3 : ℕ)) +
          ((1 - 2 * (323/1000 : ℝ)) * (20.7 - 12.1734) - (3 : ℕ)) ^ 2 / 2))) ≤ 1.0982 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by norm_num [Finset.sum_insert, Finset.sum_singleton])
  have C1 := count_term hNpos hLdef hL ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) 10 (by decide)
    (cnt_le' 10 (a := 1 - 323/1000) (c := 0.003513838) (E₀ := 1219436) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 14 (y := (1 - 323/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (323/1000 : ℝ) * (N : ℝ) * 1.0982 * 0.000263275 * 2.4277 ≤ (0.002343 - 0.003513838 / 20.7) * N := by
    have : 1 / (323/1000 : ℝ) * 1.0982 * 0.000263275 * 2.4277 ≤ 0.002343 - 0.003513838 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 127 < r ≤ 511**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 3133452`, `log b ≤ 14.9605`, level `θ = 275/1000`, factor `F = 1.1612`, `k = 3.6066`, weight
`w = 0.0002636`, and the count term `count_term` with `n = 66`, `c = 0.008586385`. Constant
`F w k / θ + c / 20.7 ≤ 0.00443`. -/
theorem grp_127_511 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ((Ioc 127 511).filter Nat.Prime), ((D N a r).card : ℝ)) * Real.log N ≤ 0.00443 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 3133452 ≤ 14.9605 := by
    have := log_le_pow2 3133452 (by norm_num) 12 259 (by norm_num) (by norm_num)
    linarith [show (259 : ℝ) / 12 * 0.6931471808 ≤ 14.9605 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ((Ioc 127 511).filter Nat.Prime) (b := 3133452) (lb := 14.9605)
    (θ := 275/1000) (F := 1.1612) (k := 3.6066) (w := 0.0002636)
    (by intro r hr
        rw [mem_filter, mem_Ioc] at hr
        obtain ⟨⟨h1, h2⟩, hp⟩ := hr
        have hsq : r ^ 2 ≤ 511 ^ 2 := Nat.pow_le_pow_left h2 2
        refine ⟨hp, by omega, by omega, ?_⟩
        have : 12 * r ^ 2 ≤ 3133452 := by omega
        exact_mod_cast this)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 5 (x := lam) (y₀ := (20.7 - 14.9605)) (by norm_num) hlam
      have e2 := exp_neg_le2 2 (x := (1 - 2 * (275/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (275/1000 : ℝ)) * (20.7 - 14.9605)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 5 * (1 + ((20.7 - 14.9605) - (5 : ℕ)) +
          ((20.7 - 14.9605) - (5 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 2 * (1 + ((1 - 2 * (275/1000 : ℝ)) * (20.7 - 14.9605) - (2 : ℕ)) +
          ((1 - 2 * (275/1000 : ℝ)) * (20.7 - 14.9605) - (2 : ℕ)) ^ 2 / 2))) ≤ 1.1612 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by
      have hW := wsum_127_511
      have he : ∑ r ∈ (Ioc 127 511).filter Nat.Prime, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) =
          1 / 4 * ∑ r ∈ (Ioc 127 511).filter Nat.Prime, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
        rw [mul_sum]; refine sum_congr rfl (fun r _ => ?_)
        rw [div_mul_div_comm, one_mul, mul_assoc]
      rw [he]; linarith)
  have C1 := count_term hNpos hLdef hL ((Ioc 127 511).filter Nat.Prime) 66 (by decide +kernel)
    (cnt_le' 66 (a := 1 - 275/1000) (c := 0.008586385) (E₀ := 3293626) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 15 (y := (1 - 275/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (275/1000 : ℝ) * (N : ℝ) * 1.1612 * 0.0002636 * 3.6066 ≤ (0.00443 - 0.008586385 / 20.7) * N := by
    have : 1 / (275/1000 : ℝ) * 1.1612 * 0.0002636 * 3.6066 ≤ 0.00443 - 0.008586385 / 20.7 := by norm_num
    nlinarith
  linarith

set_option exponentiation.threshold 1000 in
set_option maxHeartbeats 4000000 in
/-- PROVED. **the primes 511 < r ≤ 2047**, from `10^9`. Brun-Titchmarsh `group12_le` at modulus `12r²`,
`b = 50282508`, `log b ≤ 17.7351`, level `θ = 193/1000`, factor `F = 1.4525`, `k = 6.9817`, weight
`w = 5.2208e-05`, and the count term `count_term` with `n = 512`, `c = 0.012639232`. Constant
`F w k / θ + c / 20.7 ≤ 0.003354`. -/
theorem grp_511_2047 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ ((Ioc 511 2047).filter Nat.Prime), ((D N a r).card : ℝ)) * Real.log N ≤ 0.003354 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  set L := Real.log N with hLdef
  have hL : 20.7 ≤ L := log_ge_207 hN
  have hLpos : 0 < L := by linarith
  have hN9' : ((1000000000 : ℕ) : ℝ) ≤ N := by push_cast; linarith
  have hN9 : 1000000000 ≤ N := by exact_mod_cast hN9'
  have lb1 : Real.log 50282508 ≤ 17.7351 := by
    have := log_le_pow2 50282508 (by norm_num) 29 742 (by norm_num) (by norm_num)
    linarith [show (742 : ℝ) / 29 * 0.6931471808 ≤ 17.7351 by norm_num]
  have G1 := group12_le (N := N) (a := a) hL ((Ioc 511 2047).filter Nat.Prime) (b := 50282508) (lb := 17.7351)
    (θ := 193/1000) (F := 1.4525) (k := 6.9817) (w := 5.2208e-05)
    (by intro r hr
        rw [mem_filter, mem_Ioc] at hr
        obtain ⟨⟨h1, h2⟩, hp⟩ := hr
        have hsq : r ^ 2 ≤ 2047 ^ 2 := Nat.pow_le_pow_left h2 2
        refine ⟨hp, by omega, by omega, ?_⟩
        have : 12 * r ^ 2 ≤ 50282508 := by omega
        exact_mod_cast this)
    lb1 (by norm_num) (by norm_num) (by norm_num)
    (fun lam hlam => by
      have e1 := exp_neg_le2 2 (x := lam) (y₀ := (20.7 - 17.7351)) (by norm_num) hlam
      have e2 := exp_neg_le2 1 (x := (1 - 2 * (193/1000 : ℝ)) * lam)
        (y₀ := (1 - 2 * (193/1000 : ℝ)) * (20.7 - 17.7351)) (by norm_num) (by nlinarith)
      have : 1 + 2 * (1 / ((2.7182818283 : ℝ) ^ 2 * (1 + ((20.7 - 17.7351) - (2 : ℕ)) +
          ((20.7 - 17.7351) - (2 : ℕ)) ^ 2 / 2))) +
        2 * (1 / ((2.7182818283 : ℝ) ^ 1 * (1 + ((1 - 2 * (193/1000 : ℝ)) * (20.7 - 17.7351) - (1 : ℕ)) +
          ((1 - 2 * (193/1000 : ℝ)) * (20.7 - 17.7351) - (1 : ℕ)) ^ 2 / 2))) ≤ 1.4525 := by norm_num
      linarith)
    (by norm_num) (by norm_num) (by
      have hW := wsum_511_2047
      have he : ∑ r ∈ (Ioc 511 2047).filter Nat.Prime, (1 : ℝ) / (4 * (r : ℝ) * ((r : ℝ) - 1)) =
          1 / 4 * ∑ r ∈ (Ioc 511 2047).filter Nat.Prime, (1 : ℝ) / ((r : ℝ) * ((r : ℝ) - 1)) := by
        rw [mul_sum]; refine sum_congr rfl (fun r _ => ?_)
        rw [div_mul_div_comm, one_mul, mul_assoc]
      rw [he]; linarith)
  have C1 := count_term hNpos hLdef hL ((Ioc 511 2047).filter Nat.Prime) 512 (by
      calc ((Ioc 511 2047).filter Nat.Prime).card
          ≤ ((Ioc 511 2047).filter (fun n => n % 6 = 1 ∨ n % 6 = 5)).card := by
            apply card_le_card; intro r hr
            rw [mem_filter] at hr ⊢
            refine ⟨hr.1, ?_⟩
            have h1 := (mem_Ioc.mp hr.1).1
            have h2 := hr.2.eq_one_or_self_of_dvd 2
            have h3 := hr.2.eq_one_or_self_of_dvd 3
            by_contra hc
            have : r % 6 = 0 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 := by omega
            rcases this with h | h | h | h
            · rcases h2 (by omega) with h' | h' <;> omega
            · rcases h2 (by omega) with h' | h' <;> omega
            · rcases h3 (by omega) with h' | h' <;> omega
            · rcases h2 (by omega) with h' | h' <;> omega
        _ = 512 := by decide +kernel)
    (cnt_le' 512 (a := 1 - 193/1000) (c := 0.012639232) (E₀ := 17357612) (by norm_num) (by norm_num) hL
      (le_trans (by norm_num) (exp_ge_q 16 (y := (1 - 193/1000) * 20.7) (by norm_num)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have G1' := mul_le_mul_of_nonneg_right G1 hLpos.le
  rw [add_mul, div_mul_cancel₀ _ hLpos.ne'] at G1'
  have hk : 1 / (193/1000 : ℝ) * (N : ℝ) * 1.4525 * 5.2208e-05 * 6.9817 ≤ (0.003354 - 0.012639232 / 20.7) * N := by
    have : 1 / (193/1000 : ℝ) * 1.4525 * 5.2208e-05 * 6.9817 ≤ 0.003354 - 0.012639232 / 20.7 := by norm_num
    nlinarith
  linarith

set_option maxHeartbeats 4000000 in
/-- LEAF, class MEDIUM. **The primes `2047 < r ≤ Q`, `Q = 80⌈log N⌉`.** Such an `r` exists only when
`⌈log N⌉ ≥ 26`, so `L = log N > 25`. Then `log 12Q² ≤ 17.7814 + (L - 25)/13` and
`λ = L - log 12Q² ≥ 7.2186`, `L ≤ 3.47 λ`; Brun-Titchmarsh `D_card_le` at `θ = 237/1000`,
`F ≤ 1.049`, the weight `Σ 1/4r(r - 1) ≤ 1/8188` and the count `#T ≤ 84 L` with
`84 L² ≤ 0.000273 e^{0.763 L}` from `L ≥ 25` give `0.0022 N / log N`. -/
theorem grpQ (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊) :
    (∑ r ∈ T, ((D N a r).card : ℝ)) * Real.log N ≤ 0.0022 * N := by
  sorry

set_option maxHeartbeats 4000000 in
/-- LEAF, class MEDIUM. **The tail `Q < r ≤ √N`, `Q = 80⌈log N⌉`.** By `D_card_triv` each set has at
most `N/12r² + 1 ≤ N/12r(r - 1) + 1` elements, so the sum is at most `N/12Q + s` with
`s = ⌊√N⌋`. Then `N L/12Q ≤ N/960`, and `L ≤ 2 log(s + 1) ≤ 0.0007 s` for `s ≥ 31622`, so
`s L ≤ 0.0007 N`. -/
theorem tail12 (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) (T : Finset ℕ)
    (hT : ∀ r ∈ T, r.Prime ∧ 80 * ⌈Real.log N⌉₊ < r ∧ r ≤ Nat.sqrt N) :
    (∑ r ∈ T, ((D N a r).card : ℝ)) * Real.log N ≤ 0.00175 * N := by
  sorry

set_option maxHeartbeats 4000000 in
/-- **The bad primes for `5 ≤ r ≤ √N`, from `10^9`.** PROVED from the group leaves: the twelve groups to
`2047`, `grpQ` and `tail12` sum to `0.123435 ≤ 0.124`. -/
theorem bad12_le (N a : ℕ) (hN : (10 ^ 9 : ℝ) ≤ N) :
    (∑ r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime, ((D N a r).card : ℝ)) * Real.log N ≤
      0.124 * N := by
  have hNpos : (0 : ℝ) < N := by linarith
  have hLpos : 0 < Real.log N := by linarith [log_ge_207 hN]
  have h0 : ∀ r, (0 : ℝ) ≤ ((D N a r).card : ℝ) := fun r => Nat.cast_nonneg _
  have hsmall : (Icc 5 127).filter Nat.Prime ⊆ ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) := by
    decide +kernel
  have hsub : (Icc 5 (Nat.sqrt N)).filter Nat.Prime ⊆ ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime) ∪ ((Ioc 511 2047).filter Nat.Prime) ∪ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊)) ∪ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 80 * ⌈Real.log N⌉₊ < r)) := by
    intro r hr
    rw [mem_filter, mem_Icc] at hr
    obtain ⟨⟨h5, hs⟩, hp⟩ := hr
    have hS : r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime := by
      rw [mem_filter, mem_Icc]; exact ⟨⟨h5, hs⟩, hp⟩
    by_cases h127 : r ≤ 127
    · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
      exact hsmall (by rw [mem_filter, mem_Icc]; exact ⟨⟨h5, h127⟩, hp⟩)
    by_cases h511 : r ≤ 511
    · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_right
      rw [mem_filter, mem_Ioc]; exact ⟨⟨by omega, h511⟩, hp⟩
    by_cases h2047 : r ≤ 2047
    · apply mem_union_left; apply mem_union_left; apply mem_union_right
      rw [mem_filter, mem_Ioc]; exact ⟨⟨by omega, h2047⟩, hp⟩
    by_cases hQ : r ≤ 80 * ⌈Real.log N⌉₊
    · apply mem_union_left; apply mem_union_right
      rw [mem_filter]; exact ⟨hS, by omega, hQ⟩
    · apply mem_union_right
      rw [mem_filter]; exact ⟨hS, by omega⟩
  have hU := sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => h0 r)
  have u14 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime) ∪ ((Ioc 511 2047).filter Nat.Prime) ∪ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊))) (t := (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 80 * ⌈Real.log N⌉₊ < r))) h0
  have u13 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime) ∪ ((Ioc 511 2047).filter Nat.Prime)) (t := (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊))) h0
  have u12 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ) ∪ ((Ioc 127 511).filter Nat.Prime)) (t := ((Ioc 511 2047).filter Nat.Prime)) h0
  have u11 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ) ∪ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ)) (t := ((Ioc 127 511).filter Nat.Prime)) h0
  have u10 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ) ∪ ({53, 59, 61, 67, 71, 73} : Finset ℕ)) (t := ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ)) h0
  have u9 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ) ∪ ({37, 41, 43, 47} : Finset ℕ)) (t := ({53, 59, 61, 67, 71, 73} : Finset ℕ)) h0
  have u8 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ) ∪ ({29, 31} : Finset ℕ)) (t := ({37, 41, 43, 47} : Finset ℕ)) h0
  have u7 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ) ∪ ({23} : Finset ℕ)) (t := ({29, 31} : Finset ℕ)) h0
  have u6 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ) ∪ ({17, 19} : Finset ℕ)) (t := ({23} : Finset ℕ)) h0
  have u5 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ) ∪ ({13} : Finset ℕ)) (t := ({17, 19} : Finset ℕ)) h0
  have u4 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ) ∪ ({11} : Finset ℕ)) (t := ({13} : Finset ℕ)) h0
  have u3 := sum_union_le_aux (s := ({5} : Finset ℕ) ∪ ({7} : Finset ℕ)) (t := ({11} : Finset ℕ)) h0
  have u2 := sum_union_le_aux (s := ({5} : Finset ℕ)) (t := ({7} : Finset ℕ)) h0
  have g_grp_5 := grp_5 N a hN
  have g_grp_7 := grp_7 N a hN
  have g_grp_11 := grp_11 N a hN
  have g_grp_13 := grp_13 N a hN
  have g_grp_17_19 := grp_17_19 N a hN
  have g_grp_23 := grp_23 N a hN
  have g_grp_29_31 := grp_29_31 N a hN
  have g_grp_37_47 := grp_37_47 N a hN
  have g_grp_53_73 := grp_53_73 N a hN
  have g_grp_79_127 := grp_79_127 N a hN
  have g_grp_127_511 := grp_127_511 N a hN
  have g_grp_511_2047 := grp_511_2047 N a hN
  have gQ := grpQ N a hN (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter
    (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊)) (fun r hr => by
      rw [mem_filter, mem_filter, mem_Icc] at hr; exact ⟨hr.1.2, hr.2.1, hr.2.2⟩)
  have gT := tail12 N a hN (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter
    (fun r => 80 * ⌈Real.log N⌉₊ < r)) (fun r hr => by
      rw [mem_filter, mem_filter, mem_Icc] at hr; exact ⟨hr.1.2, hr.2, hr.1.1.2⟩)
  have hS : ∑ r ∈ (Icc 5 (Nat.sqrt N)).filter Nat.Prime, ((D N a r).card : ℝ) ≤
      ∑ r ∈ ({5} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({7} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({11} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({13} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({17, 19} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({23} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({29, 31} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({37, 41, 43, 47} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({53, 59, 61, 67, 71, 73} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ({79, 83, 89, 97, 101, 103, 107, 109, 113, 127} : Finset ℕ), ((D N a r).card : ℝ) +
      ∑ r ∈ ((Ioc 127 511).filter Nat.Prime), ((D N a r).card : ℝ) +
      ∑ r ∈ ((Ioc 511 2047).filter Nat.Prime), ((D N a r).card : ℝ) +
      ∑ r ∈ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 2047 < r ∧ r ≤ 80 * ⌈Real.log N⌉₊)), ((D N a r).card : ℝ) +
      ∑ r ∈ (((Icc 5 (Nat.sqrt N)).filter Nat.Prime).filter (fun r => 80 * ⌈Real.log N⌉₊ < r)), ((D N a r).card : ℝ) := by
    linarith
  have hSL := mul_le_mul_of_nonneg_right hS hLpos.le
  simp only [add_mul] at hSL
  linarith

/-- **Odd `N > 10^9`, CONDITIONAL ON `AP12LowerFrom 0.13 (10^9)`.** PROVED from `bad12_le`. -/
theorem dudek_odd_from_1e9_013 (hA : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9)) (N : ℕ)
    (hO : Odd N) (hN : 10 ^ 9 < N) :
    ∃ p, p.Prime ∧ p < N ∧ Squarefree (N - p) := by
  by_contra hno
  have hNR : (10 ^ 9 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hL : 20.7 ≤ Real.log N := log_ge_207 hNR
  have hLpos : 0 < Real.log N := by linarith
  obtain ⟨a, ha12, ha⟩ := exists_class12 hO
  have hlow := hA a N ha12 hN.le
  have hc := card_le_sumD ha hno
  have hb := bad12_le N a hNR
  have h1 : 0.13 * (N : ℝ) < ((primesAP N 12 a).card : ℝ) * Real.log N := by
    rwa [div_lt_iff₀ hLpos] at hlow
  have h2 := mul_le_mul_of_nonneg_right hc hLpos.le
  have hNpos : (0 : ℝ) < N := by linarith
  linarith

/-- **Every odd `N ≥ 3` is a prime plus a positive square-free number, CONDITIONAL ON
`DudekOdd2017.AP12LowerFrom 0.13 (10^9)` only.** Below `10^9` the PROVED chain
`U1497DudekAll.sqf_upTo_1e9_split`, above it `dudek_odd_from_1e9_013`. -/
theorem dudek_odd_from_ap12_013 (hA : DudekOdd2017.AP12LowerFrom 0.13 (10 ^ 9)) (N : ℕ)
    (hO : Odd N) (h3 : 3 ≤ N) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ Squarefree m ∧ N = p + m := by
  rw [← dudekAt_iff]
  by_cases hN : N ≤ 10 ^ 9
  · exact LeanLab.AlmostPrimes.U1497DudekAll.sqf_upTo_1e9_split N h3 hN
  · exact dudek_odd_from_1e9_013 hA N hO (by omega)

end LeanLab.AlmostPrimes.DudekOdd12Rebuilt

#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.cnt_le_base
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.D_card_triv
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.card_le_sumD
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_5
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_7
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_11
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_13
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_17_19
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_23
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_29_31
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_37_47
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_53_73
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_79_127
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_127_511
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grp_511_2047
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.grpQ
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.tail12
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.bad12_le
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.dudek_odd_from_1e9_013
#print axioms LeanLab.AlmostPrimes.DudekOdd12Rebuilt.dudek_odd_from_ap12_013
