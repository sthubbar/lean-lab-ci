/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: Mertens bounds for the primes below z.
AI wrote the Lean code. Goldbach is open.
-/
import Mathlib

namespace LeanLab.BHP1997.S4Rough

section Helpers

open Real Finset Chebyshev

/-- Legendre lower half: n Σ_{p ≤ n} log p / p - θ(n) ≤ log n!. Copied from
LeanLab/AlmostPrimes/Decomp1528a.lean, sum_sub_theta_le_log_factorial. -/
private theorem sum_sub_theta_le_log_factorial (n : ℕ) :
    (n : ℝ) * ∑ p ∈ Nat.primesLE n, log p / p - θ n ≤ log (n.factorial : ℝ) := by
  have hfac : log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log p := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finsupp.sum_of_support_subset
    · intro p hp
      rw [Nat.support_factorization] at hp
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hle := (Nat.Prime.dvd_factorial hpp).1 (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter, mem_Icc]
      exact ⟨⟨Nat.zero_le _, hle⟩, hpp⟩
    · intro p _; simp
  rw [hfac, theta_eq_sum_primesLE_log, mul_sum, ← sum_sub_distrib]
  apply sum_le_sum
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hlog : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpp.one_le)
  have hleg : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hpp (b := Nat.log p n + 2) (by omega)]
    simpa only [pow_one] using
      (Finset.single_le_sum (f := fun i : ℕ => n / p ^ i) (fun i _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp))
  have hfloor : (n : ℝ) / p - 1 ≤ ((n / p : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hp0]
    have hlt : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add (a := n) hpp.pos
    nlinarith
  have hcast : ((n / p : ℕ) : ℝ) ≤ (n.factorial.factorization p : ℝ) := by
    exact_mod_cast hleg
  calc (n : ℝ) * (log p / p) - log p = ((n : ℝ) / p - 1) * log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hfloor.trans hcast) hlog

/-- log n! ≤ n log n. Copied from LeanLab/AlmostPrimes/Decomp1528a.lean, log_factorial_le. -/
private theorem log_factorial_le (n : ℕ) : log (n.factorial : ℝ) ≤ (n : ℝ) * log n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc log (n.factorial : ℝ) ≤ log ((n : ℝ) ^ n) := Real.log_le_log hf h1
    _ = (n : ℝ) * log n := by rw [Real.log_pow]

/-- Mertens' first theorem, upper half: Σ_{p ≤ n} log p / p ≤ log n + log 4. Copied from
LeanLab/AlmostPrimes/Decomp1528a.lean, mertens1_upper_nat. -/
private theorem mertens1_upper_nat (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, log p / p ≤ log n + log 4 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := sum_sub_theta_le_log_factorial n
  have h2 := log_factorial_le n
  have h3 := theta_le_log4_mul_x (x := (n : ℝ)) hn'.le
  have h4 : (n : ℝ) * ∑ p ∈ Nat.primesLE n, log p / p ≤ (n : ℝ) * (log n + log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left h4 hn'

/-- Mertens' first theorem over Icc 1 N with an indicator, weak constant 3. After
LeanLab/PNTSieve/MertensUpper.lean, C_eq and C_le. -/
private theorem mertens1_ite (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (if n.Prime then Real.log n / n else 0) ≤ Real.log N + 3 := by
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith
  have he : ∑ n ∈ Icc 1 N, (if n.Prime then Real.log n / n else 0) =
      ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_Icc, Nat.primesLE, Nat.primesBelow, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  rw [he]
  linarith [mertens1_upper_nat N hN]

/-- Discrete Abel summation against 1 / log n. After LeanLab/PNTSieve/MertensUpper.lean,
abel. -/
private theorem abel (c : ℕ → ℝ) (hc1 : c 1 = 0) (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Icc 1 N, c n / Real.log n = (∑ n ∈ Icc 1 N, c n) / Real.log N +
      ∑ n ∈ Ico 2 N, (∑ m ∈ Icc 1 n, c m) *
        (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
      have h12 : Icc 1 2 = {1, 2} := by decide
      simp [h12, hc1]
  | succ N hN ih =>
      have h1 : ∑ n ∈ Icc 1 (N + 1), c n / Real.log n =
          ∑ n ∈ Icc 1 N, c n / Real.log n + c (N + 1) / Real.log ((N : ℝ) + 1) := by
        rw [sum_Icc_succ_top (by omega)]; push_cast; ring
      have h2 : ∑ n ∈ Icc 1 (N + 1), c n = ∑ n ∈ Icc 1 N, c n + c (N + 1) := by
        rw [sum_Icc_succ_top (by omega)]
      rw [h1, h2, ih, sum_Ico_succ_top hN]
      push_cast
      ring

/-- Telescoping over Ico 2 N. Copied from LeanLab/PNTSieve/MertensUpper.lean, tele_sum. -/
private theorem tele_sum (N : ℕ) (hN : 2 ≤ N) (g : ℕ → ℝ) :
    ∑ n ∈ Ico 2 N, (g (n + 1) - g n) = g N - g 2 := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih => rw [sum_Ico_succ_top hN, ih]; ring

/-- Mertens' second theorem, upper bound: Σ_{p ≤ N} 1/p ≤ log log N + 12 for N ≥ 2. After
LeanLab/PNTSieve/MertensUpper.lean, sum_inv_primes_le. -/
private theorem sum_inv_primes_loglog (N : ℕ) (hN : 2 ≤ N) :
    ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤ Real.log (Real.log N) + 12 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hL0 : 0 < Real.log N := by linarith
  have hE : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p =
      ∑ n ∈ Icc 1 N, (if n.Prime then Real.log n / n else 0) / Real.log n := by
    rw [sum_filter]
    refine sum_congr rfl (fun n hn => ?_)
    split_ifs with hp
    · have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hp.one_lt)
      field_simp
    · simp
  rw [hE, abel (fun n : ℕ => if n.Prime then Real.log n / n else 0)
    (by simp [Nat.not_prime_one]) N hN]
  have hb : (∑ n ∈ Icc 1 N, (if n.Prime then Real.log n / n else 0)) / Real.log N ≤
      1 + 7 / Real.log N := by
    rw [div_le_iff₀ hL0, add_mul, one_mul, div_mul_cancel₀ _ hL0.ne']
    linarith [mertens1_ite N (by omega)]
  have hterm : ∀ n ∈ Ico 2 N, (∑ m ∈ Icc 1 n, (if m.Prime then Real.log m / m else 0)) *
        (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
      (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) +
        7 * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    intro n hn
    rw [mem_Ico] at hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hd : 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hl (Real.log_le_log (by linarith) (by linarith))
    have hC := mertens1_ite n (by omega)
    have h1 : (∑ m ∈ Icc 1 n, (if m.Prime then Real.log m / m else 0)) *
          (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        (Real.log n + 7) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    have h2 : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
      rw [← Real.log_div hl1.ne' hl.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos hl1 hl)
      rw [inv_div] at this
      have e : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
          1 - Real.log n / Real.log ((n : ℝ) + 1) := by field_simp
      rw [e]; exact this
    nlinarith
  have hs := sum_le_sum hterm
  rw [sum_add_distrib, ← mul_sum] at hs
  have ht1 : ∑ n ∈ Ico 2 N, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
      Real.log (Real.log N) - Real.log (Real.log 2) := by
    have := tele_sum N hN (fun n => Real.log (Real.log n))
    push_cast at this
    exact this
  have ht2 : ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
      1 / Real.log 2 - 1 / Real.log N := by
    have := tele_sum N hN (fun n => -(1 / Real.log n))
    push_cast at this
    rw [show ∑ n ∈ Ico 2 N, (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
        ∑ n ∈ Ico 2 N, (-(1 / Real.log ((n : ℝ) + 1)) - -(1 / Real.log n)) from
      sum_congr rfl (fun n _ => by ring), this]
    ring
  rw [ht1, ht2] at hs
  have hl2a : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h7 : 7 / Real.log 2 ≤ 10.11 := by rw [div_le_iff₀ hlog2]; linarith
  have hll2 : -Real.log (Real.log 2) ≤ 0.45 := by
    have := Real.one_sub_inv_le_log_of_pos hlog2
    have hinv : (Real.log 2)⁻¹ ≤ 1.443 := by
      rw [inv_le_comm₀ hlog2 (by norm_num)]; norm_num; linarith
    linarith
  have e1 : 7 / Real.log N = 7 * (1 / Real.log N) := by ring
  have e2 : 7 / Real.log 2 = 7 * (1 / Real.log 2) := by ring
  linarith

/-- -t - 2t² ≤ log(1 - t) for 0 ≤ t ≤ 1/2. Copied from LeanLab/PNTSieve/MertensProduct.lean. -/
private theorem log_one_sub_ge (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    -t - 2 * t ^ 2 ≤ Real.log (1 - t) := by
  have hpos : 0 < 1 - t := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - t) by positivity)
  rw [Real.log_div (by norm_num) hpos.ne', Real.log_one, zero_sub] at h
  have e : 1 / (1 - t) - 1 = t / (1 - t) := by field_simp; ring
  rw [e] at h
  have h2 : t / (1 - t) ≤ t + 2 * t ^ 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  linarith

/-- ∏ (1 - x_p) ≥ exp(-(Σ x_p + 2 Σ x_p²)) for 0 ≤ x_p ≤ 1/2. Copied from
LeanLab/PNTSieve/MertensProduct.lean. -/
private theorem prod_one_sub_ge_exp {α : Type*} (S : Finset α) (x : α → ℝ)
    (h0 : ∀ p ∈ S, 0 ≤ x p) (h1 : ∀ p ∈ S, x p ≤ 1 / 2) :
    Real.exp (-(∑ p ∈ S, x p + 2 * ∑ p ∈ S, x p ^ 2)) ≤ ∏ p ∈ S, (1 - x p) := by
  have hpos : ∀ p ∈ S, 0 < 1 - x p := fun p hp => by linarith [h1 p hp]
  have hprod : ∏ p ∈ S, (1 - x p) = Real.exp (∑ p ∈ S, Real.log (1 - x p)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl (fun p hp => (Real.exp_log (hpos p hp)).symm)
  rw [hprod, Real.exp_le_exp, mul_sum, ← sum_add_distrib, ← sum_neg_distrib]
  exact sum_le_sum (fun p hp => by linarith [log_one_sub_ge (x p) (h0 p hp) (h1 p hp)])

/-- Σ_{n ≤ N} 1/n² ≤ 2. Copied from LeanLab/PNTSieve/MertensProduct.lean. -/
private theorem sum_inv_sq_le_two (N : ℕ) : ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0; simp
  · have hI : Icc 1 N = Ioc 0 N := by ext n; simp only [mem_Icc, mem_Ioc]; omega
    rw [hI, ← sum_Ioc_consecutive _ (Nat.zero_le 1) hN]
    have h := sum_Ioc_inv_sq_le_sub (α := ℝ) (k := 1) (n := N) one_ne_zero hN
    have h1 : ∑ n ∈ Ioc (0 : ℕ) 1, (1 : ℝ) / (n : ℝ) ^ 2 = 1 := by simp
    have h2 : ∑ n ∈ Ioc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 = ∑ n ∈ Ioc 1 N, ((n : ℝ) ^ 2)⁻¹ := by
      simp only [one_div]
    have : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
    rw [h1, h2]
    norm_num at h
    linarith

/-- ∏_{p ≤ N} (1 - 1/p) ≥ e^{-16} / log N for N ≥ 2. Copied from
LeanLab/PNTSieve/MertensProduct.lean, mertens_product_ge. -/
private theorem mertens_product_ge (N : ℕ) (hN : 2 ≤ N) :
    Real.exp (-16) / Real.log N ≤ ∏ p ∈ (Icc 1 N).filter Nat.Prime, (1 - (1 : ℝ) / p) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have h0 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, 0 ≤ (1 : ℝ) / p := fun p _ => by positivity
  have h1 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / p ≤ 1 / 2 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.two_le
    exact one_div_le_one_div_of_le (by norm_num) h2
  refine le_trans ?_ (prod_one_sub_ge_exp _ _ h0 h1)
  have hs := sum_inv_primes_loglog N hN
  have hsq : ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((1 : ℝ) / p) ^ 2 ≤ 2 := by
    refine le_trans ?_ (sum_inv_sq_le_two N)
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (le_of_eq (sum_congr rfl (fun n _ => by ring)))
  have hexp : Real.exp (-16) / Real.log N = Real.exp (-(Real.log (Real.log N) + 16)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log (Real.log N)), Real.exp_log hL0]; ring
  rw [hexp, Real.exp_le_exp]
  linarith

/-- The primes below m + 1 are the primes in Icc 1 m. -/
private theorem range_succ_filter_prime (m : ℕ) :
    (Finset.range (m + 1)).filter Nat.Prime = (Icc 1 m).filter Nat.Prime := by
  ext p
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨h, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  · rintro ⟨⟨_, h⟩, hp⟩; exact ⟨by omega, hp⟩

end Helpers

/-- The trivial bound for the reciprocals of the primes below z by the harmonic sum,
used to choose the truncation order in Brun's pure sieve. Class EASY.
PROVED fable-20261129 S4. -/
theorem sum_inv_primes_le (z : ℕ) (hz : 1 ≤ z) :
    ∑ p ∈ (Finset.range z).filter Nat.Prime, (p : ℝ)⁻¹ ≤ 1 + Real.log z := by
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 1 := ⟨z - 1, by omega⟩
  rw [range_succ_filter_prime]
  have h1 : ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, (p : ℝ)⁻¹ ≤
      ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have h2 : ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ = (harmonic m : ℝ) := by
    simp [harmonic_eq_sum_Icc]
  have h3 := harmonic_le_one_add_log m
  have h4 : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    · exact Real.log_le_log (by exact_mod_cast h) (by push_cast; linarith)
  linarith

/-- Mertens' third theorem as a lower bound, Hardy and Wright Theorem 429: the product
of 1 - 1/p over the primes below z is at least c / log z. Class MEDIUM.
PROVED fable-20261129 S4. -/
theorem mertens_prod_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ z : ℕ, 2 ≤ z →
      c / Real.log z ≤ ∏ p ∈ (Finset.range z).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  refine ⟨Real.exp (-16), Real.exp_pos _, fun z hz => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 1 := ⟨z - 1, by omega⟩
  rw [range_succ_filter_prime]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have hm1 : m = 1 := by omega
    subst hm1
    have hempty : (Finset.Icc 1 1).filter Nat.Prime = ∅ := by decide
    rw [hempty, Finset.prod_empty]
    have hl2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have he : Real.exp (-16) ≤ 1 / 2 := by
      have h := Real.add_one_le_exp (16 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hpos : (0 : ℝ) < Real.log ((1 + 1 : ℕ) : ℝ) := by
      norm_num; exact Real.log_pos (by norm_num)
    rw [div_le_one hpos]
    norm_num
    linarith
  · have h := mertens_product_ge m hm
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hL0 : 0 < Real.log m := Real.log_pos (by linarith)
    have hmono : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have h5 : Real.exp (-16) / Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-16) / Real.log m :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hL0 hmono
    refine h5.trans (h.trans (le_of_eq ?_))
    exact Finset.prod_congr rfl (fun p _ => by rw [one_div])

end LeanLab.BHP1997.S4Rough
