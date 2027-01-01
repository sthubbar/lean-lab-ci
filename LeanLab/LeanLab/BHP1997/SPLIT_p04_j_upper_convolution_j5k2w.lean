/-
Split of the sealed statement p04_j_upper_convolution_j5k2w into smaller leaves:
the multiplicative size bound for ordered prime pairs, the map of the pair
convolution into the bounded divisor set, the two directions of the fiber
bijection over each divisor, and the card collapse of the convolution sum.
The assembly theorem p04_j_upper_convolution_j5k2w_split has the exact target
statement and is proved from the five leaves without using the target theorem.
New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_p04_j_printed_51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step: the size step of the divisor bound. An ordered pair of primes
p1 and p2 with p1 below the fourth cutoff and p2 below p1 has product below the
two half-exponent cutoff, that is upperC4 plus upperC4 as exponents. -/
theorem p04_j_pair_size_bound_j5k2w {ε : ℝ} (Y : ℝ) (hY : 1 ≤ Y)
    {p1 p2 : ℕ} (hp1 : (p1 : ℝ) < Y ^ upperC4 ε) (hp2 : (p2 : ℝ) < (p1 : ℝ)) :
    (p1 : ℝ) * p2 ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
  have hY0 : (0 : ℝ) < Y := by linarith
  have hc40 : (0 : ℝ) ≤ Y ^ upperC4 ε := le_of_lt (Real.rpow_pos_of_pos hY0 _)
  have hp2' : (p2 : ℝ) ≤ Y ^ upperC4 ε := le_of_lt (lt_trans hp2 hp1)
  have hσ : (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε : ℝ) = upperC4 ε + upperC4 ε := by
    unfold upperC4; ring
  rw [hσ, Real.rpow_add hY0]
  exact mul_le_mul (le_of_lt hp1) hp2' (Nat.cast_nonneg _) hc40

/-- LEAF: Step: the convolution maps into the bounded divisor set. An ordered
pair of primes p1 and p2 with p1 a prime factor of k, p2 a prime factor of
k / p1 and p2 below p1, divides k with product below the two
half-exponent cutoff; this places the pair sum inside the filtered divisor
sum. -/
theorem p04_j_pair_product_mem_j5k2w {ε : ℝ} (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x)
    {p1 p2 : ℕ}
    (hp1 : p1 ∈ k.primeFactors.filter (fun p : ℕ =>
      (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε))
    (hp2 : p2 ∈ (k / p1).primeFactors.filter (fun p : ℕ =>
      (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))) :
    p1 * p2 ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := by
    have h2 : (0 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le h2 hx
  have hkmem : k ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := hk
  rw [Finset.mem_Ioc] at hkmem
  have hkY : x ^ (11 / 20 + ε) < (k : ℝ) := by
    have hfl : x ^ (11 / 20 + ε) < (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
      have h1n : ⌊x ^ (11 / 20 + ε)⌋₊ + 1 ≤ k := Nat.succ_le_of_lt hkmem.1
      exact_mod_cast h1n
    linarith
  have hkcast : (0 : ℝ) < (k : ℝ) := lt_trans hY0 hkY
  have hk0 : k ≠ 0 := by exact_mod_cast ne_of_gt hkcast
  simp only [Finset.mem_filter] at hp1
  obtain ⟨hp1pf, hp1c1, hp1c4⟩ := hp1
  simp only [Finset.mem_filter] at hp2
  obtain ⟨hp2pf, hp2c1, hp2c4⟩ := hp2
  have hp1dvd : p1 ∣ k := (Nat.mem_primeFactors.mp hp1pf).2.1
  have hp2dvd : p2 ∣ k / p1 := (Nat.mem_primeFactors.mp hp2pf).2.1
  have hY1 : (1 : ℝ) ≤ x ^ (11 / 20 + ε) := le_trans (by norm_num) hx
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [Nat.mem_divisors]
    exact ⟨Nat.mul_dvd_of_dvd_div hp1dvd hp2dvd, hk0⟩
  · show ((p1 * p2 : ℕ) : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
    rw [Nat.cast_mul]
    exact p04_j_pair_size_bound_j5k2w (x ^ (11 / 20 + ε)) hY1 hp1c4 hp2c4

/-- LEAF: Step: the forward direction of the fiber bijection. A pair ⟨p1, p2⟩
in the fiber over n of the pair product map has p2 among the counted prime
factors of n: p2 is prime, n / p2 = p1 is prime and the cutoff chain passes to
the casts. -/
theorem p04_j_fiber_mem_forward_j5k2w {ε : ℝ} (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x)
    {n : ℕ} (hn : n ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)))
    {y : Σ _ : ℕ, ℕ}
    (hy : y ∈ ((k.primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)
          ).sigma (fun p1 => (k / p1).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)))).filter
      (fun y : Σ _ : ℕ, ℕ => y.1 * y.2 = n)) :
    y.2 ∈ n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧
      (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧
      ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε) := by
  obtain ⟨p1, p2⟩ := y
  rw [Finset.mem_filter] at hy
  obtain ⟨hxmem, hg⟩ := hy
  have hg' : p1 * p2 = n := hg
  rw [Finset.mem_sigma] at hxmem
  obtain ⟨hp1mem, hp2mem⟩ := hxmem
  simp only [Finset.mem_filter] at hp1mem
  obtain ⟨hp1pf, hp1c1, hp1c4⟩ := hp1mem
  simp only [Finset.mem_filter] at hp2mem
  obtain ⟨hp2pf, hp2c1, hp2c4⟩ := hp2mem
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := by
    have h2 : (0 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le h2 hx
  have hc10 : (0 : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε := Real.rpow_pos_of_pos hY0 _
  have hp1pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le hc10 hp1c1
  have hp2pos : (0 : ℝ) < (p2 : ℝ) := lt_of_lt_of_le hc10 hp2c1
  have hp1ne : p1 ≠ 0 := by exact_mod_cast ne_of_gt hp1pos
  have hp2ne : p2 ≠ 0 := by exact_mod_cast ne_of_gt hp2pos
  have hdiv : p1 * p2 / p2 = p1 := by
    rw [mul_comm]; exact Nat.mul_div_cancel_left p1 (Nat.pos_of_ne_zero hp2ne)
  rw [← hg']
  simp only [Finset.mem_filter]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mem_primeFactors]
    exact ⟨(Nat.mem_primeFactors.mp hp2pf).1, ⟨p1, mul_comm p1 p2⟩,
      Nat.mul_ne_zero hp1ne hp2ne⟩
  · show Nat.Prime (p1 * p2 / p2)
    rw [hdiv]
    exact (Nat.mem_primeFactors.mp hp1pf).1
  · exact hp2c1
  · show (p2 : ℝ) < ((p1 * p2 / p2 : ℕ) : ℝ)
    rw [hdiv]
    exact hp2c4
  · show ((p1 * p2 / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
    rw [hdiv]
    exact hp1c4

/-- LEAF: Step: the backward direction of the fiber bijection. A counted prime
factor p2 of n produces the pair ⟨n / p2, p2⟩ in the fiber over n of the pair
product map: n / p2 is a prime factor of k below its cutoff, and p2 is a prime
factor of k / (n / p2) below p1 = n / p2. -/
theorem p04_j_fiber_mem_backward_j5k2w {ε : ℝ} (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x)
    {n : ℕ} (hn : n ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)))
    {p2 : ℕ} (hp2 : p2 ∈ n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧
      (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧
      ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)) :
    (⟨n / p2, p2⟩ : Σ _ : ℕ, ℕ) ∈ ((k.primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)
          ).sigma (fun p1 => (k / p1).primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ)))).filter
      (fun y : Σ _ : ℕ, ℕ => y.1 * y.2 = n) := by
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := by
    have h2 : (0 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le h2 hx
  rw [Finset.mem_filter] at hp2
  obtain ⟨hp2pf, hPprime, hPc1, hPlt, hP4⟩ := hp2
  have hp2prime : p2.Prime := (Nat.mem_primeFactors.mp hp2pf).1
  have hp2dvd : p2 ∣ n := (Nat.mem_primeFactors.mp hp2pf).2.1
  have hn0n : n ≠ 0 := (Nat.mem_primeFactors.mp hp2pf).2.2
  have hp2ne : p2 ≠ 0 := hp2prime.ne_zero
  have hn' : n = n / p2 * p2 := (Nat.div_mul_cancel hp2dvd).symm
  have hnp2ne : n / p2 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hn'
    exact hn0n hn'
  have hkmem : k ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := hk
  rw [Finset.mem_Ioc] at hkmem
  have hkY : x ^ (11 / 20 + ε) < (k : ℝ) := by
    have hfl : x ^ (11 / 20 + ε) < (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
      have h1n : ⌊x ^ (11 / 20 + ε)⌋₊ + 1 ≤ k := Nat.succ_le_of_lt hkmem.1
      exact_mod_cast h1n
    linarith
  have hkcast : (0 : ℝ) < (k : ℝ) := lt_trans hY0 hkY
  have hk0 : k ≠ 0 := by exact_mod_cast ne_of_gt hkcast
  simp only [Finset.mem_filter] at hn
  obtain ⟨hnd, _⟩ := hn
  rw [Nat.mem_divisors] at hnd
  obtain ⟨hnd, _⟩ := hnd
  obtain ⟨t, htk⟩ := hnd
  have ht : t ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at htk
    exact hk0 htk
  have hdiv : k / (n / p2) = p2 * t := by
    have hk' : k = n / p2 * (p2 * t) := by
      calc k = n * t := htk
        _ = (n / p2 * p2) * t := by rw [Nat.div_mul_cancel hp2dvd]
        _ = n / p2 * (p2 * t) := by ring
    rw [hk']
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hnp2ne)
  rw [Finset.mem_filter]
  refine ⟨?_, Nat.div_mul_cancel hp2dvd⟩
  rw [Finset.mem_sigma]
  refine ⟨?_, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨?_, ?_, hP4⟩
    · rw [Nat.mem_primeFactors]
      exact ⟨hPprime, dvd_trans (Nat.div_dvd_of_dvd hp2dvd) ⟨t, htk⟩, hk0⟩
    · show (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ ((n / p2 : ℕ) : ℝ)
      exact le_trans hPc1 (le_of_lt hPlt)
  · rw [Finset.mem_filter]
    refine ⟨?_, hPc1, hPlt⟩
    rw [Nat.mem_primeFactors]
    refine ⟨hp2prime, ?_, ?_⟩
    · rw [hdiv]
      exact ⟨t, rfl⟩
    · rw [hdiv]
      exact Nat.mul_ne_zero hp2ne ht

/-- LEAF: Step: the cardinality collapse. Each counted prime factor of n
contributes one copy of the same summand, so the cardinality of the counted
prime factors times the summand equals the counted sum over those
factors. -/
theorem p04_j_card_upperRough_sum_j5k2w (x : ℝ) (k : ℕ) (n : ℕ) (ε : ℝ) :
    ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧
        ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) *
        upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)
    = ∑ p2 ∈ n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧
        ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
        upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  rw [Finset.sum_const, nsmul_eq_mul]

-- Assemble: unfold the ordered prime-pair sum, collapse the cardinality
-- factor with the cardinality leaf, regroup pairs by their product with the
-- fiberwise reindexing, and close each fiber with the bijection leaves.
theorem p04_j_upper_convolution_j5k2w_split {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperJ ε (x ^ (11 / 20 + ε)) k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) *
        upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hY0 : (0 : ℝ) < x ^ (11 / 20 + ε) := by
    have h2 : (0 : ℝ) < (2 : ℝ) := by norm_num
    exact lt_of_lt_of_le h2 hx
  have hkmem : k ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊ ⌊2 * x ^ (11 / 20 + ε)⌋₊ := hk
  rw [Finset.mem_Ioc] at hkmem
  have hkY : x ^ (11 / 20 + ε) < (k : ℝ) := by
    have hfl : x ^ (11 / 20 + ε) < (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (⌊x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
      have h1n : ⌊x ^ (11 / 20 + ε)⌋₊ + 1 ≤ k := Nat.succ_le_of_lt hkmem.1
      exact_mod_cast h1n
    linarith
  have hkcast : (0 : ℝ) < (k : ℝ) := lt_trans hY0 hkY
  have hk0 : k ≠ 0 := by exact_mod_cast ne_of_gt hkcast
  unfold upperJ
  have hcard : (∑ n ∈ k.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε))
      = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        ∑ p2 ∈ n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) :=
    Finset.sum_congr rfl (fun n _ => p04_j_card_upperRough_sum_j5k2w x k n ε)
  rw [hcard, Finset.sum_sigma']
  have hmap : ∀ y ∈ (k.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)
      ).sigma (fun p1 => (k / p1).primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))),
      y.1 * y.2 ∈ k.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := by
    intro ⟨p1, p2⟩ hy
    rw [Finset.mem_sigma] at hy
    obtain ⟨hp1mem, hp2mem⟩ := hy
    show p1 * p2 ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))
    exact p04_j_pair_product_mem_j5k2w x hx k hk hp1mem hp2mem
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun y : Σ _ : ℕ, ℕ => y.1 * y.2) hmap (fun y => upperRough (k / y.1 / y.2) ((x ^ (11 / 20 + ε)) ^ upperC1 ε))]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hnT : n ∈ k.divisors.filter (fun n : ℕ =>
      (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) := hn
  simp only [Finset.mem_filter] at hn
  obtain ⟨hnd, _⟩ := hn
  rw [Nat.mem_divisors] at hnd
  obtain ⟨hnd, _⟩ := hnd
  have hn0n : n ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hnd
    exact hk0 hnd
  refine Finset.sum_bij' (fun y _ => y.2) (fun p2 _ => ⟨n / p2, p2⟩) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    exact p04_j_fiber_mem_forward_j5k2w x hx k hk hnT hy
  · intro p2 hp2
    exact p04_j_fiber_mem_backward_j5k2w x hx k hk hnT hp2
  · intro y hy
    obtain ⟨p1, p2⟩ := y
    rw [Finset.mem_filter] at hy
    obtain ⟨-, hg⟩ := hy
    have hg' : p1 * p2 = n := hg
    have hp2ne : p2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hg'
      exact hn0n hg'.symm
    show (⟨n / p2, p2⟩ : Σ _ : ℕ, ℕ) = ⟨p1, p2⟩
    rw [Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hp2ne) hg'.symm]
  · intro p2 _
    rfl
  · intro y hy
    obtain ⟨p1, p2⟩ := y
    rw [Finset.mem_filter] at hy
    obtain ⟨-, hg⟩ := hy
    have hg' : p1 * p2 = n := hg
    show upperRough (k / p1 / p2) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)
        = upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)
    rw [Nat.div_div_eq_div_mul, hg']
