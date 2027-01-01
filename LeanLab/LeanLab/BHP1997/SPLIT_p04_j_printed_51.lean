/-
Split of the sealed statement p04_j_printed_51 into four smaller leaves:
the convolution identity for the coefficient, the divisor growth bound for the
prime-pair counting function, the divisor growth bound for the coefficient,
and the display 5.1 estimate for a general coefficient given as a displayed
convolution sum with a divisor bounded factor.
The assembly theorem p04_j_printed_51_split has the exact target statement and
is proved from the four leaves without using the target theorem. New file, no
new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleJ

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1. The coefficient is the double sum over ordered prime pairs, and
grouping the pairs by their product rewrites it as a displayed convolution sum
against the prime-pair counting function; this is the identity needed before the
display 5.1 estimate applies. -/
theorem p04_j_upper_convolution_j5k2w {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperJ ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  have hY2 : (2 : ℝ) ≤ Y := hx
  have hY0 : (0 : ℝ) < Y := by linarith
  have hkmem : k ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊ := by rw [hYdef]; exact hk
  rw [Finset.mem_Ioc] at hkmem
  have hkY : Y < (k : ℝ) := by
    have hfl : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
    have h1 : (⌊Y⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
      have h1n : ⌊Y⌋₊ + 1 ≤ k := Nat.succ_le_of_lt hkmem.1
      exact_mod_cast h1n
    linarith
  have hkcast : (0 : ℝ) < (k : ℝ) := lt_trans hY0 hkY
  have hk0 : k ≠ 0 := by exact_mod_cast ne_of_gt hkcast
  have hσ : (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε : ℝ) = upperC4 ε + upperC4 ε := by
    unfold upperC4; ring
  have hYσ : Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε : ℝ)
      = Y ^ upperC4 ε * Y ^ upperC4 ε := by
    rw [hσ, Real.rpow_add hY0]
  unfold upperJ
  set S1 := k.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) with hS1
  set T := k.divisors.filter (fun n : ℕ => (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) with hT
  set F : ℕ → Finset ℕ := fun n => n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ Y ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < Y ^ upperC4 ε) with hF
  have hcard_sum : ∀ n : ℕ, ((F n).card : ℝ) * upperRough (k / n) (Y ^ upperC1 ε)
      = ∑ p2 ∈ F n, upperRough (k / n) (Y ^ upperC1 ε) := fun n => by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_key : (∑ n ∈ T, ((F n).card : ℝ) * upperRough (k / n) (Y ^ upperC1 ε))
      = ∑ n ∈ T, ∑ p2 ∈ F n, upperRough (k / n) (Y ^ upperC1 ε) :=
    Finset.sum_congr rfl (fun n _ => hcard_sum n)
  rw [hcard_key]
  rw [Finset.sum_sigma']
  have hmap : ∀ x ∈ S1.sigma (fun p1 => (k / p1).primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))), x.1 * x.2 ∈ T := by
    intro ⟨p1, p2⟩ hx
    rw [Finset.mem_sigma] at hx
    obtain ⟨hp1mem, hp2mem⟩ := hx
    simp only [hS1, Finset.mem_filter] at hp1mem
    obtain ⟨hp1pf, hp1c1, hp1c4⟩ := hp1mem
    simp only [Finset.mem_filter] at hp2mem
    obtain ⟨hp2pf, hp2c1, hp2c4⟩ := hp2mem
    have hc10 : (0 : ℝ) < Y ^ upperC1 ε := Real.rpow_pos_of_pos hY0 _
    have hc40 : (0 : ℝ) ≤ Y ^ upperC4 ε := le_of_lt (Real.rpow_pos_of_pos hY0 _)
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le hc10 hp1c1
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := lt_of_lt_of_le hc10 hp2c1
    have hp1ne : p1 ≠ 0 := by exact_mod_cast ne_of_gt hp1pos
    have hp2ne : p2 ≠ 0 := by exact_mod_cast ne_of_gt hp2pos
    simp only [hT, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, hk0⟩
      have hp1dvd : p1 ∣ k := (Nat.mem_primeFactors.mp hp1pf).2.1
      have hp2dvd : p2 ∣ k / p1 := (Nat.mem_primeFactors.mp hp2pf).2.1
      exact Nat.mul_dvd_of_dvd_div hp1dvd hp2dvd
    · show ((p1 * p2 : ℕ) : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
      rw [Nat.cast_mul]
      calc (p1 : ℝ) * (p2 : ℝ) ≤ Y ^ upperC4 ε * Y ^ upperC4 ε :=
            mul_le_mul (le_of_lt hp1c4) (le_of_lt (lt_trans hp2c4 hp1c4))
              (Nat.cast_nonneg _) hc40
        _ = Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := hYσ.symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : Σ _ : ℕ, ℕ => x.1 * x.2) hmap
    (fun x => upperRough (k / x.1 / x.2) (Y ^ upperC1 ε))]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  simp only [hT, Finset.mem_filter] at hn
  obtain ⟨hnd, _⟩ := hn
  rw [Nat.mem_divisors] at hnd
  obtain ⟨hnd, _⟩ := hnd
  have hn0n : n ≠ 0 := by
    intro h
    rw [h, zero_dvd_iff] at hnd
    exact hk0 hnd
  refine Finset.sum_bij' (fun x _ => x.2) (fun p2 _ => ⟨n / p2, p2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨p1, p2⟩ := x
    rw [Finset.mem_filter] at hx
    obtain ⟨hxmem, hg⟩ := hx
    have hg' : p1 * p2 = n := hg
    rw [Finset.mem_sigma] at hxmem
    obtain ⟨hp1mem, hp2mem⟩ := hxmem
    simp only [hS1, Finset.mem_filter] at hp1mem
    obtain ⟨hp1pf, hp1c1, hp1c4⟩ := hp1mem
    simp only [Finset.mem_filter] at hp2mem
    obtain ⟨hp2pf, hp2c1, hp2c4⟩ := hp2mem
    rw [← hg']
    simp only [hF, Finset.mem_filter]
    have hc10 : (0 : ℝ) < Y ^ upperC1 ε := Real.rpow_pos_of_pos hY0 _
    have hp1pos : (0 : ℝ) < (p1 : ℝ) := lt_of_lt_of_le hc10 hp1c1
    have hp2pos : (0 : ℝ) < (p2 : ℝ) := lt_of_lt_of_le hc10 hp2c1
    have hp1ne : p1 ≠ 0 := by exact_mod_cast ne_of_gt hp1pos
    have hp2ne : p2 ≠ 0 := by exact_mod_cast ne_of_gt hp2pos
    have hdiv : p1 * p2 / p2 = p1 := by
      rw [mul_comm]; exact Nat.mul_div_cancel_left p1 (Nat.pos_of_ne_zero hp2ne)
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
    · show ((p1 * p2 / p2 : ℕ) : ℝ) < Y ^ upperC4 ε
      rw [hdiv]
      exact hp1c4
  · intro p2 hp2
    simp only [hF, Finset.mem_filter] at hp2
    obtain ⟨hp2pf, hPprime, hPc1, hPlt, hP4⟩ := hp2
    have hp2prime : p2.Prime := (Nat.mem_primeFactors.mp hp2pf).1
    have hp2dvd : p2 ∣ n := (Nat.mem_primeFactors.mp hp2pf).2.1
    have hp2ne : p2 ≠ 0 := hp2prime.ne_zero
    have hn' : n = n / p2 * p2 := (Nat.div_mul_cancel hp2dvd).symm
    have hnp2ne : n / p2 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hn'
      exact hn0n hn'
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
    simp only [hS1, Finset.mem_filter, Finset.mem_sigma]
    refine ⟨⟨⟨?_, ?_, hP4⟩, ⟨?_, hPc1, hPlt⟩⟩, Nat.div_mul_cancel hp2dvd⟩
    · rw [Nat.mem_primeFactors]
      exact ⟨hPprime, dvd_trans (Nat.div_dvd_of_dvd hp2dvd) ⟨t, htk⟩, hk0⟩
    · show Y ^ upperC1 ε ≤ ((n / p2 : ℕ) : ℝ)
      exact le_trans hPc1 (le_of_lt hPlt)
    · rw [Nat.mem_primeFactors]
      refine ⟨hp2prime, ?_, ?_⟩
      · rw [hdiv]
        exact ⟨t, rfl⟩
      · rw [hdiv]
        exact Nat.mul_ne_zero hp2ne ht
  · intro x hx
    obtain ⟨p1, p2⟩ := x
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hg⟩ := hx
    have hg' : p1 * p2 = n := hg
    show (⟨n / p2, p2⟩ : Σ _ : ℕ, ℕ) = ⟨p1, p2⟩
    have hp2ne : p2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hg'
      exact hn0n hg'.symm
    rw [Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hp2ne) hg'.symm]
  · intro p2 _
    rfl
  · intro x hx
    obtain ⟨p1, p2⟩ := x
    rw [Finset.mem_filter] at hx
    obtain ⟨_, hg⟩ := hx
    have hg' : p1 * p2 = n := hg
    show upperRough (k / p1 / p2) (Y ^ upperC1 ε) = upperRough (k / n) (Y ^ upperC1 ε)
    rw [Nat.div_div_eq_div_mul, hg']

/-- LEAF: Step 2. The prime-pair counting function counts the factorisations of n
into two primes above the cutoffs, so it is at most the number of prime factors
of n, which is at most the number of divisors of n squared, giving the divisor
growth bound with exponent two and constant one. -/
theorem p04_j_pair_count_divisor_bound_j5k2w (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (n : ℕ),
      |((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)| ≤
        C * ((n.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  refine ⟨1, fun x n => ?_⟩
  have hcast : (0 : ℝ) ≤ ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) := Nat.cast_nonneg _
  rw [abs_of_nonneg hcast, one_mul]
  have hf : (n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card ≤
      n.primeFactors.card := Finset.card_filter_le _ _
  have hsub : n.primeFactors ⊆ n.divisors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Nat.mem_divisors]
    exact ⟨hp.2.1, hp.2.2⟩
  have hpf : n.primeFactors.card ≤ n.divisors.card := Finset.card_le_card hsub
  have hd : (n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card ≤
      n.divisors.card := le_trans hf hpf
  have hd' : ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) ≤
      (n.divisors.card : ℝ) := by exact_mod_cast hd
  by_cases hc : n.divisors.card = 0
  · have hz : (n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card = 0 :=
      le_antisymm (le_trans hd (le_of_eq hc)) (Nat.zero_le _)
    rw [hz, hc]
    simp
  · have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      have hpos : 1 ≤ n.divisors.card := Nat.pos_of_ne_zero hc
      exact_mod_cast hpos
    calc ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ) ≤ (n.divisors.card : ℝ) := hd'
      _ ≤ (n.divisors.card : ℝ) * (n.divisors.card : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
      _ = (n.divisors.card : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]

/-- LEAF: Step 3. The coefficient is a double sum of sifting indicators, each at
most one in absolute value, over at most as many prime pairs as the square of the
divisor count of k, so its absolute value is at most the square of the divisor
count, giving the divisor growth bound with exponent two. -/
theorem p04_j_divisor_bound_j5k2w (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |upperJ ε (x ^ (11 / 20 + ε)) k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  refine ⟨1, fun x k => ?_⟩
  simpa only [one_mul] using p04_j_divisor_bound_one ε x k

/-- LEAF: Step 4. The display 5.1 estimate for a coefficient given as a displayed
convolution sum with a divisor bounded factor, producing the exceptional family
with its cardinality bound and the weighted horizontal integral estimate for every
pair of logarithms; this is the analytic input that consumes the identity of Step 1.
CONDITIONAL on Theorem 4, Lemma 9 and the three analytic pieces of Lemma 34. -/
theorem p04_j_lemma34_51_j5k2w (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a b : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (hrep : ∀ x : ℝ, 2 ≤ x ^ (11 / 20 + ε) → ∀ k ∈ rightInterval ε x,
      b x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε)) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact l34s_lemma34_51 h4 h9 hε hε8 a b ha hrep

-- Step 5. Assemble: apply the display 5.1 estimate for convolution-form coefficients
-- to the j coefficient through the identity of Step 1, with the prime-pair counting
-- function bounded by Step 2 and the coefficient bounded by Step 3.
theorem p04_j_printed_51_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (upperJ ε (x ^ (11 / 20 + ε)) m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨E, hE⟩ := p04_j_lemma34_51_j5k2w h4 h9 hε hε8
    (fun x n => ((n.primeFactors.filter (fun p2 : ℕ => Nat.Prime (n / p2) ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < ((n / p2 : ℕ) : ℝ) ∧ ((n / p2 : ℕ) : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ))
    (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2)
    (p04_j_pair_count_divisor_bound_j5k2w ε)
    (p04_j_divisor_bound_j5k2w ε)
    (fun x hx k hk => p04_j_upper_convolution_j5k2w hε8 x hx k hk)
  exact ⟨E, hE⟩

end LeanLab.BHP1997.DecompC165d
