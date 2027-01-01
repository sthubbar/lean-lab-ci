/-
P0069 page 53. Recut of the j coefficient window estimate using the printed display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04PrintedScaleG
import LeanLab.BHP1997.P04KeptDivisor967

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: P0069 page 53. The coefficient is bounded by the divisor count
to the power 2 because each term is a sifting indicator. -/
theorem p04_j_divisor_bound_one (ε x : ℝ) (m : ℕ) :
    |upperJ ε (x ^ (11 / 20 + ε)) m| ≤ (m.divisors.card : ℝ) ^ (2 : ℝ) := by
  rw [Real.rpow_two]
  unfold upperJ
  have hω := route1207_omega_le_d m
  have hω0 : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (m.primeFactors.card : ℝ))
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (route1207_abs_sum_le_card _ _
      (fun p _ => route1207_upperRough_abs _ _)) ?_
    have : ((m / p1).primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card ≤
        m.primeFactors.card :=
      le_trans (Finset.card_filter_le _ _)
        (Finset.card_le_card (route1207_pf_div hp1'))
    exact_mod_cast this
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((m.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (m.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (m.primeFactors.card : ℝ) * (m.primeFactors.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc hω0
      _ ≤ (m.divisors.card : ℝ) ^ 2 := by nlinarith

/-- Reindexing of the j-piece sum over pairs `p1 p2` of prime factors as a sum over the divisors `n` of `k` below the threshold power of `Y`, with the weight on `n` written as a sum over the prime divisors `p1` of `n` of the indicator that `n / p1` is a prime below `p1` in the displayed ranges. -/
private theorem j_convolution_sum_form_2v6g {ε : ℝ} {Y : ℝ} (hY0 : 0 < Y) {k : ℕ} (hk0 : k ≠ 0) :
    upperJ ε Y k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (∑ p1 ∈ n.primeFactors.filter (fun p : ℕ =>
            Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
          if (n / p1).Prime ∧ Y ^ upperC1 ε ≤ ((n / p1 : ℕ) : ℝ) ∧
              ((n / p1 : ℕ) : ℝ) < (p1 : ℝ) then (1 : ℝ) else 0) *
          upperRough (k / n) (Y ^ upperC1 ε) := by
  have hbd : Y ^ upperC4 ε * Y ^ upperC4 ε =
      Y ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    rw [← Real.rpow_add hY0]
    congr 1
    unfold upperC4
    ring
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  simp only [← Finset.sum_filter]
  symm
  refine Eq.trans (Finset.sum_comm'
    (t' := k.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε))
    (s' := fun p1 => ((k / p1).primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).image (fun p2 => p1 * p2))
    ?_) ?_
  · intro n p1
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hnk, _⟩, hnb⟩, ⟨⟨hp1, hp1n, hn0⟩, hlo1, hhi1⟩, hpp, hlo2, hhi2⟩
      have hp1k : p1 ∣ k := hp1n.trans hnk
      have hmul : p1 * (n / p1) = n := Nat.mul_div_cancel' hp1n
      refine ⟨⟨n / p1, ⟨⟨hpp, ?_, ?_⟩, hlo2, hhi2⟩, hmul⟩, ⟨hp1, hp1k, hk0⟩, hlo1, hhi1⟩
      · refine Nat.dvd_div_of_mul_dvd ?_
        rw [hmul]; exact hnk
      · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hp1k) hp1.pos).ne'
    · rintro ⟨⟨p2, ⟨⟨hpp, hp2d, hkp⟩, hlo2, hhi2⟩, rfl⟩, ⟨hp1, hp1k, _⟩, hlo1, hhi1⟩
      have hp1p : 0 < p1 := hp1.pos
      have hdiv : p1 * p2 ∣ k := by
        have := Nat.mul_dvd_mul_left p1 hp2d
        rwa [Nat.mul_div_cancel' hp1k] at this
      have hn0 : p1 * p2 ≠ 0 := (Nat.mul_pos hp1p hpp.pos).ne'
      have hq : p1 * p2 / p1 = p2 := Nat.mul_div_cancel_left p2 hp1p
      refine ⟨⟨⟨hdiv, hk0⟩, ?_⟩, ⟨⟨hp1, dvd_mul_right _ _, hn0⟩, hlo1, hhi1⟩, ?_⟩
      · have h1 : (p2 : ℝ) < p1 := by exact_mod_cast hhi2
        have h2 : ((p1 * p2 : ℕ) : ℝ) ≤ (p1 : ℝ) * (p1 : ℝ) := by
          push_cast
          exact mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg _)
        have h3 : (p1 : ℝ) * (p1 : ℝ) ≤ Y ^ upperC4 ε * Y ^ upperC4 ε :=
          mul_le_mul hhi1.le hhi1.le (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
        rw [← hbd]
        exact h2.trans h3
      · rw [hq]; exact ⟨hpp, hlo2, hhi2⟩
  · unfold upperJ
    refine Finset.sum_congr rfl (fun p1 hp1 => ?_)
    have hp1' := (Finset.mem_filter.mp hp1).1
    have hp1p : 0 < p1 := (Nat.prime_of_mem_primeFactors hp1').pos
    rw [Finset.sum_image (fun a _ b _ hab => Nat.eq_of_mul_eq_mul_left hp1p hab)]
    refine Finset.sum_congr rfl (fun p2 _ => ?_)
    rw [Nat.div_div_eq_div_mul]

/-- A prime dividing a product of two primes is one of the two. -/
private theorem prime_dvd_prime_mul_2v6g {p r s : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hs : Nat.Prime s) (h : p ∣ r * s) : p = r ∨ p = s := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hr).mp h')
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp hs).mp h')

/-- For any natural number `n`, the sum over the prime divisors `p1` of `n` in the displayed range of the indicator that `n / p1` is a prime below `p1` equals the indicator that `n` is a product `p1 p2` of two primes with `p2` below `p1` in the displayed ranges. At most one such pair exists. -/
private theorem sum_prime_indicator_eq_2v6g {ε : ℝ} {Y : ℝ} (n : ℕ) :
    (∑ p1 ∈ n.primeFactors.filter (fun p : ℕ =>
          Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε),
        if (n / p1).Prime ∧ Y ^ upperC1 ε ≤ ((n / p1 : ℕ) : ℝ) ∧
            ((n / p1 : ℕ) : ℝ) < (p1 : ℝ) then (1 : ℝ) else 0) =
      if ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 * p2 = n ∧
          Y ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ) ∧ (p1 : ℝ) < Y ^ upperC4 ε
      then (1 : ℝ) else 0 := by
  by_cases h : ∃ p1 p2 : ℕ, Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 * p2 = n ∧
      Y ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ) ∧ (p1 : ℝ) < Y ^ upperC4 ε
  · rw [ite_eq_left h]
    obtain ⟨p1, p2, hp1, hp2, hmul, hc1, hc21, hc14⟩ := h
    have hn0 : n ≠ 0 := by
      intro h0
      rw [h0] at hmul
      rcases mul_eq_zero.mp hmul with h' | h'
      · exact hp1.ne_zero h'
      · exact hp2.ne_zero h'
    have hp1d : p1 ∣ n := by rw [← hmul]; exact dvd_mul_right p1 p2
    have hp1n : p1 ∈ n.primeFactors := Nat.Prime.mem_primeFactors hp1 hp1d hn0
    have hc11 : Y ^ upperC1 ε ≤ (p1 : ℝ) := by
      refine hc1.trans ?_
      exact_mod_cast hc21.le
    have hp1f : p1 ∈ n.primeFactors.filter (fun p : ℕ =>
        Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε) :=
      Finset.mem_filter.mpr ⟨hp1n, hc11, by exact_mod_cast hc14⟩
    have hdiv : n / p1 = p2 := by
      rw [← hmul]; exact Nat.mul_div_cancel_left p2 hp1.pos
    rw [Finset.sum_eq_single p1]
    · rw [ite_eq_left]
      exact ⟨by rw [hdiv]; exact hp2, by rw [hdiv]; exact hc1, by rw [hdiv]; exact_mod_cast hc21⟩
    · intro p hp hpne
      rw [ite_eq_right]
      intro h1
      obtain ⟨hq, _, hqlt⟩ := h1
      have hp' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      have hqdiv : n / p ∣ n := Nat.div_dvd_of_dvd hp'.2.1
      rcases prime_dvd_prime_mul_2v6g hp'.1 hp1 hp2 (by rw [hmul]; exact hp'.2.1) with hpr | hpr
      · exact hpne hpr
      · rcases prime_dvd_prime_mul_2v6g hq hp1 hp2 (by rw [hmul]; exact hqdiv) with hqr | hqr
        · rw [hqr, hpr] at hqlt
          linarith
        · rw [hqr, hpr] at hqlt
          linarith
    · intro hne
      exact absurd hp1f hne
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro p hp
    rw [ite_eq_right]
    intro h1
    obtain ⟨hq, hcq1, hqlt⟩ := h1
    have hp' := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have hpf := Finset.mem_filter.mp hp
    exact h ⟨p, n / p, hp'.1, hq, Nat.mul_div_cancel' hp'.2.1, by exact_mod_cast hcq1,
      by exact_mod_cast hqlt, by exact_mod_cast hpf.2.2⟩

/-- LEAF: the j-piece coefficient equals the displayed convolution sum over divisors n of k at most the threshold power of Y, where the weight on n is one exactly when n is the product of two primes p1 p2 with Y^c1 <= p2 < p1 < Y^c4, which is the identity needed to feed it into the display 5.1 estimate. -/
theorem p04_piece_j_convolution {ε : ℝ} (hε8 : ε ≤ 1 / 10 ^ 8) (x : ℝ)
    (hx : 2 ≤ x ^ (11 / 20 + ε)) (k : ℕ) (hk : k ∈ rightInterval ε x) :
    upperJ ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (if ∃ p1 p2 : ℕ,
            Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 * p2 = n ∧
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
            (p2 : ℝ) < (p1 : ℝ) ∧
            (p1 : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
          then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
  have hk0 : k ≠ 0 := by
    unfold rightInterval at hk
    have := (Finset.mem_Ioc.mp hk).1
    omega
  have hY0 : 0 < x ^ (11 / 20 + ε) := by linarith
  rw [j_convolution_sum_form_2v6g hY0 hk0]
  apply Finset.sum_congr rfl
  intro n hn
  rw [sum_prime_indicator_eq_2v6g (ε := ε) (Y := x ^ (11 / 20 + ε)) n]

/-- LEAF: P0069 pages 43 and 49. Lemma 34 applies with the coefficient supported on products of two ordered primes between the cutoffs.
The weighted moment uses the printed prefactor. The exceptional set obeys the page 3 count.
CONDITIONAL on Theorem 4, Lemma 9 and the open Lemma 34 estimates
l34s_f_lemma30, l34s_g_big_lemma33 and l34s_g_small_iterate. -/
theorem p04_j_printed_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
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
  let a : ℝ → ℕ → ℝ := fun x n =>
    if ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ * p₂ = n ∧
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p₂ : ℝ) ∧
        (p₂ : ℝ) < (p₁ : ℝ) ∧
        (p₁ : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε then 1 else 0
  refine l34s_lemma34_51 h4 h9 hε hε8 a
    (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 0) ⟨1, ?_⟩ ?_
  · intro x n
    dsimp [a]
    split_ifs <;> simp
  · intro x hx m hm
    simpa only [a] using p04_piece_j_convolution hε8 x hx m hm

/-- P0069 page 53. The unchanged j window statement follows from the printed moment and Lemma 29.
CONDITIONAL on `p04_j_printed_51`, `p04_j_divisor_bound_one`, and `p04_nonprincipal_perron_energy`. -/
theorem p04_j_mean_square_printed_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((upperJ ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  apply p04_piece_from_printed_51 (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2) hε
  · exact ⟨1, fun x m => by simpa only [one_mul] using p04_j_divisor_bound_one ε x m⟩
  · exact p04_j_printed_51 h4 h9 hε hε8

end LeanLab.BHP1997.DecompC165d
