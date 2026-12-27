/-
Split of the sealed statement p04_piece_j_mean_square into four smaller leaves:
the j-piece divisor bound, the convolution identity for the j-piece, the display 5.1
estimate for a coefficient of that shape, and the non-principal window mean square
estimate for a coefficient with the divisor bound given display 5.1.
The assembly theorem p04_piece_j_mean_square_split has the exact target statement and
is proved from the four leaves without using the target theorem. New file, no new
definition, no existing statement changed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P04_upper_slack
import LeanLab.BHP1997.Prep1122Lemma34Split51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: the j-piece coefficient is a sum of at most the square of the divisor count of k terms, each in the interval from zero to one, so its absolute value is at most the square of the divisor count, including the degenerate integer zero. -/
theorem p04_piece_j_divisor_bound (ε : ℝ) :
    ∃ C : ℝ, ∀ (x : ℝ) (k : ℕ),
      |upperJ ε (x ^ (11 / 20 + ε)) k| ≤
        C * ((k.divisors.card : ℕ) : ℝ) ^ (2 : ℝ) := by
  have homega (m : ℕ) : (m.primeFactors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
    by_cases hm : m = 0
    · subst m
      simp
    · exact_mod_cast Finset.card_le_card
        (fun p hp => Nat.mem_divisors.mpr ⟨(Nat.mem_primeFactors.mp hp).2.1, hm⟩)
  have hsum (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ S, |f i| ≤ 1) :
      |∑ i ∈ S, f i| ≤ (S.card : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_card_nsmul S (fun i => |f i|) 1 hf
  have hrough (n : ℕ) (w : ℝ) : |upperRough n w| ≤ 1 := by
    unfold upperRough
    split_ifs <;> norm_num
  have hpf {m p : ℕ} (hp : p ∈ m.primeFactors) :
      (m / p).primeFactors ⊆ m.primeFactors := by
    obtain ⟨_, hpm, hm0⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hpm) hm0
  refine ⟨1, fun x k => ?_⟩
  rw [Real.rpow_two, one_mul]
  show |upperJ ε (x ^ (11 / 20 + ε)) k| ≤ _
  unfold upperJ
  have hω := homega k
  have hω0 : (0 : ℝ) ≤ (k.primeFactors.card : ℝ) := Nat.cast_nonneg _
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (g := fun _ => (k.primeFactors.card : ℝ))
    (fun p1 hp1 => ?_)) ?_
  · have hp1' := (Finset.mem_filter.mp hp1).1
    refine le_trans (hsum _ _
      (fun p _ => hrough _ _)) ?_
    have : ((k / p1).primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))).card ≤
        k.primeFactors.card :=
      le_trans (Finset.card_filter_le _ _)
        (Finset.card_le_card (hpf hp1'))
    exact_mod_cast this
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((k.primeFactors.filter (fun p : ℕ =>
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)).card : ℝ)
        ≤ (k.primeFactors.card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    calc _ ≤ (k.primeFactors.card : ℝ) * (k.primeFactors.card : ℝ) :=
          mul_le_mul_of_nonneg_right hc hω0
      _ ≤ (k.divisors.card : ℝ) ^ 2 := by nlinarith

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
  have hconv :
    upperJ ε (x ^ (11 / 20 + ε)) k =
      ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        (∑ p1 ∈ n.primeFactors.filter (fun p : ℕ =>
            (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε),
          if (n / p1).Prime ∧ (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ ((n / p1 : ℕ) : ℝ) ∧
              ((n / p1 : ℕ) : ℝ) < (p1 : ℝ) then (1 : ℝ) else 0) *
          upperRough (k / n) ((x ^ (11 / 20 + ε)) ^ upperC1 ε) := by
    have hk0 : k ≠ 0 := by
      unfold rightInterval at hk
      have := (Finset.mem_Ioc.mp hk).1
      omega
    generalize x ^ (11 / 20 + ε) = Y at hx ⊢
    have hY0 : 0 < Y := by linarith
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
  rw [hconv]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  let Y := x ^ (11 / 20 + ε)
  let P := n.primeFactors.filter
    (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)
  let good (p : ℕ) : Prop :=
    (n / p).Prime ∧ Y ^ upperC1 ε ≤ ((n / p : ℕ) : ℝ) ∧ (((n / p : ℕ) : ℝ) < p)
  let pairs : Prop := ∃ p1 p2 : ℕ, p1.Prime ∧ p2.Prime ∧ p1 * p2 = n ∧
    Y ^ upperC1 ε ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p1 : ℝ) ∧ (p1 : ℝ) < Y ^ upperC4 ε
  change (∑ p ∈ P, if good p then (1 : ℝ) else 0) = if pairs then 1 else 0
  by_cases hpair : pairs
  · rw [if_pos hpair]
    obtain ⟨p1, p2, hp1, hp2, hprod, hlo, hlt, hhi⟩ := hpair
    have hn0 : n ≠ 0 := hprod ▸ (Nat.mul_ne_zero hp1.ne_zero hp2.ne_zero)
    have hp1P : p1 ∈ P := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp1, ⟨p2, hprod.symm⟩, hn0⟩, hlo.trans hlt.le, hhi⟩
    rw [Finset.sum_eq_single p1]
    · have hdiv : n / p1 = p2 := by rw [← hprod, Nat.mul_div_cancel_left _ hp1.pos]
      unfold good
      rw [hdiv, if_pos ⟨hp2, hlo, hlt⟩]
    · intro p hp hpne
      refine if_neg ?_
      intro hpGood
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      rw [← hprod] at hpd
      rcases hpp.dvd_mul.mp hpd with h | h
      · exact hpne ((Nat.prime_dvd_prime_iff_eq hpp hp1).mp h)
      · have hpEq := (Nat.prime_dvd_prime_iff_eq hpp hp2).mp h
        subst p
        have hdiv : n / p2 = p1 := by
          rw [← hprod, mul_comm, Nat.mul_div_cancel_left _ hp2.pos]
        have hbad := hpGood.2.2
        rw [hdiv] at hbad
        exact (not_lt_of_ge hlt.le) hbad
    · exact fun h => (h hp1P).elim
  · rw [if_neg hpair]
    apply Finset.sum_eq_zero
    intro p hp
    refine if_neg ?_
    intro hgood
    obtain ⟨hpN, ⟨_, hhi⟩⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hpN
    exact hpair ⟨p, n / p, hpp, hgood.1, Nat.mul_div_cancel' hpd, hgood.2.1, hgood.2.2, hhi⟩

/-- LEAF: the display 5.1 estimate for a general coefficient given as that convolution sum, producing the exceptional family with its cardinality bound and the weighted horizontal integral estimate for every pair of logarithms A and A-prime.
CONDITIONAL on Theorem 4, Lemma 9 and the three inputs of l34s_lemma34_51. -/
theorem p04_piece_j_display_51 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a b : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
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

/-- LEAF: the non-principal window mean square estimate for any coefficient with the divisor growth bound and given an exceptional family satisfying the display 5.1 estimate, for every window parameter z in the displayed range. -/
theorem p04_piece_j_lemma29_nonprincipal
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (h51 : ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → q ≤ sieveQ ε x →
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
        ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A')) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).erase 1,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
            C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- There are at most `q` Dirichlet characters of level `q`. -/
private lemma p04_piece_j_card_univ_le (q : ℕ) (hq : 1 ≤ q) :
    (Finset.univ : Finset (DirichletCharacter ℂ q)).card ≤ q := by
  have hq0 : q ≠ 0 := by omega
  haveI : NeZero q := ⟨hq0⟩
  have h1 : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity (R := ℂ) (n := q)
  rw [Finset.card_univ, h1]
  exact Nat.totient_le q

/-- Wiring step: combines the display 5.1 estimate with the non-principal window mean square estimate into the existential exceptional family and the target-shaped conjunction. PROVED from p04_piece_j_lemma29_nonprincipal. -/
private theorem p04_piece_j_of_51
    (b : ℝ → ℕ → ℝ) {ε B : ℝ} (hε : 0 < ε)
    (hb : ∃ C : ℝ, ∀ x k, |b x k| ≤ C * ((k.divisors.card : ℕ) : ℝ) ^ B)
    (h51 : ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x, (b x m : ℂ) * χ (m : ZMod q) /
                (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A')) :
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
                (b x m : ℂ) * χ (m : ZMod q)‖ ^ 2 ≤
              C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := h51
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE A hA A hA
  obtain ⟨C2, hC2⟩ := p04_piece_j_lemma29_nonprincipal b hε hb E
    (fun A hA A' hA' => (hE A hA A' hA').imp
      fun C hC x hx q hq hqQ => (hC x hx q hq hqQ).2) A hA
  refine ⟨max (max C1 C2) 3, fun x hx q hq hqQ => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have h1x : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h2x : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h1M : C1 ≤ max (max C1 C2) 3 := le_trans (le_max_left _ _) (le_max_left _ _)
  have h2M : C2 ≤ max (max C1 C2) 3 := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨?_, fun z hz1 hz2 => ?_⟩
  · refine le_trans (hC1 x h1x q hq hqQ).1 ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h1M (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg hL0 _)
  · refine le_trans (hC2 x h2x q hq hqQ z hz1 hz2) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2M (sq_nonneg _)) hY0) hLA

/-- CONDITIONAL on Theorem 4, Lemma 9, the Lemma 34 inputs and the open Lemma 29 transfer. -/
theorem p04_piece_j_mean_square_split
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
  let a : ℝ → ℕ → ℝ := fun x n =>
    if ∃ p1 p2 : ℕ,
        Nat.Prime p1 ∧ Nat.Prime p2 ∧ p1 * p2 = n ∧
        (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (p2 : ℝ) ∧
        (p2 : ℝ) < (p1 : ℝ) ∧
        (p1 : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC4 ε
      then (1 : ℝ) else 0
  exact p04_piece_j_of_51 (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 2) hε
    (p04_piece_j_divisor_bound ε)
    (p04_piece_j_display_51 h4 h9 hε hε8 a
      (fun x m => upperJ ε (x ^ (11 / 20 + ε)) m) (B := 0)
      ⟨1, fun x n => by
        rw [Real.rpow_zero, mul_one]
        dsimp [a]
        split_ifs <;> simp⟩
      (fun x hx k hk => by
        simpa only [a] using p04_piece_j_convolution hε8 x hx k hk))

end LeanLab.BHP1997.DecompC165d
