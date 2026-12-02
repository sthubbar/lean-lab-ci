/-
AI wrote this Lean code for CODEX task759. Goldbach is open.
Exponential estimates for late Rosser first failures.
-/
import LeanLab.AlmostPrimeSums.Decomp1527b

namespace LeanLab.AlmostPrimeSums.Decomp1527b
open Finset Real BoundingSieve

/-- The contribution from late first failures, for either parity, has an
explicit exponential bound once the number of selected primes exceeds
the logarithmic density budget. Derived from the counting argument
before equation 8.4 of Iwaniec, Rosser's sieve, p. 198. -/
theorem rosser_late_failures_le_exp759 (s : BoundingSieve) (K z D E T : ℝ) (m : ℕ) (b : Bool)
    (hK : 0 ≤ K) (hT : 1 ≤ T) (hz : 2 < z) (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z)
    (hden : LinearDensity s K)
    (hm : (1 + T) * (log (log z / log 2) + K / log 2) + E ≤ m * log T) :
    (∑ d ∈ s.prodPrimes.divisors.filter
        (fun d => rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 ∧
          m ≤ d.primeFactors.card),
      s.nu d * ∏ p ∈ s.prodPrimes.primeFactors.filter (fun p => p < d.minFac), (1 - s.nu p))
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) * exp (-E) := by
  classical
  let P := s.prodPrimes.primeFactors
  let V := ∏ p ∈ P, (1 - s.nu p)
  let B := log (log z / log 2) + K / log 2
  let Q := s.prodPrimes.divisors.filter
    (fun d => rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 ∧
      m ≤ d.primeFactors.card)
  have hnu (p : ℕ) (hp : p ∈ P) : 0 < s.nu p :=
    s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hfactor (p : ℕ) (hp : p ∈ P) : 0 < 1 - s.nu p :=
    sub_pos.mpr (s.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))
  have hV : 0 < V := Finset.prod_pos hfactor
  have hlratio : 0 < log z / log 2 :=
    div_pos (log_pos (by linarith)) (log_pos (by norm_num))
  have hfilter : P.filter (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < z) = P := by
    apply Finset.filter_eq_self.mpr
    intro p hp
    exact ⟨by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le, hP p hp⟩
  have hmass := linearDensity_interval_sum s K hK hden 2 z le_rfl hz
  change (∑ p ∈ P.filter (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < z), s.nu p) ≤ B at hmass
  rw [hfilter] at hmass
  have hVinv : V⁻¹ ≤ exp B := by
    have h := hden 2 z le_rfl hz
    change (∏ p ∈ P.filter (fun p : ℕ => (2 : ℝ) ≤ p ∧ (p : ℝ) < z),
        (1 - s.nu p)⁻¹) ≤ log z / log 2 * (1 + K / log 2) at h
    rw [hfilter, Finset.prod_inv_distrib] at h
    calc
      V⁻¹ ≤ log z / log 2 * (1 + K / log 2) := h
      _ ≤ log z / log 2 * exp (K / log 2) :=
        mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_one_le_exp (K / log 2))
          hlratio.le
      _ = exp B := by rw [show B = _ by rfl, exp_add, exp_log hlratio]
  have hVlow : exp (-B) ≤ V := by
    rw [exp_neg]
    exact (inv_anti₀ (inv_pos.mpr hV) hVinv).trans_eq (inv_inv _)
  have hgen :
      (∑ d ∈ s.prodPrimes.divisors, s.nu d * T ^ d.primeFactors.card) ≤ exp (T * B) := by
    calc
      _ = ∑ d ∈ s.prodPrimes.divisors, ∏ p ∈ d.primeFactors, (T * s.nu p) := by
        apply Finset.sum_congr rfl
        intro d hd
        rw [Finset.prod_mul_distrib, Finset.prod_const,
          s.nu_mult.prod_primeFactors
            (s.prodPrimes_squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)), mul_comm]
      _ = ∏ p ∈ P, (1 + T * s.nu p) := by
        rw [sum_divisors_primeFactors_eq_powerset s (fun A => ∏ p ∈ A, T * s.nu p)]
        exact (Finset.prod_one_add _).symm
      _ ≤ ∏ p ∈ P, exp (T * s.nu p) := by
        apply Finset.prod_le_prod₀
        · intro p hp
          exact add_nonneg zero_le_one (mul_nonneg (zero_le_one.trans hT) (hnu p hp).le)
        · intro p _
          simpa [add_comm] using add_one_le_exp (T * s.nu p)
      _ = exp (T * ∑ p ∈ P, s.nu p) := by rw [← exp_sum, Finset.mul_sum]
      _ ≤ exp (T * B) := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmass (zero_le_one.trans hT))
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hTm : (0 : ℝ) < T ^ m := pow_pos hT0 _
  have hexpTm : T ^ m = exp ((m : ℝ) * log T) := by
    rw [exp_nat_mul, exp_log hT0]
  change (∑ d ∈ Q, s.nu d * ∏ p ∈ P.filter (fun p => p < d.minFac), (1 - s.nu p)) ≤
    V * exp (-E)
  calc
    _ ≤ ∑ d ∈ Q, s.nu d * T ^ d.primeFactors.card / T ^ m := by
      apply Finset.sum_le_sum
      intro d hd
      have hdP := (Finset.mem_filter.mp hd).1
      have hn := (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hdP)).le
      have hcard := (Finset.mem_filter.mp hd).2.2.2
      have hpref : (∏ p ∈ P.filter (fun p => p < d.minFac), (1 - s.nu p)) ≤ 1 := by
        simpa only [Finset.prod_const_one] using
          (Finset.prod_le_prod₀
            (fun p hp => (hfactor p (Finset.mem_filter.mp hp).1).le)
            (fun p hp => sub_le_self _ (hnu p (Finset.mem_filter.mp hp).1).le) :
          (∏ p ∈ P.filter (fun p => p < d.minFac), (1 - s.nu p)) ≤
            ∏ _p ∈ P.filter (fun p => p < d.minFac), (1 : ℝ))
      calc
        _ ≤ s.nu d := mul_le_of_le_one_right hn hpref
        _ ≤ _ := (le_div_iff₀ hTm).mpr
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcard) hn)
    _ ≤ (∑ d ∈ s.prodPrimes.divisors, s.nu d * T ^ d.primeFactors.card) / T ^ m := by
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ hTm.le
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro d hd _
      exact mul_nonneg (s.nu_pos_of_dvd_prodPrimes (Nat.dvd_of_mem_divisors hd)).le
        (pow_nonneg hT0.le _)
    _ ≤ exp (T * B) / T ^ m := div_le_div_of_nonneg_right hgen hTm.le
    _ = exp (T * B - (m : ℝ) * log T) := by rw [hexpTm, exp_sub]
    _ ≤ exp (-B - E) := exp_le_exp.mpr (by change (1 + T) * B + E ≤ m * log T at hm; linarith)
    _ = exp (-B) * exp (-E) := by rw [← exp_add, sub_eq_add_neg]
    _ ≤ _ := mul_le_mul_of_nonneg_right hVlow (exp_nonneg _)

/-- At high level ratios every first failure has enough primes to use
the exponential count bound. This combines the cutoff of Iwaniec
p. 180 equations 4.1 to 4.3 with the count bound before equation 8.4. -/
theorem rosser_failures_le_exp_of_level759 (s : BoundingSieve)
    (K z D E T : ℝ) (m : ℕ) (b : Bool) (hK : 0 ≤ K) (hT : 1 ≤ T)
    (hz : 2 < z) (hD : 0 < D)
    (hP : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z) (hden : LinearDensity s K)
    (hm : (1 + T) * (log (log z / log 2) + K / log 2) + E ≤ m * log T)
    (hlevel : ((m : ℝ) + 1) * log z < log D) :
    (∑ d ∈ s.prodPrimes.divisors.filter
        (fun d => rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0),
      s.nu d * ∏ p ∈ s.prodPrimes.primeFactors.filter (fun p => p < d.minFac), (1 - s.nu p))
      ≤ (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) * exp (-E) := by
  classical
  have hz0 : 0 < z := by linarith
  have hz1 : 1 ≤ z := by linarith
  have hmax : z ^ (m + 1) < D := by
    have hh := exp_lt_exp.mpr hlevel
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by norm_cast, exp_nat_mul,
      exp_log hz0, exp_log hD] at hh
    exact hh
  have hcard (d : ℕ) (hd : d ∣ s.prodPrimes)
      (hzero : rosserWeight D b d = 0) : m ≤ d.primeFactors.card := by
    by_contra! hn
    have hsq := s.prodPrimes_squarefree.squarefree_of_dvd hd
    have hp : ∀ p ∈ d.primeFactors, (p : ℝ) < z :=
      fun p hp => hP p (Nat.primeFactors_mono hd s.prodPrimes_ne_zero hp)
    have hsize : (d : ℝ) ≤ z ^ d.primeFactors.card := by
      calc
        _ = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
        _ ≤ ∏ _p ∈ d.primeFactors, z := Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
          (fun p h => (hp p h).le)
        _ = _ := Finset.prod_const _
    have hsmall : (d : ℝ) * z ^ 2 < D := by
      calc
        _ ≤ z ^ d.primeFactors.card * z ^ 2 := mul_le_mul_of_nonneg_right hsize (sq_nonneg _)
        _ = z ^ (d.primeFactors.card + 2) := (pow_add ..).symm
        _ ≤ z ^ (m + 1) := pow_le_pow_right₀ hz1 (by omega)
        _ < D := hmax
    have hh := rosserWeight_eq_moebius_of_small D z hz0.le b (fun p h => (hp p h).le) hsmall
    rw [hzero] at hh
    have hmu : ArithmeticFunction.moebius d ≠ 0 :=
      ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hsq
    exact hmu (by exact_mod_cast hh.symm)
  have hfilter : s.prodPrimes.divisors.filter
      (fun d => rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0) =
    s.prodPrimes.divisors.filter
      (fun d => rosserWeight D b d = 0 ∧ rosserWeight D b (d / d.minFac) ≠ 0 ∧
        m ≤ d.primeFactors.card) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hzero, hprev⟩
      exact ⟨hd, hzero, hprev, hcard d hd.1 hzero⟩
    · rintro ⟨hd, hzero, hprev, _⟩
      exact ⟨hd, hzero, hprev⟩
  rw [hfilter]
  exact rosser_late_failures_le_exp759 s K z D E T m b hK hT hz hP hden hm

end LeanLab.AlmostPrimeSums.Decomp1527b
