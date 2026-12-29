import LeanLab.HeathBrownPuchta.Decomp130C2

/-!
Split leaves for the totient-ratio estimate `liu_liu_wang215`.
The prime factors of `mprod n` are separated at `n + 1` into the small
odd primes and the large prime factors, and the two products are bounded
separately.
-/

namespace LeanLab.HeathBrownPuchta.Decomp130

/-- LEAF. Factor the totient ratio as the product of `p / (p - 1)` over the
prime factors of `mprod n`. -/
theorem liu_liu_wang215_phi_factor_x7q2k (n : ℕ) :
    (LeanLab.HeathBrownPuchta.SReduction.mprod n : ℝ) /
        (Nat.totient (LeanLab.HeathBrownPuchta.SReduction.mprod n) : ℝ) =
      ∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors,
        (p : ℝ) / ((p : ℝ) - 1) := by
  sorry

/-- LEAF. The product of `p / (p - 1)` over the odd primes at most `n + 1`
is at most `(3 / 4) * exp gamma * log n` for `n ≥ 9`. -/
theorem liu_liu_wang215_small_x7q2k (n : ℕ) (hn : 9 ≤ n) :
    (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
        (p : ℝ) / ((p : ℝ) - 1)) ≤
      (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
  sorry

/-- LEAF. The product of `p / (p - 1)` over the prime factors of `mprod n`
strictly larger than `n + 1` is at most `4 / 3` for `n ≥ 9`. -/
theorem liu_liu_wang215_large_x7q2k (n : ℕ) (hn : 9 ≤ n) :
    (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
        (fun p => n + 1 < p),
        (p : ℝ) / ((p : ℝ) - 1)) ≤
      (4 / 3 : ℝ) := by
  sorry

private theorem liu_liu_wang215_odd_prime_dvd_mprod_x7q2k (n p : ℕ)
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpn : p ≤ n + 1) :
    p ∣ LeanLab.HeathBrownPuchta.SReduction.mprod n := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    omega
  have he1 : 1 ≤ p - 1 := by omega
  have hen : p - 1 ≤ n := by omega
  have hcop : Nat.Coprime 2 p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (by
      intro h
      have h2 := hp.two_le
      exact hp2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) h2))
  have hmod : 2 ^ (p - 1) ≡ 1 [MOD p] :=
    Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  have hpow : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
  have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
    rw [← Nat.modEq_iff_dvd' hpow]
    exact hmod.symm
  exact hdvd.trans (LeanLab.HeathBrownPuchta.SReduction.dvd_mprod he1 hen)

private theorem liu_liu_wang215_factor_nonneg_x7q2k (n p : ℕ)
    (hp : p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors) :
    (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    intro h
    exact LeanLab.HeathBrownPuchta.SReduction.mprod_odd n
      (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hp3 : 3 ≤ p := by
    have h2 := hpr.two_le
    omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_nonneg (Nat.cast_nonneg p) (by linarith)

private theorem liu_liu_wang215_small_factor_nonneg_x7q2k (n p : ℕ)
    (hp : p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2)) :
    (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  have hmem := Finset.mem_filter.mp hp
  have hpr : Nat.Prime p := hmem.2.1
  have hp2 : p ≠ 2 := hmem.2.2
  have hp3 : 3 ≤ p := by
    have h2 := hpr.two_le
    omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  exact div_nonneg (Nat.cast_nonneg p) (by linarith)

private theorem liu_liu_wang215_filter_eq_x7q2k (n : ℕ) (hn : 9 ≤ n) :
    (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
        (fun p => ¬ n + 1 < p) =
      (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2) := by
  apply Finset.ext
  intro p
  constructor
  · intro hp
    rw [Finset.mem_filter] at hp
    have hpr := Nat.prime_of_mem_primeFactors hp.1
    have hp2 : p ≠ 2 := by
      intro h
      exact LeanLab.HeathBrownPuchta.SReduction.mprod_odd n
        (h ▸ Nat.dvd_of_mem_primeFactors hp.1)
    have hle : p ≤ n + 1 := by omega
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpr, hp2⟩
  · intro hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hlt, hpr, hp2⟩ := hp
    have hle : p ≤ n + 1 := by omega
    have hdvd := liu_liu_wang215_odd_prime_dvd_mprod_x7q2k n p hpr hp2 hle
    have hmem : p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors :=
      (Nat.mem_primeFactors).mpr
        ⟨hpr, hdvd, LeanLab.HeathBrownPuchta.SReduction.mprod_ne_zero n⟩
    rw [Finset.mem_filter]
    exact ⟨hmem, by omega⟩

/-- Assembly of `liu_liu_wang215` from its three split leaves. -/
theorem liu_liu_wang215_split : LeanLab.HeathBrownPuchta.SReduction.LLW := by
  intro n hn
  have hfac := liu_liu_wang215_phi_factor_x7q2k n
  have hsplit := Finset.prod_filter_mul_prod_filter_not
    ((LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors)
    (fun p => n + 1 < p)
    (fun p : ℕ => (p : ℝ) / ((p : ℝ) - 1))
  have hset := liu_liu_wang215_filter_eq_x7q2k n hn
  have hprod_eq :
      (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors,
          (p : ℝ) / ((p : ℝ) - 1)) =
        (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
            (p : ℝ) / ((p : ℝ) - 1)) *
          (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
              (fun p => n + 1 < p),
              (p : ℝ) / ((p : ℝ) - 1)) := by
    rw [← hsplit, hset]
    ring
  have hsmall := liu_liu_wang215_small_x7q2k n hn
  have hlarge := liu_liu_wang215_large_x7q2k n hn
  have hsmall_nn :
      (0 : ℝ) ≤ ∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
          (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg (fun p hp => liu_liu_wang215_small_factor_nonneg_x7q2k n p hp)
  have hlarge_nn :
      (0 : ℝ) ≤ ∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
          (fun p => n + 1 < p), (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.prod_nonneg (fun p hp => by
      have hmem := (Finset.mem_filter.mp hp).1
      exact liu_liu_wang215_factor_nonneg_x7q2k n p hmem)
  have hlog_nn : (0 : ℝ) ≤ Real.log n := by
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hrhs_nn :
      (0 : ℝ) ≤ (3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n := by
    positivity
  have hmul := mul_le_mul hsmall hlarge hlarge_nn hrhs_nn
  have hrhs_eq :
      ((3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n) * (4 / 3) =
        Real.exp Real.eulerMascheroniConstant * Real.log n := by
    ring
  calc
    (LeanLab.HeathBrownPuchta.SReduction.mprod n : ℝ) /
        (Nat.totient (LeanLab.HeathBrownPuchta.SReduction.mprod n) : ℝ)
        = ∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors,
            (p : ℝ) / ((p : ℝ) - 1) := hfac
    _ = (∏ p ∈ (Finset.range (n + 2)).filter (fun p => Nat.Prime p ∧ p ≠ 2),
            (p : ℝ) / ((p : ℝ) - 1)) *
          (∏ p ∈ (LeanLab.HeathBrownPuchta.SReduction.mprod n).primeFactors.filter
              (fun p => n + 1 < p),
              (p : ℝ) / ((p : ℝ) - 1)) := hprod_eq
    _ ≤ ((3 / 4 : ℝ) * Real.exp Real.eulerMascheroniConstant * Real.log n) * (4 / 3) := hmul
    _ = Real.exp Real.eulerMascheroniConstant * Real.log n := hrhs_eq

end LeanLab.HeathBrownPuchta.Decomp130
