import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129

open Real Finset

/-- In a finite set of powers of one prime, the reciprocal sum is bounded by twice
the reciprocal of a positive lower cutoff. Source: Knapowski 1962 page 176,
the geometric estimate after display 7.2. -/
theorem prime_power_fiber_reciprocal_sum_le {s : Finset ℕ} {p : ℕ} (hp : 2 ≤ p)
    {L : ℝ} (hL : 0 < L) (hpower : ∀ n ∈ s, IsPrimePow n ∧ n.minFac = p)
    (hlower : ∀ n ∈ s, L ≤ (n : ℝ)) : ∑ n ∈ s, 1 / (n : ℝ) ≤ 2 / L := by
  classical
  by_cases hs : s.Nonempty
  · let k (n : ℕ) := n.factorization p
    let ks := s.image k
    have hks : ks.Nonempty := image_nonempty.mpr hs
    let k₀ := ks.min' hks
    have hk₀ (n : ℕ) (hn : n ∈ s) : k₀ ≤ k n := ks.min'_le _ (mem_image_of_mem k hn)
    obtain ⟨n₀, hn₀, hn₀k⟩ := mem_image.mp (ks.min'_mem hks)
    change k n₀ = k₀ at hn₀k
    have hrep (n : ℕ) (hn : n ∈ s) : p ^ k n = n := by
      obtain ⟨hpow, hmin⟩ := hpower n hn
      have h := hpow.minFac_pow_factorization_eq
      rwa [hmin] at h
    have hlow : L ≤ (p : ℝ) ^ k₀ := by
      rw [← Nat.cast_pow, ← hn₀k, hrep n₀ hn₀]
      exact hlower n₀ hn₀
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    let e (n : ℕ) := k n - k₀
    let t := s.image e
    have hinj : Set.InjOn e ↑s := by
      intro n hn n' hn' h
      have hk : k n = k n' := by
        change k n - k₀ = k n' - k₀ at h
        have hkn := hk₀ n (mem_coe.mp hn)
        have hkn' := hk₀ n' (mem_coe.mp hn')
        omega
      rw [← hrep n (mem_coe.mp hn), ← hrep n' (mem_coe.mp hn'), hk]
    have hweight (n : ℕ) (hn : n ∈ s) :
        1 / (n : ℝ) ≤ (1 / L) * (1 / (2 : ℝ)) ^ e n := by
      have hsplit : k₀ + e n = k n := Nat.add_sub_of_le (hk₀ n hn)
      have hnrep : (p : ℝ) ^ k₀ * (p : ℝ) ^ e n = n := by
        rw [← pow_add, hsplit, ← Nat.cast_pow, hrep n hn]
      have hprod : L * (2 : ℝ) ^ e n ≤ n := by
        rw [← hnrep]
        exact mul_le_mul hlow (pow_le_pow_left₀ (by norm_num) hp2 _) (by positivity) (by positivity)
      calc
        _ ≤ 1 / (L * (2 : ℝ) ^ e n) := one_div_le_one_div_of_le (by positivity) hprod
        _ = _ := by simp [one_div, inv_pow, mul_comm]
    have hgeom : ∑ j ∈ t, (1 / (2 : ℝ)) ^ j ≤ 2 := by
      calc
        _ ≤ ∑' j : ℕ, (1 / (2 : ℝ)) ^ j :=
          summable_geometric_two.sum_le_tsum t (fun _ _ => by positivity)
        _ = 2 := tsum_geometric_two
    calc
      _ ≤ ∑ j ∈ t, (1 / L) * (1 / (2 : ℝ)) ^ j :=
        sum_le_sum_of_injOn e hinj Subset.rfl hweight (fun _ _ _ => by positivity)
      _ = (1 / L) * ∑ j ∈ t, (1 / (2 : ℝ)) ^ j := (mul_sum _ _ _).symm
      _ ≤ (1 / L) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hs, sum_empty]
    positivity

open scoped Classical in
/-- Bound the contribution of prime powers on which the character vanishes.
Source: Knapowski 1962 page 176, the geometric estimate after display 7.2.
This applies that estimate to the prime powers of primes dividing the modulus.
AI wrote the Lean code. Binary Goldbach is open. -/
theorem knapowski_ramified_prime_powers : ∀ a : ℝ, 6 ≤ a → ∃ K : ℝ,
    ∀ (m : ℕ) (_ : NeZero m) (χ₁ : DirichletCharacter ℂ m) (b X : ℝ),
      K ≤ (m : ℝ) → (m : ℝ) ≤ X →
      ∑ n ∈ (Finset.Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
          (fun n : ℕ => IsPrimePow n ∧ χ₁ ((n : ℕ) : ZMod m) = 0),
        1 / (n : ℝ) ≤ X ^ (-5 : ℝ) := by
  classical
  intro a ha
  refine ⟨1, ?_⟩
  intro m hm χ b X hm1 hmX
  have hX1 : 1 ≤ X := hm1.trans hmX
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hXa : 0 < X ^ a := Real.rpow_pos_of_pos hX0 _
  let S := (Icc ⌈X ^ a⌉₊ ⌊X ^ b⌋₊).filter
    (fun n : ℕ => IsPrimePow n ∧ χ (n : ZMod m) = 0)
  have hbase (n : ℕ) (hn : n ∈ S) : n.minFac ∈ m.primeFactors := by
    have ⟨_, hpow, hz⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
    have hpd : p ∣ m := by
      by_contra hnd
      have hu : IsUnit (p : ZMod m) :=
        (ZMod.isUnit_iff_coprime p m).mpr (hp.coprime_iff_not_dvd.mpr hnd)
      apply MulChar.apply_eq_zero_iff.mp hz
      rw [Nat.cast_pow]
      exact hu.pow k
    rw [hp.pow_minFac hk.ne']
    exact Nat.mem_primeFactors.mpr ⟨hp, hpd, hm.out⟩
  have hsmall (p : ℕ) (hp : p ∈ m.primeFactors) :
      ∑ n ∈ S with n.minFac = p, 1 / (n : ℝ) ≤ 2 / X ^ a := by
    apply prime_power_fiber_reciprocal_sum_le (Nat.mem_primeFactors.mp hp).1.two_le hXa
    · intro n hn
      obtain ⟨hnS, hmin⟩ := mem_filter.mp hn
      exact ⟨(mem_filter.mp hnS).2.1, hmin⟩
    · intro n hn
      have hnI := (mem_filter.mp (mem_filter.mp hn).1).1
      exact (Nat.le_ceil _).trans (by exact_mod_cast (mem_Icc.mp hnI).1)
  have htwo (k : ℕ) : 2 * k ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      cases k with
      | zero => decide
      | succ k => rw [pow_succ]; omega
  have hcard : 2 * m.primeFactors.card ≤ m := by
    calc
      _ ≤ 2 ^ m.primeFactors.card := htwo _
      _ = ∏ _p ∈ m.primeFactors, (2 : ℕ) := by simp
      _ ≤ ∏ p ∈ m.primeFactors, p := prod_le_prod fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le
      _ ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm.out) (Nat.prod_primeFactors_dvd m)
  have hcardR : 2 * (m.primeFactors.card : ℝ) ≤ m := by exact_mod_cast hcard
  change ∑ n ∈ S, 1 / (n : ℝ) ≤ _
  calc
    _ = ∑ p ∈ m.primeFactors, ∑ n ∈ S with n.minFac = p, 1 / (n : ℝ) :=
      (sum_fiberwise_of_maps_to hbase _).symm
    _ ≤ ∑ _p ∈ m.primeFactors, 2 / X ^ a := sum_le_sum hsmall
    _ = (2 * (m.primeFactors.card : ℝ)) / X ^ a := by simp [nsmul_eq_mul]; ring
    _ ≤ X / X ^ a := div_le_div_of_nonneg_right (hcardR.trans hmX) hXa.le
    _ = X ^ (1 - a) := by rw [Real.rpow_sub hX0, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)

end LeanLab.ExceptionalSet.UpJ200.KnapowskiSections78_1129
