import Mathlib.NumberTheory.EulerProduct.Basic
import LeanLab.LPZ2007.GrahamFiniteReduction
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
Removal of modulus primes in Graham 1978 page 86 Lemma 2.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Removing the primes dividing the modulus from the Möbius weights
convolves them with the indicator of numbers factored by those primes.
Graham 1978, page 86, proof of Lemma 2, display 13. -/
theorem coprime_moebius_eq_factored_divisor_sum {q : ℕ} (hq : q ≠ 0) (n : ℕ) :
    (if n.Coprime q then μ n else 0) =
      ∑ d ∈ n.divisors, if d ∈ factoredNumbers q.primeFactors then μ (n / d) else 0 := by
  classical
  let F : ArithmeticFunction ℤ :=
    ⟨fun d => if d ∈ factoredNumbers q.primeFactors then 1 else 0, by simp [factoredNumbers]⟩
  let G : ArithmeticFunction ℤ :=
    ⟨fun d => if d.Coprime q then μ d else 0, by simp⟩
  have hF (d : ℕ) : F d = if d ∈ factoredNumbers q.primeFactors then 1 else 0 := rfl
  have hG (d : ℕ) : G d = if d.Coprime q then μ d else 0 := rfl
  have hf : F.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [hF, factoredNumbers, Nat.not_prime_one], fun {a b} ha hb _ => ?_⟩
    simp only [hF, mem_factoredNumbers_iff_primeFactors_subset, Nat.primeFactors_mul ha hb,
      union_subset_iff]
    split_ifs <;> simp_all
  have hg : G.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [hG], fun {a b} _ _ hab => ?_⟩
    simp only [hG, Nat.coprime_mul_iff_left, isMultiplicative_moebius.map_mul_of_coprime hab]
    split_ifs <;> simp_all
  have heq : (F * μ) n = G n := by
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => rw [ArithmeticFunction.map_zero, ArithmeticFunction.map_zero]
    | one => simp [hF, hG, factoredNumbers, Nat.not_prime_one]
    | prime_pow p k hp hk =>
      have hpow (i : ℕ) (hi : i ≠ 0) :
          p ^ i ∈ factoredNumbers q.primeFactors ↔ p ∣ q := by
        rw [mem_factoredNumbers_iff_primeFactors_subset, primeFactors_prime_pow hi hp]
        simp [hp.ne_zero, hp, hq]
      rcases em (p ∣ q) with hpq | hpq
      · have hc : ¬ (p ^ k).Coprime q := by
          rw [Nat.coprime_pow_left_iff hk p q]
          exact mt hp.coprime_iff_not_dvd.mp (not_not_intro hpq)
        rw [hG, ite_eq_right hc, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * μ b), Nat.sum_divisors_prime_pow hp]
        calc
          _ = ∑ i ∈ range (k + 1), μ (p ^ k / p ^ i) := by
            refine sum_congr rfl fun i _ => ?_
            by_cases hi : i = 0
            · simp [hF, hi, factoredNumbers, Nat.not_prime_one]
            · simp [hF, (hpow i hi).mpr hpq]
          _ = ∑ d ∈ (p ^ k).divisors, μ (p ^ k / d) := (Nat.sum_divisors_prime_pow (f := fun d => μ (p ^ k / d)) hp).symm
          _ = ∑ d ∈ (p ^ k).divisors, μ d := Nat.sum_div_divisors _ _
          _ = _ := by
            rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta]
            simp [hp.ne_one, hk.ne']
      · have hc : (p ^ k).Coprime q :=
          (Nat.coprime_pow_left_iff hk p q).mpr (hp.coprime_iff_not_dvd.mpr hpq)
        rw [hG, ite_eq_left hc, mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * μ b), Nat.sum_divisors_prime_pow hp]
        rw [Finset.sum_eq_single 0]
        · simp [hF, factoredNumbers, Nat.not_prime_one]
        · intro i _ hi
          simp [hF, not_congr (hpow i hi) |>.mpr hpq]
        · simp
    | coprime a b _ _ hab ha hb =>
      rw [(hf.mul isMultiplicative_moebius).map_mul_of_coprime hab, ha, hb, hg.map_mul_of_coprime hab]
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * μ b), hG] at heq
  rw [← heq]
  exact sum_congr rfl fun d _ => by rw [hF]; split_ifs <;> simp

/-- For a positive exponent, the reciprocal powers of numbers factored
by the modulus primes have the finite geometric Euler product. Graham
1978, page 86, proof of Lemma 2. -/
theorem factored_reciprocal_power_hasSum (q : ℕ) {a : ℝ} (ha : 0 < a) :
    HasSum (fun n : factoredNumbers q.primeFactors => ((n : ℕ) : ℝ) ^ (-a))
      (∏ p ∈ q.primeFactors, (1 - (p : ℝ) ^ (-a))⁻¹) := by
  let f (n : ℕ) := (n : ℝ) ^ (-a)
  have hmul {m n : ℕ} (_ : m.Coprime n) : f (m * n) = f m * f n := by
    dsimp [f]
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  have hgeom {p : ℕ} (hp : p.Prime) :
      HasSum (fun n : ℕ => f (p ^ n)) (1 - f p)⁻¹ := by
    have hpe : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hfp : f p ∈ Set.Ico (0 : ℝ) 1 := by
      refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_⟩
      simpa [f] using (Real.rpow_lt_rpow_of_exponent_lt hpe (neg_neg_of_pos ha : -a < 0))
    convert hasSum_geometric_of_lt_one hfp.1 hfp.2 using 1
    ext n
    simp only [f, Nat.cast_pow]
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg p), ← Real.rpow_mul_natCast (Nat.cast_nonneg p), mul_comm]
  have hh := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (show f 1 = 1 by simp [f]) hmul (fun {p} hp =>
      (hgeom hp).summable.congr (fun n => (Real.norm_of_nonneg (by dsimp [f]; positivity)).symm))
    q.primeFactors).2
  rw [filter_eq_self.mpr (fun p hp => Nat.prime_of_mem_primeFactors hp)] at hh
  have hprod : (∏ p ∈ q.primeFactors, ∑' n : ℕ, f (p ^ n)) =
      ∏ p ∈ q.primeFactors, (1 - f p)⁻¹ :=
    prod_congr rfl fun p hp => (hgeom (Nat.prime_of_mem_primeFactors hp)).tsum_eq
  rw [hprod] at hh
  exact hh

/-- The finite convolution switch in Graham 1978, page 86, display 13.
The kernel is unrestricted, so it covers the reciprocal and logarithmic
Möbius weights used in Lemma 2. -/
theorem sum_coprime_moebius_eq_factored_convolution {q : ℕ} (hq : q ≠ 0) (m : ℕ)
    (F : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) * F n) =
      ∑ d ∈ (Icc 1 m).filter (fun d => d ∈ factoredNumbers q.primeFactors),
        ∑ n ∈ Icc 1 (m / d), (μ n : ℝ) * F (d * n) := by
  classical
  let G (p : ℕ × ℕ) :=
    if p.1 ∈ factoredNumbers q.primeFactors then (μ p.2 : ℝ) * F (p.1 * p.2) else 0
  calc
    _ = ∑ n ∈ Icc 1 m, ∑ p ∈ n.divisorsAntidiagonal, G p := by
      rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℝ)) (coprime_moebius_eq_factored_divisor_sum hq n)
      push_cast at h
      rw [show (if n.Coprime q then (μ n : ℝ) * F n else 0) =
        (if n.Coprime q then (μ n : ℝ) else 0) * F n by split_ifs <;> simp]
      rw [h, sum_mul, Nat.sum_divisorsAntidiagonal (fun a b => G (a, b))]
      refine sum_congr rfl fun d hd => ?_
      have he := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
      simp [G, ite_mul, Nat.mul_comm d (n / d), he]
    _ = _ := by
      rw [LeanLab.PNTPort.BV.sum_Icc_divisorsAntidiagonal, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      by_cases hd : d ∈ factoredNumbers q.primeFactors <;> simp [G, hd]

end LeanLab.LPZ2007.SplitDensity837
