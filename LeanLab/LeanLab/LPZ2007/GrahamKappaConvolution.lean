import LeanLab.LPZ2007.GrahamSquarefree
import LeanLab.LPZ2007.GrahamCoprimeMoebius

/-!
The reciprocal arithmetic weight in Graham 1978, page 87.
AI wrote this Lean code. Goldbach is open.
-/

open Finset
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace LeanLab.LPZ2007.SplitDensity837

/-- The prime factors of Graham's weight give the divisor identity for
its reciprocal. Graham 1978, page 87, before display 11. -/
theorem graham_kappa_divisor_sum_eq {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors,
      (μ d : ℝ) / ((d : ℝ) * ∏ p ∈ d.primeFactors, (1 + (p : ℝ)⁻¹))) =
      (∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹))⁻¹ := by
  classical
  let F (d : ℕ) := (μ d : ℝ) / ((d : ℝ) * ∏ p ∈ d.primeFactors, (1 + (p : ℝ)⁻¹))
  let S := n.divisors.filter Squarefree
  let G (p : ℕ) := -(1 : ℝ) / ((p : ℝ) + 1)
  have hS : (∑ d ∈ n.divisors, F d) = ∑ d ∈ S, F d := by
    symm
    rw [show S = n.divisors.filter Squarefree from rfl, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : Squarefree d
    · simp [hd]
    · simp [hd, F, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]
  have hprod : (∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹))⁻¹ =
      ∏ p ∈ n.primeFactors, (1 + G p) := by
    rw [← Finset.prod_inv_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hpP : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    dsimp [G]
    field_simp
    ring
  change (∑ d ∈ n.divisors, F d) = _
  rw [hS, hprod, prod_one_add]
  refine sum_nbij' Nat.primeFactors (fun t : Finset ℕ => ∏ p ∈ t, p) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    have hdn := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    exact mem_powerset.mpr (Nat.primeFactors_mono hdn hn)
  · intro t ht
    have htp (p : ℕ) (hp : p ∈ t) : p.Prime :=
      Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
    have hdiv := (prod_dvd_prod_of_subset _ _ id (mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd n)
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hn⟩, ?_⟩
    refine Finset.squarefree_prod_of_pairwise_isCoprime (f := id)
      (fun p hp r hr hpr => ?_) fun p hp => (htp p hp).squarefree
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (htp p hp) (htp r hr)).mpr hpr)
  · intro d hd
    exact Nat.prod_primeFactors_of_squarefree (mem_filter.mp hd).2
  · intro t ht
    exact Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht hp)
  · intro d hd
    have hds := (mem_filter.mp hd).2
    have hfactor := Nat.prod_primeFactors_of_squarefree hds
    have hμ : (μ d : ℝ) = ∏ _p ∈ d.primeFactors, (-1 : ℝ) := by
      change (μ : ArithmeticFunction ℝ) d = _
      rw [← (ArithmeticFunction.isMultiplicative_moebius.intCast (R := ℝ)).prod_primeFactors hds]
      exact prod_congr rfl fun p hp => by simp [ArithmeticFunction.moebius_apply_prime (Nat.prime_of_mem_primeFactors hp)]
    dsimp only [F]
    rw [hμ]
    have heq : (d : ℝ) * (∏ p ∈ d.primeFactors, (1 + (p : ℝ)⁻¹)) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) + 1) := by
      nth_rw 1 [← hfactor]
      rw [Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hpP : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      field_simp
    rw [heq, ← prod_div_distrib]

/-- Switching divisors in the reciprocal Graham weight gives a
convolution of a squarefree coefficient and the coprime reciprocal
Möbius sum. Graham 1978, page 87, proof of display 11. -/
theorem graham_kappa_coprime_convolution (q m : ℕ) (F : ℕ → ℝ) :
    let K (d : ℕ) := (d : ℝ) * ∏ p ∈ d.primeFactors, (1 + (p : ℝ)⁻¹)
    (∑ n ∈ (Icc 1 m).filter (fun n => n.Coprime q), (μ n : ℝ) / K n * F n) =
      ∑ d ∈ (Icc 1 m).filter (fun d => d.Coprime q),
        (μ d : ℝ) ^ 2 / ((d : ℝ) * K d) *
          ∑ j ∈ (Icc 1 (m / d)).filter (fun j => j.Coprime (q * d)),
            (μ j : ℝ) / j * F (d * j) := by
  intro K
  classical
  let G (p : ℕ × ℕ) := if (p.1 * p.2).Coprime q then
    (μ (p.1 * p.2) : ℝ) * ((μ p.1 : ℝ) / K p.1) / (p.1 * p.2 : ℕ) * F (p.1 * p.2)
    else 0
  calc
    _ = ∑ n ∈ Icc 1 m, ∑ p ∈ n.divisorsAntidiagonal, G p := by
      rw [sum_filter]
      refine sum_congr rfl fun n hn => ?_
      have hn₁ := (mem_Icc.mp hn).1
      have hnP : 0 < (n : ℝ) := by exact_mod_cast hn₁
      rw [Nat.sum_divisorsAntidiagonal (fun d j => G (d, j))]
      have hprod (d : ℕ) (hd : d ∈ n.divisors) : d * (n / d) = n :=
        Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      have hrewrite :
          (∑ d ∈ n.divisors, G (d, n / d)) =
          ∑ d ∈ n.divisors, if n.Coprime q then (μ n : ℝ) * ((μ d : ℝ) / K d) / n * F n else 0 := by
        refine sum_congr rfl fun d hd => ?_
        dsimp only [G]
        rw [hprod d hd]
      rw [hrewrite]
      by_cases h : n.Coprime q
      · try simp only [ite_eq_left h]
        have heq : (∑ d ∈ n.divisors, (μ d : ℝ) / K d) =
            (∏ p ∈ n.primeFactors, (1 + (p : ℝ)⁻¹))⁻¹ :=
          graham_kappa_divisor_sum_eq (Nat.ne_of_gt hn₁)
        have hpull :
            (∑ d ∈ n.divisors, (μ n : ℝ) * ((μ d : ℝ) / K d) / n * F n) =
              ((μ n : ℝ) / n * F n) * ∑ d ∈ n.divisors, (μ d : ℝ) / K d := by
          rw [mul_sum]
          refine sum_congr rfl fun _ _ => ?_
          ring
        rw [hpull, heq]
        dsimp [K]
        rw [div_eq_mul_inv, mul_inv]
        ring
      · simp [h]
    _ = _ := by
      rw [LeanLab.PNTPort.BV.sum_Icc_divisorsAntidiagonal, sum_filter]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, sum_filter]
      by_cases hd : d.Coprime q
      · rw [ite_eq_left hd]
        refine sum_congr rfl fun j _ => ?_
        have hCoprime : (d * j).Coprime q ↔ j.Coprime q := by
          exact (Nat.coprime_mul_iff_left (m := d) (n := j) (k := q)).trans (and_iff_right hd)
        have hcj : j.Coprime (q * d) ↔ j.Coprime q ∧ j.Coprime d := Nat.coprime_mul_iff_right
        dsimp only [G]
        simp only [hCoprime, hcj]
        by_cases hj : j.Coprime q
        · rw [ite_eq_left hj]
          by_cases hjd : j.Coprime d
          · rw [ite_eq_left (And.intro hj hjd), ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hjd.symm,
              Int.cast_mul, Nat.cast_mul]
            simp only [div_eq_mul_inv, mul_inv]
            ring
          · have hzero : μ (d * j) = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree
              (fun h => hjd (Nat.coprime_of_squarefree_mul h).symm)
            simp [hzero, hjd]
        · simp [hj]
      · rw [ite_eq_right hd]
        refine sum_eq_zero fun j _ => ?_
        simp [G, Nat.coprime_mul_iff_left, hd]

/-- The logarithmic version of the weight convolution in Graham 1978,
page 87, before the first use of display 10. -/
theorem graham_kappa_coprime_log_sum_eq (q : ℕ) (X : ℝ) :
    let K (d : ℕ) := (d : ℝ) * ∏ p ∈ d.primeFactors, (1 + (p : ℝ)⁻¹)
    (∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n => n.Coprime q),
      (μ n : ℝ) / K n * Real.log (X / n)) =
      ∑ d ∈ (Icc 1 ⌊X⌋₊).filter (fun d => d.Coprime q),
        (μ d : ℝ) ^ 2 / ((d : ℝ) * K d) *
          ∑ j ∈ (Icc 1 ⌊X / (d : ℝ)⌋₊).filter (fun j => j.Coprime (q * d)),
            (μ j : ℝ) / j * Real.log ((X / d) / j) := by
  intro K
  rw [graham_kappa_coprime_convolution]
  refine sum_congr rfl fun d _ => ?_
  rw [Nat.floor_div_natCast]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.cast_mul, div_div]

end LeanLab.LPZ2007.SplitDensity837
