import LeanLab.LPZ2007.GrahamLogDiagonal942
import LeanLab.LPZ2007.GrahamLogPrimitive942
import LeanLab.LPZ2007.GrahamDefectSampling942

/-!
The Euler convolution in Graham's coprime logarithmic main term.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Removing primes of the modulus from the logarithmic Möbius sum
is equivalent to averaging the unrestricted sum over complementary
cutoffs supported on those primes. Graham page 86 display 10. -/
theorem graham_coprime_log_convolution {r : ℕ} (hr : 0 < r) (z : ℝ) :
    grahamCoprimeLogSum r z =
      ∑ a ∈ (Ioc 0 ⌊z⌋₊).filter (· ∈ Nat.factoredNumbers r.primeFactors),
        (a : ℝ)⁻¹ * grahamCoprimeLogSum 1 (z / a) := by
  classical
  let N := ⌊z⌋₊
  let v (p : ℕ) : ℂ := if p ∈ r.primeFactors then 0 else 1
  let V := prodPrimeFactors (fun p ↦ 1 - v p)
  have hcop (n : ℕ) (hn : n ≠ 0) :
      prodPrimeFactors v n = if n.Coprime r then 1 else 0 := by
    rw [prodPrimeFactors_apply hn]
    by_cases h : n.Coprime r
    · rw [ite_eq_left h]
      exact prod_eq_one fun p hp ↦ ite_eq_right (disjoint_left.mp h.disjoint_primeFactors hp)
    · rw [ite_eq_right h]
      have hdis : ¬ Disjoint n.primeFactors r.primeFactors := by
        rwa [Nat.disjoint_primeFactors hn hr.ne']
      obtain ⟨p, hp, hpr⟩ := not_disjoint_iff.mp hdis
      exact prod_eq_zero hp (ite_eq_left hpr)
  have hfactor (a : ℕ) (ha : a ≠ 0) :
      V a = if a ∈ Nat.factoredNumbers r.primeFactors then 1 else 0 := by
    dsimp only [V]
    rw [prodPrimeFactors_apply ha]
    by_cases h : a ∈ Nat.factoredNumbers r.primeFactors
    · rw [ite_eq_left h]
      exact prod_eq_one fun p hp ↦ by
        simp only [v, ite_eq_left (Nat.primeFactors_subset_of_mem_factoredNumbers h hp), sub_zero]
    · rw [ite_eq_right h]
      have hsub : ¬ a.primeFactors ⊆ r.primeFactors := by
        intro hsub
        exact h (Nat.mem_factoredNumbers_of_primeFactors_subset ha hsub)
      obtain ⟨p, hp, hpr⟩ := not_subset.mp hsub
      exact prod_eq_zero hp (by simp only [v, ite_eq_right hpr, sub_self])
  have hcoef (n : ℕ) (hn : n ≠ 0) :
      (if n.Coprime r then (μ n : ℝ) else 0) =
        ∑ a ∈ n.divisors, if a ∈ Nat.factoredNumbers r.primeFactors then (μ (n / a) : ℝ) else 0 := by
    apply Complex.ofReal_injective
    push_cast
    have h := congrArg (fun f : ArithmeticFunction ℂ ↦ f n) (graham_weighted_moebius_convolution v)
    simp only [pmul_apply, hcop n hn, intCoe_apply, mul_apply] at h
    rw [Nat.sum_divisorsAntidiagonal (fun d e ↦ V d * (μ e : ℂ))] at h
    rw [show (∑ a ∈ n.divisors, V a * (μ (n / a) : ℂ)) =
        ∑ a ∈ n.divisors, if a ∈ Nat.factoredNumbers r.primeFactors then (μ (n / a) : ℂ) else 0 by
      apply sum_congr rfl
      intro a ha
      rw [hfactor a (Nat.pos_of_mem_divisors ha).ne']
      split_ifs <;> simp] at h
    simp only [apply_ite, Complex.ofReal_intCast, Complex.ofReal_zero]
    by_cases hnC : n.Coprime r <;> simpa [hnC] using h
  let W (a b : ℕ) : ℝ := if a ∈ Nat.factoredNumbers r.primeFactors then
    (a : ℝ)⁻¹ * ((μ b : ℝ) / b * Real.log (z / (a * b : ℕ))) else 0
  rw [grahamCoprimeLogSum, sum_filter]
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ a ∈ n.divisors, W a (n / a) := by
      apply sum_congr rfl
      intro n hn
      have hn₀ := (mem_Ioc.mp hn).1.ne'
      have hh : (if n.Coprime r then (μ n : ℝ) / n * Real.log (z / n) else 0) =
          (if n.Coprime r then (μ n : ℝ) else 0) * ((n : ℝ)⁻¹ * Real.log (z / n)) := by
        split_ifs <;> simp [div_eq_mul_inv, mul_assoc]
      rw [hh, hcoef n hn₀, sum_mul]
      apply sum_congr rfl
      intro a ha
      have hap := Nat.dvd_of_mem_divisors ha
      have hm : a * (n / a) = n := Nat.mul_div_cancel' hap
      by_cases h : a ∈ Nat.factoredNumbers r.primeFactors
      · dsimp only [W]
        rw [ite_eq_left h, ite_eq_left h, hm]
        have hc : (n : ℝ) = (a : ℝ) * ↑(n / a : ℕ) := by exact_mod_cast hm.symm
        rw [hc, mul_inv]
        ring
      · simp [W, h]
    _ = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), W a b := (graham_hyperbolic_sum N W).symm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro a _
      by_cases ha : a ∈ Nat.factoredNumbers r.primeFactors
      · simp only [W, ha, ite_true, ← mul_sum]
        congr 1
        rw [grahamCoprimeLogSum, filter_true_of_mem (fun b _ ↦ Nat.coprime_one_right b),
          Nat.floor_div_natCast]
        exact sum_congr rfl fun b _ ↦ by rw [Nat.cast_mul, div_div]
      · simp [W, ha]

/-- Graham's coprime logarithmic sum is bounded by four times the
modulus over its totient. This is the uniform size bound in the
reduction to the coprime asymptotic on page 86. -/
theorem graham_coprime_log_size {r : ℕ} (hr : 0 < r) (z : ℝ) :
    |grahamCoprimeLogSum r z| ≤ 4 * ((r : ℝ) / r.totient) := by
  classical
  rw [graham_coprime_log_convolution hr]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ (Ioc 0 ⌊z⌋₊).filter (· ∈ Nat.factoredNumbers r.primeFactors),
        (a : ℝ)⁻¹ * 4 := by
      apply sum_le_sum
      intro a ha
      have ha₀ := (mem_Ioc.mp (mem_filter.mp ha).1).1
      have haR : (0 : ℝ) < a := by exact_mod_cast ha₀
      have haz : (a : ℝ) ≤ z := (Nat.le_floor_iff' ha₀.ne').mp (mem_Ioc.mp (mem_filter.mp ha).1).2
      have h := graham_moebius_log_weight_uniform ((one_le_div haR).mpr haz)
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (a : ℝ)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa [grahamCoprimeLogSum, filter_true_of_mem (fun d _ ↦ Nat.coprime_one_right d)] using h
    _ ≤ _ := by
      rw [← sum_mul, mul_comm 4]
      exact mul_le_mul_of_nonneg_right (graham_factored_reciprocal_le hr _) (by norm_num)

end LeanLab.LPZ2007.SplitDensity837
