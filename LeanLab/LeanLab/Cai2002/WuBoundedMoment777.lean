/-
Wu 1993, page 123, displays 3.13 and 3.14, and page 127, Case II.
A logarithmic mean square bound for products of bounded coefficient factors.
Source https://doi.org/10.1093/qmath/44.1.109
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Perelli1996.Divisor103

open Finset
open LeanLab.Perelli1996.Section2
open LeanLab.Perelli1996.Divisor103

namespace LeanLab.Cai2002

/-- A product of arithmetic functions bounded by M on the positive integers
up to N has coefficients bounded by the corresponding ordered divisor count.
This is a derived bound for the factors in Wu page 123. -/
theorem wu_bounded_dirichlet_product777 (N : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (factors : List (ArithmeticFunction ℂ))
    (hbound : ∀ f ∈ factors, ∀ n ∈ Ioc 0 N, ‖f n‖ ≤ M) :
    ∀ n ∈ Ioc 0 N, ‖factors.prod n‖ ≤ M ^ factors.length * (divisorCount factors.length n : ℝ) := by
  induction factors with
  | nil =>
      intro n _
      by_cases hn : n = 1
      · simp [hn, divisorCount]
      · simp [hn, divisorCount, ArithmeticFunction.one_apply_ne]
  | cons f factors ih =>
      intro n hn
      have hrest (g : ArithmeticFunction ℂ) (hg : g ∈ factors) :
          ∀ m ∈ Ioc 0 N, ‖g m‖ ≤ M := hbound g (List.mem_cons_of_mem _ hg)
      have hcount : (divisorCount (factors.length + 1) n : ℝ) =
          ∑ p ∈ n.divisorsAntidiagonal, (divisorCount factors.length p.2 : ℝ) := by
        change ((ArithmeticFunction.zeta ^ (factors.length + 1)) n : ℝ) = _
        rw [pow_succ', ArithmeticFunction.mul_apply, Nat.cast_sum]
        apply sum_congr rfl
        intro p hp
        have hp1 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1
        simp [ArithmeticFunction.zeta_apply_ne hp1, divisorCount]
      simp only [List.prod_cons, List.length_cons, ArithmeticFunction.mul_apply]
      calc
        _ ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖f p.1 * factors.prod p.2‖ :=
          norm_sum_le _ _
        _ ≤ ∑ p ∈ n.divisorsAntidiagonal,
            (M ^ (factors.length + 1)) * (divisorCount factors.length p.2 : ℝ) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hp1, hp2⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hp
          have hprod := (Nat.mem_divisorsAntidiagonal.mp hp).1
          have hp1N : p.1 ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hp1,
            (Nat.le_of_dvd (mem_Ioc.mp hn).1 ⟨p.2, hprod.symm⟩).trans (mem_Ioc.mp hn).2⟩
          have hp2N : p.2 ∈ Ioc 0 N := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hp2,
            (Nat.le_of_dvd (mem_Ioc.mp hn).1 ⟨p.1, by simpa [Nat.mul_comm] using hprod.symm⟩).trans
              (mem_Ioc.mp hn).2⟩
          rw [norm_mul, pow_succ']
          calc
            _ ≤ M * (M ^ factors.length * (divisorCount factors.length p.2 : ℝ)) :=
              mul_le_mul (hbound f (by simp) p.1 hp1N) (ih hrest p.2 hp2N) (norm_nonneg _) hM
            _ = _ := by rw [mul_assoc]
        _ = _ := by rw [hcount, mul_sum]

/-- The harmonic mean square of a bounded product costs a fixed power of the
logarithm. This supplies a bound for the grouped coefficients in Wu 1993,
page 123, displays 3.13 and 3.14, under pointwise bounds on the factors. -/
theorem wu_bounded_dirichlet_mean_square777 (N : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (factors : List (ArithmeticFunction ℂ))
    (hbound : ∀ f ∈ factors, ∀ n ∈ Ioc 0 N, ‖f n‖ ≤ M) :
    (∑ n ∈ Ioc 0 N, ‖factors.prod n‖ ^ 2 / (n : ℝ)) ≤
      M ^ (2 * factors.length) * (1 + Real.log N) ^ (factors.length ^ 2) := by
  let k := factors.length
  have hc : ∀ n ∈ Ioc 0 N, ‖factors.prod n‖ ≤ M ^ k * (divisorCount k n : ℝ) :=
    wu_bounded_dirichlet_product777 N M hM factors hbound
  have hharm0 : (0 : ℝ) ≤ harmonic N := by
    rw [← weightedDivisor_one_sum N]
    exact sum_nonneg fun n _ => weightedDivisor_nonneg 1 n
  have hlog := pow_le_pow_left₀ hharm0 (harmonic_le_one_add_log N) (k ^ 2)
  have hMpow : 0 ≤ M ^ (2 * k) := pow_nonneg hM _
  change _ ≤ M ^ (2 * k) * (1 + Real.log N) ^ (k ^ 2)
  calc
    _ ≤ ∑ n ∈ Ioc 0 N, M ^ (2 * k) * weightedDivisor (k ^ 2) n := by
      apply sum_le_sum
      intro n hn
      have hk := pow_le_pow_left₀ (norm_nonneg _) (hc n hn) 2
      have hd : (divisorCount k n : ℝ) ^ 2 ≤ (divisorCount (k ^ 2) n : ℝ) := by
        exact_mod_cast divisorCount_sq_le k n
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      calc
        _ ≤ ((M ^ k * (divisorCount k n : ℝ)) ^ 2) / n :=
          div_le_div_of_nonneg_right hk hn0
        _ = M ^ (2 * k) * (((divisorCount k n : ℝ) ^ 2) / n) := by
          rw [mul_pow, mul_comm 2 k, pow_mul, mul_div_assoc]
        _ ≤ M ^ (2 * k) * weightedDivisor (k ^ 2) n :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd hn0) hMpow
    _ ≤ M ^ (2 * k) * (harmonic N : ℝ) ^ (k ^ 2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (weightedDivisor_sum_le (k ^ 2) N) hMpow
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog hMpow

/-- The grouped coefficients of k factors bounded by one plus the
logarithm have harmonic mean square at most the logarithmic power k squared
plus twice k. This is the bounded coefficient application on Wu page 123. -/
theorem wu_log_dirichlet_mean_square777 (N : ℕ)
    (factors : List (ArithmeticFunction ℂ))
    (hbound : ∀ f ∈ factors, ∀ n ∈ Ioc 0 N, ‖f n‖ ≤ 1 + Real.log N) :
    (∑ n ∈ Ioc 0 N, ‖factors.prod n‖ ^ 2 / (n : ℝ)) ≤
      (1 + Real.log N) ^ (factors.length ^ 2 + 2 * factors.length) := by
  have hM : 0 ≤ 1 + Real.log N := by positivity
  have h := wu_bounded_dirichlet_mean_square777 N (1 + Real.log N) hM factors hbound
  rw [← pow_add] at h
  simpa only [Nat.add_comm] using h

end LeanLab.Cai2002
