import LeanLab.LPZ2007.GrahamFiniteReduction
import LeanLab.PNTPort.StrongPNT.Bridge
import Mathlib.NumberTheory.Chebyshev

/-!
The mixed von Mangoldt term for Graham's large-product range.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- Logarithmic smoothing of the Chebyshev upper bound. This is the
partial summation bound used in Graham 1978, page 91. -/
theorem mangoldt_log_div_sum_le {m : ℕ} (hm : 2 ≤ m) :
    (∑ n ∈ Icc 2 m, Λ n * Real.log ((m : ℝ) / n)) ≤ (Real.log 4 + 4) * m := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  let f (x : ℝ) := Real.log m - Real.log x
  have hpositive : ∀ x ∈ Set.Icc (2 : ℝ) m, 0 < x := fun x hx => by linarith [hx.1]
  have hdiff (x : ℝ) (hx : x ∈ Set.Icc (2 : ℝ) m) : HasDerivAt f (-x⁻¹) x := by
    exact (Real.hasDerivAt_log (hpositive x hx).ne').const_sub (Real.log (m : ℝ))
  have hcont : ContinuousOn (fun x : ℝ => -x⁻¹) (Set.Icc (2 : ℝ) m) :=
    (continuousOn_id.inv₀ (fun x hx => (hpositive x hx).ne')).neg
  have hint : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) m) :=
    (hcont.integrableOn_compact isCompact_Icc).congr_fun
      (fun x hx => ((hdiff x hx).deriv).symm) measurableSet_Icc
  have hab := sum_mul_eq_sub_integral_mul₁ (c := fun n => Λ n) (by simp) (by simp) m
    (fun x hx => (hdiff x hx).differentiableAt) hint
  have hsum : (∑ n ∈ Icc 2 m, Λ n * Real.log ((m : ℝ) / n)) =
      ∑ n ∈ Icc 0 m, f n * Λ n := by
    calc
      _ = ∑ n ∈ Icc 2 m, f n * Λ n := by
        refine sum_congr rfl fun n hn => ?_
        have hn₀ : (0 : ℝ) < n := by
          exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) (mem_Icc.mp hn).1)
        rw [Real.log_div hm₀.ne' hn₀.ne']
        exact mul_comm _ _
      _ = _ := by
        refine sum_subset (Icc_subset_Icc_left (by decide)) fun n hn hnot => ?_
        have hn₁ : n = 0 ∨ n = 1 := by simp only [mem_Icc] at hn hnot; omega
        rcases hn₁ with rfl | rfl <;> simp
  have hintψ : IntegrableOn (fun x : ℝ => deriv f x * Chebyshev.psi x) (Set.Icc (2 : ℝ) m) := by
    simpa only [Chebyshev.psi_eq_sum_Icc] using
      (integrableOn_mul_sum_Icc (fun n => Λ n) (by norm_num : (0 : ℝ) ≤ 2) hint)
  have heq : (∑ n ∈ Icc 2 m, Λ n * Real.log ((m : ℝ) / n)) =
      ∫ x in Set.Ioc (2 : ℝ) m, x⁻¹ * Chebyshev.psi x := by
    rw [hsum]
    simp only [Nat.floor_natCast, f, sub_self, zero_mul, zero_sub,
      ← Chebyshev.psi_eq_sum_Icc] at hab
    rw [hab, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    rw [(hdiff x ⟨hx.1.le, hx.2⟩).deriv, neg_mul, neg_neg]
  rw [heq]
  have hint' : IntegrableOn (fun x : ℝ => x⁻¹ * Chebyshev.psi x) (Set.Ioc (2 : ℝ) m) :=
    ((hintψ.mono_set Set.Ioc_subset_Icc_self).neg).congr_fun
      (fun x hx => by simp [(hdiff x ⟨hx.1.le, hx.2⟩).deriv]) measurableSet_Ioc
  calc
    _ ≤ ∫ x in Set.Ioc (2 : ℝ) m, (Real.log 4 + 4) := by
      refine setIntegral_mono_on hint' (integrableOn_const (by simp))
        measurableSet_Ioc fun x hx => ?_
      have hx₀ := hpositive x ⟨hx.1.le, hx.2⟩
      calc
        _ ≤ x⁻¹ * ((Real.log 4 + 4) * x) :=
          mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self hx₀.le) (by positivity)
        _ = _ := by field_simp
    _ ≤ _ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hmR, smul_eq_mul]
      rw [mul_comm (Real.log 4 + 4) (m : ℝ)]
      exact mul_le_mul_of_nonneg_right (sub_le_self (m : ℝ) (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity : 0 ≤ Real.log 4 + 4)

/-- At every index supported by von Mangoldt, its mixed term with the
logarithmic cutoff is the product of von Mangoldt and its clipped value.
Graham 1978, page 91. -/
theorem log_cutoff_mul_vonMangoldt {z : ℝ} (hz : 1 ≤ z) (n : ℕ) :
    (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
      (μ d : ℝ) * Real.log (z / d)) * Λ n = min (Real.log z) (Λ n) * Λ n := by
  by_cases h : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp h
    rw [log_moebius_cutoff_prime_pow hp hk hz, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h, mul_zero, mul_zero]

/-- The clipped von Mangoldt sum differs from the Chebyshev main term by
a nonnegative error bounded by a constant times the sample size.
Graham 1978, pages 90 and 91. -/
theorem clipped_mangoldt_chebyshev_error :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, 2 ≤ m → ∀ {z : ℝ}, 1 ≤ z → z ≤ (m : ℝ) →
      |(∑ n ∈ Icc 2 m, min (Real.log z) (Λ n) * Λ n) -
        Real.log z * Chebyshev.psi m| ≤ C * m := by
  obtain ⟨K, hK⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨Real.log 4 + 4 + 2 * max K 0, by positivity, ?_⟩
  intro m hm z hz hzm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlz := Real.log_nonneg hz
  have hlm : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hlog_le : Real.log z ≤ Real.log m := Real.log_le_log (by linarith) hzm
  have hpsi : (∑ n ∈ Icc 2 m, Λ n) = Chebyshev.psi m := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    refine sum_subset (Icc_subset_Icc_left (by decide)) fun n hn hnot => ?_
    have hn₁ : n = 0 ∨ n = 1 := by simp only [mem_Icc] at hn hnot; omega
    rcases hn₁ with rfl | rfl <;> simp
  have hd : (∑ n ∈ Icc 2 m, min (Real.log z) (Λ n) * Λ n) ≤ Real.log z * Chebyshev.psi m := by
    rw [← hpsi, mul_sum]
    exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_right (min_le_left _ _) (by simp)
  have hnp : (∑ n ∈ Icc 2 m, if n.Prime then 0 else Λ n) ≤
      Chebyshev.psi m - Chebyshev.theta m := by
    have hsub : Icc 2 m ⊆ Ioc 0 m := by
      intro n hn
      simp only [mem_Icc, mem_Ioc] at hn ⊢
      omega
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
    have heq (n : ℕ) : (if ¬n.Prime then Λ n else 0) = if n.Prime then 0 else Λ n := by
      by_cases hn : n.Prime <;> simp [hn]
    simp_rw [heq]
    refine sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => ?_
    split_ifs <;> simp
  have hsqrt : Real.log m ≤ 2 * Real.sqrt m := by
    rw [Real.sqrt_eq_rpow]
    convert Real.log_le_rpow_div (x := (m : ℝ)) hm0.le (by norm_num : (0 : ℝ) < 1 / 2) using 1
    ring
  have htail : Real.log m * (Chebyshev.psi m - Chebyshev.theta m) ≤ 2 * max K 0 * m := by
    have hS := Real.sqrt_nonneg (m : ℝ)
    have hdiff : Chebyshev.psi m - Chebyshev.theta m ≤ max K 0 * Real.sqrt m :=
      (hK m).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
    calc
      _ ≤ (2 * Real.sqrt m) * (max K 0 * Real.sqrt m) :=
        mul_le_mul hsqrt hdiff (sub_nonneg.mpr (Chebyshev.theta_le_psi m)) (by positivity)
      _ = _ := by
        calc
          _ = 2 * max K 0 * Real.sqrt (m : ℝ) ^ 2 := by ring
          _ = _ := by rw [Real.sq_sqrt hm0.le]
  rw [abs_of_nonpos (sub_nonpos.mpr hd), neg_sub, ← hpsi, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ n ∈ Icc 2 m, (Λ n * Real.log ((m : ℝ) / n) +
        Real.log m * (if n.Prime then 0 else Λ n)) := by
      refine sum_le_sum fun n hn => ?_
      have hn₀ : (0 : ℝ) < n := by
        exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) (mem_Icc.mp hn).1)
      have hnm : (n : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hn).2
      have hlam : 0 ≤ Λ n := by simp
      have hlog : 0 ≤ Real.log ((m : ℝ) / n) := Real.log_nonneg ((one_le_div hn₀).mpr hnm)
      by_cases hp : n.Prime
      · rw [ite_eq_left hp, mul_zero, add_zero, ← sub_mul, mul_comm (Λ n),
          Real.log_div hm0.ne' hn₀.ne']
        apply mul_le_mul_of_nonneg_right _ hlam
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        rcases le_total (Real.log z) (Real.log n) with hle | hle
        · rw [min_eq_left hle, sub_self]
          exact sub_nonneg.mpr (Real.log_le_log hn₀ hnm)
        · rw [min_eq_right hle]
          linarith
      · rw [ite_eq_right hp]
        have hmn : 0 ≤ min (Real.log z) (Λ n) := le_min hlz hlam
        nlinarith only [mul_nonneg hmn hlam, mul_nonneg hlog hlam,
          mul_le_mul_of_nonneg_right hlog_le hlam]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      have hp := mangoldt_log_div_sum_le hm
      have ht := (mul_le_mul_of_nonneg_left hnp hlm).trans htail
      linarith only [hp, ht]

/-- The von Mangoldt main term in the one-sided expansion of Graham's
large-product correlation, pages 90 and 91. -/
theorem mixed_cutoff_mangoldt_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 2 ≤ m → ∀ {z : ℝ}, 1 ≤ z → z ≤ (m : ℝ) →
      |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
            (μ d : ℝ) * Real.log (z / d)) * Λ n) - (m : ℝ) * Real.log z| ≤ C * m := by
  have hpsi : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ A * x / Real.log x := by
    obtain ⟨c, hc, K, hK⟩ := LeanLab.PNTPort.psi_explicit_strong
    refine ⟨|K| * (2 / c ^ 2), by positivity, fun x hx => ?_⟩
    have hx₀ : 0 ≤ x := by linarith
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    let u := c * Real.sqrt (Real.log x)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hsq : u ^ 2 ≤ 2 * Real.exp u := by
      have := Real.quadratic_le_exp_of_nonneg hu
      nlinarith only [hu, this]
    have hu_sq : u ^ 2 = c ^ 2 * Real.log x := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt hl.le]
    have hE : Real.exp (-u) ≤ (2 / c ^ 2) / Real.log x := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply (div_le_div_iff₀ (Real.exp_pos u) hl).2
      rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc)]
      rw [mul_comm (Real.log x), ← hu_sq]
      exact hsq
    calc
      _ ≤ K * x * Real.exp (-u) := by simpa only [u, neg_mul] using hK x hx
      _ ≤ |K| * x * Real.exp (-u) := by
        gcongr
        exact le_abs_self _
      _ ≤ |K| * x * ((2 / c ^ 2) / Real.log x) := by gcongr
      _ = _ := by ring
  obtain ⟨A, hA, hApsi⟩ := hpsi
  obtain ⟨B, hB, hclip⟩ := clipped_mangoldt_chebyshev_error
  refine ⟨A + B + 1, by positivity, ?_⟩
  intro m hm z hz hzm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmlog : 0 < Real.log m := Real.log_pos (by linarith)
  have hzlog := Real.log_nonneg hz
  have hlog : Real.log z ≤ Real.log m := Real.log_le_log (by linarith) hzm
  have hweighted : |Real.log z * Chebyshev.psi m - (m : ℝ) * Real.log z| ≤ A * m := by
    rw [show Real.log z * Chebyshev.psi m - (m : ℝ) * Real.log z =
      Real.log z * (Chebyshev.psi m - m) by ring, abs_mul, abs_of_nonneg hzlog]
    calc
      _ ≤ Real.log z * (A * m / Real.log m) := mul_le_mul_of_nonneg_left (hApsi m hmR) hzlog
      _ ≤ Real.log m * (A * m / Real.log m) := mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = _ := by field_simp
  simp_rw [log_cutoff_mul_vonMangoldt hz]
  exact (abs_sub_le _ (Real.log z * Chebyshev.psi m) _).trans (by
    linarith only [hclip hm hz hzm, hweighted, Nat.cast_nonneg (α := ℝ) m])

/-- Graham's correlation at the endpoint where the upper cutoff equals
the sample size. Graham 1978, page 84 after the theorem. -/
theorem graham_correlation_at_sample_cutoff :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ} {z : ℝ}, 1 < z → z ≤ (m : ℝ) →
      |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z),
            (μ d : ℝ) * Real.log (z / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ m),
            (μ e : ℝ) * Real.log ((m : ℝ) / e))) - (m : ℝ) * Real.log z| ≤ C * m := by
  obtain ⟨C, hC, hmain⟩ := mixed_cutoff_mangoldt_asymptotic
  refine ⟨C, hC, ?_⟩
  intro m z hz hzm
  have hmR : (1 : ℝ) < m := hz.trans_le hzm
  have hm : 2 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast hmR : 1 < m)
  have hEq : (∑ n ∈ Icc 2 m,
      (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)) *
      (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ m), (μ e : ℝ) * Real.log ((m : ℝ) / e))) =
      ∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)) * Λ n := by
    refine sum_congr rfl fun n hn => ?_
    obtain ⟨hn₁, hnm⟩ := mem_Icc.mp hn
    have htail : n.divisors.filter (fun e : ℕ => (m : ℝ) < (e : ℝ)) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he
      exact not_lt_of_ge (by exact_mod_cast (Nat.divisor_le he).trans hnm)
    rw [log_moebius_cutoff_eq_vonMangoldt_sub (by linarith : (0 : ℝ) < m) (by omega : n ≠ 1),
      htail, sum_empty, sub_zero]
  rw [hEq]
  exact hmain hm hz.le hzm

/-- CONDITIONAL ON the one-sided complementary tail bound.
Use the mixed von Mangoldt asymptotic to reduce the large-product
correlation to a tail. This is a one-sided variant of the expansion
in Graham 1978, page 90, display 19. -/
theorem graham_large_product_of_complement_bound
    (htail : ∃ B : ℝ, 0 ≤ B ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ ≤ z₂ → ∀ m : ℕ,
      z₂ ≤ (m : ℝ) → (m : ℝ) < z₁ * z₂ →
        |∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
            (μ d : ℝ) * Real.log (z₁ / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => z₂ < (e : ℝ)),
            (μ e : ℝ) * Real.log (z₂ / e))| ≤ B * m) :
    ∃ C : ℝ, 0 < C ∧ ∀ z₁ z₂ : ℝ, 1 < z₁ → z₁ ≤ z₂ → ∀ m : ℕ,
      z₂ ≤ (m : ℝ) → (m : ℝ) < z₁ * z₂ →
        |(∑ n ∈ Icc 2 m,
          (∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
            (μ d : ℝ) * Real.log (z₁ / d)) *
          (∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂),
            (μ e : ℝ) * Real.log (z₂ / e))) - (m : ℝ) * Real.log z₁| ≤ C * (m : ℝ) := by
  obtain ⟨A, hA, hmain⟩ := mixed_cutoff_mangoldt_asymptotic
  obtain ⟨B, hB, herr⟩ := htail
  refine ⟨A + B, by positivity, ?_⟩
  intro z₁ z₂ h₁ h₁₂ m h₂m hm
  have h₁m : 1 < (m : ℝ) := h₁.trans_le (h₁₂.trans h₂m)
  have hm₂ : 2 ≤ m := Nat.succ_le_of_lt (by exact_mod_cast h₁m : 1 < m)
  let f (n : ℕ) := ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ z₁),
    (μ d : ℝ) * Real.log (z₁ / d)
  let g (n : ℕ) := ∑ e ∈ n.divisors.filter (fun e : ℕ => (e : ℝ) ≤ z₂),
    (μ e : ℝ) * Real.log (z₂ / e)
  let r (n : ℕ) := ∑ e ∈ n.divisors.filter (fun e : ℕ => z₂ < (e : ℝ)),
    (μ e : ℝ) * Real.log (z₂ / e)
  change |(∑ n ∈ Icc 2 m, f n * g n) - (m : ℝ) * Real.log z₁| ≤ _
  have hsum : (∑ n ∈ Icc 2 m, f n * g n) =
      (∑ n ∈ Icc 2 m, f n * Λ n) - ∑ n ∈ Icc 2 m, f n * r n := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn => ?_
    have hn₂ := (mem_Icc.mp hn).1
    have hg : g n = Λ n - r n :=
      log_moebius_cutoff_eq_vonMangoldt_sub (zero_lt_one.trans (h₁.trans_le h₁₂)) (by omega)
    rw [hg, mul_sub]
  rw [hsum, sub_right_comm]
  have he := abs_sub
    ((∑ n ∈ Icc 2 m, f n * Λ n) - (m : ℝ) * Real.log z₁)
    (∑ n ∈ Icc 2 m, f n * r n)
  have hmixed : |(∑ n ∈ Icc 2 m, f n * Λ n) - (m : ℝ) * Real.log z₁| ≤ A * m :=
    hmain hm₂ h₁.le (h₁₂.trans h₂m)
  have hres : |∑ n ∈ Icc 2 m, f n * r n| ≤ B * m := herr z₁ z₂ h₁ h₁₂ m h₂m hm
  exact he.trans (by linarith only [hmixed, hres])

end LeanLab.LPZ2007.SplitDensity837
