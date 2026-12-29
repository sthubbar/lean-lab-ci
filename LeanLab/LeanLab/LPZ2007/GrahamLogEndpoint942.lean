import LeanLab.LPZ2007.GrahamFinite942
import LeanLab.PNTPort.StrongPNT.Bridge

/-!
The upper-cutoff endpoint in Graham's large-product formula.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- The logarithmically weighted von Mangoldt sum through a real
cutoff is bounded by a constant times that cutoff. This is the
partial summation step on Graham pages 90 and 91. -/
theorem graham_mangoldt_log_weight_le {z : ℝ} (hz : 1 ≤ z) :
    (∑ n ∈ Ioc 0 ⌊z⌋₊, Λ n * Real.log (z / n)) ≤ (Real.log 4 + 4) * z := by
  by_cases h : 2 ≤ z
  · have hdiff (u : ℝ) (hu : u ∈ Set.Icc (2 : ℝ) z) : DifferentiableAt ℝ Real.log u :=
      Real.differentiableAt_log (by have := hu.1; linarith)
    have hint : IntegrableOn (fun u : ℝ ↦ u⁻¹) (Set.Icc (2 : ℝ) z) := by
      apply ContinuousOn.integrableOn_Icc
      intro u hu
      exact (continuousAt_inv₀ (by have := hu.1; linarith)).continuousWithinAt
    have hAbel := sum_mul_eq_sub_integral_mul₁ ArithmeticFunction.vonMangoldt
      (by simp) (by simp) z hdiff (by rwa [Real.deriv_log'])
    rw [Real.deriv_log'] at hAbel
    simp_rw [← Chebyshev.psi_eq_sum_Icc] at hAbel
    have hz₀ : 0 < z := zero_lt_one.trans_le hz
    have hsum : (∑ n ∈ Ioc 0 ⌊z⌋₊, Λ n * Real.log (z / n)) =
        Real.log z * Chebyshev.psi z - ∑ n ∈ Icc 0 ⌊z⌋₊, Real.log n * Λ n := by
      have hnI : Ioc 0 ⌊z⌋₊ = (Icc 0 ⌊z⌋₊).erase 0 := by
        ext n
        simp only [mem_Ioc, mem_erase, mem_Icc]
        omega
      calc
        _ = ∑ n ∈ Ioc 0 ⌊z⌋₊, (Real.log z * Λ n - Real.log n * Λ n) := by
          apply sum_congr rfl
          intro n hn
          have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast (mem_Ioc.mp hn).1.ne'
          rw [Real.log_div hz₀.ne' hn₀]
          ring
        _ = _ := by
          rw [sum_sub_distrib, ← mul_sum, ← Chebyshev.psi, hnI]
          have hm : 0 ∈ Icc 0 ⌊z⌋₊ := by simp
          have hh := sum_erase_add (Icc 0 ⌊z⌋₊) (fun n : ℕ ↦ Real.log n * Λ n) hm
          simp only [Nat.cast_zero, Real.log_zero, zero_mul, add_zero] at hh
          rw [hh]
    rw [hsum, hAbel]
    ring_nf
    have hI : IntegrableOn (fun u : ℝ ↦ u⁻¹ * Chebyshev.psi u) (Set.Ioc (2 : ℝ) z) := by
      simp_rw [Chebyshev.psi_eq_sum_Icc]
      exact (integrableOn_mul_sum_Icc ArithmeticFunction.vonMangoldt (by norm_num) hint).mono_set
        Set.Ioc_subset_Icc_self
    calc
      _ ≤ ∫ u in Set.Ioc (2 : ℝ) z, (Real.log 4 + 4) := by
        apply setIntegral_mono_on hI (integrableOn_const (by simp [Real.volume_Ioc])) measurableSet_Ioc
        intro u hu
        have hu₀ : 0 < u := by have := hu.1; linarith
        rw [inv_mul_eq_div, div_le_iff₀ hu₀]
        exact Chebyshev.psi_le_const_mul_self hu₀.le
      _ ≤ _ := by
        rw [← intervalIntegral.integral_of_le h, intervalIntegral.integral_const, smul_eq_mul]
        calc
          _ ≤ z * (Real.log 4 + 4) :=
            mul_le_mul_of_nonneg_right (show z - 2 ≤ z by linarith)
              (show 0 ≤ Real.log 4 + 4 by positivity)
          _ = _ := by ring
  · have hzN : ⌊z⌋₊ = 1 := by
      apply Nat.floor_eq_iff (zero_le_one.trans hz) |>.mpr
      exact ⟨by simpa using hz, by norm_num; exact lt_of_not_ge h⟩
    rw [hzN, show Ioc (0 : ℕ) 1 = {1} by decide]
    simp
    positivity

/-- Multiplying the prime number theorem error by the logarithm of
any cutoff through m still gives a linear bound. This supplies the
von Mangoldt main term in Graham page 90. -/
theorem graham_psi_log_error :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ z : ℝ, 1 ≤ z → z ≤ m →
      |Chebyshev.psi m - m| * Real.log z ≤ C * (m : ℝ) := by
  obtain ⟨c, hc, B, hB⟩ := LeanLab.PNTPort.psi_explicit_strong
  refine ⟨(|B| + 1) * (2 / c ^ 2), by positivity, ?_⟩
  intro m hm z hz hmz
  have hm₂ : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  let u : ℝ := Real.sqrt (Real.log m)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u ^ 2 = Real.log m := Real.sq_sqrt (Real.log_nonneg (by linarith))
  have he : (c * u) ^ 2 / 2 ≤ Real.exp (c * u) := by
    have hh := mul_nonneg hc.le hu₀
    linarith only [Real.quadratic_le_exp_of_nonneg hh, hh]
  have hb : Real.log m * Real.exp (-(c * u)) ≤ 2 / c ^ 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hc)]
    rw [← hu₂]
    nlinarith
  have hlog : Real.log z ≤ Real.log m := Real.log_le_log (zero_lt_one.trans_le hz) hmz
  calc
    _ ≤ (B * (m : ℝ) * Real.exp (-(c * u))) * Real.log z :=
      mul_le_mul_of_nonneg_right (by simpa only [u, neg_mul] using hB m hm₂) (Real.log_nonneg hz)
    _ ≤ (((|B| + 1) * (m : ℝ)) * Real.exp (-(c * u))) * Real.log m := by
      refine mul_le_mul ?_ hlog (Real.log_nonneg hz) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) hm₀.le) (by positivity)
    _ = ((|B| + 1) * (m : ℝ)) * (Real.log m * Real.exp (-(c * u))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

/-- When the upper cutoff equals the sample length, the remaining
correlation differs from the predicted main term by a linear error.
This is the von Mangoldt portion of the large-product computation on
Graham pages 90 and 91. -/
theorem graham_log_bilinear_upper_endpoint :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ z : ℝ, 1 < z → z ≤ m →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z),
          (μ d : ℝ) * Real.log (z / d)) *
        (∑ d ∈ n.divisors.filter (· ≤ m), (μ d : ℝ) * Real.log ((m : ℝ) / d))) -
          (m : ℝ) * Real.log z| ≤ C * (m : ℝ) := by
  classical
  obtain ⟨C, hC, hpsi⟩ := graham_psi_log_error
  obtain ⟨B, hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D := |B| + 1
  refine ⟨C + (Real.log 4 + 4) + 2 * D, by positivity, ?_⟩
  intro m z hz hzm
  have hm₂ : 2 ≤ m := by
    have h : (1 : ℝ) < m := hz.trans_le hzm
    exact_mod_cast h
  have hm₀ : (0 : ℝ) < m := by have h := hz.trans_le hzm; linarith
  let S := Icc 2 m
  let L (n : ℕ) :=
    ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)
  let U := ∑ n ∈ S, L n * Λ n
  let ψm := Chebyshev.psi (m : ℝ)
  have hψm : ψm = ∑ n ∈ S, Λ n := by
    dsimp only [ψm, Chebyshev.psi]
    rw [Nat.floor_natCast]
    symm
    apply sum_subset
    · intro n hn
      exact mem_Ioc.mpr ⟨by have := (mem_Icc.mp hn).1; omega, (mem_Icc.mp hn).2⟩
    · intro n hn hns
      have hn₁ : n = 1 := by
        obtain ⟨h₁, h₂⟩ := mem_Ioc.mp hn
        by_contra h
        exact hns (mem_Icc.mpr ⟨by omega, h₂⟩)
      simp [hn₁]
  have hfull (n : ℕ) (hn : n ∈ S) :
      (∑ d ∈ n.divisors.filter (· ≤ m), (μ d : ℝ) * Real.log ((m : ℝ) / d)) = Λ n := by
    have hnm := (mem_Icc.mp hn).2
    have hn₂ := (mem_Icc.mp hn).1
    have hi := graham_log_cutoff_complement hn₂ hm₀
    simp_rw [Nat.cast_le] at hi
    have hempty : n.divisors.filter (fun k ↦ (m : ℝ) < (↑(n / k : ℕ) : ℝ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have this := (mem_filter.mp hk).2
      exact (not_lt_of_ge (by exact_mod_cast (Nat.div_le_self n k).trans hnm)) this
    rw [hempty, sum_empty, add_zero] at hi
    exact hi
  have hsum :
      (∑ n ∈ Icc 2 m, L n * (∑ d ∈ n.divisors.filter (· ≤ m),
        (μ d : ℝ) * Real.log ((m : ℝ) / d))) = U :=
    sum_congr rfl fun n hn ↦ by rw [hfull n hn]
  rw [hsum]
  have hpoint (n : ℕ) :
      0 ≤ Λ n * (Real.log z - L n) ∧
      Λ n * (Real.log z - L n) ≤
        (if (n : ℝ) ≤ z then Λ n * Real.log (z / n) else 0) +
          (if n.Prime then 0 else Real.log z * Λ n) := by
    by_cases hnp : Nat.Prime n
    · have hn₀ : (0 : ℝ) < n := by exact_mod_cast hnp.pos
      have hL : L n = Real.log (min z (n : ℝ)) := by
        simpa [L] using graham_log_cutoff_prime_pow hnp (k := 1) (by norm_num) hz.le
      rw [hL, ite_eq_left hnp, add_zero]
      by_cases hnz : (n : ℝ) ≤ z
      · rw [min_eq_right hnz, ite_eq_left hnz, Real.log_div (zero_lt_one.trans hz).ne' hn₀.ne']
        exact ⟨mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg) (sub_nonneg.mpr (Real.log_le_log hn₀ hnz)), le_rfl⟩
      · simp [hnz, min_eq_left (le_of_not_ge hnz)]
    · rw [ite_eq_right hnp]
      have haux : 0 ≤ (if (n : ℝ) ≤ z then Λ n * Real.log (z / n) else 0) := by
        by_cases hn : n = 0
        · simp [hn]
        by_cases hnz : (n : ℝ) ≤ z
        · have hn₀ : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
          rw [ite_eq_left hnz]
          exact mul_nonneg (ArithmeticFunction.vonMangoldt_nonneg)
            (Real.log_nonneg ((one_le_div hn₀).mpr hnz))
        · rw [ite_eq_right hnz]
      by_cases hpp : IsPrimePow n
      · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
        have hL : L (p ^ k) = Real.log (min z (p : ℝ)) := graham_log_cutoff_prime_pow hp hk hz.le
        have hmin : 1 ≤ min z (p : ℝ) := le_min hz.le (by exact_mod_cast hp.pos)
        have hΛ : 0 ≤ Λ (p ^ k) := ArithmeticFunction.vonMangoldt_nonneg
        rw [hL]
        refine ⟨mul_nonneg hΛ (sub_nonneg.mpr (Real.log_le_log (by linarith) (min_le_left _ _))), ?_⟩
        exact (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg hmin)) hΛ).trans
          (by rw [mul_comm]; exact le_add_of_nonneg_left haux)
      · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
  have hd : ψm * Real.log z - U = ∑ n ∈ S, Λ n * (Real.log z - L n) := by
    dsimp only [U]
    rw [hψm, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  have hd₀ : 0 ≤ ψm * Real.log z - U := by rw [hd]; exact sum_nonneg fun n _ ↦ (hpoint n).1
  have hgap : ψm * Real.log z - U ≤ (Real.log 4 + 4) * m + 2 * D * (m : ℝ) := by
    rw [hd]
    refine (sum_le_sum fun n _ ↦ (hpoint n).2).trans ?_
    rw [sum_add_distrib]
    apply add_le_add
    · rw [← sum_filter]
      have hsubset : S.filter (fun n : ℕ ↦ (n : ℝ) ≤ z) ⊆ Ioc 0 ⌊z⌋₊ := by
        intro n hn
        obtain ⟨hI, hN⟩ := mem_filter.mp hn
        exact mem_Ioc.mpr ⟨by have := (mem_Icc.mp hI).1; omega, Nat.le_floor hN⟩
      have hs := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ ↦ Λ n * Real.log (z / n))
        hsubset (fun n hn _ ↦
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (Real.log_nonneg ((one_le_div (by exact_mod_cast (mem_Ioc.mp hn).1)).mpr
            ((Nat.le_floor_iff' (mem_Ioc.mp hn).1.ne').mp (mem_Ioc.mp hn).2))))
      exact hs.trans ((graham_mangoldt_log_weight_le hz.le).trans
        (mul_le_mul_of_nonneg_left hzm (by positivity)))
    · have heq (n : ℕ) : (if n.Prime then 0 else Real.log z * Λ n) =
          if ¬ n.Prime then Real.log z * Λ n else 0 := by
        by_cases h : n.Prime <;> simp [h]
      simp_rw [heq]
      rw [← sum_filter, ← mul_sum]
      have hsubset : S.filter (fun n ↦ ¬ n.Prime) ⊆
          (Ioc 0 ⌊(m : ℝ)⌋₊).filter (fun n ↦ ¬ n.Prime) := by
        intro n hn
        obtain ⟨hI, hN⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := (mem_Icc.mp hI).1; omega,
          by simpa using (mem_Icc.mp hI).2⟩, hN⟩
      have hh := sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg (n := n))
      rw [← Chebyshev.psi_sub_theta_eq_sum_not_prime] at hh
      have hB' : Chebyshev.psi m - Chebyshev.theta m ≤ D * Real.sqrt (m : ℝ) :=
        (hB _).trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [le_abs_self B]) (Real.sqrt_nonneg _))
      have hlog : Real.log z ≤ 2 * Real.sqrt (m : ℝ) := by
        refine (Real.log_le_log (zero_lt_one.trans hz) hzm).trans ?_
        rw [Real.sqrt_eq_rpow]
        simpa [div_eq_mul_inv, mul_comm] using
          (Real.log_le_rpow_div (ε := 1 / 2) (x := (m : ℝ)) hm₀.le (by norm_num))
      have hh' := mul_le_mul hlog (hh.trans hB') (sum_nonneg fun n _ ↦ ArithmeticFunction.vonMangoldt_nonneg (n := n))
        (by positivity)
      rw [show (2 * Real.sqrt (m : ℝ)) * (D * Real.sqrt (m : ℝ)) =
        2 * D * Real.sqrt (m : ℝ) ^ 2 by ring, Real.sq_sqrt hm₀.le] at hh'
      exact hh'
  have h₁ : |U - ψm * Real.log z| ≤ (Real.log 4 + 4) * m + 2 * D * (m : ℝ) := by
    rw [abs_sub_comm, abs_of_nonneg hd₀]
    exact hgap
  have h₂ : |ψm * Real.log z - (m : ℝ) * Real.log z| ≤ C * (m : ℝ) := by
    rw [← sub_mul, abs_mul, abs_of_nonneg (Real.log_nonneg hz.le)]
    exact hpsi m hm₂ z hz.le hzm
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end LeanLab.LPZ2007.SplitDensity837
