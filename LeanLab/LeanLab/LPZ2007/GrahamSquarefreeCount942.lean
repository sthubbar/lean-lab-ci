import LeanLab.LiuWang2002.Decomp1543a

/-!
Squarefree counts in intervals with a coprimality restriction. This is
the finite counting step in de la Bretèche, Dress and Tenenbaum, display 2.1.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- The squarefree interval count restricted to integers coprime to c
expands into counts of multiples of least common multiples. -/
theorem graham_squarefree_coprime_interval (A B : ℕ) (hAB : A ≤ B) {c : ℕ} (hc : c ≠ 0) :
    (∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|) =
      ∑ d ∈ Icc 1 (Nat.sqrt B), ∑ e ∈ c.divisors,
        (μ d : ℝ) * (μ e : ℝ) *
          (((B / (d ^ 2).lcm e : ℕ) : ℝ) - ((A / (d ^ 2).lcm e : ℕ) : ℝ)) := by
  classical
  have hsf (n : ℕ) (hn : n ∈ Ioc A B) :
      |(μ n : ℝ)| = ∑ d ∈ Icc 1 (Nat.sqrt B), if d ^ 2 ∣ n then (μ d : ℝ) else 0 := by
    have hn0 : 0 < n := (Nat.zero_le A).trans_lt (mem_Ioc.mp hn).1
    have hs : n.divisors.filter (fun d ↦ d ^ 2 ∣ n) =
        (Icc 1 (Nat.sqrt B)).filter (fun d ↦ d ^ 2 ∣ n) := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdiv, _⟩, hs⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdiv hn0,
          Nat.le_sqrt'.mpr ((Nat.le_of_dvd hn0 hs).trans (mem_Ioc.mp hn).2)⟩, hs⟩
      · rintro ⟨_, hs⟩
        exact ⟨⟨by exact (show d ∣ d ^ 2 by simp [pow_two]).trans hs, hn0.ne'⟩, hs⟩
    have h := LeanLab.LiuWang2002.U1543.task181_squarefree_indicator n hn0
    rw [hs, sum_filter] at h
    exact_mod_cast h
  have hmask (n : ℕ) :
      (∑ e ∈ c.divisors, if e ∣ n then (μ e : ℝ) else 0) =
        if n.Coprime c then 1 else 0 := by
    have hg : c.divisors.filter (· ∣ n) = (n.gcd c).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun h ↦ ⟨⟨h.2, h.1.1⟩, Nat.gcd_ne_zero_right hc⟩,
        fun h ↦ ⟨⟨h.1.2, hc⟩, h.1.1⟩⟩
    rw [← sum_filter, hg]
    have h := congrArg (fun f : ArithmeticFunction ℝ ↦ f (n.gcd c))
      (coe_moebius_mul_coe_zeta (R := ℝ))
    simp only [coe_mul_zeta_apply, intCoe_apply, one_apply, Nat.Coprime] at h ⊢
    exact h
  calc
    _ = ∑ n ∈ Ioc A B, ∑ d ∈ Icc 1 (Nat.sqrt B), ∑ e ∈ c.divisors,
        if (d ^ 2).lcm e ∣ n then (μ d : ℝ) * (μ e : ℝ) else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro n hn
      have hite : (if n.Coprime c then |(μ n : ℝ)| else 0) =
          |(μ n : ℝ)| * (if n.Coprime c then (1 : ℝ) else 0) := by
        split_ifs <;> simp
      rw [hite, ← hmask, hsf n hn, sum_mul]
      apply sum_congr rfl
      intro d _
      rw [mul_sum]
      apply sum_congr rfl
      intro e _
      by_cases hd : d ^ 2 ∣ n <;> by_cases he : e ∣ n <;> simp [Nat.lcm_dvd_iff, hd, he]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      rw [← sum_filter, sum_const, nsmul_eq_mul,
        LeanLab.LiuWang2002.U1543.task181_count_multiples A B ((d ^ 2).lcm e) hAB]
      ring

/-- Rounding the squarefree coprime interval count costs at most the number
of possible square divisors times the number of divisors of c. This is the
floor part of the error in display 2.1. -/
theorem graham_squarefree_coprime_floor_error (A B : ℕ) (hAB : A ≤ B) {c : ℕ} (hc : c ≠ 0) :
    |(∑ n ∈ (Ioc A B).filter (·.Coprime c), |(μ n : ℝ)|) -
      ((B : ℝ) - A) *
        (∑ d ∈ Icc 1 (Nat.sqrt B), ∑ e ∈ c.divisors,
          (μ d : ℝ) * (μ e : ℝ) / ((d ^ 2).lcm e : ℝ))| ≤
        (Nat.sqrt B : ℝ) * c.divisors.card := by
  rw [graham_squarefree_coprime_interval A B hAB hc]
  simp only [mul_sum]
  rw [← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _d ∈ Icc 1 (Nat.sqrt B), ∑ _e ∈ c.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ ↦ ?_)
      let k := (d ^ 2).lcm e
      have hquot (n : ℕ) :
          0 ≤ (n : ℝ) / k - ((n / k : ℕ) : ℝ) ∧
          (n : ℝ) / k - ((n / k : ℕ) : ℝ) < 1 := by
        refine ⟨sub_nonneg.mpr Nat.cast_div_le, ?_⟩
        simpa only [Nat.floor_div_eq_div, sub_lt_iff_lt_add, add_comm] using
          Nat.lt_floor_add_one ((n : ℝ) / k)
      have hdiff :
          |((B / k : ℕ) : ℝ) - ((A / k : ℕ) : ℝ) - (((B : ℝ) - A) / k)| ≤ 1 := by
        have h₁ := hquot A
        have h₂ := hquot B
        rw [abs_le, sub_div]
        constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      have hμ (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n := n))
      change |(μ d : ℝ) * (μ e : ℝ) * (((B / k : ℕ) : ℝ) - ((A / k : ℕ) : ℝ)) -
          ((B : ℝ) - A) * ((μ d : ℝ) * (μ e : ℝ) / k)| ≤ 1
      rw [show (μ d : ℝ) * (μ e : ℝ) * (((B / k : ℕ) : ℝ) - ((A / k : ℕ) : ℝ)) -
          ((B : ℝ) - A) * ((μ d : ℝ) * (μ e : ℝ) / k) =
          ((μ d : ℝ) * (μ e : ℝ)) *
            (((B / k : ℕ) : ℝ) - ((A / k : ℕ) : ℝ) - (((B : ℝ) - A) / k)) by ring,
        abs_mul, abs_mul]
      have hpair : |(μ d : ℝ)| * |(μ e : ℝ)| ≤ 1 := by
        simpa using mul_le_mul (hμ d) (hμ e) (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
      simpa using mul_le_mul hpair hdiff (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    _ = _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]

end LeanLab.LPZ2007.SplitDensity837
