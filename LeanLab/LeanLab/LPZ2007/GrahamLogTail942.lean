import LeanLab.LPZ2007.GrahamLogEndpoint942

/-!
Reduction of the large-product Graham estimate to the two tails.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007.SplitDensity837

open Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-- The complementary logarithmic Möbius sum in Graham page 90
display 19. -/
noncomputable def grahamLogTail (z : ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d ↦ z < ((n / d : ℕ) : ℝ)),
    (μ (n / d) : ℝ) * Real.log ((n / d : ℕ) / z)

/-- Removing the two full-cutoff correlations leaves exactly the
product of the complementary logarithmic tails. This is Graham page
90 display 19 in terms of the two correlations with von Mangoldt. -/
theorem graham_log_bilinear_tail_identity (m : ℕ) {z₁ z₂ : ℝ} (h₁ : 0 < z₁) (h₂ : 0 < z₂) :
    let L (z : ℝ) (n : ℕ) :=
      ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)
    (∑ n ∈ Icc 2 m, L z₁ n * L z₂ n) =
      (∑ n ∈ Icc 2 m, L z₁ n * Λ n) + (∑ n ∈ Icc 2 m, L z₂ n * Λ n) -
        (∑ n ∈ Icc 2 m, Λ n ^ 2) + ∑ n ∈ Icc 2 m, grahamLogTail z₁ n * grahamLogTail z₂ n := by
  dsimp only
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  have hL (z : ℝ) (hz : 0 < z) :
      (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)) =
        Λ n + grahamLogTail z n := graham_log_cutoff_complement (mem_Icc.mp hn).1 hz
  rw [hL z₁ h₁, hL z₂ h₂]
  ring

/-- CONDITIONAL on the linear error for the complementary pair in
Graham page 91 display 20. Its main term is m times log of m over the
larger cutoff. This gives the full logarithmic correlation estimate. -/
theorem graham_large_product_from_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, ∀ z₁ z₂ B : ℝ, 1 < z₁ → z₁ ≤ z₂ → z₂ ≤ m →
      |(∑ n ∈ Icc 2 m, grahamLogTail z₁ n * grahamLogTail z₂ n) -
        (m : ℝ) * Real.log ((m : ℝ) / z₂)| ≤ B * (m : ℝ) →
      |(∑ n ∈ Icc 2 m,
        (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₁), (μ d : ℝ) * Real.log (z₁ / d)) *
        (∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z₂), (μ d : ℝ) * Real.log (z₂ / d))) -
        (m : ℝ) * Real.log z₁| ≤ (C + B) * (m : ℝ) := by
  obtain ⟨C, hC, hE⟩ := graham_log_bilinear_upper_endpoint
  refine ⟨3 * C, by positivity, ?_⟩
  intro m z₁ z₂ B h₁ h₁₂ h₂m htail
  let S := Icc 2 m
  let L (z : ℝ) (n : ℕ) :=
    ∑ d ∈ n.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ z), (μ d : ℝ) * Real.log (z / d)
  let F (z : ℝ) := ∑ n ∈ S, L z n * Λ n
  let T := ∑ n ∈ S, grahamLogTail z₁ n * grahamLogTail z₂ n
  have h₂ := h₁.trans_le h₁₂
  have hm := h₂.trans_le h₂m
  have hm₀ : (0 : ℝ) < m := zero_lt_one.trans hm
  have hfull (n : ℕ) (hn : n ∈ S) : L m n = Λ n := by
    have h := graham_log_cutoff_complement (mem_Icc.mp hn).1 hm₀
    have he : n.divisors.filter (fun d ↦ (m : ℝ) < (↑(n / d : ℕ) : ℝ)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      exact not_lt_of_ge (by exact_mod_cast (Nat.div_le_self n d).trans (mem_Icc.mp hn).2)
        (mem_filter.mp hd).2
    rw [he, sum_empty, add_zero] at h
    exact h
  have hf (z : ℝ) (hz : 1 < z) (hzm : z ≤ m) : |F z - (m : ℝ) * Real.log z| ≤ C * (m : ℝ) := by
    have he := hE m z hz hzm
    change |(∑ n ∈ S, L z n * (∑ d ∈ n.divisors.filter (· ≤ m),
      (μ d : ℝ) * Real.log ((m : ℝ) / d))) - (m : ℝ) * Real.log z| ≤ _ at he
    have hsum : (∑ n ∈ S, L z n * (∑ d ∈ n.divisors.filter (· ≤ m),
        (μ d : ℝ) * Real.log ((m : ℝ) / d))) = F z := by
      apply sum_congr rfl
      intro n hn
      rw [← hfull n hn]
      dsimp only [L]
      simp_rw [Nat.cast_le]
    rwa [hsum] at he
  have hFm : (∑ n ∈ S, Λ n ^ 2) = F m := by
    apply sum_congr rfl
    intro n hn
    rw [hfull n hn, pow_two]
  have hid : (∑ n ∈ S, L z₁ n * L z₂ n) = F z₁ + F z₂ - F m + T := by
    rw [← hFm]
    exact graham_log_bilinear_tail_identity m (zero_lt_one.trans h₁) (zero_lt_one.trans h₂)
  change |(∑ n ∈ S, L z₁ n * L z₂ n) - (m : ℝ) * Real.log z₁| ≤ _
  rw [hid]
  have hlog : Real.log ((m : ℝ) / z₂) = Real.log m - Real.log z₂ :=
    Real.log_div hm₀.ne' (zero_lt_one.trans h₂).ne'
  change |T - (m : ℝ) * Real.log ((m : ℝ) / z₂)| ≤ _ at htail
  have hAlg : F z₁ + F z₂ - F m + T - (m : ℝ) * Real.log z₁ =
      ((F z₁ - (m : ℝ) * Real.log z₁) + (F z₂ - (m : ℝ) * Real.log z₂)) -
      (F m - (m : ℝ) * Real.log m) + (T - (m : ℝ) * Real.log ((m : ℝ) / z₂)) := by
    rw [hlog]
    ring
  rw [hAlg]
  have h₁' := hf z₁ h₁ (h₁₂.trans h₂m)
  have h₂' := hf z₂ h₂ h₂m
  have hm' := hf m hm le_rfl
  calc
    _ ≤ |F z₁ - (m : ℝ) * Real.log z₁| + |F z₂ - (m : ℝ) * Real.log z₂| +
        |F m - (m : ℝ) * Real.log m| + |T - (m : ℝ) * Real.log ((m : ℝ) / z₂)| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ _ := by linarith

end LeanLab.LPZ2007.SplitDensity837
