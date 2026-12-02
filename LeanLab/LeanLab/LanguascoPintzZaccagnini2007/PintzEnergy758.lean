import LeanLab.LanguascoPintzZaccagnini2007.ElazThm10Bridge1762

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, pages 33 and 35.
Parseval on one zero mode and the mixed energy bound.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory

/-- Pintz page 33, display 10.10. A zero mode has squared integral at most the top
summation endpoint over any interval contained in a full period. -/
theorem pintz_zero_mode_energy758 {a b : ℕ} (ha : 1 ≤ a)
    (ρ : ℂ) (hρ : ρ.re ≤ 1) {s lo hi : ℝ} (hlo : s ≤ lo)
    (hab : lo ≤ hi) (hhi : hi ≤ s + 1) :
    (∫ η in lo..hi, ‖∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η)‖ ^ 2) ≤ b := by
  let coeff (n : ℕ) : ℂ := if a ≤ n then (n : ℂ) ^ (ρ - 1) else 0
  let mode (η : ℝ) : ℂ := ∑ n ∈ Icc 1 b, coeff n * phase131 ((n : ℝ) * η)
  have hmode (η : ℝ) :
      (∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η)) = mode η := by
    dsimp [mode]
    refine sum_subset_zero_on_sdiff (Icc_subset_Icc_left ha) ?_ ?_
    · intro n hn
      have h := mem_sdiff.mp hn
      have hna : ¬ a ≤ n := fun hn => h.2 (mem_Icc.mpr ⟨hn, (mem_Icc.mp h.1).2⟩)
      simp [coeff, hna]
    · intro n hn
      simp [coeff, (mem_Icc.mp hn).1]
  have hmodec : Continuous mode := expPoly_continuous1762 b coeff
  simp_rw [hmode]
  calc
    (∫ η in lo..hi, ‖mode η‖ ^ 2) ≤ ∫ η in s..s + 1, ‖mode η‖ ^ 2 :=
      intervalIntegral.integral_mono_interval hlo hab hhi
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hmodec.norm.pow 2).intervalIntegrable _ _)
    _ = ∑ n ∈ Icc 1 b, ‖coeff n‖ ^ 2 := parseval_icc1762 coeff b s
    _ ≤ ∑ _n ∈ Icc 1 b, (1 : ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      by_cases hna : a ≤ n
      · simp only [coeff, ite_eq_left hna, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hn₁),
          Complex.sub_re, Complex.one_re]
        have hn0 : 0 ≤ (n : ℝ) ^ (ρ.re - 1) := by positivity
        have hnp : (n : ℝ) ^ (ρ.re - 1) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn₁ (sub_nonpos.mpr hρ)
        exact le_trans (pow_le_pow_left₀ hn0 hnp 2) (by norm_num)
      · simp [coeff, hna]
    _ = b := by rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]; simp


/-- Pintz page 35, display 10.20. The integral of the absolute product of two
zero modes over one period is at most the top endpoint of the sums. -/
theorem pintz_zero_modes_mixed_energy758 {a b : ℕ} (ha : 1 ≤ a)
    (ρ σ : ℂ) (hρ : ρ.re ≤ 1) (hσ : σ.re ≤ 1) (s : ℝ) :
    (∫ η in s..s + 1,
      ‖(∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η)) *
        (∑ n ∈ Icc a b, (n : ℂ) ^ (σ - 1) * phase131 ((n : ℝ) * η))‖) ≤ b := by
  let mode (z : ℂ) (η : ℝ) := ∑ n ∈ Icc a b, (n : ℂ) ^ (z - 1) * phase131 ((n : ℝ) * η)
  have hcont (z : ℂ) : Continuous (mode z) := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (phase_continuous131.comp (continuous_const.mul continuous_id))
  have hi (z : ℂ) : IntervalIntegrable (fun η => ‖mode z η‖ ^ 2) volume s (s + 1) :=
    ((hcont z).norm.pow 2).intervalIntegrable _ _
  have hρ' := pintz_zero_mode_energy758 (b := b) ha ρ hρ (s := s) le_rfl (by linarith) le_rfl
  have hσ' := pintz_zero_mode_energy758 (b := b) ha σ hσ (s := s) le_rfl (by linarith) le_rfl
  change (∫ η in s..s + 1, ‖mode ρ η * mode σ η‖) ≤ b
  calc
    _ ≤ ∫ η in s..s + 1, (‖mode ρ η‖ ^ 2 + ‖mode σ η‖ ^ 2) / 2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        (((hcont ρ).mul (hcont σ)).norm.intervalIntegrable _ _)
        (((((hcont ρ).norm.pow 2).add ((hcont σ).norm.pow 2)).div_const 2).intervalIntegrable _ _)
      intro η _
      change ‖mode ρ η * mode σ η‖ ≤ (‖mode ρ η‖ ^ 2 + ‖mode σ η‖ ^ 2) / 2
      rw [norm_mul]
      nlinarith only [sq_nonneg (‖mode ρ η‖ - ‖mode σ η‖)]
    _ = ((∫ η in s..s + 1, ‖mode ρ η‖ ^ 2) + (∫ η in s..s + 1, ‖mode σ η‖ ^ 2)) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi ρ) (hi σ)]
    _ ≤ b := by
      change (∫ η in s..s + 1, ‖mode ρ η‖ ^ 2) ≤ b at hρ'
      change (∫ η in s..s + 1, ‖mode σ η‖ ^ 2) ≤ b at hσ'
      linarith only [hρ', hσ']

end LeanLab.LPZ2007
