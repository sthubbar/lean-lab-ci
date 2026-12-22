import LeanLab.LanguascoPintzZaccagnini2007.HuxleyMellin901
import LeanLab.LanguascoPintzZaccagnini2007.JutilaMellin855
import Mathlib.NumberTheory.LSeries.Linearity

/-!
Huxley 1972 display 3.5. The right line inverse Mellin identity.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex Finset MeasureTheory
open scoped ArithmeticFunction.Moebius LSeries.notation

/-- Huxley 1972 page 166, display 3.5. Mellin inversion on the right line
recovers the smoothed series with truncated Möbius divisor coefficients. -/
theorem huxley_display35_901 (X : ℕ) (hX : 1 ≤ X) (Y : ℝ) (hY : 0 < Y) (ρ : ℂ)
    (hρ : 0 < ρ.re) :
    mellinInv 2 (fun w => riemannZeta (ρ + w) *
      (∑ m ∈ Finset.Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-(ρ + w))) * Gamma w) (1 / Y) =
      (Real.exp (-1 / Y) : ℂ) + ∑' n : ℕ,
        if X < n then (∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)) *
          (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0 := by
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X), (μ d : ℂ)
  let g (n : ℕ) : ℂ := if X < n then b n else 0
  let f : ℕ → ℂ := δ + g
  have hg_term (s : ℂ) (n : ℕ) :
      LSeries.term g s n = if X < n then b n * (n : ℂ) ^ (-s) else 0 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
    split_ifs with hb <;> simp [g, hb]
  have hb (n : ℕ) : ‖b n‖ ≤ n := huxley_mobius_coefficient_bound901 X n
  have hg (s : ℂ) (hs : 2 < s.re) : LSeriesSummable g s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    refine ⟨1, fun n _ => ?_⟩
    by_cases hn : X < n <;> norm_num [g, hn, hb n]
  have hδ (s : ℂ) : LSeriesSummable δ s := by
    refine summable_of_ne_finset_zero (s := {1}) ?_
    intro n hn
    simp [LSeries.term_delta, show n ≠ 1 by simpa using hn]
  have heq (s : ℂ) (hs : 2 < s.re) :
      LSeries f s = riemannZeta s * (∑ m ∈ Finset.Icc 1 X, (μ m : ℂ) * (m : ℂ) ^ (-s)) := by
    rw [LSeries_add (hδ s) (hg s hs)]
    simp only [LSeries_delta, Pi.one_apply]
    rw [huxley_display33_901 X hX s (by linarith)]
    exact congrArg (1 + ·) (tsum_congr (hg_term s))
  have hdelta :
      Summable (fun n : ℕ => LSeries.term δ ρ n * (Real.exp (-((n : ℝ) * (1 / Y))) : ℂ)) := by
    refine summable_of_ne_finset_zero (s := {1}) ?_
    intro n hn
    simp [LSeries.term_delta, show n ≠ 1 by simpa using hn]
  have hf : LSeriesSummable f (ρ + 2) :=
    (hδ _).add (hg _ (by norm_num [Complex.add_re]; linarith))
  have hys : 0 < 1 / Y := one_div_pos.mpr hY
  have hsmoothed : Summable (fun n : ℕ =>
      LSeries.term g ρ n * (Real.exp (-((n : ℝ) * (1 / Y))) : ℂ)) := by
    apply Summable.of_norm_bounded
      (by simpa only [pow_one, mul_comm (-(1 / Y)), mul_neg] using
        (Real.summable_pow_mul_exp_neg_nat_mul 1 hys))
    intro n
    rw [hg_term]
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hρ.le)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hpow).trans (hb n)) (Real.exp_nonneg _)
    · simpa only [zero_mul, norm_zero] using
        mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _)
  calc
    _ = mellinInv 2 (fun w => LSeries f (ρ + w) * Gamma w) (1 / Y) := by
      unfold mellinInv
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [Complex.ofReal_ofNat]
      rw [heq _ (by norm_num [Complex.add_re]; linarith)]
    _ = ∑' n : ℕ, LSeries.term f ρ n * (Real.exp (-((n : ℝ) * (1 / Y))) : ℂ) :=
      jutila_mellin_right_task855 f ρ hys hf
    _ = _ := by
      simp only [f, LSeries.term_add_apply, add_mul]
      rw [hdelta.tsum_add hsmoothed,
        tsum_eq_single 1 (fun n hn => by simp [LSeries.term_delta, hn])]
      congr 1
      · simp [LSeries.delta, div_eq_mul_inv]
      · apply tsum_congr
        intro n
        rw [hg_term]
        split_ifs with hn <;> simp [b, div_eq_mul_inv]

#print axioms huxley_display35_901

end LeanLab.LPZ2007
