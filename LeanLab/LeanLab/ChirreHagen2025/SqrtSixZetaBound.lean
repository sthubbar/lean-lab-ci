import LeanLab.ChirreHagen2025.Decomp358d
import LeanLab.ChirreHagen2025.VerticalZetaBound
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
Chirre and Hagen, arXiv 2512.23534 page 4 after equation 2.5.
The real-axis value at the printed point is checked by a rational head
through 512 and an integral bound on the remaining Dirichlet series.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.SqrtSixZetaBound

open ArithmeticFunction Finset MeasureTheory Set
open LeanLab.ChirreHagen2025.Decomp358d.Cert (Aseq D D_pos Aseq_succ cval cval_sound log_bounds)

/-- Rational Taylor majorant on the unit interval. -/
private def expUpper (u : ℚ) : ℚ :=
  (∑ j ∈ range 5, u ^ j / j.factorial) + u ^ 5 / 100

/-- Rational upper summand through the cutoff 512. -/
private def headUpper (n : ℕ) : ℚ :=
  if n < 2 then 0
  else (cval n (Aseq n) : ℚ) / D * expUpper (1263 / 25000 * (Aseq n : ℚ) / D) / (n : ℚ) ^ 2

/-- Page 4 after equation 2.5, rational exponential majorant for the finite head. -/
private theorem exp_le_expUpper (u : ℚ) (h0 : 0 ≤ (u : ℝ)) (h1 : (u : ℝ) ≤ 1) :
    Real.exp u ≤ (expUpper u : ℝ) := by
  have h := Real.exp_bound' h0 h1 (n := 5) (by decide)
  rw [expUpper, Rat.cast_add, Rat.cast_sum]
  push_cast
  convert h using 1
  norm_num [Nat.factorial, mul_div_assoc]
  ring

/-- Page 4 after equation 2.5, bound for one head term of the Dirichlet series. -/
private theorem head_term_le (σ : ℝ) (hσ : (2.94948 : ℝ) ≤ σ)
    (n : ℕ) (hn : n < 513) :
    vonMangoldt n / (n : ℝ) ^ σ ≤ (headUpper n : ℝ) := by
  by_cases hsmall : n < 2
  · interval_cases n <;> simp [headUpper]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : 0 < (n : ℝ) := by linarith
    let u : ℚ := 1263 / 25000 * (Aseq n : ℚ) / D
    have hu : (u : ℝ) = 0.05052 * (Aseq n : ℝ) / D := by
      norm_num [u, Rat.cast_mul, Rat.cast_div]
    have hmon : Monotone Aseq := by
      apply monotone_nat_of_le_succ
      intro m
      by_cases hm : 1 ≤ m
      · rw [Aseq_succ m hm]
        omega
      · have hm0 : m = 0 := by omega
        simp [hm0, Aseq]
    have hA : 1263 * Aseq 512 ≤ 25000 * D := by decide +kernel
    have hu1 : (u : ℝ) ≤ 1 := by
      have ha : (Aseq n : ℝ) ≤ Aseq 512 := by exact_mod_cast hmon (by omega : n ≤ 512)
      have hb : (1263 : ℝ) * (Aseq 512 : ℝ) ≤ 25000 * (D : ℝ) := by exact_mod_cast hA
      rw [hu, div_le_iff₀ D_pos]
      linarith
    have hu0 : 0 ≤ (u : ℝ) := by rw [hu]; positivity
    have he : (n : ℝ) ^ (3 - σ) ≤ (expUpper u : ℝ) := by
      calc
        (n : ℝ) ^ (3 - σ) ≤ (n : ℝ) ^ (0.05052 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = Real.exp (Real.log n * 0.05052) := Real.rpow_def_of_pos hn0 _
        _ ≤ Real.exp u := by
          apply Real.exp_le_exp.mpr
          rw [hu]
          have heq : (0.05052 : ℝ) * (Aseq n : ℝ) / D =
              ((Aseq n : ℝ) / D) * 0.05052 := by ring
          rw [heq]
          exact mul_le_mul_of_nonneg_right (log_bounds n (by omega)).2 (by norm_num)
        _ ≤ _ := exp_le_expUpper u hu0 hu1
    have hrewrite :
        vonMangoldt n / (n : ℝ) ^ σ =
          (vonMangoldt n / (n : ℝ)) * ((n : ℝ) ^ (3 - σ) / (n : ℝ) ^ 2) := by
      rw [Real.rpow_sub hn0, show (n : ℝ) ^ (3 : ℝ) = (n : ℝ) ^ (3 : ℕ) by norm_num]
      field_simp [(Real.rpow_pos_of_pos hn0 σ).ne', hn0.ne']
    rw [hrewrite, headUpper, ite_eq_right hsmall]
    push_cast
    change _ ≤ (cval n (Aseq n) : ℝ) / D * (expUpper u : ℝ) / (n : ℝ) ^ 2
    rw [mul_div_assoc]
    refine mul_le_mul (cval_sound n (Aseq n) (by omega) (log_bounds n (by omega)).2)
      (div_le_div_of_nonneg_right he (by positivity)) (by positivity) (by positivity)

/-- Page 4 after equation 2.5, the finite head checked by rational arithmetic. -/
private theorem head_sum_le (σ : ℝ) (hσ : (2.94948 : ℝ) ≤ σ) :
    (∑ n ∈ range 513, vonMangoldt n / (n : ℝ) ^ σ) ≤ 0.173825 := by
  have hcert : (∑ n ∈ range 513, headUpper n) ≤ (173825 / 10 ^ 6 : ℚ) := by
    decide +kernel
  have hnum : (∑ n ∈ range 513, (headUpper n : ℝ)) ≤ 0.173825 := by
    have hcast : ((∑ n ∈ range 513, headUpper n : ℚ) : ℝ) ≤
        ((173825 / 10 ^ 6 : ℚ) : ℝ) := Rat.cast_le.mpr hcert
    norm_num [Rat.cast_sum] at hcast ⊢
    exact hcast
  exact (sum_le_sum fun n hn => head_term_le σ hσ n (mem_range.mp hn)).trans hnum

/-- Page 4 after equation 2.5, the remainder of the absolutely convergent series.
The integral test bounds the tail by 54 over 11 times 65536. -/
private theorem tail_sum_le (σ : ℝ) (hσ : (2.94948 : ℝ) ≤ σ)
    (hsum : Summable (fun n : ℕ => vonMangoldt n / (n : ℝ) ^ σ)) :
    (∑' k : ℕ, vonMangoldt (k + 513) / ((k + 513 : ℕ) : ℝ) ^ σ) ≤ 0.000075 := by
  let f : ℝ → ℝ := fun x => 9 * x ^ (-(17 / 6) : ℝ)
  have ha : AntitoneOn f (Ici (512 : ℝ)) := by
    intro a ha b _ hab
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by norm_num) ha) hab (by norm_num)) (by norm_num)
  have hi : IntegrableOn f (Ioi (512 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (a := -(17 / 6 : ℝ)) (by norm_num) (by norm_num)).const_mul 9
  have hnon : ∀ x ∈ Ioi (512 : ℝ), 0 ≤ f x := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt ((by norm_num : (0 : ℝ) < 512).trans hx)
    dsimp [f]
    positivity
  have hh (k : ℕ) :
      vonMangoldt (k + 513) / ((k + 513 : ℕ) : ℝ) ^ σ ≤ f ((k + 512 + 1 : ℕ) : ℝ) := by
    rw [show k + 512 + 1 = k + 513 by omega]
    set n := k + 513
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hn0 : 0 < (n : ℝ) := by linarith
    have hlog := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1 / 9 by norm_num)
    calc
      vonMangoldt n / (n : ℝ) ^ σ ≤
          ((n : ℝ) ^ (1 / 9 : ℝ) / (1 / 9 : ℝ)) / (n : ℝ) ^ σ :=
        div_le_div_of_nonneg_right (vonMangoldt_le_log.trans hlog) (by positivity)
      _ = 9 * (n : ℝ) ^ (1 / 9 - σ) := by rw [Real.rpow_sub hn0]; ring
      _ ≤ f n := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by norm_num)
  have hf : Summable (fun k : ℕ => f ((k + 512 + 1 : ℕ) : ℝ)) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff 513).2 (ha.summable_of_integrableOn_Ioi hi hnon)
  have hu : (512 : ℝ) ^ (-(11 / 6) : ℝ) ≤ (1 / 65536 : ℝ) := by
    calc
      _ ≤ (512 : ℝ) ^ (-(16 / 9) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (1 / 65536 : ℝ) := by
        rw [show (512 : ℝ) = 2 ^ (9 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num)]
        norm_num
  have hI : (∫ x in Ioi (512 : ℝ), f x) ≤ 0.000075 := by
    rw [show f = fun x : ℝ => 9 * x ^ (-(17 / 6) : ℝ) from rfl,
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
    have he : -(17 / 6 : ℝ) + 1 = -(11 / 6) := by norm_num
    rw [he]
    linarith
  have hsum' := (summable_nat_add_iff 513).2 hsum
  exact ((hsum'.tsum_le_tsum hh hf).trans (ha.tsum_comp_add_le_integral 512 hi hnon)).trans hI

/-- Page 4 after equation 2.5, the numerical real-axis bound at the printed point. -/
theorem zeta_logDeriv_sqrt_six_real_le :
    ‖deriv riemannZeta ((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ) /
      riemannZeta ((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ)‖ ≤ 0.1739 := by
  let σ : ℝ := Real.sqrt 6 + 1 / 2
  have hsqrt : (2.44948 : ℝ) ≤ Real.sqrt 6 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hσ : (2.94948 : ℝ) ≤ σ := by dsimp [σ]; linarith
  have hx : 1 < (σ : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  let v : ℕ → ℝ := fun n => vonMangoldt n / (n : ℝ) ^ σ
  have hv (n : ℕ) : ‖LSeries.term (fun m => (vonMangoldt m : ℂ)) (σ : ℂ) n‖ = v n := by
    rw [LSeries.norm_term_eq, Complex.ofReal_re, Complex.norm_of_nonneg vonMangoldt_nonneg]
    split_ifs with hz
    · subst n
      simp [v]
    · rfl
  have hsum := (LSeriesSummable_vonMangoldt hx).norm
  have hvsum : Summable v := by simpa only [hv] using hsum
  change ‖deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)‖ ≤ _
  rw [← norm_neg (deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)), ← neg_div,
    ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hx]
  apply (norm_tsum_le_tsum_norm hsum).trans
  simp only [hv, ← hvsum.sum_add_tsum_nat_add 513]
  exact (add_le_add (head_sum_le σ hσ) (tail_sum_le σ hσ hvsum)).trans (by norm_num)

/-- The inherited real part in DecompJ966 is below the half-plane used by the
Dirichlet-series argument on page 4. This records the transcription discrepancy. -/
theorem inherited_real_part_below_one :
    1 / Real.sqrt 6 + 1 / 2 < (1 : ℝ) := by
  have h : (2 : ℝ) < Real.sqrt 6 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h' : 1 / Real.sqrt 6 < 1 / (2 : ℝ) := one_div_lt_one_div_of_lt (by norm_num) h
  linarith

/-- Page 4 after equation 2.5, the bound on the vertical line with the printed real part. -/
theorem zeta_logDeriv_re_sqrt_six_le (t : ℝ) :
    (deriv riemannZeta (((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ) + t * Complex.I) /
      riemannZeta (((Real.sqrt 6 + 1 / 2 : ℝ) : ℂ) + t * Complex.I)).re ≤ 0.1739 :=
  VerticalZetaBound.zeta_logDeriv_re_sqrt_six_le t zeta_logDeriv_sqrt_six_real_le

#print axioms expUpper
#print axioms headUpper
#print axioms exp_le_expUpper
#print axioms head_term_le
#print axioms head_sum_le
#print axioms tail_sum_le

end LeanLab.ChirreHagen2025.SqrtSixZetaBound
