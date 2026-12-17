import LeanLab.LanguascoPintzZaccagnini2007.Decomp481a
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SumIntegralComparisons

/-!
Pintz 2018 page 12, Lemma 4.9 and display 4.8.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory intervalIntegral

/-- At the endpoint `m = 2 * Y`, the sum in display 4.8 is empty. The Gamma term is
unbounded as the first exponent approaches zero through positive real numbers. -/
theorem pintz_lemma49_no_uniform_error856 (Y : ℕ) (hY : 1 ≤ Y) (B : ℝ) (hB : 0 ≤ B) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      B * (Y : ℝ) < ‖(∑ k ∈ Ioc Y (2 * Y - Y), (k : ℂ) ^ ((σ : ℂ) - 1) *
        (((2 * Y : ℕ) : ℂ) - k) ^ ((1 : ℂ) - 1)) - gammaPair481 (σ : ℂ) 1 (2 * Y)‖ := by
  let σ : ℝ := (B * (Y : ℝ) + 1)⁻¹
  have hBY : 0 ≤ B * (Y : ℝ) := by positivity
  have hpos : 0 < σ := by dsimp [σ]; positivity
  have hle : σ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨σ, hpos, hle, ?_⟩
  have hne : (σ : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hΓ : Complex.Gamma (σ : ℂ) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simpa)
  have he :
      Complex.Gamma (σ : ℂ) * Complex.Gamma 1 / Complex.Gamma ((σ : ℂ) + 1) =
        ((σ⁻¹ : ℝ) : ℂ) := by
    rw [Complex.Gamma_one, mul_one, Complex.Gamma_add_one _ hne]
    calc
      _ = (σ : ℂ)⁻¹ := by
        apply (div_eq_iff (mul_ne_zero hne hΓ)).2
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      _ = _ := (Complex.ofReal_inv σ).symm
  have hN : 1 ≤ 2 * Y := by omega
  have hp : 1 ≤ ((2 * Y : ℕ) : ℝ) ^ σ :=
    Real.one_le_rpow (by exact_mod_cast hN) hpos.le
  rw [show 2 * Y - Y = Y by omega, Ioc_self, sum_empty, zero_sub, norm_neg,
    gammaPair481, he, add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hpos), Complex.norm_natCast_cpow_of_pos (by omega), Complex.ofReal_re]
  have hσinv : σ⁻¹ = B * (Y : ℝ) + 1 := inv_inv (B * (Y : ℝ) + 1)
  rw [hσinv]
  nlinarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ B * (Y : ℝ) + 1 by linarith)]

/-- The real pole specialization of display 4.8. With the first exponent in the
half strip and the second exponent one, the omitted endpoint terms and the
integer sum comparison cost at most five times the cutoff. -/
theorem pintz_lemma49_real_pole_strip856 (Y m : ℕ) (hY : 1 ≤ Y) (hm : 2 * Y ≤ m)
    (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ₁ : σ ≤ 1) :
    0 ≤ (m : ℝ) ^ σ / σ -
        ∑ k ∈ Finset.Ioc Y (m - Y), (k : ℝ) ^ (σ - 1) ∧
      (m : ℝ) ^ σ / σ - ∑ k ∈ Finset.Ioc Y (m - Y), (k : ℝ) ^ (σ - 1) ≤ 5 * Y := by
  let f (x : ℝ) := x ^ (σ - 1)
  let a := Y + 1
  let b := m - Y + 1
  let d := m - Y
  have hσ₀ : 0 < σ := by linarith
  have hYd : Y ≤ d := by dsimp [d]; omega
  have hab : a ≤ b := by dsimp [a, b, d] at *; omega
  have hbm : b ≤ m := by dsimp [b]; omega
  have hcasta : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by dsimp [a]; omega)
  have hanti {u v : ℝ} (hu : 0 < u) : AntitoneOn f (Set.Icc u v) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (hu.trans_le hx.1) hxy (by linarith)
  have hI : Finset.Ioc Y (m - Y) = Finset.Ico a b := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_Ico, a, b]
    omega
  have hsum : (∑ i ∈ Finset.Ico Y d, f ↑(i + 1)) = ∑ k ∈ Finset.Ioc Y (m - Y), f k := by
    rw [hI]
    simpa only [a, b, d, Nat.add_comm 1] using (Finset.sum_Ico_add (fun k : ℕ => f k) Y d 1)
  have hint (x y : ℝ) :
      (∫ t in x..y, f t) = (y ^ σ - x ^ σ) / σ := by
    unfold f
    rw [integral_rpow (Or.inl (by linarith : -1 < σ - 1)), sub_add_cancel]
  have hlo := AntitoneOn.integral_le_sum_Ico (f := f) hab (hanti (by linarith : (0 : ℝ) < a))
  rw [← hI, hint] at hlo
  have hYpos : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hup := AntitoneOn.sum_le_integral_Ico (f := f) hYd (hanti hYpos)
  rw [hsum, hint] at hup
  have hbR : (b : ℝ) ≤ m := by exact_mod_cast hbm
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by dsimp [b]; omega)
  have htail : ((m : ℝ) ^ σ - (b : ℝ) ^ σ) / σ ≤ (m : ℝ) - b := by
    rw [← hint]
    have hf : ContinuousOn f (Set.Icc (b : ℝ) m) := by
      intro x hx
      have hxpos : 0 < x := zero_lt_one.trans_le (hb1.trans hx.1)
      exact (Real.continuousAt_rpow_const x (σ - 1) (Or.inl hxpos.ne')).continuousWithinAt
    have hi := hf.intervalIntegrable_of_Icc (μ := volume) hbR
    have h := integral_mono_on hbR hi (intervalIntegrable_const (c := (1 : ℝ))) (fun x hx => by
      exact Real.rpow_le_one_of_one_le_of_nonpos (hb1.trans hx.1) (by linarith : σ - 1 ≤ 0))
    simpa using h
  have haσ : (a : ℝ) ^ σ / σ ≤ 2 * a := by
    apply (div_le_iff₀ hσ₀).2
    calc
      _ ≤ (a : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hcasta hσ₁
      _ = (a : ℝ) := Real.rpow_one _
      _ ≤ 2 * (a : ℝ) * σ := by
        have hfac : 0 ≤ 2 * σ - 1 := by linarith
        nlinarith only [mul_nonneg (Nat.cast_nonneg a) hfac]
  have htailY : (m : ℝ) - b ≤ Y := by
    have : m ≤ Y + b := by dsimp [b]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast this)
  have haY : (a : ℝ) ≤ 2 * Y := by
    exact_mod_cast (show a ≤ 2 * Y by dsimp [a]; omega)
  have hdY : (d : ℝ) ≤ m := by exact_mod_cast (show d ≤ m by dsimp [d]; omega)
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hmono : (d : ℝ) ^ σ ≤ (m : ℝ) ^ σ := Real.rpow_le_rpow hd0 hdY hσ₀.le
  change 0 ≤ (m : ℝ) ^ σ / σ - ∑ k ∈ Finset.Ioc Y (m - Y), f k ∧
      (m : ℝ) ^ σ / σ - ∑ k ∈ Finset.Ioc Y (m - Y), f k ≤ 5 * Y
  constructor
  · have hmax : ((d : ℝ) ^ σ - (Y : ℝ) ^ σ) / σ ≤ (m : ℝ) ^ σ / σ :=
      div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (Nat.cast_nonneg Y) σ]) hσ₀.le
    linarith [hup.trans hmax]
  · have heq : (m : ℝ) ^ σ / σ - ((b : ℝ) ^ σ - (a : ℝ) ^ σ) / σ =
        ((m : ℝ) ^ σ - (b : ℝ) ^ σ) / σ + (a : ℝ) ^ σ / σ := by ring
    linarith

/-- The complete convolution integral of two powers is the Gamma term in the explicit formula. -/
theorem pintz_gamma_pair_integral856 (s w : ℂ) (hs : 0 < s.re) (hw : 0 < w.re)
    (m : ℕ) (hm : 0 < m) :
    (∫ x in (0 : ℝ)..(m : ℝ), (x : ℂ) ^ (s - 1) * ((m : ℂ) - x) ^ (w - 1)) =
      gammaPair481 s w m := by
  have hreal : (0 : ℝ) < m := by exact_mod_cast hm
  simpa only [gammaPair481, Complex.ofReal_natCast, Complex.betaIntegral_eq_Gamma_mul_div s w hs hw,
    mul_comm] using Complex.betaIntegral_scaled s w hreal

end LeanLab.LPZ2007
