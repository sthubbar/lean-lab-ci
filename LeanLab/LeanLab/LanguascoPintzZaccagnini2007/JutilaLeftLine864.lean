import LeanLab.BHP1997.Decomp530a

namespace LeanLab.LPZ2007

open MeasureTheory

noncomputable section

/-- The L-function factor on the shifted line in Jutila 1977 page 53.
The real part is between epsilon and three epsilon. Convexity leaves
a square root of the conductor and the original height.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_shifted_L_bound864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (σ t u T : ℝ),
      ε ≤ σ → σ ≤ 3 * ε → 1 ≤ T → |t| ≤ 2 * T →
      ‖χ.LFunction ((σ : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I)‖ ≤
        C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (|u| + 3) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hL⟩ := LeanLab.BHP1997.Decomp530a.convexity_from_edges (ε / 2) (by positivity)
  refine ⟨3 * C, by positivity, ?_⟩
  intro q _ χ σ t u T hσε hσ hT ht
  have hq : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hσ₀ : 0 ≤ σ := hε.le.trans hσε
  have hσ₁ : σ ≤ 1 / 2 := by linarith
  let z := (σ : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I
  have hz : z.re = σ := by simp [z, Complex.mul_re]
  have hdist : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
    have h := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, hz, Complex.one_re, abs_of_nonpos (by linarith)] at h
    linarith
  have hz₁ : z ≠ 1 := by
    intro h
    have hh := congrArg Complex.re h
    rw [hz, Complex.one_re] at hh
    linarith
  have hinv : 1 / ‖z - 1‖ ≤ 2 := by
    convert one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hdist using 1
    norm_num
  let X := (q : ℝ) * T * (|u| + 3)
  let Y := (q : ℝ) * (|t + u| + 1)
  have hY : 1 ≤ Y := by dsimp [Y]; nlinarith [abs_nonneg (t + u)]
  have hYX : Y ≤ X := by
    dsimp [Y, X]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
    have htri := abs_add_le t u
    nlinarith [mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg u)]
  have hX : 1 ≤ X := hY.trans hYX
  have hXpow : 1 ≤ X ^ (1 / 2 : ℝ) := Real.one_le_rpow hX (by norm_num)
  have hmono : Y ^ ((1 - σ) / 2 + ε / 2) ≤ X ^ (1 / 2 : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hY (by linarith)).trans
      (Real.rpow_le_rpow (by linarith) hYX (by norm_num))
  calc
    ‖χ.LFunction z‖ ≤ C * (Y ^ ((1 - σ) / 2 + ε / 2) + 1 / ‖z - 1‖) :=
      hL q hq χ σ (t + u) hσ₀ (by linarith) hz₁
    _ ≤ C * (X ^ (1 / 2 : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hmono hinv) hC.le
    _ ≤ (3 * C) * X ^ (1 / 2 : ℝ) := by nlinarith
    _ = _ := by rw [show X = _ from rfl, Real.mul_rpow (by positivity) (by positivity)]; ring

/-- Cubic ordinate decay of Gamma on the left line of Jutila 1977 page 53.
Three recurrences move its argument to a fixed positive strip. -/
theorem jutila_shifted_gamma_bound864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖Complex.Gamma ((↑(ε - 1) : ℂ) + (u : ℂ) * Complex.I)‖ ≤ C / (1 + |u|) ^ 3 := by
  obtain ⟨G, hG, hΓ⟩ := LeanLab.BHP1997.Decomp560a.Gamma_bounded_on_positive_strip
    (a := 2) (b := 3) (by norm_num) (by norm_num)
  let k := ε / 2
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨G / k ^ 3, by positivity, ?_⟩
  intro u
  let w := (↑(ε - 1) : ℂ) + (u : ℂ) * Complex.I
  have hwre : w.re = ε - 1 := by simp [w, Complex.mul_re]
  have hwim : w.im = u := by simp [w, Complex.mul_im]
  have hdom (z : ℂ) (hre : ε ≤ |z.re|) (him : z.im = u) : k * (1 + |u|) ≤ ‖z‖ := by
    have h₁ := hre.trans (Complex.abs_re_le_norm z)
    have h₂ := Complex.abs_im_le_norm z
    rw [him] at h₂
    have h₃ : ε * |u| ≤ |u| := mul_le_of_le_one_left (abs_nonneg u) (by linarith)
    dsimp [k]
    nlinarith
  have hw₀ : k * (1 + |u|) ≤ ‖w‖ := hdom w (by
    rw [hwre, abs_of_nonpos (by linarith)]
    linarith) hwim
  have hw₁ : k * (1 + |u|) ≤ ‖w + 1‖ := hdom (w + 1) (by
    simp [hwre, abs_of_pos hε]) (by simp [hwim])
  have hw₂ : k * (1 + |u|) ≤ ‖w + 1 + 1‖ := hdom (w + 1 + 1) (by
    simp [hwre, abs_of_pos (by positivity : 0 < ε + 1)]) (by simp [hwim])
  have hpos : 0 < k * (1 + |u|) := by positivity
  have hn₀ : w ≠ 0 := norm_pos_iff.mp (hpos.trans_le hw₀)
  have hn₁ : w + 1 ≠ 0 := norm_pos_iff.mp (hpos.trans_le hw₁)
  have hn₂ : w + 1 + 1 ≠ 0 := norm_pos_iff.mp (hpos.trans_le hw₂)
  have hΓw := hΓ (w + 1 + 1 + 1) (by simp only [Complex.add_re, Complex.one_re, hwre]; linarith)
    (by simp only [Complex.add_re, Complex.one_re, hwre]; linarith)
  rw [Complex.Gamma_add_one _ hn₂, Complex.Gamma_add_one _ hn₁,
    Complex.Gamma_add_one _ hn₀, norm_mul, norm_mul, norm_mul] at hΓw
  have hprod : (k * (1 + |u|)) ^ 3 ≤ ‖w‖ * ‖w + 1‖ * ‖w + 1 + 1‖ := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul hw₀ hw₁ hpos.le (norm_nonneg _)) hw₂ hpos.le (by positivity)
  calc
    ‖Complex.Gamma w‖ ≤ G / (k * (1 + |u|)) ^ 3 := by
      apply (le_div_iff₀ (pow_pos hpos _)).mpr
      refine (mul_le_mul_of_nonneg_left hprod (norm_nonneg _)).trans ?_
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hΓw
    _ = _ := by rw [mul_pow, div_div]

/-- The left-line integral in Jutila 1977 page 53 is absolutely integrable.
Use the two positive cutoffs divided by the divisor as A and B.
The normalization by two pi can be absorbed in the constant. -/
theorem jutila_shifted_integral_bound864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q) (σ t T A B : ℝ),
      ε ≤ σ → σ ≤ 3 * ε → 1 ≤ T → |t| ≤ 2 * T → 0 < A → A ≤ B →
      let w (u : ℝ) := (↑(ε - 1) : ℂ) + (u : ℂ) * Complex.I
      let F (u : ℝ) := χ.LFunction ((σ : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I) *
        ((B : ℂ) ^ w u - (A : ℂ) ^ w u) * Complex.Gamma (w u)
      Integrable F ∧ ‖∫ u : ℝ, F u‖ ≤ C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1) := by
  obtain ⟨C, hC, hL⟩ := jutila_shifted_L_bound864 ε hε hsmall
  obtain ⟨G, hG, hΓ⟩ := jutila_shifted_gamma_bound864 ε hε hsmall
  refine ⟨6 * C * G * Real.pi, by positivity, ?_⟩
  intro q _ χ σ t T A B hσε hσ hT ht hA hAB w F
  have hB : 0 < B := hA.trans_le hAB
  have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hwre (u : ℝ) : (w u).re = ε - 1 := by simp [w, Complex.mul_re]
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hΓcont : Continuous (fun u => Complex.Gamma (w u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    apply (Complex.continuousAt_Gamma (w u) ?_).comp hw.continuousAt
    intro m hm
    have hn := congrArg Complex.re hm
    rw [hwre, Complex.neg_re, Complex.natCast_re] at hn
    rcases m with _ | m
    · norm_num at hn
      linarith
    · have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      linarith
  let z (u : ℝ) := (σ : ℂ) + ((t + u : ℝ) : ℂ) * Complex.I
  have hz : Continuous z := by dsimp [z]; fun_prop
  have hLcont : Continuous (fun u => χ.LFunction (z u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hne : z u ≠ 1 := by
      intro he
      have he' := congrArg Complex.re he
      simp [z, Complex.mul_re] at he'
      linarith
    exact (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt.comp hz.continuousAt
  have hFcont : Continuous F :=
    (hLcont.mul (((continuous_const_cpow' hB').comp hw).sub
      ((continuous_const_cpow' hA').comp hw))).mul hΓcont
  let K := 6 * C * G * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hmajor (u : ℝ) : ‖F u‖ ≤ K * (1 + u ^ 2)⁻¹ := by
    have hsize : (|u| + 3) ^ (1 / 2 : ℝ) ≤ 3 * (1 + |u|) :=
      (Real.rpow_le_self_of_one_le (by linarith [abs_nonneg u]) (by norm_num)).trans
        (by linarith [abs_nonneg u])
    have hL' := (hL q χ σ t u T hσε hσ hT ht).trans
      (mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ C * ((q : ℝ) * T) ^ (1 / 2 : ℝ)))
    have hpow : ‖(B : ℂ) ^ w u - (A : ℂ) ^ w u‖ ≤ 2 * A ^ (ε - 1) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hB, Complex.norm_cpow_eq_rpow_re_of_pos hA, hwre]
      have h := Real.rpow_le_rpow_of_nonpos hA hAB (by linarith : ε - 1 ≤ 0)
      linarith
    calc
      _ ≤ (C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (3 * (1 + |u|))) *
          (2 * A ^ (ε - 1)) * (G / (1 + |u|) ^ 3) := by
        dsimp [F]
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul hL' hpow (norm_nonneg _) (by positivity))
          (hΓ u) (norm_nonneg _) (by positivity)
      _ = K / (1 + |u|) ^ 2 := by
        dsimp [K]
        have hpos : 0 < 1 + |u| := by positivity
        field_simp
        ring
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply div_le_div_of_nonneg_left hK (by positivity)
        calc
          1 + u ^ 2 = 1 + |u| ^ 2 := by rw [sq_abs]
          _ ≤ _ := by nlinarith [abs_nonneg u]
  have hint : Integrable (fun u : ℝ => K * (1 + u ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul K
  have hmajor' : ∀ᵐ u ∂(volume : Measure ℝ), ‖F u‖ ≤ K * (1 + u ^ 2)⁻¹ :=
    Filter.Eventually.of_forall hmajor
  refine ⟨hint.mono' hFcont.aestronglyMeasurable hmajor', ?_⟩
  calc
    _ ≤ ∫ u : ℝ, K * (1 + u ^ 2)⁻¹ := norm_integral_le_of_norm_le hint hmajor'
    _ = _ := by rw [integral_const_mul, integral_univ_inv_one_add_sq]; dsimp [K]; ring

/-- A vanishing analytic factor removes the pole of Gamma at zero.
Jutila page 50 uses the detector's zero. Page 53 uses the difference of cutoff powers.
The regular value at zero is the derivative of the vanishing factor. -/
theorem jutila_gamma_zero_regular864 (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f {w : ℂ | -1 < w.re}) (hzero : f 0 = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {w : ℂ | -1 < w.re} ∧
      (∀ w : ℂ, w ≠ 0 → g w = Complex.Gamma w * f w) ∧ g 0 = deriv f 0 := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h0 : (0 : ℂ) ∈ U := by norm_num [U]
  have hds : DifferentiableOn ℂ (dslope f 0) U :=
    (Complex.differentiableOn_dslope (hU.mem_nhds h0)).mpr hf
  have hΓ : DifferentiableOn ℂ (fun w : ℂ => Complex.Gamma (w + 1)) U := by
    intro w hw
    have hre : -1 < w.re := hw
    have hpos : 0 < (w + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    exact ((Complex.hasDerivAt_Gamma_of_re_pos hpos).differentiableAt.comp w
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  refine ⟨fun w => Complex.Gamma (w + 1) * dslope f 0 w, hΓ.mul hds, ?_, ?_⟩
  · intro w hw
    dsimp only
    rw [Complex.Gamma_add_one w hw, dslope_of_ne f hw, slope_def_field, hzero, sub_zero, sub_zero]
    field_simp
  · simp [Complex.Gamma_one, dslope_same]

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_shifted_L_bound864
#print axioms LeanLab.LPZ2007.jutila_shifted_gamma_bound864
#print axioms LeanLab.LPZ2007.jutila_shifted_integral_bound864
#print axioms LeanLab.LPZ2007.jutila_gamma_zero_regular864
