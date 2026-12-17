import LeanLab.LanguascoPintzZaccagnini2007.JutilaPrincipalRectangle864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaNonprincipalKernel864

namespace LeanLab.LPZ2007

open Complex Filter MeasureTheory Set
open LeanLab.BHP1997
open scoped Topology

noncomputable section

/-- The principal vertical shift in the smoothed sum on Jutila page 53.
The horizontal edges tend to zero and the pole at minus s contributes its residue.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_principal_vertical_shift864 {q : ℕ} [NeZero q] (ε : ℝ)
    (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) (s : ℂ) (hs₀ : 0 ≤ s.re)
    (hs₂ : s.re ≤ 2 * ε) (A B : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    let F (w : ℂ) := DirichletCharacter.LFunctionTrivChar q (1 + s + w) *
      ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w
    VerticalIntegral' F 2 = VerticalIntegral' F (ε - 1) + residue F (-s) := by
  intro F
  let a := ε - 1
  let χ : DirichletCharacter ℂ q := 1
  let w (x t : ℝ) := (x : ℂ) + (t : ℂ) * I
  let z (x t : ℝ) := 1 + s + w x t
  have hwre (x t : ℝ) : (w x t).re = x := by simp [w]
  have hwim (x t : ℝ) : (w x t).im = t := by simp [w]
  have hzre (x t : ℝ) : (z x t).re = 1 + s.re + x := by simp [z, hwre]
  have hzim (x t : ℝ) : (z x t).im = s.im + t := by simp [z, hwim]
  have hab : a ≤ 2 := by dsimp [a]; linarith
  have hB := hA.trans_le hAB
  obtain ⟨G, hG, hΓ⟩ := Decomp560a.Gamma_bounded_on_positive_strip
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 6)
  obtain ⟨K, hK, hregular⟩ := SplitDecomp488a830.leaf_regular_part_mellin_strip q χ
  let P := (B ^ a + B ^ (2 : ℝ)) + (A ^ a + A ^ (2 : ℝ))
  let L := (K + 5) * (2 + |s.im|)
  let C := L * P * (G / ε ^ 4)
  have hpow (Y : ℝ) (hY : 0 < Y) (x : ℝ) (hx : x ∈ Icc a 2) :
      Y ^ x ≤ Y ^ a + Y ^ (2 : ℝ) := by
    by_cases hY' : 1 ≤ Y
    · exact (Real.rpow_le_rpow_of_exponent_le hY' hx.2).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_ge hY (le_of_not_ge hY') hx.1).trans
        (le_add_of_nonneg_right (by positivity))
  have hd₀ (u : ℂ) (hd : 1 ≤ ‖u - 1‖) : u ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hd
    norm_num at hd
  have hL (x t : ℝ) (hx : x ∈ Icc a 2) (hd : 1 ≤ ‖z x t - 1‖) :
      ‖χ.LFunction (z x t)‖ ≤ L * (1 + t ^ 2) := by
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have hnorm : |(z x t).im| + 1 ≤ (2 + |s.im|) * (1 + t ^ 2) := by
      rw [hzim]
      nlinarith [abs_add_le s.im t, sq_nonneg t, mul_nonneg (abs_nonneg s.im) (sq_nonneg t)]
    have hone : 1 ≤ (2 + |s.im|) * (1 + t ^ 2) := by
      nlinarith [abs_nonneg s.im, sq_nonneg t, mul_nonneg (abs_nonneg s.im) (sq_nonneg t)]
    by_cases hz : (z x t).re ≤ 5 / 4
    · have hzlo : -(1 / 4 : ℝ) ≤ (z x t).re := by rw [hzre]; linarith [hx.1]
      have hpole : 1 / ‖z x t - 1‖ ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hd
      calc
        _ ≤ ‖Decomp530a.regularPart χ (z x t)‖ + 1 / ‖z x t - 1‖ :=
          (Decomp530a.pole_norm_bounds χ (hd₀ _ hd)).2
        _ ≤ K * ((2 + |s.im|) * (1 + t ^ 2)) + 1 :=
          add_le_add ((hregular _ hzlo hz).trans (mul_le_mul_of_nonneg_left hnorm hK.le)) hpole
        _ ≤ _ := by dsimp [L]; nlinarith
    · have hzlo : (1 / 4 : ℝ) ≤ (z x t).re - 1 := by linarith
      have hpole : 1 / ((z x t).re - 1) ≤ 4 :=
        (one_div_le_one_div_of_le (by norm_num) hzlo).trans_eq (by norm_num)
      calc
        _ ≤ 1 + 1 / ((z x t).re - 1) := Repair499Euler.LFunction_norm_le χ (by linarith)
        _ ≤ K + 5 := by linarith
        _ ≤ _ := by
          dsimp [L]
          rw [mul_assoc]
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (by linarith : 0 ≤ K + 5)
  have hF (x t : ℝ) (hx : x ∈ Icc a 2) (hd : 1 ≤ ‖z x t - 1‖)
      (hg : ε ≤ |x| ∨ 1 ≤ |t|) : ‖F (w x t)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    have hW : ‖(B : ℂ) ^ w x t - (A : ℂ) ^ w x t‖ ≤ P := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_cpow_eq_rpow_re_of_pos hB, norm_cpow_eq_rpow_re_of_pos hA, hwre]
      exact add_le_add (hpow B hB x hx) (hpow A hA x hx)
    have hGamma := jutila_gamma_decay_task855 hε (by linarith) hΓ (w x t)
      (by rw [hwre]; linarith [hx.1]) (by rw [hwre]; exact hx.2) (by rwa [hwre, hwim])
    rw [hwim] at hGamma
    have hLP : 0 ≤ L * (1 + t ^ 2) * P := by dsimp [L, P]; positivity
    calc
      _ ≤ (L * (1 + t ^ 2) * P) * ((G / ε ^ 4) * (1 + t ^ 2)⁻¹ ^ 2) := by
        change ‖χ.LFunction (z x t) * _ * _‖ ≤ _
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (hL x t hx hd) hW (norm_nonneg _) (by dsimp [L]; positivity))
          hGamma (norm_nonneg _) hLP
      _ = _ := by
        have ht : 1 + t ^ 2 ≠ 0 := by positivity
        dsimp only [C]
        field_simp
  have hRightDist (t : ℝ) : 1 ≤ ‖z 2 t - 1‖ := by
    have h := abs_re_le_norm (z 2 t - 1)
    rw [sub_re, one_re, hzre, abs_of_nonneg (by linarith)] at h
    linarith
  have hRight : Integrable (fun t : ℝ => F (w 2 t)) := by
    have hw : Continuous (w 2) := by dsimp [w]; fun_prop
    have hz : Continuous (z 2) := by dsimp [z, w]; fun_prop
    have hLc : Continuous (fun t : ℝ => χ.LFunction (z 2 t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ContinuousAt.comp' (f := z 2) (x := t)
        (χ.differentiableAt_LFunction _ (Or.inl (hd₀ _ (hRightDist t)))).continuousAt hz.continuousAt
    have hΓc : Continuous (fun t : ℝ => Gamma (w 2 t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (hasDerivAt_Gamma_of_re_pos (by rw [hwre]; norm_num)).continuousAt.comp hw.continuousAt
    have hBc := hw.const_cpow (Or.inl (ofReal_ne_zero.mpr hB.ne'))
    have hAc := hw.const_cpow (Or.inl (ofReal_ne_zero.mpr hA.ne'))
    have hc : Continuous (fun t : ℝ => F (w 2 t)) := (hLc.mul (hBc.sub hAc)).mul hΓc
    exact (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun t => hF 2 t ⟨hab, le_rfl⟩ (hRightDist t)
        (Or.inl (by rw [abs_of_nonneg (by norm_num)]; linarith)))
  have hLeft : Integrable (fun t : ℝ => F (w a t)) := by
    obtain ⟨_, _, hint⟩ := jutila_shifted_integral_bound864 ε hε hsmall
    have h := (hint q χ (ε + s.re) s.im (max 1 |s.im|) A B (by linarith) (by linarith)
      (le_max_left _ _) (by linarith [le_max_right 1 |s.im|, le_max_left (1 : ℝ) |s.im|]) hA hAB).1
    have hzleft (t : ℝ) : z a t = (↑(ε + s.re) : ℂ) + (↑(s.im + t) : ℂ) * I := by
      apply Complex.ext <;> simp [hzre, hzim, a, mul_re, mul_im]
      ring
    change Integrable (fun t : ℝ => χ.LFunction (z a t) *
      ((B : ℂ) ^ w a t - (A : ℂ) ^ w a t) * Gamma (w a t))
    simpa only [hzleft, w, a] using h
  have hHorizDist (x t : ℝ) (ht : 1 + |s.im| ≤ |t|) : 1 ≤ ‖z x t - 1‖ := by
    have h := abs_im_le_norm (z x t - 1)
    rw [sub_im, one_im, sub_zero, hzim] at h
    have h' := abs_add_le (s.im + t) (-s.im)
    rw [abs_neg, show s.im + t + -s.im = t by ring] at h'
    linarith
  have hHoriz (sign : ℝ) (hSign : |sign| = 1) :
      Tendsto (fun H : ℝ => HIntegral F a 2 (sign * H)) atTop (𝓝 0) := by
    apply SplitDecomp488a830.leaf_horizontal_decay hab (B := C)
    filter_upwards [eventually_ge_atTop (1 + |s.im|)] with H hH x hx
    have hHp : 0 ≤ H := by linarith [abs_nonneg s.im]
    have ht : |sign * H| = H := by rw [abs_mul, hSign, abs_of_nonneg hHp, one_mul]
    have h := hF x (sign * H) hx (hHorizDist x _ (by rwa [ht]))
      (Or.inr (by rw [ht]; linarith [abs_nonneg s.im]))
    rw [← sq_abs (sign * H), ht] at h
    exact h
  have hd :
      VerticalIntegral F 2 - VerticalIntegral F a = (2 * (Real.pi : ℂ) * I) * residue F (-s) := by
    apply SplitDecomp488a830.leaf_vertical_difference_of_rectangles (f := F) hLeft hRight
      (by simpa only [neg_one_mul] using hHoriz (-1) (by norm_num))
      (by simpa only [one_mul] using hHoriz 1 (by norm_num))
    filter_upwards [eventually_ge_atTop (1 + |s.im|)] with H hH
    have h := jutila_principal_rectangle864 q s hs₀ A B a 2 H hA hB
      (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by norm_num) (by linarith)
    change (1 / (2 * (Real.pi : ℂ) * I)) *
      RectangleIntegral F ((a : ℂ) - (H : ℂ) * I) ((2 : ℂ) + (H : ℂ) * I) =
      residue F (-s) at h
    rw [mul_comm (H : ℂ) I] at h
    have hzero : 2 * (Real.pi : ℂ) * I ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    norm_cast
    calc
      _ = (2 * (Real.pi : ℂ) * I) * ((1 / (2 * (Real.pi : ℂ) * I)) *
          RectangleIntegral F ((a : ℂ) - I * (H : ℂ)) ((2 : ℂ) + I * (H : ℂ))) := by
        rw [← mul_assoc, mul_one_div_cancel hzero, one_mul]
      _ = _ := by rw [h]; push_cast; rfl
  have hsub : VerticalIntegral' F 2 - VerticalIntegral' F a = residue F (-s) := by
    change (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F 2 -
      (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F a = residue F (-s)
    rw [← mul_sub, hd, ← mul_assoc, one_div_mul_cancel, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hsub

/-- Jutila page 53 separates the principal pole from the shifted contour.
The smoothed series minus the pole is bounded by the left-line estimate. -/
theorem jutila_principal_smoothed_sum864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (s : ℂ) (T A B : ℝ),
      0 ≤ s.re → s.re ≤ 2 * ε → 1 ≤ T → |s.im| ≤ 2 * T → 0 < A → A ≤ B →
      let χ : DirichletCharacter ℂ q := 1
      let F (w : ℂ) := χ.LFunction (1 + s + w) *
        ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w
      ‖(∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) (1 + s) n *
          ((Real.exp (-((n : ℝ) / B)) : ℂ) - (Real.exp (-((n : ℝ) / A)) : ℂ))) -
        residue F (-s)‖ ≤ C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1) := by
  obtain ⟨K, hK, hL⟩ := jutila_shifted_integral_bound864 ε hε hsmall
  let c : ℝ := 1 / (2 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c * K, mul_pos hc hK, ?_⟩
  intro q _ s T A B hs₀ hs₂ hT ht hA hAB χ F
  have hB := hA.trans_le hAB
  have hNorm (x : ℝ) :
      VerticalIntegral' F x = c • (∫ t : ℝ, F ((x : ℂ) + (t : ℂ) * I)) := by
    change (1 / (2 * (Real.pi : ℂ) * I)) •
      (I • (∫ t : ℝ, F ((x : ℂ) + (t : ℂ) * I))) = _
    rw [smul_smul, Complex.real_smul]
    congr 1
    have hi : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
    change (1 / (2 * (Real.pi : ℂ) * I)) * I = (c : ℂ)
    push_cast [c]
    field_simp
  have hM : mellinInv 2 F 1 = VerticalIntegral' F 2 := by
    rw [hNorm, mellinInv]
    simp only [ofReal_one, one_cpow, one_smul]
    rfl
  have h := jutila_mellin_cutoff_difference864 χ (1 + s) (by rw [add_re, one_re]; linarith) A B hA hB
  change mellinInv 2 F 1 = _ at h
  rw [← h, hM, jutila_principal_vertical_shift864 ε hε hsmall s hs₀ hs₂ A B hA hAB, add_sub_cancel_right]
  rw [hNorm, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_assoc (c * K), mul_assoc c]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hz (t : ℝ) : 1 + s + ((↑(ε - 1) : ℂ) + (t : ℂ) * I) =
      (↑(ε + s.re) : ℂ) + (↑(s.im + t) : ℂ) * I := by
    apply Complex.ext <;> simp [mul_re, mul_im]
    ring
  dsimp only [F]
  simp_rw [hz]
  simpa only [mul_assoc] using (hL q χ (ε + s.re) s.im T A B (by linarith) (by linarith) hT ht hA hAB).2

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_principal_vertical_shift864
#print axioms LeanLab.LPZ2007.jutila_principal_smoothed_sum864
