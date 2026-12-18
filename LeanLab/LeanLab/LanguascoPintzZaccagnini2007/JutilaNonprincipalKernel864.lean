import LeanLab.LanguascoPintzZaccagnini2007.JutilaLeftLine864
import LeanLab.LanguascoPintzZaccagnini2007.JutilaMellin855
import LeanLab.PNTPort.DirichletZF.Growth

namespace LeanLab.LPZ2007

open Complex Set MeasureTheory
open LeanLab.BHP1997

noncomputable section

/-- The nonprincipal kernel in the contour calculation on Jutila page 53.
The difference of cutoff powers removes the Gamma pole at zero. The L function
is entire for a nonprincipal character. The established pole-free shift gives
the left-edge bound from the right line of real part two.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_nonprincipal_kernel_bound864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (s : ℂ) (T A B : ℝ), 0 ≤ s.re → s.re ≤ 2 * ε → 1 ≤ T → |s.im| ≤ 2 * T →
      0 < A → A ≤ B →
      ‖mellinInv 2 (fun w => χ.LFunction (1 + s + w) * ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w) 1‖ ≤
        C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1) := by
  obtain ⟨K, hK, hShift⟩ := jutila_smoothed_dirichlet_bound_task855 hε (by linarith)
  obtain ⟨C, hC, hLeft⟩ := jutila_shifted_L_bound864 ε hε hsmall
  refine ⟨8 * K * C, by positivity, ?_⟩
  intro q _ χ hχ s T A B hs₀ hs₂ hT ht hA hAB
  let a := ε - 1
  let F (w : ℂ) := χ.LFunction (1 + s + w) * ((B : ℂ) ^ w - (A : ℂ) ^ w)
  have hB := hA.trans_le hAB
  let _ : NeZero (A : ℂ) := ⟨ofReal_ne_zero.mpr hA.ne'⟩
  let _ : NeZero (B : ℂ) := ⟨ofReal_ne_zero.mpr hB.ne'⟩
  have hF : Differentiable ℂ F := by
    apply Differentiable.mul
    · exact (DirichletCharacter.differentiable_LFunction hχ).comp (by fun_prop)
    · exact (differentiable_const_cpow_of_neZero _).sub (differentiable_const_cpow_of_neZero _)
  have hF₀ : F 0 = 0 := by simp [F]
  have habs (t : ℝ) : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have hpow (Y : ℝ) (hY : 0 < Y) (x : ℝ) (hx : x ∈ Icc a 2) :
      Y ^ x ≤ Y ^ a + Y ^ (2 : ℝ) := by
    by_cases hY' : 1 ≤ Y
    · exact (Real.rpow_le_rpow_of_exponent_le hY' hx.2).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_ge hY (le_of_not_ge hY') hx.1).trans
        (le_add_of_nonneg_right (by positivity))
  let P := (B ^ a + B ^ (2 : ℝ)) + (A ^ a + A ^ (2 : ℝ))
  let Q := (q : ℝ) * (5 + |s.im|) / ε
  let L := 8 * C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ a
  have hpoly (x : ℝ) (hx : x ∈ Icc a 2) (t : ℝ) :
      ‖F ((x : ℂ) + t * I)‖ ≤ (Q * P) * (1 + t ^ 2) := by
    let w := (x : ℂ) + (t : ℂ) * I
    let Z := 1 + s + w
    have hZre : Z.re = 1 + s.re + x := by simp [Z, w, mul_re]
    have hZim : Z.im = s.im + t := by simp [Z, w, mul_im]
    have hZε : ε ≤ Z.re := by rw [hZre]; linarith [hx.1]
    have hN : ‖Z‖ ≤ (5 + |s.im|) * (1 + t ^ 2) := by
      have h := Complex.norm_le_abs_re_add_abs_im Z
      rw [hZre, hZim, abs_of_nonneg (by linarith)] at h
      have hZ₄ : 1 + s.re + x ≤ 4 := by linarith [hx.2]
      have htail := abs_add_le s.im t
      exact h.trans (by nlinarith [habs t, mul_nonneg (abs_nonneg s.im) (sq_nonneg t)])
    have hL : ‖χ.LFunction Z‖ ≤ Q * (1 + t ^ 2) := by
      refine (LeanLab.PNTPort.DirichletZF.norm_LFunction_le hχ (hε.trans_le hZε)).trans ?_
      calc
        _ ≤ (q : ℝ) * ((5 + |s.im|) * (1 + t ^ 2)) / ε :=
          (div_le_div_of_nonneg_left (by positivity) hε hZε).trans
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) hε.le)
        _ = _ := by dsimp [Q]; ring
    have hW : ‖(B : ℂ) ^ w - (A : ℂ) ^ w‖ ≤ P := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_cpow_eq_rpow_re_of_pos hB, norm_cpow_eq_rpow_re_of_pos hA, show w.re = x by simp [w]]
      exact add_le_add (hpow B hB x hx) (hpow A hA x hx)
    calc
      _ ≤ (Q * (1 + t ^ 2)) * P := by
        dsimp only [F, Z, w] at *
        rw [norm_mul]
        exact mul_le_mul hL hW (norm_nonneg _) (by dsimp [Q]; positivity)
      _ = _ := by ring
  have hLeft' (t : ℝ) : ‖F ((a : ℂ) + t * I)‖ ≤ L * (1 + t ^ 2) := by
    let w := (a : ℂ) + (t : ℂ) * I
    have hZ : 1 + s + w = (↑(ε + s.re) : ℂ) + (↑(s.im + t) : ℂ) * I := by
      apply Complex.ext <;> simp [w, a, mul_re, mul_im]
      ring
    have hL := hLeft q χ (ε + s.re) s.im t T (by linarith) (by linarith) hT ht
    have hW : ‖(B : ℂ) ^ w - (A : ℂ) ^ w‖ ≤ 2 * A ^ a := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_cpow_eq_rpow_re_of_pos hB, norm_cpow_eq_rpow_re_of_pos hA, show w.re = a by simp [w]]
      have h := Real.rpow_le_rpow_of_nonpos hA hAB (by dsimp [a]; linarith : a ≤ 0)
      linarith
    have ht' : (|t| + 3) ^ (1 / 2 : ℝ) ≤ 4 * (1 + t ^ 2) :=
      (Real.rpow_le_self_of_one_le (by linarith [abs_nonneg t]) (by norm_num)).trans
        (by linarith [habs t, sq_nonneg t])
    have hL' := hL.trans (mul_le_mul_of_nonneg_left ht'
      (by positivity : 0 ≤ C * ((q : ℝ) * T) ^ (1 / 2 : ℝ)))
    calc
      _ ≤ (C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (4 * (1 + t ^ 2))) * (2 * A ^ a) := by
        change ‖χ.LFunction (1 + s + w) * _‖ ≤ _
        rw [norm_mul, hZ]
        exact mul_le_mul hL' hW (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [L]; ring
  have res := hShift (a := a) (y := 1) (B := Q * P) (L := L)
    (by dsimp [a]; linarith) (by dsimp [a]; linarith) (by norm_num)
    (by dsimp [Q, P]; positivity) (by dsimp [L]; positivity) F hF hF₀ hpoly hLeft'
  rw [Real.one_rpow, mul_one] at res
  exact res.trans_eq (by dsimp [L, a]; ring)

/-- The difference of positive cutoffs on the right line of the contour.
This is the form of the smoothed Dirichlet series at the bottom of Jutila page 52. -/
theorem jutila_mellin_cutoff_difference864 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : 0 ≤ s.re) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    mellinInv 2 (fun w => χ.LFunction (s + w) * ((B : ℂ) ^ w - (A : ℂ) ^ w) * Gamma w) 1 =
      ∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) s n *
        ((↑(Real.exp (-((n : ℝ) / B))) : ℂ) - ↑(Real.exp (-((n : ℝ) / A)))) := by
  let f (n : ℕ) : ℂ := χ n
  let z (u : ℝ) := (2 : ℂ) + (u : ℂ) * I
  have hzr (u : ℝ) : (z u).re = 2 := by simp [z]
  have hzc : Continuous z := by dsimp [z]; fun_prop
  have hsr (u : ℝ) : 1 < (s + z u).re := by simp only [add_re, hzr]; linarith
  have htwo : (2 : ℂ).re = 2 := by norm_num
  have hs₂ : 1 < (s + 2).re := by simp only [add_re, htwo]; linarith
  have hsum (w : ℂ) (hw : 1 < w.re) : LSeriesSummable f w :=
    (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hw
  let M := ∑' n, ‖LSeries.term f (s + 2) n‖
  have hM : ∀ u, ‖χ.LFunction (s + z u)‖ ≤ M := by
    intro u
    rw [DirichletCharacter.LFunction_eq_LSeries χ (hsr u)]
    refine (norm_tsum_le_tsum_norm (hsum (s + z u) (hsr u)).norm).trans_eq ?_
    apply tsum_congr
    intro n
    simp only [LSeries.norm_term_eq, add_re, hzr, htwo]
  have hLc : Continuous (fun u => χ.LFunction (s + z u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hne : s + z u ≠ 1 := by
      intro h
      have hr := congrArg re h
      rw [one_re] at hr
      linarith [hsr u]
    have hc : Continuous (fun u : ℝ => s + z u) := continuous_const.add hzc
    exact ContinuousAt.comp' (f := fun v : ℝ => s + z v) (x := u)
      (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt hc.continuousAt
  have hΓc : Continuous (fun u => Gamma (z u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    exact (hasDerivAt_Gamma_of_re_pos (by rw [hzr]; norm_num)).continuousAt.comp hzc.continuousAt
  let g (Y : ℝ) (u : ℝ) := (Y : ℂ) ^ z u * (χ.LFunction (s + z u) * Gamma (z u))
  have hint (Y : ℝ) (hY : 0 < Y) : Integrable (g Y) := by
    have hΓ : Integrable (fun u : ℝ => Gamma (z u)) := SplitDecomp488a830.gamma_vertical_integrable_two
    have hc : Continuous (g Y) :=
      (hzc.const_cpow (Or.inl (ofReal_ne_zero.mpr hY.ne'))).mul (hLc.mul hΓc)
    refine (hΓ.norm.const_mul (Y ^ (2 : ℝ) * M)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    dsimp only [g]
    rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hY, hzr, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM u) (norm_nonneg _)) (by positivity)
  have hpow (Y : ℝ) (hY : 0 < Y) (w : ℂ) : ((↑(1 / Y) : ℂ) ^ (-w)) = (Y : ℂ) ^ w := by
    rw [one_div, ofReal_inv, inv_cpow_ofReal_nonneg hY.le, cpow_neg, inv_inv]
  have hOne (Y : ℝ) (hY : 0 < Y) :
      (1 / (2 * Real.pi) : ℝ) • ∫ u : ℝ, g Y u =
        ∑' n, LSeries.term f s n * (Real.exp (-((n : ℝ) / Y)) : ℂ) := by
    have h := jutila_mellin_right_task855 f s (y := 1 / Y) (by positivity) (hsum _ hs₂)
    have hzL (u : ℝ) : LSeries f (s + z u) = χ.LFunction (s + z u) :=
      (DirichletCharacter.LFunction_eq_LSeries χ (hsr u)).symm
    unfold mellinInv at h
    change (1 / (2 * Real.pi) : ℝ) • ∫ u : ℝ,
      ((↑(1 / Y) : ℂ) ^ (-z u)) • (LSeries f (s + z u) * Gamma (z u)) = _ at h
    simp_rw [hpow Y hY, smul_eq_mul, hzL, mul_one_div] at h
    exact h
  have hseries (Y : ℝ) (hY : 0 < Y) :
      Summable (fun n : ℕ => LSeries.term f s n * (Real.exp (-((n : ℝ) / Y)) : ℂ)) := by
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (Real.exp_pos (-(1 / Y))).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))) fun n => ?_
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have hterm : ‖LSeries.term f s n‖ ≤ 1 := by
      by_cases hn : n = 0
      · simp [hn]
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      exact (div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)).trans
        ((div_le_one (by positivity)).mpr (Real.one_le_rpow hn₁ hs))
    have he : -(n / Y : ℝ) = n * -(1 / Y) := by ring
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
  calc
    _ = (1 / (2 * Real.pi) : ℝ) • ∫ u : ℝ, (g B u - g A u) := by
      unfold mellinInv
      simp only [ofReal_one, one_cpow, one_smul]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with u
      dsimp [g, z]
      ring
    _ = (1 / (2 * Real.pi) : ℝ) • (∫ u : ℝ, g B u) -
        (1 / (2 * Real.pi) : ℝ) • (∫ u : ℝ, g A u) := by
      rw [integral_sub (hint B hB) (hint A hA), smul_sub]
    _ = _ := by
      rw [hOne B hB, hOne A hA, ← (hseries B hB).tsum_sub (hseries A hA)]
      exact tsum_congr fun _ => (mul_sub _ _ _).symm

/-- The nonprincipal smoothed series of page 53 is bounded by the shifted scale. -/
theorem jutila_nonprincipal_smoothed_sum864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (s : ℂ) (T A B : ℝ), 0 ≤ s.re → s.re ≤ 2 * ε → 1 ≤ T → |s.im| ≤ 2 * T →
      0 < A → A ≤ B →
      ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) (1 + s) n *
        ((↑(Real.exp (-((n : ℝ) / B))) : ℂ) - ↑(Real.exp (-((n : ℝ) / A))))‖ ≤
        C * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A ^ (ε - 1) := by
  obtain ⟨C, hC, h⟩ := jutila_nonprincipal_kernel_bound864 ε hε hsmall
  refine ⟨C, hC, ?_⟩
  intro q _ χ hχ s T A B hs₀ hs₂ hT ht hA hAB
  rw [← jutila_mellin_cutoff_difference864 χ (1 + s) (by simp only [add_re, one_re]; linarith)
    A B hA (hA.trans_le hAB)]
  exact h q χ hχ s T A B hs₀ hs₂ hT ht hA hAB

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_nonprincipal_kernel_bound864
#print axioms LeanLab.LPZ2007.jutila_mellin_cutoff_difference864
#print axioms LeanLab.LPZ2007.jutila_nonprincipal_smoothed_sum864
