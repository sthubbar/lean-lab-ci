import LeanLab.BHP1997.SPLIT_Decomp488a_830

/-!
Mellin inversion and the shifted contour for Jutila page 50, display 2.11.
The right line argument generalizes the absolutely convergent square series proof in
SPLIT_Decomp488a_830. The left line stays strictly between the Gamma poles at zero and minus one.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Complex MeasureTheory Set Finset
open LeanLab.BHP1997
open scoped Topology

/-- Jutila page 50, display 2.11. On the right line, invert the Gamma factor
term by term for any Dirichlet series that converges absolutely there. -/
theorem jutila_mellin_right_task855 (f : ℕ → ℂ) (s : ℂ) {y : ℝ} (hy : 0 < y)
    (hf : LSeriesSummable f (s + 2)) :
    mellinInv 2 (fun w => LSeries f (s + w) * Gamma w) y =
      ∑' n : ℕ, LSeries.term f s n * (Real.exp (-((n : ℝ) * y)) : ℂ) := by
  have hΓ : VerticalIntegrable Gamma 2 := SplitDecomp488a830.gamma_vertical_integrable_two
  let z (v : ℝ) : ℂ := 2 + (v : ℂ) * I
  let A (n : ℕ) (v : ℝ) : ℂ := LSeries.term f (s + z v) n * ((y : ℂ) ^ (-z v) * Gamma (z v))
  have hzre (v : ℝ) : (z v).re = 2 := by simp [z]
  have htwo : (2 : ℂ).re = 2 := by norm_num
  have hnorm (n : ℕ) (v : ℝ) :
      ‖A n v‖ = (‖LSeries.term f (s + 2) n‖ * y ^ (-2 : ℝ)) * ‖Gamma (z v)‖ := by
    have hterm : ‖LSeries.term f (s + z v) n‖ = ‖LSeries.term f (s + 2) n‖ := by
      simp only [LSeries.norm_term_eq, add_re, hzre, htwo]
    dsimp only [A]
    rw [norm_mul, norm_mul, hterm, Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re, hzre, mul_assoc]
  have hA (n : ℕ) : Integrable (A n) := by
    have hcont : Continuous (A n) := by
      have hz : Continuous z := by dsimp [z]; fun_prop
      have hG : Continuous (fun v : ℝ => Gamma (z v)) := by
        apply continuous_iff_continuousAt.mpr
        intro v
        exact (hasDerivAt_Gamma_of_re_pos (by rw [hzre]; norm_num)).continuousAt.comp hz.continuousAt
      have hpow : Continuous (fun v : ℝ => (y : ℂ) ^ (-z v)) :=
        Continuous.const_cpow hz.neg (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))
      by_cases hn : n = 0
      · subst n
        simpa [A] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
      · simp only [A, LSeries.term_of_ne_zero hn]
        apply Continuous.mul _ (hpow.mul hG)
        exact continuous_const.div
          (Continuous.const_cpow (continuous_const.add hz) (Or.inl (by exact_mod_cast hn)))
          (fun _ => cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn)))
    exact (hΓ.norm.const_mul _).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun v => (hnorm n v).le))
  have hsumA : Summable (fun n => ∫ v, ‖A n v‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact (hf.norm.mul_right _).mul_right _
  have hpoint (v : ℝ) :
      (∑' n, A n v) = (y : ℂ) ^ (-z v) * (LSeries f (s + z v) * Gamma (z v)) := by
    dsimp only [A]
    rw [tsum_mul_right]
    change LSeries f (s + z v) * _ = _
    ring
  have htermInv (n : ℕ) :
      (1 / (2 * Real.pi) : ℝ) • (∫ v, A n v) =
        LSeries.term f s n * (Real.exp (-((n : ℝ) * y)) : ℂ) := by
    by_cases hn : n = 0
    · simp [hn, A]
    have hx : 0 < (n : ℝ) * y := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) hy
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have he (v : ℝ) : A n v = LSeries.term f s n *
        ((((n : ℝ) * y : ℝ) : ℂ) ^ (-z v) * Gamma (z v)) := by
      dsimp only [A]
      rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_add _ _ hnC,
        ofReal_mul, mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hy.le, ofReal_natCast, cpow_neg (n : ℂ)]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    simp only [he, integral_const_mul, ← mul_smul_comm]
    congr 1
    exact SplitDecomp488a830.leaf_exponential_mellin hx
  calc
    mellinInv 2 (fun w => LSeries f (s + w) * Gamma w) y =
        (1 / (2 * Real.pi) : ℝ) • ∫ v, ∑' n, A n v := by
      simp only [mellinInv, hpoint, smul_eq_mul, z, Complex.ofReal_ofNat]
    _ = ∑' n, (1 / (2 * Real.pi) : ℝ) • (∫ v, A n v) := by
      rw [← integral_tsum_of_summable_integral_norm hA hsumA, tsum_const_smul'']
    _ = _ := tsum_congr htermInv

/-- Jutila page 50, display 2.11. Four recurrences give Gamma decay
away from zero and minus one on the strip used for the shift. -/
theorem jutila_gamma_decay_task855 {ε G : ℝ} (hε : 0 < ε) (hsmall : ε ≤ 1 / 2)
    (hG : ∀ z : ℂ, 3 ≤ z.re → z.re ≤ 6 → ‖Gamma z‖ ≤ G)
    (s : ℂ) (hs₁ : -1 + ε ≤ s.re) (hs₂ : s.re ≤ 2)
    (hs : ε ≤ |s.re| ∨ 1 ≤ |s.im|) :
    ‖Gamma s‖ ≤ (G / ε ^ 4) * (1 + s.im ^ 2)⁻¹ ^ 2 := by
  let r := ε * Real.sqrt (1 + s.im ^ 2)
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hrsq : r ^ 2 = ε ^ 2 * (1 + s.im ^ 2) := by
    rw [show r = ε * Real.sqrt (1 + s.im ^ 2) from rfl, mul_pow, Real.sq_sqrt (by positivity)]
  have hn (j : ℕ) : r ≤ ‖s + j‖ := by
    rw [← sq_le_sq₀ hr0.le (norm_nonneg _), hrsq, Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
    have hεsq : ε ^ 2 ≤ 1 / 2 := by nlinarith
    have h1 : ε ^ 2 * s.im ^ 2 ≤ s.im ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1 - ε ^ 2 by linarith) (sq_nonneg s.im)]
    rcases j with _ | j
    · simp only [Nat.cast_zero, add_zero]
      rcases hs with h | h
      · have h2 := (sq_le_sq₀ hε.le (abs_nonneg s.re)).2 h
        rw [sq_abs] at h2
        linarith
      · have h2 : 1 ≤ s.im ^ 2 := by
          rw [← sq_abs s.im]
          simpa using (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mpr h
        have h3 := mul_le_mul_of_nonneg_right hεsq (by positivity : 0 ≤ 1 + s.im ^ 2)
        nlinarith [sq_nonneg s.re]
    · have hj : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
      have h2 : ε ^ 2 ≤ (s.re + (j + 1 : ℕ)) ^ 2 :=
        (sq_le_sq₀ hε.le (by linarith)).2 (by linarith)
      nlinarith
  have hne (j : ℕ) : s + j ≠ 0 := norm_pos_iff.mp (hr0.trans_le (hn j))
  have hprod (k : ℕ) : ‖Gamma (s + k)‖ = ‖Gamma s‖ * ∏ j ∈ range k, ‖s + j‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, Gamma_add_one _ (hne k), norm_mul, ih, prod_range_succ]
      ring
  have hmajor : r ^ 4 ≤ ∏ j ∈ range 4, ‖s + j‖ := by
    rw [← Finset.card_range 4, ← prod_const]
    exact prod_le_prod₀ (fun _ _ => hr0.le) (fun j _ => hn j)
  have hGam : ‖Gamma (s + (4 : ℕ))‖ ≤ G := by
    apply hG <;> norm_num <;> linarith
  rw [hprod] at hGam
  have hm := (mul_le_mul_of_nonneg_left hmajor (norm_nonneg (Gamma s))).trans hGam
  have hpow : r ^ 4 = ε ^ 4 * (1 + s.im ^ 2) ^ 2 := by
    rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hrsq]
    ring
  rw [hpow] at hm
  rw [inv_pow]
  have he : (G / ε ^ 4) * ((1 + s.im ^ 2) ^ 2)⁻¹ =
      G / (ε ^ 4 * (1 + s.im ^ 2) ^ 2) := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
  rw [he, le_div_iff₀ (by positivity)]
  exact hm

set_option maxHeartbeats 600000 in
/-- Jutila page 50, display 2.11. A zero of the numerator removes the pole at zero. -/
private theorem jutila_mellin_shift_task855 {ε a y G B : ℝ}
    (hε : 0 < ε) (ha₁ : -1 + ε ≤ a) (ha₂ : a ≤ -ε)
    (hy : 0 < y) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (hGamma : ∀ w : ℂ, -1 + ε ≤ w.re → w.re ≤ 2 →
      (ε ≤ |w.re| ∨ 1 ≤ |w.im|) →
      ‖Gamma w‖ ≤ (G / ε ^ 4) * (1 + w.im ^ 2)⁻¹ ^ 2)
    (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hzero : F 0 = 0)
    (hFbound : ∀ σ ∈ Icc a 2, ∀ t : ℝ, ‖F ((σ : ℂ) + t * I)‖ ≤ B * (1 + t ^ 2)) :
    mellinInv 2 (fun w => F w * Gamma w) y =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
        (y : ℂ) ^ (-((a : ℂ) + t * I)) * (F ((a : ℂ) + t * I) * Gamma ((a : ℂ) + t * I)) := by
  let g (w : ℂ) := (y : ℂ) ^ (-w) * (dslope F 0 w * Gamma (w + 1))
  have hds : Differentiable ℂ (dslope F 0) :=
    (differentiableOn_univ.mp <| (Complex.differentiableOn_dslope Filter.univ_mem).2
      hF.differentiableOn)
  have hg (w : ℂ) (hw : -1 < w.re) : DifferentiableAt ℂ g w := by
    have hg1 : 0 < (w + 1).re := by simp; linarith
    exact (DifferentiableAt.const_cpow differentiableAt_id.neg
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne'))).mul
      ((hds w).mul ((hasDerivAt_Gamma_of_re_pos hg1).differentiableAt.comp w (by fun_prop)))
  have hge (w : ℂ) (hw : w ≠ 0) :
      g w = (y : ℂ) ^ (-w) * (F w * Gamma w) := by
    dsimp only [g]
    rw [dslope_of_ne _ hw, Gamma_add_one _ hw]
    simp only [slope_def_field, hzero, sub_zero]
    field_simp
  have ha : a ≤ 2 := by linarith
  let C := Icc a (2 : ℝ) ×ˢ Icc (-1 : ℝ) 1
  let Z (p : ℝ × ℝ) := (p.1 : ℂ) + p.2 * I
  have hC : IsCompact C := isCompact_Icc.prod isCompact_Icc
  have hCne : C.Nonempty := ⟨(a, 0), ⟨⟨le_rfl, ha⟩, by norm_num⟩⟩
  have hCcont : ContinuousOn (fun p => ‖g (Z p)‖) C := by
    refine ContinuousOn.norm ?_
    refine fun p hp => ContinuousAt.continuousWithinAt ?_
    have hp₁ : a ≤ p.1 := hp.1.1
    have hZ : ContinuousAt Z p := by dsimp [Z]; fun_prop
    refine (hg (Z p) ?_).continuousAt.comp hZ
    simp [Z]
    linarith
  obtain ⟨p, hp, hmax⟩ := hC.exists_isMaxOn hCne hCcont
  let P := y ^ (-a) + y ^ (-2 : ℝ)
  let Q := P * B * (G / ε ^ 4)
  have hQ : 0 ≤ Q := by dsimp [Q, P]; positivity
  have hpower (σ : ℝ) (hσ : σ ∈ Icc a 2) : y ^ (-σ) ≤ P := by
    rcases le_or_gt 1 y with h | h
    · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith [hσ.1])).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hy.le _))
    · exact (Real.rpow_le_rpow_of_exponent_ge hy h.le (by linarith [hσ.2])).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hy.le _))
  have hbig (t σ : ℝ) (hσ : σ ∈ Icc a 2) (ht : 1 ≤ |t|) :
      ‖g ((σ : ℂ) + t * I)‖ ≤ Q * (1 + t ^ 2)⁻¹ := by
    let w := (σ : ℂ) + t * I
    have hwre : w.re = σ := by simp [w]
    have hwim : w.im = t := by simp [w]
    have hwn : w ≠ 0 := by
      intro he
      rw [he, zero_im] at hwim
      rw [← hwim, abs_zero] at ht
      norm_num at ht
    have hΓ := hGamma w (by rw [hwre]; linarith [hσ.1]) (by simpa [hwre] using hσ.2)
      (Or.inr (by simpa [hwim] using ht))
    change ‖g w‖ ≤ _
    rw [hge w hwn, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re, hwre]
    rw [hwim] at hΓ
    calc
      _ ≤ P * (B * (1 + t ^ 2) * ((G / ε ^ 4) * (1 + t ^ 2)⁻¹ ^ 2)) :=
        mul_le_mul (hpower σ hσ) (mul_le_mul (hFbound σ hσ t) hΓ
          (norm_nonneg _) (by positivity)) (by positivity) (by dsimp [P]; positivity)
      _ = _ := by
        dsimp [Q]
        field_simp
  have hbound (t σ : ℝ) (hσ : σ ∈ Icc a 2) :
      ‖g ((σ : ℂ) + t * I)‖ ≤ (Q + 2 * ‖g (Z p)‖) * (1 + t ^ 2)⁻¹ := by
    rcases le_or_gt 1 |t| with ht | ht
    · exact (hbig t σ hσ ht).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))
    · have hmem : (σ, t) ∈ C := ⟨hσ, abs_le.mp ht.le⟩
      have hm : ‖g ((σ : ℂ) + t * I)‖ ≤ ‖g (Z p)‖ := isMaxOn_iff.mp hmax (σ, t) hmem
      have ht₂ : t ^ 2 ≤ 1 := by
        rw [← sq_abs t]
        simpa using (sq_le_sq₀ (abs_nonneg t) (by norm_num)).2 ht.le
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      calc
        _ ≤ ‖g (Z p)‖ * 2 :=
          mul_le_mul hm (by linarith) (by positivity) (norm_nonneg _)
        _ ≤ _ := by linarith
  have hshift : (∫ t : ℝ, g (2 + t * I)) = ∫ t : ℝ, g ((a : ℂ) + t * I) := by
    simpa only [Complex.ofReal_ofNat] using
      (SplitDecomp488a830.leaf_vertical_shift_holomorphic ha
        (fun w hw => hg w (by linarith [hw.1])) hbound)
  have hside (σ : ℝ) (hσ : σ ≠ 0) (t : ℝ) :
      g ((σ : ℂ) + t * I) = (y : ℂ) ^ (-((σ : ℂ) + t * I)) *
        (F ((σ : ℂ) + t * I) * Gamma ((σ : ℂ) + t * I)) := by
    apply hge
    intro e
    exact hσ (by simpa using congrArg Complex.re e)
  have hright : (∫ t : ℝ, g (2 + t * I)) =
      ∫ t : ℝ, (y : ℂ) ^ (-(2 + t * I)) * (F (2 + t * I) * Gamma (2 + t * I)) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      simpa only [Complex.ofReal_ofNat] using hside 2 (by norm_num) t
  unfold mellinInv
  simp only [Complex.ofReal_ofNat, smul_eq_mul]
  rw [← hright, hshift]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall (hside a (by linarith)))

/-- Jutila page 48, the convexity estimate at real part ε.
The conductor and height are separated from the integration variable. -/
theorem jutila_convexity_left_task855 {ε C Q T τ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hC : 0 ≤ C) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hτ : |τ| ≤ T) (L : ℂ → ℂ)
    (hConv : ∀ u : ℝ, ((ε : ℂ) + u * I) ≠ 1 →
      ‖L ((ε : ℂ) + u * I)‖ ≤ C * ((Q * (|u| + 1)) ^ ((1 - ε) / 2 + ε / 2) +
        1 / ‖(ε : ℂ) + u * I - 1‖))
    (t : ℝ) :
    ‖L ((ε : ℂ) + (τ + t : ℝ) * I)‖ ≤
      5 * C * (Q * T) ^ (1 / 2 : ℝ) * (1 + t ^ 2) := by
  let s := (ε : ℂ) + (τ + t : ℝ) * I
  have hsre : s.re = ε := by simp [s]
  have hsne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre, one_re] at this
    linarith
  have hd : 1 / 2 ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    rw [sub_re, hsre, one_re, abs_of_nonpos (by linarith)] at h
    linarith
  have hr : 1 / ‖s - 1‖ ≤ 2 := by
    apply (div_le_iff₀ (by linarith)).mpr
    linarith
  have hqt : 1 ≤ Q * T := by nlinarith
  have hbase : Q * (|τ + t| + 1) ≤ (Q * T) * (|t| + 2) := by
    have u : |τ + t| ≤ T + |t| := (abs_add_le _ _).trans (add_le_add hτ le_rfl)
    have v : |t| + 1 ≤ T * (|t| + 1) := le_mul_of_one_le_left (by positivity) hT
    have h : |τ + t| + 1 ≤ T * (|t| + 2) := by linarith
    calc
      _ ≤ Q * (T * (|t| + 2)) := mul_le_mul_of_nonneg_left h (by linarith)
      _ = _ := by ring
  have hz : (|t| + 2) ^ (1 / 2 : ℝ) ≤ 3 * (1 + t ^ 2) := by
    have h₀ : (|t| + 2) ^ (1 / 2 : ℝ) ≤ |t| + 2 :=
      Real.rpow_le_self_of_one_le (by linarith [abs_nonneg t]) (by norm_num)
    refine h₀.trans ?_
    nlinarith [sq_nonneg (|t| - 1), sq_abs t]
  have he := hConv (τ + t) hsne
  rw [show (1 - ε) / 2 + ε / 2 = (1 / 2 : ℝ) by ring] at he
  change ‖L s‖ ≤ _ at he ⊢
  refine he.trans ?_
  have hpow :
      (Q * (|τ + t| + 1)) ^ (1 / 2 : ℝ) ≤ (Q * T) ^ (1 / 2 : ℝ) * (3 * (1 + t ^ 2)) := by
    refine (Real.rpow_le_rpow (by positivity) hbase (by norm_num)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hcoeff : 1 ≤ (Q * T) ^ (1 / 2 : ℝ) * (1 + t ^ 2) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hqt (by norm_num))
      (by linarith [sq_nonneg t])
  calc
    _ ≤ C * ((Q * T) ^ (1 / 2 : ℝ) * (3 * (1 + t ^ 2)) + 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hpow hr) hC
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left hcoeff (show 0 ≤ 2 * C by positivity)
      linarith

/-- Jutila page 50, display 2.11. Integrate the shifted Gamma envelope. -/
private theorem jutila_mellin_left_integral_task855 {ε a y G L : ℝ} (hε : 0 < ε) (ha₁ : -1 + ε ≤ a)
    (ha₂ : a ≤ -ε) (hy : 0 < y) (hG : 0 < G) (hL : 0 ≤ L)
    (F : ℂ → ℂ)
    (hLeft : ∀ t : ℝ, ‖F ((a : ℂ) + t * I)‖ ≤ L * (1 + t ^ 2))
    (hGamma : ∀ w : ℂ, -1 + ε ≤ w.re → w.re ≤ 2 →
      (ε ≤ |w.re| ∨ 1 ≤ |w.im|) →
      ‖Gamma w‖ ≤ (G / ε ^ 4) * (1 + w.im ^ 2)⁻¹ ^ 2) :
    ‖(1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, (y : ℂ) ^ (-((a : ℂ) + t * I)) *
        (F ((a : ℂ) + t * I) * Gamma ((a : ℂ) + t * I))‖ ≤ (G / ε ^ 4) * L * y ^ (-a) := by
  let A := (G / ε ^ 4) * L * y ^ (-a)
  let w (t : ℝ) : ℂ := (a : ℂ) + t * I
  have hr (t : ℝ) : (w t).re = a := by simp [w]
  have hi (t : ℝ) : (w t).im = t := by simp [w]
  have hbound (t : ℝ) : ‖(y : ℂ) ^ (-w t) * (F (w t) * Gamma (w t))‖ ≤ A * (1 + t ^ 2)⁻¹ := by
    have hΓ := hGamma (w t) (by simpa [hr] using ha₁) (by rw [hr]; linarith)
      (Or.inl (by rw [hr, abs_of_neg (by linarith)]; linarith))
    rw [hi] at hΓ
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy, neg_re, hr]
    calc
      _ ≤ y ^ (-a) * (L * (1 + t ^ 2) * ((G / ε ^ 4) * (1 + t ^ 2)⁻¹ ^ 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (hLeft t) hΓ (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by
        dsimp [A]
        field_simp
  have hI := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul A)
    (Filter.Eventually.of_forall hbound)
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hI
  change ‖(1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, (y : ℂ) ^ (-w t) *
      (F (w t) * Gamma (w t))‖ ≤ A
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ 1 / (2 * Real.pi) * (A * Real.pi) := mul_le_mul_of_nonneg_left hI (by positivity)
    _ = A / 2 := by field_simp [Real.pi_ne_zero]
    _ ≤ A := by
      have hA : 0 ≤ A := by dsimp [A]; positivity
      linarith

/-- Jutila page 50, display 2.11. Shift the normalized Mellin integral across the removable pole.
The growth bound on the left edge controls the integral by a constant depending only on ε. -/
theorem jutila_smoothed_dirichlet_bound_task855 {ε : ℝ} (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a y B L : ℝ},
      -1 + ε ≤ a → a ≤ -ε → 0 < y → 0 ≤ B → 0 ≤ L →
      ∀ F : ℂ → ℂ, Differentiable ℂ F → F 0 = 0 →
      (∀ σ ∈ Icc a 2, ∀ t : ℝ, ‖F ((σ : ℂ) + t * I)‖ ≤ B * (1 + t ^ 2)) →
      (∀ t : ℝ, ‖F ((a : ℂ) + t * I)‖ ≤ L * (1 + t ^ 2)) →
      ‖mellinInv 2 (fun w => F w * Gamma w) y‖ ≤ C * L * y ^ (-a) := by
  obtain ⟨G, hG, hstrip⟩ := Decomp560a.Gamma_bounded_on_positive_strip
    (a := 3) (b := 6) (by norm_num) (by norm_num)
  refine ⟨G / ε ^ 4, by positivity, ?_⟩
  intro a y B L ha₁ ha₂ hy hB hL F hF hzero hFbound hLeft
  have hGamma (w : ℂ) (hw₁ : -1 + ε ≤ w.re) (hw₂ : w.re ≤ 2)
      (hw : ε ≤ |w.re| ∨ 1 ≤ |w.im|) :
      ‖Gamma w‖ ≤ (G / ε ^ 4) * (1 + w.im ^ 2)⁻¹ ^ 2 :=
    jutila_gamma_decay_task855 hε hε₂ hstrip w hw₁ hw₂ hw
  rw [jutila_mellin_shift_task855 hε ha₁ ha₂ hy hG.le hB hGamma F hF hzero hFbound]
  exact jutila_mellin_left_integral_task855 hε ha₁ ha₂ hy hG hL F hLeft hGamma

#print axioms jutila_mellin_right_task855
#print axioms jutila_gamma_decay_task855
#print axioms jutila_mellin_shift_task855
#print axioms jutila_convexity_left_task855
#print axioms jutila_mellin_left_integral_task855
#print axioms jutila_smoothed_dirichlet_bound_task855

end LeanLab.LPZ2007
