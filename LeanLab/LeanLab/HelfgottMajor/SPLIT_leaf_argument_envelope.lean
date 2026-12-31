import LeanLab.HelfgottMajor.DecompF8490

/-!
# Height split of the sharper explicit argument envelope

This file splits the sealed leaf `DecompF8490.leaf_argument_envelope` into four height ranges.
The conclusion is the same explicit envelope on each strictly shorter range: the low range below
the first zero height, the finite-height range, the intermediate finite-height range, and the
unbounded high range. Each leaf is an OPEN estimate on its own range; the assembly
`leaf_argument_envelope_split` combines them by cases on the real height `T`.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8490
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex

private theorem book_identity_all_height_h6n4 (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    LeanLab.HelfgottMajor.ZeroCount1623.bookCount χ T =
      LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi + 1 + zetaS T := by
  have hcount := LeanLab.HelfgottMajor.BookContour756.xi_path_counts χ hT hord
  rw [LeanLab.HelfgottMajor.BookPath756.xi_path_im hT hord] at hcount
  let G : ℝ := ∫ t in (0 : ℝ)..T, (logDeriv Complex.Gamma (1 / 4 + (t / 2 : ℝ) * I)).re / 2
  let A : ℝ := ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
    ∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im
  change Real.pi - T / 2 * Real.log Real.pi + G + A =
    Real.pi * LeanLab.HelfgottMajor.ZeroCount1623.bookCount χ T at hcount
  have hθ : LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T = G - T / 2 * Real.log Real.pi := rfl
  have hA : Real.pi * zetaS T = A := by
    change Real.pi * (A / Real.pi) = A
    field_simp
  have key : Real.pi * LeanLab.HelfgottMajor.ZeroCount1623.bookCount χ T =
      Real.pi * (LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi + 1 + zetaS T) := by
    rw [← hcount, hθ]
    have hrhs : Real.pi * ((G - T / 2 * Real.log Real.pi) / Real.pi + 1 + zetaS T) =
        G - T / 2 * Real.log Real.pi + Real.pi + A := by
      rw [← hA]
      field_simp [Real.pi_ne_zero]
    rw [hrhs]
    ring
  exact mul_left_cancel₀ Real.pi_ne_zero key

private lemma zeta_ne_zero_pos_le_fourteen_h6n4 {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him0 : 0 < ρ.im) (him : ρ.im ≤ 14) : False := by
  by_cases h1im : ρ.im ≤ 1
  · exact LeanLab.HelfgottMajor.Feed1122ZetaLowBox.riemannZeta_ne_zero_lowbox ρ h0 h1 him0 h1im hz
  · have hgt1 : 1 < ρ.im := lt_of_not_ge h1im
    by_cases h4 : ρ.im ≤ 4
    · exact LeanLab.HelfgottMajor.Feed1122ZetaEM4.riemannZeta_ne_zero_one_four ρ h0 h1 hgt1 h4 hz
    · have hgt4 : 4 < ρ.im := lt_of_not_ge h4
      have hgt14 := LeanLab.HelfgottMajor.Feed1122ZetaEM4.zeta_zero_free_four_fourteen
        ρ hz h0 h1 hgt4
      linarith

private theorem book_count_zero_le_fourteen_h6n4 (χ : DirichletCharacter ℂ 1) {T : ℝ}
    (hT : T ≤ 14) :
    LeanLab.HelfgottMajor.ZeroCount1623.bookCount χ T = 0 := by
  unfold LeanLab.HelfgottMajor.ZeroCount1623.bookCount
  apply Finset.sum_eq_zero
  intro ρ hρ
  rw [Finset.mem_filter] at hρ
  obtain ⟨hρmem, hnonneg⟩ := hρ
  obtain ⟨hzL, hre0, hre1, himabs⟩ :=
    (LeanLab.HelfgottMajor.ZeroCount1623.stripZeros_finite χ T).mem_toFinset.mp hρmem
  rw [DirichletCharacter.LFunction_modOne_eq] at hzL
  have hTle : |ρ.im| ≤ 14 := himabs.trans hT
  rcases lt_trichotomy ρ.im 0 with hneg | hzero | hpos
  · have hconjz : riemannZeta (starRingEnd ℂ ρ) = 0 := by
      rw [riemannZeta_conj, hzL, map_zero]
    have hc0 : 0 < (starRingEnd ℂ ρ).re := by simpa using hre0
    have hc1 : (starRingEnd ℂ ρ).re < 1 := by simpa using hre1
    have hcpos : 0 < (starRingEnd ℂ ρ).im := by simpa using (neg_pos.mpr hneg)
    have hcabs : (starRingEnd ℂ ρ).im ≤ 14 := by
      have hge : -ρ.im ≤ 14 := by
        rw [show -ρ.im = |ρ.im| by rw [abs_of_neg hneg]]
        exact hTle
      simpa using hge
    exact (zeta_ne_zero_pos_le_fourteen_h6n4 hconjz hc0 hc1 hcpos hcabs).elim
  · have hρeq : ρ = (ρ.re : ℂ) := Complex.ext (by simp) (by simp [hzero])
    have hzreal : riemannZeta ρ.re = 0 := by
      have h := hzL
      rw [hρeq] at h
      simpa using h
    exact absurd hzreal (LeanLab.HelfgottMajor.ZetaRealSegment1123.zeta_ne_zero_of_real hre0 hre1)
  · have hle : ρ.im ≤ 14 := by
      have := hTle
      rwa [abs_of_pos hpos] at this
    exact (zeta_ne_zero_pos_le_fourteen_h6n4 hzL hre0 hre1 hpos hle).elim

private lemma exp_two_pi_sub_one_ge_h6n4 {u : ℝ} (hu : 0 < u) :
    2 * Real.pi * u * Real.exp (Real.pi * u) ≤ Real.exp (2 * Real.pi * u) - 1 := by
  have hpi := Real.pi_pos
  have hsinh : Real.pi * u ≤ Real.sinh (Real.pi * u) := by
    exact le_of_lt (Real.self_lt_sinh_iff.mpr (mul_pos hpi hu))
  have h1 : Real.exp (Real.pi * u) * Real.exp (-(Real.pi * u)) = 1 := by
    rw [← Real.exp_add]
    simp
  have h2 : Real.exp (2 * Real.pi * u) =
      Real.exp (Real.pi * u) * Real.exp (Real.pi * u) := by
    rw [show 2 * Real.pi * u = Real.pi * u + Real.pi * u by ring, Real.exp_add]
  have hden : Real.exp (2 * Real.pi * u) - 1 =
      2 * Real.exp (Real.pi * u) * Real.sinh (Real.pi * u) := by
    rw [h2]
    calc Real.exp (Real.pi * u) * Real.exp (Real.pi * u) - 1
        = Real.exp (Real.pi * u) * Real.exp (Real.pi * u) -
            Real.exp (Real.pi * u) * Real.exp (-(Real.pi * u)) := by rw [h1]
      _ = 2 * Real.exp (Real.pi * u) * Real.sinh (Real.pi * u) := by
          rw [Real.sinh_eq]
          ring
  rw [hden]
  have hpos : 0 < 2 * Real.exp (Real.pi * u) := by positivity
  have hm := mul_le_mul_of_nonneg_left hsinh hpos.le
  linarith

private lemma binet_kernel_integral_le_h6n4 :
    (∫ u : ℝ in Set.Ioi (0 : ℝ), u / (Real.exp (2 * Real.pi * u) - 1)) ≤
      1 / (2 * Real.pi ^ 2) := by
  have hpi := Real.pi_pos
  have hpt : ∀ u : ℝ, 0 < u →
      u / (Real.exp (2 * Real.pi * u) - 1) ≤
        (1 / (2 * Real.pi)) * Real.exp ((-Real.pi) * u) := by
    intro u hu
    have hden_pos : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h1 : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hden_ge := exp_two_pi_sub_one_ge_h6n4 hu
    have hfac_pos : 0 < (1 / (2 * Real.pi)) * Real.exp ((-Real.pi) * u) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hden_ge hfac_pos.le
    have heq : ((1 / (2 * Real.pi)) * Real.exp ((-Real.pi) * u)) *
        (2 * Real.pi * u * Real.exp (Real.pi * u)) = u := by
      have hexp : Real.exp (-(Real.pi * u)) * Real.exp (Real.pi * u) = 1 := by
        rw [← Real.exp_add, show -(Real.pi * u) + Real.pi * u = 0 by ring, Real.exp_zero]
      field_simp [hpi.ne', hu.ne']
      rw [hexp]
    rw [heq] at hmul
    rw [div_le_iff₀ hden_pos]
    exact hmul
  let g : ℝ → ℝ := fun u => (1 / (2 * Real.pi)) * Real.exp ((-Real.pi) * u)
  have hint_g : MeasureTheory.Integrable g (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := Real.pi) hpi
    have h2 := h.const_mul (1 / (2 * Real.pi))
    simpa [g, mul_assoc, mul_comm, mul_left_comm] using h2
  have hmono : (∫ u : ℝ in Set.Ioi (0 : ℝ),
      u / (Real.exp (2 * Real.pi * u) - 1)) ≤ ∫ u : ℝ in Set.Ioi (0 : ℝ), g u := by
    refine MeasureTheory.integral_mono_of_nonneg ?_ hint_g ?_
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 ?_
      exact Filter.Eventually.of_forall fun u hu => by
        have hu0 : 0 < u := hu
        have h1 : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
        exact div_nonneg hu0.le (by linarith : 0 ≤ Real.exp (2 * Real.pi * u) - 1)
    · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 ?_
      exact Filter.Eventually.of_forall fun u hu => hpt u hu
  have hgval : (∫ u : ℝ in Set.Ioi (0 : ℝ), g u) = 1 / (2 * Real.pi ^ 2) := by
    dsimp [g]
    rw [MeasureTheory.integral_const_mul]
    have hInt := integral_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (0 : ℝ)
    rw [hInt]
    have hzero : (-Real.pi) * (0 : ℝ) = 0 := by ring
    rw [hzero, Real.exp_zero]
    field_simp [hpi.ne']
  linarith [hmono, hgval]

private lemma digamma_re_squeeze_h6n4 {T : ℝ} (hT0 : 0 < T) :
    Real.log (T / 2) - 1 / (8 * (T ^ 2 / 4 + 1 / 16)) - 4 / (Real.pi ^ 2 * T)
        ≤ (Complex.digamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re ∧
      (Complex.digamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re
        ≤ Real.log (T / 2) + 1 / (8 * T ^ 2) + 4 / (Real.pi ^ 2 * T) := by
  have hpi := Real.pi_pos
  let z : ℂ := (1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I
  have hzre : 0 < z.re := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    simp [z] at h1
  have hbinet := LeanLab.HelfgottMajor.Prep1122BinetSplit.binet_formula z hzre
  let F : ℝ → ℂ := fun u =>
    (u : ℂ) / (((u : ℂ) ^ 2 + z ^ 2) * ((((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1))
  have hz2_im : (z ^ 2).im = T / 4 := by
    rw [show z = ((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I by simp [z]]
    simp [sq, Complex.mul_im, Complex.mul_re]
    ring
  have hnormF : ∀ u : ℝ, 0 < u →
      ‖F u‖ ≤ (2 / (Real.pi * T)) * Real.exp ((-Real.pi) * u) := by
    intro u hu
    have hE_pos : 0 < Real.exp (2 * Real.pi * u) - 1 := by
      have h1 : 1 < Real.exp (2 * Real.pi * u) := Real.one_lt_exp_iff.mpr (by positivity)
      linarith
    have hE_norm : ‖(((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1‖ =
        Real.exp (2 * Real.pi * u) - 1 := by
      rw [show (((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1 =
          (((Real.exp (2 * Real.pi * u) - 1 : ℝ)) : ℂ) by push_cast; ring]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE_pos]
    have himsum : (((u : ℂ) ^ 2 + z ^ 2)).im = T / 4 := by
      have h1 : (((u : ℂ) ^ 2)).im = 0 := by
        rw [sq, Complex.mul_im]
        simp
      rw [Complex.add_im, h1, hz2_im, zero_add]
    have hden_ge : T / 4 ≤ ‖(u : ℂ) ^ 2 + z ^ 2‖ := by
      have h := Complex.abs_im_le_norm ((u : ℂ) ^ 2 + z ^ 2)
      rw [himsum, abs_of_pos (by positivity : 0 < T / 4)] at h
      exact h
    have hE_ge : 2 * Real.pi * u * Real.exp (Real.pi * u) ≤
        ‖(((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1‖ := by
      rw [hE_norm]
      exact exp_two_pi_sub_one_ge_h6n4 hu
    have hden_prod : (T / 4) * (2 * Real.pi * u * Real.exp (Real.pi * u)) ≤
        ‖(u : ℂ) ^ 2 + z ^ 2‖ * ‖(((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1‖ :=
      mul_le_mul hden_ge hE_ge (by positivity) (norm_nonneg _)
    have hden_pos : 0 < ‖(u : ℂ) ^ 2 + z ^ 2‖ *
        ‖(((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1‖ := by
      have hpos2 : 0 < (T / 4) * (2 * Real.pi * u * Real.exp (Real.pi * u)) := by positivity
      linarith
    have hnormF_eq : ‖F u‖ = u / (‖(u : ℂ) ^ 2 + z ^ 2‖ *
        ‖(((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1‖) := by
      simp [F, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    rw [hnormF_eq]
    calc u / (‖(u : ℂ) ^ 2 + z ^ 2‖ * ‖(((Real.exp (2 * Real.pi * u)) : ℝ) : ℂ) - 1‖)
        ≤ u / ((T / 4) * (2 * Real.pi * u * Real.exp (Real.pi * u))) := by
          exact div_le_div_of_nonneg_left hu.le (by positivity) hden_prod
      _ = (2 / (Real.pi * T)) * Real.exp ((-Real.pi) * u) := by
          rw [show (-Real.pi) * u = -(Real.pi * u) by ring, Real.exp_neg]
          field_simp [hpi.ne', hT0.ne', hu.ne']
          ring
  have hint_g : MeasureTheory.Integrable
      (fun u : ℝ => (2 / (Real.pi * T)) * Real.exp ((-Real.pi) * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have h := exp_neg_integrableOn_Ioi (a := (0 : ℝ)) (b := Real.pi) hpi
    have h2 := h.const_mul (2 / (Real.pi * T))
    simpa [mul_assoc, mul_comm, mul_left_comm] using h2
  have hJnorm : ‖∫ u : ℝ in Set.Ioi (0 : ℝ), F u‖ ≤ 2 / (Real.pi ^ 2 * T) := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (μ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) F
    have hmono : (∫ u : ℝ in Set.Ioi (0 : ℝ), ‖F u‖) ≤
        ∫ u : ℝ in Set.Ioi (0 : ℝ), (2 / (Real.pi * T)) * Real.exp ((-Real.pi) * u) := by
      refine MeasureTheory.integral_mono_of_nonneg ?_ hint_g ?_
      · exact Filter.Eventually.of_forall fun u => norm_nonneg _
      · refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioi).2 ?_
        exact Filter.Eventually.of_forall fun u hu => hnormF u hu
    have hgval : (∫ u : ℝ in Set.Ioi (0 : ℝ),
          (2 / (Real.pi * T)) * Real.exp ((-Real.pi) * u)) = 2 / (Real.pi ^ 2 * T) := by
      rw [MeasureTheory.integral_const_mul]
      have hInt := integral_exp_mul_Ioi (a := -Real.pi) (by linarith : -Real.pi < 0) (0 : ℝ)
      rw [hInt]
      have hzero : (-Real.pi) * (0 : ℝ) = 0 := by ring
      rw [hzero, Real.exp_zero]
      field_simp [hpi.ne', hT0.ne']
    linarith [h1, hmono, hgval]
  have hJ_re : |2 * (∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re| ≤ 4 / (Real.pi ^ 2 * T) := by
    have hre : |(∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re| ≤
        ‖∫ u : ℝ in Set.Ioi (0 : ℝ), F u‖ := Complex.abs_re_le_norm _
    calc |2 * (∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re|
        = 2 * |(∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * ‖∫ u : ℝ in Set.Ioi (0 : ℝ), F u‖ := by gcongr
      _ ≤ 2 * (2 / (Real.pi ^ 2 * T)) := by gcongr
      _ = 4 / (Real.pi ^ 2 * T) := by ring
  have hinvre : (1 / (2 * z)).re = 1 / (8 * (T ^ 2 / 4 + 1 / 16)) := by
    have h2 : (1 / (2 * z)) = (1 / 2 : ℂ) * z⁻¹ := by
      field_simp [hz_ne]
    rw [h2, Complex.mul_re, Complex.inv_re, Complex.normSq_apply]
    simp [z]
    ring
  have hdig : (Complex.digamma z).re =
      Real.log ‖z‖ - 1 / (8 * (T ^ 2 / 4 + 1 / 16)) -
        2 * (∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re := by
    calc (Complex.digamma z).re
        = (Complex.log z - 1 / (2 * z) -
            (2 : ℂ) * ∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re := by rw [hbinet]
      _ = (Complex.log z).re - (1 / (2 * z)).re -
            2 * (∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re := by
            simp [Complex.sub_re, Complex.mul_re]
      _ = _ := by rw [Complex.log_re, hinvre]
  have hnorm_sq : ‖z‖ ^ 2 = T ^ 2 / 4 + 1 / 16 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [z]
    ring
  have hlog_eq : Real.log ‖z‖ = Real.log (T / 2) +
      (1 / 2) * Real.log (1 + 1 / (4 * T ^ 2)) := by
    have hTne : T ≠ 0 := ne_of_gt hT0
    have hq : ‖z‖ ^ 2 = (T / 2) ^ 2 * (1 + 1 / (4 * T ^ 2)) := by
      rw [hnorm_sq]
      field_simp [hTne]
      ring
    have hpos1 : 0 < (T / 2) ^ 2 := by positivity
    have hpos2 : 0 < 1 + 1 / (4 * T ^ 2) := by positivity
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    calc Real.log ‖z‖ = (1 / 2) * Real.log (‖z‖ ^ 2) := by
          rw [Real.log_pow]
          ring
      _ = (1 / 2) * Real.log ((T / 2) ^ 2 * (1 + 1 / (4 * T ^ 2))) := by rw [hq]
      _ = (1 / 2) * (Real.log ((T / 2) ^ 2) +
            Real.log (1 + 1 / (4 * T ^ 2))) := by
          rw [Real.log_mul (ne_of_gt hpos1) (ne_of_gt hpos2)]
      _ = Real.log (T / 2) + (1 / 2) * Real.log (1 + 1 / (4 * T ^ 2)) := by
          rw [Real.log_pow]
          ring
  have hlog_ge : Real.log (T / 2) ≤ Real.log ‖z‖ := by
    rw [hlog_eq]
    have hnn : 0 ≤ Real.log (1 + 1 / (4 * T ^ 2)) :=
      Real.log_nonneg (by norm_num; positivity)
    linarith
  have hlog_le : Real.log ‖z‖ ≤ Real.log (T / 2) + 1 / (8 * T ^ 2) := by
    rw [hlog_eq]
    have hx : (1 / 2) * Real.log (1 + 1 / (4 * T ^ 2)) ≤ 1 / (8 * T ^ 2) := by
      have h := Real.log_le_sub_one_of_pos
        (x := 1 + 1 / (4 * T ^ 2)) (by positivity)
      have hone : 1 / (8 * T ^ 2) = (1 / 2) * (1 / (4 * T ^ 2)) := by ring
      rw [hone]
      nlinarith
    linarith
  have hJabs := abs_le.mp hJ_re
  dsimp only [z] at hdig hlog_ge hlog_le
  constructor
  · linarith [hdig, hlog_ge, hJabs.2]
  · have hJup : -(2 * (∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re) ≤
        4 / (Real.pi ^ 2 * T) := by
      have h := neg_le_neg hJabs.1
      rw [neg_neg] at h
      exact h
    have hsum : Real.log ‖(1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I‖ -
        2 * (∫ u : ℝ in Set.Ioi (0 : ℝ), F u).re ≤
        Real.log (T / 2) + 1 / (8 * T ^ 2) + 4 / (Real.pi ^ 2 * T) := by
      linarith [hlog_le, hJup]
    have hinv_nn : 0 ≤ 1 / (8 * (T ^ 2 / 4 + 1 / 16)) := by positivity
    rw [hdig]
    linarith [hsum, hinv_nn]

private lemma log_pi_bounds_h6n4 :
    (1.14 : ℝ) ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 1.16 := by
  have hpos := Real.pi_pos
  have hgt := Real.pi_gt_d4
  have hlt := Real.pi_lt_d4
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have hmul : Real.log Real.pi = Real.log 3 + Real.log (Real.pi / 3) := by
    calc Real.log Real.pi = Real.log (3 * (Real.pi / 3)) := by
          congr 1
          ring
      _ = Real.log 3 + Real.log (Real.pi / 3) :=
          Real.log_mul (by norm_num) (by positivity : Real.pi / 3 ≠ 0)
  have hlow_inv : 1 - 1 / (Real.pi / 3) ≤ Real.log (Real.pi / 3) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < Real.pi / 3))
    rw [Real.log_inv] at h
    have hinv : (Real.pi / 3)⁻¹ = 3 / Real.pi := by field_simp [hpos.ne']
    rw [hinv] at h
    linarith
  have h3pi : 3 / Real.pi ≤ 0.955 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hup : Real.log (Real.pi / 3) ≤ Real.pi / 3 - 1 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < Real.pi / 3)
    linarith
  constructor
  · linarith
  · have hpi3 : Real.pi / 3 ≤ 1.0472 := by linarith
    linarith

private lemma log_pi_half_bounds_h6n4 :
    (0.57 : ℝ) ≤ Real.log Real.pi / 2 ∧ Real.log Real.pi / 2 ≤ 0.58 := by
  have h := log_pi_bounds_h6n4
  constructor <;> linarith

private lemma log_half_bounds_mid_h6n4 {T : ℝ} (hTe : Real.exp 1 ≤ T) (hT7 : T ≤ 7) :
    (0.306 : ℝ) ≤ Real.log (T / 2) ∧ Real.log (T / 2) ≤ 1.266 := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  constructor
  · rw [Real.log_div hT0.ne' (by norm_num)]
    have hlogT : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact hTe
    have h2 := Real.log_two_lt_d9
    linarith
  · have hle : T / 2 ≤ 7 / 2 := by linarith
    have hlog_le := Real.log_le_log (by positivity : 0 < T / 2) hle
    have h72 : Real.log (7 / 2) = Real.log 3 + Real.log (7 / 6) := by
      rw [show (7 / 2 : ℝ) = 3 * (7 / 6) by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]
    have h76 : Real.log (7 / 6) ≤ 1 / 6 := by
      have h := Real.log_le_sub_one_of_pos (x := (7 / 6 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    have h3 := Real.log_three_lt_d9
    linarith

private lemma log_half_bounds_high_h6n4 {T : ℝ} (hT7 : 7 ≤ T) (hT14 : T ≤ 14) :
    (1.241 : ℝ) ≤ Real.log (T / 2) ∧ Real.log (T / 2) ≤ 1.959 := by
  have h72 : Real.log (7 / 2) = Real.log 3 + Real.log (7 / 6) := by
    rw [show (7 / 2 : ℝ) = 3 * (7 / 6) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  constructor
  · have hle : (7 / 2 : ℝ) ≤ T / 2 := by linarith
    have hlog_le := Real.log_le_log (by norm_num : (0 : ℝ) < 7 / 2) hle
    have h76 : (1 / 7 : ℝ) ≤ Real.log (7 / 6) := by
      have h := Real.log_le_sub_one_of_pos (x := (6 / 7 : ℝ)) (by norm_num)
      rw [show (6 / 7 : ℝ) = (7 / 6)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have h3 := Real.log_three_gt_d9
    linarith
  · have hle : T / 2 ≤ 7 := by linarith
    have hlog_le := Real.log_le_log (by positivity : 0 < T / 2) hle
    have h7 : Real.log 7 = Real.log 2 + Real.log 3 + Real.log (7 / 6) := by
      calc Real.log 7 = Real.log (2 * (7 / 2)) := by
            congr 1
            norm_num
        _ = Real.log 2 + Real.log (7 / 2) :=
            Real.log_mul (by norm_num) (by norm_num)
        _ = Real.log 2 + Real.log 3 + Real.log (7 / 6) := by rw [h72]; ring
    have h76 : Real.log (7 / 6) ≤ 1 / 6 := by
      have h := Real.log_le_sub_one_of_pos (x := (7 / 6 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    have h2u := Real.log_two_lt_d9
    have h3u := Real.log_three_lt_d9
    linarith

private lemma theta_fourteen_bounds_h6n4 :
    (-2 : ℝ) ≤ LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta 14 ∧
      LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta 14 ≤ -1.6 := by
  have hs := LeanLab.HelfgottMajor.BookZeroS1127b.theta_stirling (T := (14 : ℝ)) (by norm_num)
  have habs := abs_le.mp hs
  have hlog_pi := log_pi_bounds_h6n4
  have hlog14 : Real.log (14 : ℝ) =
      2 * Real.log 2 + Real.log 3 + Real.log (7 / 6) := by
    rw [show (14 : ℝ) = 2 * 2 * 3 * (7 / 6) by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  have h14_up : Real.log (14 : ℝ) ≤ 2.6516 := by
    rw [hlog14]
    have h76 : Real.log (7 / 6) ≤ 1 / 6 := by
      have h := Real.log_le_sub_one_of_pos (x := (7 / 6 : ℝ)) (by norm_num)
      norm_num at h
      exact h
    have h2u := Real.log_two_lt_d9
    have h3u := Real.log_three_lt_d9
    linarith
  have h14_lo : (2.627 : ℝ) ≤ Real.log (14 : ℝ) := by
    rw [hlog14]
    have h76 : (1 / 7 : ℝ) ≤ Real.log (7 / 6) := by
      have h := Real.log_le_sub_one_of_pos (x := (6 / 7 : ℝ)) (by norm_num)
      rw [show (6 / 7 : ℝ) = (7 / 6)⁻¹ by norm_num, Real.log_inv] at h
      linarith
    have h2l := Real.log_two_gt_d9
    have h3l := Real.log_three_gt_d9
    linarith
  have hlog14half : Real.log (14 / (2 * Real.pi)) =
      Real.log 14 - Real.log 2 - Real.log Real.pi := by
    rw [Real.log_div (by norm_num) (by positivity : (2 * Real.pi : ℝ) ≠ 0),
      Real.log_mul (by norm_num) (Real.pi_pos.ne')]
    ring
  have hpi8_lo : (0.3926 : ℝ) ≤ Real.pi / 8 := by linarith [Real.pi_gt_d4]
  have hpi8_up : Real.pi / 8 ≤ 0.3927 := by linarith [Real.pi_lt_d4]
  have h2l := Real.log_two_gt_d9
  have h3l := Real.log_three_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3u := Real.log_three_lt_d9
  have hpil : (1.14 : ℝ) ≤ Real.log Real.pi := hlog_pi.1
  have hpih : Real.log Real.pi ≤ 1.16 := hlog_pi.2
  have hmain_lo : (-1.98 : ℝ) ≤
      7 * (Real.log 14 - Real.log 2 - Real.log Real.pi) - 7 - Real.pi / 8 := by
    rw [hlog14half] at *
    linarith
  have hmain_up :
      7 * (Real.log 14 - Real.log 2 - Real.log Real.pi) - 7 - Real.pi / 8 ≤ -1.65 := by
    linarith
  have hsmall : 0.002 / (14 : ℝ) ^ 3 ≤ 0.000001 := by norm_num
  have hrec : (1 / (48 * (14 : ℝ)) : ℝ) = 1 / 672 := by norm_num
  rw [hrec] at habs
  constructor <;> linarith [habs.1, habs.2, hsmall, hmain_lo, hmain_up]

private lemma theta_deriv_mid_bounds_h6n4 {T : ℝ} (hTe : Real.exp 1 ≤ T) (hT7 : T ≤ 7) :
    -(0.55 : ℝ) ≤ deriv LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T ∧
      deriv LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T ≤ 0.16 := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  have hder := LeanLab.HelfgottMajor.BookZeroS1127c.theta_hasDerivAt T
  rw [hder.deriv]
  have hsq := digamma_re_squeeze_h6n4 hT0
  have hdig : (logDeriv Complex.Gamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re =
      (Complex.digamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re := rfl
  rw [hdig]
  have hlogb := log_half_bounds_mid_h6n4 hTe hT7
  have hpib := log_pi_half_bounds_h6n4
  have hTge27 : (2.7 : ℝ) ≤ T := by linarith [Real.exp_one_gt_d9, hTe]
  have hT2 : (7.29 : ℝ) ≤ T ^ 2 := by nlinarith
  have hq : (1.8 : ℝ) ≤ T ^ 2 / 4 + 1 / 16 := by nlinarith
  have hpi2 : (9.8 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hinv_le : 1 / (8 * (T ^ 2 / 4 + 1 / 16)) ≤ 0.072 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have herr_le : 4 / (Real.pi ^ 2 * T) ≤ 0.16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsmall : 1 / (8 * T ^ 2) ≤ 0.018 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · linarith [hsq.1, hlogb.1, hinv_le, herr_le, hpib.2]
  · linarith [hsq.2, hlogb.2, hsmall, herr_le, hpib.1]

private lemma theta_deriv_high_bounds_h6n4 {T : ℝ} (hT7 : 7 ≤ T) (hT14 : T ≤ 14) :
    -(0.15 : ℝ) ≤ deriv LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T ∧
      deriv LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T ≤ 0.45 := by
  have hT0 : 0 < T := by linarith
  have hder := LeanLab.HelfgottMajor.BookZeroS1127c.theta_hasDerivAt T
  rw [hder.deriv]
  have hsq := digamma_re_squeeze_h6n4 hT0
  have hdig : (logDeriv Complex.Gamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re =
      (Complex.digamma ((1 / 4 : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re := rfl
  rw [hdig]
  have hlogb := log_half_bounds_high_h6n4 hT7 hT14
  have hpib := log_pi_half_bounds_h6n4
  have hq : (12.25 : ℝ) ≤ T ^ 2 / 4 + 1 / 16 := by nlinarith
  have hpi2 : (9.8 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hinv_le : 1 / (8 * (T ^ 2 / 4 + 1 / 16)) ≤ 0.011 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have herr_le : 4 / (Real.pi ^ 2 * T) ≤ 0.06 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsmall : 1 / (8 * T ^ 2) ≤ 0.0026 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  constructor
  · linarith [hsq.1, hlogb.1, hinv_le, herr_le, hpib.2]
  · linarith [hsq.2, hlogb.2, hsmall, herr_le, hpib.1]

private lemma theta_sub_bounds_Icc_h6n4 {a b lo hi : ℝ} (_hab : a ≤ b)
    (hlo : ∀ t ∈ Set.Icc a b, lo ≤ deriv LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta t)
    (hhi : ∀ t ∈ Set.Icc a b, deriv LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta t ≤ hi) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y →
      lo * (y - x) ≤
          LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta y -
            LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta x ∧
        LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta y -
            LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta x ≤ hi * (y - x) := by
  have hdiff : Differentiable ℝ LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta :=
    fun t => (LeanLab.HelfgottMajor.BookZeroS1127c.theta_hasDerivAt t).differentiableAt
  have hconv : Convex ℝ (Set.Icc a b) := convex_Icc a b
  intro x hx y hy hxy
  constructor
  · exact hconv.mul_sub_le_image_sub_of_le_deriv hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => hlo t (interior_subset ht)) x hx y hy hxy
  · exact hconv.image_sub_le_mul_sub_of_deriv_le hdiff.continuous.continuousOn
      hdiff.differentiableOn (fun t ht => hhi t (interior_subset ht)) x hx y hy hxy

private lemma theta_range_bounds_h6n4 {T : ℝ} (hTe : Real.exp 1 ≤ T) (hT14 : T ≤ 14) :
    (-6 : ℝ) ≤ LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T ∧
      LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T ≤ 1.9 := by
  have h14 := theta_fourteen_bounds_h6n4
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hTe
  have hTge27 : (2.7 : ℝ) ≤ T := by linarith [Real.exp_one_gt_d9, hTe]
  have hmid := theta_sub_bounds_Icc_h6n4 (a := 7) (b := 14) (lo := -0.15) (hi := 0.45)
    (by norm_num)
    (fun t ht => (theta_deriv_high_bounds_h6n4 ht.1 ht.2).1)
    (fun t ht => (theta_deriv_high_bounds_h6n4 ht.1 ht.2).2)
  have h7mem : (7 : ℝ) ∈ Set.Icc (7 : ℝ) 14 := by constructor <;> norm_num
  have h14mem : (14 : ℝ) ∈ Set.Icc (7 : ℝ) 14 := by constructor <;> norm_num
  have h714 := hmid 7 h7mem 14 h14mem (by norm_num)
  have h7_lo : (-5.15 : ℝ) ≤ LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta 7 := by
    linarith [h714.2, h14.1]
  have h7_up : LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta 7 ≤ -0.55 := by
    linarith [h714.1, h14.2]
  by_cases h7 : (7 : ℝ) ≤ T
  · have hTmem : T ∈ Set.Icc (7 : ℝ) 14 := ⟨h7, hT14⟩
    have hT14mem : (14 : ℝ) ∈ Set.Icc (7 : ℝ) 14 := h14mem
    have hTb := hmid T hTmem 14 hT14mem (by linarith)
    constructor
    · linarith [hTb.2, h14.1]
    · linarith [hTb.1, h14.2]
  · have hT7 : T ≤ 7 := by linarith
    have hTemem : T ∈ Set.Icc (Real.exp 1) 7 := ⟨hTe, hT7⟩
    have h7mem2 : (7 : ℝ) ∈ Set.Icc (Real.exp 1) 7 := ⟨by linarith [Real.exp_one_gt_d9], by norm_num⟩
    have hmid2 := theta_sub_bounds_Icc_h6n4 (a := Real.exp 1) (b := 7) (lo := -0.55)
      (hi := 0.16) (by linarith [Real.exp_one_gt_d9])
      (fun t ht => (theta_deriv_mid_bounds_h6n4 ht.1 ht.2).1)
      (fun t ht => (theta_deriv_mid_bounds_h6n4 ht.1 ht.2).2)
    have hTb := hmid2 T hTemem 7 h7mem2 (by linarith)
    have hlen : 7 - T ≤ 4.3 := by linarith
    constructor
    · linarith [hTb.2, h7_lo, hlen]
    · linarith [hTb.1, h7_up, hlen]


/-- LEAF Step one of four in the height split: the low range from `exp 1` up to `14`. On this
range the argument path lies below the first critical strip zero ordinate, and the explicit
envelope reduces to the short-range contour estimate for `zetaS`. -/
theorem leaf_argument_envelope_low {T : ℝ} (hT : Real.exp 1 ≤ T) (hT1 : T ≤ 14)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) hT
  let χ : DirichletCharacter ℂ 1 := 1
  have hid := book_identity_all_height_h6n4 χ hT0 hord
  have hzero := book_count_zero_le_fourteen_h6n4 χ hT1
  have hzeta : zetaS T = -1 - LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi := by
    rw [hzero] at hid
    linarith
  have hθ := theta_range_bounds_h6n4 hT hT1
  have hpi := Real.pi_pos
  have hnum : |Real.pi + LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T| ≤ Real.pi + 1.9 := by
    rw [abs_le]
    constructor
    · linarith [hθ.1, Real.pi_gt_three]
    · linarith [hθ.2]
  have htarget : |1 + LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi| ≤
      1 + 1.9 / Real.pi := by
    have heq : 1 + LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi =
        (Real.pi + LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T) / Real.pi := by
      field_simp [hpi.ne']
    rw [heq, abs_div, abs_of_pos hpi]
    have hdiv := div_le_div_of_nonneg_right hnum hpi.le
    have heq2 : (Real.pi + 1.9) / Real.pi = 1 + 1.9 / Real.pi := by
      field_simp [hpi.ne']
    linarith [hdiv, heq2]
  have hlogT : (1 : ℝ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  have hloglog : (0 : ℝ) ≤ Real.log (Real.log T) := Real.log_nonneg hlogT
  have henv_lo : (1.640608 : ℝ) ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
    nlinarith [hlogT, hloglog]
  have hconst : 1 + 1.9 / Real.pi ≤ 1.640608 := by
    have hfrac : 1.9 / Real.pi ≤ 0.640608 := by
      rw [div_le_iff₀ hpi]
      nlinarith [Real.pi_gt_d4]
    linarith
  rw [hzeta]
  have habs1 : |-1 - LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi| =
      |1 + LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi| := by
    rw [show -1 - LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi =
      -(1 + LeanLab.HelfgottMajor.BookZeroS1127b.rsTheta T / Real.pi) by ring, abs_neg]
  rw [habs1]
  exact htarget.trans (hconst.trans henv_lo)

/-- LEAF Step two of four in the height split: the finite-height range from `14` to `6800000`.
On this range the envelope is reduced to the certified finite-height quadrature and zero-count
estimates for the path of `zetaS`. -/
theorem leaf_argument_envelope_finite {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 6800000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- LEAF Step three of four in the height split: the intermediate range from `6800000` to
`30610046000`. On this range the envelope is reduced to the intermediate-height quadrature and
explicit convexity estimates on the contour for `zetaS`. -/
theorem leaf_argument_envelope_intermediate {T : ℝ} (hT : 6800000 ≤ T)
    (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  have hlow := LeanLab.HelfgottMajor.BookZeroS1127.bw_S_low (by linarith : (14 : ℝ) ≤ T) hT1 hord
  have hT0 : 0 < T := by linarith
  have hexp : Real.exp 15 ≤ (6800000 : ℝ) := by
    have h1 : Real.exp 15 = (Real.exp 1) ^ 15 := by
      have h := Real.exp_nat_mul (1 : ℝ) 15
      simp only [mul_one, Nat.cast_ofNat] at h
      exact h
    rw [h1]
    have hb : Real.exp 1 < (2.72 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hp := pow_le_pow_left₀ (Real.exp_pos 1).le hb.le 15
    have hnum : (2.72 : ℝ) ^ 15 ≤ 6800000 := by norm_num
    linarith
  have hlog : (15 : ℝ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    linarith
  have hlog1 : (1 : ℝ) ≤ Real.log T := by linarith
  have hloglog : (0 : ℝ) ≤ Real.log (Real.log T) := Real.log_nonneg hlog1
  have henv : (2.5167 : ℝ) ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
    nlinarith
  exact hlow.trans henv

/-- LEAF Step four of four in the height split: the unbounded high range from `30610046000`
onward. On this range the envelope is reduced to explicit multi-line convexity and subconvexity
bounds, complex Stirling bounds for the functional-equation factor, and the Jensen circle
integral estimates at intermediate heights. -/
theorem leaf_argument_envelope_high {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  sorry

/-- Assembly of the height split for `DecompF8490.leaf_argument_envelope`. The real height `T`
is split into four exhaustive ranges at `14`, `6800000`, and `30610046000`, and the matching
range leaf gives the envelope on each piece. No sorry, and the sealed target theorem is not used. -/
theorem leaf_argument_envelope_split {T : ℝ} (hT : Real.exp 1 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤
      0.134791 * Real.log T + 0.159606 * Real.log (Real.log T) + 1.505817 := by
  rcases le_or_gt T 14 with h1 | h1
  · exact leaf_argument_envelope_low hT h1 hord
  · rcases le_or_gt T 6800000 with h2 | h2
    · exact leaf_argument_envelope_finite (by linarith) h2 hord
    · rcases le_or_gt T 30610046000 with h3 | h3
      · exact leaf_argument_envelope_intermediate (by linarith) h3 hord
      · exact leaf_argument_envelope_high (by linarith) hord

end LeanLab.HelfgottMajor.DecompF8490
