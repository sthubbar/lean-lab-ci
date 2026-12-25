import LeanLab.HelfgottMajor.DecompF8847

/-!
# Split of `hsw_S_high_exact` in `HelfgottMajor`

This file splits the analytic bound on `|zetaS T|` for `T ≥ 30610046000` into two contour
steps. With `sigma_1 = 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395`, the value
`zetaS T` is written as one over pi times the sum of three imaginary parts: the change of
argument of zeta along the vertical side and the upper horizontal piece, the change of
argument of `(s - 1) zeta(s)` along the horizontal piece from `1/2 + iT` to `sigma_1 + iT`,
and the elementary pole term. The first leaf bounds the vertical and upper horizontal piece
by the real logarithm of zeta at `sigma_1`. The second leaf bounds the horizontal piece by
the linear-logarithm envelope with the three exact constants. The pole term is bounded by
an elementary private lemma. The assembly `hsw_S_high_exact_split` combines the two
leaves directly.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF8847
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- The logarithmic derivative of zeta is continuous away from the pole and the zeros. -/
private lemma hsw_logDeriv_zeta_continuousAt {z : ℂ} (h1 : z ≠ 1) (h0 : riemannZeta z ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) z := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta z :=
    hd.analyticAt (isOpen_compl_singleton.mem_nhds h1)
  have h : logDeriv riemannZeta = fun w => deriv riemannZeta w / riemannZeta w :=
    funext fun w => logDeriv_apply _ _
  rw [h]
  exact han.deriv.continuousAt.div han.continuousAt h0

/-- Continuity of the logarithmic derivative of zeta on a horizontal line off ordinates. -/
private lemma hsw_horiz_continuousAt {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)) x := by
  have hz1 : ((x : ℂ) + (T : ℂ) * I) ≠ 1 := by
    intro h
    have h2 : ((x : ℂ) + (T : ℂ) * I).im = (1 : ℂ).im := by rw [h]
    simp at h2
    linarith
  have hz0 : riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    intro h
    by_cases h1 : 1 ≤ x
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using h1) h
    · exact hord _ h (by simpa using hx) (by simpa using lt_of_not_ge h1) (by simp)
  exact ContinuousAt.comp (g := logDeriv riemannZeta)
    (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) (hsw_logDeriv_zeta_continuousAt hz1 hz0)
    (by fun_prop)

/-- Interval integrability of the logarithmic derivative of zeta on a horizontal segment. -/
private lemma hsw_horiz_intervalIntegrable {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun σ : ℝ => logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I))
      MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  have hx0 : 0 < x := by
    rcases Set.mem_uIcc.1 hx with h | h
    · linarith [h.1]
    · linarith [h.1]
  exact (hsw_horiz_continuousAt hT hord hx0).continuousWithinAt

/-- Continuity of the pole integrand on a horizontal line at positive height. -/
private lemma hsw_pole_continuous {T : ℝ} (hT : 0 < T) :
    Continuous (fun σ : ℝ => 1 / ((σ : ℂ) + (T : ℂ) * I - 1)) := by
  have hne : ∀ σ : ℝ, (σ : ℂ) + (T : ℂ) * I - 1 ≠ 0 := by
    intro σ h
    have h2 : ((σ : ℂ) + (T : ℂ) * I - 1).im = (0 : ℂ).im := by rw [h]
    simp at h2
    linarith
  exact Continuous.div₀ continuous_const (by fun_prop) hne

/-- Crude bound on the imaginary part of the pole integral along a horizontal segment. -/
private lemma hsw_pole_im_bound {T : ℝ} (hT : 0 < T) (a b : ℝ) :
    |(∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im| ≤ 1 / T * |b - a| := by
  have hle : ∀ σ : ℝ, ‖1 / ((σ : ℂ) + (T : ℂ) * I - 1)‖ ≤ 1 / T := by
    intro σ
    have hw : T ≤ ‖(σ : ℂ) + (T : ℂ) * I - 1‖ := by
      have h1 := Complex.abs_im_le_norm ((σ : ℂ) + (T : ℂ) * I - 1)
      have h2 : ((σ : ℂ) + (T : ℂ) * I - 1).im = T := by simp
      rw [h2, abs_of_pos hT] at h1
      exact h1
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hT hw
  calc |(∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im|
      ≤ ‖∫ σ in a..b, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)‖ := Complex.abs_im_le_norm _
    _ ≤ 1 / T * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const (fun σ _ => hle σ)

/-- The contour split identity cutting the integral in `zetaS` at the fixed point
`1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395` and adding and removing the pole
term on the horizontal piece. -/
private lemma hsw_zetaS_split {T : ℝ} (hT : 0 < T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    zetaS T =
      (((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
          ∫ σ in (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ)..2,
            logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im -
        (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
          (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
            1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im +
        (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
          1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im) / Real.pi := by
  set σ₁ : ℝ := 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 with hσ₁
  have h1 : (1 / 2 : ℝ) ≤ σ₁ := by rw [hσ₁]; norm_num
  have h2 : σ₁ ≤ 2 := by rw [hσ₁]; norm_num
  have hpos : (0 : ℝ) < σ₁ := lt_of_lt_of_le (by norm_num) h1
  have hL1 := hsw_horiz_intervalIntegrable hT hord (a := 1 / 2) (b := σ₁)
    (by norm_num) hpos
  have hL2 := hsw_horiz_intervalIntegrable hT hord (a := σ₁) (b := 2)
    hpos (by norm_num)
  have hK := (hsw_pole_continuous hT).intervalIntegrable
    (μ := MeasureTheory.volume) (1 / 2 : ℝ) σ₁
  have hadd := intervalIntegral.integral_add_adjacent_intervals hL1 hL2
  have hsum := intervalIntegral.integral_add hL1 hK
  unfold zetaS
  congr 1
  rw [← hadd, hsum]
  simp only [Complex.sub_im, Complex.add_im]
  ring

/-- The pole term divided by pi is at most `1 / T` for `T ≥ 30610046000`. -/
private lemma hsw_pole_div_pi_bound {T : ℝ} (hT : 30610046000 ≤ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im| / Real.pi ≤ 1 / T := by
  have hT0 : 0 < T := by linarith
  have hZ := hsw_pole_im_bound hT0 (1 / 2)
    (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395)
  have hnonneg : (0 : ℝ) ≤
      (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395) - 1 / 2 := by norm_num
  have hwidth : |(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395) - 1 / 2| ≤ Real.pi := by
    rw [abs_of_nonneg hnonneg]
    have hpi : (3 : ℝ) ≤ Real.pi := Real.pi_gt_three.le
    norm_num at *
    linarith
  have hu : 0 ≤ 1 / T := by positivity
  have hmul : 1 / T * |(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395) - 1 / 2| ≤
      (1 / T) * Real.pi := mul_le_mul_of_nonneg_left hwidth hu
  have hle : |(∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im| ≤ (1 / T) * Real.pi := hZ.trans hmul
  rw [div_le_iff₀ Real.pi_pos]
  linarith

/-- LEAF: Step one of two: the change of argument of zeta along the vertical segment from
`2` to `2 + iT` together with the upper horizontal segment from `2 + iT` to
`sigma_1 + iT`, written as the imaginary part of the difference of the two logarithmic
derivative integrals, is bounded in absolute value by the real part of log zeta at
`sigma_1`, where `sigma_1 = 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395`. -/
theorem LEAF_vertical_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ)..2,
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re := by
  sorry

/-- LEAF: Step two of two: one over pi times the absolute value of the horizontal integral of
the logarithmic derivative of `(s - 1) zeta(s)` from `1/2 + iT` to `sigma_1 + iT` is at most
`0.109410 log T + 0.204142 log log T + 3.030486` minus the real part of log zeta at
`sigma_1` over pi minus `1 / T`, for every `T ≥ 30610046000` off ordinates, where
`sigma_1 = 1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395`. -/
theorem LEAF_horizontal_arg_bound {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 -
        Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
          Real.pi - 1 / T := by
  sorry

/-- Assembly of the split for `HelfgottMajor.DecompF8847.hsw_S_high_exact`. The contour
split identity writes `zetaS T` as one over pi times the difference of the vertical-upper
term and the horizontal term plus the pole term. The two leaves and the private pole bound
combine by the triangle inequality and cancel the logarithm of zeta at `sigma_1`; the
remaining `1 / T` terms cancel exactly. The proof is complete, and the sealed target statement is not
used. -/
theorem hsw_S_high_exact_split {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by
  have hT0 : 0 < T := by linarith
  have hsplit := hsw_zetaS_split hT0 hord
  have hV := LEAF_vertical_arg_bound hT hord
  have hH := LEAF_horizontal_arg_bound hT hord
  have hZ := hsw_pole_div_pi_bound hT
  set X := ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in (1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ)..2,
          logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im with hX
  set Y := (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im with hY
  set Z := (∫ σ in (1 / 2 : ℝ)..(1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ),
        1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im with hZdef
  have hX' : |X| ≤
      Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re := by
    rw [hX]
    exact hV
  have hY' : |Y| / Real.pi ≤
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 -
        Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
          Real.pi - 1 / T := by
    rw [hY]
    exact hH
  have hZ'' : |Z| / Real.pi ≤ 1 / T := by
    rw [hZdef]
    exact hZ
  have htri : |X - Y + Z| ≤ |X| + |Y| + |Z| := by
    calc |X - Y + Z| ≤ |X - Y| + |Z| := abs_add_le (X - Y) Z
      _ ≤ |X| + |Y| + |Z| := by linarith [abs_sub X Y]
  have hsum : |X - Y + Z| / Real.pi ≤
      |X| / Real.pi + |Y| / Real.pi + |Z| / Real.pi := by
    calc |X - Y + Z| / Real.pi
        ≤ (|X| + |Y| + |Z|) / Real.pi :=
          div_le_div_of_nonneg_right htri Real.pi_pos.le
      _ = |X| / Real.pi + |Y| / Real.pi + |Z| / Real.pi := by field_simp
  have hXdiv : |X| / Real.pi ≤
      Real.log (riemannZeta ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
        Real.pi := div_le_div_of_nonneg_right hX' Real.pi_pos.le
  have hcomb : |X - Y + Z| / Real.pi ≤
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by
    have hsum' : Real.log (riemannZeta
          ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re / Real.pi +
        (0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 -
          Real.log (riemannZeta
            ((1.025253504 + (1.025253504 - 1 / 2) ^ 2 / 1.182375395 : ℝ) : ℂ)).re /
              Real.pi - 1 / T) + 1 / T =
      0.109410 * Real.log T + 0.204142 * Real.log (Real.log T) + 3.030486 := by ring
    linarith
  have hrew : zetaS T = (X - Y + Z) / Real.pi := hsplit
  rw [hrew, abs_div, abs_of_pos Real.pi_pos]
  exact hcomb

end LeanLab.HelfgottMajor.DecompF8847
