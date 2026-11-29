import LeanLab.HelfgottMajor.BookZeroS1127
import Mathlib

/-!
# Theorem 1.4 of Bellotti and Wong on the pieces of the integral in `zetaS`, burst-20261129, S1

Source: Bellotti and Wong, arXiv 2412.15470v2, section 4, pages 22 and 23, proof of Theorem 1.4,
with Table 2 row 3 on page 23: c = 1.043400, r = 1.250450, T0 = 30610046000, C1 = 0.11200,
C2 = 0.12567, C3 = 3.77417, C3 tilde = 2.89916, and page 9 for the bound on the vertical side.

The proof of Theorem 1.4 writes pi S of T as the sum of three changes of argument: along the
vertical side up to height T and the horizontal piece from 2 + iT to sigma_1 + iT, which is
arg zeta of sigma_1 + iT, bounded on page 9 by log zeta of sigma_1; along the horizontal piece
from sigma_1 + iT to 1/2 + iT of arg of (s - 1) zeta of s, bounded by the display at the top of
page 23; and minus the change of arg of s - 1 on that piece, which is elementary.

PROVED here, no sorry:
* `zetaS_split`: the identity cutting the integral in `zetaS` at sigma_1 and adding and removing
  the term 1 over s - 1, for every height T > 0 off ordinates.
* `pole_im_bound`: the elementary bound on the change of arg of s - 1, a crude form of the two
  arctangents of display 4.1.
* `bw_S_high_cond_gen`: CONDITIONAL ON the page 9 display and the page 23 display, given as
  hypotheses `hC1` and `hC2` with C3 free, abs S of T at most
  C1 log T + C2 log log T + (C3 - 7/8) + 1 / T.
* `bw_S_high_cond`: the same with the printed C3 = 3.77417, giving 2.89917 + 1 / T.
* `bw_S_high_of_C3_le`: the same hypotheses with any C3 at most 3.774159 give the parent
  statement with 2.89916 exactly.
* `bw_S_high_of_unrounded`: the same hypotheses with C1 at most 0.1119997, C2 at most 0.12567 and
  C3 at most 3.774162, the values of displays 3.11, 3.12, 3.14 recomputed for row 3, give the
  parent statement.

BLOCKED for the parent `BookZeroS1127.bw_S_high`: the two displays with the printed C3 = 3.77417
give C3 - 7/8 = 2.89917 in place of the printed C3 tilde = 2.89916 of Table 2 row 3, so the parent
constant is 0.00001 below what the faithful pieces reach. In the other four rows of Table 2,
C3 - C3 tilde is exactly 0.87500; in row 3 it is 0.87501. See the QUESTION in
notes/burst-20261129/HelfgottMajor-bw-S-split.md. No LEAF is added here, so no sorry.
Recomputing displays 3.11, 3.12 and 3.14 for row 3 from the PDF formulas gives C1 = 0.1119997,
C2 = 0.1256634, C3 = 3.7741610, so the printed C3 is rounded up and C3 tilde = 2.8991610 is
printed rounded down; `bw_S_high_of_unrounded` shows the parent follows from the two displays
with these recomputed constants. The recomputed C1 uses the exponent k2 = 27/164; with
k2 = 1/6 it is 0.1121317, see the second QUESTION in the notes.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high
open LeanLab.HelfgottMajor.BookZeroS1127
open Complex Set Filter Topology

/-- The logarithmic derivative of zeta is continuous at every point that is neither the pole nor
a zero. -/
lemma logDeriv_zeta_continuousAt {z : ℂ} (h1 : z ≠ 1) (h0 : riemannZeta z ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) z := by
  have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    fun w hw => (differentiableAt_riemannZeta hw).differentiableWithinAt
  have han : AnalyticAt ℂ riemannZeta z :=
    hd.analyticAt (isOpen_compl_singleton.mem_nhds h1)
  have h : logDeriv riemannZeta = fun w => deriv riemannZeta w / riemannZeta w :=
    funext fun w => logDeriv_apply _ _
  rw [h]
  exact han.deriv.continuousAt.div han.continuousAt h0

/-- On the horizontal line at a height T > 0 that is not an ordinate of a zero in the strip,
the logarithmic derivative of zeta is continuous at every point with positive real part. -/
lemma horiz_continuousAt {T : ℝ} (hT : 0 < T)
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
    (f := fun σ : ℝ => (σ : ℂ) + (T : ℂ) * I) (logDeriv_zeta_continuousAt hz1 hz0) (by fun_prop)

/-- Interval integrability of the logarithmic derivative of zeta on a horizontal segment with
positive ends, at a height off ordinates. -/
lemma horiz_intervalIntegrable {T : ℝ} (hT : 0 < T)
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
  exact (horiz_continuousAt hT hord hx0).continuousWithinAt

/-- The term 1 over s - 1 on the horizontal line at height T > 0 is continuous. -/
lemma pole_continuous {T : ℝ} (hT : 0 < T) :
    Continuous (fun σ : ℝ => 1 / ((σ : ℂ) + (T : ℂ) * I - 1)) := by
  have hne : ∀ σ : ℝ, (σ : ℂ) + (T : ℂ) * I - 1 ≠ 0 := by
    intro σ h
    have h2 : ((σ : ℂ) + (T : ℂ) * I - 1).im = (0 : ℂ).im := by rw [h]
    simp at h2
    linarith
  exact Continuous.div₀ continuous_const (by fun_prop) hne

/-- Bellotti and Wong page 22, the change of arg of s - 1 along the horizontal piece, in the crude
form: the imaginary part of the integral of 1 over s - 1 from a + iT to b + iT is at most
abs of b - a over T. The paper evaluates it exactly as two arctangents, display 4.1. -/
lemma pole_im_bound {T : ℝ} (hT : 0 < T) (a b : ℝ) :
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

/-- The integral in `zetaS` cut at sigma_1, with the term 1 over s - 1 added and removed on the
piece from 1/2 + iT to sigma_1 + iT, as in Bellotti and Wong page 22: pi S of T is the change of
arg of zeta on the vertical side and the piece from 2 + iT to sigma_1 + iT, minus the integral of
the logarithmic derivative of (s - 1) zeta of s from 1/2 + iT to sigma_1 + iT, plus the integral of
1 over s - 1 there. PROVED for every T > 0 off ordinates and sigma_1 at least 1/2. -/
theorem zetaS_split {T σ₁ : ℝ} (hT : 0 < T) (h1 : 1 / 2 ≤ σ₁)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    zetaS T =
      (((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
          ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im -
        (∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
          1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im +
        (∫ σ in (1 / 2 : ℝ)..σ₁, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im) / Real.pi := by
  have hL1 := horiz_intervalIntegrable hT hord (a := 1 / 2) (b := σ₁) (by norm_num)
    (by linarith)
  have hL2 := horiz_intervalIntegrable hT hord (a := σ₁) (b := 2) (by linarith) (by norm_num)
  have hK := (pole_continuous hT).intervalIntegrable (μ := MeasureTheory.volume) (1 / 2 : ℝ) σ₁
  have hadd := intervalIntegral.integral_add_adjacent_intervals hL1 hL2
  have hsum := intervalIntegral.integral_add hL1 hK
  unfold zetaS
  congr 1
  rw [← hadd, hsum]
  simp only [Complex.sub_im, Complex.add_im]
  ring

/-- CONDITIONAL ON two displays of Bellotti and Wong, arXiv 2412.15470v2, given as hypotheses,
with the constants C1, C2, C3 left free. `hC1` is page 9: abs of the change of arg of zeta up to
sigma_1 + iT is at most log zeta of sigma_1, here on the path of `zetaS`, from 2 to 2 + iT and on
to sigma_1 + iT. `hC2` is the display at the top of page 23, first member of the minimum, at the
parameters of Table 2 row 3: one over pi times abs of the change of arg of
(s - 1) zeta of s from sigma_1 + iT to 1/2 + iT is at most
C1 log T + C2 log log T + C3 - 7/8 - 1/(50 T) - log zeta of sigma_1 over pi, where
sigma_1 = c + (c - 1/2)^2 / r, c = 1.0434, r = 1.25045. Conclusion, display 4.1 in crude form:
abs S of T at most C1 log T + C2 log log T + (C3 - 7/8) + 1 / T for T at least T0, off ordinates.
PROVED from the two hypotheses. Table 2 row 3 prints C1 = 0.11200, C2 = 0.12567, C3 = 3.77417. -/
theorem bw_S_high_cond_gen {T σ₁ C₁ C₂ C₃ : ℝ} (hT : 30610046000 ≤ T)
    (hσ₁ : σ₁ = 1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hC1 : |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
        Real.log (riemannZeta (σ₁ : ℂ)).re)
    (hC2 : |(∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
        C₁ * Real.log T + C₂ * Real.log (Real.log T) + C₃ - 7 / 8 - 1 / (50 * T) -
          Real.log (riemannZeta (σ₁ : ℂ)).re / Real.pi) :
    |zetaS T| ≤ C₁ * Real.log T + C₂ * Real.log (Real.log T) + (C₃ - 7 / 8) + 1 / T := by
  have hT0 : 0 < T := by linarith
  have hs : 1 / 2 ≤ σ₁ ∧ σ₁ ≤ 3 / 2 := by
    rw [hσ₁]; constructor <;> norm_num
  have hsplit := zetaS_split hT0 hs.1 hord
  have hZ := pole_im_bound hT0 (1 / 2) σ₁
  rw [hsplit]
  set X := ((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im with hX
  set Y := (∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im with hY
  set Z := (∫ σ in (1 / 2 : ℝ)..σ₁, 1 / ((σ : ℂ) + (T : ℂ) * I - 1)).im with hZd
  set L := Real.log (riemannZeta (σ₁ : ℂ)).re with hL
  set P := C₁ * Real.log T + C₂ * Real.log (Real.log T) with hP
  set u := 1 / T with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have h50 : 1 / (50 * T) = u / 50 := by rw [hu, mul_comm, div_div]
  -- the bound on the pole term
  have hZ' : |Z| ≤ u := by
    have habs : |σ₁ - 1 / 2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    calc |Z| ≤ u * |σ₁ - 1 / 2| := hZ
      _ ≤ u * 1 := mul_le_mul_of_nonneg_left habs hu0.le
      _ = u := mul_one u
  -- the page 23 display times pi
  have hY' : |Y| ≤ (P + (C₃ - 7 / 8) - u / 50) * Real.pi - L := by
    have h := (div_le_iff₀ hpi).1 hC2
    have e : (P + C₃ - 7 / 8 - 1 / (50 * T) - L / Real.pi) * Real.pi =
        (P + (C₃ - 7 / 8) - u / 50) * Real.pi - L := by
      rw [h50, sub_mul, div_mul_cancel₀ L hpi.ne',
        show P + C₃ - 7 / 8 - u / 50 = P + (C₃ - 7 / 8) - u / 50 by ring]
    rw [e] at h
    exact h
  have hpiu : u * 3 ≤ u * Real.pi := mul_le_mul_of_nonneg_left hpi3.le hu0.le
  rw [abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
  have hXa := abs_le.1 hC1
  have hYa := abs_le.1 hY'
  have hZa := abs_le.1 hZ'
  rw [abs_le]
  constructor <;> nlinarith [hXa.1, hXa.2, hYa.1, hYa.2, hZa.1, hZa.2, hpiu]

/-- CONDITIONAL ON the page 9 display and the page 23 display of Bellotti and Wong with the
printed Table 2 row 3 constant C3 = 3.77417: abs S of T at most
C1 log T + C2 log log T + 2.89917 + 1 / T for T at least T0, off ordinates. PROVED from the two
hypotheses. This is 0.00001 above the printed C3 tilde = 2.89916 of the parent `bw_S_high`. -/
theorem bw_S_high_cond {T σ₁ : ℝ} (hT : 30610046000 ≤ T)
    (hσ₁ : σ₁ = 1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hC1 : |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
        Real.log (riemannZeta (σ₁ : ℂ)).re)
    (hC2 : |(∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
        0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.77417 - 7 / 8 - 1 / (50 * T) -
          Real.log (riemannZeta (σ₁ : ℂ)).re / Real.pi) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89917 + 1 / T := by
  have h := bw_S_high_cond_gen hT hσ₁ hord hC1 hC2
  have hc : (3.77417 : ℝ) - 7 / 8 = 2.89917 := by norm_num
  rw [hc] at h
  exact h

/-- CONDITIONAL ON the page 9 display and on the page 23 display with any constant C3 at most
3.774159 in place of the printed 3.77417: then the statement of the parent
`BookZeroS1127.bw_S_high` follows, with the printed C3 tilde = 2.89916. So the parent holds as soon
as the unrounded C3 of Table 2 row 3 is at most 3.774159; the printed table only gives
C3 at most 3.77417. PROVED from the hypotheses. -/
theorem bw_S_high_of_C3_le {T σ₁ C₃ : ℝ} (hT : 30610046000 ≤ T)
    (hσ₁ : σ₁ = 1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045) (hC₃ : C₃ ≤ 3.774159)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hC1 : |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
        Real.log (riemannZeta (σ₁ : ℂ)).re)
    (hC2 : |(∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
        0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + C₃ - 7 / 8 - 1 / (50 * T) -
          Real.log (riemannZeta (σ₁ : ℂ)).re / Real.pi) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89916 := by
  have h := bw_S_high_cond_gen hT hσ₁ hord hC1 hC2
  have hT0 : (0 : ℝ) < 1000000 := by norm_num
  have hu : 1 / T ≤ 1 / 1000000 := one_div_le_one_div_of_le hT0 (by linarith)
  have hc : (3.774159 : ℝ) - 7 / 8 + 1 / 1000000 = 2.89916 := by norm_num
  linarith

/-- CONDITIONAL ON the page 9 display and on the page 23 display with constants C1 at most
0.1119997, C2 at most 0.12567 and C3 at most 3.774162: the statement of the parent
`BookZeroS1127.bw_S_high` follows, with the printed C3 tilde = 2.89916. An evaluation of displays
3.11, 3.12 and 3.14 at the parameters of Table 2 row 3, done in burst-20261129 from the PDF
formulas, gives C1 = 0.1119997, C2 = 0.1256634, C3 = 3.7741610 plus kappa3 below 1e-8, see the
notes; the slack in the rounding up of C1 pays for the rounding of C3 tilde. PROVED from the
hypotheses, with log T at least 24 from exp 1 < 2.7182818286. -/
theorem bw_S_high_of_unrounded {T σ₁ C₁ C₂ C₃ : ℝ} (hT : 30610046000 ≤ T)
    (hσ₁ : σ₁ = 1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045)
    (hC₁ : C₁ ≤ 0.1119997) (hC₂ : C₂ ≤ 0.12567) (hC₃ : C₃ ≤ 3.774162)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hC1 : |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
        Real.log (riemannZeta (σ₁ : ℂ)).re)
    (hC2 : |(∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
        C₁ * Real.log T + C₂ * Real.log (Real.log T) + C₃ - 7 / 8 - 1 / (50 * T) -
          Real.log (riemannZeta (σ₁ : ℂ)).re / Real.pi) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89916 := by
  have h := bw_S_high_cond_gen hT hσ₁ hord hC1 hC2
  have hTpos : (0 : ℝ) < T := by linarith
  have hlog : (24 : ℝ) ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTpos]
    have h1 : Real.exp 24 = Real.exp 1 ^ 24 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    calc Real.exp 24 = Real.exp 1 ^ 24 := h1
      _ ≤ 2.7182818286 ^ 24 := pow_le_pow_left₀ (Real.exp_pos 1).le h2.le 24
      _ ≤ 30610046000 := by norm_num
      _ ≤ T := hT
  have hll : 0 ≤ Real.log (Real.log T) := Real.log_nonneg (by linarith)
  have h1 : C₁ * Real.log T ≤ 0.1119997 * Real.log T :=
    mul_le_mul_of_nonneg_right hC₁ (by linarith)
  have h2 : C₂ * Real.log (Real.log T) ≤ 0.12567 * Real.log (Real.log T) :=
    mul_le_mul_of_nonneg_right hC₂ hll
  have h3 : (0.1119997 : ℝ) * Real.log T + 7 / 1000000 ≤ 0.112 * Real.log T := by
    rw [show (0.1119997 : ℝ) = 1119997 / 10000000 by norm_num,
      show (0.112 : ℝ) = 112 / 1000 by norm_num]
    linarith
  have hT0 : (0 : ℝ) < 1000000 := by norm_num
  have hu : 1 / T ≤ 1 / 1000000 := one_div_le_one_div_of_le hT0 (by linarith)
  have hc : (3.774162 : ℝ) - 7 / 8 + 1 / 1000000 = 2.89916 + 3 / 1000000 := by norm_num
  linarith

end LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high
