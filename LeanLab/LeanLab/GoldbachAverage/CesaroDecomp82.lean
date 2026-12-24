import LeanLab.GoldbachAverage.UnconditionalCore
import LeanLab.GoldbachAverage.LZ2012Lemma1

/-!
Decomposition of the corrected Cesaro formula cited in UnconditionalCore.lean.
Source: arXiv 1806.04930v2 pages 2 to 6, with both prime powers equal to one.
AI wrote this Lean code. Goldbach is open.
-/

open Complex Finset
open scoped ArithmeticFunction.vonMangoldt
noncomputable section
namespace LeanLab.GoldbachAverage.CesaroDecomp82

open MeasureTheory
open LeanLab.GoldbachAverage.LZ2012 LeanLab.PNTPort.ExplicitPsi1 LeanLab.PNTPort.ZetaZeros

/-- The normalized weighted sum in the corrected formula, page 2. -/
def weighted (k : ℝ) (N : ℕ) : ℂ :=
  ((∑ n ∈ range (N + 1), G n * (1 - (n : ℝ) / N) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)

/-- The displayed main terms after Theorem 1, page 2. -/
def mainTerms (k : ℝ) (N : ℕ) : ℂ :=
  (N : ℂ) ^ 2 / (Real.Gamma (k + 3) : ℂ)
  - 2 * zeroSum (fun ρ => Gamma ρ / Gamma (ρ + k + 2) * (N : ℂ) ^ (ρ + 1))
  - 2 * (Real.log (2 * Real.pi) : ℂ) * (N : ℂ) / (Real.Gamma (k + 2) : ℂ)
  + 2 * (Real.log (2 * Real.pi) : ℂ) *
      zeroSum (fun ρ => Gamma ρ / Gamma (k + 1 + ρ) * (N : ℂ) ^ ρ)
  + zeroSum (fun ρ₁ => zeroSum (fun ρ₂ =>
      Gamma ρ₁ * Gamma ρ₂ / Gamma (ρ₁ + ρ₂ + k + 1) * (N : ℂ) ^ (ρ₁ + ρ₂)))

/-- The complex Laplace series, page 3 eq. 7, with prime power one. -/
def laplaceSeries (z : ℂ) : ℂ := ∑' n : ℕ, (Λ n : ℂ) * Complex.exp (-(n : ℂ) * z)

/-- The zero expansion M in Section 3, page 4, with prime power one. -/
def laplaceMain (z : ℂ) : ℂ :=
  1 / z - (Real.log (2 * Real.pi) : ℂ) - zeroSum (fun ρ => Gamma ρ * z ^ (-ρ))

/-- The normalized vertical line integral from Section 2, pages 3 and 4.
The contour has real part one over N. -/
def verticalAverage (f : ℂ → ℂ) (k : ℝ) (N : ℕ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * (N : ℂ) ^ (-(k : ℂ)) *
    ∫ y : ℝ, let z : ℂ := (1 / (N : ℝ) : ℝ) + Complex.I * y
      Complex.exp ((N : ℂ) * z) * z ^ (-(k : ℂ) - 1) * f z

/-- The antidiagonal Cauchy product term equals the Goldbach weight times one exponential. -/
private lemma antidiagonal_laplace_term_qp94 (z : ℂ) (n : ℕ) :
    ∑ kl ∈ antidiagonal n,
      ((Λ kl.1 : ℂ) * Complex.exp (-(kl.1 : ℂ) * z)) *
        ((Λ kl.2 : ℂ) * Complex.exp (-(kl.2 : ℂ) * z))
      = (G n : ℂ) * Complex.exp (-(n : ℂ) * z) := by
  have hterm : ∀ kl ∈ antidiagonal n,
      ((Λ kl.1 : ℂ) * Complex.exp (-(kl.1 : ℂ) * z)) *
        ((Λ kl.2 : ℂ) * Complex.exp (-(kl.2 : ℂ) * z))
      = ((Λ kl.1 * Λ kl.2 : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) := by
    intro kl hkl
    have hkl' : kl.1 + kl.2 = n := mem_antidiagonal.mp hkl
    have hexp : Complex.exp (-(kl.1 : ℂ) * z) * Complex.exp (-(kl.2 : ℂ) * z)
        = Complex.exp (-(n : ℂ) * z) := by
      rw [← Complex.exp_add]
      congr 1
      rw [← hkl']
      push_cast
      ring
    calc ((Λ kl.1 : ℂ) * Complex.exp (-(kl.1 : ℂ) * z)) *
          ((Λ kl.2 : ℂ) * Complex.exp (-(kl.2 : ℂ) * z))
        = ((Λ kl.1 : ℂ) * (Λ kl.2 : ℂ)) *
            (Complex.exp (-(kl.1 : ℂ) * z) * Complex.exp (-(kl.2 : ℂ) * z)) := by ring
      _ = ((Λ kl.1 * Λ kl.2 : ℝ) : ℂ) * Complex.exp (-(n : ℂ) * z) := by
            rw [hexp]
            congr 1
            push_cast
            rfl
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  rw [G, Complex.ofReal_sum]

/-- The Laplace series is absolutely summable off the imaginary axis. -/
private lemma summable_norm_laplace_qp94 {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => ‖(Λ n : ℂ) * Complex.exp (-(n : ℂ) * z)‖) := by
  have hrpos : 0 < Real.exp (-z.re) := Real.exp_pos _
  have hrlt : Real.exp (-z.re) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hgeom : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-z.re) ^ n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := Real.exp (-z.re))
      (by rwa [Real.norm_eq_abs, abs_of_pos hrpos])
    simpa using h
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hgeom
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
  have hre : (-(n : ℂ) * z).re = -((n : ℝ) * z.re) := by
    simp [Complex.mul_re]
  rw [hre]
  have hexp : Real.exp (-((n : ℝ) * z.re)) = Real.exp (-z.re) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  have hle : Λ n ≤ (n : ℝ) :=
    (ArithmeticFunction.vonMangoldt_le_log).trans (Real.log_le_self (Nat.cast_nonneg n))
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg hrpos.le n)

/-- An elementary cubic bound for the Goldbach weight. -/
private lemma G_le_eight_mul_cube_qp94 (n : ℕ) : G n ≤ 8 * (n : ℝ) ^ 3 := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp [G]
  have hbase : G n ≤ ((n : ℝ) + 1) ^ 3 := by
    rw [G]
    calc ∑ p ∈ antidiagonal n, Λ p.1 * Λ p.2
        ≤ ∑ _p ∈ antidiagonal n, ((n : ℝ) + 1) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' : p.1 + p.2 = n := mem_antidiagonal.mp hp
          have hp1 : p.1 ≤ n := by omega
          have hp2 : p.2 ≤ n := by omega
          have h1 : Λ p.1 ≤ (n : ℝ) + 1 := by
            have h := (ArithmeticFunction.vonMangoldt_le_log (n := p.1)).trans
              (Real.log_le_self (Nat.cast_nonneg p.1))
            have hcast : (p.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp1
            linarith
          have h2 : Λ p.2 ≤ (n : ℝ) + 1 := by
            have h := (ArithmeticFunction.vonMangoldt_le_log (n := p.2)).trans
              (Real.log_le_self (Nat.cast_nonneg p.2))
            have hcast : (p.2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hp2
            linarith
          have hprod : Λ p.1 * Λ p.2 ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
            mul_le_mul h1 h2 ArithmeticFunction.vonMangoldt_nonneg
              (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
          simpa [sq] using hprod
      _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 := by
          rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
          push_cast
          ring
      _ = ((n : ℝ) + 1) ^ 3 := by ring
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos
  have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
  have hcube : ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := by
    gcongr
  calc G n ≤ ((n : ℝ) + 1) ^ 3 := hbase
    _ ≤ (2 * (n : ℝ)) ^ 3 := hcube
    _ = 8 * (n : ℝ) ^ 3 := by ring

/-- The Goldbach-weighted exponential series is summable. -/
private lemma summable_G_exp_qp94 {z : ℂ} (hz : 0 < z.re) :
    Summable (fun n : ℕ => (G n : ℂ) * Complex.exp (-(n : ℂ) * z)) := by
  have hrpos : 0 < Real.exp (-z.re) := Real.exp_pos _
  have hrlt : Real.exp (-z.re) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hgeom : Summable (fun n : ℕ => 8 * ((n : ℝ) ^ 3 * Real.exp (-z.re) ^ n)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (k := 3) (r := Real.exp (-z.re))
      (by rwa [Real.norm_eq_abs, abs_of_pos hrpos])
    exact (h.mul_left 8)
  have hnormsum : Summable (fun n : ℕ => ‖(G n : ℂ) * Complex.exp (-(n : ℂ) * z)‖) := by
    refine Summable.of_nonneg_of_le
      (f := fun n : ℕ => 8 * ((n : ℝ) ^ 3 * Real.exp (-z.re) ^ n))
      (g := fun n : ℕ => ‖(G n : ℂ) * Complex.exp (-(n : ℂ) * z)‖)
      (fun n => norm_nonneg _) (fun n => ?_) hgeom
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G_nonneg n), Complex.norm_exp]
    have hre : (-(n : ℂ) * z).re = -((n : ℝ) * z.re) := by
      simp [Complex.mul_re]
    rw [hre]
    have hexp : Real.exp (-((n : ℝ) * z.re)) = Real.exp (-z.re) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    calc G n * Real.exp (-z.re) ^ n
        ≤ (8 * (n : ℝ) ^ 3) * Real.exp (-z.re) ^ n :=
          mul_le_mul_of_nonneg_right (G_le_eight_mul_cube_qp94 n) (pow_nonneg hrpos.le n)
      _ = 8 * ((n : ℝ) ^ 3 * Real.exp (-z.re) ^ n) := by ring
  exact hnormsum.of_norm

/-- The square of the Laplace series expands as the Goldbach exponential series. -/
private lemma laplaceSeries_sq_eq_tsum_qp94 {z : ℂ} (hz : 0 < z.re) :
    laplaceSeries z ^ 2 = ∑' n : ℕ, (G n : ℂ) * Complex.exp (-(n : ℂ) * z) := by
  have hsum := summable_norm_laplace_qp94 hz
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n : ℕ => (Λ n : ℂ) * Complex.exp (-(n : ℂ) * z))
    (g := fun n : ℕ => (Λ n : ℂ) * Complex.exp (-(n : ℂ) * z)) hsum hsum
  have hs : laplaceSeries z =
      ∑' n : ℕ, (Λ n : ℂ) * Complex.exp (-(n : ℂ) * z) := rfl
  rw [pow_two, hs, h]
  apply tsum_congr
  intro n
  exact antidiagonal_laplace_term_qp94 z n

/-- Continuity of the power kernel on a vertical line. -/
private lemma continuous_cpow_vertical_qp94 (k : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun y : ℝ => ((c : ℂ) + Complex.I * (y : ℂ)) ^ (-(k : ℂ) - 1)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  have hzre : ((c : ℂ) + Complex.I * (y : ℂ)).re = c := by simp
  have hslit : ((c : ℂ) + Complex.I * (y : ℂ)) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hzre]; exact hc))
  have hb : ContinuousAt (fun y : ℝ => (c : ℂ) + Complex.I * (y : ℂ)) y :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  exact hb.cpow continuousAt_const hslit

/-- The power kernel is integrable on every vertical line off the imaginary axis. -/
private lemma integrable_cpow_vertical_qp94 (k : ℝ) (hk : 1 < k) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => ((c : ℂ) + Complex.I * (y : ℂ)) ^ (-(k : ℂ) - 1)) := by
  let z : ℝ → ℂ := fun y => (c : ℂ) + Complex.I * (y : ℂ)
  have hzre : ∀ y : ℝ, (z y).re = c := by intro y; simp [z]
  have hzim : ∀ y : ℝ, (z y).im = y := by intro y; simp [z]
  have hcont : Continuous (fun y : ℝ => z y ^ (-(k : ℂ) - 1)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hslit : z y ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [hzre]; exact hc))
    have hb : ContinuousAt (fun y : ℝ => z y) y :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)) :
        Continuous fun y : ℝ => (c : ℂ) + Complex.I * (y : ℂ)).continuousAt
    exact hb.cpow continuousAt_const hslit
  have hnorm : ∀ y : ℝ, ‖z y ^ (-(k : ℂ) - 1)‖ = ‖z y‖ ^ (-(k + 1)) := by
    intro y
    have hw : -(k : ℂ) - 1 = ((-(k + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hw, Complex.norm_cpow_real]
  have hk1 : -(k + 1) ≤ 0 := by linarith
  have hk2 : -(k + 1) ≤ -2 := by linarith
  set C : ℝ := max (2 * c ^ (-(k + 1))) 2 with hC
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
    hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [hnorm y]
  by_cases hsmall : |y| ≤ 1
  · have hzc : c ≤ ‖z y‖ := by
      have h := Complex.re_le_norm (z y)
      rwa [hzre y] at h
    have hpow : ‖z y‖ ^ (-(k + 1)) ≤ c ^ (-(k + 1)) :=
      Real.rpow_le_rpow_of_nonpos hc hzc hk1
    have hy2 : y ^ 2 ≤ 1 := by
      have : |y| ^ 2 = y ^ 2 := by rw [sq_abs]
      nlinarith [abs_nonneg y]
    have hpos : 0 < 1 + y ^ 2 := by positivity
    have hle2 : 1 + y ^ 2 ≤ 2 := by nlinarith
    have hinv : (1 / 2 : ℝ) ≤ (1 + y ^ 2)⁻¹ := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ hpos hle2
    have hle1 : c ^ (-(k + 1)) ≤ C * (1 + y ^ 2)⁻¹ := by
      calc c ^ (-(k + 1)) = (2 * c ^ (-(k + 1))) * (1 / 2 : ℝ) := by ring
        _ ≤ (2 * c ^ (-(k + 1))) * (1 + y ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ ≤ C * (1 + y ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    exact hpow.trans hle1
  · have hlarge : 1 < |y| := lt_of_not_ge hsmall
    have hypos : 0 < |y| := by linarith
    have hzy : |y| ≤ ‖z y‖ := by
      have h := Complex.abs_im_le_norm (z y)
      rwa [hzim y] at h
    have hpow1 : ‖z y‖ ^ (-(k + 1)) ≤ |y| ^ (-(k + 1)) :=
      Real.rpow_le_rpow_of_nonpos hypos hzy hk1
    have hpow2 : |y| ^ (-(k + 1)) ≤ |y| ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hlarge.le hk2
    have hpos : 0 < 1 + y ^ 2 := by positivity
    have hle2 : 1 + y ^ 2 ≤ 2 * y ^ 2 := by
      have : y ^ 2 = |y| ^ 2 := by rw [sq_abs]
      nlinarith [abs_nonneg y]
    have hinv : (y ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := by
      have h := inv_anti₀ hpos hle2
      have hmul : (2 * y ^ 2)⁻¹ = (1 / 2 : ℝ) * (y ^ 2)⁻¹ := by
        field_simp
      rw [hmul] at h
      linarith
    have hry : |y| ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg (abs_nonneg y),
        Real.rpow_two, sq_abs]
    have hle1 : |y| ^ (-2 : ℝ) ≤ C * (1 + y ^ 2)⁻¹ := by
      rw [hry]
      calc (y ^ 2)⁻¹ ≤ 2 * (1 + y ^ 2)⁻¹ := hinv
        _ ≤ C * (1 + y ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    exact (hpow1.trans hpow2).trans hle1

/-- The complex Laplace–Gamma integral for a real power. -/
private lemma integral_cpow_exp_neg_complex_qp94 (k : ℝ) (hk : -1 < k) {s : ℂ} (hs : 0 < s.re) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) ^ (k : ℂ) * Complex.exp (-s * (t : ℂ))
      = Complex.Gamma ((k + 1 : ℝ) : ℂ) / s ^ ((k + 1 : ℝ) : ℂ) := by
  let L : ℂ → ℂ := fun w =>
    ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) ^ (k : ℂ) * Complex.exp (-w * (t : ℂ))
  have hbase_cont : ∀ w : ℂ,
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ (k : ℂ) * Complex.exp (-w * (t : ℂ)))
        (Set.Ioi 0) := by
    intro w
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.continuousOn.cpow_const
        (fun t ht => Complex.ofReal_mem_slitPlane.mpr ht)
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hLdiff : ∀ w : ℂ, 0 < w.re → DifferentiableAt ℂ L w := by
    intro z hz
    let F : ℂ → ℝ → ℂ := fun w t => (t : ℂ) ^ (k : ℂ) * Complex.exp (-w * (t : ℂ))
    let F' : ℂ → ℝ → ℂ := fun w t =>
      (t : ℂ) ^ (k : ℂ) * (Complex.exp (-w * (t : ℂ)) * (-(t : ℂ)))
    let r : ℝ := z.re / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hm : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) :=
      fun w => (hbase_cont w).aestronglyMeasurable measurableSet_Ioi
    have hintF : IntegrableOn (F z) (Set.Ioi 0) := by
      have hb : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-z.re * t)) (Set.Ioi 0) := by
        simpa only [Real.rpow_one] using
          integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := z.re) hk
            (by norm_num) hz
      refine Integrable.mono' hb ((hbase_cont z).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      dsimp [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
      simp only [Complex.ofReal_re]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
      rw [hre]
    have hm' : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      dsimp [F']
      have hc1 : ContinuousOn (fun t : ℝ =>
          ((t : ℂ) ^ (k : ℂ) * Complex.exp (-z * (t : ℂ))) * (-(t : ℂ))) (Set.Ioi 0) :=
        (hbase_cont z).mul (show ContinuousOn (fun t : ℝ => -(t : ℂ)) (Set.Ioi 0) by
          exact (Complex.continuous_ofReal.neg).continuousOn)
      simpa [mul_assoc] using hc1
    have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ w ∈ Metric.ball z r,
        ‖F' w t‖ ≤ t ^ (k + 1) * Real.exp (-r * t) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      intro w hw
      have hw' : r ≤ w.re := by
        have hn : ‖w - z‖ < r := by simpa [dist_eq_norm] using hw
        have hre := Complex.abs_re_le_norm (w - z)
        have hre' := (abs_le.mp (le_trans hre hn.le)).1
        simp only [sub_re] at hre'
        dsimp [r] at *
        linarith
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
      simp only [Complex.ofReal_re]
      have hre : (-w * (t : ℂ)).re = -w.re * t := by simp [Complex.mul_re]
      rw [hre]
      have hp : t ^ k * t = t ^ (k + 1) := by
        calc t ^ k * t = t ^ k * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (k + 1) := (Real.rpow_add ht k 1).symm
      calc t ^ k * (Real.exp (-w.re * t) * t)
          = (t ^ k * t) * Real.exp (-w.re * t) := by ring
        _ = t ^ (k + 1) * Real.exp (-w.re * t) := by rw [hp]
        _ ≤ t ^ (k + 1) * Real.exp (-r * t) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
            apply Real.exp_le_exp.mpr
            have ht0 : (0 : ℝ) < t := ht
            nlinarith [hw', ht0]
    have hboundint : IntegrableOn (fun t : ℝ => t ^ (k + 1) * Real.exp (-r * t))
        (Set.Ioi 0) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k + 1) (b := r)
          (by linarith) (by norm_num) hr
    have hd : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ w ∈ Metric.ball z r,
        HasDerivAt (fun w => F w t) (F' w t) w := by
      apply Filter.Eventually.of_forall
      intro t w hw
      simpa [F, F'] using (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul
        ((t : ℂ) ^ (k : ℂ))
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (s := Metric.ball z r) (μ := volume.restrict (Set.Ioi 0))
      (Metric.ball_mem_nhds z hr) (Filter.Eventually.of_forall hm)
      hintF hm' hbound hboundint hd
    simpa [L, F] using h.2.differentiableAt
  have hL : AnalyticOnNhd ℂ L {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (hLdiff w hw).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have hR : AnalyticOnNhd ℂ (fun w : ℂ =>
      Complex.Gamma ((k + 1 : ℝ) : ℂ) / w ^ ((k + 1 : ℝ) : ℂ)) {w : ℂ | 0 < w.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro w hw
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw)
    have hcp : DifferentiableAt ℂ (fun u : ℂ => u ^ ((k + 1 : ℝ) : ℂ)) w :=
      differentiableAt_id.cpow_const hslit
    have hwne : w ≠ 0 := by
      intro h; rw [h] at hw; simp at hw
    have hden : w ^ ((k + 1 : ℝ) : ℂ) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hwne)
    exact ((differentiableAt_const _).div hcp hden).differentiableWithinAt
  have hreal : ∀ r : ℝ, 0 < r →
      L (r : ℂ) = Complex.Gamma ((k + 1 : ℝ) : ℂ) / (r : ℂ) ^ ((k + 1 : ℝ) : ℂ) := by
    intro r hr
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi
      (a := ((k + 1 : ℝ) : ℂ)) (r := r)
      (by simpa using (show (0 : ℝ) < k + 1 by linarith)) hr
    have hcongr : ∫ t : ℝ in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (k : ℂ) * Complex.exp (-((r : ℂ)) * (t : ℂ))
        = ∫ t : ℝ in Set.Ioi (0 : ℝ),
            t ^ (((k + 1 : ℝ) : ℂ) - 1) * Complex.exp (-(r * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have h1 : (((k + 1 : ℝ) : ℂ) - 1) = (k : ℂ) := by push_cast; ring
      have h2 : (-(r : ℂ)) * (t : ℂ) = -((r : ℂ) * (t : ℂ)) := by ring
      dsimp only
      rw [h1, h2]
    have hconv : (1 / (r : ℂ)) ^ ((k + 1 : ℝ) : ℂ) * Complex.Gamma ((k + 1 : ℝ) : ℂ)
        = Complex.Gamma ((k + 1 : ℝ) : ℂ) / (r : ℂ) ^ ((k + 1 : ℝ) : ℂ) := by
      have h := Complex.div_cpow_ofReal_nonneg (a := (1 : ℝ)) (b := r) zero_le_one hr.le
        (((k + 1 : ℝ)) : ℂ)
      simp only [Complex.ofReal_one, one_cpow] at h
      rw [h]
      ring
    show ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) ^ (k : ℂ) * Complex.exp (-(r : ℂ) * (t : ℂ)) = _
    rw [hcongr, h, hconv]
  have hEq : Set.EqOn L (fun w : ℂ =>
      Complex.Gamma ((k + 1 : ℝ) : ℂ) / w ^ ((k + 1 : ℝ) : ℂ)) {w : ℂ | 0 < w.re} := by
    refine hL.eqOn_of_preconnected_of_mem_closure hR
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 : ℂ)) ?_ ?_
    · norm_num
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      let d : ℝ := min (ε / 2) 1
      have hd : 0 < d := lt_min (by linarith) (by norm_num)
      refine ⟨((1 + d : ℝ) : ℂ), ?_, ?_⟩
      · constructor
        · exact hreal (1 + d) (by linarith)
        · simp only [Set.mem_singleton_iff]
          intro h
          have h' := congr_arg Complex.re h
          simp only [Complex.ofReal_re, Complex.one_re] at h'
          linarith
      · rw [dist_eq_norm, norm_sub_rev]
        have he : ((1 + d : ℝ) : ℂ) - 1 = (d : ℂ) := by push_cast; ring
        rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  simpa [L] using hEq hs

/-- Gamma integral with complex exponent and complex scale. -/
private lemma integral_cpow_exp_neg_gen_qp94 {w s : ℂ} (hw : 0 < w.re) (hs : 0 < s.re) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-s * (t : ℂ))
      = Complex.Gamma w / s ^ w := by
  let L : ℂ → ℂ := fun z =>
    ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))
  have hbase_cont : ∀ z : ℂ,
      ContinuousOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ)))
        (Set.Ioi 0) := by
    intro z
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.continuousOn.cpow_const
        (fun t ht => Complex.ofReal_mem_slitPlane.mpr ht)
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hLdiff : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ L z := by
    intro z hz
    let F : ℂ → ℝ → ℂ := fun z t => (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))
    let F' : ℂ → ℝ → ℂ := fun z t =>
      (t : ℂ) ^ (w - 1) * (Complex.exp (-z * (t : ℂ)) * (-(t : ℂ)))
    let r : ℝ := z.re / 2
    have hr : 0 < r := by dsimp [r]; linarith
    have hm : ∀ z : ℂ, AEStronglyMeasurable (F z) (volume.restrict (Set.Ioi 0)) :=
      fun z => (hbase_cont z).aestronglyMeasurable measurableSet_Ioi
    have hintF : IntegrableOn (F z) (Set.Ioi 0) := by
      have hb : IntegrableOn (fun t : ℝ => t ^ (w.re - 1) * Real.exp (-z.re * t))
          (Set.Ioi 0) := by
        simpa only [Real.rpow_one] using
          integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := w.re - 1) (b := z.re)
            (by linarith) (by norm_num) hz
      refine Integrable.mono' hb ((hbase_cont z).aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      dsimp [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
      simp only [sub_re, one_re]
      have hre : (-z * (t : ℂ)).re = -z.re * t := by simp [Complex.mul_re]
      rw [hre]
    have hm' : AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioi 0)) := by
      apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
      dsimp [F']
      have hc1 : ContinuousOn (fun t : ℝ =>
          ((t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))) * (-(t : ℂ))) (Set.Ioi 0) :=
        (hbase_cont z).mul (show ContinuousOn (fun t : ℝ => -(t : ℂ)) (Set.Ioi 0) by
          exact (Complex.continuous_ofReal.neg).continuousOn)
      simpa [mul_assoc] using hc1
    have hbound : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ q ∈ Metric.ball z r,
        ‖F' q t‖ ≤ t ^ w.re * Real.exp (-r * t) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
      intro q hq
      have hq' : r ≤ q.re := by
        have hn : ‖q - z‖ < r := by simpa [dist_eq_norm] using hq
        have hre := Complex.abs_re_le_norm (q - z)
        have hre' := (abs_le.mp (le_trans hre hn.le)).1
        simp only [sub_re] at hre'
        dsimp [r] at *
        linarith
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
      simp only [sub_re, one_re]
      have hre : (-q * (t : ℂ)).re = -q.re * t := by simp [Complex.mul_re]
      rw [hre]
      have hp : t ^ (w.re - 1) * t = t ^ w.re := by
        calc t ^ (w.re - 1) * t = t ^ (w.re - 1) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((w.re - 1) + 1) := (Real.rpow_add ht (w.re - 1) 1).symm
          _ = t ^ w.re := by congr 1; ring
      calc t ^ (w.re - 1) * (Real.exp (-q.re * t) * t)
          = (t ^ (w.re - 1) * t) * Real.exp (-q.re * t) := by ring
        _ = t ^ w.re * Real.exp (-q.re * t) := by rw [hp]
        _ ≤ t ^ w.re * Real.exp (-r * t) := by
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ht.le _)
            apply Real.exp_le_exp.mpr
            have ht0 : (0 : ℝ) < t := ht
            nlinarith [hq', ht0]
    have hboundint : IntegrableOn (fun t : ℝ => t ^ w.re * Real.exp (-r * t))
        (Set.Ioi 0) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := w.re) (b := r)
          (by linarith) (by norm_num) hr
    have hd : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ q ∈ Metric.ball z r,
        HasDerivAt (fun z => F z t) (F' q t) q := by
      apply Filter.Eventually.of_forall
      intro t q hq
      simpa [F, F'] using (((hasDerivAt_id q).neg.mul_const (t : ℂ)).cexp).const_mul
        ((t : ℂ) ^ (w - 1))
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (s := Metric.ball z r) (μ := volume.restrict (Set.Ioi 0))
      (Metric.ball_mem_nhds z hr) (Filter.Eventually.of_forall hm)
      hintF hm' hbound hboundint hd
    simpa [L, F] using h.2.differentiableAt
  have hL : AnalyticOnNhd ℂ L {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (hLdiff z hz).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have hR : AnalyticOnNhd ℂ (fun z : ℂ => Complex.Gamma w / z ^ w) {z : ℂ | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    have hcp : DifferentiableAt ℂ (fun u : ℂ => u ^ w) z :=
      differentiableAt_id.cpow_const hslit
    have hzne : z ≠ 0 := by
      intro h; rw [h] at hz; simp at hz
    have hden : z ^ w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hzne)
    exact ((differentiableAt_const _).div hcp hden).differentiableWithinAt
  have hreal : ∀ r : ℝ, 0 < r →
      L (r : ℂ) = Complex.Gamma w / (r : ℂ) ^ w := by
    intro r hr
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := w) (r := r) hw hr
    have hcongr : ∫ t : ℝ in Set.Ioi (0 : ℝ),
        (t : ℂ) ^ (w - 1) * Complex.exp (-((r : ℂ)) * (t : ℂ))
        = ∫ t : ℝ in Set.Ioi (0 : ℝ),
            t ^ (w - 1) * Complex.exp (-(r * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have h2 : (-(r : ℂ)) * (t : ℂ) = -((r : ℂ) * (t : ℂ)) := by ring
      dsimp only
      rw [h2]
    have hconv : (1 / (r : ℂ)) ^ w * Complex.Gamma w = Complex.Gamma w / (r : ℂ) ^ w := by
      have h := Complex.div_cpow_ofReal_nonneg (a := (1 : ℝ)) (b := r) zero_le_one hr.le w
      simp only [Complex.ofReal_one, one_cpow] at h
      rw [h]
      ring
    show ∫ t : ℝ in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ (w - 1) * Complex.exp (-(r : ℂ) * (t : ℂ)) = _
    rw [hcongr, h, hconv]
  have hEq : Set.EqOn L (fun z : ℂ => Complex.Gamma w / z ^ w) {z : ℂ | 0 < z.re} := by
    refine hL.eqOn_of_preconnected_of_mem_closure hR
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := (1 : ℂ)) ?_ ?_
    · norm_num
    · apply Metric.mem_closure_iff.mpr
      intro ε hε
      let d : ℝ := min (ε / 2) 1
      have hd : 0 < d := lt_min (by linarith) (by norm_num)
      refine ⟨((1 + d : ℝ) : ℂ), ?_, ?_⟩
      · constructor
        · exact hreal (1 + d) (by linarith)
        · simp only [Set.mem_singleton_iff]
          intro h
          have h' := congr_arg Complex.re h
          simp only [Complex.ofReal_re, Complex.one_re] at h'
          linarith
      · rw [dist_eq_norm]
        have he : ((1 + d : ℝ) : ℂ) - 1 = (d : ℂ) := by push_cast; ring
        rw [norm_sub_rev, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  simpa [L] using hEq hs

/-- `∫₀^∞ t e^{-zt} dt = 1/z²`. -/
private lemma integral_t_exp_neg_qp94 {z : ℂ} (hz : 0 < z.re) :
    ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(z * (t : ℂ))) = 1 / z ^ 2 := by
  have h := integral_cpow_exp_neg_gen_qp94 (w := (2 : ℂ)) (s := z) (by norm_num) hz
  have he : ∫ t : ℝ in Set.Ioi (0 : ℝ),
      (t : ℂ) ^ ((2 : ℂ) - 1) * Complex.exp (-z * (t : ℂ))
      = ∫ t : ℝ in Set.Ioi (0 : ℝ), (t : ℂ) * Complex.exp (-(z * (t : ℂ))) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    have h1 : (2 : ℂ) - 1 = (1 : ℂ) := by norm_num
    rw [h1, Complex.cpow_one]
    have harg : -z * (t : ℂ) = -(z * (t : ℂ)) := by ring
    rw [harg]
  rw [he] at h
  have h2c : (2 : ℂ) = ((2 : ℕ) : ℂ) := by norm_num
  have hG : Complex.Gamma ((2 : ℕ) : ℂ) = 1 := by
    rw [show ((2 : ℕ) : ℂ) = (1 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 : ℂ) one_ne_zero]
    simp
  rw [h2c, Complex.cpow_natCast, hG] at h
  simpa using h

/-- `∫₀^∞ max(0, x - n) e^{-zx} dx = e^{-nz}/z²`. -/
private lemma integral_max_sub_mul_exp_neg_qp94 (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ),
        ((max 0 (x - (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))
      = Complex.exp (-(z * (n : ℂ))) / z ^ 2 := by
  let h : ℝ → ℂ := (Set.Ioi (0 : ℝ)).indicator
    (fun t : ℝ => (t : ℂ) * Complex.exp (-(z * ((t + (n : ℝ) : ℝ) : ℂ))))
  have e1 : (Set.Ioi (0 : ℝ)).indicator
      (fun x : ℝ => ((max 0 (x - (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))))
      = fun x : ℝ => h (x - (n : ℝ)) := by
    funext x
    simp only [h, Set.indicator, Set.mem_Ioi]
    by_cases hx : 0 < x
    · by_cases hxn : 0 < x - (n : ℝ)
      · rw [if_pos hx, if_pos hxn, max_eq_right hxn.le]
        push_cast; ring
      · rw [if_pos hx, if_neg hxn, max_eq_left (not_lt.mp hxn)]
        simp
    · have hxn : ¬ 0 < x - (n : ℝ) := by
        intro h'; exact hx (by linarith)
      rw [if_neg hx, if_neg hxn]
  rw [← integral_indicator measurableSet_Ioi, e1,
    integral_sub_right_eq_self (fun x : ℝ => h x) (n : ℝ), integral_indicator measurableSet_Ioi]
  have e2 : ∀ t : ℝ, (t : ℂ) * Complex.exp (-(z * ((t + (n : ℝ) : ℝ) : ℂ))) =
      Complex.exp (-(z * (n : ℂ))) * ((t : ℂ) * Complex.exp (-(z * (t : ℂ)))) := by
    intro t
    rw [show -(z * ((t + (n : ℝ) : ℝ) : ℂ)) = -(z * (t : ℂ)) + -(z * (n : ℂ)) by
      push_cast; ring, Complex.exp_add]
    ring
  simp_rw [e2]
  rw [integral_const_mul, integral_t_exp_neg_qp94 hz]
  ring

/-- `psi1r` is nonnegative. -/
private lemma psi1r_nonneg_qp94 (x : ℝ) : 0 ≤ psi1r x := by
  rw [psi1r]
  exact tsum_nonneg (fun n => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (le_max_left _ _))

/-- `psi1r x ≤ (log 4 + 4) x²` for `x ≥ 0`. -/
private lemma psi1r_le_sq_qp94 {x : ℝ} (hx : 0 ≤ x) :
    psi1r x ≤ (Real.log 4 + 4) * x ^ 2 := by
  rw [psi1r, tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
  · have hpos : ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
        Λ n * max 0 (x - (n : ℝ)) ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * x := by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finset.mem_range] at hn
      have hnle : n ≤ ⌊x⌋₊ := by omega
      have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hnle) (Nat.floor_le hx)
      have hmax : max 0 (x - (n : ℝ)) ≤ x :=
        max_le hx (by linarith [Nat.cast_nonneg (α := ℝ) n])
      exact mul_le_mul_of_nonneg_left hmax ArithmeticFunction.vonMangoldt_nonneg
    have hpsi_eq : ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n = Chebyshev.psi x := by
      rw [Chebyshev.psi_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]
    calc ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * max 0 (x - (n : ℝ))
        ≤ ∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n * x := hpos
      _ = (∑ n ∈ Finset.range (⌊x⌋₊ + 1), Λ n) * x := by rw [Finset.sum_mul]
      _ = Chebyshev.psi x * x := by rw [hpsi_eq]
      _ ≤ ((Real.log 4 + 4) * x) * x :=
          mul_le_mul_of_nonneg_right (Chebyshev.psi_le_const_mul_self hx) hx
      _ = (Real.log 4 + 4) * x ^ 2 := by ring
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hnlt : x < (n : ℝ) := by
      have h1 : ⌊x⌋₊ + 1 ≤ n := by omega
      have h2 : x < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one x
      exact lt_of_lt_of_le h2 (by exact_mod_cast h1)
    rw [max_eq_left (by linarith), mul_zero]

/-- `St a ≤ 2 (log 4 + 4) / a`. -/
private lemma St_le_inv_qp94 {a : ℝ} (ha : 0 < a) :
    St a ≤ 2 * (Real.log 4 + 4) / a := by
  rw [St_eq ha]
  have hcont : Continuous (fun x : ℝ => psi1r x * Real.exp (-(a * x))) :=
    psi1r_continuous.mul (by fun_prop)
  have hint : IntegrableOn (fun x : ℝ => (Real.log 4 + 4) * (x ^ (2 : ℝ) * Real.exp (-(a * x))))
      (Set.Ioi 0) :=
    (intOn_rpow (s := 2) (by norm_num) ha).const_mul _
  have hpsi_int : IntegrableOn (fun x : ℝ => psi1r x * Real.exp (-(a * x))) (Set.Ioi 0) := by
    refine Integrable.mono' hint hcont.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (psi1r_nonneg_qp94 x) (Real.exp_pos _).le)]
    calc psi1r x * Real.exp (-(a * x))
        ≤ ((Real.log 4 + 4) * x ^ 2) * Real.exp (-(a * x)) :=
          mul_le_mul_of_nonneg_right (psi1r_le_sq_qp94 hx.le) (Real.exp_pos _).le
      _ = (Real.log 4 + 4) * (x ^ (2 : ℝ) * Real.exp (-(a * x))) := by
          rw [Real.rpow_two]; ring
  have hmono : ∫ x in Set.Ioi (0 : ℝ), psi1r x * Real.exp (-(a * x)) ≤
      ∫ x in Set.Ioi (0 : ℝ), (Real.log 4 + 4) * (x ^ (2 : ℝ) * Real.exp (-(a * x))) := by
    refine integral_mono_ae hpsi_int hint ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    calc psi1r x * Real.exp (-(a * x))
        ≤ ((Real.log 4 + 4) * x ^ 2) * Real.exp (-(a * x)) :=
          mul_le_mul_of_nonneg_right (psi1r_le_sq_qp94 (le_of_lt hx)) (Real.exp_pos _).le
      _ = (Real.log 4 + 4) * (x ^ (2 : ℝ) * Real.exp (-(a * x))) := by
          rw [Real.rpow_two]; ring
  have heval : ∫ x in Set.Ioi (0 : ℝ),
      (Real.log 4 + 4) * (x ^ (2 : ℝ) * Real.exp (-(a * x))) = (Real.log 4 + 4) * (2 / a ^ 3) := by
    rw [integral_const_mul]
    have h := integral_rpow (s := 2) (by norm_num) ha
    rw [h]
    have hrw : (1 / a) ^ ((2 : ℝ) + 1) = 1 / a ^ 3 := by
      rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        one_div, inv_pow, one_div]
    have hG : Real.Gamma ((2 : ℝ) + 1) = 2 := by
      rw [show (2 : ℝ) + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 2]
      norm_num
    rw [hrw, hG]
    ring
  rw [heval] at hmono
  calc a ^ 2 * ∫ x in Set.Ioi (0 : ℝ), psi1r x * Real.exp (-(a * x))
      ≤ a ^ 2 * ((Real.log 4 + 4) * (2 / a ^ 3)) :=
        mul_le_mul_of_nonneg_left hmono (pow_nonneg ha.le 2)
    _ = 2 * (Real.log 4 + 4) / a := by field_simp

/-- On `Re z > 0`, `‖laplaceSeries z‖ ≤ 2 (log 4 + 4) / Re z`. -/
private lemma laplaceSeries_norm_le_qp94 {z : ℂ} (hz : 0 < z.re) :
    ‖laplaceSeries z‖ ≤ 2 * (Real.log 4 + 4) / z.re := by
  have hsum := summable_norm_laplace_qp94 hz
  refine (norm_tsum_le_tsum_norm hsum).trans ?_
  have heq : (fun n : ℕ => ‖(Λ n : ℂ) * Complex.exp (-(n : ℂ) * z)‖) =
      fun n : ℕ => Λ n * Real.exp (-(z.re * (n : ℝ))) := by
    funext n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_exp]
    have hre : (-(n : ℂ) * z).re = -(z.re * (n : ℝ)) := by
      simp [Complex.mul_re]
      ring
    rw [hre]
  rw [heq]
  exact St_le_inv_qp94 hz

/-- `max(0, x - n) e^{-zx}` is integrable on `(0, ∞)` for `Re z > 0`. -/
private lemma integrable_max_sub_exp_neg_qp94 (n : ℕ) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun x : ℝ =>
      ((max 0 (x - (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hb : Integrable (fun x : ℝ => x ^ (1 : ℝ) * Real.exp (-(z.re * x)))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    intOn_rpow (s := 1) (by norm_num) hz
  have hcont : ContinuousOn (fun x : ℝ =>
      ((max 0 (x - (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ)))) (Set.Ioi 0) := by
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp
        (continuous_const.max (continuous_id.sub continuous_const))).continuousOn
    · have hc : Continuous (fun x : ℝ => Complex.exp ((-z) * (x : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      simpa [neg_mul] using hc.continuousOn
  refine Integrable.mono' hb (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left 0 (x - (n : ℝ))), Complex.norm_exp]
  have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp [Complex.mul_re]
  rw [hre]
  have hmax : max 0 (x - (n : ℝ)) ≤ x :=
    max_le hx0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Real.rpow_one]
  exact mul_le_mul_of_nonneg_right hmax (Real.exp_pos _).le

/-- Laplace series as the Laplace transform of `psi1r`. -/
private lemma laplaceSeries_eq_integral_psi1r_qp94 {z : ℂ} (hz : 0 < z.re) :
    laplaceSeries z = z ^ 2 * ∫ x : ℝ in Set.Ioi (0 : ℝ),
      (psi1r x : ℂ) * Complex.exp (-(z * (x : ℂ))) := by
  have hpt : ∀ x : ℝ, (psi1r x : ℂ) =
      ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        ((max 0 (x - (n : ℝ)) : ℝ) : ℂ) := by
    intro x
    rw [psi1r, ofReal_tsum]
    apply tsum_congr
    intro n
    push_cast
    rfl
  let fn : ℕ → ℝ → ℂ := fun n x =>
    (Λ n : ℂ) * (((max 0 (x - (n : ℝ)) : ℝ) : ℂ) * Complex.exp (-(z * (x : ℂ))))
  have hF_int : ∀ n : ℕ, Integrable (fn n) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro n
    exact (integrable_max_sub_exp_neg_qp94 n hz).const_mul (Λ n : ℂ)
  have hI : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), ‖fn n x‖ =
      Λ n * Real.exp (-(z.re * (n : ℝ))) / z.re ^ 2 := by
    intro n
    have h1 : ∀ x : ℝ, ‖fn n x‖ =
        Λ n * (max 0 (x - (n : ℝ)) * Real.exp (-(z.re * x))) := by
      intro x
      dsimp [fn]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _), Complex.norm_exp]
      have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp [Complex.mul_re]
      rw [hre]
    simp_rw [h1]
    rw [integral_const_mul]
    rw [lap_shift hz (Nat.cast_nonneg (α := ℝ) n)]
    ring
  have hsum : Summable (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ), ‖fn n x‖) := by
    simp_rw [hI]
    have hS := (summable_St hz).mul_left ((z.re ^ 2)⁻¹)
    refine hS.congr (fun n => ?_)
    rw [div_eq_mul_inv]
    ring
  have hInner : ∀ n : ℕ, ∫ x in Set.Ioi (0 : ℝ), fn n x =
      (Λ n : ℂ) * Complex.exp (-(z * (n : ℂ))) / z ^ 2 := by
    intro n
    dsimp [fn]
    rw [integral_const_mul, integral_max_sub_mul_exp_neg_qp94 n hz]
    ring
  have hPoint : ∀ x : ℝ, (psi1r x : ℂ) * Complex.exp (-(z * (x : ℂ))) =
      ∑' n : ℕ, fn n x := by
    intro x
    rw [hpt x, ← tsum_mul_right]
    apply tsum_congr
    intro n
    dsimp [fn]
    ring
  have hIntegral : ∫ x in Set.Ioi (0 : ℝ), (psi1r x : ℂ) * Complex.exp (-(z * (x : ℂ)))
      = ∑' n : ℕ, ∫ x in Set.Ioi (0 : ℝ), fn n x := by
    have e : (fun x : ℝ => (psi1r x : ℂ) * Complex.exp (-(z * (x : ℂ))))
        = fun x : ℝ => ∑' n : ℕ, fn n x := funext hPoint
    rw [e]
    exact (integral_tsum_of_summable_integral_norm hF_int hsum).symm
  have hSumEval : ∑' n : ℕ, (∫ x in Set.Ioi (0 : ℝ), fn n x) =
      laplaceSeries z / z ^ 2 := by
    simp_rw [hInner]
    have hterm : ∀ n : ℕ, (Λ n : ℂ) * Complex.exp (-(z * (n : ℂ))) / z ^ 2 =
        (Λ n : ℂ) * Complex.exp (-(n : ℂ) * z) / z ^ 2 := by
      intro n
      rw [show -(z * (n : ℂ)) = -(n : ℂ) * z by ring]
    simp_rw [hterm]
    rw [tsum_div_const, laplaceSeries]
  rw [hIntegral, hSumEval]
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  rw [mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero 2 hz0)]

/-- Pointwise evaluation of the substituted log-power kernel. -/
private lemma logpow_exp_neg_point_qp94 (k : ℝ) (hk : 0 < k) (s : ℂ) (t : ℝ) :
    Real.exp (-t) • ((((Real.exp (-t) : ℝ) : ℂ) ^ (s - 1)) *
        (if 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 then
          (((Real.log (1 / Real.exp (-t))) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0))
      = if 0 < t then
          ((t : ℂ) ^ (k : ℂ) * Complex.exp (-s * (t : ℂ)) / (Real.Gamma (k + 1) : ℂ))
        else 0 := by
  by_cases ht : 0 < t
  · rw [if_pos ht]
    have hpos : 0 < Real.exp (-t) := Real.exp_pos _
    have hlt1 : Real.exp (-t) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    have hlog : Real.log (1 / Real.exp (-t)) = t := by
      rw [Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]
      ring
    have hif : (if 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 then
          (((Real.log (1 / Real.exp (-t))) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0)
        = (((t ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)) := by
      rw [if_pos ⟨hpos, hlt1⟩, hlog]
    have hprod : (((Real.exp (-t) : ℝ) : ℂ)) *
        ((((Real.exp (-t) : ℝ) : ℂ)) ^ (s - 1)) = Complex.exp (-s * (t : ℂ)) := by
      have hx0 : ((Real.exp (-t) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.exp_pos (-t)).ne'
      have hx1 : (((Real.exp (-t) : ℝ) : ℂ)) * ((((Real.exp (-t) : ℝ) : ℂ)) ^ (s - 1))
          = ((((Real.exp (-t) : ℝ) : ℂ)) ^ (1 : ℂ)) *
              ((((Real.exp (-t) : ℝ) : ℂ)) ^ (s - 1)) := by
        rw [Complex.cpow_one]
      rw [hx1, ← Complex.cpow_add _ _ hx0]
      rw [show (1 : ℂ) + (s - 1) = s by ring]
      rw [Complex.cpow_def_of_ne_zero hx0]
      have hlogC : Complex.log (((Real.exp (-t) : ℝ) : ℂ)) = ((-t : ℝ) : ℂ) := by
        rw [← Complex.ofReal_log (Real.exp_pos (-t)).le, Real.log_exp]
      rw [hlogC]
      congr 1
      push_cast
      ring
    calc Real.exp (-t) • ((((Real.exp (-t) : ℝ) : ℂ) ^ (s - 1)) *
          (if 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 then
            (((Real.log (1 / Real.exp (-t))) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0))
        = (((Real.exp (-t) : ℝ) : ℂ) * (((Real.exp (-t) : ℝ) : ℂ) ^ (s - 1))) *
            (if 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 then
              (((Real.log (1 / Real.exp (-t))) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) := by
            rw [Complex.real_smul]; ring
      _ = Complex.exp (-s * (t : ℂ)) * (((t ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)) := by
            rw [hprod, hif]
      _ = (t : ℂ) ^ (k : ℂ) * Complex.exp (-s * (t : ℂ)) / (Real.Gamma (k + 1) : ℂ) := by
            rw [Complex.ofReal_div, Complex.ofReal_cpow ht.le]
            ring
  · rw [if_neg ht]
    have hge1 : 1 ≤ Real.exp (-t) := Real.one_le_exp (by linarith [not_lt.mp ht])
    have hif : (if 0 < Real.exp (-t) ∧ Real.exp (-t) < 1 then
          (((Real.log (1 / Real.exp (-t))) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) = 0 := by
      rw [if_neg]
      intro hcond
      linarith [hcond.2]
    rw [hif, mul_zero, Complex.real_smul, mul_zero]

/-- The Mellin transform of the log-power kernel is a negative power. -/
private lemma mellin_logpow_qp94 (k : ℝ) (hk : 0 < k) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun y : ℝ =>
      if 0 < y ∧ y < 1 then (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) s
      = s ^ (-(k : ℂ) - 1) := by
  let F : ℝ → ℂ := fun y =>
    if 0 < y ∧ y < 1 then (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0
  let g : ℝ → ℂ := fun y => (y : ℂ) ^ (s - 1) * F y
  have hstep1 : mellin F s = ∫ y : ℝ in Set.Ioi (0 : ℝ), g y := by
    rw [mellin]
    have heq : (fun y : ℝ => (y : ℂ) ^ (s - 1) • F y) = g := by
      funext y
      simp [g, smul_eq_mul]
    rw [heq]
  have hstep2 : ∫ y : ℝ in Set.Ioi (0 : ℝ), g y =
      ∫ x : ℝ, Real.exp x • g (Real.exp x) := by
    rw [← integral_comp_exp g]
  have hstep3 : ∫ x : ℝ, Real.exp x • g (Real.exp x) =
      ∫ t : ℝ, Real.exp (-t) • g (Real.exp (-t)) := by
    have h := MeasureTheory.Measure.integral_comp_mul_left
      (fun x : ℝ => Real.exp x • g (Real.exp x)) (-1)
    simpa using h.symm
  have hpoint : (fun t : ℝ => Real.exp (-t) • g (Real.exp (-t))) =
      fun t : ℝ => if 0 < t then
        ((t : ℂ) ^ (k : ℂ) * Complex.exp (-s * (t : ℂ)) / (Real.Gamma (k + 1) : ℂ)) else 0 := by
    funext t
    simpa [g, F] using logpow_exp_neg_point_qp94 k hk s t
  have hind : (fun t : ℝ => if 0 < t then
        ((t : ℂ) ^ (k : ℂ) * Complex.exp (-s * (t : ℂ)) / (Real.Gamma (k + 1) : ℂ)) else 0)
      = Set.indicator (Set.Ioi (0 : ℝ)) (fun t : ℝ =>
          (t : ℂ) ^ (k : ℂ) * Complex.exp (-s * (t : ℂ)) / (Real.Gamma (k + 1) : ℂ)) := by
    funext t
    by_cases ht : 0 < t <;> simp [Set.indicator, ht]
  rw [hstep1, hstep2, hstep3, hpoint, hind, integral_indicator measurableSet_Ioi]
  rw [integral_div, integral_cpow_exp_neg_complex_qp94 k (by linarith) hs]
  have hΓpos : (0 : ℝ) < Real.Gamma (k + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hΓne : (Real.Gamma (k + 1) : ℂ) ≠ 0 := by exact_mod_cast hΓpos.ne'
  have hΓc : Complex.Gamma ((k + 1 : ℝ) : ℂ) = (Real.Gamma (k + 1) : ℂ) :=
    Complex.Gamma_ofReal (k + 1)
  rw [hΓc]
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs; simp at hs
  have hspowne : s ^ ((k + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl hsne)
  have hsimpl : ((Real.Gamma (k + 1) : ℂ) / s ^ ((k + 1 : ℝ) : ℂ)) /
      (Real.Gamma (k + 1) : ℂ) = (s ^ ((k + 1 : ℝ) : ℂ))⁻¹ := by
    field_simp [hΓne, hspowne]
  rw [hsimpl, ← Complex.cpow_neg]
  congr 1
  push_cast
  ring

/-- The log-power kernel is Mellin convergent on every positive vertical line. -/
private lemma integrable_logpow_mellin_qp94 (k : ℝ) (hk : 0 < k) {c : ℝ} (hc : 0 < c) :
    MellinConvergent (fun y : ℝ =>
      if 0 < y ∧ y < 1 then (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) c := by
  let F : ℝ → ℂ := fun y =>
    if 0 < y ∧ y < 1 then (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0
  let g : ℝ → ℂ := fun y => (y : ℂ) ^ ((c : ℂ) - 1) * F y
  change MellinConvergent F c
  have hiff : MellinConvergent F c ↔ IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    unfold MellinConvergent
    have heq : (fun y : ℝ => (y : ℂ) ^ ((c : ℂ) - 1) • F y) = g := by
      funext y
      simp [g, smul_eq_mul]
    rw [heq]
  rw [hiff]
  let K : ℝ → ℂ := fun t =>
    if 0 < t then ((t : ℂ) ^ (k : ℂ) * Complex.exp (-((c : ℂ)) * (t : ℂ)) /
      (Real.Gamma (k + 1) : ℂ)) else 0
  have hbase_int : IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ (k : ℂ) * Complex.exp (-((c : ℂ)) * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
    have hb : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-c * t)) (Set.Ioi (0 : ℝ)) := by
      simpa only [Real.rpow_one] using
        integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := k) (b := c)
          (by linarith) (by norm_num) hc
    have hcont : ContinuousOn (fun t : ℝ =>
        (t : ℂ) ^ (k : ℂ) * Complex.exp (-((c : ℂ)) * (t : ℂ))) (Set.Ioi (0 : ℝ)) := by
      apply ContinuousOn.mul
      · exact Complex.continuous_ofReal.continuousOn.cpow_const
          (fun t ht => Complex.ofReal_mem_slitPlane.mpr ht)
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    refine Integrable.mono' hb (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    simp only [Complex.ofReal_re]
    have hre : (-((c : ℂ)) * (t : ℂ)).re = -c * t := by simp [Complex.mul_re]
    rw [hre]
  have hposK : IntegrableOn K (Set.Ioi (0 : ℝ)) := by
    have hdiv : IntegrableOn (fun t : ℝ =>
        (t : ℂ) ^ (k : ℂ) * Complex.exp (-((c : ℂ)) * (t : ℂ)) /
          (Real.Gamma (k + 1) : ℂ)) (Set.Ioi 0) :=
      hbase_int.div_const (Real.Gamma (k + 1) : ℂ)
    refine MeasureTheory.IntegrableOn.congr_fun hdiv ?_ measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := ht
    dsimp [K]
    rw [if_pos ht0]
  have hnegK : IntegrableOn K (Set.Iic (0 : ℝ)) := by
    have hz : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Set.Iic (0 : ℝ)) := integrableOn_zero
    refine MeasureTheory.IntegrableOn.congr_fun hz ?_ measurableSet_Iic
    intro t ht
    dsimp [K]
    rw [if_neg (not_lt.mpr ht)]
  have hKint : Integrable K := by
    rw [← integrableOn_univ, ← (Set.Iic_union_Ioi (a := (0 : ℝ))), integrableOn_union]
    exact ⟨hnegK, hposK⟩
  have hHK : (fun x : ℝ => Real.exp x • g (Real.exp x)) =
      fun x : ℝ => K ((-1 : ℝ) * x) := by
    funext x
    have hpt := logpow_exp_neg_point_qp94 k hk (c : ℂ) (-x)
    simp only [neg_neg] at hpt
    rw [show (-1 : ℝ) * x = -x by ring]
    simpa [g, F, K] using hpt
  have hH : Integrable (fun x : ℝ => Real.exp x • g (Real.exp x)) := by
    have h := hKint.comp_mul_left' (R := (-1 : ℝ)) (by norm_num)
    rw [hHK]
    exact h
  exact (integrable_comp_exp g).mp hH

/-- Continuity of the log-power kernel at every positive point. -/
private lemma continuousAt_logpow_qp94 (k : ℝ) (hk : 0 < k) {x : ℝ} (hx : 0 < x) :
    ContinuousAt (fun y : ℝ =>
      if 0 < y ∧ y < 1 then (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · have hev : (fun y : ℝ => if 0 < y ∧ y < 1 then
          (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0)
        =ᶠ[nhds x] (fun y : ℝ => (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hx, hlt⟩] with y hy
      rw [if_pos ⟨hy.1, hy.2⟩]
    have hg : ContinuousAt (fun y : ℝ =>
        (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)) x := by
      have hinv : ContinuousAt (fun y : ℝ => 1 / y) x :=
        continuousAt_const.div continuousAt_id hx.ne'
      have hlog : ContinuousAt (fun y : ℝ => Real.log (1 / y)) x :=
        hinv.log (by positivity)
      have hpow : ContinuousAt (fun y : ℝ => (Real.log (1 / y)) ^ k) x :=
        hlog.rpow_const (Or.inr hk.le)
      have hdiv : ContinuousAt (fun y : ℝ =>
          (Real.log (1 / y)) ^ k / Real.Gamma (k + 1)) x := hpow.div_const _
      exact Complex.continuous_ofReal.continuousAt.comp hdiv
    exact hg.congr hev.symm
  · have hq : ContinuousAt (fun y : ℝ =>
        ((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ)) 1 := by
      have hinv : ContinuousAt (fun y : ℝ => 1 / y) 1 :=
        continuousAt_const.div continuousAt_id one_ne_zero
      have hlog : ContinuousAt (fun y : ℝ => Real.log (1 / y)) 1 :=
        hinv.log (by norm_num)
      have hpow : ContinuousAt (fun y : ℝ => (Real.log (1 / y)) ^ k) 1 :=
        hlog.rpow_const (Or.inr hk.le)
      exact hpow.div_const _
    have hq0 : ((Real.log (1 / 1)) ^ k / Real.Gamma (k + 1) : ℝ) = 0 := by
      simp [Real.zero_rpow hk.ne']
    have htend : Filter.Tendsto (fun y : ℝ =>
        ((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ)) (nhds 1) (nhds 0) := by
      have h := hq.tendsto
      rwa [hq0] at h
    have hf1 : (if (0 : ℝ) < 1 ∧ (1 : ℝ) < 1 then
        (((Real.log (1 / 1)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) = 0 := by
      rw [if_neg (by norm_num)]
    have hbound : ∀ y : ℝ,
        ‖(if 0 < y ∧ y < 1 then
          (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0)‖
        ≤ |((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ)| := by
      intro y
      split_ifs with hy
      · rw [Complex.norm_real, Real.norm_eq_abs]
      · simp
    have hg : Filter.Tendsto (fun y : ℝ =>
        |((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ)|) (nhds 1) (nhds 0) := by
      have h := htend.norm
      simpa only [Real.norm_eq_abs, abs_zero] using h
    have hnorm0 : Filter.Tendsto (fun y : ℝ =>
        ‖(if 0 < y ∧ y < 1 then
          (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0)‖) (nhds 1) (nhds 0) :=
      squeeze_zero (fun y => norm_nonneg _) hbound hg
    have ht0 : Filter.Tendsto (fun y : ℝ =>
        if 0 < y ∧ y < 1 then
          (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0) (nhds 1) (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    rw [ContinuousAt, hf1]
    exact ht0
  · have hev : (fun y : ℝ => if 0 < y ∧ y < 1 then
          (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0)
        =ᶠ[nhds x] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
      have hy1 : 1 < y := hy
      rw [if_neg]
      intro hcond
      linarith [hcond.2, hy1]
    exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℂ)) x)).congr hev.symm

/-- Inverse Mellin evaluation of the log-power kernel. -/
private lemma inverse_mellin_logpow_qp94 (k : ℝ) (hk : 1 < k) {c : ℝ} (hc : 0 < c) (a : ℝ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ y : ℝ,
      Complex.exp ((a : ℂ) * ((c : ℂ) + Complex.I * (y : ℂ))) *
        (((c : ℂ) + Complex.I * (y : ℂ)) ^ (-(k : ℂ) - 1))
      = (((if 0 < a then a ^ k / Real.Gamma (k + 1) else 0 : ℝ)) : ℂ) := by
  let f : ℝ → ℂ := fun y =>
    if 0 < y ∧ y < 1 then (((Real.log (1 / y)) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) else 0
  have hkpos : 0 < k := by linarith
  have hx : 0 < Real.exp (-a) := Real.exp_pos _
  have hconv : MellinConvergent f c := integrable_logpow_mellin_qp94 k hkpos hc
  have hv : Complex.VerticalIntegrable (mellin f) c := by
    unfold Complex.VerticalIntegrable
    have heq : (fun y : ℝ => mellin f ((c : ℂ) + y * Complex.I)) =
        fun y : ℝ => ((c : ℂ) + y * Complex.I) ^ (-(k : ℂ) - 1) := by
      funext y
      exact mellin_logpow_qp94 k hkpos (by simp [hc])
    rw [heq]
    have hint := integrable_cpow_vertical_qp94 k hk hc
    refine hint.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp
    congr 1
    ring
  have hcont_at : ContinuousAt f (Real.exp (-a)) :=
    continuousAt_logpow_qp94 k hkpos hx
  have hinv := mellinInv_mellin_eq c f hx hconv hv hcont_at
  unfold mellinInv at hinv
  simp only [smul_eq_mul, Complex.real_smul] at hinv
  have hxpow : ∀ w : ℂ, ((Real.exp (-a) : ℝ) : ℂ) ^ (-w) = Complex.exp ((a : ℂ) * w) := by
    intro w
    have hxne : ((Real.exp (-a) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.exp_pos (-a)).ne'
    rw [Complex.cpow_def_of_ne_zero hxne]
    have hlog : Complex.log ((Real.exp (-a) : ℝ) : ℂ) = ((-a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log (Real.exp_pos (-a)).le, Real.log_exp]
    rw [hlog]
    congr 1
    push_cast
    ring
  have hmell : ∀ y : ℝ, mellin f ((c : ℂ) + y * Complex.I) =
      ((c : ℂ) + y * Complex.I) ^ (-(k : ℂ) - 1) := by
    intro y
    exact mellin_logpow_qp94 k hkpos (by simp [hc])
  have hrewrite : (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, ((Real.exp (-a) : ℝ) : ℂ) ^ (-((c : ℂ) + y * Complex.I)) *
        mellin f ((c : ℂ) + y * Complex.I)
      = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, Complex.exp ((a : ℂ) * ((c : ℂ) + Complex.I * (y : ℂ))) *
        (((c : ℂ) + Complex.I * (y : ℂ)) ^ (-(k : ℂ) - 1)) := by
    congr 1
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    dsimp only
    rw [hmell y, hxpow ((c : ℂ) + y * Complex.I)]
    have hz : ((c : ℂ) + Complex.I * (y : ℂ)) = ((c : ℂ) + y * Complex.I) := by ring
    rw [hz]
  have hstep : (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, Complex.exp ((a : ℂ) * ((c : ℂ) + Complex.I * (y : ℂ))) *
        (((c : ℂ) + Complex.I * (y : ℂ)) ^ (-(k : ℂ) - 1)) = f (Real.exp (-a)) := by
    rw [← hrewrite]
    have hcoefc : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcoefc]
    exact hinv
  have hfval : f (Real.exp (-a)) =
      (((if 0 < a then a ^ k / Real.Gamma (k + 1) else 0 : ℝ)) : ℂ) := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · have hlt1 : ¬ (Real.exp (-a) < 1) := by
        have : 1 < Real.exp (-a) := by
          rw [Real.one_lt_exp_iff]; linarith
        linarith
      have hna : ¬ (0 < a) := not_lt.mpr ha.le
      dsimp [f]
      rw [if_neg (fun h => hlt1 h.2), if_neg hna]
      simp
    · have h1 : Real.exp (-(0 : ℝ)) = 1 := by norm_num
      have hna : ¬ ((0 : ℝ) < 0) := lt_irrefl 0
      dsimp [f]
      rw [h1, if_neg (fun h => by norm_num at h), if_neg hna]
      simp
    · have hlt1 : Real.exp (-a) < 1 := by
        rw [Real.exp_lt_one_iff]; linarith
      have h0 : 0 < Real.exp (-a) := Real.exp_pos _
      dsimp [f]
      rw [if_pos ⟨h0, hlt1⟩, if_pos ha]
      have hlog : Real.log (1 / Real.exp (-a)) = a := by
        rw [Real.log_div one_ne_zero (Real.exp_pos _).ne', Real.log_one, Real.log_exp]
        ring
      rw [hlog]
  rw [hstep, hfval]

/-- LEAF. Corrected source page 4, the fundamental relation of Section 2.
Laplace inversion and interchange with the absolutely convergent prime series.
The inversion formula is cited on page 2 eq. 5 from de Azevedo Pribitkin. -/
theorem weighted_eq_vertical (k : ℝ) (hk : 1 < k) (N : ℕ) (hN : 2 ≤ N) :
    weighted k N = verticalAverage (fun z => laplaceSeries z ^ 2) k N := by
  unfold verticalAverage
  set c : ℝ := 1 / (N : ℝ) with hc_def
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hc : 0 < c := by
    rw [hc_def]
    exact one_div_pos.mpr hNpos
  dsimp only
  let zf : ℝ → ℂ := fun y => ((c : ℂ) + Complex.I * (y : ℂ))
  have hzfre : ∀ y : ℝ, (zf y).re = c := by intro y; simp [zf]
  let Q : ℕ → ℂ := fun n =>
    (((if 0 < (N : ℝ) - n then ((N : ℝ) - n) ^ k / Real.Gamma (k + 1) else 0 : ℝ)) : ℂ)
  let Ft : ℕ → ℝ → ℂ := fun n y =>
    Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
      ((G n : ℂ) * Complex.exp (-(n : ℂ) * zf y))
  change weighted k N =
    (1 / (2 * Real.pi) : ℂ) * (N : ℂ) ^ (-(k : ℂ)) *
      ∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
        laplaceSeries (zf y) ^ 2
  have hzfc : Continuous zf :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
  have hcb : Continuous (fun y : ℝ => (zf y) ^ (-(k : ℂ) - 1)) := by
    simpa [zf] using continuous_cpow_vertical_qp94 k hc
  have hexp1 : Continuous (fun y : ℝ => Complex.exp ((N : ℂ) * zf y)) :=
    Complex.continuous_exp.comp (continuous_const.mul hzfc)
  have hexp2 : ∀ n : ℕ, Continuous (fun y : ℝ => Complex.exp (-(n : ℂ) * zf y)) :=
    fun n => Complex.continuous_exp.comp (continuous_const.mul hzfc)
  have hFtcont : ∀ n : ℕ, Continuous (Ft n) := by
    intro n
    dsimp [Ft]
    exact (hexp1.mul hcb).mul (continuous_const.mul (hexp2 n))
  have hFt_norm : ∀ n y, ‖Ft n y‖ =
      (G n * Real.exp ((N : ℝ) * c) * Real.exp (-((n : ℝ) * c))) *
        ‖zf y‖ ^ (-(k + 1)) := by
    intro n y
    have hw : -(k : ℂ) - 1 = ((-(k + 1) : ℝ) : ℂ) := by push_cast; ring
    have hre1 : ((N : ℂ) * zf y).re = (N : ℝ) * c := by
      simp [Complex.mul_re, hzfre y]
    have hre2 : (-(n : ℂ) * zf y).re = -((n : ℝ) * c) := by
      simp [Complex.mul_re, hzfre y]
    calc ‖Ft n y‖
        = ‖Complex.exp ((N : ℂ) * zf y)‖ * ‖(zf y) ^ (-(k : ℂ) - 1)‖ *
            (‖(G n : ℂ)‖ * ‖Complex.exp (-(n : ℂ) * zf y)‖) := by
            dsimp [Ft]; simp only [norm_mul]
      _ = Real.exp ((N : ℝ) * c) * ‖zf y‖ ^ (-(k + 1)) *
            (G n * Real.exp (-((n : ℝ) * c))) := by
            rw [Complex.norm_exp, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (G_nonneg n), hw, Complex.norm_cpow_real, hre1, hre2]
      _ = (G n * Real.exp ((N : ℝ) * c) * Real.exp (-((n : ℝ) * c))) *
            ‖zf y‖ ^ (-(k + 1)) := by ring
  have hbase_int : Integrable (fun y : ℝ => ‖zf y‖ ^ (-(k + 1))) := by
    have hcw := integrable_cpow_vertical_qp94 k hk hc
    have hnormeq : (fun y : ℝ => ‖((c : ℂ) + Complex.I * (y : ℂ)) ^ (-(k : ℂ) - 1)‖) =
        fun y : ℝ => ‖zf y‖ ^ (-(k + 1)) := by
      funext y
      have hw : -(k : ℂ) - 1 = ((-(k + 1) : ℝ) : ℂ) := by push_cast; ring
      simpa [hw, zf] using Complex.norm_cpow_real
        (x := ((c : ℂ) + Complex.I * (y : ℂ))) (y := -(k + 1))
    rw [← hnormeq]
    exact hcw.norm
  have hInt_n : ∀ n : ℕ, Integrable (Ft n) := by
    intro n
    have hbound := hbase_int.const_mul
      (G n * Real.exp ((N : ℝ) * c) * Real.exp (-((n : ℝ) * c)))
    refine Integrable.mono' hbound (hFtcont n).aestronglyMeasurable ?_
    filter_upwards with y
    rw [hFt_norm n y]
  have hsum_real : Summable (fun n : ℕ => G n * Real.exp (-((n : ℝ) * c))) := by
    have hG := summable_G_exp_qp94 (z := (c : ℂ)) (by simpa using hc)
    have hnorm := hG.norm
    refine hnorm.congr fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (G_nonneg n), Complex.norm_exp]
    have hre : (-(n : ℂ) * (c : ℂ)).re = -((n : ℝ) * c) := by simp [Complex.mul_re]
    rw [hre]
  have hsum_int : Summable (fun n : ℕ => ∫ y : ℝ, ‖Ft n y‖) := by
    have hEqF : (fun n : ℕ => ∫ y : ℝ, ‖Ft n y‖) =
        fun n : ℕ => (Real.exp ((N : ℝ) * c) * ∫ y : ℝ, ‖zf y‖ ^ (-(k + 1))) *
          (G n * Real.exp (-((n : ℝ) * c))) := by
      funext n
      have h1 : (fun y : ℝ => ‖Ft n y‖) =
          fun y : ℝ => (G n * Real.exp ((N : ℝ) * c) * Real.exp (-((n : ℝ) * c))) *
            ‖zf y‖ ^ (-(k + 1)) := by
        funext y; exact hFt_norm n y
      rw [h1, integral_const_mul]
      ring
    rw [hEqF]
    exact hsum_real.mul_left _
  have hpoint : ∀ y : ℝ, Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
        laplaceSeries (zf y) ^ 2 = ∑' n : ℕ, Ft n y := by
    intro y
    have hsq := laplaceSeries_sq_eq_tsum_qp94 (z := zf y) (by rw [hzfre y]; exact hc)
    rw [hsq]
    exact (tsum_mul_left (a := Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1))).symm
  have hInterchange : ∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
        laplaceSeries (zf y) ^ 2 = ∑' n : ℕ, ∫ y : ℝ, Ft n y := by
    rw [show ∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
          laplaceSeries (zf y) ^ 2 = ∫ y : ℝ, ∑' n : ℕ, Ft n y by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint]
    exact (integral_tsum_of_summable_integral_norm hInt_n hsum_int).symm
  have hInt_eval : ∀ n : ℕ, ∫ y : ℝ, Ft n y =
      (2 * Real.pi : ℂ) * ((G n : ℂ) * Q n) := by
    intro n
    have hpt : ∀ y : ℝ, Ft n y = (G n : ℂ) *
        (Complex.exp ((((N : ℝ) - n : ℝ) : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1)) := by
      intro y
      have hexp : Complex.exp ((N : ℂ) * zf y) * Complex.exp (-(n : ℂ) * zf y)
          = Complex.exp ((((N : ℝ) - n : ℝ) : ℂ) * zf y) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      dsimp [Ft]
      calc Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
            ((G n : ℂ) * Complex.exp (-(n : ℂ) * zf y))
          = (G n : ℂ) * ((Complex.exp ((N : ℂ) * zf y) * Complex.exp (-(n : ℂ) * zf y)) *
              (zf y) ^ (-(k : ℂ) - 1)) := by ring
        _ = (G n : ℂ) * (Complex.exp ((((N : ℝ) - n : ℝ) : ℂ) * zf y) *
              (zf y) ^ (-(k : ℂ) - 1)) := by rw [hexp]
    have hcongr : ∫ y : ℝ, Ft n y = ∫ y : ℝ, (G n : ℂ) *
        (Complex.exp ((((N : ℝ) - n : ℝ) : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpt
    rw [hcongr, integral_const_mul]
    have hinv := inverse_mellin_logpow_qp94 k hk hc ((N : ℝ) - n)
    have hcalc : ∫ y : ℝ, Complex.exp ((((N : ℝ) - n : ℝ) : ℂ) * zf y) *
          (zf y) ^ (-(k : ℂ) - 1) = (2 * Real.pi : ℂ) * Q n := by
      have h := congrArg (fun z : ℂ => (2 * Real.pi : ℂ) * z) hinv
      have hcoef : (2 * Real.pi : ℂ) * (1 / (2 * Real.pi) : ℂ) = 1 := by
        field_simp
      rw [← mul_assoc, hcoef, one_mul] at h
      simpa [zf, Q] using h
    rw [hcalc]
    ring
  have hVA : (1 / (2 * Real.pi) : ℂ) * (N : ℂ) ^ (-(k : ℂ)) *
      ∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * (zf y) ^ (-(k : ℂ) - 1) *
        laplaceSeries (zf y) ^ 2
      = (N : ℂ) ^ (-(k : ℂ)) * ∑' n : ℕ, ((G n : ℂ) * Q n) := by
    rw [hInterchange]
    have hts : (∑' n : ℕ, ∫ y : ℝ, Ft n y) =
        (2 * Real.pi : ℂ) * ∑' n : ℕ, ((G n : ℂ) * Q n) := by
      simp_rw [hInt_eval]
      rw [tsum_mul_left]
    rw [hts]
    have hcoef : (1 / (2 * Real.pi) : ℂ) * (2 * Real.pi : ℂ) = 1 := by
      field_simp
    calc (1 / (2 * Real.pi) : ℂ) * (N : ℂ) ^ (-(k : ℂ)) *
          ((2 * Real.pi : ℂ) * ∑' n : ℕ, ((G n : ℂ) * Q n))
        = ((1 / (2 * Real.pi) : ℂ) * (2 * Real.pi : ℂ)) *
            ((N : ℂ) ^ (-(k : ℂ)) * ∑' n : ℕ, ((G n : ℂ) * Q n)) := by ring
      _ = (N : ℂ) ^ (-(k : ℂ)) * ∑' n : ℕ, ((G n : ℂ) * Q n) := by
            rw [hcoef, one_mul]
  have hNpow : (N : ℂ) ^ (-(k : ℂ)) = (((N : ℝ) ^ (-k) : ℝ) : ℂ) := by
    have h := Complex.ofReal_cpow (x := (N : ℝ)) hNpos.le (-k)
    calc (N : ℂ) ^ (-(k : ℂ))
        = (((N : ℝ) : ℂ)) ^ (((-k : ℝ) : ℂ)) := by
            exact congrArg₂ (fun (a b : ℂ) => a ^ b)
              (by push_cast; rfl) (by push_cast; ring)
      _ = (((N : ℝ) ^ (-k) : ℝ) : ℂ) := h.symm
  have hterm_zero : ∀ n : ℕ, N ≤ n → Q n = 0 := by
    intro n hn
    have h : ¬ (0 < (N : ℝ) - n) := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    dsimp [Q]
    rw [if_neg h]
    simp
  let wterm : ℕ → ℝ := fun n =>
    G n * (1 - (n : ℝ) / N) ^ k / Real.Gamma (k + 1)
  have hterm : ∀ n ∈ Finset.range N,
      ((N : ℂ) ^ (-(k : ℂ))) * ((G n : ℂ) * Q n) = ((wterm n : ℝ) : ℂ) := by
    intro n hn
    rw [Finset.mem_range] at hn
    have hsubpos : 0 < (N : ℝ) - n := by
      have : (n : ℝ) < (N : ℝ) := by exact_mod_cast hn
      linarith
    have hQ : Q n = ((((N : ℝ) - n) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ) := by
      dsimp [Q]
      rw [if_pos hsubpos]
    have hNkpos : (0 : ℝ) < (N : ℝ) ^ k := Real.rpow_pos_of_pos hNpos k
    have hNkne : (N : ℝ) ^ k ≠ 0 := hNkpos.ne'
    have hΓneR : Real.Gamma (k + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hbase : (1 - (n : ℝ) / (N : ℝ)) = ((N : ℝ) - n) / (N : ℝ) := by
      field_simp
    have hpow : (1 - (n : ℝ) / (N : ℝ)) ^ k = ((N : ℝ) - n) ^ k / (N : ℝ) ^ k := by
      rw [hbase, Real.div_rpow (by linarith) hNpos.le]
    have hNinv : (N : ℝ) ^ (-k) = ((N : ℝ) ^ k)⁻¹ := Real.rpow_neg hNpos.le k
    have hreal : ((N : ℝ) ^ (-k)) * (G n * (((N : ℝ) - n) ^ k / Real.Gamma (k + 1))) =
        G n * ((((N : ℝ) - n) ^ k / (N : ℝ) ^ k) / Real.Gamma (k + 1)) := by
      rw [hNinv]
      field_simp [hNkne, hΓneR]
    calc ((N : ℂ) ^ (-(k : ℂ))) * ((G n : ℂ) * Q n)
        = (((N : ℝ) ^ (-k) : ℝ) : ℂ) * ((G n : ℂ) *
            ((((N : ℝ) - n) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)) := by
            rw [hNpow, hQ]
      _ = ((((N : ℝ) ^ (-k)) * (G n * (((N : ℝ) - n) ^ k / Real.Gamma (k + 1))) : ℝ) : ℂ) := by
            push_cast; ring
      _ = ((G n * ((((N : ℝ) - n) ^ k / (N : ℝ) ^ k) / Real.Gamma (k + 1)) : ℝ) : ℂ) := by
            rw [hreal]
      _ = ((wterm n : ℝ) : ℂ) := by
            dsimp [wterm]
            rw [hpow]
            congr 1
            ring
  have hsum_range : ∑' n : ℕ, ((G n : ℂ) * Q n) =
      ∑ n ∈ Finset.range N, ((G n : ℂ) * Q n) := by
    refine tsum_eq_sum (s := Finset.range N) ?_
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [hterm_zero n hn, mul_zero]
  have hsumN : ∑ n ∈ Finset.range N, ((G n : ℂ) * Q n) =
      ∑ n ∈ Finset.range (N + 1), ((G n : ℂ) * Q n) := by
    rw [Finset.sum_range_succ]
    have hzero : ((G N : ℂ) * Q N) = 0 := by
      rw [hterm_zero N (le_refl N), mul_zero]
    rw [hzero, add_zero]
  have hfinal : (N : ℂ) ^ (-(k : ℂ)) * ∑' n : ℕ, ((G n : ℂ) * Q n) = weighted k N := by
    calc (N : ℂ) ^ (-(k : ℂ)) * ∑' n : ℕ, ((G n : ℂ) * Q n)
        = ∑ n ∈ Finset.range N, ((N : ℂ) ^ (-(k : ℂ))) * ((G n : ℂ) * Q n) := by
            rw [hsum_range, Finset.mul_sum]
      _ = ∑ n ∈ Finset.range N, ((wterm n : ℝ) : ℂ) := by
            apply Finset.sum_congr rfl
            intro n hn
            exact hterm n hn
      _ = ∑ n ∈ Finset.range (N + 1), ((wterm n : ℝ) : ℂ) := by
            rw [Finset.sum_range_succ]
            have hz : wterm N = 0 := by
              dsimp [wterm]
              have h1 : (1 - (N : ℝ) / (N : ℝ)) = 0 := by
                field_simp
                ring
              rw [h1, Real.zero_rpow (by linarith : k ≠ 0)]
              simp
            rw [hz, Complex.ofReal_zero, add_zero]
      _ = ((∑ n ∈ Finset.range (N + 1), wterm n : ℝ) : ℂ) := by
            rw [Complex.ofReal_sum]
      _ = weighted k N := by
            rw [weighted]
  exact hfinal.symm.trans hVA.symm

/-- Integrability of the complex Gamma--Laplace integrand. -/
private lemma integrable_cpow_exp_neg_gen_v8m4 {w s : ℂ} (hw : 0 < w.re) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ (w - 1) * Complex.exp (-s * (t : ℂ)))
      (Set.Ioi 0) := by
  have hb : IntegrableOn (fun t : ℝ => t ^ (w.re - 1) * Real.exp (-s.re * t))
      (Set.Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := w.re - 1) (b := s.re)
        (by linarith) (by norm_num) hs
  have hc : ContinuousOn (fun t : ℝ =>
      (t : ℂ) ^ (w - 1) * Complex.exp (-s * (t : ℂ))) (Set.Ioi 0) := by
    apply ContinuousOn.mul
    · exact Complex.continuous_ofReal.continuousOn.cpow_const
        (fun t ht => Complex.ofReal_mem_slitPlane.mpr ht)
    · exact (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  refine Integrable.mono' hb (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
  simp only [sub_re, one_re, neg_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, sub_zero, mul_zero]
  exact le_rfl

/-- Complex-rate integrability of one zero term. -/
private lemma integrable_wt_complex_v8m4 {z : ℂ} (hz : 0 < z.re) (ρ : NZ) :
    Integrable (fun x : ℝ => wt x ρ.1 * Complex.exp (-(z * (x : ℂ))))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine Integrable.mono' ((intOn_sq hz).mul_const (hw ρ.1)) ?_ ?_
  · exact ((continuous_wt ρ).mul (by fun_prop)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp [Complex.mul_re]
    rw [hre]
    calc ‖wt x ρ.1‖ * Real.exp (-(z.re * x))
        ≤ (x + 1) ^ 2 * hw ρ.1 * Real.exp (-(z.re * x)) :=
          mul_le_mul_of_nonneg_right (norm_wt_le (le_of_lt hx) ρ) (Real.exp_pos _).le
      _ = (x + 1) ^ 2 * Real.exp (-(z.re * x)) * hw ρ.1 := by ring

/-- Complex-rate Laplace transform of one zero term. -/
private lemma integral_wt_complex_v8m4 {z : ℂ} (hz : 0 < z.re) (ρ : NZ) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ), wt x ρ.1 * Complex.exp (-(z * (x : ℂ))) =
      (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        (Gamma ρ.1 * z ^ (-(ρ.1 + 2))) := by
  have h0 : ρ.1 ≠ 0 := fun h => by
    have := ρ.2.2.1
    rw [h] at this
    simp at this
  have h1 : ρ.1 + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith [ρ.2.2.1]
  have hw : 0 < (ρ.1 + 2).re := by
    simp
    linarith [ρ.2.2.1]
  have e : ∀ x : ℝ, wt x ρ.1 * Complex.exp (-(z * (x : ℂ))) =
      ((analyticOrderNatAt riemannZeta ρ.1 : ℂ) / (ρ.1 * (ρ.1 + 1))) *
        ((x : ℂ) ^ (ρ.1 + 2 - 1) * Complex.exp (-z * (x : ℂ))) := by
    intro x
    rw [show ρ.1 + 2 - 1 = ρ.1 + 1 by ring]
    have hneg : -(z * (x : ℂ)) = -z * (x : ℂ) := by ring
    rw [hneg]
    unfold wt
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_cpow_exp_neg_gen_qp94 hw hz]
  rw [show ρ.1 + 2 = ρ.1 + 1 + 1 by ring, Gamma_add_one _ h1, Gamma_add_one _ h0,
    Complex.cpow_neg]
  push_cast
  field_simp

/-- Complex-rate Laplace transform of the full zero sum. -/
private lemma integral_W_complex_v8m4 {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ), W x * Complex.exp (-(z * (x : ℂ))) =
      ∑' ρ : NZ, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        (Gamma ρ.1 * z ^ (-(ρ.1 + 2))) := by
  letI : Countable NZ := NZ_countable
  set C := ∫ x : ℝ in Set.Ioi (0 : ℝ), (x + 1) ^ 2 * Real.exp (-(z.re * x))
  have hsum : Summable fun ρ : NZ =>
      ∫ x : ℝ in Set.Ioi (0 : ℝ), ‖wt x ρ.1 * Complex.exp (-(z * (x : ℂ)))‖ := by
    refine Summable.of_nonneg_of_le (fun ρ => integral_nonneg fun x => norm_nonneg _)
      (fun ρ => ?_) (summable_hw_NZ.mul_left C)
    rw [← integral_mul_const]
    refine setIntegral_mono_on (integrable_wt_complex_v8m4 hz ρ).norm
      ((intOn_sq hz).mul_const _) measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp [Complex.mul_re]
    rw [hre]
    calc ‖wt x ρ.1‖ * Real.exp (-(z.re * x))
        ≤ (x + 1) ^ 2 * hw ρ.1 * Real.exp (-(z.re * x)) :=
          mul_le_mul_of_nonneg_right (norm_wt_le (le_of_lt hx) ρ) (Real.exp_pos _).le
      _ = (x + 1) ^ 2 * Real.exp (-(z.re * x)) * hw ρ.1 := by ring
  have h := integral_tsum_of_summable_integral_norm
    (integrable_wt_complex_v8m4 hz) hsum
  simp_rw [integral_wt_complex_v8m4 hz] at h
  rw [h]
  congr 1
  funext x
  rw [W, tsum_mul_right]

/-- Laplace transform of the polynomial part of `psi1r`. -/
private lemma integral_poly_complex_v8m4 {z : ℂ} (hz : 0 < z.re) :
    ∫ x : ℝ in Set.Ioi (0 : ℝ),
      ((x : ℂ) ^ 2 / 2 - x * Real.log (2 * Real.pi)) * Complex.exp (-(z * (x : ℂ))) =
        1 / z ^ 3 - Real.log (2 * Real.pi) / z ^ 2 := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have h3 := integral_cpow_exp_neg_gen_qp94 (w := (3 : ℂ)) (s := z) (by norm_num) hz
  have h2 := integral_cpow_exp_neg_gen_qp94 (w := (2 : ℂ)) (s := z) (by norm_num) hz
  have hi3 := integrable_cpow_exp_neg_gen_v8m4 (w := (3 : ℂ)) (s := z) (by norm_num) hz
  have hi2 := integrable_cpow_exp_neg_gen_v8m4 (w := (2 : ℂ)) (s := z) (by norm_num) hz
  have hG2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one (1 : ℂ) one_ne_zero]
    simp
  have hG3 : Complex.Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = 2 + 1 by norm_num, Complex.Gamma_add_one (2 : ℂ) (by norm_num), hG2]
    norm_num
  have he : (fun x : ℝ =>
      ((x : ℂ) ^ 2 / 2 - x * Real.log (2 * Real.pi)) * Complex.exp (-(z * (x : ℂ)))) =
      (fun x : ℝ =>
        (1 / 2 : ℂ) * ((x : ℂ) ^ ((3 : ℂ) - 1) * Complex.exp (-z * (x : ℂ))) -
        (Real.log (2 * Real.pi) : ℂ) *
          ((x : ℂ) ^ ((2 : ℂ) - 1) * Complex.exp (-z * (x : ℂ)))) := by
    funext x
    have hpow3 : (x : ℂ) ^ ((3 : ℂ) - 1) = (x : ℂ) ^ 2 := by
      rw [show (3 : ℂ) - 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    have hpow2 : (x : ℂ) ^ ((2 : ℂ) - 1) = (x : ℂ) := by
      rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
    rw [hpow3, hpow2]
    have hneg : -(z * (x : ℂ)) = -z * (x : ℂ) := by ring
    rw [hneg]
    ring
  rw [he, integral_sub (hi3.const_mul (1 / 2 : ℂ))
    (hi2.const_mul (Real.log (2 * Real.pi) : ℂ)), integral_const_mul, integral_const_mul,
    h3, h2, hG3, hG2]
  simp only [Complex.cpow_ofNat]
  field_simp [hz0]

/-- Complex-rate integrability of the explicit-formula remainder. -/
private lemma integrable_Er_complex_v8m4 {z : ℂ} (hz : 0 < z.re) {K : ℝ}
    (hK : ∀ x : ℝ, 0 < x → ‖Er x‖ ≤ K * x ^ (1 / 2 : ℝ)) :
    Integrable (fun x : ℝ => Er x * Complex.exp (-(z * (x : ℂ))))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine Integrable.mono' ((intOn_rpow (s := 1 / 2) (by norm_num) hz).const_mul K) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
    exact ((Er_continuousAt hx).mul (by fun_prop)).continuousWithinAt
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp [Complex.mul_re]
    rw [hre]
    calc ‖Er x‖ * Real.exp (-(z.re * x))
        ≤ K * x ^ (1 / 2 : ℝ) * Real.exp (-(z.re * x)) :=
          mul_le_mul_of_nonneg_right (hK x hx) (Real.exp_pos _).le
      _ = K * (x ^ (1 / 2 : ℝ) * Real.exp (-(z.re * x))) := by ring

/-- Complex-rate integrability of the polynomial part. -/
private lemma integrable_poly_complex_v8m4 {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun x : ℝ =>
      ((x : ℂ) ^ 2 / 2 - x * Real.log (2 * Real.pi)) * Complex.exp (-(z * (x : ℂ))))
      (Set.Ioi 0) := by
  have hi3 := integrable_cpow_exp_neg_gen_v8m4 (w := (3 : ℂ)) (s := z) (by norm_num) hz
  have hi2 := integrable_cpow_exp_neg_gen_v8m4 (w := (2 : ℂ)) (s := z) (by norm_num) hz
  have h : IntegrableOn (fun x : ℝ =>
      (1 / 2 : ℂ) * ((x : ℂ) ^ ((3 : ℂ) - 1) * Complex.exp (-z * (x : ℂ))) -
        (Real.log (2 * Real.pi) : ℂ) *
          ((x : ℂ) ^ ((2 : ℂ) - 1) * Complex.exp (-z * (x : ℂ)))) (Set.Ioi 0) :=
    (hi3.const_mul (1 / 2 : ℂ)).sub (hi2.const_mul (Real.log (2 * Real.pi) : ℂ))
  refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have hpow3 : (x : ℂ) ^ ((3 : ℂ) - 1) = (x : ℂ) ^ 2 := by
    rw [show (3 : ℂ) - 1 = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  have hpow2 : (x : ℂ) ^ ((2 : ℂ) - 1) = (x : ℂ) := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.cpow_one]
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [hpow3, hpow2]
  have hneg : -(z * (x : ℂ)) = -z * (x : ℂ) := by ring
  rw [hneg]
  ring

/-- The exact left-line representation of `Er`. -/
private lemma Er_eq_left_line_v8m4 {x : ℝ} (hx : 0 < x) :
    Er x = (x : ℂ) * (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) := by
  have h := explicit_formula_psi1 hx
  rw [logDeriv_zeta_zero] at h
  have hZ : (∑' ρ : Zall, zterm x ρ) = ∑' ρ : NZ, zterm x ρ.1 := by
    rw [Zall_eq]
    rfl
  rw [hZ] at h
  unfold Er
  rw [psi1r_eq hx, h, ← xZ_eq hx]
  ring

/-- The explicit-formula remainder is integrable on the product of its two contours. -/
private lemma integrable_left_product_v8m4 {z : ℂ} (hz : 0 < z.re) :
    Integrable (Function.uncurry fun (x : ℝ) (t : ℝ) =>
      (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        Complex.exp (-(z * (x : ℂ))))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  obtain ⟨A, hApos, hA⟩ := left_bound
  have hline : Continuous (fun t : ℝ => (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
    fun_prop
  have hlog : Continuous (fun t : ℝ =>
      deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) /
        riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have h1 : (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num at hr
    have hA' := analyticAt_logDeriv h1
      (LeanLab.PNTPort.ZetaZeros.logDeriv_left_line.choose_spec.2 t).1
    exact ContinuousAt.comp
      (g := fun s : ℂ => deriv riemannZeta s / riemannZeta s)
      (f := fun t : ℝ => (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))
      hA'.continuousAt (by fun_prop)
  have hFcont : ContinuousOn (fun p : ℝ × ℝ =>
      PNTPort.ExplicitPsi1.F p.1 (((-1 / 2 : ℝ) : ℂ) + p.2 * Complex.I)) (Set.Ioi 0 ×ˢ Set.univ) := by
    unfold PNTPort.ExplicitPsi1.F
    apply ContinuousOn.mul
    · exact (hlog.comp continuous_snd).continuousOn.neg
    apply ContinuousOn.div
    · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.cpow
        (hline.comp continuous_snd).continuousOn
        (fun p hp => Complex.ofReal_mem_slitPlane.mpr hp.1)
    · exact ((hline.comp continuous_snd).mul
        ((hline.comp continuous_snd).add continuous_const)).continuousOn
    · intro p hp
      have h0 : (((-1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        norm_num at hr
      have h1 : (((-1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) + 1 ≠ 0 := by
        intro h
        have hr := congrArg Complex.re h
        norm_num at hr
      exact mul_ne_zero h0 h1
  have hcont : ContinuousOn (fun p : ℝ × ℝ =>
      (p.1 : ℂ) * PNTPort.ExplicitPsi1.F p.1 (((-1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) *
        Complex.exp (-(z * (p.1 : ℂ)))) (Set.Ioi 0 ×ˢ Set.univ) := by
    apply ContinuousOn.mul
    · exact (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul hFcont
    · fun_prop
  have hfx : Integrable (fun x : ℝ => A * (x ^ (1 / 2 : ℝ) * Real.exp (-(z.re * x))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (intOn_rpow (s := 1 / 2) (by norm_num) hz).const_mul A
  have hg : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
    integrable_one_add_norm (by norm_num)
  have hpOn : IntegrableOn (fun p : ℝ × ℝ =>
      (A * (p.1 ^ (1 / 2 : ℝ) * Real.exp (-(z.re * p.1)))) *
        (1 + ‖p.2‖) ^ (-(3 / 2 : ℝ))) (Set.Ioi 0 ×ˢ Set.univ) := by
    rw [Measure.volume_eq_prod]
    change Integrable _ ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ))
    rw [← Measure.prod_restrict (μ := volume) (ν := volume)
      (s := Set.Ioi (0 : ℝ)) (t := Set.univ)]
    simpa using hfx.mul_prod hg
  have hOn : IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 : ℂ) * PNTPort.ExplicitPsi1.F p.1 (((-1 / 2 : ℝ) : ℂ) + p.2 * Complex.I) *
        Complex.exp (-(z * (p.1 : ℂ)))) (Set.Ioi 0 ×ˢ Set.univ) := by
    refine hpOn.mono' (hcont.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)) ?_
    refine ae_restrict_of_forall_mem (measurableSet_Ioi.prod MeasurableSet.univ) fun p hp => ?_
    have hx : 0 < p.1 := hp.1
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx,
      Complex.norm_exp]
    have hre : (-(z * (p.1 : ℂ))).re = -(z.re * p.1) := by simp [Complex.mul_re]
    rw [hre]
    calc p.1 * ‖PNTPort.ExplicitPsi1.F p.1 (((-1 / 2 : ℝ) : ℂ) + p.2 * Complex.I)‖ *
          Real.exp (-(z.re * p.1))
        ≤ p.1 * (A * p.1 ^ (-1 / 2 : ℝ) * (1 + ‖p.2‖) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-(z.re * p.1)) := by
            gcongr
            exact hA p.1 hx p.2
      _ = (A * (p.1 ^ (1 / 2 : ℝ) * Real.exp (-(z.re * p.1)))) *
          (1 + ‖p.2‖) ^ (-(3 / 2 : ℝ)) := by
            have hxpow : p.1 * p.1 ^ (-1 / 2 : ℝ) = p.1 ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_one_add' hx.le (by norm_num)]
              norm_num
            calc p.1 * (A * p.1 ^ (-1 / 2 : ℝ) * (1 + ‖p.2‖) ^ (-(3 / 2 : ℝ))) *
                Real.exp (-(z.re * p.1)) =
                A * ((p.1 * p.1 ^ (-1 / 2 : ℝ)) * Real.exp (-(z.re * p.1))) *
                  (1 + ‖p.2‖) ^ (-(3 / 2 : ℝ)) := by ring
              _ = _ := by rw [hxpow]
  rw [Measure.volume_eq_prod] at hOn
  change Integrable _ ((volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) at hOn
  rw [← Measure.prod_restrict (μ := volume) (ν := volume)
    (s := Set.Ioi (0 : ℝ)) (t := Set.univ)] at hOn
  rw [Function.uncurry_def]
  simpa using hOn

/-- Evaluation of one `x`-fiber of the remainder's product integral. -/
private lemma integral_x_F_exp_v8m4 {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    z ^ 2 * ∫ x : ℝ in Set.Ioi (0 : ℝ),
      (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        Complex.exp (-(z * (x : ℂ))) =
      Gamma (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        (-(deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) /
          riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))) *
        z ^ (-(((-1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * Complex.I
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hs0 : s ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    dsimp [s] at hr
    norm_num at hr
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    dsimp [s] at hr
    norm_num at hr
  have hre : 0 < (s + 2).re := by
    dsimp [s]
    norm_num
  have hgen := integral_cpow_exp_neg_gen_qp94 (w := s + 2) (s := z) hre hz
  have hgen' : ∫ x : ℝ in Set.Ioi (0 : ℝ),
      (x : ℂ) ^ (s + 2 - 1) * Complex.exp (-z * (x : ℂ)) =
        Complex.Gamma (s + 2) * z ^ (-(s + 2)) := by
    rw [hgen, Complex.cpow_neg]
    ring
  have he : ∀ x ∈ Set.Ioi (0 : ℝ),
      (x : ℂ) * PNTPort.ExplicitPsi1.F x s * Complex.exp (-(z * (x : ℂ))) =
        (-(deriv riemannZeta s / riemannZeta s) / (s * (s + 1))) *
          ((x : ℂ) ^ (s + 2 - 1) * Complex.exp (-z * (x : ℂ))) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    rw [show s + 2 - 1 = s + 1 by ring]
    have hneg : -(z * (x : ℂ)) = -z * (x : ℂ) := by ring
    rw [hneg]
    unfold PNTPort.ExplicitPsi1.F
    simp only [Complex.cpow_add _ _ hx0, Complex.cpow_one]
    ring
  have hcongr : ∫ x : ℝ in Set.Ioi (0 : ℝ),
      (x : ℂ) * PNTPort.ExplicitPsi1.F x s * Complex.exp (-(z * (x : ℂ))) =
        ∫ x : ℝ in Set.Ioi (0 : ℝ),
          (-(deriv riemannZeta s / riemannZeta s) / (s * (s + 1))) *
            ((x : ℂ) ^ (s + 2 - 1) * Complex.exp (-z * (x : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi he
  rw [hcongr, integral_const_mul, hgen']
  rw [show s + 2 = s + 1 + 1 by ring, Gamma_add_one _ hs1, Gamma_add_one _ hs0]
  rw [show s + 1 + 1 = s + 2 by ring]
  have hpow : z ^ 2 * z ^ (-(s + 2)) = z ^ (-s) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hz0]
    congr 1
    ring
  have hfactor : z ^ 2 * ((-(deriv riemannZeta s / riemannZeta s) / (s * (s + 1))) *
      ((s + 1) * (s * Gamma s) * z ^ (-(s + 2)))) =
      (-(deriv riemannZeta s / riemannZeta s) / (s * (s + 1))) *
        ((s + 1) * (s * Gamma s)) * (z ^ 2 * z ^ (-(s + 2))) := by ring
  rw [hfactor, hpow]
  field_simp [hs0, hs1] <;> dsimp [s] <;> ring

/-- The explicit formula for the Laplace series at a complex rate. -/
private lemma laplaceSeries_sub_laplaceMain_v8m4 {z : ℂ} (hz : 0 < z.re) :
    laplaceSeries z - laplaceMain z = z ^ 2 *
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Er x * Complex.exp (-(z * (x : ℂ))) := by
  obtain ⟨K, hK0, hK⟩ := Er_bound
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hpoly := integrable_poly_complex_v8m4 hz
  have hWi : Integrable (fun x : ℝ => W x * Complex.exp (-(z * (x : ℂ))))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Integrable.mono' ((intOn_sq hz).mul_const (∑' ρ : NZ, hw ρ.1)) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable (fun x hx => ?_) measurableSet_Ioi
      exact ((W_continuousAt hx).mul (by fun_prop)).continuousWithinAt
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(z * (x : ℂ))).re = -(z.re * x) := by simp [Complex.mul_re]
      rw [hre]
      calc ‖W x‖ * Real.exp (-(z.re * x))
          ≤ (x + 1) ^ 2 * (∑' ρ : NZ, hw ρ.1) * Real.exp (-(z.re * x)) :=
            mul_le_mul_of_nonneg_right (norm_W_le (le_of_lt hx)) (Real.exp_pos _).le
        _ = (x + 1) ^ 2 * Real.exp (-(z.re * x)) * ∑' ρ : NZ, hw ρ.1 := by ring
  have hEi := integrable_Er_complex_v8m4 hz hK
  have hsplit : ∀ x : ℝ, (psi1r x : ℂ) * Complex.exp (-(z * (x : ℂ))) =
      ((x : ℂ) ^ 2 / 2 - x * Real.log (2 * Real.pi)) * Complex.exp (-(z * (x : ℂ))) -
        W x * Complex.exp (-(z * (x : ℂ))) + Er x * Complex.exp (-(z * (x : ℂ))) := by
    intro x
    unfold Er
    ring
  have hI : ∫ x : ℝ in Set.Ioi (0 : ℝ), (psi1r x : ℂ) * Complex.exp (-(z * (x : ℂ))) =
      (1 / z ^ 3 - Real.log (2 * Real.pi) / z ^ 2) -
        (∑' ρ : NZ, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
          (Gamma ρ.1 * z ^ (-(ρ.1 + 2)))) +
        ∫ x : ℝ in Set.Ioi (0 : ℝ), Er x * Complex.exp (-(z * (x : ℂ))) := by
    simp_rw [hsplit]
    have h := integral_add (hpoly.sub hWi) hEi
    simp only [Pi.sub_apply] at h
    rw [h, integral_sub hpoly hWi, integral_poly_complex_v8m4 hz, integral_W_complex_v8m4 hz]
  rw [laplaceSeries_eq_integral_psi1r_qp94 hz, hI]
  unfold laplaceMain zeroSum NontrivialZero
  rw [mul_add, mul_sub, ← tsum_mul_left]
  have hpow : ∀ ρ : ℂ, z ^ 2 * z ^ (-(ρ + 2)) = z ^ (-ρ) := by
    intro ρ
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hz0]
    congr 1
    ring
  have e3 : ∀ ρ : NZ, z ^ 2 * ((analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      (Gamma ρ.1 * z ^ (-(ρ.1 + 2)))) =
      (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (Gamma ρ.1 * z ^ (-ρ.1)) := by
    intro ρ
    rw [← hpow ρ.1]
    ring
  simp_rw [e3]
  field_simp
  ring

/-- The complex Laplace remainder as an integral over the left explicit-formula line. -/
private lemma laplaceSeries_sub_laplaceMain_eq_left_line_v8m4 {z : ℂ} (hz : 0 < z.re) :
    laplaceSeries z - laplaceMain z = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, Gamma (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        (-(deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) /
          riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))) *
        z ^ (-(((-1 / 2 : ℝ) : ℂ) + t * Complex.I)) := by
  have hpoint : ∀ x ∈ Set.Ioi (0 : ℝ), Er x * Complex.exp (-(z * (x : ℂ))) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
          Complex.exp (-(z * (x : ℂ))) := by
    intro x hx
    have hint : (∫ t : ℝ, (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        Complex.exp (-(z * (x : ℂ)))) =
        (x : ℂ) * Complex.exp (-(z * (x : ℂ))) *
          ∫ t : ℝ, PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring
    rw [Er_eq_left_line_v8m4 hx, hint]
    ring
  have hI : ∫ x : ℝ in Set.Ioi (0 : ℝ), Er x * Complex.exp (-(z * (x : ℂ))) =
      (1 / (2 * Real.pi) : ℂ) * ∫ x : ℝ in Set.Ioi (0 : ℝ), ∫ t : ℝ,
        (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
          Complex.exp (-(z * (x : ℂ))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi hpoint, integral_const_mul]
  rw [laplaceSeries_sub_laplaceMain_v8m4 hz, hI,
    integral_integral_swap (integrable_left_product_v8m4 hz)]
  have hfact : z ^ 2 * ((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∫ x : ℝ in Set.Ioi (0 : ℝ),
      (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        Complex.exp (-(z * (x : ℂ)))) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, z ^ 2 *
        ∫ x : ℝ in Set.Ioi (0 : ℝ),
          (x : ℂ) * PNTPort.ExplicitPsi1.F x (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
            Complex.exp (-(z * (x : ℂ))) := by
    rw [integral_const_mul]
    ring
  rw [hfact]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (integral_x_F_exp_v8m4 hz)

/-- Two-sided form of the lab's Gamma estimate on `Re s = 1/2`. -/
private lemma gamma_half_abs_v8m4 (t : ℝ) :
    ‖Gamma (1 / 2 + t * Complex.I)‖ * Real.exp (Real.pi * |t| / 2) ≤
      Real.sqrt (2 * Real.pi) := by
  by_cases ht : 0 ≤ t
  · simpa [abs_of_nonneg ht] using LeanLab.PNTPort.ZetaZeros.norm_Gamma_half_mul_exp_le t
  · have hc : (1 / 2 : ℂ) + (-t : ℝ) * Complex.I =
        (starRingEnd ℂ) (1 / 2 + t * Complex.I) := by
      apply Complex.ext <;> simp
    have h := LeanLab.PNTPort.ZetaZeros.norm_Gamma_half_mul_exp_le (-t)
    rw [hc, Complex.Gamma_conj, norm_conj] at h
    simpa [abs_of_neg (lt_of_not_ge ht)] using h

/-- A uniform lower bound for the denominator on the left line. -/
private lemma norm_left_line_ge_v8m4 (t : ℝ) :
    (1 + |t|) / 4 ≤ ‖((-1 / 2 : ℝ) : ℂ) + t * Complex.I‖ := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * Complex.I
  change (1 + |t|) / 4 ≤ ‖s‖
  have ht : |t| ≤ ‖s‖ := by
    simpa [s] using Complex.abs_im_le_norm s
  have hr : (1 : ℝ) / 2 ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    have he : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
    simpa [s, he] using h
  nlinarith

/-- Gamma on the left explicit-formula line. -/
private lemma gamma_left_line_bound_v8m4 (t : ℝ) :
    ‖Gamma (((-1 / 2 : ℝ) : ℂ) + t * Complex.I)‖ ≤
      4 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)) / (1 + |t|) := by
  let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * Complex.I
  have hs0 : s ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    dsimp [s] at hr
    norm_num at hr
  have hrec : Gamma (1 / 2 + t * Complex.I) = s * Gamma s := by
    rw [show (1 / 2 : ℂ) + t * Complex.I = s + 1 by dsimp [s]; push_cast; ring,
      Gamma_add_one _ hs0]
  have key : ‖Gamma s‖ * Real.exp (Real.pi * |t| / 2) * (1 + |t|) ≤
      4 * Real.sqrt (2 * Real.pi) := by
    calc ‖Gamma s‖ * Real.exp (Real.pi * |t| / 2) * (1 + |t|)
        ≤ ‖Gamma s‖ * Real.exp (Real.pi * |t| / 2) * (4 * ‖s‖) := by
          gcongr
          change 1 + |t| ≤ 4 * ‖s‖
          have hn := norm_left_line_ge_v8m4 t
          change (1 + |t|) / 4 ≤ ‖s‖ at hn
          nlinarith
      _ = 4 * (‖Gamma (1 / 2 + t * Complex.I)‖ * Real.exp (Real.pi * |t| / 2)) := by
          rw [hrec, norm_mul]
          ring
      _ ≤ 4 * Real.sqrt (2 * Real.pi) := by
          gcongr
          exact gamma_half_abs_v8m4 t
  change ‖Gamma s‖ ≤ _
  rw [le_div_iff₀ (by positivity : 0 < 1 + |t|), Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _)]
  convert key using 1 <;> ring

/-- A small-power exponential majorant on the whole real line. -/
private lemma integrable_rpow_exp_abs_v8m4 {η δ : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hδ : 0 < δ) :
    Integrable (fun t : ℝ => (1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|))) ∧
      ∫ t : ℝ, (1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|)) ≤
        2 * ((1 / δ) ^ η * Real.Gamma η) := by
  have hb : IntegrableOn (fun t : ℝ => t ^ (η - 1) * Real.exp (-(δ * t)))
      (Set.Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := η - 1) (b := δ)
        (by linarith) (by norm_num) hδ
  have hpos0 : IntegrableOn (fun t : ℝ => (1 + t) ^ (η - 1) * Real.exp (-(δ * t)))
      (Set.Ioi 0) := by
    refine Integrable.mono' hb ?_ ?_
    · exact ((continuousOn_const.add continuousOn_id).rpow_const
        (fun t ht => Or.inl (by
          have ht0 : 0 < t := ht
          exact ne_of_gt (by linarith : 0 < 1 + t)))).mul
          (by fun_prop) |>.aestronglyMeasurable measurableSet_Ioi
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le)]
      have hp : (1 + t) ^ (η - 1) ≤ t ^ (η - 1) :=
        Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  have hpos : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|)))
      (Set.Ioi 0) :=
    hpos0.congr_fun (fun t ht => by rw [abs_of_pos ht]) measurableSet_Ioi
  have hneg : IntegrableOn (fun t : ℝ => (1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|)))
      (Set.Iio 0) := by
    have hp' : IntegrableOn (fun t : ℝ => (1 + t) ^ (η - 1) * Real.exp (-(δ * t)))
        (Set.Ioi (-(0 : ℝ))) := by simpa only [neg_zero] using hpos0
    have h := MeasureTheory.IntegrableOn.comp_neg_Iio (c := (0 : ℝ)) hp'
    refine h.congr_fun ?_ measurableSet_Iio
    intro t ht
    dsimp only
    rw [abs_of_neg ht]
  have hneg' := (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg
  have hfull : Integrable (fun t : ℝ => (1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|))) := by
    rw [← integrableOn_univ, ← (Set.Iic_union_Ioi (a := (0 : ℝ))), integrableOn_union]
    exact ⟨hneg', hpos⟩
  refine ⟨hfull, ?_⟩
  have hmono : ∫ t : ℝ in Set.Ioi (0 : ℝ), (1 + t) ^ (η - 1) * Real.exp (-(δ * t)) ≤
      ∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ (η - 1) * Real.exp (-(δ * t)) := by
    refine setIntegral_mono_on hpos0 hb measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := ht
    have hp : (1 + t) ^ (η - 1) ≤ t ^ (η - 1) :=
      Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith)
    exact mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
  calc ∫ t : ℝ, (1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|)) =
      2 * ∫ t : ℝ in Set.Ioi (0 : ℝ), (1 + t) ^ (η - 1) * Real.exp (-(δ * t)) := by
        exact integral_comp_abs (f := fun t : ℝ => (1 + t) ^ (η - 1) * Real.exp (-(δ * t)))
    _ ≤ 2 * ∫ t : ℝ in Set.Ioi (0 : ℝ), t ^ (η - 1) * Real.exp (-(δ * t)) := by
        exact mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = 2 * ((1 / δ) ^ η * Real.Gamma η) := by
        rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hη hδ]

/-- Logarithm bounded by an arbitrary positive power. -/
private lemma log_add_three_le_v8m4 {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {u : ℝ}
    (hu : 0 ≤ u) : Real.log (u + 3) ≤ (3 / η) * (1 + u) ^ η := by
  have hlog := Real.log_le_rpow_div (show 0 ≤ u + 3 by linarith) hη
  have hpow : (u + 3) ^ η ≤ 3 * (1 + u) ^ η := by
    have hle : u + 3 ≤ 3 * (1 + u) := by linarith
    have h := Real.rpow_le_rpow (by linarith : 0 ≤ u + 3) hle hη.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (by positivity : 0 ≤ 1 + u)] at h
    have h3 : (3 : ℝ) ^ η ≤ 3 := by
      calc (3 : ℝ) ^ η ≤ 3 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hη1
      _ = 3 := Real.rpow_one _
    exact h.trans (by gcongr)
  calc Real.log (u + 3) ≤ (u + 3) ^ η / η := hlog
    _ ≤ (3 * (1 + u) ^ η) / η := div_le_div_of_nonneg_right hpow hη.le
    _ = (3 / η) * (1 + u) ^ η := by ring

/-- The left-line integral is bounded by a small negative power of its sector angle. -/
private lemma left_line_norm_le_v8m4 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re →
      ‖(1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        Gamma (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
          (-(deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) /
            riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))) *
          z ^ (-(((-1 / 2 : ℝ) : ℂ) + t * Complex.I))‖ ≤
        C * ‖z‖ ^ (1 / 2 : ℝ) * (1 / (Real.pi / 2 - |Complex.arg z|)) ^ η := by
  obtain ⟨CL, hCL, hL⟩ := LeanLab.PNTPort.ZetaZeros.logDeriv_left_line
  refine ⟨(1 / (2 * Real.pi)) *
    (4 * Real.sqrt (2 * Real.pi) * CL * (3 / η) * (2 * Real.Gamma η)), by positivity, ?_⟩
  intro z hz
  let δ : ℝ := Real.pi / 2 - |Complex.arg z|
  let D : ℝ := 4 * Real.sqrt (2 * Real.pi) * CL * (3 / η) * ‖z‖ ^ (1 / 2 : ℝ)
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    simp at hz
  have hδ : 0 < δ := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    dsimp [δ]
    linarith
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hzpow : ∀ t : ℝ, ‖z ^ (-(((-1 / 2 : ℝ) : ℂ) + t * Complex.I))‖ ≤
      ‖z‖ ^ (1 / 2 : ℝ) * Real.exp (|t| * |Complex.arg z|) := by
    intro t
    let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * Complex.I
    have hc : ‖z ^ (-s)‖ = ‖z‖ ^ (-s.re) * Real.exp (Complex.arg z * s.im) := by
      rw [Complex.norm_cpow_of_ne_zero hz0]
      simp [Real.exp_neg, div_eq_mul_inv]
    have hre : -s.re = 1 / 2 := by
      dsimp [s]
      norm_num
    have him : s.im = t := by simp [s]
    rw [hc, hre, him]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
    apply Real.exp_le_exp.mpr
    calc Complex.arg z * t ≤ |Complex.arg z * t| := le_abs_self _
      _ = |Complex.arg z| * |t| := abs_mul _ _
      _ = |t| * |Complex.arg z| := by ring
  have hpoint : ∀ t : ℝ,
      ‖Gamma (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        (-(deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) /
          riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))) *
        z ^ (-(((-1 / 2 : ℝ) : ℂ) + t * Complex.I))‖ ≤
        D * ((1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|))) := by
    intro t
    let s : ℂ := ((-1 / 2 : ℝ) : ℂ) + t * Complex.I
    have hlog : ‖deriv riemannZeta s / riemannZeta s‖ ≤
        CL * ((3 / η) * (1 + |t|) ^ η) := by
      have h := (hL t).2
      have hsmall := log_add_three_le_v8m4 hη hη1.le (abs_nonneg t)
      calc ‖deriv riemannZeta s / riemannZeta s‖ ≤ CL * Real.log (|t| + 3) := by
            simpa [s, Real.norm_eq_abs] using h
        _ ≤ CL * ((3 / η) * (1 + |t|) ^ η) := by
          exact mul_le_mul_of_nonneg_left hsmall hCL.le
    calc ‖Gamma s * (-(deriv riemannZeta s / riemannZeta s)) * z ^ (-s)‖
        = ‖Gamma s‖ * ‖deriv riemannZeta s / riemannZeta s‖ * ‖z ^ (-s)‖ := by
          simp only [norm_mul, norm_neg]
      _ ≤ (4 * Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t| / 2)) / (1 + |t|)) *
          (CL * ((3 / η) * (1 + |t|) ^ η)) *
          (‖z‖ ^ (1 / 2 : ℝ) * Real.exp (|t| * |Complex.arg z|)) := by
            gcongr
            · exact gamma_left_line_bound_v8m4 t
            · exact hzpow t
      _ = D * (((1 + |t|) ^ η / (1 + |t|)) *
          (Real.exp (-(Real.pi * |t| / 2)) * Real.exp (|t| * |Complex.arg z|))) := by
            dsimp [D]
            ring
      _ = D * ((1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|))) := by
            have hB : 0 < 1 + |t| := by positivity
            have hpow : (1 + |t|) ^ η / (1 + |t|) = (1 + |t|) ^ (η - 1) := by
              rw [Real.rpow_sub hB, Real.rpow_one]
            have hexp : Real.exp (-(Real.pi * |t| / 2)) * Real.exp (|t| * |Complex.arg z|) =
                Real.exp (-(δ * |t|)) := by
              rw [← Real.exp_add]
              congr 1
              dsimp [δ]
              ring
            rw [hpow, hexp]
  have hmajor : Integrable (fun t : ℝ =>
      D * ((1 + |t|) ^ (η - 1) * Real.exp (-(δ * |t|)))) :=
    (integrable_rpow_exp_abs_v8m4 hη hη1 hδ).1.const_mul D
  have hnorm := norm_integral_le_of_norm_le hmajor
    (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hnorm
  have hg := (integrable_rpow_exp_abs_v8m4 hη hη1 hδ).2
  have hnorm' : ‖∫ t : ℝ,
      Gamma (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) *
        (-(deriv riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I) /
          riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * Complex.I))) *
        z ^ (-(((-1 / 2 : ℝ) : ℂ) + t * Complex.I))‖ ≤
      D * (2 * ((1 / δ) ^ η * Real.Gamma η)) :=
    hnorm.trans (mul_le_mul_of_nonneg_left hg hD)
  have hcpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_mul, hcpi]
  dsimp [δ] at hnorm' ⊢
  calc (1 / (2 * Real.pi)) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (D * (2 * ((1 / δ) ^ η * Real.Gamma η))) := by
        gcongr
    _ = (1 / (2 * Real.pi)) *
        (4 * Real.sqrt (2 * Real.pi) * CL * (3 / η) * (2 * Real.Gamma η)) *
          ‖z‖ ^ (1 / 2 : ℝ) * (1 / δ) ^ η := by
        dsimp [D]
        ring

/-- The angular gap is at least the cosine of the argument. -/
private lemma arg_gap_v8m4 (z : ℂ) (hz : 0 < z.re) :
    z.re / ‖z‖ ≤ Real.pi / 2 - |Complex.arg z| := by
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  have ha : |Complex.arg z| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  calc z.re / ‖z‖ = Real.cos (Complex.arg z) := (Complex.cos_arg hz0).symm
    _ = Real.sin (Real.pi / 2 - |Complex.arg z|) := by
      rw [Real.sin_pi_div_two_sub, Real.cos_abs]
    _ ≤ _ := Real.sin_le (by linarith)

/-- Uniform complex explicit-formula remainder estimate. -/
private lemma laplace_remainder_norm_le_v8m4 {η : ℝ} (hη : 0 < η) (hη1 : η < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < z.re → ‖laplaceSeries z - laplaceMain z‖ ≤
        C * ‖z‖ ^ (1 / 2 : ℝ) * (‖z‖ / z.re) ^ η := by
  obtain ⟨C, hC, hbound⟩ := left_line_norm_le_v8m4 hη hη1
  refine ⟨C, hC, ?_⟩
  intro z hz
  rw [laplaceSeries_sub_laplaceMain_eq_left_line_v8m4 hz]
  have hz0 : z ≠ 0 := by intro h; simpa [h] using hz
  have hδ : 0 < Real.pi / 2 - |Complex.arg z| := by
    have h := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
    linarith
  have hratio : 0 < z.re / ‖z‖ := div_pos hz (norm_pos_iff.mpr hz0)
  have hinv : 1 / (Real.pi / 2 - |Complex.arg z|) ≤ ‖z‖ / z.re := by
    have h := inv_anti₀ hratio (arg_gap_v8m4 z hz)
    rw [one_div]
    convert h using 1 <;> field_simp
  have hp : (1 / (Real.pi / 2 - |Complex.arg z|)) ^ η ≤ (‖z‖ / z.re) ^ η :=
    Real.rpow_le_rpow (by positivity) hinv hη.le
  have hm := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ C * ‖z‖ ^ (1 / 2 : ℝ) by positivity)
  exact (hbound z hz).trans hm

/-- Continuity of the Laplace series on a fixed vertical line. -/
private lemma continuous_laplaceSeries_vertical_v8m4 {a : ℝ} (ha : 0 < a) :
    Continuous (fun y : ℝ => laplaceSeries ((a : ℂ) + Complex.I * y)) := by
  unfold laplaceSeries
  have hsum := summable_norm_laplace_qp94 (z := (a : ℂ)) (by simpa using ha)
  apply continuous_tsum (u := fun n : ℕ =>
    ‖(Λ n : ℂ) * Complex.exp (-(n : ℂ) * (a : ℂ))‖) (fun n => by fun_prop) hsum
  intro n y
  apply le_of_eq
  have hre : (-(n : ℂ) * ((a : ℂ) + Complex.I * y)).re =
      (-(n : ℂ) * (a : ℂ)).re := by simp [Complex.mul_re]
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, hre]

/-- Continuity of the complex explicit-formula remainder on a vertical line. -/
private lemma continuous_laplace_remainder_vertical_v8m4 {a : ℝ} (ha : 0 < a) :
    Continuous (fun y : ℝ =>
      laplaceSeries ((a : ℂ) + Complex.I * y) - laplaceMain ((a : ℂ) + Complex.I * y)) := by
  obtain ⟨K, hK0, hK⟩ := Er_bound
  have hint : Integrable (fun x : ℝ => K * (x ^ (1 / 2 : ℝ) * Real.exp (-(a * x))))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (intOn_rpow (s := 1 / 2) (by norm_num) ha).const_mul K
  have htrans : Continuous (fun y : ℝ => ∫ x : ℝ in Set.Ioi (0 : ℝ),
      Er x * Complex.exp (-((((a : ℂ) + Complex.I * y) * (x : ℂ))))) := by
    apply continuous_of_dominated
      (bound := fun x : ℝ => K * (x ^ (1 / 2 : ℝ) * Real.exp (-(a * x))))
    · intro y
      exact ContinuousOn.aestronglyMeasurable (fun x hx =>
        ((Er_continuousAt hx).mul (by fun_prop)).continuousWithinAt) measurableSet_Ioi
    · intro y
      filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
      rw [norm_mul, Complex.norm_exp]
      have hre : (-(((a : ℂ) + Complex.I * y) * (x : ℂ))).re = -(a * x) := by
        simp [Complex.mul_re]
      rw [hre]
      calc ‖Er x‖ * Real.exp (-(a * x))
          ≤ K * x ^ (1 / 2 : ℝ) * Real.exp (-(a * x)) :=
            mul_le_mul_of_nonneg_right (hK x hx) (Real.exp_pos _).le
        _ = K * (x ^ (1 / 2 : ℝ) * Real.exp (-(a * x))) := by ring
    · exact hint
    · exact Filter.Eventually.of_forall fun x =>
        continuous_const.mul (Complex.continuous_exp.comp (by fun_prop))
  have hz := (by fun_prop : Continuous (fun y : ℝ =>
    ((a : ℂ) + Complex.I * y) ^ 2)).mul htrans
  apply hz.congr
  intro y
  exact (laplaceSeries_sub_laplaceMain_v8m4 (z := (a : ℂ) + Complex.I * y)
    (by simpa using ha)).symm

/-- Continuity of the zero expansion on a fixed vertical line. -/
private lemma continuous_laplaceMain_vertical_v8m4 {a : ℝ} (ha : 0 < a) :
    Continuous (fun y : ℝ => laplaceMain ((a : ℂ) + Complex.I * y)) := by
  have h := (continuous_laplaceSeries_vertical_v8m4 ha).sub
    (continuous_laplace_remainder_vertical_v8m4 ha)
  apply h.congr
  intro y
  dsimp only [Pi.sub_apply]
  ring

/-- Integrability of a negative power on the unit vertical line. -/
private lemma integrable_unit_vertical_rpow_v8m4 {p : ℝ} (hp : 1 < p) :
    Integrable (fun y : ℝ => ‖(1 : ℂ) + Complex.I * y‖ ^ (-p)) := by
  have hb : Integrable (fun y : ℝ => (2 : ℝ) ^ p * (1 + |y|) ^ (-p)) := by
    exact (integrable_one_add_norm (by simpa using hp)).const_mul _
  refine hb.mono' ?_ ?_
  · apply Continuous.aestronglyMeasurable
    apply Continuous.rpow_const
    · exact continuous_norm.comp (by fun_prop)
    · intro y
      left
      apply norm_ne_zero_iff.mpr
      intro h
      have hr := congrArg Complex.re h
      norm_num at hr
  · filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have hr1 : 1 ≤ ‖(1 : ℂ) + Complex.I * y‖ := by
      have h := Complex.re_le_norm ((1 : ℂ) + Complex.I * y)
      simpa using h
    have hry : |y| ≤ ‖(1 : ℂ) + Complex.I * y‖ := by
      simpa using Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * y)
    have hge : 1 + |y| ≤ 2 * ‖(1 : ℂ) + Complex.I * y‖ := by linarith
    have hge' : (1 + |y|) / 2 ≤ ‖(1 : ℂ) + Complex.I * y‖ := by linarith
    calc ‖(1 : ℂ) + Complex.I * y‖ ^ (-p)
        ≤ ((1 + |y|) / 2) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge' (by linarith)
      _ = (2 : ℝ) ^ p * (1 + |y|) ^ (-p) := by
          rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          field_simp

/-- Integrability and scaling of a negative power on any positive vertical line. -/
private lemma integrable_vertical_rpow_v8m4 {p a : ℝ} (hp : 1 < p) (ha : 0 < a) :
    Integrable (fun y : ℝ => ‖(a : ℂ) + Complex.I * y‖ ^ (-p)) ∧
      (∫ y : ℝ, ‖(a : ℂ) + Complex.I * y‖ ^ (-p)) =
        a ^ (1 - p) * ∫ u : ℝ, ‖(1 : ℂ) + Complex.I * u‖ ^ (-p) ∧
      0 ≤ ∫ u : ℝ, ‖(1 : ℂ) + Complex.I * u‖ ^ (-p) := by
  let g : ℝ → ℝ := fun u => ‖(1 : ℂ) + Complex.I * u‖ ^ (-p)
  have hbase : Integrable g := integrable_unit_vertical_rpow_v8m4 hp
  have hnorm : ∀ y : ℝ, ‖(a : ℂ) + Complex.I * y‖ = a * ‖(1 : ℂ) + Complex.I * (y / a)‖ := by
    intro y
    have he : (a : ℂ) + Complex.I * y =
        (a : ℂ) * ((1 : ℂ) + Complex.I * (y / a)) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> field_simp [ha.ne']
    rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hfun : (fun y : ℝ => ‖(a : ℂ) + Complex.I * y‖ ^ (-p)) =
      fun y : ℝ => a ^ (-p) * g (y / a) := by
    funext y
    rw [hnorm y, Real.mul_rpow ha.le (norm_nonneg _)]
    dsimp [g]
    rw [Complex.ofReal_div]
  have hg : Integrable (fun y : ℝ => g (y / a)) := by
    simpa [div_eq_mul_inv, mul_comm, g] using hbase.comp_mul_left' (one_div_ne_zero ha.ne')
  have hscale : ∫ y : ℝ, g (y / a) = a * ∫ u : ℝ, g u := by
    have h := MeasureTheory.Measure.integral_comp_mul_left g (1 / a)
    simpa [div_eq_mul_inv, mul_comm, one_div, inv_inv, abs_of_pos ha, smul_eq_mul] using h
  have hpows : a ^ (-p) * a = a ^ (1 - p) := by
    rw [Real.rpow_sub ha, Real.rpow_one, Real.rpow_neg ha.le]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    exact hg.const_mul _
  · rw [hfun, integral_const_mul, hscale]
    calc a ^ (-p) * (a * ∫ u : ℝ, g u) = (a ^ (-p) * a) * ∫ u : ℝ, g u := by ring
      _ = a ^ (1 - p) * ∫ u : ℝ, g u := by rw [hpows]
  · exact integral_nonneg fun u => Real.rpow_nonneg (norm_nonneg _) _

/-- The vertical replacement estimate for a fixed small-power exponent. -/
private lemma vertical_replacement_bound_v8m4 (k η : ℝ) (hk : 1 < k) (hη : 0 < η)
    (hη1 : η < 1) (hexp : 1 < k - 2 * η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 2 ≤ N →
      ‖verticalAverage (fun z => laplaceSeries z ^ 2) k N -
        verticalAverage (fun z => laplaceMain z ^ 2) k N‖ ≤ K * (N : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨C2, hC2, hE⟩ := laplace_remainder_norm_le_v8m4 hη hη1
  let C1 : ℝ := 2 * (Real.log 4 + 4)
  let p1 : ℝ := k + 1 / 2 - η
  let p2 : ℝ := k - 2 * η
  let J1 : ℝ := ∫ u : ℝ, ‖(1 : ℂ) + Complex.I * u‖ ^ (-p1)
  let J2 : ℝ := ∫ u : ℝ, ‖(1 : ℂ) + Complex.I * u‖ ^ (-p2)
  let B : ℝ := (1 / (2 * Real.pi)) * Real.exp 1 * (2 * C1 * C2 * J1 + C2 ^ 2 * J2)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hJ1nonneg : 0 ≤ J1 := by
    dsimp [J1]
    exact integral_nonneg fun u => Real.rpow_nonneg (norm_nonneg _) _
  have hJ2nonneg : 0 ≤ J2 := by
    dsimp [J2]
    exact integral_nonneg fun u => Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ B := by
    dsimp only [B]
    positivity
  refine ⟨2 * B, by positivity, ?_⟩
  intro N hN
  let a : ℝ := 1 / (N : ℝ)
  let zf : ℝ → ℂ := fun y => (a : ℂ) + Complex.I * y
  let A1 : ℝ := 2 * C1 * C2 * (N : ℝ) ^ (1 + η)
  let A2 : ℝ := C2 ^ 2 * (N : ℝ) ^ (2 * η)
  have hNnat : 0 < N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNnat
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have hNn : 1 ≤ N := by omega
    exact_mod_cast hNn
  have ha : 0 < a := by dsimp [a]; positivity
  have hza : ∀ y : ℝ, 0 < (zf y).re := by intro y; simp [zf, a, hNnat]
  have hz0 : ∀ y : ℝ, zf y ≠ 0 := by
    intro y h
    have hr := hza y
    rw [h] at hr
    simp at hr
  have hSy : ∀ y : ℝ, ‖laplaceSeries (zf y)‖ ≤ C1 * (N : ℝ) := by
    intro y
    have h := laplaceSeries_norm_le_qp94 (hza y)
    have hre : (zf y).re = 1 / (N : ℝ) := by simp [zf, a]
    rw [hre] at h
    have hc : 2 * (Real.log 4 + 4) / (1 / (N : ℝ)) = C1 * (N : ℝ) := by
      dsimp [C1]
      field_simp [hNnat, hNpos.ne']
    rw [hc] at h
    exact h
  have hEy : ∀ y : ℝ, ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ ≤
      C2 * ‖zf y‖ ^ (1 / 2 : ℝ) * ((N : ℝ) * ‖zf y‖) ^ η := by
    intro y
    have h := hE (z := zf y) (hza y)
    have hr : ‖zf y‖ / (zf y).re = (N : ℝ) * ‖zf y‖ := by
      simp [zf, a]
      field_simp [hNnat, hNpos.ne']
    rw [hr] at h
    exact h
  have hexpNorm : ∀ y : ℝ, ‖Complex.exp ((N : ℂ) * zf y)‖ = Real.exp 1 := by
    intro y
    rw [Complex.norm_exp]
    congr 1
    simp [zf, a, Complex.mul_re]
    field_simp [hNnat, hNpos.ne']
  have hcpowNorm : ∀ y : ℝ, ‖zf y ^ (-(k : ℂ) - 1)‖ = ‖zf y‖ ^ (-(k + 1)) := by
    intro y
    have hw : -(k : ℂ) - 1 = ((-(k + 1) : ℝ) : ℂ) := by push_cast; ring
    rw [hw, Complex.norm_cpow_real]
  have hKcont : Continuous (fun y : ℝ =>
      Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1)) := by
    apply Continuous.mul
    · exact Complex.continuous_exp.comp (by fun_prop)
    · simpa [zf] using continuous_cpow_vertical_qp94 k ha
  have hScont := hKcont.mul ((continuous_laplaceSeries_vertical_v8m4 ha).pow 2)
  have hMcont := hKcont.mul ((continuous_laplaceMain_vertical_v8m4 ha).pow 2)
  have hp0 : 1 < k + 1 := by linarith
  have hp1 : 1 < p1 := by dsimp [p1]; linarith
  have hp2 : 1 < p2 := by dsimp [p2]; linarith
  obtain ⟨hI0, hEval0, hJ0⟩ := integrable_vertical_rpow_v8m4 hp0 ha
  obtain ⟨hI1, hEval1, hJ1⟩ := integrable_vertical_rpow_v8m4 hp1 ha
  obtain ⟨hI2, hEval2, hJ2⟩ := integrable_vertical_rpow_v8m4 hp2 ha
  have hSpoint : ∀ y : ℝ,
      ‖Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) * laplaceSeries (zf y) ^ 2‖ ≤
        Real.exp 1 * C1 ^ 2 * (N : ℝ) ^ 2 * ‖zf y‖ ^ (-(k + 1)) := by
    intro y
    rw [norm_mul, norm_mul, hexpNorm, hcpowNorm, norm_pow]
    calc Real.exp 1 * ‖zf y‖ ^ (-(k + 1)) * ‖laplaceSeries (zf y)‖ ^ 2
        ≤ Real.exp 1 * ‖zf y‖ ^ (-(k + 1)) * (C1 * (N : ℝ)) ^ 2 := by
          gcongr
          exact hSy y
      _ = Real.exp 1 * C1 ^ 2 * (N : ℝ) ^ 2 * ‖zf y‖ ^ (-(k + 1)) := by ring
  have hS2int : Integrable (fun y : ℝ =>
      Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) * laplaceSeries (zf y) ^ 2) := by
    refine (hI0.const_mul (Real.exp 1 * C1 ^ 2 * (N : ℝ) ^ 2)).mono'
      hScont.aestronglyMeasurable (Filter.Eventually.of_forall hSpoint)
  have hDbound : ∀ y : ℝ, ‖laplaceSeries (zf y) ^ 2 - laplaceMain (zf y) ^ 2‖ ≤
      2 * C1 * (N : ℝ) * ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ +
        ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ ^ 2 := by
    intro y
    have hid : laplaceSeries (zf y) ^ 2 - laplaceMain (zf y) ^ 2 =
        (laplaceSeries (zf y) - laplaceMain (zf y)) *
          (2 * laplaceSeries (zf y) - (laplaceSeries (zf y) - laplaceMain (zf y))) := by ring
    rw [hid, norm_mul]
    calc ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ *
        ‖2 * laplaceSeries (zf y) - (laplaceSeries (zf y) - laplaceMain (zf y))‖
        ≤ ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ *
          (2 * ‖laplaceSeries (zf y)‖ + ‖laplaceSeries (zf y) - laplaceMain (zf y)‖) := by
            gcongr
            calc ‖2 * laplaceSeries (zf y) - (laplaceSeries (zf y) - laplaceMain (zf y))‖
                ≤ ‖2 * laplaceSeries (zf y)‖ + ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ :=
                  norm_sub_le _ _
              _ = 2 * ‖laplaceSeries (zf y)‖ + ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ := by
                  simp
      _ ≤ 2 * C1 * (N : ℝ) * ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ +
          ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ ^ 2 := by
            have hs := hSy y
            have hmul := mul_le_mul_of_nonneg_left hs
              (show 0 ≤ 2 * ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ by positivity)
            nlinarith
  have hRpos : ∀ y : ℝ, 0 < ‖zf y‖ := fun y => norm_pos_iff.mpr (hz0 y)
  have hNpow : ∀ (r : ℝ) (y : ℝ), ((N : ℝ) * ‖zf y‖) ^ r =
      (N : ℝ) ^ r * ‖zf y‖ ^ r := fun r y => Real.mul_rpow hNpos.le (norm_nonneg _)
  have hN1pow : (N : ℝ) ^ (1 + η) = (N : ℝ) * (N : ℝ) ^ η := by
    rw [Real.rpow_add hNpos, Real.rpow_one]
  have hN2pow : (N : ℝ) ^ (2 * η) = ((N : ℝ) ^ η) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
    congr 1
    ring
  have hRpow1 : ∀ y : ℝ, ‖zf y‖ ^ (-p1) =
      ‖zf y‖ ^ (1 / 2 + η) / ‖zf y‖ ^ (k + 1) := by
    intro y
    dsimp [p1]
    rw [show k + 1 / 2 - η = (k + 1) - (1 / 2 + η) by ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_sub (hRpos y)]
    field_simp
  have hRpow2 : ∀ y : ℝ, ‖zf y‖ ^ (-p2) =
      ‖zf y‖ ^ (1 + 2 * η) / ‖zf y‖ ^ (k + 1) := by
    intro y
    dsimp [p2]
    rw [show k - 2 * η = (k + 1) - (1 + 2 * η) by ring,
      Real.rpow_neg (norm_nonneg _), Real.rpow_sub (hRpos y)]
    field_simp
  have hRadd : ∀ y : ℝ, ‖zf y‖ ^ (1 / 2 + η) =
      ‖zf y‖ ^ (1 / 2 : ℝ) * ‖zf y‖ ^ η := by
    intro y
    exact Real.rpow_add (hRpos y) _ _
  have hRadd2 : ∀ y : ℝ, ‖zf y‖ ^ (1 + 2 * η) =
      (‖zf y‖ ^ (1 / 2 : ℝ)) ^ 2 * (‖zf y‖ ^ η) ^ 2 := by
    intro y
    have hhalf : (‖zf y‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖zf y‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have heta : (‖zf y‖ ^ η) ^ 2 = ‖zf y‖ ^ (2 * η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    calc
      ‖zf y‖ ^ (1 + 2 * η) = ‖zf y‖ ^ (1 : ℝ) * ‖zf y‖ ^ (2 * η) :=
        Real.rpow_add (hRpos y) _ _
      _ = ‖zf y‖ * ‖zf y‖ ^ (2 * η) := by rw [Real.rpow_one]
      _ = (‖zf y‖ ^ (1 / 2 : ℝ)) ^ 2 * (‖zf y‖ ^ η) ^ 2 := by
        rw [hhalf, heta]
  have hFull : ∀ y : ℝ,
      ‖Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) *
        (laplaceSeries (zf y) ^ 2 - laplaceMain (zf y) ^ 2)‖ ≤
        Real.exp 1 * A1 * ‖zf y‖ ^ (-p1) + Real.exp 1 * A2 * ‖zf y‖ ^ (-p2) := by
    intro y
    rw [norm_mul, norm_mul, hexpNorm, hcpowNorm]
    have hE2 : ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ ^ 2 ≤
        (C2 * ‖zf y‖ ^ (1 / 2 : ℝ) * ((N : ℝ) * ‖zf y‖) ^ η) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hEy y) 2
    calc Real.exp 1 * ‖zf y‖ ^ (-(k + 1)) * ‖laplaceSeries (zf y) ^ 2 - laplaceMain (zf y) ^ 2‖
        ≤ Real.exp 1 * ‖zf y‖ ^ (-(k + 1)) *
          (2 * C1 * (N : ℝ) * ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ +
            ‖laplaceSeries (zf y) - laplaceMain (zf y)‖ ^ 2) := by
              gcongr
              exact hDbound y
      _ ≤ Real.exp 1 * ‖zf y‖ ^ (-(k + 1)) *
          (2 * C1 * (N : ℝ) * (C2 * ‖zf y‖ ^ (1 / 2 : ℝ) * ((N : ℝ) * ‖zf y‖) ^ η) +
            (C2 * ‖zf y‖ ^ (1 / 2 : ℝ) * ((N : ℝ) * ‖zf y‖) ^ η) ^ 2) := by
              have hfirst := mul_le_mul_of_nonneg_left (hEy y)
                (show 0 ≤ 2 * C1 * (N : ℝ) by positivity)
              exact mul_le_mul_of_nonneg_left (add_le_add hfirst hE2) (by positivity)
      _ = Real.exp 1 * A1 * ‖zf y‖ ^ (-p1) + Real.exp 1 * A2 * ‖zf y‖ ^ (-p2) := by
              dsimp [A1, A2]
              simp_rw [hNpow]
              rw [hN1pow, hN2pow, hRpow1, hRpow2, hRadd, hRadd2]
              rw [show -(k + 1) = -(1 + k) by ring,
                Real.rpow_neg (norm_nonneg _)]
              ring
  have hDint : Integrable (fun y : ℝ =>
      Real.exp 1 * A1 * ‖zf y‖ ^ (-p1) + Real.exp 1 * A2 * ‖zf y‖ ^ (-p2)) :=
    (hI1.const_mul (Real.exp 1 * A1)).add (hI2.const_mul (Real.exp 1 * A2))
  have hM2int : Integrable (fun y : ℝ =>
      Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) * laplaceMain (zf y) ^ 2) := by
    refine Integrable.mono' ((hI0.const_mul
      (Real.exp 1 * C1 ^ 2 * (N : ℝ) ^ 2)).add hDint) hMcont.aestronglyMeasurable ?_
    filter_upwards with y
    have hid : Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) * laplaceMain (zf y) ^ 2 =
        Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) * laplaceSeries (zf y) ^ 2 -
        Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) *
          (laplaceSeries (zf y) ^ 2 - laplaceMain (zf y) ^ 2) := by ring
    rw [hid]
    exact (norm_sub_le _ _).trans (add_le_add (hSpoint y) (hFull y))
  have hEval : ∫ y : ℝ, Real.exp 1 * A1 * ‖zf y‖ ^ (-p1) +
      Real.exp 1 * A2 * ‖zf y‖ ^ (-p2) =
      Real.exp 1 * A1 * (a ^ (1 - p1) * J1) + Real.exp 1 * A2 * (a ^ (1 - p2) * J2) := by
    rw [integral_add (hI1.const_mul (Real.exp 1 * A1)) (hI2.const_mul (Real.exp 1 * A2)),
      integral_const_mul, integral_const_mul, hEval1, hEval2]
  have hnorm0 := norm_integral_le_of_norm_le hDint (Filter.Eventually.of_forall hFull)
  rw [hEval] at hnorm0
  have hsub : (∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) *
      laplaceSeries (zf y) ^ 2) -
      (∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) *
        laplaceMain (zf y) ^ 2) =
      ∫ y : ℝ, Complex.exp ((N : ℂ) * zf y) * zf y ^ (-(k : ℂ) - 1) *
        (laplaceSeries (zf y) ^ 2 - laplaceMain (zf y) ^ 2) := by
    rw [← integral_sub hS2int hM2int]
    apply integral_congr_ae
    filter_upwards with y
    ring
  have hExp1 : (N : ℝ) ^ (-k) * (N : ℝ) ^ (1 + η) * a ^ (1 - p1) =
      (N : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [a, p1]
    rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  have hExp2 : (N : ℝ) ^ (-k) * (N : ℝ) ^ (2 * η) * a ^ (1 - p2) =
      (N : ℝ) ^ (-1 : ℝ) := by
    dsimp [a, p2]
    rw [one_div, Real.inv_rpow hNpos.le, ← Real.rpow_neg hNpos.le,
      ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
    congr 1
    ring
  have hcpi : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hNc : ‖(1 / (2 * Real.pi) : ℂ) * (N : ℂ) ^ (-(k : ℂ))‖ =
      (1 / (2 * Real.pi)) * (N : ℝ) ^ (-k) := by
    rw [norm_mul, hcpi]
    have hw : -(k : ℂ) = ((-k : ℝ) : ℂ) := by push_cast; rfl
    rw [hw, Complex.norm_cpow_real, Complex.norm_natCast]
  unfold verticalAverage
  dsimp only
  rw [← mul_sub, hsub, norm_mul, hNc]
  calc (1 / (2 * Real.pi)) * (N : ℝ) ^ (-k) * ‖_‖
      ≤ (1 / (2 * Real.pi)) * (N : ℝ) ^ (-k) *
        (Real.exp 1 * A1 * (a ^ (1 - p1) * J1) + Real.exp 1 * A2 * (a ^ (1 - p2) * J2)) := by
          gcongr
    _ ≤ B * (((N : ℝ) ^ (-k) * (N : ℝ) ^ (1 + η) * a ^ (1 - p1)) +
        ((N : ℝ) ^ (-k) * (N : ℝ) ^ (2 * η) * a ^ (1 - p2))) := by
          have hX1 : 0 ≤ (N : ℝ) ^ (-k) * (N : ℝ) ^ (1 + η) * a ^ (1 - p1) := by
            positivity
          have hX2 : 0 ≤ (N : ℝ) ^ (-k) * (N : ℝ) ^ (2 * η) * a ^ (1 - p2) := by
            positivity
          have hb1 : 0 ≤ (1 / (2 * Real.pi)) * Real.exp 1 * (2 * C1 * C2 * J1) := by
            positivity
          have hb2 : 0 ≤ (1 / (2 * Real.pi)) * Real.exp 1 * (C2 ^ 2 * J2) := by
            positivity
          have hcross1 := mul_nonneg hb1 hX2
          have hcross2 := mul_nonneg hb2 hX1
          dsimp [B, A1, A2]
          nlinarith only [hcross1, hcross2]
    _ = B * ((N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (-1 : ℝ)) := by rw [hExp1, hExp2]
    _ ≤ 2 * B * (N : ℝ) ^ (1 / 2 : ℝ) := by
          have hroot : 1 ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
            Real.one_le_rpow hN1 (by norm_num)
          have hinv : (N : ℝ) ^ (-1 : ℝ) ≤ 1 := by
            rw [Real.rpow_neg_one]
            have hi : (N : ℝ)⁻¹ ≤ 1 := by
              rw [← one_div]
              exact (div_le_one hNpos).mpr hN1
            exact hi
          have hle : (N : ℝ) ^ (-1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hle hB
          nlinarith

/-- LEAF. Corrected source pages 4 and 5, Section 3 eq. 12 and its three error integrals.
The complex zero expansion can replace the Laplace series with normalized error O of sqrt N. -/
theorem replacement_error (k : ℝ) (hk : 1 < k) : ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ‖verticalAverage (fun z => laplaceSeries z ^ 2) k N -
      verticalAverage (fun z => laplaceMain z ^ 2) k N‖ ≤ K * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  let η : ℝ := min ((k - 1) / 4) (1 / 2)
  have hη : 0 < η := by
    dsimp [η]
    exact lt_min (by linarith) (by norm_num)
  have hη1 : η < 1 := by
    have hle : η ≤ 1 / 2 := min_le_right _ _
    linarith
  have hexp : 1 < k - 2 * η := by
    have hle : η ≤ (k - 1) / 4 := min_le_left _ _
    linarith
  obtain ⟨K, hK0, hK⟩ := vertical_replacement_bound_v8m4 k η hk hη hη1 hexp
  exact ⟨K, fun N hN => hK N hN⟩

/-- Summability of any power greater than one over the nontrivial zeros. -/
private lemma summable_zero_power_v8m4 {s : ℝ} (hs : 1 < s) :
    Summable (fun ρ : NZ => (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
      (max 1 |ρ.1.im|) ^ (-s)) := by
  obtain ⟨C, hC, hfib⟩ := fiber_count
  let q : ℝ := (s + 1) / 2
  let K : ℝ := 4 * C * 2 ^ s / (s - q)
  let a : ℕ → ℝ := fun n => 4 * C * Real.log n / ((n : ℝ) - 1) ^ s
  let f : ℂ → ℝ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ) *
    (max 1 |ρ.im|) ^ (-s)
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hqs : q < s := by dsimp [q]; linarith
  have hsq : 0 < s - q := by linarith
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    rcases Nat.lt_or_ge n 2 with h | h
    · have hnlog : Real.log n = 0 := by interval_cases n <;> simp
      simp [a, hnlog]
    · have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
      dsimp [a]
      have hd : 0 < ((n : ℝ) - 1) ^ s := Real.rpow_pos_of_pos (by linarith) _
      exact div_nonneg (by positivity) hd.le
  have ha_summable : Summable a := by
    have hmajor : Summable (fun n : ℕ => K * ((n : ℝ) ^ q)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr hq1).mul_left K
    refine Summable.of_nonneg_of_le ha_nonneg (fun n => ?_) hmajor
    rcases Nat.lt_or_ge n 2 with h | h
    · have hnlog : Real.log n = 0 := by interval_cases n <;> simp
      simp [a, hnlog]
      exact mul_nonneg hK (by positivity)
    have hn : (2 : ℝ) ≤ n := by exact_mod_cast h
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog : Real.log n ≤ (n : ℝ) ^ (s - q) / (s - q) :=
      Real.log_le_rpow_div hn0.le hsq
    have hbase : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by linarith
    have hsq' : (n : ℝ) ^ s / 2 ^ s ≤ ((n : ℝ) - 1) ^ s := by
      have hp := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2) hbase
        (by linarith : 0 ≤ s)
      rwa [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2)] at hp
    have hd : 0 < ((n : ℝ) - 1) ^ s := Real.rpow_pos_of_pos (by linarith) _
    dsimp [a]
    rw [div_le_iff₀ hd]
    calc 4 * C * Real.log n
        ≤ 4 * C * ((n : ℝ) ^ (s - q) / (s - q)) := by gcongr
      _ = K * ((n : ℝ) ^ q)⁻¹ * ((n : ℝ) ^ s / 2 ^ s) := by
          dsimp [K, q]
          rw [Real.rpow_sub hn0]
          field_simp <;> ring
      _ ≤ K * ((n : ℝ) ^ q)⁻¹ * ((n : ℝ) - 1) ^ s := by gcongr
  set Z4 := (zeros_rect_finite 2 4).toFinset
  refine summable_of_sum_le (fun ρ => ?_) (c := (∑ ρ ∈ Z4, f ρ) + ∑' n, a n) (fun u => ?_)
  · dsimp [f]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _)
  set T := ∑ ρ ∈ u, |(ρ : ℂ).im| with hT
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hmap := Finset.sum_map u
    (Function.Embedding.subtype (fun ρ : ℂ => riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1)) f
  simp only [Function.Embedding.coe_subtype] at hmap
  rw [← hmap]
  set s' := u.map (Function.Embedding.subtype
    (fun ρ : ℂ => riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1)) with hs'
  have hsZ : ∀ ρ ∈ s', riemannZeta ρ = 0 ∧
      ((-1 / 2 ≤ ρ.re ∧ ρ.re ≤ 2) ∧ (-T ≤ ρ.im ∧ ρ.im ≤ T)) := by
    intro ρ hρ
    rw [hs', Finset.mem_map] at hρ
    obtain ⟨⟨ρ', hρ'NZ⟩, hρ'u, rfl⟩ := hρ
    have him : |ρ'.im| ≤ T := Finset.single_le_sum (f := fun ρ : NZ => |(ρ : ℂ).im|)
      (fun _ _ => abs_nonneg _) hρ'u
    have hre : (-1 / 2 : ℝ) ≤ ρ'.re ∧ ρ'.re ≤ 2 := by
      have h0 := hρ'NZ.2.1
      have h1 := hρ'NZ.2.2
      constructor <;> linarith
    exact ⟨hρ'NZ.1, hre, abs_le.mp him⟩
  rw [← Finset.sum_filter_add_sum_filter_not s' (fun ρ => |ρ.im| ≤ 4)]
  have hA : ∑ ρ ∈ s'.filter (fun ρ => |ρ.im| ≤ 4), f ρ ≤ ∑ ρ ∈ Z4, f ρ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => by dsimp [f]; positivity)
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨hz, hre, _⟩ := hsZ ρ hρ.1
    rw [Set.Finite.mem_toFinset]
    refine ⟨(mem_rect (by norm_num) (by norm_num)).mpr ⟨hre, abs_le.mp hρ.2⟩, hz⟩
  set N := ⌈T⌉₊
  have hmaps : ∀ ρ ∈ s'.filter (fun ρ => ¬ |ρ.im| ≤ 4), ⌈|ρ.im|⌉₊ ∈ Finset.Icc 5 N := by
    intro ρ hρ
    rw [Finset.mem_filter] at hρ
    obtain ⟨_, _, him⟩ := hsZ ρ hρ.1
    rw [Finset.mem_Icc]
    constructor
    · have h4 : (4 : ℝ) < |ρ.im| := lt_of_not_ge hρ.2
      have h4' : 4 < ⌈|ρ.im|⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast h4)
      omega
    · exact Nat.ceil_mono (abs_le.mpr him)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hB : ∀ n ∈ Finset.Icc 5 N,
      ∑ ρ ∈ (s'.filter (fun ρ => ¬ |ρ.im| ≤ 4)).filter (fun ρ => ⌈|ρ.im|⌉₊ = n), f ρ ≤ a n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn5 : (5 : ℝ) ≤ n := by exact_mod_cast hn.1
    set v := (s'.filter (fun ρ => ¬ |ρ.im| ≤ 4)).filter (fun ρ => ⌈|ρ.im|⌉₊ = n)
    have hv : ∀ ρ ∈ v, riemannZeta ρ = 0 ∧ (n : ℝ) - 1 < |ρ.im| ∧ |ρ.im| ≤ n := by
      intro ρ hρ
      simp only [v, Finset.mem_filter] at hρ
      have hc := (Nat.ceil_eq_iff (by omega)).mp hρ.2
      rw [Nat.cast_sub (by omega)] at hc
      push_cast at hc
      exact ⟨(hsZ ρ hρ.1.1).1, hc⟩
    have hcount := hfib n hn.1 v hv
    have hd : 0 < ((n : ℝ) - 1) ^ s := Real.rpow_pos_of_pos (by linarith) _
    calc ∑ ρ ∈ v, f ρ
        ≤ ∑ ρ ∈ v, (analyticOrderNatAt riemannZeta ρ : ℝ) / ((n : ℝ) - 1) ^ s := by
          apply Finset.sum_le_sum
          intro ρ hρ
          obtain ⟨_, hlo, _⟩ := hv ρ hρ
          dsimp [f]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [← Real.rpow_neg (by linarith : (0 : ℝ) ≤ (n : ℝ) - 1)]
          apply Real.rpow_le_rpow_of_nonpos (by linarith) _ (by linarith)
          have hmax : (n : ℝ) - 1 ≤ max 1 |ρ.im| := by
            have h1 := le_max_left (1 : ℝ) |ρ.im|
            have h2 := le_max_right (1 : ℝ) |ρ.im|
            linarith
          exact hmax
      _ = (∑ ρ ∈ v, (analyticOrderNatAt riemannZeta ρ : ℝ)) / ((n : ℝ) - 1) ^ s := by
          rw [Finset.sum_div]
      _ ≤ a n := by
          dsimp [a]
          exact div_le_div_of_nonneg_right hcount hd.le
  have hC2 : ∑ n ∈ Finset.Icc 5 N, a n ≤ ∑' n, a n :=
    ha_summable.sum_le_tsum _ (fun n _ => ha_nonneg n)
  linarith [Finset.sum_le_sum hB]

/-- LEAF. Corrected source pages 5 and 6, evaluation of I1 through I5.
The single and double zero sums require the interchange proofs in Sections 5 and 6.
The constant M2 is retained here and absorbed only in the final error. -/
theorem main_vertical_evaluation (k : ℝ) (hk : 1 < k) (N : ℕ) (hN : 2 ≤ N) :
    verticalAverage (fun z => laplaceMain z ^ 2) k N =
      mainTerms k N + (Real.log (2 * Real.pi) ^ 2 / Real.Gamma (k + 1) : ℝ) := by
  sorry

/-- Corrected formula, page 2, assembled without sorry in the assembly.
CONDITIONAL ON the three analytic leaves. -/
theorem lz_cesaro_assembled (k : ℝ) (hk : 1 < k) : ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ‖((∑ n ∈ range (N + 1), G n * (1 - (n : ℝ) / N) ^ k / Real.Gamma (k + 1) : ℝ) : ℂ)
      - (N : ℂ) ^ 2 / (Real.Gamma (k + 3) : ℂ)
      + 2 * zeroSum (fun ρ => Gamma ρ / Gamma (ρ + k + 2) * (N : ℂ) ^ (ρ + 1))
      + 2 * (Real.log (2 * Real.pi) : ℂ) * (N : ℂ) / (Real.Gamma (k + 2) : ℂ)
      - 2 * (Real.log (2 * Real.pi) : ℂ) * zeroSum (fun ρ => Gamma ρ / Gamma (k + 1 + ρ) * (N : ℂ) ^ ρ)
      - zeroSum (fun ρ₁ => zeroSum (fun ρ₂ =>
          Gamma ρ₁ * Gamma ρ₂ / Gamma (ρ₁ + ρ₂ + k + 1) * (N : ℂ) ^ (ρ₁ + ρ₂)))‖
      ≤ K * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨K, hK⟩ := replacement_error k hk
  set c : ℂ := ((Real.log (2 * Real.pi) ^ 2 / Real.Gamma (k + 1) : ℝ) : ℂ)
  refine ⟨K + ‖c‖, fun N hN => ?_⟩
  have he := hK N hN
  rw [← weighted_eq_vertical k hk N hN, main_vertical_evaluation k hk N hN] at he
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)
  have hc := mul_le_mul_of_nonneg_left hpow (norm_nonneg c)
  have htri := norm_add_le (weighted k N - (mainTerms k N + c)) c
  have hid : weighted k N - (mainTerms k N + c) + c = weighted k N - mainTerms k N := by ring
  rw [hid] at htri
  have hbound : ‖weighted k N - mainTerms k N‖ ≤ (K + ‖c‖) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
    dsimp [c] at *
    nlinarith
  convert hbound using 1
  congr 1
  dsimp [weighted, mainTerms]
  ring

example : type_of% lz_cesaro := lz_cesaro_assembled

end LeanLab.GoldbachAverage.CesaroDecomp82
