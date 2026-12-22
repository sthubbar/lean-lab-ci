import LeanLab.GoldbachAverage.UnconditionalCore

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

/-- LEAF. Corrected source pages 4 and 5, Section 3 eq. 12 and its three error integrals.
The complex zero expansion can replace the Laplace series with normalized error O of sqrt N. -/
theorem replacement_error (k : ℝ) (hk : 1 < k) : ∃ K : ℝ, ∀ N : ℕ, 2 ≤ N →
    ‖verticalAverage (fun z => laplaceSeries z ^ 2) k N -
      verticalAverage (fun z => laplaceMain z ^ 2) k N‖ ≤ K * (N : ℝ) ^ ((1 : ℝ) / 2) := by
  sorry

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
