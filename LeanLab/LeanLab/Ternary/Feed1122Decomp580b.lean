/-
Helfgott https://arxiv.org/abs/1312.7748v2 page 59 equation 7.16 and page 63,
and the book https://arxiv.org/abs/1501.05438v2 printed page 264 equation 14.17.
Scalar audit of the cited constant behind Decomp580b.star_mass_error.
Pass 3 adds a split of star_mass_error through an explicit psi bound,
BKLNW 2021 arXiv 2002.11068v2, and Abel summation, with LEAF sorries.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import LeanLab.Ternary.Decomp580b

namespace LeanLab.Ternary.Feed1122Decomp580b

/-- The v2 printed constant 1.9075e-8 is reproduced exactly when the square root
is taken of the unscaled threshold x+ equal to 4.9e26.
Helfgott 1312.7748v2 page 59 equation 7.16, with Major arcs Corollary 1.3. -/
theorem v2_eq716_constant_with_sqrt_xplus :
    (4.269e-14 : ℝ) + (380600 + 76 * Real.sqrt 300000) / Real.sqrt 4.9e26 ≤ 1.9075e-8 := by
  have h1 : Real.sqrt 300000 ≤ 547.723 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2 : (2.2135943e13 : ℝ) ≤ Real.sqrt 4.9e26 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hp : (0 : ℝ) < Real.sqrt 4.9e26 := by linarith
  have h3 : (380600 + 76 * Real.sqrt 300000) / Real.sqrt 4.9e26 ≤ 1.90745e-8 := by
    rw [div_le_iff₀ hp]; nlinarith
  linarith

/-- With the scaling y equal to x over kappa that the text itself names, the same
Corollary 1.3 terms at the threshold y equal to 1e25 exceed the v2 allowance.
Helfgott 1312.7748v2 page 59 equation 7.16 and line 7.15, kappa equal to 49. -/
theorem eq716_scaled_terms_exceed_v2_allowance :
    (1.9075e-8 : ℝ) < 4.269e-14 + (380600 + 76 * Real.sqrt 300000) / Real.sqrt 1e25 := by
  have h1 : (547 : ℝ) ≤ Real.sqrt 300000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.sqrt 1e25 ≤ 3.17e12 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp : (0 : ℝ) < Real.sqrt 1e25 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (1.9075e-8 : ℝ) < (380600 + 76 * Real.sqrt 300000) / Real.sqrt 1e25 := by
    rw [lt_div_iff₀ hp]; nlinarith
  linarith

/-- The book corrects the square root to that of 1e25, but its printed value
1.33805e-8 is ten times smaller than the displayed terms, which exceed 1.338e-7.
Helfgott book 1501.05438v2 printed page 264 equation 14.17. -/
theorem book_eq1417_terms_exceed_printed :
    (1.338e-7 : ℝ) < 2.485e-19 + (381500 + 76 * Real.sqrt 300000) / Real.sqrt 1e25 := by
  have h1 : (547.72 : ℝ) ≤ Real.sqrt 300000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.sqrt 1e25 ≤ 3.1623e12 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp : (0 : ℝ) < Real.sqrt 1e25 := Real.sqrt_pos.mpr (by norm_num)
  have h3 : (1.338e-7 : ℝ) < (381500 + 76 * Real.sqrt 300000) / Real.sqrt 1e25 := by
    rw [lt_div_iff₀ hp]; nlinarith
  have h4 : (0 : ℝ) ≤ 2.485e-19 := by norm_num
  linarith

/-! Pass 3. Route through an explicit psi bound instead of Major arcs Corollary 1.3. -/

open MeasureTheory

/-- LEAF: explicit psi bound, HARD for Codex. BKLNW 2021 arXiv 2002.11068v2: (A.26) from
Buthe 2018 eq 1.5 for 100 ≤ x ≤ 1e19 with 0.94; eps(19 log 10) = 1.93378e-8 for x ≥ 1e19,
Corollary 15.1 and page 25; Table 8 rows b ≥ 50 all at most 1.11990e-9 up to e^26000, and
eps = 4.60e-14 for x ≥ e^3000 by Platt and Trudgian, page 3. Pass 4 checked PDF pages 3, 24,
25, 26 as images: Table 8 bounds psi, rows valid on e^b to e^b', constants exact. -/
theorem psi_explicit_bklnw (t : ℝ) (ht : 100 < t) :
    |(∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - t| ≤
      (if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) := by
  sorry

/-- Finite check, kernel decide: lcm of 1 to k is at most 7 to the k for k up to 100.
Pass 4 helper for psi_small_range. -/
theorem lcmUpto_le_seven_pow : ∀ k : ℕ, k ≤ 100 → Nat.lcmUpto k ≤ 7 ^ k := by
  decide +kernel

/-- Finite range of the psi bound, PROVED in pass 4. For 0 ≤ t ≤ 100, psi of t is at
most 2t, via psi of n equal to log of lcm of 1 to n and lcm at most 7 to the n; it closes
the range below BKLNW 2021 (A.26). -/
theorem psi_small_range (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 100) :
    |(∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - t| ≤ t := by
  have hsum : (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))
      = Chebyshev.psi (⌊t⌋₊ : ℝ) := by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast, Finset.range_eq_Ico]
    rfl
  rw [hsum]
  set k := ⌊t⌋₊ with hk
  have hkt : (k : ℝ) ≤ t := Nat.floor_le ht0
  have hk100 : k ≤ 100 := by
    have : k ≤ ⌊(100:ℝ)⌋₊ := Nat.floor_le_floor ht
    simpa using this
  have hpos : 0 ≤ Chebyshev.psi (k : ℝ) := Chebyshev.psi_nonneg _
  have hlcm : (0:ℝ) < (Nat.lcmUpto k : ℝ) := by
    have : 0 < Nat.lcmUpto k := Nat.lcmUpto_pos k
    exact_mod_cast this
  have h7 : (Nat.lcmUpto k : ℝ) ≤ (7:ℝ) ^ k := by exact_mod_cast lcmUpto_le_seven_pow k hk100
  have hlog7 : Real.log 7 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.exp_one_gt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h2]; nlinarith
  have hpsi : Chebyshev.psi (k : ℝ) ≤ 2 * k := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    calc Real.log (Nat.lcmUpto k) ≤ Real.log ((7:ℝ) ^ k) := Real.log_le_log hlcm h7
      _ = k * Real.log 7 := by rw [Real.log_pow]
      _ ≤ k * 2 := by gcongr
      _ = 2 * k := by ring
  rw [abs_le]; constructor <;> linarith

/-! ### Auxiliary lemmas for `abel_star_bound`

Bounds and differentiability of the eta star weight `starWeight`, its Gaussian decay, the
partial summation of Mathlib `NumberTheory.AbelSummation`, and the mass identity. -/

open Filter Topology

/-- Eta two is at most four log two in absolute value. -/
private theorem etaTwo_abs_le (t : ℝ) :
    |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold LeanLab.Helfgott2013.EtaTwo.etaTwo
  split_ifs with h
  · have hmax : 0 ≤ max (Real.log 2 - |Real.log (2 * t)|) 0 := le_max_right _ _
    rw [abs_of_nonneg (by positivity)]
    have hle : max (Real.log 2 - |Real.log (2 * t)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * t))]) h2.le
    linarith
  · rw [abs_zero]; positivity

/-- The Gaussian profile is differentiable. -/
private theorem differentiable_phi :
    Differentiable ℝ LeanLab.Helfgott2013.GaussianL2.phi := by
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  fun_prop

/-- The explicit derivative of the Gaussian profile. -/
private theorem deriv_phi_eq (z : ℝ) :
    deriv LeanLab.Helfgott2013.GaussianL2.phi z =
      (2 * z - z ^ 3) * Real.exp (-(z ^ 2) / 2) := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 2 / 2))
      (Real.exp (-(z ^ 2) / 2) * (-z)) z := by
    have h3 : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-z) z := by
      have h := (hasDerivAt_pow 2 z).neg.div_const 2
      refine h.congr_deriv ?_
      ring
    simpa using HasDerivAt.exp h3
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  have h4 : HasDerivAt (fun t : ℝ => t ^ 2 * Real.exp (-t ^ 2 / 2))
      (2 * z * Real.exp (-(z ^ 2) / 2) + z ^ 2 * (Real.exp (-(z ^ 2) / 2) * -z)) z :=
    h1.mul h2
  rw [h4.deriv]
  ring

/-- Eta star vanishes at nonpositive arguments. -/
private theorem starWeight_eq_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    Task580.starWeight s = 0 := by
  have hdef : Task580.starWeight s = ∫ y in Set.Ioi (0 : ℝ),
      LeanLab.HelfgottArcs.eta2 y * LeanLab.HelfgottArcs.etaT2 (49 * s / y) / y := rfl
  rw [hdef]
  refine setIntegral_eq_zero_of_forall_eq_zero (fun y hy => ?_)
  have hy0 : 0 < y := hy
  have hz : 49 * s / y ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) hy0.le
  rw [LeanLab.HelfgottArcs.etaT2, if_neg (not_lt.mpr hz)]
  ring

/-- Eta star is at most a multiple of `s ^ 2` near zero. -/
private theorem starWeight_abs_le_sq_aux {s : ℝ} (hs : 0 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := by
  have h := Task420.etaStar_gaussian_bound (w := 49 * s) (by positivity)
  have he : Real.exp (-(49 * s) ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 ≤ (49 * s) ^ 2 := sq_nonneg _
    linarith)
  change |LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
    (49 * s)| ≤ _
  calc _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-(49 * s) ^ 2 / 2) := h
    _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * 1 := by gcongr
    _ = _ := by ring

/-- Eta star has derivative zero at the origin, where it vanishes on the left and is
quadratic on the right. -/
private theorem starWeight_hasDerivAt_zero : HasDerivAt Task580.starWeight 0 0 := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2 with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hzero : Task580.starWeight 0 = 0 := starWeight_eq_zero_of_nonpos le_rfl
  have hslope : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ‖slope Task580.starWeight 0 s‖ ≤ K * ‖s‖ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [slope_def_field]
    rcases lt_or_ge 0 s with hspos | hsnonpos
    · have hb := starWeight_abs_le_sq_aux hspos.le
      rw [hzero, sub_zero, sub_zero, Real.norm_eq_abs, abs_div, Real.norm_eq_abs,
        abs_of_pos hspos, div_le_iff₀ hspos]
      rw [hK]
      calc |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 := hb
        _ = 64 * Real.log 2 ^ 2 * 49 ^ 2 * s * s := by ring
    · have hz : Task580.starWeight s = 0 := starWeight_eq_zero_of_nonpos hsnonpos
      rw [hz, hzero, sub_self, zero_div, norm_zero]
      exact mul_nonneg hK0 (norm_nonneg s)
  have hlim : Tendsto (fun s : ℝ => K * ‖s‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => K * ‖s‖) (𝓝 (0 : ℝ)) (𝓝 (K * ‖(0 : ℝ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  exact hasDerivAt_iff_tendsto_slope.mpr (squeeze_zero_norm' hslope hlim)

/-- Eta star is differentiable at every positive argument, by differentiation under the
Mellin convolution integral on the compact support of eta two, with the explicit
derivative formula. -/
private theorem starWeight_hasDerivAt_of_pos {s₀ : ℝ} (hs₀ : 0 < s₀) :
    HasDerivAt Task580.starWeight
      (∫ t in (1 / 4 : ℝ)..1, LeanLab.Helfgott2013.EtaTwo.etaTwo t *
        (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s₀ / t) * (49 / t)) / t) s₀ := by
  set W : ℝ → ℝ → ℝ := fun s t => LeanLab.Helfgott2013.EtaTwo.etaTwo t *
    LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) / t with hW
  set W' : ℝ → ℝ → ℝ := fun s t => LeanLab.Helfgott2013.EtaTwo.etaTwo t *
    (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) * (49 / t)) / t with hW'
  have hphi_cont : Continuous LeanLab.Helfgott2013.GaussianL2.phi := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    fun_prop
  have hphi_meas : Measurable LeanLab.Helfgott2013.GaussianL2.phi := hphi_cont.measurable
  have heta_meas : Measurable LeanLab.Helfgott2013.EtaTwo.etaTwo := by
    have h : Measurable (fun t : ℝ => 4 * max (Real.log 2 - |Real.log (2 * t)|) 0) := by
      fun_prop
    exact Measurable.ite measurableSet_Ioi h measurable_const
  have hcd : ContDiff ℝ 2 LeanLab.Helfgott2013.GaussianL2.phi := by
    unfold LeanLab.Helfgott2013.GaussianL2.phi
    fun_prop
  have hderiv_cont : Continuous (deriv LeanLab.Helfgott2013.GaussianL2.phi) :=
    hcd.continuous_deriv (by norm_num)
  have hderiv_meas : Measurable (deriv LeanLab.Helfgott2013.GaussianL2.phi) :=
    hderiv_cont.measurable
  have hstar : ∀ x : ℝ, 0 ≤ x → Task580.starWeight x = ∫ t in (1 / 4 : ℝ)..1, W x t := by
    intro x hx
    rw [show Task580.starWeight x = LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * x) from rfl,
      LeanLab.Ternary.Task420.etaStar_eq_mellin (mul_nonneg (by norm_num) hx)]
    simp only [LeanLab.Helfgott2013.MellinL2.mellin, hW]
  set M : ℝ := 392 * s₀ with hM
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hderiv_cont.continuousOn.abs).bddAbove
  have hCbound : ∀ z ∈ Set.Icc (0 : ℝ) M,
      |deriv LeanLab.Helfgott2013.GaussianL2.phi z| ≤ C := by
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hCbound 0 ⟨le_rfl, by rw [hM]; linarith⟩)
  have hnbhd : Set.Ioo (0 : ℝ) (2 * s₀) ∈ 𝓝 s₀ :=
    isOpen_Ioo.mem_nhds ⟨hs₀, by linarith⟩
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (1 / 4 : ℝ)) (b := 1) (μ := volume) (F := W) (F' := W') (x₀ := s₀)
    (s := Set.Ioo (0 : ℝ) (2 * s₀)) (bound := fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
    hnbhd
    (Eventually.of_forall fun x => by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW]
      exact (heta_meas.mul (hphi_meas.comp (measurable_const.div measurable_id))).div
        measurable_id)
    (by
      have hI : ContinuousOn (W s₀) (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          exact ht0.ne'
        have hq : ContinuousOn (fun t : ℝ => 49 * s₀ / t) (Set.Icc (1 / 4 : ℝ) 1) :=
          (continuousOn_const (c := 49 * s₀)).div continuousOn_id hne
        have hPhi : ContinuousOn (fun t : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (49 * s₀ / t))
            (Set.Icc (1 / 4 : ℝ) 1) := hphi_cont.comp_continuousOn hq
        have h := (LeanLab.Helfgott2013.EtaTwo.continuousOn_etaTwo.mul hPhi).div
          continuousOn_id hne
        refine ContinuousOn.congr h ?_
        intro t ht
        simp only [hW, Pi.mul_apply, Pi.div_apply, id_eq]
      exact hI.intervalIntegrable_of_Icc (by norm_num))
    (by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW']
      exact (heta_meas.mul ((hderiv_meas.comp (measurable_const.div measurable_id)).mul
        (measurable_const.div measurable_id))).div measurable_id)
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have hu : t ∈ Set.uIoc (1 / 4 : ℝ) 1 := ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at hu
      have ht0 : 0 < t := by linarith [htI.1]
      have hx0 : 0 < x := hx.1
      have hz0 : 0 ≤ 49 * x / t := div_nonneg (by positivity) ht0.le
      have hzM : 49 * x / t ≤ M := by
        rw [hM, div_le_iff₀ ht0]
        nlinarith [hx.2, htI.1]
      have hE : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := etaTwo_abs_le t
      have hP : |deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| ≤ C :=
        hCbound _ ⟨hz0, hzM⟩
      have h49 : 0 < 49 / t := by positivity
      rw [Real.norm_eq_abs, hW']
      have hsplit : |LeanLab.Helfgott2013.EtaTwo.etaTwo t *
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t) * (49 / t)) / t| =
          |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
            (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| * (49 / t)) / t := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos h49, abs_of_pos ht0]
      rw [hsplit, div_le_iff₀ ht0]
      have hstep : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
          (|deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)| * (49 / t)) ≤
          (4 * Real.log 2) * (C * (49 / t)) :=
        mul_le_mul hE (mul_le_mul hP le_rfl h49.le hCnn) (by positivity)
          (by have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith)
      have hrhs : (4 * Real.log 2 * C * 49 / t ^ 2) * t =
          (4 * Real.log 2) * (C * (49 / t)) := by
        field_simp
      rw [hrhs]
      exact hstep)
    (by
      have hcont : ContinuousOn (fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
          (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ^ 2 ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          positivity
        exact continuousOn_const.div (continuousOn_id.pow 2) hne
      exact hcont.intervalIntegrable_of_Icc (by norm_num))
    (by
      refine Eventually.of_forall fun t ht x hx => ?_
      have hu : t ∈ Set.uIoc (1 / 4 : ℝ) 1 := ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at hu
      have ht0 : 0 < t := by linarith [htI.1]
      have hinner : HasDerivAt (fun s : ℝ => 49 * s / t) (49 / t) x := by
        simpa using ((hasDerivAt_id x).const_mul (49 : ℝ)).div_const t
      have hphi : HasDerivAt LeanLab.Helfgott2013.GaussianL2.phi
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * x / t)) (49 * x / t) :=
        (differentiable_phi (49 * x / t)).hasDerivAt
      have hcomp := hphi.comp x hinner
      have hfin := (hcomp.const_mul (LeanLab.Helfgott2013.EtaTwo.etaTwo t)).div_const t
      simpa only [hW, hW', Function.comp_apply] using hfin)
  exact hmain.2.congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hs₀] with x hx; exact hstar x (le_of_lt hx))

/-- Eta star is differentiable on the closed positive axis. -/
private theorem starWeight_differentiableAt_nonneg :
    ∀ s : ℝ, 0 ≤ s → DifferentiableAt ℝ Task580.starWeight s := by
  intro s hs
  rcases lt_or_eq_of_le hs with h | h
  · exact (starWeight_hasDerivAt_of_pos h).differentiableAt
  · rw [← h]
    exact starWeight_hasDerivAt_zero.differentiableAt

/-- Eta star is at most 64 log 2 squared times 49 s squared, for s nonnegative. -/
private theorem starWeight_abs_le_sq {s : ℝ} (hs : 0 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * s ^ 2 :=
  starWeight_abs_le_sq_aux hs

/-- Eta star at s is at most 64 log 2 squared times 49 s squared times e to the minus s,
for s at least 1. -/
private theorem starWeight_abs_le_exp {s : ℝ} (hs : 1 ≤ s) :
    |Task580.starWeight s| ≤ 64 * Real.log 2 ^ 2 * 49 ^ 2 * (s ^ 2 * Real.exp (-s)) := by
  have h := Task420.etaStar_gaussian_bound (w := 49 * s) (by positivity)
  have he : Real.exp (-(49 * s) ^ 2 / 2) ≤ Real.exp (-s) := Real.exp_le_exp.mpr (by nlinarith)
  change |LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2 LeanLab.HelfgottArcs.etaT2
    (49 * s)| ≤ _
  calc _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-(49 * s) ^ 2 / 2) := h
    _ ≤ 64 * Real.log 2 ^ 2 * (49 * s) ^ 2 * Real.exp (-s) := by gcongr
    _ = _ := by ring

/-- Boundary term at 0 of the integration by parts, from the quadratic bound at the
origin. -/
private theorem starWeight_mul_tendsto_zero :
    Tendsto (fun s => s * Task580.starWeight s) (𝓝[>] 0) (𝓝 0) := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2
  have hlim : Tendsto (fun s : ℝ => K * s ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => K * s ^ 3) (𝓝 0) (𝓝 (K * 0 ^ 3)) :=
        (continuous_const.mul (continuous_pow 3)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs0 : 0 < s := hs
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  have := starWeight_abs_le_sq hs0.le
  calc s * |Task580.starWeight s| ≤ s * (K * s ^ 2) := by gcongr
    _ = K * s ^ 3 := by ring

/-- Boundary term at infinity of the integration by parts, from the Gaussian bound on
eta star. -/
private theorem starWeight_mul_tendsto_top :
    Tendsto (fun s => s * Task580.starWeight s) atTop (𝓝 0) := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2
  have hlim : Tendsto (fun s : ℝ => K * (s ^ 3 * Real.exp (-s))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
  have := starWeight_abs_le_exp hs
  calc s * |Task580.starWeight s| ≤ s * (K * (s ^ 2 * Real.exp (-s))) := by gcongr
    _ = K * (s ^ 3 * Real.exp (-s)) := by ring

/-- The eta star weight is integrable on the positive axis, since its integral is nonzero. -/
private theorem starWeight_integrableOn : IntegrableOn Task580.starWeight (Set.Ioi 0) := by
  apply Integrable.of_integral_ne_zero
  rw [Task580.starWeight_integral]
  have : (0 : ℝ) < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (by positivity)
  have hk : LeanLab.Helfgott2013.κ = 49 := rfl
  rw [hk]; positivity

/-- The derivative of eta star at nonpositive arguments vanishes. -/
private theorem starWeight_deriv_of_nonpos {s : ℝ} (hs : s ≤ 0) :
    deriv Task580.starWeight s = 0 := by
  rcases lt_or_eq_of_le hs with h | h
  · have hev : Task580.starWeight =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds h] with u hu
      exact starWeight_eq_zero_of_nonpos hu.le
    rw [hev.deriv_eq]; simp
  · rw [h]; exact starWeight_hasDerivAt_zero.deriv

/-- The derivative of eta star is dominated by a cubic times a Gaussian. -/
private theorem starWeight_deriv_abs_le (s : ℝ) :
    |deriv Task580.starWeight s| ≤
      1.3e10 * (|s| + |s| ^ 3) * Real.exp (-1200 * s ^ 2) := by
  rcases lt_or_ge 0 s with hs | hs
  · rw [(starWeight_hasDerivAt_of_pos hs).deriv]
    have hlog : Real.log 2 ≤ 0.7 := by
      have h := Real.log_two_lt_d9
      linarith
    have hs0 : 0 ≤ s := hs.le
    have hpt : ∀ t ∈ Set.uIoc (1 / 4 : ℝ) 1,
        ‖LeanLab.Helfgott2013.EtaTwo.etaTwo t *
          (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) * (49 / t)) / t‖ ≤
          1.7e10 * (s + s ^ 3) * Real.exp (-1200 * s ^ 2) := by
      intro t ht
      have htI : t ∈ Set.Ioc (1 / 4 : ℝ) 1 := by
        rwa [Set.uIoc_of_le (by norm_num)] at ht
      have ht0 : 0 < t := by linarith [htI.1]
      have hz0 : 0 < 49 * s / t := by positivity
      have hzlo : 49 * s ≤ 49 * s / t := by
        rw [le_div_iff₀ ht0]; nlinarith [htI.2]
      have hzhi : 49 * s / t ≤ 196 * s := by
        rw [div_le_iff₀ ht0]; nlinarith [htI.1]
      have hexp : Real.exp (-((49 * s / t) ^ 2) / 2) ≤ Real.exp (-1200 * s ^ 2) := by
        apply Real.exp_le_exp.mpr
        have h1 : (49 * s) ^ 2 ≤ (49 * s / t) ^ 2 :=
          pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 49 * s) hzlo 2
        nlinarith
      have hphi : |deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t)| ≤
          (392 * s + 7529536 * s ^ 3) * Real.exp (-1200 * s ^ 2) := by
        rw [deriv_phi_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 : |2 * (49 * s / t) - (49 * s / t) ^ 3| ≤
            2 * (49 * s / t) + (49 * s / t) ^ 3 := by
          rw [abs_le]
          constructor <;> nlinarith [hz0, sq_nonneg (49 * s / t)]
        have hz3 : (49 * s / t) ^ 3 ≤ 7529536 * s ^ 3 := by
          have h := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 49 * s / t) hzhi 3
          have h196 : (196 * s) ^ 3 = 7529536 * s ^ 3 := by ring
          linarith
        have hnn : (0:ℝ) ≤ 2 * (49 * s / t) + (49 * s / t) ^ 3 := by positivity
        have h3 : 2 * (49 * s / t) + (49 * s / t) ^ 3 ≤ 392 * s + 7529536 * s ^ 3 := by
          linarith
        calc |2 * (49 * s / t) - (49 * s / t) ^ 3| * Real.exp (-((49 * s / t) ^ 2) / 2)
            ≤ (2 * (49 * s / t) + (49 * s / t) ^ 3) * Real.exp (-((49 * s / t) ^ 2) / 2) := by
              apply mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ ≤ (392 * s + 7529536 * s ^ 3) * Real.exp (-1200 * s ^ 2) := by
              apply mul_le_mul h3 hexp (Real.exp_pos _).le
              linarith
      have h49 : (49 / t) / t ≤ 784 := by
        rw [div_div, div_le_iff₀ (by positivity : (0:ℝ) < t * t)]
        nlinarith [htI.1, sq_nonneg (t - 1 / 4)]
      have hAB : 4 * Real.log 2 * (392 * s + 7529536 * s ^ 3) * 784 ≤
          1.7e10 * (s + s ^ 3) := by
        have hs3 : 0 ≤ s ^ 3 := by positivity
        nlinarith [hs0, hs3, sq_nonneg s, hlog]
      calc ‖LeanLab.Helfgott2013.EtaTwo.etaTwo t *
            (deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t) * (49 / t)) / t‖
          = |LeanLab.Helfgott2013.EtaTwo.etaTwo t| *
              |deriv LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t)| * ((49 / t) / t) := by
            rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_of_pos ht0,
              abs_of_pos (by positivity : (0:ℝ) < 49 / t)]
            ring
        _ ≤ (4 * Real.log 2) *
              ((392 * s + 7529536 * s ^ 3) * Real.exp (-1200 * s ^ 2)) * 784 := by
            apply mul_le_mul
              (mul_le_mul (etaTwo_abs_le t) hphi (abs_nonneg _) (by positivity))
            · exact h49
            · positivity
            · positivity
        _ = (4 * Real.log 2 * (392 * s + 7529536 * s ^ 3) * 784) *
              Real.exp (-1200 * s ^ 2) := by ring
        _ ≤ (1.7e10 * (s + s ^ 3)) * Real.exp (-1200 * s ^ 2) :=
            mul_le_mul_of_nonneg_right hAB (Real.exp_pos _).le
        _ = 1.7e10 * (s + s ^ 3) * Real.exp (-1200 * s ^ 2) := by ring
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 - 1 / 4)] at hbound
    have hs3 : 0 ≤ s ^ 3 := by positivity
    have he : 0 ≤ Real.exp (-1200 * s ^ 2) := (Real.exp_pos _).le
    rw [abs_of_pos hs]
    nlinarith [hbound, hs0, hs3, he]
  · rw [starWeight_deriv_of_nonpos hs, abs_zero, abs_of_nonpos hs]
    have h2 : (0:ℝ) ≤ -s := by linarith
    have h3 : (0:ℝ) ≤ (-s) ^ 3 := by positivity
    have he : (0:ℝ) ≤ Real.exp (-1200 * s ^ 2) := (Real.exp_pos _).le
    have hpos : (0:ℝ) ≤ 1.3e10 * (-s + (-s) ^ 3) * Real.exp (-1200 * s ^ 2) := by positivity
    linarith

/-- psi of t is at most t times t plus one for t nonnegative, from Lambda of n at most n. -/
private theorem psiSum_le (t : ℝ) (ht : 0 ≤ t) :
    (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ (t + 1) * t := by
  have hb : ∀ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) ≤ t := by
    intro n hn
    have hn' : n ≤ ⌊t⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have h1 : (n : ℝ) ≤ t := (Nat.cast_le.mpr hn').trans (Nat.floor_le ht)
    calc (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n :=
          ArithmeticFunction.vonMangoldt_le_log
      _ ≤ n := Real.log_le_self (Nat.cast_nonneg n)
      _ ≤ t := h1
  have h := Finset.sum_le_card_nsmul (Finset.range (⌊t⌋₊ + 1))
    (fun n => (ArithmeticFunction.vonMangoldt n : ℝ)) t hb
  rw [Finset.card_range, nsmul_eq_mul] at h
  have h2 : ((⌊t⌋₊ + 1 : ℕ) : ℝ) ≤ t + 1 := by
    push_cast; linarith [Nat.floor_le ht]
  nlinarith

/-- t to the k times e to the minus b t squared is integrable on the positive axis. -/
private theorem integrableOn_pow_mul_exp_neg_sq (k : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(b * t ^ 2))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (k : ℝ)) (b := b)
    (by have hk : (0:ℝ) ≤ (k:ℝ) := Nat.cast_nonneg k; linarith) (by norm_num) hb
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only
  rw [Real.rpow_natCast]
  norm_num

/-- The uniform dominating function of the Abel integrands. -/
private theorem integrableOn_dominated (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => 1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) *
      Real.exp (-(1200 / x ^ 2 * t ^ 2))) (Set.Ioi 0) := by
  have hb : 0 < 1200 / x ^ 2 := by positivity
  have h : IntegrableOn (fun t : ℝ => 1e11 * (1 / x ^ 2 + 1 / x ^ 4) *
      (t ^ 5 * Real.exp (-(1200 / x ^ 2 * t ^ 2)) +
        t ^ 0 * Real.exp (-(1200 / x ^ 2 * t ^ 2)))) (Set.Ioi 0) :=
    ((integrableOn_pow_mul_exp_neg_sq 5 hb).add
      (integrableOn_pow_mul_exp_neg_sq 0 hb)).const_mul (1e11 * (1 / x ^ 2 + 1 / x ^ 4))
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

/-- Linear and cubic growth against the fifth power. -/
private theorem lin_cubic_le_fifth {t : ℝ} (ht : 0 ≤ t) :
    t + t ^ 3 ≤ 2 * (t ^ 5 + 1) := by
  rcases le_or_gt t 1 with h | h
  · have h3 : t ^ 3 ≤ 1 := by
      have := mul_nonneg (sub_nonneg.mpr h) (by positivity : (0:ℝ) ≤ 1 + t + t ^ 2)
      nlinarith
    have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
    linarith
  · have h35 : t ^ 3 ≤ t ^ 5 := by
      have ht2 : (1:ℝ) ≤ t ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ) ≤ t ^ 3)
      nlinarith
    have h13 : t ≤ t ^ 3 := by
      have ht2 : (1:ℝ) ≤ t ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ) ≤ t)
      nlinarith
    have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
    linarith

/-- Squared and fourth powers against the fifth power. -/
private theorem sq_quart_le_fifth {t : ℝ} (ht : 0 ≤ t) :
    t ^ 2 + t ^ 4 ≤ 2 * (t ^ 5 + 1) := by
  rcases le_or_gt t 1 with h | h
  · have h2 : t ^ 2 ≤ 1 := by nlinarith
    have h4 : t ^ 4 ≤ 1 := by nlinarith
    have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
    linarith
  · have h45 : t ^ 4 ≤ t ^ 5 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt h) (by positivity : (0:ℝ) ≤ t ^ 4)
      nlinarith
    have h25 : t ^ 2 ≤ t ^ 4 := by
      have ht2 : (1:ℝ) ≤ t ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_left ht2 (by positivity : (0:ℝ) ≤ t ^ 2)
      nlinarith
    linarith

/-- The psi weighted derivative of eta star is integrable. -/
private theorem integrableOn_psi_mul_deriv (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ)) *
      (deriv Task580.starWeight (t / x) / x)) (Set.Ioi 0) := by
  have hD := integrableOn_dominated x hx
  have hm : Measurable (fun t : ℝ =>
      (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))) :=
    (measurable_from_top (f := fun k : ℕ =>
      ∑ n ∈ Finset.range (k + 1), (ArithmeticFunction.vonMangoldt n : ℝ))).comp
      Nat.measurable_floor
  refine Integrable.mono' hD ?_ ?_
  · have hm' : Measurable (fun t : ℝ =>
        (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          (deriv Task580.starWeight (t / x) / x)) :=
      Measurable.mul hm (Measurable.div
        ((measurable_deriv Task580.starWeight).comp (measurable_id.div_const x))
        measurable_const)
    exact hm'.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hP0 : 0 ≤ ∑ n ∈ Finset.range (⌊t⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ) :=
      Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hP := psiSum_le t ht0.le
    have hd := starWeight_deriv_abs_le (t / x)
    rw [abs_of_pos (div_pos ht0 hx)] at hd
    have hexp : -(1200 / x ^ 2 * t ^ 2) = -1200 * (t / x) ^ 2 := by
      rw [div_pow]; ring
    rw [hexp]
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hx]
    have hd' : |deriv Task580.starWeight (t / x)| / x ≤
        1.3e10 * ((t / x) + (t / x) ^ 3) * Real.exp (-1200 * (t / x) ^ 2) / x := by
      rw [div_le_div_iff_of_pos_right hx]; exact hd
    have hP' : |∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)| ≤
        (t + 1) * t := by rw [abs_of_nonneg hP0]; exact hP
    have hpoly : (t + 1) * t * (1.3e10 * ((t / x) + (t / x) ^ 3) / x) ≤
        1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) := by
      have hcore : t ^ 2 * (t + 1) * (x ^ 2 + t ^ 2) ≤ 2 * (x ^ 2 + 1) * (t ^ 5 + 1) := by
        rcases le_or_gt t 1 with h1 | h1
        · have ht2 : t ^ 2 ≤ 1 := by nlinarith
          have ht1 : t + 1 ≤ 2 := by linarith
          have hxx : x ^ 2 + t ^ 2 ≤ x ^ 2 + 1 := by nlinarith
          have h2 : t ^ 2 * (t + 1) ≤ 2 := by
            have := mul_le_mul ht2 ht1 (by linarith : (0:ℝ) ≤ t + 1) (by norm_num : (0:ℝ) ≤ 1)
            linarith
          calc t ^ 2 * (t + 1) * (x ^ 2 + t ^ 2) ≤ 2 * (x ^ 2 + 1) :=
                mul_le_mul h2 hxx (by nlinarith) (by norm_num)
            _ ≤ 2 * (x ^ 2 + 1) * (t ^ 5 + 1) := by
                have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
                nlinarith
        · have hxx : x ^ 2 + t ^ 2 ≤ (x ^ 2 + 1) * t ^ 2 := by
            have := mul_nonneg (sq_nonneg x) (by nlinarith : (0:ℝ) ≤ t ^ 2 - 1)
            nlinarith
          have h45 : t ^ 4 * (t + 1) ≤ 2 * t ^ 5 := by
            have := mul_nonneg (by positivity : (0:ℝ) ≤ t ^ 4) (by linarith : (0:ℝ) ≤ t - 1)
            nlinarith
          calc t ^ 2 * (t + 1) * (x ^ 2 + t ^ 2)
              ≤ t ^ 2 * (t + 1) * ((x ^ 2 + 1) * t ^ 2) :=
                mul_le_mul_of_nonneg_left hxx (by positivity)
            _ = (x ^ 2 + 1) * (t ^ 4 * (t + 1)) := by ring
            _ ≤ (x ^ 2 + 1) * (2 * t ^ 5) :=
                mul_le_mul_of_nonneg_left h45 (by positivity)
            _ ≤ 2 * (x ^ 2 + 1) * (t ^ 5 + 1) := by
                have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
                nlinarith
      have hX : 0 ≤ (x ^ 2 + 1) * (t ^ 5 + 1) := by positivity
      have hfirst : (t + 1) * t * (1.3e10 * ((t / x) + (t / x) ^ 3) / x)
          = 1.3e10 * (t ^ 2 * (t + 1) * (x ^ 2 + t ^ 2)) * (x ^ 4)⁻¹ := by
        have hx0 : x ≠ 0 := hx.ne'
        field_simp
      have hlast : 1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹
          = 1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) := by
        have hx0 : x ≠ 0 := hx.ne'
        field_simp
      rw [hfirst, ← hlast]
      have hstep : 1.3e10 * (2 * ((x ^ 2 + 1) * (t ^ 5 + 1))) ≤
          1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) := by nlinarith [hX]
      have e2 : 1.3e10 * (2 * ((x ^ 2 + 1) * (t ^ 5 + 1))) =
          1.3e10 * (2 * (x ^ 2 + 1) * (t ^ 5 + 1)) := by ring
      calc 1.3e10 * (t ^ 2 * (t + 1) * (x ^ 2 + t ^ 2)) * (x ^ 4)⁻¹
          ≤ 1.3e10 * (2 * (x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [hcore]
        _ = (1.3e10 * (2 * ((x ^ 2 + 1) * (t ^ 5 + 1)))) * (x ^ 4)⁻¹ := by
            rw [e2]
        _ ≤ (1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1))) * (x ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = 1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹ := by ring
    calc |∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)| *
          (|deriv Task580.starWeight (t / x)| / x)
        ≤ ((t + 1) * t) * (1.3e10 * ((t / x) + (t / x) ^ 3) *
            Real.exp (-1200 * (t / x) ^ 2) / x) := by
          exact mul_le_mul hP' hd' (by positivity) (by positivity)
      _ = ((t + 1) * t * (1.3e10 * ((t / x) + (t / x) ^ 3) / x)) *
            Real.exp (-1200 * (t / x) ^ 2) := by ring
      _ ≤ (1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1)) *
            Real.exp (-1200 * (t / x) ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le

/-- Linear growth against the fifth power, with the scale factor of the weight. -/
private theorem lin_le_core {t x : ℝ} (ht : 0 ≤ t) :
    t * (x ^ 2 + t ^ 2) ≤ (x ^ 2 + 1) * (t ^ 5 + 1) := by
  rcases le_or_gt t 1 with h | h
  · have htt : t * (x ^ 2 + t ^ 2) ≤ 1 * (x ^ 2 + 1) := by
      apply mul_le_mul (by linarith) (by nlinarith) (by nlinarith) (by norm_num)
    have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
    nlinarith
  · have hxx : x ^ 2 + t ^ 2 ≤ (x ^ 2 + 1) * t ^ 2 := by
      have := mul_nonneg (sq_nonneg x) (by nlinarith : (0:ℝ) ≤ t ^ 2 - 1)
      nlinarith
    have h35 : t ^ 3 ≤ t ^ 5 + 1 := by
      have := mul_nonneg (by positivity : (0:ℝ) ≤ t ^ 3) (by nlinarith : (0:ℝ) ≤ t ^ 2 - 1)
      have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
      nlinarith
    calc t * (x ^ 2 + t ^ 2) ≤ t * ((x ^ 2 + 1) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hxx ht
      _ = (x ^ 2 + 1) * t ^ 3 := by ring
      _ ≤ (x ^ 2 + 1) * (t ^ 5 + 1) := by
          apply mul_le_mul_of_nonneg_left h35 (by positivity)

/-- Quadratic growth against the fifth power, with the scale factor of the weight. -/
private theorem sq_le_core {t x : ℝ} (ht : 0 ≤ t) :
    t ^ 2 * (x ^ 2 + t ^ 2) ≤ (x ^ 2 + 1) * (t ^ 5 + 1) := by
  rcases le_or_gt t 1 with h | h
  · have htt : t ^ 2 * (x ^ 2 + t ^ 2) ≤ 1 * (x ^ 2 + 1) := by
      apply mul_le_mul (by nlinarith) (by nlinarith) (by nlinarith) (by norm_num)
    have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
    nlinarith
  · have hxx : x ^ 2 + t ^ 2 ≤ (x ^ 2 + 1) * t ^ 2 := by
      have := mul_nonneg (sq_nonneg x) (by nlinarith : (0:ℝ) ≤ t ^ 2 - 1)
      nlinarith
    have h45 : t ^ 4 ≤ t ^ 5 + 1 := by
      have := mul_nonneg (by positivity : (0:ℝ) ≤ t ^ 4) (by nlinarith : (0:ℝ) ≤ t - 1)
      have h5 : (0:ℝ) ≤ t ^ 5 := by positivity
      nlinarith
    calc t ^ 2 * (x ^ 2 + t ^ 2) ≤ t ^ 2 * ((x ^ 2 + 1) * t ^ 2) :=
          mul_le_mul_of_nonneg_left hxx (by positivity)
      _ = (x ^ 2 + 1) * t ^ 4 := by ring
      _ ≤ (x ^ 2 + 1) * (t ^ 5 + 1) := by
          apply mul_le_mul_of_nonneg_left h45 (by positivity)

/-- The scaled derivative of eta star is integrable on the positive axis. -/
private theorem integrableOn_deriv_scaled (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => deriv Task580.starWeight (t / x) / x) (Set.Ioi 0) := by
  have hD := integrableOn_dominated x hx
  have hm' : Measurable (fun t : ℝ => deriv Task580.starWeight (t / x) / x) :=
    Measurable.div ((measurable_deriv Task580.starWeight).comp (measurable_id.div_const x))
      measurable_const
  refine Integrable.mono' hD hm'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hd := starWeight_deriv_abs_le (t / x)
  rw [abs_of_pos (div_pos ht0 hx)] at hd
  have hexp : -(1200 / x ^ 2 * t ^ 2) = -1200 * (t / x) ^ 2 := by
    rw [div_pow]; ring
  rw [hexp, Real.norm_eq_abs, abs_div, abs_of_pos hx]
  have hmid : (1.3e10 * ((t / x) + (t / x) ^ 3) * Real.exp (-1200 * (t / x) ^ 2)) / x
      = 1.3e10 * (t * (x ^ 2 + t ^ 2)) * (x ^ 4)⁻¹ * Real.exp (-1200 * (t / x) ^ 2) := by
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  have hright : (1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹) *
        Real.exp (-1200 * (t / x) ^ 2)
      = 1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) * Real.exp (-1200 * (t / x) ^ 2) := by
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  have hE : 0 ≤ Real.exp (-1200 * (t / x) ^ 2) := (Real.exp_pos _).le
  calc |deriv Task580.starWeight (t / x)| / x
      ≤ (1.3e10 * ((t / x) + (t / x) ^ 3) * Real.exp (-1200 * (t / x) ^ 2)) / x := by
        rw [div_le_div_iff_of_pos_right hx]; exact hd
    _ = 1.3e10 * (t * (x ^ 2 + t ^ 2)) * (x ^ 4)⁻¹ * Real.exp (-1200 * (t / x) ^ 2) := hmid
    _ ≤ 1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹ * Real.exp (-1200 * (t / x) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hE
        have hcore := lin_le_core (x := x) ht0.le
        have hx4 : (0:ℝ) < (x ^ 4)⁻¹ := by positivity
        nlinarith [hcore, hx4, mul_nonneg (by positivity : (0:ℝ) ≤ x ^ 2 + 1)
          (by positivity : (0:ℝ) ≤ t ^ 5 + 1)]
    _ = 1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) * Real.exp (-1200 * (t / x) ^ 2) := hright

/-- The first moment of the scaled derivative of eta star is integrable. -/
private theorem integrableOn_mul_deriv (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => t * deriv Task580.starWeight (t / x) / x) (Set.Ioi 0) := by
  have hD := integrableOn_dominated x hx
  have hm' : Measurable (fun t : ℝ => t * deriv Task580.starWeight (t / x) / x) :=
    Measurable.div (Measurable.mul measurable_id
      ((measurable_deriv Task580.starWeight).comp (measurable_id.div_const x)))
      measurable_const
  refine Integrable.mono' hD hm'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  have hd := starWeight_deriv_abs_le (t / x)
  rw [abs_of_pos (div_pos ht0 hx)] at hd
  have hexp : -(1200 / x ^ 2 * t ^ 2) = -1200 * (t / x) ^ 2 := by
    rw [div_pow]; ring
  rw [hexp, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ht0, abs_of_pos hx]
  have hd' : |deriv Task580.starWeight (t / x)| / x ≤
      1.3e10 * ((t / x) + (t / x) ^ 3) * Real.exp (-1200 * (t / x) ^ 2) / x := by
    rw [div_le_div_iff_of_pos_right hx]; exact hd
  have hmid : t * (1.3e10 * ((t / x) + (t / x) ^ 3) * Real.exp (-1200 * (t / x) ^ 2)) / x
      = 1.3e10 * (t ^ 2 * (x ^ 2 + t ^ 2)) * (x ^ 4)⁻¹ * Real.exp (-1200 * (t / x) ^ 2) := by
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  have hright : (1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹) *
        Real.exp (-1200 * (t / x) ^ 2)
      = 1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) * Real.exp (-1200 * (t / x) ^ 2) := by
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
  have hE : 0 ≤ Real.exp (-1200 * (t / x) ^ 2) := (Real.exp_pos _).le
  calc t * |deriv Task580.starWeight (t / x)| / x
      ≤ t * (1.3e10 * ((t / x) + (t / x) ^ 3) *
          Real.exp (-1200 * (t / x) ^ 2)) / x := by
        rw [div_le_div_iff_of_pos_right hx]
        exact mul_le_mul_of_nonneg_left hd ht0.le
    _ = 1.3e10 * (t ^ 2 * (x ^ 2 + t ^ 2)) * (x ^ 4)⁻¹ * Real.exp (-1200 * (t / x) ^ 2) := hmid
    _ ≤ 1e11 * ((x ^ 2 + 1) * (t ^ 5 + 1)) * (x ^ 4)⁻¹ * Real.exp (-1200 * (t / x) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ hE
        have hcore := sq_le_core (x := x) ht0.le
        have hx4 : (0:ℝ) < (x ^ 4)⁻¹ := by positivity
        nlinarith [hcore, hx4, mul_nonneg (by positivity : (0:ℝ) ≤ x ^ 2 + 1)
          (by positivity : (0:ℝ) ≤ t ^ 5 + 1)]
    _ = 1e11 * (1 / x ^ 2 + 1 / x ^ 4) * (t ^ 5 + 1) * Real.exp (-1200 * (t / x) ^ 2) := hright

/-- Boundary term of the Abel summation at infinity. -/
private theorem boundary_tendsto (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => Task580.starWeight (n / x) *
      ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ)) atTop (𝓝 0) := by
  set K : ℝ := 64 * Real.log 2 ^ 2 * 49 ^ 2
  have hK : 0 ≤ K := by positivity
  have hu : Tendsto (fun n : ℕ => (n : ℝ) / x) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hx
  have hlim : Tendsto (fun n : ℕ => K * (x + 1) ^ 2 * (((n : ℝ) / x) ^ 4 *
      Real.exp (-((n : ℝ) / x)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hu).const_mul
      (K * (x + 1) ^ 2)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hu.eventually (eventually_ge_atTop 1)] with n hn
  set u : ℝ := (n : ℝ) / x with hudef
  have hnx : (n : ℝ) = x * u := by rw [hudef]; field_simp
  have hP0 : 0 ≤ ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ) :=
    Finset.sum_nonneg (fun k _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hP : ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ) ≤
      ((n : ℝ) + 1) * n := by
    have := psiSum_le (n : ℝ) (Nat.cast_nonneg n)
    rwa [Nat.floor_natCast, Nat.range_succ_eq_Icc_zero] at this
  have hW := starWeight_abs_le_exp hn
  have hE : 0 ≤ Real.exp (-u) := (Real.exp_pos _).le
  have hpoly : ((n : ℝ) + 1) * n ≤ (x + 1) ^ 2 * u ^ 2 := by
    rw [hnx]
    have h1 : x * u + 1 ≤ (x + 1) * u := by nlinarith
    have h2 : x * u ≤ (x + 1) * u := by nlinarith
    have h3 : 0 ≤ x * u := by nlinarith
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
  calc |Task580.starWeight u| * ∑ k ∈ Finset.Icc 0 n, (ArithmeticFunction.vonMangoldt k : ℝ)
      ≤ (K * (u ^ 2 * Real.exp (-u))) * ((x + 1) ^ 2 * u ^ 2) :=
        mul_le_mul hW (hP.trans hpoly) hP0 (by positivity)
    _ = K * (x + 1) ^ 2 * (u ^ 4 * Real.exp (-u)) := by ring

/-- The mass identity: x times the eta star mass is minus the first moment of the
derivative of the scaled weight. -/
private theorem mass_identity (x : ℝ) (hx : 0 < x) :
    x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t) =
      -∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x := by
  have hbase : IntegrableOn (fun s : ℝ => s * deriv Task580.starWeight s) (Set.Ioi 0) := by
    have hD : IntegrableOn (fun s : ℝ => 1.3e10 * (s ^ 2 + s ^ 4) *
        Real.exp (-(1200 * s ^ 2))) (Set.Ioi 0) := by
      have hb : (0:ℝ) < 1200 := by norm_num
      have h : IntegrableOn (fun s : ℝ => 1.3e10 * (s ^ 2 * Real.exp (-(1200 * s ^ 2)) +
          s ^ 4 * Real.exp (-(1200 * s ^ 2)))) (Set.Ioi 0) :=
        ((integrableOn_pow_mul_exp_neg_sq 2 hb).add
          (integrableOn_pow_mul_exp_neg_sq 4 hb)).const_mul 1.3e10
      refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
      simp only [Pi.add_apply]
      ring
    have hm : Measurable (fun s : ℝ => s * deriv Task580.starWeight s) :=
      Measurable.mul measurable_id (measurable_deriv Task580.starWeight)
    refine Integrable.mono' hD hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    have hd := starWeight_deriv_abs_le s
    rw [abs_of_pos hs0] at hd
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs0]
    calc s * |deriv Task580.starWeight s|
        ≤ s * (1.3e10 * (s + s ^ 3) * Real.exp (-1200 * s ^ 2)) :=
          mul_le_mul_of_nonneg_left hd hs0.le
      _ = 1.3e10 * (s ^ 2 + s ^ 4) * Real.exp (-(1200 * s ^ 2)) := by
          rw [neg_mul]
          ring
  have h1 : (∫ s in Set.Ioi (0 : ℝ), s * deriv Task580.starWeight s) =
      -∫ s in Set.Ioi (0 : ℝ), Task580.starWeight s := by
    have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0)
      (u := fun s : ℝ => s) (u' := fun _ => 1) (v := Task580.starWeight)
      (v' := deriv Task580.starWeight)
      (fun s _ => hasDerivAt_id s)
      (fun s hs => (starWeight_differentiableAt_nonneg s (le_of_lt hs)).hasDerivAt)
      (by
        show IntegrableOn (fun s : ℝ => s * deriv Task580.starWeight s) (Set.Ioi 0)
        exact hbase)
      (by
        refine IntegrableOn.congr_fun starWeight_integrableOn (fun s _ => ?_) measurableSet_Ioi
        simp only [Pi.mul_apply, Pi.one_apply, one_mul])
      starWeight_mul_tendsto_zero starWeight_mul_tendsto_top
    simpa using h
  have h2 := integral_comp_mul_left_Ioi (fun s => s * deriv Task580.starWeight s) 0
    (inv_pos.mpr hx)
  simp only [mul_zero, smul_eq_mul, inv_inv] at h2
  have heq : (∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x) =
      ∫ t in Set.Ioi (0 : ℝ), x⁻¹ * t * deriv Task580.starWeight (x⁻¹ * t) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only
    rw [show x⁻¹ * t = t / x by ring]
    ring
  rw [heq, h2, h1]
  ring

/-- The eta star von Mangoldt series evaluated by Abel summation. -/
private theorem abel_series_identity (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) =
      -∫ t in Set.Ioi (0 : ℝ),
        (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          (deriv Task580.starWeight (t / x) / x) := by
  set f : ℝ → ℝ := fun t => Task580.starWeight (t / x) with hf
  set c : ℕ → ℝ := fun n => (ArithmeticFunction.vonMangoldt n : ℝ) with hc
  have hhd : ∀ t, 0 ≤ t → HasDerivAt f (deriv Task580.starWeight (t / x) * (1 / x)) t := by
    intro t ht
    have hW := (starWeight_differentiableAt_nonneg (t / x) (div_nonneg ht hx.le)).hasDerivAt
    exact HasDerivAt.comp (h₂ := Task580.starWeight) (h := fun t => t / x) t hW
      ((hasDerivAt_id t).div_const x)
  have hderiv : ∀ t, 0 ≤ t → deriv f t = deriv Task580.starWeight (t / x) / x := by
    intro t ht
    rw [(hhd t ht).deriv]; ring
  have hdiff : ∀ t ∈ Set.Ici (0 : ℝ), DifferentiableAt ℝ f t :=
    fun t ht => (hhd t ht).differentiableAt
  have hfint : IntegrableOn (deriv f) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine IntegrableOn.congr_fun (integrableOn_deriv_scaled x hx)
      (fun t ht => ?_) measurableSet_Ioi
    rw [hderiv t (le_of_lt ht)]
  have hP := integrableOn_psi_mul_deriv x hx
  have heqon : ∀ t ∈ Set.Ioi (0 : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k =
      (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          (deriv Task580.starWeight (t / x) / x) := by
    intro t ht
    rw [hderiv t (le_of_lt ht), ← Nat.range_succ_eq_Icc_zero]
    simp only [hc]; ring
  have hdom : (fun t => deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =O[atTop]
      (fun t => (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) *
          (deriv Task580.starWeight (t / x) / x)) := by
    refine EventuallyEq.isBigO ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact heqon t ht
  have hgi : IntegrableAtFilter (fun t => (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℝ)) * (deriv Task580.starWeight (t / x) / x))
      atTop :=
    ⟨Set.Ioi 0, Ioi_mem_atTop 0, hP⟩
  have hT := tendsto_sum_mul_atTop_nhds_one_sub_integral (c := c) (f := f) hdiff
    hfint.locallyIntegrableOn (boundary_tendsto x hx) hdom hgi
  have hI : (∫ t in Set.Ioi 0, deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      ∫ t in Set.Ioi (0 : ℝ), (∑ n ∈ Finset.range (⌊t⌋₊ + 1),
        (ArithmeticFunction.vonMangoldt n : ℝ)) * (deriv Task580.starWeight (t / x) / x) :=
    setIntegral_congr_fun measurableSet_Ioi heqon
  rw [hI, zero_sub] at hT
  have hsum : Summable fun n : ℕ =>
      (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x) := by
    refine Summable.of_norm ?_
    refine (LeanLab.Ternary.Task420.etaStar_coefficients_summable hx).congr (fun n => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_real]
    rfl
  have hS := hsum.hasSum.tendsto_sum_nat
  have hS' : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, f k * c k) atTop
      (𝓝 (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x))) := by
    have := hS.comp (tendsto_add_atTop_nat 1)
    refine this.congr (fun n => ?_)
    simp only [Function.comp, ← Nat.range_succ_eq_Icc_zero, hf, hc]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  exact tendsto_nhds_unique hS' hT

/-- LEAF: Abel summation for the smooth weight, MEDIUM for Open Math OS. The sum of
Lambda of n times eta star of n over x minus x times its integral equals minus the
integral of psi of t minus t against the derivative, so any integrable pointwise bound
on psi of t minus t bounds it. Partial summation step replacing Helfgott 1312.7748v2 eq 7.16. -/
theorem abel_star_bound (x : ℝ) (hx : 0 < x) (B : ℝ → ℝ)
    (hB : ∀ t, 0 ≤ t →
      |(∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - t| ≤ B t)
    (hint : IntegrableOn (fun t => B t * |deriv Task580.starWeight (t / x)| / x)
      (Set.Ioi 0)) :
    |(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) -
      x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t)| ≤
      ∫ t in Set.Ioi (0 : ℝ), B t * |deriv Task580.starWeight (t / x)| / x := by
  have hψ : ∀ t : ℝ, Chebyshev.psi t =
      ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ) := by
    intro t
    rw [Chebyshev.psi_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]
  have hψsum : Measurable (fun t : ℝ =>
      ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) :=
    (measurable_from_top (f := fun k : ℕ =>
      ∑ n ∈ Finset.range (k + 1), (ArithmeticFunction.vonMangoldt n : ℝ))).comp
      Nat.measurable_floor
  have hpsi_meas : Measurable (fun t : ℝ => Chebyshev.psi t - t) := by
    have h2 : Measurable (fun t : ℝ => Chebyshev.psi t) := by
      have heq : (fun t : ℝ => Chebyshev.psi t) = (fun t : ℝ =>
          ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) :=
        funext hψ
      rw [heq]
      exact hψsum
    exact Measurable.sub h2 measurable_id
  have hS' : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) =
      -∫ t in Set.Ioi (0 : ℝ),
        Chebyshev.psi t * (deriv Task580.starWeight (t / x) / x) := by
    rw [abel_series_identity x hx]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [hψ]
  have hpsiInt : IntegrableOn (fun t : ℝ =>
      Chebyshev.psi t * (deriv Task580.starWeight (t / x) / x)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (integrableOn_psi_mul_deriv x hx) (fun t _ => ?_) measurableSet_Ioi
    simp only [hψ]
  have hlin : (∫ t in Set.Ioi (0 : ℝ), Chebyshev.psi t * (deriv Task580.starWeight (t / x) / x)) -
      (∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x) =
      ∫ t in Set.Ioi (0 : ℝ),
        (Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x) := by
    rw [← integral_sub hpsiInt (integrableOn_mul_deriv x hx)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    ring
  have hkey : (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) -
      x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t) =
      -∫ t in Set.Ioi (0 : ℝ),
        (Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x) := by
    rw [hS', mass_identity x hx]
    rw [show -(∫ t in Set.Ioi (0 : ℝ), Chebyshev.psi t *
          (deriv Task580.starWeight (t / x) / x)) -
        -(∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x) =
        -((∫ t in Set.Ioi (0 : ℝ), Chebyshev.psi t * (deriv Task580.starWeight (t / x) / x)) -
          (∫ t in Set.Ioi (0 : ℝ), t * deriv Task580.starWeight (t / x) / x)) from by ring]
    rw [hlin]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      |(Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x)| ≤
        B t * |deriv Task580.starWeight (t / x)| / x := by
    intro t ht
    have ht0 : 0 < t := ht
    have hBt := hB t ht0.le
    rw [show Chebyshev.psi t = ∑ n ∈ Finset.range (⌊t⌋₊ + 1),
      (ArithmeticFunction.vonMangoldt n : ℝ) from hψ t]
    rw [abs_mul, abs_div, abs_of_pos hx, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right hBt (by positivity)
  have hFint : IntegrableOn (fun t : ℝ =>
      (Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x)) (Set.Ioi 0) := by
    refine Integrable.mono' hint ?_ ?_
    · have hmeas : Measurable (fun t : ℝ => (Chebyshev.psi t - t) *
          (deriv Task580.starWeight (t / x) / x)) :=
        Measurable.mul hpsi_meas
          (Measurable.div ((measurable_deriv Task580.starWeight).comp
            (measurable_id.div_const x)) measurable_const)
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simpa only [Real.norm_eq_abs] using hpt t ht
  rw [hkey, abs_neg]
  refine (norm_integral_le_integral_norm (fun t : ℝ =>
    (Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x))).trans ?_
  rw [show (∫ t in Set.Ioi (0 : ℝ),
      ‖(Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x)‖) =
      ∫ t in Set.Ioi (0 : ℝ),
        |(Chebyshev.psi t - t) * (deriv Task580.starWeight (t / x) / x)| from
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => Real.norm_eq_abs _)]
  exact setIntegral_mono_on hFint.abs hint measurableSet_Ioi hpt


/-- LEAF: numerics of the Abel integral, MEDIUM for Open Math OS. With the BKLNW
piecewise bound the integral against the eta star derivative is integrable and at most
1.9075e-8 x over kappa for x ≥ 4.9e26; a Python trapezoid run gives 4.57e-11 x against
3.89e-10 x at the threshold. Target Helfgott 1312.7748v2 eq 7.16. -/
theorem abel_numerics (x : ℝ) (hx : 4.9e26 ≤ x) :
    IntegrableOn (fun t => (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0 : ℝ), (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) ≤
      1.9075e-8 * x / LeanLab.Helfgott2013.κ := by
  sorry

/-- star_mass_error from the leaves, the verbatim sealed statement of
Decomp580b.star_mass_error. Helfgott 1312.7748v2 page 59 eq 7.16.
CONDITIONAL ON psi_explicit_bklnw, abel_star_bound, abel_numerics; psi_small_range PROVED pass 4. -/
theorem star_mass_error_of_leaves (x : ℝ) (hx : 4.9e26 ≤ x) :
    |(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * Task580.starWeight (n / x)) -
      x * (∫ t in Set.Ioi (0 : ℝ), Task580.starWeight t)| ≤
      1.9075e-8 * x / LeanLab.Helfgott2013.κ := by
  obtain ⟨hint, hle⟩ := abel_numerics x hx
  refine (abel_star_bound x (by linarith) _ ?_ hint).trans hle
  intro t ht
  by_cases h100 : t ≤ 100
  · rw [if_pos h100]; exact psi_small_range t ht h100
  · rw [if_neg h100]; exact psi_explicit_bklnw t (lt_of_not_ge h100)

end LeanLab.Ternary.Feed1122Decomp580b
