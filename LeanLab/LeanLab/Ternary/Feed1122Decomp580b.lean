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
import LeanLab.Ternary.SPLIT_psi_explicit_bklnw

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
  have hsum : (∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ))
      = Chebyshev.psi t := by
    rw [Chebyshev.psi_eq_sum_Icc, ← Nat.range_succ_eq_Icc_zero]
  rw [hsum]
  -- Case split on the three regimes of the explicit BKLNW bound
  -- (arXiv 2002.11068v2, (A.26), Corollary 15.1, Table 8).
  by_cases h₂ : t ≤ (1e19 : ℝ)
  · rw [if_pos h₂]
    exact LeanLab.Ternary.SplitPsiExplicitBklnw.psi_bklnw_small t ht h₂
  · rw [if_neg h₂]
    by_cases h₃ : t ≤ Real.exp 50
    · rw [if_pos h₃]
      exact LeanLab.Ternary.SplitPsiExplicitBklnw.psi_bklnw_mid t (lt_of_not_ge h₂) h₃
    · rw [if_neg h₃]
      exact LeanLab.Ternary.SplitPsiExplicitBklnw.psi_bklnw_large t (lt_of_not_ge h₃)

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


/-! ### Closed form of the eta star derivative at positive arguments -/
private theorem etaTwo_abs_le_aux (t : ℝ) :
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

/-- The Gaussian smoothing profile is differentiable. -/
private theorem differentiable_phi_aux :
    Differentiable ℝ LeanLab.Helfgott2013.GaussianL2.phi := by
  unfold LeanLab.Helfgott2013.GaussianL2.phi
  fun_prop

/-- The derivative of the Gaussian weight `t^2 e^{-t^2/2}`. -/
private theorem deriv_phi_eq_aux (u : ℝ) : deriv LeanLab.Helfgott2013.GaussianL2.phi u =
    (2*u - u^3) * Real.exp (-(u^2)/2) := by
  have hsq : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by
    simpa using hasDerivAt_pow 2 u
  have harg : HasDerivAt (fun x : ℝ => -(x^2)/2) (-(2*u)/2) u := by
    have h := hsq.neg.div_const 2
    simpa using h
  have hE : HasDerivAt (fun x : ℝ => Real.exp (-(x^2)/2)) (Real.exp (-(u^2)/2) * (-(2*u)/2)) u :=
    harg.exp
  have hprod : HasDerivAt (fun x : ℝ => x^2 * Real.exp (-(x^2)/2))
      (2*u * Real.exp (-(u^2)/2) + u^2 * (Real.exp (-(u^2)/2) * (-(2*u)/2))) u :=
    hsq.mul hE
  have hval : 2*u * Real.exp (-(u^2)/2) + u^2 * (Real.exp (-(u^2)/2) * (-(2*u)/2))
      = (2*u - u^3) * Real.exp (-(u^2)/2) := by ring
  rw [hval] at hprod
  exact hprod.deriv

/-- Antiderivative of the right half integrand on `[1/2, 1]`. -/
private theorem hasDerivAt_etaStar_right {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t)))
      ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) t := by
  have hU : HasDerivAt (fun t : ℝ => (49*s) * t⁻¹) ((49*s) * (-(t^2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').const_mul (49*s)
  have hS := hU.mul hU
  have harg := hS.neg.div_const 2
  have hE := harg.exp
  have hB := hS.mul (Real.hasDerivAt_log ht.ne')
  have hInn := (hasDerivAt_const (x := t) (1:ℝ)).sub hB
  have hprod := hE.mul hInn
  have hfin := hprod.const_mul (-(4/s))
  have hexpE : Real.exp ((-((fun t : ℝ => (49*s) * t⁻¹) * fun t : ℝ => (49*s) * t⁻¹)) t / 2)
      = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
    congr 1
  rw [hexpE] at hfin
  convert hfin using 1
  all_goals (try funext x)
  all_goals (simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply,
    div_eq_mul_inv, mul_comm (4:ℝ)])
  all_goals (try field_simp)
  all_goals (simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, pow_two])
  all_goals (try ring)

/-- Antiderivative of the left half integrand on `[1/4, 1/2]`. -/
private theorem hasDerivAt_etaStar_left {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1)))
      ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) t := by
  have hU : HasDerivAt (fun t : ℝ => (49*s) * t⁻¹) ((49*s) * (-(t^2)⁻¹)) t :=
    (hasDerivAt_inv ht.ne').const_mul (49*s)
  have hS := hU.mul hU
  have harg := hS.neg.div_const 2
  have hE := harg.exp
  have h4t : HasDerivAt (fun t : ℝ => (4:ℝ) * t) 4 t := by
    simpa using (hasDerivAt_id t).const_mul (4:ℝ)
  have hlog4 : HasDerivAt (Real.log ∘ fun t : ℝ => (4:ℝ) * t) ((4*t)⁻¹ * 4) t :=
    (Real.hasDerivAt_log (x := 4*t) (by positivity)).comp t h4t
  have hB := hS.mul hlog4
  have hInn := hB.sub (hasDerivAt_const (x := t) (1:ℝ))
  have hprod := hE.mul hInn
  have hfin := hprod.const_mul (-(4/s))
  have hexpE : Real.exp ((-((fun t : ℝ => (49*s) * t⁻¹) * fun t : ℝ => (49*s) * t⁻¹)) t / 2)
      = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
    congr 1
  rw [hexpE] at hfin
  convert hfin using 1
  all_goals (try funext x)
  all_goals (simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Function.comp_apply,
    div_eq_mul_inv, mul_comm (4:ℝ)])
  all_goals (try field_simp)
  all_goals (simp only [Pi.pow_apply, Pi.neg_apply, Pi.mul_apply, pow_two])
  all_goals (try ring)

/-- Continuity of the shared eta star kernel on a positive interval. -/
private theorem continuousOn_etaStar_kernel {s : ℝ} {a b : ℝ} (hab : a ≤ b) (ha : 0 < a) :
    ContinuousOn (fun t : ℝ =>
      ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t))) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hab]
  have hne : ∀ t ∈ Set.Icc a b, t ≠ 0 := by
    intro t ht
    exact (lt_of_lt_of_le ha ht.1).ne'
  have hu : ContinuousOn (fun t : ℝ => (49*s)/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id hne
  have hu2 : ContinuousOn (fun t : ℝ => ((49*s)/t)*((49*s)/t)) (Set.Icc a b) := hu.mul hu
  have hu3 : ContinuousOn (fun t : ℝ => ((49*s)/t)*((49*s)/t)*((49*s)/t)) (Set.Icc a b) :=
    hu2.mul hu
  have hexp : ContinuousOn (fun t : ℝ => Real.exp (-(((49*s)/t)*((49*s)/t))/2)) (Set.Icc a b) := by
    refine Real.continuous_exp.comp_continuousOn ?_
    exact (hu2.neg).div_const 2
  have h49 : ContinuousOn (fun t : ℝ => (49:ℝ)/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id hne
  exact (((continuousOn_const (c := (2:ℝ))).mul hu).sub hu3).mul hexp |>.mul h49

/-- Continuity of the right half integrand on `[1/2, 1]`. -/
private theorem continuousOn_etaStar_right {s : ℝ} :
    ContinuousOn (fun t : ℝ =>
      ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t))) / t) (Set.uIcc (1/2:ℝ) 1) := by
  rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  have hne : ∀ t ∈ Set.Icc (1/2:ℝ) 1, t ≠ 0 := by
    intro t ht
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ht.1).ne'
  have hlog : ContinuousOn (fun t : ℝ => -4 * Real.log t) (Set.Icc (1/2:ℝ) 1) := by
    refine continuousOn_const.mul ?_
    refine Real.continuousOn_log.mono ?_
    intro t ht
    exact hne t ht
  have hk := continuousOn_etaStar_kernel (s := s) (a := (1/2:ℝ)) (b := 1)
    (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hk
  exact (hlog.mul hk).div continuousOn_id hne

/-- Continuity of the left half integrand on `[1/4, 1/2]`. -/
private theorem continuousOn_etaStar_left {s : ℝ} :
    ContinuousOn (fun t : ℝ =>
      ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t))) / t) (Set.uIcc (1/4:ℝ) (1/2)) := by
  rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)]
  have hne : ∀ t ∈ Set.Icc (1/4:ℝ) (1/2), t ≠ 0 := by
    intro t ht
    exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) ht.1).ne'
  have hlog : ContinuousOn (fun t : ℝ => 4 * Real.log (4*t)) (Set.Icc (1/4:ℝ) (1/2)) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.log (4*t)) (Set.Icc (1/4:ℝ) (1/2)) := by
      refine Real.continuousOn_log.comp (continuousOn_const.mul continuousOn_id) ?_
      intro t ht
      have ht0 : (0:ℝ) < t := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) ht.1
      exact (by positivity : (0:ℝ) < 4*t).ne'
    exact continuousOn_const.mul h1
  have hk := continuousOn_etaStar_kernel (s := s) (a := (1/4:ℝ)) (b := (1/2:ℝ))
    (by norm_num) (by norm_num)
  rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at hk
  exact (hlog.mul hk).div continuousOn_id hne

/-- The derivative value of the right half antiderivative. -/
private theorem deriv_etaStar_right_val {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t))) t =
      ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) :=
  (hasDerivAt_etaStar_right (s := s) (t := t) hs ht).deriv

/-- The derivative value of the left half antiderivative. -/
private theorem deriv_etaStar_left_val {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    deriv (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1))) t =
      ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
        Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) :=
  (hasDerivAt_etaStar_left (s := s) (t := t) hs ht).deriv

/-- The exact derivative of the eta star weight at positive arguments, from the Mellin
convolution formula: `deriv etaStar s = 4/s * (2 e^{-2A^2} - e^{-A^2/2} - e^{-8A^2})` with
`A = 49 s`. This turns the derivative leaf below into a one variable inequality. -/
private theorem starWeight_deriv_of_pos {s : ℝ} (hs : 0 < s) :
    deriv Task580.starWeight s =
      4 / s * (2 * Real.exp (-(2 * ((49*s)*(49*s)))) - Real.exp (-(((49*s)*(49*s)))/2)
        - Real.exp (-(8 * ((49*s)*(49*s))))) := by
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
  -- eta star as a parameter integral on the support of eta two
  have hstar : ∀ x : ℝ, 0 ≤ x → Task580.starWeight x = ∫ t in (1 / 4 : ℝ)..1, W x t := by
    intro x hx
    rw [show Task580.starWeight x = LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * x) from rfl,
      Task420.etaStar_eq_mellin (mul_nonneg (by norm_num) hx)]
    simp only [LeanLab.Helfgott2013.MellinL2.mellin, hW]
  -- a uniform bound for the derivative of phi on the range of `49 * s / t`
  set M : ℝ := 392 * s with hM
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hderiv_cont.continuousOn.abs).bddAbove
  have hCbound : ∀ z ∈ Set.Icc (0 : ℝ) M,
      |deriv LeanLab.Helfgott2013.GaussianL2.phi z| ≤ C := by
    intro z hz
    exact hC ⟨z, hz, rfl⟩
  have hCnn : 0 ≤ C := (abs_nonneg _).trans (hCbound 0 ⟨le_rfl, by rw [hM]; linarith⟩)
  have hnbhd : Set.Ioo (0 : ℝ) (2 * s) ∈ 𝓝 s :=
    isOpen_Ioo.mem_nhds ⟨hs, by linarith⟩
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (a := (1 / 4 : ℝ)) (b := 1) (μ := volume) (F := W) (F' := W') (x₀ := s)
    (s := Set.Ioo (0 : ℝ) (2 * s)) (bound := fun t : ℝ => 4 * Real.log 2 * C * 49 / t ^ 2)
    hnbhd
    (Eventually.of_forall fun x => by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hW]
      exact (heta_meas.mul (hphi_meas.comp (measurable_const.div measurable_id))).div
        measurable_id)
    (by
      have hI : ContinuousOn (W s) (Set.Icc (1 / 4 : ℝ) 1) := by
        have hne : ∀ t ∈ Set.Icc (1 / 4 : ℝ) 1, t ≠ 0 := by
          intro t ht
          have ht0 : (0 : ℝ) < t := by linarith [ht.1]
          exact ht0.ne'
        have hq : ContinuousOn (fun t : ℝ => 49 * s / t) (Set.Icc (1 / 4 : ℝ) 1) :=
          (continuousOn_const (c := 49 * s)).div continuousOn_id hne
        have hPhi : ContinuousOn (fun t : ℝ => LeanLab.Helfgott2013.GaussianL2.phi (49 * s / t))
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
      have hE : |LeanLab.Helfgott2013.EtaTwo.etaTwo t| ≤ 4 * Real.log 2 := etaTwo_abs_le_aux t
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
        (differentiable_phi_aux (49 * x / t)).hasDerivAt
      have hcomp := hphi.comp x hinner
      have hfin := (hcomp.const_mul (LeanLab.Helfgott2013.EtaTwo.etaTwo t)).div_const t
      simpa only [hW, hW', Function.comp_apply] using hfin)
  obtain ⟨-, hderiv⟩ := hmain
  have hstar' : Task580.starWeight =ᶠ[𝓝 s] (fun x : ℝ => ∫ t in (1 / 4 : ℝ)..1, W x t) := by
    filter_upwards [Ioi_mem_nhds hs] with x hx
    exact hstar x hx.le
  have h2 : HasDerivAt Task580.starWeight (∫ t in (1 / 4 : ℝ)..1, W' s t) s :=
    hderiv.congr_of_eventuallyEq hstar'
  rw [h2.deriv]
  set IL : ℝ → ℝ := fun t => ((4 * Real.log (4*t)) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
    Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) with hIL
  set IR : ℝ → ℝ := fun t => ((-4 * Real.log t) * ((2*((49*s)/t) - ((49*s)/t)*((49*s)/t)*((49*s)/t)) *
    Real.exp (-(((49*s)/t)*((49*s)/t))/2) * (49/t)) / t) with hIR
  set GLf : ℝ → ℝ := fun t => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
    (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t)) with hGLf
  set GRf : ℝ → ℝ := fun t => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
    ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1)) with hGRf
  have hptL : ∀ t ∈ Set.uIcc (1/4:ℝ) (1/2), W' s t = IL t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsup := LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support (t := t)
      (Set.mem_Icc.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [if_pos ht.2] at hsup
    have hlog4 : 4 * (Real.log t + 2 * Real.log 2) = 4 * Real.log (4*t) := by
      have h1 : Real.log (4*t) = Real.log t + 2 * Real.log 2 := by
        rw [show (4:ℝ) = 2^2 by norm_num, Real.log_mul (by norm_num) ht0.ne', Real.log_pow]
        push_cast
        ring
      rw [h1]
    have hcube : ((49*s)/t)^3 = ((49*s)/t)*((49*s)/t)*((49*s)/t) := by ring
    have hexp : Real.exp (-(((49*s)/t)^2)/2) = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
      congr 1
      ring
    simp only [hW', hIL, hsup, hlog4, deriv_phi_eq_aux, hcube, hexp]
  have hptR : ∀ t ∈ Set.uIcc (1/2:ℝ) 1, W' s t = IR t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hsup := LeanLab.Helfgott2013.EtaTwo.etaTwo_on_support (t := t)
      (Set.mem_Icc.mpr ⟨by linarith [ht.1], ht.2⟩)
    have heta : LeanLab.Helfgott2013.EtaTwo.etaTwo t = -4 * Real.log t := by
      by_cases h : t ≤ 1/2
      · have h12 : t = 1/2 := le_antisymm h ht.1
        subst h12
        rw [if_pos le_rfl] at hsup
        rw [hsup, show Real.log ((1:ℝ)/2) = -Real.log 2 by
          rw [show ((1:ℝ)/2) = 2⁻¹ by norm_num, Real.log_inv]]
        ring
      · rwa [if_neg h] at hsup
    have hcube : ((49*s)/t)^3 = ((49*s)/t)*((49*s)/t)*((49*s)/t) := by ring
    have hexp : Real.exp (-(((49*s)/t)^2)/2) = Real.exp (-(((49*s)/t)*((49*s)/t))/2) := by
      congr 1
      ring
    simp only [hW', hIR, heta, deriv_phi_eq_aux, hcube, hexp]
  have hILc : ContinuousOn IL (Set.uIcc (1/4:ℝ) (1/2)) := by
    rw [hIL]
    exact continuousOn_etaStar_left (s := s)
  have hIRc : ContinuousOn IR (Set.uIcc (1/2:ℝ) 1) := by
    rw [hIR]
    exact continuousOn_etaStar_right (s := s)
  have hILi : IntervalIntegrable (W' s) volume (1/4) (1/2) :=
    IntervalIntegrable.congr (f := IL) (g := W' s)
      (fun t ht => (hptL t (Set.uIoc_subset_uIcc ht)).symm) hILc.intervalIntegrable
  have hIRi : IntervalIntegrable (W' s) volume (1/2) 1 :=
    IntervalIntegrable.congr (f := IR) (g := W' s)
      (fun t ht => (hptR t (Set.uIoc_subset_uIcc ht)).symm) hIRc.intervalIntegrable
  have hsplit : (∫ t in (1/4:ℝ)..1, W' s t) =
      (∫ t in (1/4:ℝ)..(1/2), W' s t) + (∫ t in (1/2:ℝ)..1, W' s t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hILi hIRi]
  rw [hsplit]
  have hLval : (∫ t in (1/4:ℝ)..(1/2), W' s t) = GRf (1/2) - GRf (1/4) := by
    rw [intervalIntegral.integral_congr hptL, hIL]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := GRf) ?_ hILc.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/4:ℝ) ≤ 1/2)] at ht
    have hd : DifferentiableAt ℝ (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        ((((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log (4*t) - 1))) t := by
      have htne : t ≠ 0 := (by linarith [ht.1] : (0:ℝ) < t).ne'
      have htne4 : (4:ℝ) * t ≠ 0 := by positivity
      fun_prop (disch := first | exact htne | exact htne4)
    have hv := deriv_etaStar_left_val (s := s) (t := t) hs (by linarith [ht.1])
    rw [hGRf, ← hv]
    exact hd.hasDerivAt
  have hRval : (∫ t in (1/2:ℝ)..1, W' s t) = GLf 1 - GLf (1/2) := by
    rw [intervalIntegral.integral_congr hptR, hIR]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := GLf) ?_ hIRc.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht
    have hd : DifferentiableAt ℝ (fun t : ℝ => -(4/s) * (Real.exp (-(((49*s)*t⁻¹)*((49*s)*t⁻¹))/2) *
        (1 - (((49*s)*t⁻¹)*((49*s)*t⁻¹)) * Real.log t))) t := by
      have htne : t ≠ 0 := (by linarith [ht.1] : (0:ℝ) < t).ne'
      have htne4 : (4:ℝ) * t ≠ 0 := by positivity
      fun_prop (disch := first | exact htne | exact htne4)
    have hv := deriv_etaStar_right_val (s := s) (t := t) hs (by linarith [ht.1])
    rw [hGLf, ← hv]
    exact hd.hasDerivAt
  rw [hLval, hRval]
  simp only [hGLf, hGRf]
  have e1 : Real.exp (-(49 * s * (1 / 2)⁻¹ * (49 * s * (1 / 2)⁻¹)) / 2)
      = Real.exp (-(2 * ((49*s)*(49*s)))) := by
    congr 1
    ring_nf
  have e2 : Real.exp (-(49 * s * 1⁻¹ * (49 * s * 1⁻¹)) / 2)
      = Real.exp (-(((49*s)*(49*s)))/2) := by
    congr 1
    ring_nf
  have e3 : Real.exp (-(49 * s * (1 / 4)⁻¹ * (49 * s * (1 / 4)⁻¹)) / 2)
      = Real.exp (-(8 * ((49*s)*(49*s)))) := by
    congr 1
    ring_nf
  have l1 : Real.log (4 * ((1:ℝ) / 2)) = Real.log 2 := by norm_num
  have l2 : Real.log (4 * ((1:ℝ) / 4)) = 0 := by
    have : (4:ℝ) * (1/4) = 1 := by norm_num
    rw [this, Real.log_one]
  have l3 : Real.log ((1:ℝ) / 2) = -Real.log 2 := by
    rw [show ((1:ℝ) / 2) = 2⁻¹ by norm_num, Real.log_inv]
  have l4 : Real.log (1:ℝ) = 0 := Real.log_one
  rw [e1, e2, e3, l1, l2, l3, l4]
  norm_num
  field_simp
  ring


/-! ### One-variable bounds for the closed-form profile -/

private theorem one_sub_le_exp_neg (y : ℝ) : 1 - y ≤ Real.exp (-y) := by
  have h := Real.add_one_le_exp (-y)
  linarith

/-- The closed-form profile is `O(A²)` with constant `8.5`. -/
private theorem psi_profile_abs_le_sq {A : ℝ} (hA : 0 ≤ A) :
    |2 * Real.exp (-(2 * A ^ 2)) - Real.exp (-(A ^ 2) / 2) - Real.exp (-(8 * A ^ 2))|
      ≤ 8.5 * A ^ 2 := by
  have hA2 : (0 : ℝ) ≤ A ^ 2 := sq_nonneg A
  have e1 : Real.exp (-(2 * A ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have e2 : 1 - 2 * A ^ 2 ≤ Real.exp (-(2 * A ^ 2)) := by
    have h := Real.add_one_le_exp (-(2 * A ^ 2)); linarith
  have e3 : 1 - A ^ 2 / 2 ≤ Real.exp (-(A ^ 2) / 2) := by
    have h := Real.add_one_le_exp (-(A ^ 2) / 2); linarith
  have e4 : Real.exp (-(A ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have e5 : 1 - 8 * A ^ 2 ≤ Real.exp (-(8 * A ^ 2)) := by
    have h := Real.add_one_le_exp (-(8 * A ^ 2)); linarith
  have e6 : Real.exp (-(8 * A ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  rw [abs_le]
  constructor <;> nlinarith [e1, e2, e3, e4, e5, e6, hA2]

/-- Linear domination of the eta star derivative near the origin. -/
private theorem deriv_starWeight_abs_le_lin {u : ℝ} (hu : 0 < u) :
    |deriv Task580.starWeight u| ≤ 81634 * u := by
  rw [starWeight_deriv_of_pos hu]
  have hsq : ((49 : ℝ) * u) * ((49 : ℝ) * u) = ((49 : ℝ) * u) ^ 2 := by ring
  rw [hsq]
  have hA : (0 : ℝ) ≤ (49 : ℝ) * u := by positivity
  have hprof := psi_profile_abs_le_sq (A := (49 : ℝ) * u) hA
  have h4 : (0 : ℝ) < 4 / u := by positivity
  rw [abs_mul, abs_of_pos h4]
  refine le_trans (mul_le_mul_of_nonneg_left hprof h4.le) ?_
  rw [show (4 / u) * (8.5 * ((49 : ℝ) * u) ^ 2) = 81634 * u from by field_simp <;> ring]

/-- Gaussian domination of the weighted eta star derivative. -/
private theorem mul_deriv_abs_le_gauss {u : ℝ} (hu : 0 < u) :
    |u * deriv Task580.starWeight u| ≤ 16 * Real.exp (-((49 : ℝ) * u) ^ 2 / 2) := by
  rw [starWeight_deriv_of_pos hu]
  have hsq : ((49 : ℝ) * u) * ((49 : ℝ) * u) = ((49 : ℝ) * u) ^ 2 := by ring
  rw [hsq]
  have hA2 : (0 : ℝ) ≤ ((49 : ℝ) * u) ^ 2 := sq_nonneg _
  have hp : (0 : ℝ) < Real.exp (-((49 : ℝ) * u) ^ 2 / 2) := Real.exp_pos _
  have h1 : Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) ≤ Real.exp (-((49 : ℝ) * u) ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have h2 : Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)) ≤ Real.exp (-((49 : ℝ) * u) ^ 2 / 2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hval : u * (4 / u * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      - Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) - Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))))
      = 4 * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      - Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) - Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) := by
    rw [← mul_assoc, show u * (4 / u) = 4 from by field_simp]
  rw [hval, abs_mul, show |(4 : ℝ)| = 4 from by norm_num]
  have hE : |2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) - Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)
      - Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))|
      ≤ 2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)
        + Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)) := by
    have hp1 : (0 : ℝ) < Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) := Real.exp_pos _
    have hp2 : (0 : ℝ) < Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) := Real.exp_pos _
    have hp3 : (0 : ℝ) < Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)) := Real.exp_pos _
    rw [abs_le]
    constructor <;> nlinarith
  nlinarith [hE, h1, h2, hp]

/-- `e^{-y} ≤ 2 / y²` for positive `y`. -/
private theorem exp_neg_le_two_div_sq {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 2 / y ^ 2 := by
  have hsum : 1 + y + y ^ 2 / 2 ≤ Real.exp y := by
    have h := Real.sum_le_exp_of_nonneg hy.le 3
    simpa [Finset.sum_range_succ, Nat.factorial] using h
  have hpos : (0 : ℝ) < 1 + y + y ^ 2 / 2 := by nlinarith
  have h1 : (Real.exp y)⁻¹ ≤ (1 + y + y ^ 2 / 2)⁻¹ := inv_anti₀ hpos hsum
  have h2 : (1 + y + y ^ 2 / 2)⁻¹ ≤ 2 / y ^ 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < y ^ 2), inv_mul_le_iff₀ hpos]
    nlinarith
  rw [Real.exp_neg]
  exact h1.trans h2

/-! ### The end-point constants -/

private theorem exp50_eq_pow : Real.exp 50 = Real.exp 1 ^ 50 := by
  conv_lhs => rw [show (50 : ℝ) = ((50 : ℕ) : ℝ) * 1 by norm_num]
  rw [Real.exp_nat_mul]

private theorem exp50_le : Real.exp 50 ≤ 5.3e21 := by
  rw [exp50_eq_pow]
  have h2 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  calc Real.exp 1 ^ 50 ≤ 2.7182818286 ^ 50 := pow_le_pow_left₀ (Real.exp_pos 1).le h2 50
    _ ≤ 5.3e21 := by norm_num

private theorem exp50_ge : (1e19 : ℝ) ≤ Real.exp 50 := by
  rw [exp50_eq_pow]
  have h2 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  calc (1e19 : ℝ) ≤ (2.7 : ℝ) ^ 50 := by norm_num
    _ ≤ Real.exp 1 ^ 50 := pow_le_pow_left₀ (by norm_num) h2 50

private theorem exp50_gt_hundred : (100 : ℝ) < Real.exp 50 := by
  have := exp50_ge
  linarith

/-! ### The piecewise weight `B` -/

/-- `B` is bounded by `1.1e14` on `(0, exp 50]`. -/
private theorem B_le_const {t : ℝ} (ht0 : 0 < t) (ht : t ≤ Real.exp 50) :
    (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) ≤ 1.1e14 := by
  have hE : Real.exp 50 ≤ 5.3e21 := exp50_le
  split_ifs with h1 h2 h3
  · linarith
  · have hsq : Real.sqrt t ≤ 3.1623e9 := by
      rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 3.1623e9)]
      nlinarith
    nlinarith
  · nlinarith

/-- `B` is nonnegative. -/
private theorem B_nonneg {t : ℝ} (ht0 : 0 < t) :
    0 ≤ (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) := by
  split_ifs
  · linarith
  · positivity
  · positivity
  · positivity

/-- Measurability of the piecewise weight `B`. -/
private theorem B_measurable :
    Measurable (fun t : ℝ => (if t ≤ 100 then t
      else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t)) :=
  Measurable.ite measurableSet_Iic measurable_id
    (Measurable.ite measurableSet_Iic (measurable_const.mul Real.continuous_sqrt.measurable)
      (Measurable.ite measurableSet_Iic (measurable_const.mul measurable_id)
        (measurable_const.mul measurable_id)))

private theorem f_measurable (x : ℝ) :
    Measurable (fun t : ℝ => (if t ≤ 100 then t
      else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) := by
  have hd : Measurable (fun t : ℝ => |deriv Task580.starWeight (t / x)|) :=
    ((measurable_deriv Task580.starWeight).comp (measurable_id.div_const x)).abs
  exact (B_measurable.mul hd).div measurable_const

/-- Linear domination of the integrand below `exp 50`. -/
private theorem f_le_lin {x t : ℝ} (hx : 0 < x) (ht0 : 0 < t) (ht : t ≤ Real.exp 50) :
    (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x ≤ 1.1e14 * (81634 / x ^ 2) * t := by
  have hB := B_le_const ht0 ht
  have hB0 := B_nonneg ht0
  have hd := deriv_starWeight_abs_le_lin (u := t / x) (div_pos ht0 hx)
  have hX : (0 : ℝ) ≤ |deriv Task580.starWeight (t / x)| := abs_nonneg _
  have hc : (0 : ℝ) ≤ 1.1e14 := by norm_num
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul hB hd hX hc) hx.le) ?_
  rw [show 1.1e14 * (81634 * (t / x)) / x = 1.1e14 * (81634 / x ^ 2) * t from by
    field_simp <;> ring]

/-- On the tail the integrand reduces to the Gaussian-weighted derivative. -/
private theorem f_eq_tail {x t : ℝ} (hx : 0 < x) (ht : Real.exp 50 < t) :
    (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x
      = 1.1199e-9 * |(t / x) * deriv Task580.starWeight (t / x)| := by
  have h100 : ¬ t ≤ 100 := by have := exp50_gt_hundred; linarith
  have h19 : ¬ t ≤ 1e19 := by have := exp50_ge; linarith
  have h50 : ¬ t ≤ Real.exp 50 := not_le.mpr ht
  have ht0 : 0 < t := lt_trans (Real.exp_pos 50) ht
  rw [if_neg h100, if_neg h19, if_neg h50]
  rw [show (1.1199e-9 * t) * |deriv Task580.starWeight (t / x)| / x
      = 1.1199e-9 * |t / x * deriv Task580.starWeight (t / x)| from by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / x)]
    field_simp <;> ring]

/-- Gaussian domination of the integrand above `exp 50`. -/
private theorem f_le_tail {x t : ℝ} (hx : 0 < x) (ht : Real.exp 50 < t) :
    (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x ≤ (2.49e-14 * x ^ 4) * t ^ (-4 : ℝ) := by
  have ht0 : 0 < t := lt_trans (Real.exp_pos 50) ht
  rw [f_eq_tail hx ht]
  have hd := mul_deriv_abs_le_gauss (u := t / x) (div_pos ht0 hx)
  have hcalc : Real.exp (-((49 : ℝ) * (t / x)) ^ 2 / 2) ≤ 8 / ((49 : ℝ) ^ 4 * (t / x) ^ 4) := by
    have hy := exp_neg_le_two_div_sq (y := ((49 : ℝ) * (t / x)) ^ 2 / 2) (by positivity)
    have hsame : -((49 : ℝ) * (t / x)) ^ 2 / 2 = -(((49 : ℝ) * (t / x)) ^ 2 / 2) := by ring
    rw [hsame]
    refine hy.trans_eq ?_
    rw [show (((49 : ℝ) * (t / x)) ^ 2 / 2) ^ 2 = (49 : ℝ) ^ 4 * (t / x) ^ 4 / 4 by ring]
    field_simp <;> ring
  have hstep : 1.1199e-9 * |(t / x) * deriv Task580.starWeight (t / x)|
      ≤ 1.1199e-9 * (16 * (8 / ((49 : ℝ) ^ 4 * (t / x) ^ 4))) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact hd.trans (mul_le_mul_of_nonneg_left hcalc (by norm_num))
  have ht4 : t ^ (-4 : ℝ) = (t ^ 4)⁻¹ := by
    rw [Real.rpow_neg ht0.le]
    norm_num
  have heq : 1.1199e-9 * (16 * (8 / ((49 : ℝ) ^ 4 * (t / x) ^ 4)))
      = (1.1199e-9 * 16 * 8 / (49 : ℝ) ^ 4) * (x ^ 4 * (t ^ 4)⁻¹) := by
    field_simp <;> ring
  have hc : 1.1199e-9 * 16 * 8 / (49 : ℝ) ^ 4 ≤ 2.49e-14 := by norm_num
  have hnn : (0 : ℝ) ≤ x ^ 4 * (t ^ 4)⁻¹ := by positivity
  rw [ht4]
  refine hstep.trans ?_
  rw [heq]
  calc (1.1199e-9 * 16 * 8 / (49 : ℝ) ^ 4) * (x ^ 4 * (t ^ 4)⁻¹)
      ≤ 2.49e-14 * (x ^ 4 * (t ^ 4)⁻¹) := mul_le_mul_of_nonneg_right hc hnn
    _ = 2.49e-14 * x ^ 4 * (t ^ 4)⁻¹ := by ring

/-- Integrability of the integrand on the bounded lower piece. -/
private theorem f_integrable_left (x : ℝ) (hx : 4.9e26 ≤ x) :
    IntegrableOn (fun t : ℝ => (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) (Set.Ioc 0 (Real.exp 50)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hg : Integrable (fun _ : ℝ => 1.1e14 * (81634 / x ^ 2) * Real.exp 50)
      (volume.restrict (Set.Ioc 0 (Real.exp 50))) :=
    integrableOn_const (ne_of_lt measure_Ioc_lt_top)
  refine Integrable.mono' hg (f_measurable x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht0 : 0 < t := ht.1
  have hval := f_le_lin hx0 ht0 ht.2
  have hnn : (0 : ℝ) ≤ (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x :=
    div_nonneg (mul_nonneg (B_nonneg ht0) (abs_nonneg _)) hx0.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  refine hval.trans ?_
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-- Integrability of the integrand on the tail. -/
private theorem f_integrable_right (x : ℝ) (hx : 4.9e26 ≤ x) :
    IntegrableOn (fun t : ℝ => (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) (Set.Ioi (Real.exp 50)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hmaj : IntegrableOn (fun t : ℝ => (2.49e-14 * x ^ 4) * t ^ (-4 : ℝ))
      (Set.Ioi (Real.exp 50)) :=
    (integrableOn_Ioi_rpow_of_lt (a := (-4 : ℝ)) (c := Real.exp 50) (by norm_num)
      (Real.exp_pos 50)).const_mul _
  refine Integrable.mono' hmaj (f_measurable x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans (Real.exp_pos 50) ht
  have hnn : (0 : ℝ) ≤ (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x :=
    div_nonneg (mul_nonneg (B_nonneg ht0) (abs_nonneg _)) hx0.le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact f_le_tail hx0 ht

/-- Integrability of the integrand on the whole positive axis. -/
private theorem f_integrable (x : ℝ) (hx : 4.9e26 ≤ x) :
    IntegrableOn (fun t : ℝ => (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) (Set.Ioi 0) := by
  have hunion : Set.Ioc (0 : ℝ) (Real.exp 50) ∪ Set.Ioi (Real.exp 50) = Set.Ioi 0 :=
    Set.Ioc_union_Ioi_eq_Ioi (Real.exp_pos 50).le
  rw [← hunion]
  exact (f_integrable_left x hx).union (f_integrable_right x hx)

/-- The Gaussian terms are integrable. -/
private theorem gauss_integrable :
    IntegrableOn (fun u : ℝ => 4 * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) + Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))))
      (Set.Ioi 0) := by
  have h1 : Integrable (fun u : ℝ => Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))) := by
    have h := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).comp_mul_left' (R := 49)
      (by norm_num)
    refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
    congr 1
    ring
  have h2 : Integrable (fun u : ℝ => Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)) := by
    have h := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_mul_left' (R := 49)
      (by norm_num)
    refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
    congr 1
    ring
  have h3 : Integrable (fun u : ℝ => Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) := by
    have h := (integrable_exp_neg_mul_sq (b := 8) (by norm_num)).comp_mul_left' (R := 49)
      (by norm_num)
    refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
    congr 1
    ring
  exact (((h1.const_mul 2).add h2).add h3).const_mul 4 |>.integrableOn

/-- Pointwise domination of the weighted derivative by the Gaussian profile. -/
private theorem mul_deriv_le_profile {u : ℝ} (hu : 0 < u) :
    |u * deriv Task580.starWeight u| ≤
      4 * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)
        + Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) := by
  rw [starWeight_deriv_of_pos hu]
  have hsq : ((49 : ℝ) * u) * ((49 : ℝ) * u) = ((49 : ℝ) * u) ^ 2 := by ring
  rw [hsq]
  have hval : u * (4 / u * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      - Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) - Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))))
      = 4 * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      - Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) - Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) := by
    rw [← mul_assoc, show u * (4 / u) = 4 from by field_simp]
  rw [hval, abs_mul, show |(4 : ℝ)| = 4 from by norm_num]
  have hp1 : (0 : ℝ) < Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) := Real.exp_pos _
  have hp2 : (0 : ℝ) < Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) := Real.exp_pos _
  have hp3 : (0 : ℝ) < Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)) := Real.exp_pos _
  have hE : |2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) - Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)
      - Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))|
      ≤ 2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)) + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)
        + Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)) := by
    rw [abs_le]
    constructor <;> nlinarith
  nlinarith [hE]

/-- Integrability of the first moment of the eta star derivative. -/
private theorem mul_deriv_integrable :
    IntegrableOn (fun u : ℝ => |u * deriv Task580.starWeight u|) (Set.Ioi 0) := by
  refine Integrable.mono' gauss_integrable
    ((measurable_id.mul (measurable_deriv Task580.starWeight)).abs.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_abs]
  exact mul_deriv_le_profile hu

/-- The first moment of the eta star derivative, bounded by `0.232`. -/
private theorem M_bound :
    ∫ u in Set.Ioi (0 : ℝ), |u * deriv Task580.starWeight u| ≤ 0.232 := by
  have hle : ∫ u in Set.Ioi (0 : ℝ), |u * deriv Task580.starWeight u| ≤
      ∫ u in Set.Ioi (0 : ℝ), 4 * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
        + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) + Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) := by
    rw [← sub_nonneg, ← integral_sub gauss_integrable mul_deriv_integrable]
    refine setIntegral_nonneg measurableSet_Ioi (fun u hu => ?_)
    have h := mul_deriv_le_profile hu
    linarith
  have h1int : IntegrableOn (fun u : ℝ => Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))) (Set.Ioi 0) := by
    have h : Integrable (fun u : ℝ => Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))) := by
      have h := (integrable_exp_neg_mul_sq (b := 2) (by norm_num)).comp_mul_left' (R := 49)
        (by norm_num)
      refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
      congr 1
      ring
    exact h.integrableOn
  have h2int : IntegrableOn (fun u : ℝ => Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)) (Set.Ioi 0) := by
    have h : Integrable (fun u : ℝ => Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)) := by
      have h := (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_mul_left' (R := 49)
        (by norm_num)
      refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
      congr 1
      ring
    exact h.integrableOn
  have h3int : IntegrableOn (fun u : ℝ => Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) (Set.Ioi 0) := by
    have h : Integrable (fun u : ℝ => Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))) := by
      have h := (integrable_exp_neg_mul_sq (b := 8) (by norm_num)).comp_mul_left' (R := 49)
        (by norm_num)
      refine h.congr (Filter.Eventually.of_forall (fun u => ?_))
      congr 1
      ring
    exact h.integrableOn
  have hgauss2 : ∫ A in Set.Ioi (0 : ℝ), Real.exp (-(2 * A ^ 2))
      = Real.sqrt (Real.pi / 2) / 2 := by
    rw [← integral_gaussian_Ioi (2 : ℝ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro A _
    congr 1
    ring
  have hgauss8 : ∫ A in Set.Ioi (0 : ℝ), Real.exp (-(8 * A ^ 2))
      = Real.sqrt (Real.pi / 8) / 2 := by
    rw [← integral_gaussian_Ioi (8 : ℝ)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro A _
    congr 1
    ring
  have hI1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      = (49 : ℝ)⁻¹ * (Real.sqrt (Real.pi / 2) / 2) := by
    have h := integral_comp_mul_left_Ioi (g := fun A : ℝ => Real.exp (-(2 * A ^ 2)))
      (a := (0 : ℝ)) (b := (49 : ℝ)) (by norm_num)
    simp only [mul_zero] at h
    rw [hgauss2] at h
    simpa [smul_eq_mul] using h
  have hI2base : ∫ A in Set.Ioi (0 : ℝ), Real.exp (-(A ^ 2) / 2)
      = Real.sqrt (Real.pi / (1 / 2)) / 2 := by
    rw [← integral_gaussian_Ioi ((1 : ℝ) / 2)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro A _
    congr 1
    ring
  have hI2 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(((49 : ℝ) * u) ^ 2) / 2)
      = (49 : ℝ)⁻¹ * (Real.sqrt (Real.pi / (1 / 2)) / 2) := by
    have h := integral_comp_mul_left_Ioi (g := fun A : ℝ => Real.exp (-(A ^ 2) / 2))
      (a := (0 : ℝ)) (b := (49 : ℝ)) (by norm_num)
    simp only [mul_zero] at h
    rw [hI2base] at h
    simpa [smul_eq_mul] using h
  have hI3 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(8 * ((49 : ℝ) * u) ^ 2))
      = (49 : ℝ)⁻¹ * (Real.sqrt (Real.pi / 8) / 2) := by
    have h := integral_comp_mul_left_Ioi (g := fun A : ℝ => Real.exp (-(8 * A ^ 2)))
      (a := (0 : ℝ)) (b := (49 : ℝ)) (by norm_num)
    simp only [mul_zero] at h
    rw [hgauss8] at h
    simpa [smul_eq_mul] using h
  have hKval : ∫ u in Set.Ioi (0 : ℝ), 4 * (2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
      + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2) + Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)))
      = 4 * (2 * ((49 : ℝ)⁻¹ * (Real.sqrt (Real.pi / 2) / 2))
        + ((49 : ℝ)⁻¹ * (Real.sqrt (Real.pi / (1 / 2)) / 2))
        + ((49 : ℝ)⁻¹ * (Real.sqrt (Real.pi / 8) / 2))) := by
    rw [integral_const_mul,
      integral_add (f := fun u : ℝ => 2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2))
          + Real.exp (-(((49 : ℝ) * u) ^ 2) / 2))
        (g := fun u : ℝ => Real.exp (-(8 * ((49 : ℝ) * u) ^ 2)))
        ((h1int.const_mul 2).add h2int) h3int,
      integral_add (f := fun u : ℝ => 2 * Real.exp (-(2 * ((49 : ℝ) * u) ^ 2)))
        (g := fun u : ℝ => Real.exp (-(((49 : ℝ) * u) ^ 2) / 2))
        (h1int.const_mul 2) h2int,
      integral_const_mul, hI1, hI2, hI3]
  have hb1 : Real.sqrt (Real.pi / 2) / 2 ≤ 0.63 := by
    have h : Real.sqrt (Real.pi / 2) ≤ 1.26 := by
      rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 1.26)]
      nlinarith [Real.pi_lt_d6]
    linarith
  have hb2 : Real.sqrt (Real.pi / (1 / 2)) / 2 ≤ 1.26 := by
    have h : Real.sqrt (Real.pi / (1 / 2)) ≤ 2.52 := by
      rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 2.52)]
      nlinarith [Real.pi_lt_d6]
    linarith
  have hb3 : Real.sqrt (Real.pi / 8) / 2 ≤ 0.32 := by
    have h : Real.sqrt (Real.pi / 8) ≤ 0.64 := by
      rw [Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 0.64)]
      nlinarith [Real.pi_lt_d6]
    linarith
  refine hle.trans ?_
  rw [hKval]
  refine le_trans ?_ (by norm_num : (4 : ℝ) * (2 * ((49 : ℝ)⁻¹ * 0.63) + ((49 : ℝ)⁻¹ * 1.26)
    + ((49 : ℝ)⁻¹ * 0.32)) ≤ 0.232)
  nlinarith [hb1, hb2, hb3]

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
  have hx0 : (0 : ℝ) < x := by linarith
  refine ⟨f_integrable x hx, ?_⟩
  have hsplit := intervalIntegral.integral_interval_add_Ioi (a := (0 : ℝ)) (b := Real.exp 50)
    (f_integrable x hx) (f_integrable_right x hx)
  rw [← hsplit]
  have hleft_val : ∫ t in (0 : ℝ)..(Real.exp 50), (if t ≤ 100 then t
      else if t ≤ 1e19 then 0.94 * Real.sqrt t
      else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
      |deriv Task580.starWeight (t / x)| / x ≤ 1e9 := by
    have hfI : IntervalIntegrable (fun t : ℝ => (if t ≤ 100 then t
        else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x) volume 0 (Real.exp 50) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (Real.exp_pos 50).le).2
        (f_integrable_left x hx)
    have hgI : IntervalIntegrable (fun t : ℝ => 1.1e14 * (81634 / x ^ 2) * t)
        volume 0 (Real.exp 50) :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (Real.exp 50),
        (if t ≤ 100 then t else if t ≤ 1e19 then 0.94 * Real.sqrt t
          else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
          |deriv Task580.starWeight (t / x)| / x ≤ 1.1e14 * (81634 / x ^ 2) * t := by
      intro t ht
      rcases lt_or_eq_of_le ht.1 with h | h
      · exact f_le_lin hx0 h ht.2
      · rw [← h]
        norm_num
    have hmono := intervalIntegral.integral_mono_on (Real.exp_pos 50).le hfI hgI hpt
    have hgval : ∫ t in (0 : ℝ)..(Real.exp 50), 1.1e14 * (81634 / x ^ 2) * t
        = (1.1e14 * 81634 * (Real.exp 50) ^ 2 / 2) / x ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      field_simp <;> ring
    rw [hgval] at hmono
    refine hmono.trans ?_
    have hsq : (Real.exp 50) ^ 2 ≤ (5.3e21) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 50).le exp50_le 2
    have hxsq : (4.9e26 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
    have hnum : 1.1e14 * 81634 * (5.3e21) ^ 2 / 2 ≤ 1e9 * (4.9e26 : ℝ) ^ 2 := by norm_num
    have hstep1 : 1.1e14 * 81634 * (Real.exp 50) ^ 2 / 2
        ≤ 1.1e14 * 81634 * (5.3e21) ^ 2 / 2 := by
      have hc : (0 : ℝ) ≤ 1.1e14 * 81634 := by norm_num
      have h2 : 1.1e14 * 81634 * (Real.exp 50) ^ 2 ≤ 1.1e14 * 81634 * (5.3e21) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hc
      linarith
    have hstep3 : (1e9 : ℝ) * (4.9e26 : ℝ) ^ 2 ≤ 1e9 * x ^ 2 :=
      mul_le_mul_of_nonneg_left hxsq (by norm_num)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < x ^ 2)]
    linarith
  have hright_val : ∫ t in Set.Ioi (Real.exp 50), (if t ≤ 100 then t
      else if t ≤ 1e19 then 0.94 * Real.sqrt t
      else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
      |deriv Task580.starWeight (t / x)| / x ≤ 2.6e-10 * x := by
    have hcongr : ∫ t in Set.Ioi (Real.exp 50), (if t ≤ 100 then t
        else if t ≤ 1e19 then 0.94 * Real.sqrt t
        else if t ≤ Real.exp 50 then 1.93378e-8 * t else 1.1199e-9 * t) *
        |deriv Task580.starWeight (t / x)| / x
        = 1.1199e-9 * ∫ t in Set.Ioi (Real.exp 50),
            |(t / x) * deriv Task580.starWeight (t / x)| := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact f_eq_tail hx0 ht
    rw [hcongr]
    have hconv1 : ∫ t in Set.Ioi (Real.exp 50), |(t / x) * deriv Task580.starWeight (t / x)|
        = ∫ t in Set.Ioi (Real.exp 50),
            |t| * |x|⁻¹ * |deriv Task580.starWeight (t * x⁻¹)| := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp only [abs_mul, div_eq_mul_inv, abs_inv]
    rw [hconv1]
    have hsub : ∫ t in Set.Ioi (Real.exp 50), |t| * |x|⁻¹ * |deriv Task580.starWeight (t * x⁻¹)|
        = x * ∫ u in Set.Ioi (Real.exp 50 * x⁻¹),
            |u| * |deriv Task580.starWeight u| := by
      have h := integral_comp_mul_right_Ioi
        (fun u : ℝ => |u| * |deriv Task580.starWeight u|) (Real.exp 50) (b := x⁻¹)
        (inv_pos.mpr hx0)
      simpa [smul_eq_mul] using h
    rw [hsub]
    have hconv2 : ∫ u in Set.Ioi (Real.exp 50 * x⁻¹), |u| * |deriv Task580.starWeight u|
        = ∫ u in Set.Ioi (Real.exp 50 / x), |u * deriv Task580.starWeight u| := by
      have hxx : Real.exp 50 * x⁻¹ = Real.exp 50 / x := rfl
      rw [hxx]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      simp only [abs_mul]
    rw [hconv2]
    have hmono : ∫ u in Set.Ioi (Real.exp 50 / x), |u * deriv Task580.starWeight u|
        ≤ ∫ u in Set.Ioi (0 : ℝ), |u * deriv Task580.starWeight u| := by
      refine setIntegral_mono_set mul_deriv_integrable ?_ ?_
      · filter_upwards with u
        exact abs_nonneg _
      · exact (Set.Ioi_subset_Ioi (by positivity : (0 : ℝ) ≤ Real.exp 50 / x)).eventuallyLE
    have h1 : ∫ u in Set.Ioi (Real.exp 50 / x), |u * deriv Task580.starWeight u| ≤ 0.232 :=
      hmono.trans M_bound
    have h2 : 1.1199e-9 * (x * ∫ u in Set.Ioi (Real.exp 50 / x),
        |u * deriv Task580.starWeight u|) ≤ 1.1199e-9 * (x * 0.232) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul_of_nonneg_left h1 hx0.le
    have h3 : 1.1199e-9 * (x * 0.232) ≤ 2.6e-10 * x := by nlinarith
    linarith
  have hk : LeanLab.Helfgott2013.κ = 49 := rfl
  rw [hk]
  linarith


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

namespace LeanLab.Ternary.Task580
open MeasureTheory

/-- The eta star mass error from the explicit prime bounds and Abel summation.
Helfgott page 59, display 7.16. CONDITIONAL on the three BKLNW regimes. -/
theorem star_mass_error (x : ℝ) (hx : 4.9e26 ≤ x) :
    |(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * starWeight (n / x)) -
      x * (∫ t in Set.Ioi (0 : ℝ), starWeight t)| ≤
      1.9075e-8 * x / LeanLab.Helfgott2013.κ := by
  exact Feed1122Decomp580b.star_mass_error_of_leaves x hx

/-- The explicit first moment follows from the mass identity and error bound.
Helfgott page 63 display before equation 7.27.
CONDITIONAL ON star_mass_error. -/
theorem star_mass_upper (x : ℝ) (hx : 4.9e26 ≤ x) :
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) *
      LeanLab.HelfgottArcs.mconv LeanLab.HelfgottArcs.eta2
        LeanLab.HelfgottArcs.etaT2 (49 * (n / x))) ≤
      (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x / LeanLab.Helfgott2013.κ := by
  have h := (abs_le.mp (star_mass_error x hx)).2
  rw [starWeight_integral] at h
  change (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) * starWeight (n / x)) ≤ _
  calc
    _ ≤ x * (Real.sqrt (Real.pi / 2) / LeanLab.Helfgott2013.κ) +
        1.9075e-8 * x / LeanLab.Helfgott2013.κ := by linarith
    _ = _ := by ring

/-- The first moment bound supplies the required L infinity estimate.
Helfgott page 50 and page 63 before equation 7.27.
CONDITIONAL ON star_mass_upper. -/
theorem starNorm_uniform (x : ℝ) (hx : 4.9e26 ≤ x) (α : ℝ) :
    starNorm x α ≤ (Real.sqrt (Real.pi / 2) + 1.9075e-8) * x /
      LeanLab.Helfgott2013.κ := by
  exact (starNorm_le_mass (by linarith) α).trans (star_mass_upper x hx)

end LeanLab.Ternary.Task580
