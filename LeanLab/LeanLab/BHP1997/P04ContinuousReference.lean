/-
P0069 pages 51 and 52. The continuous constant-density term of display 5.22.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.P04LinearPerronEnergy
import LeanLab.BHP1997.BuchstabIntegral517
import LeanLab.BHP1997.WindowIntegrability308

namespace LeanLab.BHP1997.DecompC165d
open Complex MeasureTheory FourierTransform
open scoped ENNReal

/-- Fourier transform of the continuous density term in logarithmic coordinates.
P0069 page 44 and page 52. -/
theorem p04_continuous_reference_fourier {Y : ℝ} (hY : 0 < Y) (t : ℝ) :
    let f := (Set.Icc (Real.log Y) (Real.log (2 * Y))).indicator
      (fun u : ℝ => exp (((u / 2 : ℝ) : ℂ)))
    let s : ℂ := 1 / 2 - ((2 * Real.pi * t : ℝ) : ℂ) * I
    𝓕 f t = (exp (s * (Real.log (2 * Y) : ℂ)) - exp (s * (Real.log Y : ℂ))) / s := by
  intro f s
  have hs : s ≠ 0 := by
    intro h
    have h' := congrArg re h
    simp [s] at h'
  let J := Set.Icc (Real.log Y) (Real.log (2 * Y))
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have he : (fun u => exp (↑(-2 * Real.pi * u * t) * I) * f u) =
      J.indicator (fun u : ℝ => exp (s * u)) := by
    funext u
    by_cases hu : u ∈ J
    · simp only [f, J, Set.indicator_of_mem hu, ← exp_add]
      congr 1
      dsimp [s]
      push_cast
      ring
    · simp only [f, J, Set.indicator_of_notMem hu, mul_zero]
  have hOrd : Real.log Y ≤ Real.log (2 * Y) := Real.log_le_log hY (by linarith)
  rw [he, integral_indicator (by exact measurableSet_Icc), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hOrd, integral_exp_mul_complex hs]

/-- The continuous constant-density Perron truncation has an inverse-height
square error. P0069 page 52 display 5.22. -/
theorem p04_continuous_reference_error {Y T : ℝ} (hY : 0 < Y) (hT : 0 < T) :
    let s (t : ℝ) : ℂ := 1 / 2 - (t : ℂ) * I
    let g (t : ℝ) :=
      (exp (s t * (Real.log (2 * Y) : ℂ)) - exp (s t * (Real.log Y : ℂ))) / s t
    (∫ y in (Y / 2)..(3 * Y),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (-T)..T,
          g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
          (Set.Icc Y (2 * Y)).indicator (fun u : ℝ => (u : ℂ)) y‖ ^ 2) ≤
      54 * Y ^ 3 / (Real.pi * T) := by
  intro s g
  let B := 2 * Real.pi
  have hB : 0 < B := by dsimp [B]; positivity
  let c := T / B
  have hc : 0 < c := div_pos hT hB
  let J := Set.Icc (Real.log Y) (Real.log (2 * Y))
  let f := J.indicator (fun u : ℝ => exp (((u / 2 : ℝ) : ℂ)))
  let w := Set.Icc (-c) c
  let E (u : ℝ) := f u - 𝓕⁻ (w.indicator (𝓕 f)) u
  have hfcont : Continuous (fun u : ℝ => exp (((u / 2 : ℝ) : ℂ))) := by fun_prop
  have hj : MeasurableSet J := measurableSet_Icc
  have hf : Integrable f := hfcont.integrableOn_Icc.integrable_indicator hj
  have hsq : (fun u => ‖f u‖ ^ 2) = J.indicator (fun u : ℝ => ‖exp (((u / 2 : ℝ) : ℂ))‖ ^ 2) := by
    funext u
    by_cases hu : u ∈ J <;> simp [f, hu]
  have hf₂ : MemLp f 2 := by
    refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr ?_
    rw [hsq]
    exact (hfcont.norm.pow 2).integrableOn_Icc.integrable_indicator hj
  have hFour (t : ℝ) : 𝓕 f t = g (B * t) := p04_continuous_reference_fourier hY t
  have hA : Integrable (fun t => ‖𝓕 f t‖ ^ 2) := by
    have h := LeanLab.ExceptionalSet.WindowParseval264.fourierIntegral_memLp f hf hf₂
    exact (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hE := p04_518_fourier_cut_energy_task976 f hf hf₂ (-c) c
  have hEx (r : ℝ) (hr : 0 < r) (t : ℝ) : ‖exp (s t * (Real.log r : ℂ))‖ ^ 2 = r := by
    have he : (s t * (Real.log r : ℂ)).re = Real.log r / 2 := by
      simp [s, mul_re]
      ring
    rw [norm_exp, he, pow_two (Real.exp _), ← Real.exp_add,
      show Real.log r / 2 + Real.log r / 2 = Real.log r by ring, Real.exp_log hr]
  let D := 6 * Y / B ^ 2
  have hPt (t : ℝ) (ht : t ≠ 0) : ‖𝓕 f t‖ ^ 2 ≤ D / t ^ 2 := by
    have him : (s (B * t)).im = -(B * t) := by simp [s, mul_im]
    have hDen := pow_le_pow_left₀ (abs_nonneg _) (abs_im_le_norm (s (B * t))) 2
    rw [him, abs_neg, sq_abs, mul_pow] at hDen
    have hNum := norm_sub_le (exp (s (B * t) * (Real.log (2 * Y) : ℂ)))
      (exp (s (B * t) * (Real.log Y : ℂ)))
    have hNum2 := pow_le_pow_left₀ (norm_nonneg _) hNum 2
    have hNum' : ‖exp (s (B * t) * (Real.log (2 * Y) : ℂ)) -
        exp (s (B * t) * (Real.log Y : ℂ))‖ ^ 2 ≤ 6 * Y := by
      nlinarith [hEx (2 * Y) (by positivity) (B * t), hEx Y hY (B * t),
        sq_nonneg (‖exp (s (B * t) * (Real.log (2 * Y) : ℂ))‖ -
          ‖exp (s (B * t) * (Real.log Y : ℂ))‖)]
    have hd : 0 < B ^ 2 * t ^ 2 := mul_pos (sq_pos_of_pos hB) (sq_pos_of_ne_zero ht)
    rw [hFour]
    dsimp only [g]
    rw [norm_div, div_pow]
    calc
      _ ≤ 6 * Y / ‖s (B * t)‖ ^ 2 := div_le_div_of_nonneg_right hNum' (sq_nonneg _)
      _ ≤ 6 * Y / (B ^ 2 * t ^ 2) := div_le_div_of_nonneg_left (by positivity) hd hDen
      _ = D / t ^ 2 := by dsimp only [D]; rw [div_div]
  have hDInt : IntegrableOn (fun t => D * t ^ (-2 : ℝ)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).const_mul D
  have hDIntegral : (∫ t in Set.Ioi c, D * t ^ (-2 : ℝ)) = D / c := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hc]
    norm_num [Real.rpow_neg_one]
    ring
  have hDPt (t : ℝ) (ht : t ∈ Set.Ioi c) : D / t ^ 2 = D * t ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by linarith [show c < t from ht]), Real.rpow_two, div_eq_mul_inv]
  have hRight : (∫ t in Set.Ioi c, ‖𝓕 f t‖ ^ 2) ≤ D / c := by
    rw [← hDIntegral]
    refine setIntegral_mono_on hA.integrableOn hDInt measurableSet_Ioi (fun t ht => ?_)
    rw [← hDPt t ht]
    exact hPt t (by linarith [show c < t from ht] : t ≠ 0)
  have hLeft : (∫ t in Set.Iio (-c), ‖𝓕 f t‖ ^ 2) ≤ D / c := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi, ← hDIntegral]
    refine setIntegral_mono_on hA.comp_neg.integrableOn hDInt measurableSet_Ioi (fun t ht => ?_)
    rw [← hDPt t ht, ← neg_sq t]
    exact hPt (-t) (by linarith [show c < t from ht] : -t ≠ 0)
  have hOutside : wᶜ = Set.Iio (-c) ∪ Set.Ioi c := by
    ext t
    simp only [w, Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, not_and_or, not_le]
  have hDis : Disjoint (Set.Iio (-c)) (Set.Ioi c) := Set.disjoint_left.mpr (by
    intro t hl hr
    change t < -c at hl
    change c < t at hr
    linarith)
  have hTail : (∫ t in wᶜ, ‖𝓕 f t‖ ^ 2) ≤ 12 * Y / (B * T) := by
    rw [hOutside, setIntegral_union hDis measurableSet_Ioi hA.integrableOn hA.integrableOn]
    refine (add_le_add hLeft hRight).trans_eq ?_
    dsimp [D, c]
    field_simp
    ring
  have hInv (y : ℝ) (hy : 0 < y) :
      ((B : ℂ)⁻¹ * ∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
        exp (((Real.log y / 2 : ℝ) : ℂ)) * 𝓕⁻ (w.indicator (𝓕 f)) (Real.log y) := by
    rw [p04_linear_perron_fourier g hT.le hy]
    have he : (fun t : ℝ => g (2 * Real.pi * t)) = 𝓕 f := funext (fun t => (hFour t).symm)
    simp only [B, w, c, neg_div, he]
  have hMain (y : ℝ) (hy : 0 < y) : (Set.Icc Y (2 * Y)).indicator (fun u : ℝ => (u : ℂ)) y =
      exp (((Real.log y / 2 : ℝ) : ℂ)) * f (Real.log y) := by
    have he : Real.log y ∈ J ↔ y ∈ Set.Icc Y (2 * Y) := by
      simp [J, Real.log_le_log_iff hY hy, Real.log_le_log_iff hy (by positivity : 0 < 2 * Y)]
    by_cases h : y ∈ Set.Icc Y (2 * Y)
    · simp only [f, Set.indicator_of_mem h, Set.indicator_of_mem (he.mpr h), ← exp_add, ← ofReal_add]
      rw [show Real.log y / 2 + Real.log y / 2 = Real.log y by ring, ← ofReal_exp, Real.exp_log hy]
    · simp [f, h, he.not.mpr h]
  have hIntegral : (∫ y in (Y / 2)..(3 * Y),
      ‖(B : ℂ)⁻¹ * (∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (Set.Icc Y (2 * Y)).indicator (fun u : ℝ => (u : ℂ)) y‖ ^ 2) =
      ∫ y in (Y / 2)..(3 * Y), ‖exp (((Real.log y / 2 : ℝ) : ℂ)) * E (Real.log y)‖ ^ 2 := by
    refine intervalIntegral.integral_congr (fun y hy => ?_)
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    rw [hInv y hy0, hMain y hy0, ← mul_sub, ← neg_sub, mul_neg, norm_neg]
  change (∫ y in (Y / 2)..(3 * Y),
      ‖(B : ℂ)⁻¹ * (∫ t in (-T)..T, g t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (Set.Icc Y (2 * Y)).indicator (fun u : ℝ => (u : ℂ)) y‖ ^ 2) ≤ _
  rw [hIntegral]
  calc
    _ ≤ (3 * Y) ^ 2 * ∫ u, ‖E u‖ ^ 2 := p04_518_log_window_energy_task976 E hE.1 hY
    _ = (3 * Y) ^ 2 * ∫ t in wᶜ, ‖𝓕 f t‖ ^ 2 := by rw [hE.2]
    _ ≤ (3 * Y) ^ 2 * (12 * Y / (B * T)) := mul_le_mul_of_nonneg_left hTail (sq_nonneg _)
    _ = _ := by dsimp [B]; ring

/-- The constant discrete density polynomial differs from the continuous density
polynomial by at most the unit-mesh quadrature bound. P0069 pages 51 and 52. -/
theorem p04_discrete_reference_spectral_error {Y : ℝ} (hY : 2 ≤ Y) (t : ℝ) :
    let s : ℂ := 1 / 2 - (t : ℂ) * I
    let g := (exp (s * (Real.log (2 * Y) : ℂ)) - exp (s * (Real.log Y : ℂ))) / s
    ‖(∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        1 / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) - g‖ ≤
      10 * (1 + |t|) * (Y / 2) ^ (-(1 / 2 : ℝ)) := by
  intro s g
  let N := ⌊Y⌋₊
  let M := ⌊2 * Y⌋₊
  let Z := Y / 2
  let r : ℂ := -((1 / 2 : ℂ) + (t : ℂ) * I)
  let f (u : ℝ) : ℂ := (u : ℂ) ^ r
  let L := Z ^ (-(1 / 2 : ℝ))
  let K := (1 + |t|) * (L / Z)
  have hZ : 0 < Z := by dsimp [Z]; linarith
  have hL : 0 ≤ L := Real.rpow_nonneg hZ.le _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hY0 : 0 < Y := by linarith
  have hN : Z ≤ (N : ℝ) := by dsimp [Z, N]; linarith [Nat.lt_floor_add_one Y]
  have hNY : (N : ℝ) ≤ Y := Nat.floor_le hY0.le
  have hYM : Y ≤ (M : ℝ) := by dsimp [M]; linarith [Nat.lt_floor_add_one (2 * Y)]
  have hMY : (M : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hNM := hNY.trans hYM
  have hrRe : r.re = -1 / 2 := by simp [r]; ring
  have hr0 : r ≠ 0 := by
    intro h
    have h' := congrArg re h
    simp [hrRe] at h'
  have hrNorm : ‖r‖ ≤ 1 + |t| := by
    have h := norm_add_le (1 / 2 : ℂ) ((t : ℂ) * I)
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h
    have h' : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      norm_num [norm_div]
    rw [h'] at h
    simpa only [r, norm_neg] using h.trans (by linarith)
  have hd (u : ℝ) (hu : Z ≤ u) : HasDerivAt f (r * (u : ℂ) ^ (r - 1)) u :=
    hasDerivAt_ofReal_cpow_const (hZ.trans_le hu).ne' hr0
  have hFbound (u : ℝ) (hu : Z ≤ u) : ‖f u‖ ≤ L := by
    dsimp only [f, L]
    rw [norm_cpow_eq_rpow_re_of_pos (hZ.trans_le hu), hrRe]
    simpa only [neg_div] using
      (Real.rpow_le_rpow_of_nonpos (z := -(1 / 2 : ℝ)) hZ hu (by norm_num))
  have hD (u : ℝ) (hu : Z ≤ u) : ‖r * (u : ℂ) ^ (r - 1)‖ ≤ K := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hZ.trans_le hu), sub_re, one_re, hrRe]
    have hu' : u ^ (-1 / 2 - 1 : ℝ) ≤ Z ^ (-1 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hZ hu (by norm_num)
    calc
      _ ≤ (1 + |t|) * Z ^ (-1 / 2 - 1 : ℝ) :=
        mul_le_mul hrNorm hu' (Real.rpow_nonneg (hZ.trans_le hu).le _) (by positivity)
      _ = K := by
        rw [show (-1 / 2 - 1 : ℝ) = -(1 / 2) + -1 by ring,
          Real.rpow_add hZ, Real.rpow_neg_one, ← div_eq_mul_inv]
  have hCont {a b : ℝ} (ha : Z ≤ a) : ContinuousOn f (Set.Icc a b) := by
    intro u hu
    exact (hd u (ha.trans hu.1)).continuousAt.continuousWithinAt
  have hInt {a b : ℝ} (ha : Z ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b :=
    (hCont ha).intervalIntegrable_of_Icc hab
  have hLip (u v : ℝ) (hu : u ∈ Set.Icc (N : ℝ) M) (hv : v ∈ Set.Icc (N : ℝ) M) :
      ‖f u - f v‖ ≤ K * |u - v| := by
    rw [← Real.norm_eq_abs]
    exact (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (hd w (hN.trans hw.1)).hasDerivWithinAt) (fun w hw => hD w (hN.trans hw.1)) hv hu
  let err : ℂ := (∑ m ∈ Finset.Ioc N M, f m) - ∫ u in (N : ℝ)..(M : ℝ), f u
  have hErr : ‖err‖ ≤ 2 * (K * ((M : ℝ) - N)) := by
    have hRe := LowerShortC165.sum_sub_integral_le_of_lipschitz (fun u => (f u).re) N M
      (by exact_mod_cast hNM) (continuous_re.comp_continuousOn (hCont hN)) (fun u hu v hv => by
        simpa only [sub_re] using (abs_re_le_norm (f u - f v)).trans (hLip u v hu hv))
    have hIm := LowerShortC165.sum_sub_integral_le_of_lipschitz (fun u => (f u).im) N M
      (by exact_mod_cast hNM) (continuous_im.comp_continuousOn (hCont hN)) (fun u hu v hv => by
        simpa only [sub_im] using (abs_im_le_norm (f u - f v)).trans (hLip u v hu hv))
    have hIntNM := hInt hN hNM
    have heRe : err.re = (∑ m ∈ Finset.Ioc N M, (f m).re) - ∫ u in (N : ℝ)..(M : ℝ), (f u).re := by
      have he : (∫ u in (N : ℝ)..(M : ℝ), (f u).re) = (∫ u in (N : ℝ)..(M : ℝ), f u).re :=
        intervalIntegral.intervalIntegral_re hIntNM
      rw [he]
      simp only [err, sub_re, re_sum]
    have heIm : err.im = (∑ m ∈ Finset.Ioc N M, (f m).im) - ∫ u in (N : ℝ)..(M : ℝ), (f u).im := by
      have he : (∫ u in (N : ℝ)..(M : ℝ), (f u).im) = (∫ u in (N : ℝ)..(M : ℝ), f u).im :=
        intervalIntegral.intervalIntegral_im hIntNM
      rw [he]
      simp only [err, sub_im, im_sum]
    rw [← heRe] at hRe
    rw [← heIm] at hIm
    exact (norm_le_abs_re_add_abs_im err).trans (by linarith)
  have hSeg {a b : ℝ} (ha : Z ≤ a) (hab : a ≤ b) (hlen : b - a ≤ 1) :
      ‖∫ u in a..b, f u‖ ≤ L := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := L)
      (f := f) (fun u hu => by
        rw [Set.uIoc_of_le hab] at hu
        exact hFbound u (ha.trans hu.1.le))
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_left hlen hL)
  have hShift : (∫ u in (N : ℝ)..(M : ℝ), f u) - (∫ u in Y..(2 * Y), f u) =
      (∫ u in (N : ℝ)..Y, f u) - (∫ u in (M : ℝ)..(2 * Y), f u) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hInt hN hNY) (hInt (hN.trans hNY) hYM),
      ← intervalIntegral.integral_add_adjacent_intervals (hInt (hN.trans hNY) hYM)
        (hInt (hN.trans hNM) hMY)]
    ring
  have hG : (∫ u in Y..(2 * Y), f u) = g := by
    rw [integral_cpow (r := r) (Or.inl (by linarith [hrRe]))]
    have hs : r + 1 = s := by dsimp [r, s]; ring
    rw [hs, cpow_def_of_ne_zero (by exact_mod_cast (show 0 < 2 * Y by positivity).ne'),
      cpow_def_of_ne_zero (by exact_mod_cast hY0.ne'), ← ofReal_log (by positivity : 0 ≤ 2 * Y),
      ← ofReal_log hY0.le]
    simp only [g, mul_comm s]
  have hShiftBound : ‖(∫ u in (N : ℝ)..(M : ℝ), f u) - g‖ ≤ 2 * L := by
    rw [← hG, hShift]
    have h1 := hSeg hN hNY (by dsimp [N]; linarith [Nat.lt_floor_add_one Y])
    have h2 := hSeg (hN.trans hNM) hMY (by dsimp [M]; linarith [Nat.lt_floor_add_one (2 * Y)])
    exact (norm_sub_le _ _).trans (by linarith)
  have hCoeff (m : ℕ) : 1 / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I) = f m := by
    rw [one_div]
    simp only [f, r, ofReal_natCast, cpow_neg]
  simp_rw [hCoeff]
  change ‖(∑ m ∈ Finset.Ioc N M, f m) - g‖ ≤ _
  have hSum : ‖(∑ m ∈ Finset.Ioc N M, f m) - g‖ ≤ ‖err‖ + 2 * L := by
    have he : (∑ m ∈ Finset.Ioc N M, f m) - g =
        err + ((∫ u in (N : ℝ)..(M : ℝ), f u) - g) := by dsimp only [err]; ring
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) hShiftBound)
  refine hSum.trans ?_
  calc
    _ ≤ 2 * (K * ((M : ℝ) - N)) + 2 * L := add_le_add hErr le_rfl
    _ ≤ 2 * (K * (4 * Z)) + 2 * L := by gcongr; dsimp [Z]; linarith
    _ = 8 * (1 + |t|) * L + 2 * L := by dsimp only [K]; field_simp; ring
    _ ≤ _ := by
      change _ ≤ 10 * (1 + |t|) * L
      nlinarith [mul_nonneg (abs_nonneg t) hL]

/-- The bounded Perron contour of the constant polynomial differs from the
continuous reference by at most the integrated quadrature error.
P0069 page 52 display 5.22. -/
theorem p04_discrete_reference_perron_error {Y T : ℝ} (hY : 2 ≤ Y) (hT : 0 ≤ T) :
    let s (t : ℝ) : ℂ := 1 / 2 - (t : ℂ) * I
    let g (t : ℝ) :=
      (exp (s t * (Real.log (2 * Y) : ℂ)) - exp (s t * (Real.log Y : ℂ))) / s t
    let p (t : ℝ) := ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      1 / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
    (∫ y in (Y / 2)..(3 * Y),
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
          (p t - g t) * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) ≤
      1800 * Y * T * (1 + T) ^ 2 / Real.pi := by
  intro s g p
  have hY0 : 0 < Y := by linarith
  have hOrd : -T ≤ T := by linarith
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hs0 (t : ℝ) : s t ≠ 0 := by
    intro h
    have he := congrArg re h
    simp [s] at he
  have hg : Continuous g := by
    exact (((hs.mul continuous_const).cexp).sub ((hs.mul continuous_const).cexp)).div hs hs0
  have hp : Continuous p := by
    refine continuous_finsetSum _ (fun m hm => ?_)
    have hm0 : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hmC)) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hmC h.1
  let K := 10 * (1 + T) * (Y / 2) ^ (-(1 / 2 : ℝ))
  have hPt (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : ‖p t - g t‖ ≤ K := by
    exact (p04_discrete_reference_spectral_error hY t).trans
      (mul_le_mul_of_nonneg_right (by linarith [abs_le.mpr ht]) (by positivity))
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hOrd
    (((hp.sub hg).norm.pow 2).intervalIntegrable (-T) T) (intervalIntegrable_const (c := K ^ 2))
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hPt t ht) 2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hSq : ((Y / 2) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) = 2 / Y := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (by positivity)]
    rw [show (-(1 / 2 : ℝ)) * 2 = -1 by norm_num, Real.rpow_neg_one]
    ring
  calc
    _ ≤ (9 * Y ^ 2 / (2 * Real.pi)) * ∫ t in (-T)..T, ‖p t - g t‖ ^ 2 :=
      p04_linear_perron_energy _ (hp.sub hg) hT hY0
    _ ≤ (9 * Y ^ 2 / (2 * Real.pi)) * ((T - -T) * K ^ 2) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ = _ := by
      dsimp only [K]
      rw [mul_pow, mul_pow, hSq]
      field_simp
      ring


/-- Counting the integers in the intersection of the right interval and a short
window differs from the clipped real length by at most one.
P0069 pages 51 and 52 display 5.22. -/
theorem p04_reference_window_count_error {Y y z : ℝ} (hY : 0 ≤ Y) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    let S := (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)
    |(S.card : ℝ) - max 0 (min (2 * Y) (y + y * z) - max Y y)| ≤ 1 := by
  classical
  intro S
  let a := max Y y
  let b := min (2 * Y) (y + y * z)
  let n := max (⌊Y⌋₊ + 1) ⌈y⌉₊
  let m := ⌊b⌋₊
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hS : S = Finset.Icc n m := by
    ext k
    simp only [S, n, m, b, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc,
      max_le_iff, ← Nat.succ_le_iff, Nat.ceil_le, Nat.le_floor_iff (show 0 ≤ 2 * Y by positivity),
      Nat.le_floor_iff hb, le_min_iff]
    tauto
  have han : a ≤ (n : ℝ) := by
    simp only [a, n, Nat.cast_max, Nat.cast_add, Nat.cast_one, max_le_iff]
    exact ⟨(Nat.lt_floor_add_one Y).le.trans (le_max_left _ _),
      (Nat.le_ceil y).trans (le_max_right _ _)⟩
  have hna : (n : ℝ) ≤ a + 1 := by
    simp only [n, Nat.cast_max, Nat.cast_add, Nat.cast_one, max_le_iff]
    have hYa : Y ≤ a := le_max_left _ _
    have hya : y ≤ a := le_max_right _ _
    exact ⟨by linarith [Nat.floor_le hY], by linarith [Nat.ceil_lt_add_one hy]⟩
  have hmb : (m : ℝ) ≤ b := Nat.floor_le hb
  have hbm : b < (m : ℝ) + 1 := Nat.lt_floor_add_one b
  rw [hS, Nat.card_Icc]
  change |((m + 1 - n : ℕ) : ℝ) - max 0 (b - a)| ≤ 1
  by_cases h : n ≤ m + 1
  · rw [Nat.cast_sub h]
    push_cast
    apply abs_le.mpr
    constructor
    · apply le_sub_iff_add_le.mpr
      rw [add_max]
      apply max_le
      · have hn : (n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast h
        linarith
      · linarith
    · linarith [le_max_right 0 (b - a)]
  · have hz' : m + 1 - n = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hz', Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (le_max_left _ _)]
    have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast (show m + 1 ≤ n by omega)
    exact max_le (by norm_num) (by linarith)

/-- The constant lattice reference has a rounding error of order Y and a
boundary error of order Y cubed times the cube of the relative width.
P0069 pages 51 and 52 display 5.22. -/
theorem p04_reference_window_count_energy {Y z : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) :
    let N (y : ℝ) := (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)
    let w := (Set.Icc Y (2 * Y)).indicator (fun y : ℝ => y * z)
    IntervalIntegrable (fun y => (N y - w y) ^ 2) volume (Y / 2) (3 * Y) ∧
      (∫ y in (Y / 2)..(3 * Y), (N y - w y) ^ 2) ≤ 5 * Y + 54 * Y ^ 3 * z ^ 3 := by
  classical
  intro N w
  let E := Set.Icc (Y / (1 + z)) Y ∪ Set.Icc (2 * Y / (1 + z)) (2 * Y)
  let d (y : ℝ) := max 0 (min (2 * Y) (y + y * z) - max Y y)
  let D := E.indicator (fun _ : ℝ => 18 * Y ^ 2 * z ^ 2)
  let J := Set.Icc (Y / 2) (3 * Y)
  have hE : MeasurableSet E := measurableSet_Icc.union measurableSet_Icc
  have hz1 : 0 < 1 + z := by linarith
  have hOrd : Y / 2 ≤ 3 * Y := by linarith
  have hPoint (y : ℝ) (hy : y ∈ J) : (N y - w y) ^ 2 ≤ 2 + D y := by
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hyz : 0 ≤ y * z := mul_nonneg hy0 hz
    have hd0 : 0 ≤ d y := le_max_left _ _
    have hdy : d y ≤ y * z := by
      refine max_le hyz ?_
      linarith [min_le_right (2 * Y) (y + y * z), le_max_right Y y]
    have hwy : 0 ≤ w y ∧ w y ≤ y * z := by
      by_cases h : y ∈ Set.Icc Y (2 * Y) <;> simp [w, h, hyz]
    have hr := p04_reference_window_count_error hY.le hy0 hz
    change |N y - d y| ≤ 1 at hr
    have hR := abs_le.mp hr
    by_cases h : y ∈ E
    · have hB : y * z ≤ 3 * Y * z := mul_le_mul_of_nonneg_right hy.2 hz
      have hAbs : |N y - w y| ≤ 1 + 3 * Y * z := by
        apply abs_le.mpr
        constructor <;> linarith [hR.1, hR.2, hwy.1, hwy.2]
      simp only [D, Set.indicator_of_mem h]
      have hS := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      rw [sq_abs] at hS
      nlinarith only [hS, sq_nonneg (1 - 3 * Y * z)]
    · have he : d y = w y := by
        by_cases hlow : y < Y
        · have hcut : y < Y / (1 + z) := by
            by_contra! hn
            exact h (Or.inl ⟨hn, hlow.le⟩)
          have hzcut := (lt_div_iff₀ hz1).mp hcut
          have hneg : min (2 * Y) (y + y * z) - max Y y ≤ 0 := by
            linarith [min_le_right (2 * Y) (y + y * z), le_max_left Y y]
          simp only [d, max_eq_left hneg, w, Set.indicator_of_notMem (fun hmem : y ∈ Set.Icc Y (2 * Y) => (not_le.mpr hlow) hmem.1)]
        · by_cases hhigh : 2 * Y < y
          · have hneg : min (2 * Y) (y + y * z) - max Y y ≤ 0 := by
              linarith [min_le_left (2 * Y) (y + y * z), le_max_right Y y]
            simp only [d, max_eq_left hneg, w, Set.indicator_of_notMem (fun hmem : y ∈ Set.Icc Y (2 * Y) => (not_le.mpr hhigh) hmem.2)]
          · have hmem : y ∈ Set.Icc Y (2 * Y) := ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩
            have hcut : y < 2 * Y / (1 + z) := by
              by_contra! hn
              exact h (Or.inr ⟨hn, hmem.2⟩)
            have hzcut := (lt_div_iff₀ hz1).mp hcut
            have hUpper : y + y * z ≤ 2 * Y := by linarith
            simp only [d, min_eq_right hUpper, max_eq_right hmem.1, w, Set.indicator_of_mem hmem,
              show y + y * z - y = y * z by ring, max_eq_right hyz]
      rw [he] at hr
      have hS := pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs] at hS
      simp only [D, Set.indicator_of_notMem h]
      linarith
  have hN : Measurable N := by
    have he : N = fun y => ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
        (Set.Icc ((m : ℝ) / (1 + z)) (m : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) y := by
      funext y
      have hCard (R : Finset ℕ) : (R.card : ℝ) = ∑ _ ∈ R, (1 : ℝ) := by simp
      simp only [N, hCard, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Set.indicator, Set.mem_Icc, div_le_iff₀ hz1]
      congr 1
      apply propext
      constructor
      · rintro ⟨h₁, h₂⟩
        exact ⟨by linarith, h₁⟩
      · rintro ⟨h₂, h₁⟩
        exact ⟨h₁, by linarith⟩
    rw [he]
    exact Finset.measurable_sum _ (fun m _ => measurable_const.indicator measurableSet_Icc)
  have hw : Measurable w := (measurable_id.mul_const z).indicator measurableSet_Icc
  have hDint : Integrable D := by
    have hFinite : volume E < ⊤ := measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top
    exact (integrableOn_const hFinite.ne).integrable_indicator hE
  have hSumInt := (intervalIntegrable_const (a := Y / 2) (b := 3 * Y) (μ := volume) (c := (2 : ℝ))).add
    (hDint.intervalIntegrable)
  have hInt : IntervalIntegrable (fun y => (N y - w y) ^ 2) volume (Y / 2) (3 * Y) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hOrd] at hSumInt ⊢
    apply Integrable.mono' hSumInt (((hN.sub hw).pow_const 2).aestronglyMeasurable)
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint y hy)
  have hMass : volume.real E ≤ 3 * Y * z := by
    have hStart : Y / (1 + z) ≤ Y := (div_le_iff₀ hz1).mpr (by nlinarith)
    have hEnd : 2 * Y / (1 + z) ≤ 2 * Y := (div_le_iff₀ hz1).mpr (by nlinarith)
    refine (measureReal_union_le _ _).trans ?_
    rw [Real.volume_real_Icc_of_le hStart, Real.volume_real_Icc_of_le hEnd]
    have hA := (div_le_iff₀ hz1).mpr (show Y * z ≤ (Y * z) * (1 + z) by
      nlinarith [mul_nonneg hY.le (sq_nonneg z)])
    have hB := (div_le_iff₀ hz1).mpr (show 2 * Y * z ≤ (2 * Y * z) * (1 + z) by
      nlinarith [mul_nonneg hY.le (sq_nonneg z)])
    have hEq₁ : Y - Y / (1 + z) = Y * z / (1 + z) := by field_simp; ring
    have hEq₂ : 2 * Y - 2 * Y / (1 + z) = 2 * Y * z / (1 + z) := by field_simp; ring
    linarith
  have hDall : (∫ y, D y) ≤ 54 * Y ^ 3 * z ^ 3 := by
    simp only [D, integral_indicator_const _ hE, smul_eq_mul]
    calc
      _ ≤ (3 * Y * z) * (18 * Y ^ 2 * z ^ 2) := mul_le_mul_of_nonneg_right hMass (by positivity)
      _ = _ := by ring
  have hDwindow : (∫ y in (Y / 2)..(3 * Y), D y) ≤ ∫ y, D y := by
    rw [intervalIntegral.integral_of_le hOrd]
    refine setIntegral_le_integral hDint (Filter.Eventually.of_forall (fun y => ?_))
    by_cases h : y ∈ E
    · simp only [D, Set.indicator_of_mem h]
      positivity
    · simp [D, h]
  refine ⟨hInt, ?_⟩
  have hUpper := intervalIntegral.integral_mono_on hOrd hInt hSumInt hPoint
  rw [intervalIntegral.integral_add intervalIntegrable_const hDint.intervalIntegrable,
    intervalIntegral.integral_const, smul_eq_mul] at hUpper
  linarith


/-- The constant discrete Perron contour has a square error bounded by the
mesh, frequency truncation and endpoint contributions for the real window.
P0069 pages 51 and 52 display 5.22. -/
theorem p04_constant_reference_perron_window_error {Y T z : ℝ}
    (hY : 2 ≤ Y) (hT : 0 < T) (hz : 0 ≤ z) :
    let p (t : ℝ) := ∑ m ∈ Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊,
      1 / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
    let N (y : ℝ) := (((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
      (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℂ)
    let F (y : ℝ) := (z : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
      p t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) - N y
    IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) ∧
      (∫ y in (Y / 2)..(3 * Y), ‖F y‖ ^ 2) ≤
        3 * (z ^ 2 * (1800 * Y * T * (1 + T) ^ 2 / Real.pi + 54 * Y ^ 3 / (Real.pi * T)) +
          (5 * Y + 54 * Y ^ 3 * z ^ 3)) := by
  classical
  intro p N F
  let s (t : ℝ) : ℂ := 1 / 2 - (t : ℂ) * I
  let g (t : ℝ) :=
    (exp (s t * (Real.log (2 * Y) : ℂ)) - exp (s t * (Real.log Y : ℂ))) / s t
  let H (f : ℝ → ℂ) (y : ℝ) := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t in (-T)..T,
    f t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)
  let w := (Set.Icc Y (2 * Y)).indicator (fun y : ℝ => (y : ℂ))
  let A (y : ℝ) := (z : ℂ) * H (p - g) y
  let B (y : ℝ) := (z : ℂ) * (H g y - w y)
  let C (y : ℝ) := (z : ℂ) * w y - N y
  let J := Set.Icc (Y / 2) (3 * Y)
  have hY0 : 0 < Y := by linarith
  have hOrd : Y / 2 ≤ 3 * Y := by linarith
  have hs : Continuous s := by dsimp [s]; fun_prop
  have hs0 (t : ℝ) : s t ≠ 0 := by
    intro h
    have he := congrArg re h
    simp [s] at he
  have hg : Continuous g :=
    (((hs.mul continuous_const).cexp).sub ((hs.mul continuous_const).cexp)).div hs hs0
  have hp : Continuous p := by
    refine continuous_finsetSum _ (fun m hm => ?_)
    have hm0 : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp hm).1
    have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl hmC)) (fun t => ?_)
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => hmC h.1
  have hH (f : ℝ → ℂ) (hf : Continuous f) : ContinuousOn (H f) J :=
    p04_linear_perron_continuousOn f hf (by positivity)
  have hL (y : ℝ) (hy : y ∈ J) : F y = A y + B y + C y := by
    have hy0 : 0 < y := (show 0 < Y / 2 by positivity).trans_le hy.1
    have hCpow : Continuous (fun t : ℝ => (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hy0.ne'))
    have hi (f : ℝ → ℂ) (hf : Continuous f) :
        IntervalIntegrable (fun t => f t * (y : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I))
          volume (-T) T := (hf.mul hCpow).intervalIntegrable _ _
    have hSub : H (p - g) y = H p y - H g y := by
      dsimp only [H, Pi.sub_apply]
      simp only [sub_mul]
      rw [intervalIntegral.integral_sub (hi p hp) (hi g hg), mul_sub]
    dsimp only [F, A, B, C]
    change (z : ℂ) * H p y - N y = _
    rw [hSub]
    ring
  have hAInt : IntervalIntegrable (fun y => ‖A y‖ ^ 2) volume (Y / 2) (3 * Y) :=
    ((continuousOn_const.mul (hH _ (hp.sub hg))).norm.pow 2).intervalIntegrable_of_Icc hOrd
  have hBInt : IntervalIntegrable (fun y => ‖B y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    have hWmeas : AEStronglyMeasurable w (volume.restrict J) :=
      (Complex.continuous_ofReal.measurable.indicator measurableSet_Icc).aestronglyMeasurable
    have hMeas : AEStronglyMeasurable B (volume.restrict J) :=
      aestronglyMeasurable_const.mul (((hH g hg).aestronglyMeasurable measurableSet_Icc).sub hWmeas)
    have hCont : ContinuousOn (fun y => 2 * z ^ 2 * ‖H g y‖ ^ 2 + 2 * z ^ 2 * (3 * Y) ^ 2) J :=
      (continuousOn_const.mul ((hH g hg).norm.pow 2)).add continuousOn_const
    have hDom := hCont.intervalIntegrable_of_Icc (μ := volume) hOrd
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hOrd] at hDom ⊢
    refine Integrable.mono' hDom ((continuous_pow 2).comp_aestronglyMeasurable hMeas.norm) ?_
    refine ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => ?_)
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hwy : ‖w y‖ ≤ 3 * Y := by
      by_cases hw : y ∈ Set.Icc Y (2 * Y)
      · simpa [w, hw, abs_of_nonneg hy0] using hy.2
      · simp [w, hw, hY0.le]
    have hNorm := norm_sub_le (H g y) (w y)
    have hSq := pow_le_pow_left₀ (norm_nonneg _) (hNorm.trans (add_le_add le_rfl hwy)) 2
    rw [Real.norm_of_nonneg (sq_nonneg _), show B y = (z : ℂ) * (H g y - w y) by rfl,
      norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hz, mul_pow]
    have hBnd : ‖H g y - w y‖ ^ 2 ≤ 2 * ‖H g y‖ ^ 2 + 2 * (3 * Y) ^ 2 :=
      hSq.trans (by nlinarith only [sq_nonneg (‖H g y‖ - 3 * Y)])
    calc
      _ ≤ z ^ 2 * (2 * ‖H g y‖ ^ 2 + 2 * (3 * Y) ^ 2) :=
        mul_le_mul_of_nonneg_left hBnd (sq_nonneg z)
      _ = _ := by ring
  have hCount := p04_reference_window_count_energy hY0 hz
  have hCeq (y : ℝ) : ‖C y‖ ^ 2 =
      (((((Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
        (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z)).card : ℝ)) -
          (Set.Icc Y (2 * Y)).indicator (fun u : ℝ => u * z) y) ^ 2 := by
    by_cases hy : y ∈ Set.Icc Y (2 * Y)
    · simp only [C, w, N, Set.indicator_of_mem hy, ← ofReal_natCast, ← ofReal_mul,
        ← ofReal_sub, norm_real, Real.norm_eq_abs, sq_abs]
      ring
    · simp only [C, w, N, Set.indicator_of_notMem hy, mul_zero, zero_sub, norm_neg,
        ← ofReal_natCast, norm_real, Real.norm_eq_abs, sq_abs, sub_zero]
  have hCInt : IntervalIntegrable (fun y => ‖C y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    simp only [hCeq]
    exact hCount.1
  have hAs : (∫ y in (Y / 2)..(3 * Y), ‖A y‖ ^ 2) ≤
      z ^ 2 * (1800 * Y * T * (1 + T) ^ 2 / Real.pi) := by
    simp only [A, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hz, mul_pow,
      intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (p04_discrete_reference_perron_error hY hT.le) (sq_nonneg z)
  have hBs : (∫ y in (Y / 2)..(3 * Y), ‖B y‖ ^ 2) ≤ z ^ 2 * (54 * Y ^ 3 / (Real.pi * T)) := by
    simp only [B, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hz, mul_pow,
      intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (p04_continuous_reference_error hY0 hT) (sq_nonneg z)
  have hCs : (∫ y in (Y / 2)..(3 * Y), ‖C y‖ ^ 2) ≤ 5 * Y + 54 * Y ^ 3 * z ^ 3 := by
    simp only [hCeq]
    exact hCount.2
  have hDom := ((hAInt.const_mul 3).add (hBInt.const_mul 3)).add (hCInt.const_mul 3)
  have hPoint (y : ℝ) (hy : y ∈ J) : ‖F y‖ ^ 2 ≤
      3 * ‖A y‖ ^ 2 + 3 * ‖B y‖ ^ 2 + 3 * ‖C y‖ ^ 2 := by
    rw [hL y hy]
    have h := (norm_add_le (A y + B y) (C y)).trans (add_le_add (norm_add_le (A y) (B y)) le_rfl)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    nlinarith only [sq_nonneg (‖A y‖ - ‖B y‖), sq_nonneg (‖B y‖ - ‖C y‖),
      sq_nonneg (‖A y‖ - ‖C y‖)]
  have hFInt : IntervalIntegrable (fun y => ‖F y‖ ^ 2) volume (Y / 2) (3 * Y) := by
    have hNmeas : Measurable N := by
      have he : N = fun y => ∑ m ∈ (Finset.Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z), (1 : ℂ) := by
        funext y
        simp [N]
      rw [he]
      exact Task308.window_sum_measurable _ (fun _ => (1 : ℂ)) z
    have hMeasF : AEStronglyMeasurable F (volume.restrict J) :=
      (aestronglyMeasurable_const.mul ((hH p hp).aestronglyMeasurable measurableSet_Icc)).sub
        hNmeas.aestronglyMeasurable
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hOrd] at hDom ⊢
    refine Integrable.mono' hDom ((continuous_pow 2).comp_aestronglyMeasurable hMeasF.norm) ?_
    exact ae_restrict_of_forall_mem measurableSet_Icc (fun y hy => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hPoint y hy)
  refine ⟨hFInt, ?_⟩
  have hIntegral := intervalIntegral.integral_mono_on hOrd hFInt hDom hPoint
  rw [intervalIntegral.integral_add ((hAInt.const_mul 3).add (hBInt.const_mul 3)) (hCInt.const_mul 3),
    intervalIntegral.integral_add (hAInt.const_mul 3) (hBInt.const_mul 3),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hIntegral
  calc
    _ ≤ _ := hIntegral
    _ ≤ 3 * (z ^ 2 * (1800 * Y * T * (1 + T) ^ 2 / Real.pi)) +
        3 * (z ^ 2 * (54 * Y ^ 3 / (Real.pi * T))) + 3 * (5 * Y + 54 * Y ^ 3 * z ^ 3) := by
      gcongr
    _ = _ := by ring


end LeanLab.BHP1997.DecompC165d
