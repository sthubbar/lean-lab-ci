/-
Rosser 1941 pages 223 and 224, Theorem 19 proof.
Backlund 1918 pages 354 to 360, before the paired zero mass estimate.
The change in argument gives distinct real zeros of the powered auxiliary function.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.BacklundArgument834
import LeanLab.HelfgottMajor.BookEulerArgument756
import LeanLab.RamareSaouter2003.Decomp419b

namespace LeanLab.KadiriLumley2014.Task834

open Complex MeasureTheory Set
open scoped Interval

/-- Rosser page 223. A continuous real phase with a change of at least
k times pi crosses k distinct half-integer multiples of pi. -/
private theorem phase_interval_crossings {a b : ℝ} (hab : a ≤ b) {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc a b)) {k : ℕ}
    (hGap : (k : ℝ) * Real.pi ≤ |θ b - θ a|) :
    ∃ f : Fin k ↪ ℝ, ∀ i, f i ∈ Icc a b ∧ Real.cos (θ (f i)) = 0 := by
  classical
  let l := min (θ a) (θ b)
  let u := max (θ a) (θ b)
  let n : ℤ := ⌈l / Real.pi - 1 / 2⌉
  let y (i : Fin k) : ℝ := Real.pi / 2 + (n + (i.val : ℤ) : ℤ) * Real.pi
  have hWidth : (k : ℝ) * Real.pi ≤ u - l := by
    rcases le_total (θ a) (θ b) with h | h
    · simpa [l, u, min_eq_left h, max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)] using hGap
    · simpa [l, u, min_eq_right h, max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub] using hGap
  have hl : l ≤ Real.pi / 2 + (n : ℝ) * Real.pi := by
    have h := (div_le_iff₀ Real.pi_pos).mp (by
      have hh : l / Real.pi - 1 / 2 ≤ (n : ℝ) := Int.le_ceil _
      linarith : l / Real.pi ≤ (n : ℝ) + 1 / 2)
    linarith
  have hu : Real.pi / 2 + (n : ℝ) * Real.pi < l + Real.pi := by
    have h := (lt_div_iff₀ Real.pi_pos).mp (by
      have hh : (n : ℝ) < l / Real.pi - 1 / 2 + 1 := Int.ceil_lt_add_one _
      linarith : (n : ℝ) - 1 / 2 < l / Real.pi)
    linarith
  have hImage : Icc l u ⊆ θ '' Icc a b := by
    have h := intermediate_value_uIcc (by rwa [uIcc_of_le hab] : ContinuousOn θ [[a,b]])
    rw [uIcc_of_le hab] at h
    exact h
  have hCross (i : Fin k) : ∃ x ∈ Icc a b, θ x = y i := by
    have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hi0 : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    apply hImage
    change l ≤ y i ∧ y i ≤ u
    dsimp [y]
    push_cast
    refine ⟨?_, ?_⟩
    · linarith [mul_nonneg hi0 Real.pi_pos.le]
    · linarith [mul_le_mul_of_nonneg_right hi Real.pi_pos.le]
  choose x hx hxy using hCross
  have hinj : Function.Injective x := by
    intro i j hij
    have he := (hxy i).symm.trans ((congrArg θ hij).trans (hxy j))
    apply Fin.ext
    have h := mul_right_cancel₀ Real.pi_ne_zero (show (i.val : ℝ) * Real.pi = (j.val : ℝ) * Real.pi by
      dsimp [y] at he
      push_cast at he
      linarith)
    exact_mod_cast h
  refine ⟨⟨x, hinj⟩, fun i => ⟨hx i, ?_⟩⟩
  change Real.cos (θ (x i)) = 0
  rw [hxy]
  simp only [y, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]

/-- Rosser page 223. Along a segment where the logarithmic derivative
is continuous, its integral lifts the nonzero complex phase. -/
private theorem integrate_horizontal_log_derivative {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℂ}
    (hg : ∀ x ∈ Icc a b, ContinuousAt g x) (hm : Measurable g)
    (hOde : ∀ x ∈ Icc a b, HasDerivAt f (g x * f x) x) :
    ContinuousOn (fun x => ∫ t in b..x, g t) (Icc a b) ∧
      ∀ x ∈ Icc a b, f x = f b * Complex.exp (∫ t in b..x, g t) := by
  let F (x : ℝ) := ∫ t in b..x, g t
  have hdF (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt F (g x) x := by
    have hpre : ContinuousOn g (Icc a b) := fun y hy => (hg y hy).continuousWithinAt
    have hsub : [[b, x]] ⊆ Icc a b := by
      rw [uIcc_of_ge hx.2]
      exact Icc_subset_Icc_left hx.1
    exact intervalIntegral.integral_hasDerivAt_right
      ((hpre.mono hsub).intervalIntegrable) hm.aestronglyMeasurable.stronglyMeasurableAtFilter (hg x hx)
  refine ⟨fun x hx => (hdF x hx).continuousAt.continuousWithinAt, ?_⟩
  let k (x : ℝ) := f x * Complex.exp (-F x)
  have hdk (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt k 0 x := by
    have h := (hOde x hx).mul ((hdF x hx).neg.cexp)
    change HasDerivAt k _ x at h
    convert h using 1
    ring
  intro x hx
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := k) (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun t ht => (hdk t ht).hasDerivWithinAt) (fun _ _ => by simp)
    (right_mem_Icc.mpr hab) hx
  have he : k x = k b := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using h) (norm_nonneg _)))
  calc
    f x = k x * Complex.exp (F x) := by
      dsimp [k]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f b * Complex.exp (F x) := by rw [he]; simp [k, F]

/-- Rosser pages 223 and 224. Away from ordinates, the horizontal
argument variation produces distinct real zeros of the powered real part. -/
theorem horizontal_zeta_power_crossings {a b T : ℝ} (hab : a ≤ b) (hT : T ≠ 0)
    (hNz : ∀ x ∈ Icc a b, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    {k N : ℕ}
    (hGap : (k : ℝ) * Real.pi ≤ (N : ℝ) *
      |(∫ t in a..b, logDeriv riemannZeta ((t : ℂ) + (T : ℂ) * I)).im|) :
    ∃ f : Fin k ↪ ℝ, ∀ i, f i ∈ Icc a b ∧
      (riemannZeta ((f i : ℂ) + (T : ℂ) * I) ^ N).re = 0 := by
  let z (x : ℝ) : ℂ := (x : ℂ) + (T : ℂ) * I
  let f (x : ℝ) := riemannZeta (z x)
  let g (x : ℝ) := logDeriv riemannZeta (z x)
  have hz (x : ℝ) : z x ≠ 1 := by
    intro he
    apply hT
    simpa [z] using congrArg Complex.im he
  have hcZ : Continuous z := by dsimp [z]; fun_prop
  have hf' (x : ℝ) : HasDerivAt f (deriv riemannZeta (z x)) x := by
    have hx : HasDerivAt z 1 x := by
      simpa [z] using ((hasDerivAt_id x).ofReal_comp).add_const ((T : ℂ) * I)
    simpa only [f, Function.comp_def, one_smul] using
      ((differentiableAt_riemannZeta (hz x)).hasDerivAt.scomp x hx)
  have hg (x : ℝ) (hx : x ∈ Icc a b) : ContinuousAt g x := by
    have hA := analyticOn_riemannZeta (z x) (hz x)
    simpa only [g, logDeriv_apply, Function.comp_def, Pi.div_apply] using
      ((hA.deriv.continuousAt).div hA.continuousAt (hNz x hx)).comp (hcZ.continuousAt (x := x))
  have hm : Measurable g := by
    simp only [g, logDeriv_apply]
    exact ((measurable_deriv riemannZeta).comp hcZ.measurable).div
      ((continuous_iff_continuousAt.mpr (fun x => (hf' x).continuousAt)).measurable)
  obtain ⟨hcont, hidentity⟩ := integrate_horizontal_log_derivative hab hg hm (fun x hx => by
    have h := hf' x
    change HasDerivAt f (logDeriv riemannZeta (z x) * riemannZeta (z x)) x
    rwa [logDeriv_apply, div_mul_cancel₀ _ (hNz x hx)])
  let F (x : ℝ) := ∫ t in b..x, g t
  let θ (x : ℝ) : ℝ := (N : ℝ) * ((f b).arg + (F x).im)
  have hθ : ContinuousOn θ (Icc a b) :=
    (continuousOn_const.add (Complex.continuous_im.comp_continuousOn hcont)).const_mul _
  have hFa : F a = -(∫ t in a..b, g t) := intervalIntegral.integral_symm a b
  have hFb : F b = 0 := by simp [F]
  have hΘ : θ b - θ a = (N : ℝ) * (∫ t in a..b, g t).im := by
    dsimp only [θ]
    rw [hFa, hFb, Complex.neg_im, Complex.zero_im]
    ring
  obtain ⟨cross, hcross⟩ := phase_interval_crossings hab hθ (k := k) (by
    rw [hΘ, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hGap)
  refine ⟨cross, fun i => ⟨(hcross i).1, ?_⟩⟩
  let x := cross i
  have he : f x = ((‖f b‖ * Real.exp (F x).re : ℝ) : ℂ) *
      Complex.exp ((((f b).arg + (F x).im : ℝ) : ℂ) * I) := by
    have hP : f b = (‖f b‖ : ℂ) * Complex.exp ((f b).arg * I) :=
      (Complex.norm_mul_exp_arg_mul_I (f b)).symm
    have hF : Complex.exp (F x) = (Real.exp (F x).re : ℂ) *
        Complex.exp (((F x).im : ℂ) * I) := by
      conv_lhs => rw [← Complex.re_add_im (F x)]
      rw [Complex.exp_add, ← Complex.ofReal_exp]
    have ha : Complex.exp ((((f b).arg + (F x).im : ℝ) : ℂ) * I) =
        Complex.exp ((f b).arg * I) * Complex.exp ((F x).im * I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [ha, Complex.ofReal_mul]
    calc
      f x = f b * Complex.exp (F x) := hidentity x (hcross i).1
      _ = _ := by
        conv_lhs => rw [hF, hP]
        ring
  change (f x ^ N).re = 0
  rw [he, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
    Real.exp_zero, one_mul]
  change _ * Real.cos (θ x) = 0
  rw [(hcross i).2, mul_zero]


/-- Rosser pages 223 and 224. An upper bound on the real zero count
of the powered function bounds the horizontal argument variation. -/
theorem horizontal_zeta_argument_lt_card {a b T : ℝ} (hab : a ≤ b) (hT : T ≠ 0)
    (hNz : ∀ x ∈ Icc a b, riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0)
    (N : ℕ) (s : Finset ℝ)
    (hCover : ∀ x ∈ Icc a b, (riemannZeta ((x : ℂ) + (T : ℂ) * I) ^ N).re = 0 → x ∈ s) :
    (N : ℝ) * |(∫ t in a..b, logDeriv riemannZeta ((t : ℂ) + (T : ℂ) * I)).im| <
      ((s.card : ℝ) + 1) * Real.pi := by
  classical
  by_contra! h
  have hh : ((s.card + 1 : ℕ) : ℝ) * Real.pi ≤ (N : ℝ) *
      |(∫ t in a..b, logDeriv riemannZeta ((t : ℂ) + (T : ℂ) * I)).im| := by exact_mod_cast h
  obtain ⟨f, hf⟩ := horizontal_zeta_power_crossings hab hT hNz hh
  let w := (Finset.univ : Finset (Fin (s.card + 1))).image f
  have hw : w ⊆ s := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hCover _ (hf i).1 (hf i).2
  have hCard : w.card = s.card + 1 := by
    simp [w, Finset.card_image_of_injective _ f.injective]
  exact (Nat.not_succ_le_self _) (by simpa only [hCard] using Finset.card_le_card hw)

/-- Rosser pages 223 and 224. The Euler product and the real zero count
of the powered horizontal function bound the full Backlund argument. -/
theorem backlund_argument_lt_power_zero_count {b T : ℝ} (hb : 1 < b) (hT : T ≠ 0)
    (hOff : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T)
    {N : ℕ} (hN : 0 < N) (s : Finset ℝ)
    (hCover : ∀ x ∈ Icc (1 / 2 : ℝ) b,
      (riemannZeta ((x : ℂ) + (T : ℂ) * I) ^ N).re = 0 → x ∈ s) :
    |LeanLab.HelfgottMajor.BookZeroS1127.zetaS T| <
      Real.log (riemannZeta (b : ℂ)).re / Real.pi + ((s.card : ℝ) + 1) / N := by
  let f (t : ℝ) := logDeriv riemannZeta ((t : ℂ) + (T : ℂ) * I)
  let V := ∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I
  have hNZ (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) b) :
      riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
    rcases lt_or_ge x 1 with hh | hh
    · intro h
      have hp : 0 < x := by linarith [hx.1]
      exact hOff _ h (by simpa using hp) (by simpa using hh) (by simp)
    · exact riemannZeta_ne_zero_of_one_le_re (by simpa using hh)
  have ha : (1 / 2 : ℝ) ≤ b := by linarith
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hH := horizontal_zeta_argument_lt_card ha hT hNZ N s hCover
  have hRight := LeanLab.HelfgottMajor.BookEulerArgument756.zeta_right_argument hb T
  have hF (x : ℝ) (hx : 1 / 2 ≤ x) : ContinuousAt f x := by
    have hX : ((x : ℂ) + (T : ℂ) * I) ≠ 1 := by
      intro h
      apply hT
      simpa using congrArg Complex.im h
    have hA : AnalyticAt ℂ riemannZeta ((x : ℂ) + (T : ℂ) * I) := analyticOn_riemannZeta _ hX
    have hZ : riemannZeta ((x : ℂ) + (T : ℂ) * I) ≠ 0 := by
      rcases lt_or_ge x 1 with hh | hh
      · intro h
        have hp : 0 < x := by linarith
        exact hOff _ h (by simpa using hp) (by simpa using hh) (by simp)
      · exact riemannZeta_ne_zero_of_one_le_re (by simpa using hh)
    have hpath : ContinuousAt (fun t : ℝ => (t : ℂ) + (T : ℂ) * I) x := by fun_prop
    have hquot : ContinuousAt (fun w : ℂ => deriv riemannZeta w / riemannZeta w)
        ((x : ℂ) + (T : ℂ) * I) := (hA.deriv.continuousAt).div hA.continuousAt hZ
    simpa only [f, logDeriv_apply, Function.comp_def] using hquot.comp (x := x) hpath
  have hi₁ : IntervalIntegrable f volume (1 / 2) b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha]
    exact fun x hx => (hF x hx.1).continuousWithinAt
  have hi₂ : IntervalIntegrable f volume b 2 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    apply ContinuousAt.continuousWithinAt
    exact (le_min ha (by norm_num)).trans hx.1
      |> hF x
  have hSplit : (∫ t in (1 / 2 : ℝ)..2, f t) =
      (∫ t in (1 / 2 : ℝ)..b, f t) + (∫ t in b..2, f t) :=
    (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm
  change |(V - ∫ t in (1 / 2 : ℝ)..2, f t).im / Real.pi| < _
  rw [hSplit, abs_div, abs_of_pos Real.pi_pos]
  have hTriangle : |(V - ((∫ t in (1 / 2 : ℝ)..b, f t) + (∫ t in b..2, f t))).im| ≤
      |(V - ∫ t in b..2, f t).im| + |(∫ t in (1 / 2 : ℝ)..b, f t).im| := by
    simp only [Complex.sub_im, Complex.add_im]
    rw [show V.im - ((∫ t in (1 / 2 : ℝ)..b, f t).im + (∫ t in b..2, f t).im) =
      (V.im - (∫ t in b..2, f t).im) - (∫ t in (1 / 2 : ℝ)..b, f t).im by ring]
    exact abs_sub _ _
  have hH' : |(∫ t in (1 / 2 : ℝ)..b, f t).im| <
      ((s.card : ℝ) + 1) * Real.pi / N := (lt_div_iff₀ hN').mpr (by simpa [f, mul_comm] using hH)
  apply (div_lt_iff₀ Real.pi_pos).mpr
  calc
    _ ≤ _ := hTriangle
    _ < Real.log (riemannZeta (b : ℂ)).re + ((s.card : ℝ) + 1) * Real.pi / N :=
      add_lt_add_of_le_of_lt hRight hH'
    _ = _ := by field_simp [Real.pi_ne_zero, hN'.ne']


open LeanLab.RamareSaouter2003.Decomp359g (poweredZeta)

/-- Rosser pages 223 and 224. Jensen's inequality bounds the full
Backlund argument from the powered zeros without pairing them. -/
theorem backlund_argument_lt_unpaired_jensen {T M : ℝ} (hT : 1400 ≤ T)
    (hOff : ∀ z : ℂ, riemannZeta z = 0 → 0 < z.re → z.re < 1 → z.im ≠ T)
    {N : ℕ} (hN : 0 < N) (hG : poweredZeta T N 0 ≠ 0) (hM : 1 ≤ M)
    (hBound : ∀ z ∈ Metric.sphere 0 |(1.32 : ℝ)|, ‖poweredZeta T N z‖ ≤ M) :
    |LeanLab.HelfgottMajor.BookZeroS1127.zetaS T| <
      Real.log (riemannZeta (5 / 4 : ℂ)).re / Real.pi +
        (Real.log (M / ‖poweredZeta T N 0‖) / Real.log (1.32 / (3 / 4)) + 1) / N := by
  classical
  let G := poweredZeta T N
  let U := Metric.closedBall (0 : ℂ) |(3 / 4 : ℝ)|
  let D := MeromorphicOn.divisor G U
  have hA := LeanLab.RamareSaouter2003.Decomp419b.powered_analytic T hT N
  have hAU : AnalyticOnNhd ℂ G U :=
    hA.mono (Metric.closedBall_subset_closedBall (by norm_num))
  have hU : IsCompact U := isCompact_closedBall _ _
  let K := (D.finiteSupport hU).toFinset
  let s := K.image (fun z : ℂ => z.re + 5 / 4)
  have hs (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) (5 / 4 : ℝ))
      (hzero : (riemannZeta ((x : ℂ) + (T : ℂ) * I) ^ N).re = 0) : x ∈ s := by
    let z : ℂ := ((x - 5 / 4 : ℝ) : ℂ)
    have hz : z ∈ U := by
      change z ∈ Metric.closedBall (0 : ℂ) |(3 / 4 : ℝ)|
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_le]
      norm_num
      constructor <;> linarith [hx.1, hx.2]
    have hGz : G z = 0 := by
      let w : ℂ := riemannZeta ((x : ℂ) + (T : ℂ) * I) ^ N
      have hw : riemannZeta ((x : ℂ) - (T : ℂ) * I) ^ N = starRingEnd ℂ w := by
        rw [show (x : ℂ) - (T : ℂ) * I = starRingEnd ℂ ((x : ℂ) + (T : ℂ) * I) by
          simp [sub_eq_add_neg] ]
        rw [riemannZeta_conj]
        simp [w]
      have hPair : (w + starRingEnd ℂ w) / 2 = (w.re : ℂ) := by
        apply Complex.ext <;> simp
      have hz' : z + (5 / 4 : ℂ) = (x : ℂ) := by dsimp [z]; push_cast; ring
      unfold G poweredZeta
      rw [hz', hw]
      change (w + starRingEnd ℂ w) / 2 = _
      rw [hPair, show w.re = 0 from hzero, Complex.ofReal_zero]
    have ht0 : analyticOrderAt G 0 = 0 :=
      (hAU 0 (Metric.mem_closedBall_self (by positivity))).analyticOrderAt_eq_zero.mpr hG
    have htop : analyticOrderAt G z ≠ ⊤ :=
      hAU.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall _ _).isPreconnected
        (Metric.mem_closedBall_self (by positivity)) hz (by rw [ht0]; simp)
    have hOrd : analyticOrderAt G z ≠ 0 :=
      (hAU z hz).analyticOrderAt_ne_zero.mpr hGz
    have hSupp : z ∈ Function.support D := by
      change D z ≠ 0
      dsimp [D]
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hAU hz]
      lift analyticOrderAt G z to ℕ using htop with n hn
      have hn0 : n ≠ 0 := fun he => hOrd (by simp [he])
      simp [hn0]
    exact Finset.mem_image.mpr ⟨z, (Set.Finite.mem_toFinset _).mpr hSupp,
      by simp [z]⟩
  have hCard : (s.card : ℝ) ≤ ((∑ᶠ z, D z) : ℤ) := by
    have h₁ : s.card ≤ K.card := Finset.card_image_le
    have h₂ : (K.card : ℤ) ≤ ∑ z ∈ K, D z := by
      calc
        _ = ∑ _ ∈ K, (1 : ℤ) := by simp
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro z hz
          have hmem := (Set.Finite.mem_toFinset _).mp hz
          have hd : 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg hAU z
          have hn : D z ≠ 0 := hmem
          omega
    have hsum : (∑ᶠ z, D z) = ∑ z ∈ K, D z := by
      rw [finsum_eq_sum_of_support_subset (s := K)]
      exact fun z hz => (Set.Finite.mem_toFinset _).mpr hz
    exact_mod_cast (show (s.card : ℤ) ≤ ∑ᶠ z, D z by rw [hsum]; exact (by exact_mod_cast h₁ : (s.card : ℤ) ≤ K.card).trans h₂)
  have hJ := hA.sum_divisor_le (r := 3 / 4) (by norm_num) (by norm_num) hM hG hBound
  have hSt := backlund_argument_lt_power_zero_count (b := 5 / 4) (by norm_num)
    (by linarith : T ≠ 0) hOff hN s hs
  norm_num at hSt hJ ⊢
  refine hSt.trans_le ?_
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add (hCard.trans hJ) le_rfl) hp.le)

end LeanLab.KadiriLumley2014.Task834
