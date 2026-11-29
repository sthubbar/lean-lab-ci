import LeanLab.BhowmikGrimmelt2026.Decomp515a

/-!
Hardy, Sur les zéros de la fonction ζ de Riemann, Comptes rendus 158, pages 1012 to 1014.
This supplies a high zero for the Gaussian counting test of P0014 display 4.35.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Task733

open Real Filter MeasureTheory Set LeanLab.BhowmikGrimmelt2026
open scoped Topology

/-- Hardy 1914, page 1014, displays 5 and 6. A positive tail dominates the fixed compact
initial interval in all sufficiently high even moments. The comparison is uniform in the
Laplace weight parameter over a bounded positive interval. -/
theorem eventually_even_moment_nonneg_of_pos_tail {f : ℝ → ℝ} (hf : Continuous f)
    {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (hpos : ∀ t > a, 0 < f t)
    (hint : ∀ (p : ℕ) (α : ℝ), 0 < α → α < A →
      IntegrableOn (fun t : ℝ => (exp (α * t) + exp (-α * t)) * t ^ (2 * p) * f t) (Ioi 0)) :
    ∀ᶠ p : ℕ in atTop, ∀ (α : ℝ), 0 < α → α < A →
      0 ≤ ∫ t in Ioi (0 : ℝ), (exp (α * t) + exp (-α * t)) * t ^ (2 * p) * f t := by
  let b := a + 1
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a < b := by dsimp [b]; linarith
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha.le)
    hf.abs.continuousOn
  have hmax' (t : ℝ) (ht : t ∈ Icc 0 a) : |f t| ≤ |f u| := hmax ht
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show b ≤ b + 1 by linarith)) hf.continuousOn
  have hvpos : 0 < f v := hpos _ (hab.trans_le hv.1)
  have hmin' (t : ℝ) (ht : t ∈ Icc b (b + 1)) : f v ≤ f t := hmin ht
  let C := 2 * exp (A * a) * |f u|
  let r := (a / b) ^ 2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have hr : a / b < 1 := (div_lt_one hb).mpr hab
    have hr' : 0 ≤ a / b := div_nonneg ha.le hb.le
    dsimp [r]
    nlinarith [mul_nonneg hr' (show 0 ≤ 1 - a / b by linarith)]
  have hlim : Tendsto (fun p : ℕ => (a * C) * r ^ p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (a * C)
  filter_upwards [hlim.eventually (eventually_lt_nhds hvpos)] with p hp
  intro α hα hαA
  let g : ℝ → ℝ := fun t => (exp (α * t) + exp (-α * t)) * (t / b) ^ (2 * p) * f t
  have hg_eq (t : ℝ) :
      g t = (b ^ (2 * p))⁻¹ * ((exp (α * t) + exp (-α * t)) * t ^ (2 * p) * f t) := by
    simp only [g, div_eq_mul_inv]
    ring
  have hgi : IntegrableOn g (Ioi 0) := by
    rw [show g = _ from funext hg_eq]
    exact (hint p α hα hαA).const_mul ((b ^ (2 * p))⁻¹)
  have hgsmall : IntegrableOn g (Ioc 0 a) := hgi.mono_set (fun _ ht => ht.1)
  have hgtail : IntegrableOn g (Ioi a) :=
    hgi.mono_set (fun _ ht => ha.trans ht)
  have hcsmall : IntegrableOn (fun _ : ℝ => -(C * r ^ p)) (Ioc 0 a) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hsmall : -(a * C * r ^ p) ≤ ∫ t in Ioc 0 a, g t := by
    have hm := setIntegral_mono_on hcsmall hgsmall measurableSet_Ioc
      (g := g) (fun t ht => ?_)
    · simpa [setIntegral_const, Real.volume_real_Ioc_of_le ha.le, smul_eq_mul, mul_assoc] using hm
    · have ht0 : 0 ≤ t := ht.1.le
      have ht' : t ∈ Icc 0 a := ⟨ht0, ht.2⟩
      have hwp : exp (α * t) + exp (-α * t) ≤ 2 * exp (A * a) := by
        have he1 := exp_le_exp.mpr (show α * t ≤ A * a by gcongr; exact ht.2)
        have he2 := exp_le_exp.mpr (show -α * t ≤ A * a by
          nlinarith [mul_nonneg hα.le ht0, mul_nonneg hA.le ha.le])
        linarith
      have hpw : (t / b) ^ (2 * p) ≤ r ^ p := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_left₀ (div_nonneg ht0 hb.le) (by gcongr; exact ht.2) _) _
      have hgabs : |g t| ≤ C * r ^ p := by
        have hwt : 0 ≤ exp (α * t) + exp (-α * t) := by positivity
        rw [show g t = _ from rfl, abs_mul, abs_mul, abs_of_nonneg hwt,
          abs_of_nonneg (by positivity : 0 ≤ (t / b) ^ (2 * p))]
        dsimp [C]
        calc
          _ ≤ (2 * exp (A * a) * r ^ p) * |f u| :=
            mul_le_mul (mul_le_mul hwp hpw (by positivity) (by positivity))
              (hmax' t ht') (abs_nonneg _) (by positivity)
          _ = _ := by ring
      linarith [neg_abs_le (g t)]
  have hpiece : IntegrableOn g (Ioc b (b + 1)) :=
    hgtail.mono_set (fun _ ht => hab.trans ht.1)
  have hconst : IntegrableOn (fun _ : ℝ => f v) (Ioc b (b + 1)) :=
    integrableOn_const (by simp [Real.volume_Ioc])
  have hlarge : f v ≤ ∫ t in Ioi a, g t := by
    calc
      f v = ∫ _ in Ioc b (b + 1), f v := by
        simp [Real.volume_real_Ioc_of_le (show b ≤ b + 1 by linarith)]
      _ ≤ ∫ t in Ioc b (b + 1), g t := by
        apply setIntegral_mono_on hconst hpiece measurableSet_Ioc
        intro t ht
        have hwt : 1 ≤ exp (α * t) + exp (-α * t) := by
          have ht0 : 0 ≤ t := hb.le.trans ht.1.le
          have h1 := exp_le_exp.mpr (mul_nonneg hα.le ht0)
          rw [exp_zero] at h1
          linarith [exp_pos (-α * t)]
        have hpow : 1 ≤ (t / b) ^ (2 * p) :=
          one_le_pow₀ ((le_div_iff₀ hb).mpr (by simpa using ht.1.le))
        have hfvt : f v ≤ f t := hmin' t ⟨ht.1.le, ht.2⟩
        dsimp [g]
        calc
          f v = (1 * 1) * f v := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul hwt hpow zero_le_one (by positivity))
            hfvt hvpos.le (by positivity)
      _ ≤ ∫ t in Ioi a, g t := by
        refine setIntegral_mono_set hgtail ?_ (ae_of_all _ fun t ht => hab.trans ht.1)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        dsimp [g]
        exact mul_nonneg (by
          have ht0 : 0 ≤ t := ha.le.trans ht.le
          positivity) (hpos t ht).le
  have hsplit : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc 0 a, g t) + ∫ t in Ioi a, g t := by
    rw [← Ioc_union_Ioi_eq_Ioi ha.le, setIntegral_union _ measurableSet_Ioi hgsmall hgtail]
    exact Set.disjoint_left.mpr (fun _ ht hta => (not_lt_of_ge ht.2) hta)
  have hsum : 0 ≤ ∫ t in Ioi (0 : ℝ), g t := by rw [hsplit]; linarith
  simp only [hg_eq, integral_const_mul] at hsum
  exact nonneg_of_mul_nonneg_right hsum (by positivity)

/-- Hardy 1914, pages 1012 to 1014, displays 4 to 6. There are critical-line zeros above every
real cutoff. The moment limits give the alternating signs needed in Hardy's proof. -/
theorem exists_critical_line_zero_above (T : ℝ) :
    ∃ t > T, riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) = 0 := by
  by_contra h
  push Not at h
  let a := max 1 T
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have hTa : T ≤ a := le_max_right _ _
  have hne (t : ℝ) (ht : a < t) : hardyAmplitude540 t ≠ 0 := by
    intro hz
    have hXi : hardyXi515 (2 * t) = 0 := by
      have h := hardyXi_scaled515 t
      change hardyXi515 (2 * t) / ((1 / 4 : ℝ) + 4 * t ^ 2) = hardyAmplitude540 t at h
      rw [hz, div_eq_zero_iff] at h
      exact h.resolve_right (by positivity)
    exact h (2 * t) (by linarith) ((hardyXi_eq_zero_iff515 _).mp hXi)
  let t₀ := a + 1
  have ht₀ : t₀ ∈ Ioi a := by change a < a + 1; linarith
  have hposOrNeg : (∀ t > a, 0 < hardyAmplitude540 t) ∨
      (∀ t > a, hardyAmplitude540 t < 0) := by
    have hc := continuous_hardyAmplitude540.continuousOn (s := Ioi a)
    rcases lt_or_gt_of_ne (hne t₀ ht₀) with hn | hp
    · right
      intro t ht
      by_contra hneg
      have hz : (0 : ℝ) ∈ Icc (hardyAmplitude540 t₀) (hardyAmplitude540 t) :=
        ⟨hn.le, le_of_not_gt hneg⟩
      obtain ⟨x, hx, heq⟩ := isPreconnected_Ioi.intermediate_value ht₀ ht hc hz
      exact hne x hx heq
    · left
      intro t ht
      by_contra hpos
      have hz : (0 : ℝ) ∈ Icc (hardyAmplitude540 t) (hardyAmplitude540 t₀) :=
        ⟨le_of_not_gt hpos, hp.le⟩
      obtain ⟨x, hx, heq⟩ := isPreconnected_Ioi.intermediate_value ht ht₀ hc hz
      exact hne x hx heq
  obtain ⟨s, hs, htail⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ t > a, 0 < s * hardyAmplitude540 t := by
    rcases hposOrNeg with hp | hn
    · exact ⟨1, Or.inl rfl, by simpa⟩
    · exact ⟨-1, Or.inr rfl, by simpa only [neg_one_mul, neg_pos]⟩
  let f : ℝ → ℝ := fun t => s * hardyAmplitude540 t
  let A := π / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hmoment (p : ℕ) (α : ℝ) :
      (∫ t in Ioi (0 : ℝ), (exp (α * t) + exp (-α * t)) * t ^ (2 * p) * f t) =
        s * hardyMoment515 p α := by
    rw [hardyMoment_eq_completed515, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp [f, hardyAmplitude540]
    ring
  have hint (p : ℕ) (α : ℝ) (hα : 0 < α) (hαA : α < A) :
      IntegrableOn (fun t : ℝ => (exp (α * t) + exp (-α * t)) * t ^ (2 * p) * f t) (Ioi 0) := by
    let φ := (α + A) / 2
    have hφα : |α| < φ := by rw [abs_of_pos hα]; dsimp [φ]; linarith
    have hφ : |φ| < A := by
      rw [abs_of_pos ((abs_nonneg _).trans_lt hφα)]
      dsimp [φ]
      linarith
    obtain ⟨C, hC, hdecay⟩ := hardyAmplitude_decay540 φ hφ
    have hi := (integrable_expMoment540 hardyAmplitude540 continuous_hardyAmplitude540
      φ C hC.le hdecay (2 * p) α hφα).const_mul s
    have he : (fun t : ℝ => (exp (α * t) + exp (-α * t)) * t ^ (2 * p) * f t) =
        fun t => s * expMomentIntegrand540 hardyAmplitude540 (2 * p) α t := by
      funext t
      simp only [expMomentIntegrand540, f, pow_mul (-1 : ℝ) 2 p, neg_one_sq, one_pow, one_mul]
      ring
    rw [he]
    exact hi
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (eventually_even_moment_nonneg_of_pos_tail
      (continuous_hardyAmplitude540.const_mul s) ha hA htail hint)
  have hcontr (p : ℕ) (hp : N ≤ p) (hsign : s * (-1 : ℝ) ^ p = -1) : False := by
    have hlim := (hardy_moment_limit_of515 p (hardy_mellin_identity515 p)
      (hardy_theta_flat515 p)).const_mul s
    have hevent : ∀ᶠ α in 𝓝[<] A, 0 ≤ s * hardyMoment515 p α := by
      filter_upwards [self_mem_nhdsWithin,
        (eventually_gt_nhds hA).filter_mono nhdsWithin_le_nhds] with α hαA hα
      exact hmoment p α ▸ hN p hp α hα hαA
    have hnonneg := ge_of_tendsto hlim hevent
    have hvalue : s * ((-1 : ℝ) ^ p * π / 4 ^ (2 * p) * cos (π / 8)) =
        -(π / 4 ^ (2 * p) * cos (π / 8)) := by
      calc
        _ = (s * (-1 : ℝ) ^ p) * (π / 4 ^ (2 * p) * cos (π / 8)) := by ring
        _ = _ := by rw [hsign, neg_one_mul]
    rw [hvalue] at hnonneg
    have hc := hardy_cos_pos515
    have hv : 0 < π / (4 : ℝ) ^ (2 * p) * cos (π / 8) := by positivity
    linarith
  rcases hs with hs | hs
  · exact hcontr (2 * N + 1) (by omega)
      (by simp [hs, pow_add, pow_mul])
  · exact hcontr (2 * N) (by omega)
      (by simp [hs, pow_mul])

end LeanLab.HelfgottMajor.Task733
