import LeanLab.HelfgottMajor.SignedWindowCount748

/-! Weighted signed windows from the book count on page 431. AI wrote the Lean code. -/

namespace LeanLab.HelfgottMajor
open Set MeasureTheory ZeroCount1623

/-- Finite interval version of display 16.20 for a real absolutely continuous
weight, either sign of the ordinates, and the cumulative count of that sign. -/
theorem signed_weighted_window_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a b ε : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hε : ε = 1 ∨ ε = -1)
    (hcount : ∀ t : ℝ, 1 ≤ t → |bookCount (if ε = 1 then χ else χ⁻¹) t -
      bookMain q t| ≤ bookError q t)
    (f : ℝ → ℝ) (hf : AbsolutelyContinuousOnInterval f a b) :
    |(∑' z : ZeroIdx χ b, if a < ε*z.val.im then (mult χ z.val : ℝ)*f (ε*z.val.im) else 0) -
      (∫ t in a..b, f t * (Real.log ((q:ℝ)*t/(2*Real.pi))/(2*Real.pi)))| ≤
      |f b| *bookError q b + |f a| *bookError q a + ∫ t in a..b, |deriv f t| *bookError q t := by
  classical
  let Z := (stripZeros_finite χ b).toFinset.filter (fun z => 0 ≤ ε*z.im)
  let γ := fun z : ℂ => ε*z.im
  let w := fun z : ℂ => if ε*z.im = 0 then (mult χ z:ℝ)/2 else (mult χ z:ℝ)
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmax (z : ℂ) (hz : z ∈ Z) : γ z ≤ b := by
    have hs : z ∈ stripZeros χ b := by simpa [Z] using (Finset.mem_filter.mp hz).1
    calc γ z ≤ |ε*z.im| := le_abs_self _
         _ = |z.im| := by rw [abs_mul,hε1,one_mul]
         _ ≤ _ := hs.2.2.2
  have hc (t : ℝ) (ht : t ∈ Icc a b) :
      |(∑ z ∈ Z, if γ z ≤ t then w z else 0) - bookMain q t| ≤ bookError q t := by
    dsimp only [Z,γ]
    rw [Decomp526a.signed_strip_cutoff_sum χ w b t ε ht.2 hε]
    exact Decomp526a.signed_finite_count_bound χ t ε (ha.trans ht.1) hε hcount
  have hAE : ∀ᵐ t ∂volume.restrict (Icc a b),
      |(∑ z ∈ Z, if γ z < t then w z else 0)-bookMain q t| ≤ bookError q t := by
    filter_upwards [ae_restrict_of_ae (Decomp526a.finite_cumulative_lt_eq_le_ae Z γ w),
      ae_restrict_mem measurableSet_Icc] with t he ht
    rw [he]; exact hc t ht
  have hg : ContinuousOn (bookError q) (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
    unfold bookError
    fun_prop (disch := positivity)
  have hM := (Decomp526a.bookMain_absolutelyContinuous q b (ha.trans hab)).mono
    (show uIcc a b ⊆ uIcc 1 b by rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)]; exact Icc_subset_Icc ha le_rfl)
  have hb : |(∑ z ∈ Z, w z)-bookMain q b| ≤ bookError q b :=
    Decomp526a.signed_finite_count_bound χ b ε (ha.trans hab) hε hcount
  have oneSide (F : ℝ → ℝ) (hF : AbsolutelyContinuousOnInterval F a b) :
      (∑' z : ZeroIdx χ b, if a < ε*z.val.im then (mult χ z.val : ℝ)*F (ε*z.val.im) else 0) ≤
        (∫ t in a..b, F t * (Real.log ((q:ℝ)*t/(2*Real.pi))/(2*Real.pi))) +
        |F b| *bookError q b + |F a| *bookError q a + ∫ t in a..b, |deriv F t| *bookError q t := by
    have h := Decomp526a.finite_atom_count_error_bound Z γ w F (bookMain q) (bookError q)
      a b hab hmax hF hM hg hAE hb (hc a ⟨le_rfl,hab⟩)
    have hmean : (∫ t in a..b, F t * deriv (bookMain q) t) =
        ∫ t in a..b, F t * (Real.log ((q:ℝ)*t/(2*Real.pi))/(2*Real.pi)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hab] at ht
      dsimp only
      rw [(Decomp526a.bookMain_hasDerivAt q t (by linarith [ht.1])).deriv]
    rw [hmean] at h
    convert h using 1
    rw [tsum_zeroIdx χ b (fun z => if a < ε*z.im then (mult χ z : ℝ)*F (ε*z.im) else 0)]
    dsimp only [Z,γ,w]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hz : a < ε*z.im
    · simp [hz,show 0 ≤ ε*z.im by linarith,show ε*z.im ≠ 0 by linarith]
    · simp [hz]
  have hp := oneSide f hf
  have hn := oneSide (-f) hf.neg
  have hneg (z : ZeroIdx χ b) :
      (if a < ε*z.val.im then (mult χ z.val : ℝ)*(-f) (ε*z.val.im) else 0) =
      -(if a < ε*z.val.im then (mult χ z.val : ℝ)*f (ε*z.val.im) else 0) := by
    split_ifs <;> simp
  simp_rw [hneg] at hn
  simp only [tsum_neg, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg, abs_neg, deriv.neg] at hn
  exact abs_le.mpr ⟨by linarith only [hn],by linarith only [hp]⟩

/-- The finite signed weighted window estimate has the same constant for complex
weights of class C one. A real linear functional attains the norm of the error. -/
theorem signed_complex_weighted_window_error {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {a b ε : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hε : ε = 1 ∨ ε = -1)
    (hcount : ∀ t : ℝ, 1 ≤ t → |bookCount (if ε = 1 then χ else χ⁻¹) t -
      bookMain q t| ≤ bookError q t)
    (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) :
    ‖(∑' z : ZeroIdx χ b, if a < ε*z.val.im then (mult χ z.val : ℝ) • f (ε*z.val.im) else 0) -
      (∫ t in a..b, (Real.log ((q:ℝ)*t/(2*Real.pi))/(2*Real.pi)) • f t)‖ ≤
      ‖f b‖*bookError q b + ‖f a‖*bookError q a + ∫ t in a..b, ‖deriv f t‖*bookError q t := by
  classical
  let S := ∑' z : ZeroIdx χ b, if a < ε*z.val.im then (mult χ z.val : ℝ) • f (ε*z.val.im) else 0
  let d := fun t : ℝ => Real.log ((q:ℝ)*t/(2*Real.pi))/(2*Real.pi)
  let W := ∫ t in a..b, d t • f t
  obtain ⟨L,hL,hval⟩ := exists_dual_vector'' ℝ (S-W)
  have hnorm (z : ℂ) : |L z| ≤ ‖z‖ := by
    simpa only [Real.norm_eq_abs,one_mul] using (L.le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  have hLf : ContDiff ℝ 1 (L ∘ f) := L.contDiff.comp hf
  have hd (t : ℝ) : deriv (L ∘ f) t = L (deriv f t) :=
    (L.hasFDerivAt.comp_hasDerivAt t ((hf.differentiable (by norm_num)) t).hasDerivAt).deriv
  have herr (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ bookError q t :=
    (abs_nonneg _).trans (hcount t (ha.trans ht.1))
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have ht0 (t : ℝ) (ht : t ∈ uIcc a b) : 0 < t := by
    rw [uIcc_of_le hab] at ht
    linarith [ht.1]
  have hdcont : ContinuousOn d (uIcc a b) := by
    intro t ht
    have := ht0 t ht
    dsimp [d]
    fun_prop (disch := positivity)
  have hecont : ContinuousOn (bookError q) (uIcc a b) := by
    intro t ht
    have := ht0 t ht
    unfold bookError
    fun_prop (disch := positivity)
  have hlInt : IntervalIntegrable (fun t => d t • f t) volume a b :=
    (hdcont.smul hf.continuous.continuousOn).intervalIntegrable
  have hproj : (∫ t in a..b, (L ∘ f) t * d t) = L W := by
    rw [← L.intervalIntegral_comp_comm hlInt]
    apply intervalIntegral.integral_congr
    intro t _
    change L (f t)*d t = L (d t • f t)
    rw [map_smul]
    exact mul_comm _ _
  have hsum : (∑' z : ZeroIdx χ b,
      if a < ε*z.val.im then (mult χ z.val : ℝ)*(L ∘ f) (ε*z.val.im) else 0) = L S := by
    letI := Fintype.ofFinite (ZeroIdx χ b)
    simp only [S,tsum_fintype,map_sum]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs
    · rw [map_smul]
      rfl
    · exact (map_zero L).symm
  have h := signed_weighted_window_error χ ha hab hε hcount (L ∘ f)
    hLf.contDiffOn.absolutelyContinuousOnInterval
  change |_- (∫ t in a..b, (L ∘ f) t*d t)| ≤ _ at h
  rw [hsum,hproj,← map_sub,hval] at h
  change |‖S-W‖| ≤ _ at h
  rw [abs_of_nonneg (norm_nonneg _)] at h
  have hI : (∫ t in a..b, |deriv (L ∘ f) t| *bookError q t) ≤
      ∫ t in a..b, ‖deriv f t‖*bookError q t := by
    apply intervalIntegral.integral_mono_on hab
      ((contDiff_one_iff_deriv.mp hLf).2.abs.continuousOn.mul hecont).intervalIntegrable
      ((contDiff_one_iff_deriv.mp hf).2.norm.continuousOn.mul hecont).intervalIntegrable
    intro t ht
    change |deriv (L ∘ f) t| * bookError q t ≤ ‖deriv f t‖ * bookError q t
    rw [hd]
    exact mul_le_mul_of_nonneg_right (hnorm _) (herr t ht)
  exact h.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (hnorm _) (herr b ⟨hab,le_rfl⟩))
    (mul_le_mul_of_nonneg_right (hnorm _) (herr a ⟨le_rfl,hab⟩))) hI)

end LeanLab.HelfgottMajor
