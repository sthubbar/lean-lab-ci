/-
Auxiliary helper development for the split of `leaf_section4Block_mean_value`
in LeanLab.BHP1997.Decomp528a. Extracted into a separate module beside the
target to respect the file length limit; contains private proof lemmas only.
-/
import LeanLab.BHP1997.Decomp528a
import LeanLab.BHP1997.Decomp488a

namespace LeanLab.BHP1997.Decomp528a
open Classical Complex Filter MeasureTheory DecompC165b Decomp312c
open scoped BigOperators Interval Topology
/-! ### Auxiliary facts for the Mellin kernel of the taper -/
theorem taper1_zero_half_le {y : ℝ} (hy : y ≤ 1 / 2) : taper 1 y = 0 :=
  taper_zero (by norm_num) (Or.inl (by simpa using hy))
theorem taper1_zero_two_le {y : ℝ} (hy : 2 ≤ y) : taper 1 y = 0 :=
  taper_zero (by norm_num) (Or.inr (by simpa using hy))
theorem taper1_contDiff : ContDiff ℝ (⊤ : ℕ∞) (taper 1) := taper_contDiff 1
theorem taper1_differentiable : Differentiable ℝ (taper 1) :=
  taper1_contDiff.differentiable (by simp)
theorem taper1_cont : Continuous (taper 1) := taper1_contDiff.continuous
theorem taper1_deriv_cont : Continuous (deriv (taper 1)) :=
  (contDiff_one_iff_deriv.mp (taper1_contDiff.of_le (by simp))).2
theorem taper1_deriv_differentiable : Differentiable ℝ (deriv (taper 1)) :=
  ((taper1_contDiff.iterate_deriv 1).differentiable (by simp))
theorem taper1_deriv2_cont : Continuous (iteratedDeriv 2 (taper 1)) :=
  taper1_contDiff.continuous_iteratedDeriv 2 (by simp)
theorem taper1_deriv_eq_zero_of_lt_half {y : ℝ} (hy : y < 1 / 2) :
    deriv (taper 1) y = 0 := by
  have hev : taper 1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
    exact taper1_zero_half_le hz.le
  rw [hev.deriv_eq, deriv_const]
theorem taper1_deriv_eq_zero_of_two_lt {y : ℝ} (hy : 2 < y) :
    deriv (taper 1) y = 0 := by
  have hev : taper 1 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
    exact taper1_zero_two_le hz.le
  rw [hev.deriv_eq, deriv_const]
theorem taper1_deriv_at_half : deriv (taper 1) (1 / 2) = 0 := by
  have h1 : Tendsto (fun z : ℝ => deriv (taper 1) z) (𝓝[<] (1 / 2))
      (𝓝 (deriv (taper 1) (1 / 2))) :=
    (taper1_deriv_cont.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => deriv (taper 1) z) (𝓝[<] (1 / 2)) (𝓝 (0 : ℝ)) := by
    have hev : (fun z : ℝ => deriv (taper 1) z) =ᶠ[𝓝[<] (1 / 2)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact taper1_deriv_eq_zero_of_lt_half hz
    exact hev.tendsto
  exact tendsto_nhds_unique h1 h2
theorem taper1_deriv_at_two : deriv (taper 1) 2 = 0 := by
  have h1 : Tendsto (fun z : ℝ => deriv (taper 1) z) (𝓝[>] (2 : ℝ))
      (𝓝 (deriv (taper 1) 2)) :=
    (taper1_deriv_cont.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => deriv (taper 1) z) (𝓝[>] (2 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hev : (fun z : ℝ => deriv (taper 1) z) =ᶠ[𝓝[>] (2 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact taper1_deriv_eq_zero_of_two_lt hz
    exact hev.tendsto
  exact tendsto_nhds_unique h1 h2
theorem taper1_hasDerivAt_cpow (y : ℝ) (hy : 0 < y) (w : ℂ) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (y : ℂ) ^ (w - 1)) y := by
  have hmem : (y : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hy
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (y : ℂ) ^ (w - 1)) (y : ℂ) := by
    have := (hasDerivAt_id (y : ℂ)).cpow_const (c := w) hmem
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := Complex.ofRealCLM.hasDerivAt
  have h3 := h1.comp y h2
  convert h3 using 1
  · rfl
  · simp
theorem mellin_taper1_eq (u : ℂ) :
    mellin (fun y : ℝ => (taper 1 y : ℂ)) u =
      ∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u - 1) * (taper 1 y : ℂ) := by
  have hzero1 : ∀ y ∉ Set.Ioi (0 : ℝ), (y : ℂ) ^ (u - 1) • (taper 1 y : ℂ) = 0 := by
    intro y hy
    have hy0 : y ≤ 0 := le_of_not_gt (by simpa using hy)
    have hz : taper 1 y = 0 := taper1_zero_half_le (by linarith)
    simp [hz]
  have hzero2 : ∀ y ∉ Set.Ioc (1 / 2 : ℝ) 2, (y : ℂ) ^ (u - 1) • (taper 1 y : ℂ) = 0 := by
    intro y hy
    have hz : taper 1 y = 0 := by
      by_cases h1 : y ≤ 1 / 2
      · exact taper1_zero_half_le h1
      · have hy1 : 1 / 2 < y := lt_of_not_ge h1
        have hmem : ¬ ((1 / 2 : ℝ) < y ∧ y ≤ 2) := by simpa [Set.mem_Ioc] using hy
        have h2 : 2 < y := by
          by_contra hle
          exact hmem ⟨hy1, le_of_not_gt hle⟩
        exact taper1_zero_two_le (le_of_lt h2)
    simp [hz]
  have h1 : (∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (u - 1) • (taper 1 y : ℂ)) =
      ∫ y : ℝ, (y : ℂ) ^ (u - 1) • (taper 1 y : ℂ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero1
  have h2 : (∫ y in Set.Ioc (1 / 2 : ℝ) 2, (y : ℂ) ^ (u - 1) • (taper 1 y : ℂ)) =
      ∫ y : ℝ, (y : ℂ) ^ (u - 1) • (taper 1 y : ℂ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero2
  rw [mellin, h1, ← h2]
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
  apply intervalIntegral.integral_congr
  intro y _
  simp [smul_eq_mul]
theorem taper1_mellin_differentiableAt (u : ℂ) :
    DifferentiableAt ℂ (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u) u := by
  have hcont : Continuous (fun y : ℝ => (taper 1 y : ℂ)) :=
    Complex.continuous_ofReal.comp taper1_cont
  have hloc : LocallyIntegrableOn (fun y : ℝ => (taper 1 y : ℂ)) (Set.Ioi 0) :=
    (hcont.continuousOn).locallyIntegrableOn measurableSet_Ioi
  have htop : (fun y : ℝ => (taper 1 y : ℂ)) =O[Filter.atTop]
      (fun y : ℝ => y ^ (-(u.re + 1))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with y hy
    have hz : taper 1 y = 0 := taper1_zero_two_le hy
    have hy2 : (0 : ℝ) ≤ y := by linarith
    simp [hz]
  have hbot : (fun y : ℝ => (taper 1 y : ℂ)) =O[𝓝[>] (0 : ℝ)]
      (fun y : ℝ => y ^ (-(u.re - 1))) := by
    apply Asymptotics.IsBigO.of_bound 1
    have he : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), y < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
    have hz : taper 1 y = 0 := taper1_zero_half_le hy.le
    simp [hz]
  exact mellin_differentiableAt_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)
theorem taper1_mellin_differentiable :
    Differentiable ℂ (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u) :=
  fun u => taper1_mellin_differentiableAt u
theorem taper1_ibp1 (u : ℂ) (hu : u ≠ 0) :
    (∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u - 1) * (taper 1 y : ℂ)) =
      - (1 / u) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ) := by
  have hderivU : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ u / u) ((y : ℂ) ^ (u - 1)) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h := (taper1_hasDerivAt_cpow y hy0 u).div_const u
    have he : u * (y : ℂ) ^ (u - 1) / u = (y : ℂ) ^ (u - 1) := by
      field_simp [hu]
    rwa [he] at h
  have hderivV : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun t : ℝ => (taper 1 t : ℂ)) (((deriv (taper 1) y : ℝ) : ℂ)) y :=
    fun y _ => (taper1_differentiable y).hasDerivAt.ofReal_comp
  have hcU : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (u - 1)) (Set.uIcc (1 / 2 : ℝ) 2) := by
    apply continuousOn_of_forall_continuousAt
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact Complex.continuousAt_ofReal_cpow_const y _ (Or.inr (by linarith [hy.1] : y ≠ 0))
  have hcV : ContinuousOn (fun y : ℝ => ((deriv (taper 1) y : ℝ) : ℂ)) (Set.uIcc (1 / 2 : ℝ) 2) :=
    (Complex.continuous_ofReal.comp taper1_deriv_cont).continuousOn
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderivU hderivV
    (hcU.intervalIntegrable) (hcV.intervalIntegrable)
  have hbdry : (((2 : ℝ) : ℂ) ^ u / u) * ((taper 1 (2 : ℝ) : ℝ) : ℂ) -
      ((((1 / 2 : ℝ) : ℂ)) ^ u / u) * ((taper 1 ((1 / 2 : ℝ)) : ℝ) : ℂ) = 0 := by
    rw [taper1_zero_two_le le_rfl, taper1_zero_half_le le_rfl]
    simp
  have h' : (∫ x in (1 / 2 : ℝ)..(2 : ℝ), (x : ℂ) ^ u / u * ((deriv (taper 1) x : ℝ) : ℂ)) =
      -(∫ x in (1 / 2 : ℝ)..(2 : ℝ), (x : ℂ) ^ (u - 1) * (taper 1 x : ℂ)) := by
    rw [h, hbdry, zero_sub]
  have h2 : (1 / u) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ) =
      -(∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u - 1) * (taper 1 y : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => (1 / u) * ((y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ))) =
        fun y : ℝ => (y : ℂ) ^ u / u * ((deriv (taper 1) y : ℝ) : ℂ) from by
          funext y; ring]
    exact h'
  calc (∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u - 1) * (taper 1 y : ℂ))
      = -(-(∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u - 1) * (taper 1 y : ℂ))) := by ring
    _ = -((1 / u) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ)) := by
        rw [h2]
    _ = _ := by ring
theorem taper1_ibp2 (u : ℂ) (hu : u + 1 ≠ 0) :
    (∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ)) =
      - (1 / (u + 1)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
          (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ) := by
  have hderivU : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (u + 1) / (u + 1)) ((y : ℂ) ^ u) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h := (taper1_hasDerivAt_cpow y hy0 (u + 1)).div_const (u + 1)
    have he : (u + 1) * (y : ℂ) ^ (u + 1 - 1) / (u + 1) = (y : ℂ) ^ u := by
      rw [add_sub_cancel_right]
      field_simp [hu]
    rwa [he] at h
  have hderivV : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun t : ℝ => ((deriv (taper 1) t : ℝ) : ℂ))
        (((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)) y := by
    intro y _
    have hd : DifferentiableAt ℝ (deriv (taper 1)) y := taper1_deriv_differentiable y
    have := hd.hasDerivAt.ofReal_comp
    have he : iteratedDeriv 2 (taper 1) y = deriv (deriv (taper 1)) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rwa [he]
  have hcU : ContinuousOn (fun y : ℝ => (y : ℂ) ^ u) (Set.uIcc (1 / 2 : ℝ) 2) := by
    apply continuousOn_of_forall_continuousAt
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact Complex.continuousAt_ofReal_cpow_const y _ (Or.inr (by linarith [hy.1] : y ≠ 0))
  have hcV : ContinuousOn (fun y : ℝ => ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ))
      (Set.uIcc (1 / 2 : ℝ) 2) :=
    (Complex.continuous_ofReal.comp taper1_deriv2_cont).continuousOn
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderivU hderivV
    (hcU.intervalIntegrable) (hcV.intervalIntegrable)
  have hbdry : (((2 : ℝ) : ℂ) ^ (u + 1) / (u + 1)) * ((deriv (taper 1) 2 : ℝ) : ℂ) -
      ((((1 / 2 : ℝ) : ℂ)) ^ (u + 1) / (u + 1)) *
        ((deriv (taper 1) ((1 / 2 : ℝ)) : ℝ) : ℂ) = 0 := by
    rw [taper1_deriv_at_two, taper1_deriv_at_half]
    simp
  have h' : (∫ x in (1 / 2 : ℝ)..(2 : ℝ),
      (x : ℂ) ^ (u + 1) / (u + 1) * ((iteratedDeriv 2 (taper 1) x : ℝ) : ℂ)) =
      -(∫ x in (1 / 2 : ℝ)..(2 : ℝ), (x : ℂ) ^ u * ((deriv (taper 1) x : ℝ) : ℂ)) := by
    rw [h, hbdry, zero_sub]
  have h2 : (1 / (u + 1)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
      (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ) =
      -(∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => (1 / (u + 1)) * ((y : ℂ) ^ (u + 1) *
          ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ))) =
        fun y : ℝ => (y : ℂ) ^ (u + 1) / (u + 1) *
          ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ) from by funext y; ring]
    exact h'
  calc (∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ))
      = -(-(∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ u * ((deriv (taper 1) y : ℝ) : ℂ))) := by ring
    _ = -((1 / (u + 1)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
          (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)) := by rw [h2]
    _ = _ := by ring
theorem taper1_mellin_ibp (u : ℂ) (hu0 : u ≠ 0) (hu1 : u + 1 ≠ 0) :
    mellin (fun y : ℝ => (taper 1 y : ℂ)) u =
      (1 / (u * (u + 1))) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ) := by
  rw [mellin_taper1_eq, taper1_ibp1 u hu0, taper1_ibp2 u hu1]
  have hI : -(1 / u) * (-(1 / (u + 1)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
      (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)) =
      (1 / (u * (u + 1))) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ) := by
    field_simp [hu0, hu1]
  exact hI
theorem taper1_mellin_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 → 1 ≤ |u.im| →
      ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) u‖ ≤ C / |u.im| ^ 2 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp taper1_deriv2_cont).continuousOn
  refine ⟨max B 0 * 6, by positivity, fun u hre0 hre1 him => ?_⟩
  have hu0 : u ≠ 0 := by
    intro h; rw [h] at him; norm_num at him
  have hu1 : u + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    rw [this] at him
    norm_num at him
  rw [taper1_mellin_ibp u hu0 hu1, norm_mul, norm_div, norm_one, norm_mul]
  have hnorm : ‖u‖ * ‖u + 1‖ ≥ |u.im| ^ 2 := by
    have h1 : ‖u‖ ≥ |u.im| := Complex.abs_im_le_norm u
    have h2 : ‖u + 1‖ ≥ |u.im| := by
      have := Complex.abs_im_le_norm (u + 1)
      simpa using this
    calc |u.im| ^ 2 = |u.im| * |u.im| := by ring
      _ ≤ ‖u‖ * ‖u + 1‖ := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hint : ‖∫ y in (1 / 2 : ℝ)..(2 : ℝ),
      (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)‖ ≤ max B 0 * 6 := by
    have hcont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (u + 1) *
        ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)) (Set.uIcc (1 / 2 : ℝ) 2) := by
      apply ContinuousOn.mul
      · apply continuousOn_of_forall_continuousAt
        intro y hy
        rw [Set.uIcc_of_le (by norm_num)] at hy
        exact Complex.continuousAt_ofReal_cpow_const y _ (Or.inr (by linarith [hy.1] : y ≠ 0))
      · exact (Complex.continuous_ofReal.comp taper1_deriv2_cont).continuousOn
    have := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (by norm_num : (1 / 2 : ℝ) ≤ 2)
      (f := fun y : ℝ => (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ))
    refine this.trans ?_
    have hbound : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 2, ‖(y : ℂ) ^ (u + 1) *
        ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)‖ ≤ max B 0 * 4 := by
      intro y hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1] : (0:ℝ) < y),
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : y ^ (u + 1).re ≤ (2 : ℝ) ^ (2 : ℝ) := by
        have hre : (u + 1).re = u.re + 1 := by simp
        rw [hre]
        have hstep := Real.rpow_le_rpow (by linarith [hy.1] : (0:ℝ) ≤ y) hy.2
          (by linarith [hre1] : (0:ℝ) ≤ u.re + 1)
        have h2 : (2:ℝ) ^ (u.re + 1) ≤ (2:ℝ) ^ (2:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact hstep.trans h2
      have h2 : |iteratedDeriv 2 (taper 1) y| ≤ B := by
        have hh := hB y ⟨hy.1, hy.2⟩
        simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hh
      have h3 : |iteratedDeriv 2 (taper 1) y| ≤ max B 0 := le_trans h2 (le_max_left _ _)
      have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
        rw [Real.rpow_two]; norm_num
      calc y ^ (u + 1).re * |iteratedDeriv 2 (taper 1) y| ≤ (2 : ℝ) ^ (2 : ℝ) * max B 0 :=
            mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
        _ = max B 0 * 4 := by rw [h4]; ring
    calc ∫ x in (1 / 2 : ℝ)..(2 : ℝ), ‖(x : ℂ) ^ (u + 1) *
            ((iteratedDeriv 2 (taper 1) x : ℝ) : ℂ)‖
        ≤ ∫ _ in (1 / 2 : ℝ)..(2 : ℝ), (max B 0 * 4) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact hcont.norm.intervalIntegrable
          · exact intervalIntegrable_const
          · intro y hy
            exact hbound y hy
      _ = max B 0 * 6 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        norm_num
        ring
  calc (1 / (‖u‖ * ‖u + 1‖)) *
        ‖∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u + 1) *
          ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)‖
      ≤ (1 / |u.im| ^ 2) * (max B 0 * 6) := by
        apply mul_le_mul _ hint (norm_nonneg _) (by positivity)
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hnorm
    _ = max B 0 * 6 / |u.im| ^ 2 := by ring
theorem taper1_mellin_bound_strip :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 →
      ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) u‖ ≤ C / (1 + |u.im| ^ 2) := by
  obtain ⟨C1, hC1, hdec⟩ := taper1_mellin_decay
  have hcont : Continuous (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u) :=
    taper1_mellin_differentiable.continuous
  -- bound on the compact box 0 <= re <= 1, -1 <= im <= 1
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨2 * (max C1 0 + max M 0 + 1), by positivity, fun u hre0 hre1 => ?_⟩
  have hC1max : C1 ≤ max C1 0 := le_max_left _ _
  have hMmax : M ≤ max M 0 := le_max_left _ _
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hC10 : 0 ≤ max C1 0 := le_max_right _ _
  by_cases him : |u.im| ≤ 1
  · have hmem : u ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-1 : ℝ) 1 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨hre0, hre1⟩, abs_le.mp him⟩
    have hb := hM u hmem
    have h2 : 1 ≤ 1 + |u.im| ^ 2 := by nlinarith [sq_abs u.im, abs_nonneg u.im]
    have hden : 1 + |u.im| ^ 2 ≤ 2 := by nlinarith [sq_abs u.im, abs_nonneg u.im]
    have hge : (1 / 2 : ℝ) ≤ 1 / (1 + |u.im| ^ 2) :=
      one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 + |u.im| ^ 2) hden
    calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) u‖ ≤ M := hb
      _ ≤ max M 0 := hMmax
      _ ≤ (max C1 0 + max M 0 + 1) := by linarith
      _ = (2 * (max C1 0 + max M 0 + 1)) * (1 / 2) := by ring
      _ ≤ (2 * (max C1 0 + max M 0 + 1)) * (1 / (1 + |u.im| ^ 2)) := by
          apply mul_le_mul_of_nonneg_left hge (by linarith [hC10, hM0])
      _ = 2 * (max C1 0 + max M 0 + 1) / (1 + |u.im| ^ 2) := by ring
  · have him1 : 1 ≤ |u.im| := le_of_not_ge him
    have hb := hdec u hre0 hre1 him1
    calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) u‖ ≤ C1 / |u.im| ^ 2 := hb
      _ ≤ (2 * (max C1 0 + max M 0 + 1)) / (1 + |u.im| ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : |u.im| ^ 2 ≥ 0 := sq_nonneg _
          have h1 : 1 + |u.im| ^ 2 ≤ 2 * |u.im| ^ 2 := by nlinarith [sq_abs u.im, abs_nonneg u.im]
          calc C1 * (1 + |u.im| ^ 2) ≤ C1 * (2 * |u.im| ^ 2) := by gcongr
            _ = 2 * C1 * |u.im| ^ 2 := by ring
            _ ≤ 2 * (max C1 0 + max M 0 + 1) * |u.im| ^ 2 := by
                gcongr
                linarith [hC1max, hM0]
theorem taper1_mellin_verticalIntegrable (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    Integrable (fun v : ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + v * I)) := by
  obtain ⟨C, hC, hbound⟩ := taper1_mellin_bound_strip
  have hcont : Continuous (fun v : ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + v * I)) :=
    taper1_mellin_differentiable.continuous.comp (by fun_prop)
  refine (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  have him : (((σ : ℂ) + v * I).im) = v := by simp
  have hb := hbound ((σ : ℂ) + v * I) (by simp [hσ0]) (by simp [hσ1])
  rw [him] at hb
  rw [sq_abs] at hb
  have hnn : 0 ≤ C * (1 + v ^ 2)⁻¹ := by positivity
  calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + v * I)‖
      ≤ C / (1 + v ^ 2) := hb
    _ = C * (1 + v ^ 2)⁻¹ := by rw [div_eq_mul_inv]
/-! ### Bounds for Dirichlet L-functions on vertical lines -/
theorem single_chi_fourth_moment :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 < C ∧ ∀ (x T : ℝ) (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q),
      2 ≤ x → 0 ≤ T → T ≤ x → 1 ≤ q → (q : ℝ) ≤ x →
      (∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4) ≤
        C * (q : ℝ) * T * Real.log x ^ B := by
  obtain ⟨B, C, hB, hC, h7⟩ := LeanLab.BHP1997.DecompC165a.all_character_fourth_moment
  refine ⟨B, C, hB, hC, fun x T q _ χ hx hT hTx hq hqx => ?_⟩
  have hsum := h7 x T q hx hT hTx hq hqx
  refine (Finset.single_le_sum
    (f := fun χ : DirichletCharacter ℂ q => ∫ t in (-T)..T, ‖χ.LFunction (Thm4.half t)‖ ^ 4)
    (fun χ _ => intervalIntegral.integral_nonneg (by linarith) (fun t _ => by positivity))
    (Finset.mem_univ χ)).trans ?_
  exact hsum
theorem LFunction_half_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ),
      1 ≤ q → ‖χ.LFunction (Thm4.half y)‖ ≤ C * ((q : ℝ) * (|y| + 1)) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hconv⟩ := LeanLab.BHP1997.Decomp530a.convexity_from_edges (1 / 4) (by norm_num)
  refine ⟨3 * C, by positivity, fun q _ χ y hq => ?_⟩
  have hhalf : Thm4.half y = ((1 / 2 : ℝ) : ℂ) + y * I := by
    unfold Thm4.half; push_cast; ring
  have hne : ((1 / 2 : ℝ) : ℂ) + y * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have h := hconv q hq χ (1 / 2) y (by norm_num) (by norm_num) hne
  have hbase : (1 : ℝ) ≤ ((q : ℝ) * (|y| + 1)) ^ (1 / 2 : ℝ) := by
    apply Real.one_le_rpow
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith [abs_nonneg y]
    · norm_num
  have hdist : 1 / ‖(Thm4.half y) - 1‖ ≤ 2 := by
    have hre : ((Thm4.half y) - 1).re = -(1 / 2) := by
      unfold Thm4.half
      simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_zero, one_re]
      norm_num
    have hnorm : (1 / 2 : ℝ) ≤ ‖(Thm4.half y) - 1‖ := by
      have := Complex.abs_re_le_norm ((Thm4.half y) - 1)
      rw [hre, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at this
      exact this
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hexp : (1 - (1 / 2 : ℝ)) / 2 + 1 / 4 = 1 / 2 := by norm_num
  rw [hexp] at h
  have h' : ‖χ.LFunction (Thm4.half y)‖ ≤
      C * (((q : ℝ) * (|y| + 1)) ^ (1 / 2 : ℝ) + 1 / ‖(Thm4.half y) - 1‖) := by
    simpa only [hhalf] using h
  calc ‖χ.LFunction (Thm4.half y)‖
      ≤ C * (((q : ℝ) * (|y| + 1)) ^ (1 / 2 : ℝ) + 1 / ‖(Thm4.half y) - 1‖) := h'
    _ ≤ C * (((q : ℝ) * (|y| + 1)) ^ (1 / 2 : ℝ) + 2) := by gcongr
    _ ≤ 3 * C * ((q : ℝ) * (|y| + 1)) ^ (1 / 2 : ℝ) := by nlinarith [hbase, hC]
theorem LFunction_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ t : ℝ),
      1 ≤ q → 1 / 2 ≤ σ → σ ≤ 3 / 2 → 2 ≤ |t| →
      ‖χ.LFunction ((σ : ℂ) + t * I)‖ ≤ C * ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) := by
  obtain ⟨G, hG0, hG⟩ := LeanLab.BHP1997.Decomp530a.gamma_quotient_uniform
    (δ := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  have hδ : (0 : ℝ) < 1 / 4 := by norm_num
  have hδh : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  -- left edge bound for the L-function at sigma = -1/4
  have hleftL : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (u : ℝ),
      ‖χ.LFunction (((-(1 / 4) : ℝ) : ℂ) + u * I)‖ ≤
        4 * G * (1 + 1 / (1 / 4)) * ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) := by
    intro q _ χ u
    exact LeanLab.BHP1997.Decomp530a.all_character_left_bound hδ hG0.le hG χ u
  obtain ⟨K, hK0, hK⟩ := LeanLab.BHP1997.Decomp530a.weighted_strip_interpolation_finite_order hδ hδh
  let A : ℝ := max (4 * G * (1 + 1 / (1 / 4)) + 1) (1 + 2 / (1 / 4))
  have hA0 : 0 < A := by
    dsimp only [A]
    have : 0 ≤ 4 * G * (1 + 1 / (1 / 4)) := by positivity
    positivity
  refine ⟨max (K * A + 1) 5, by positivity, fun q _ χ σ t hq hσ0 hσ1 ht => ?_⟩
  obtain ⟨Cg, cg, hCg0, hcg0, hgrowth⟩ :=
    LeanLab.BHP1997.Decomp530a.leaf_regularPart_finite_order_growth hδ hδh χ
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbase1 : (1 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by nlinarith [abs_nonneg t]
  have hbase3 : (3 : ℝ) ≤ (q : ℝ) * (|t| + 1) := by
    have : (2 : ℝ) ≤ |t| := ht
    nlinarith
  rcases le_total σ (5 / 4) with hle | hge
  · -- interpolation on [-1/4, 5/4]
    have hleft : ∀ u : ℝ, ‖LeanLab.BHP1997.Decomp530a.regularPart χ (((-(1 / 4) : ℝ) : ℂ) + u * I)‖ ≤
        A * ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) := by
      intro u
      have hs : (((-(1 / 4) : ℝ) : ℂ) + u * I) ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        norm_num at this
      have hpole := (LeanLab.BHP1997.Decomp530a.pole_norm_bounds χ hs).1
      have hL := hleftL χ u
      have hdist : 1 / ‖(((-(1 / 4) : ℝ) : ℂ) + u * I) - 1‖ ≤ 1 := by
        have hre : ((((-(1 / 4) : ℝ) : ℂ) + u * I) - 1).re = -(5 / 4) := by
          simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, sub_zero, add_zero, one_re]
          norm_num
        have hnorm : (5 / 4 : ℝ) ≤ ‖(((-(1 / 4) : ℝ) : ℂ) + u * I) - 1‖ := by
          have hh := Complex.abs_re_le_norm ((((-(1 / 4) : ℝ) : ℂ) + u * I) - 1)
          rw [hre, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 5/4)] at hh
          exact hh
        rw [div_le_one (by linarith)]
        linarith
      have hbaseu : (1 : ℝ) ≤ ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) := by
        apply Real.one_le_rpow
        · nlinarith [abs_nonneg u]
        · norm_num
      have hA1 : 4 * G * (1 + 1 / (1 / 4)) + 1 ≤ A := le_max_left _ _
      calc ‖LeanLab.BHP1997.Decomp530a.regularPart χ (((-(1 / 4) : ℝ) : ℂ) + u * I)‖
          ≤ ‖χ.LFunction (((-(1 / 4) : ℝ) : ℂ) + u * I)‖ + 1 := by
            have hLb := hpole
            linarith [hdist, hLb]
        _ ≤ (4 * G * (1 + 1 / (1 / 4))) * ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) +
              ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) := by
            exact add_le_add hL (by simpa using hbaseu)
        _ = (4 * G * (1 + 1 / (1 / 4)) + 1) * ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) := by ring
        _ ≤ A * ((q : ℝ) * (|u| + 2)) ^ ((1 / 2 : ℝ) + 1 / 4) := by
            exact mul_le_mul_of_nonneg_right hA1 (Real.rpow_nonneg (by positivity) _)
    have hright : ∀ u : ℝ, ‖LeanLab.BHP1997.Decomp530a.regularPart χ
        (((1 + 1 / 4 : ℝ) : ℂ) + u * I)‖ ≤ A := by
      intro u
      have := LeanLab.BHP1997.Decomp530a.regularPart_right_bound hδ χ u
      have hA2 : 1 + 2 / (1 / 4) ≤ A := le_max_right _ _
      exact this.trans hA2
    have hinterp := hK (q : ℝ) A hqR hA0 (LeanLab.BHP1997.Decomp530a.regularPart χ)
      (LeanLab.BHP1997.Decomp530a.regularPart_entire χ) ⟨Cg, cg, hCg0, hcg0, hgrowth⟩
      hleft hright σ t (by linarith) (by linarith)
    have hreL : χ.LFunction ((σ : ℂ) + t * I) =
        LeanLab.BHP1997.Decomp530a.regularPart χ ((σ : ℂ) + t * I) +
          LeanLab.BHP1997.Decomp530a.poleResidue χ / (((σ : ℂ) + t * I) - 1) := by
      apply LeanLab.BHP1997.Decomp530a.LFunction_eq_regularPart_add_pole
      intro h
      have := congrArg Complex.im h
      simp at this
      rw [this] at ht
      norm_num at ht
    rw [hreL]
    have hpole : ‖LeanLab.BHP1997.Decomp530a.poleResidue χ / (((σ : ℂ) + t * I) - 1)‖ ≤ 1 := by
      rw [norm_div]
      have h1 := LeanLab.BHP1997.Decomp530a.poleResidue_norm_le χ
      have h2 : (1 : ℝ) ≤ ‖((σ : ℂ) + t * I) - 1‖ := by
        have h1 : |t| ≤ ‖((σ : ℂ) + t * I) - 1‖ := by
          have := Complex.abs_im_le_norm (((σ : ℂ) + t * I) - 1)
          simpa using this
        linarith
      calc ‖LeanLab.BHP1997.Decomp530a.poleResidue χ‖ / ‖((σ : ℂ) + t * I) - 1‖
          ≤ 1 / 1 := by gcongr
        _ = 1 := by norm_num
    have hexp : (1 + 1 / 4 - σ) / 2 ≤ 3 / 8 := by linarith
    have hrp : ‖LeanLab.BHP1997.Decomp530a.regularPart χ ((σ : ℂ) + t * I)‖ ≤
        K * A * ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) := by
      refine hinterp.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hbase1 hexp
    have hKA : 0 ≤ K * A := by positivity
    calc ‖LeanLab.BHP1997.Decomp530a.regularPart χ ((σ : ℂ) + t * I) +
          LeanLab.BHP1997.Decomp530a.poleResidue χ / (((σ : ℂ) + t * I) - 1)‖
        ≤ ‖LeanLab.BHP1997.Decomp530a.regularPart χ ((σ : ℂ) + t * I)‖ +
            ‖LeanLab.BHP1997.Decomp530a.poleResidue χ / (((σ : ℂ) + t * I) - 1)‖ := norm_add_le _ _
      _ ≤ K * A * ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) + 1 := add_le_add hrp hpole
      _ ≤ (K * A + 1) * ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) := by
          have hb1 : (1 : ℝ) ≤ ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) :=
            Real.one_le_rpow hbase1 (by norm_num)
          nlinarith
      _ ≤ max (K * A + 1) 5 * ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) := by
          apply mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- sigma >= 5/4: absolute convergence of the L-series
    have hL := LeanLab.BHP1997.Repair499Euler.LFunction_norm_le χ (s := (σ : ℂ) + t * I)
      (by simp; linarith)
    simp at hL
    have h1 : 1 + 1 / (σ - 1) ≤ 5 := by
      have hσ : σ - 1 ≥ 1 / 4 := by linarith
      have hpos : (0 : ℝ) < σ - 1 := by linarith
      have : 1 / (σ - 1) ≤ 4 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
    calc ‖χ.LFunction ((σ : ℂ) + t * I)‖ ≤ 1 + (σ - 1)⁻¹ := hL
      _ = 1 + 1 / (σ - 1) := by rw [one_div]
      _ ≤ 5 := h1
      _ ≤ max (K * A + 1) 5 * 1 := by
          rw [mul_one]; exact le_max_right _ _
      _ ≤ max (K * A + 1) 5 * ((q : ℝ) * (|t| + 1)) ^ (3 / 8 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Real.one_le_rpow hbase1 (by norm_num)
theorem taper1_mellinConvergent_one :
    MellinConvergent (fun y : ℝ => (taper 1 y : ℂ)) (1 : ℂ) := by
  have hcont : Continuous (fun y : ℝ => (taper 1 y : ℂ)) :=
    Complex.continuous_ofReal.comp taper1_cont
  have hloc : LocallyIntegrableOn (fun y : ℝ => (taper 1 y : ℂ)) (Set.Ioi 0) :=
    hcont.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : (fun y : ℝ => (taper 1 y : ℂ)) =O[Filter.atTop] (fun y : ℝ => y ^ (-(2 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with y hy
    have hz : taper 1 y = 0 := taper1_zero_two_le hy
    have hy2 : (0 : ℝ) ≤ y := by linarith
    simp [hz]
    positivity
  have hbot : (fun y : ℝ => (taper 1 y : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun y : ℝ => y ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    have he : ∀ᶠ y : ℝ in 𝓝 (0 : ℝ), y < 1 / 2 :=
      eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
    have hz : taper 1 y = 0 := taper1_zero_half_le hy.le
    simp [hz]
  exact mellinConvergent_of_isBigO_rpow hloc htop (by norm_num) hbot (by norm_num)
theorem taper1_inverse_line1 {r : ℝ} (hr : 0 < r) :
    (taper 1 r : ℂ) = (1 / (2 * Real.pi) : ℂ) *
      ∫ v : ℝ, (r : ℂ) ^ (-(1 + (v : ℂ) * I)) *
        mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 + (v : ℂ) * I) := by
  have hV : Complex.VerticalIntegrable (mellin (fun y : ℝ => (taper 1 y : ℂ))) 1 := by
    simpa only [Complex.VerticalIntegrable] using taper1_mellin_verticalIntegrable 1 (by norm_num) (by norm_num)
  have hcont : ContinuousAt (fun y : ℝ => (taper 1 y : ℂ)) r :=
    (Complex.continuous_ofReal.comp taper1_cont).continuousAt
  have h := mellinInv_mellin_eq 1 (fun y : ℝ => (taper 1 y : ℂ)) hr
    taper1_mellinConvergent_one hV hcont
  rw [← h]
  unfold mellinInv
  simp only [Complex.ofReal_one, Complex.real_smul, smul_eq_mul]
  have hcoef : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (1 / (2 * (Real.pi : ℂ))) := by
    push_cast
    try ring
  rw [hcoef]
theorem taper1_series_eq_line1
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y : ℝ} (hY : 0 < Y)
    (s : ℂ) (hs : s.re = 1 / 2) :
    (∑ j ∈ Finset.Icc 1 ⌊2 * Y⌋₊,
        χ (j : ZMod q) * (taper 1 ((j : ℝ) / Y) : ℂ) * (j : ℂ) ^ (-s))
      = (1 / (2 * Real.pi) : ℂ) *
          ∫ v : ℝ, mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 + (v : ℂ) * I) *
            (Y : ℂ) ^ (1 + (v : ℂ) * I) * χ.LFunction (s + 1 + (v : ℂ) * I) := by
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  let h : ℕ → ℝ → ℂ := fun j v => W (1 + (v : ℂ) * I) * (Y : ℂ) ^ (1 + (v : ℂ) * I) *
    (χ (j : ZMod q) * (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I)))
  have htsum : (∑ j ∈ Finset.Icc 1 ⌊2 * Y⌋₊,
        χ (j : ZMod q) * (taper 1 ((j : ℝ) / Y) : ℂ) * (j : ℂ) ^ (-s))
      = ∑' j : ℕ, χ (j : ZMod q) * (taper 1 ((j : ℝ) / Y) : ℂ) * (j : ℂ) ^ (-s) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊2 * Y⌋₊)]
    intro j hj
    by_cases hj0 : j = 0
    · subst j
      simp [taper1_zero_half_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hj2 : 2 * Y < (j : ℝ) := by
        have hgt : ⌊2 * Y⌋₊ < j := by
          by_contra hle
          exact hj (Finset.mem_Icc.mpr ⟨hj1, le_of_not_gt hle⟩)
        have h1 : (j : ℝ) ≥ (⌊2 * Y⌋₊ : ℝ) + 1 := by
          have : (⌊2 * Y⌋₊ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
          linarith
        have h2 : 2 * Y < (⌊2 * Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * Y)
        linarith
      have hjY : (2 : ℝ) ≤ (j : ℝ) / Y := by
        rw [le_div_iff₀ hY]
        linarith
      have hz : taper 1 ((j : ℝ) / Y) = 0 := taper1_zero_two_le hjY
      simp [hz]
  have hid (j : ℕ) (hj : 1 ≤ j) (v : ℝ) :
      W (1 + (v : ℂ) * I) * (Y : ℂ) ^ (1 + (v : ℂ) * I) *
          (χ (j : ZMod q) * (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I)))
        = χ (j : ZMod q) * (j : ℂ) ^ (-s) *
            ((((j : ℝ) / Y : ℝ) : ℂ) ^ (-(1 + (v : ℂ) * I)) * W (1 + (v : ℂ) * I)) := by
    have hjC : (j : ℂ) ≠ 0 := by
      have : j ≠ 0 := by omega
      exact_mod_cast this
    have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
    have hreal : ((((j : ℝ) / Y : ℝ) : ℂ)) = (j : ℂ) / (Y : ℂ) := by push_cast; ring
    have hdiv : (j : ℂ) / (Y : ℂ) = ((j : ℝ) : ℂ) / ((Y : ℝ) : ℂ) := by push_cast; ring
    rw [hreal, hdiv, Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg j) hY.le]
    have hYw_ne : ((Y : ℂ) ^ (-(1 + (v : ℂ) * I))) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl hYC)
    have hYiw : (((Y : ℂ) ^ (-1 - (v : ℂ) * I))⁻¹) = (Y : ℂ) ^ (1 + (v : ℂ) * I) := by
      rw [← Complex.cpow_neg]; congr 1; ring
    have hjpow : (j : ℂ) ^ (-s) * (j : ℂ) ^ (-1 - (v : ℂ) * I) =
        (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I)) := by
      rw [← Complex.cpow_add _ _ hjC]; congr 1; ring
    have hexp : -(1 + (v : ℂ) * I) = -1 - (v : ℂ) * I := by ring
    simp only [hexp]
    rw [div_eq_mul_inv, ← hjpow, ← hYiw]
    simp only [Complex.ofReal_natCast]
    ring
  have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hWcont : Continuous (fun v : ℝ => W (1 + (v : ℂ) * I)) :=
    taper1_mellin_differentiable.continuous.comp (by fun_prop)
  have hYcont : Continuous (fun v : ℝ => (Y : ℂ) ^ (1 + (v : ℂ) * I)) := by
    apply Continuous.const_cpow (by fun_prop)
    exact Or.inl hYC
  have hjcont : ∀ j : ℕ, Continuous (fun v : ℝ => (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I))) := by
    intro j
    by_cases hj0 : j = 0
    · subst j
      have : (fun v : ℝ => (((0 : ℕ) : ℂ) ^ (-(s + 1 + (v : ℂ) * I)))) = fun _ => 0 := by
        funext v
        simp only [Nat.cast_zero]
        apply Complex.zero_cpow
        intro hh
        have := congrArg Complex.re hh
        simp [hs] at this; norm_num at this
      rw [this]; exact continuous_const
    · have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
      exact Continuous.const_cpow (by fun_prop) (Or.inl hjC)
  have hcont : ∀ j : ℕ, Continuous (h j) := by
    intro j
    exact (hWcont.mul hYcont).mul (continuous_const.mul (hjcont j))
  have hzero0 : ∀ v : ℝ, h 0 v = 0 := by
    intro v
    dsimp only [h]
    have h0 : (((0 : ℕ) : ℂ) ^ (-(s + 1 + (v : ℂ) * I))) = 0 := by
      simp only [Nat.cast_zero]
      apply Complex.zero_cpow
      intro hh
      have := congrArg Complex.re hh
      simp [hs] at this; norm_num at this
    rw [h0]; ring
  have hWint : Integrable (fun v : ℝ => ‖W (1 + (v : ℂ) * I)‖) := by
    have hi := taper1_mellin_verticalIntegrable 1 (by norm_num) (by norm_num)
    exact hi.norm
  have hjnorm (j : ℕ) (hj0 : j ≠ 0) (v : ℝ) :
      ‖(j : ℂ) ^ (-(s + 1 + (v : ℂ) * I))‖ = (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hjc : (j : ℂ) = ((j : ℝ) : ℂ) := by push_cast; ring
    rw [hjc, Complex.norm_cpow_eq_rpow_re_of_pos hjpos]
    congr 1
    simp [hs]
    norm_num
  have hbound (j : ℕ) (hj0 : j ≠ 0) (v : ℝ) :
      ‖h j v‖ ≤ ‖W (1 + (v : ℂ) * I)‖ * (Y * (j : ℝ) ^ (-(3 / 2 : ℝ))) := by
    dsimp only [h]
    simp only [norm_mul]
    have hYnorm : ‖(Y : ℂ) ^ (1 + (v : ℂ) * I)‖ = Y := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp
    have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
    have hjp : 0 ≤ (j : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hjpos.le _
    rw [hYnorm, hjnorm j hj0 v]
    have hchin : ‖χ (j : ZMod q)‖ ≤ 1 := χ.norm_le_one _
    have hWnn : 0 ≤ ‖W (1 + (v : ℂ) * I)‖ := norm_nonneg _
    have h1 : ‖χ (j : ZMod q)‖ * (j : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 * (j : ℝ) ^ (-(3 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right hchin hjp
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hWnn hY.le)]
  have hint : ∀ j : ℕ, Integrable (h j) := by
    intro j
    have hmeas : AEStronglyMeasurable (h j) volume := (hcont j).aestronglyMeasurable
    by_cases hj0 : j = 0
    · subst j
      have hz : h 0 = fun _ => 0 := funext hzero0
      rw [hz]
      exact integrable_zero _ _ _
    · have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
      exact (hWint.mul_const (Y * (j : ℝ) ^ (-(3 / 2 : ℝ)))).mono' hmeas
        (Filter.Eventually.of_forall (hbound j hj0))
  have hsumint : Summable (fun j : ℕ => ∫ v : ℝ, ‖h j v‖) := by
    have hmaj : Summable (fun j : ℕ => (Y * (∫ v : ℝ, ‖W (1 + (v : ℂ) * I)‖)) *
        (j : ℝ) ^ (-(3 / 2 : ℝ))) :=
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3 / 2 : ℝ)) < -1)).mul_left _
    apply Summable.of_nonneg_of_le (fun j => by positivity) _ hmaj
    intro j
    by_cases hj0 : j = 0
    · subst j
      simp [hzero0]
    · calc ∫ v : ℝ, ‖h j v‖ ≤
            ∫ v : ℝ, ‖W (1 + (v : ℂ) * I)‖ * (Y * (j : ℝ) ^ (-(3 / 2 : ℝ))) := by
            apply integral_mono_ae (hint j).norm (hWint.mul_const _)
              (Filter.Eventually.of_forall (hbound j hj0))
        _ = (∫ v : ℝ, ‖W (1 + (v : ℂ) * I)‖) * (Y * (j : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [integral_mul_const]
        _ = (Y * (∫ v : ℝ, ‖W (1 + (v : ℂ) * I)‖)) * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
  have hterm : ∀ j : ℕ, χ (j : ZMod q) * (taper 1 ((j : ℝ) / Y) : ℂ) * (j : ℂ) ^ (-s)
      = (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, h j v := by
    intro j
    by_cases hj0 : j = 0
    · subst j
      simp [hzero0, taper1_zero_half_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj0
      have hr : 0 < (j : ℝ) / Y := div_pos hjpos hY
      have hinv := taper1_inverse_line1 (r := (j : ℝ) / Y) hr
      have key : ∫ v : ℝ, h j v = ∫ v : ℝ,
          χ (j : ZMod q) * (j : ℂ) ^ (-s) *
            ((((j : ℝ) / Y : ℝ) : ℂ) ^ (-(1 + (v : ℂ) * I)) * W (1 + (v : ℂ) * I)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun v => by
          dsimp only [h]
          exact (hid j hj1 v))
      rw [key, integral_const_mul, hinv]
      ring
  have hu_L (v : ℝ) : (∑' j : ℕ, χ (j : ZMod q) * (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I)))
      = χ.LFunction (s + 1 + (v : ℂ) * I) := by
    have hre : 1 < (s + 1 + (v : ℂ) * I).re := by
      have : (s + 1 + (v : ℂ) * I).re = s.re + 1 := by simp
      rw [this, hs]; norm_num
    rw [DirichletCharacter.LFunction_eq_LSeries χ hre, LSeries]
    apply tsum_congr
    intro j
    rw [LSeries.term_def]
    by_cases hj0 : j = 0
    · subst j
      have h0 : (((0 : ℕ) : ℂ) ^ (-(s + 1 + (v : ℂ) * I))) = 0 := by
        simp only [Nat.cast_zero]
        apply Complex.zero_cpow
        intro hh
        have := congrArg Complex.re hh
        have hre2 : (-(s + 1 + (v : ℂ) * I)).re = -(s.re + 1) := by simp
        rw [hre2, hs] at this
        norm_num at this
      rw [if_pos rfl, h0, mul_zero]
    · have hjC : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
      simp only [if_neg hj0]
      rw [Complex.cpow_neg]
      field_simp [hjC]
  rw [htsum]
  calc ∑' j : ℕ, χ (j : ZMod q) * (taper 1 ((j : ℝ) / Y) : ℂ) * (j : ℂ) ^ (-s)
      = ∑' j : ℕ, (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, h j v := tsum_congr hterm
    _ = (1 / (2 * Real.pi) : ℂ) * ∑' j : ℕ, ∫ v : ℝ, h j v := tsum_mul_left
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, ∑' j : ℕ, h j v := by
        rw [integral_tsum_of_summable_integral_norm hint hsumint]
    _ = (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, W (1 + (v : ℂ) * I) * (Y : ℂ) ^ (1 + (v : ℂ) * I) *
          χ.LFunction (s + 1 + (v : ℂ) * I) := by
        congr 1
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun v => by
          calc ∑' j : ℕ, h j v
              = ∑' j : ℕ, (W (1 + (v : ℂ) * I) * (Y : ℂ) ^ (1 + (v : ℂ) * I)) *
                  (χ (j : ZMod q) * (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I))) := by
                  apply tsum_congr; intro j; dsimp only [h]
            _ = (W (1 + (v : ℂ) * I) * (Y : ℂ) ^ (1 + (v : ℂ) * I)) *
                  ∑' j : ℕ, (χ (j : ZMod q) * (j : ℂ) ^ (-(s + 1 + (v : ℂ) * I))) :=
                  tsum_mul_left
            _ = (W (1 + (v : ℂ) * I) * (Y : ℂ) ^ (1 + (v : ℂ) * I)) *
                  χ.LFunction (s + 1 + (v : ℂ) * I) := by rw [hu_L v]
            _ = _ := by ring)
theorem cpow_Y_differentiable {Y : ℝ} (hY : 0 < Y) :
    Differentiable ℂ (fun u : ℂ => (Y : ℂ) ^ u) := by
  intro u
  have hYC : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  exact (((hasDerivAt_id u : HasDerivAt (fun z : ℂ => z) 1 u).const_cpow
    (Or.inl hYC))).differentiableAt
theorem LFunction_right_line_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) :
    ‖χ.LFunction (((3 / 2 : ℝ) : ℂ) + t * I)‖ ≤ 3 := by
  have hre : 1 < (((3 / 2 : ℝ) : ℂ) + t * I).re := by simp; norm_num
  have h := LeanLab.BHP1997.Repair499Euler.LFunction_norm_le χ
    (s := ((3 / 2 : ℝ) : ℂ) + t * I) hre
  have hre' : (((3 / 2 : ℝ) : ℂ) + t * I).re = 3 / 2 := by simp
  rw [hre', show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h
  calc ‖χ.LFunction (((3 / 2 : ℝ) : ℂ) + t * I)‖ ≤ 1 + 1 / (1 / 2 : ℝ) := h
    _ = 3 := by norm_num
theorem contour_residue_step
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y : ℝ} (hY : 0 < Y)
    (s : ℂ) (hs : s.re = 1 / 2) (n : ℕ) (hn : |s.im| < n) :
    RectangleIntegral'
        (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u * (Y : ℂ) ^ u *
          χ.LFunction (s + u))
        (-((n : ℝ) : ℂ) * I) (1 + ((n : ℝ) : ℂ) * I) =
      LeanLab.BHP1997.Decomp530a.poleResidue χ *
        mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (Y : ℂ) ^ (1 - s) := by
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  let F : ℂ → ℂ := fun u => W u * (Y : ℂ) ^ u * χ.LFunction (s + u)
  let z : ℂ := -((n : ℝ) : ℂ) * I
  let w : ℂ := 1 + ((n : ℝ) : ℂ) * I
  let A : ℂ := LeanLab.BHP1997.Decomp530a.poleResidue χ * W (1 - s) * (Y : ℂ) ^ (1 - s)
  have hzre : z.re = 0 := by simp [z]
  have hzim : z.im = -(n : ℝ) := by simp [z]
  have hwre : w.re = 1 := by simp [w]
  have hwim : w.im = (n : ℝ) := by simp [w]
  have hWdiff : Differentiable ℂ W := taper1_mellin_differentiable
  have hYdiff : Differentiable ℂ (fun u : ℂ => (Y : ℂ) ^ u) := cpow_Y_differentiable hY
  have hzle : z.re ≤ w.re := by rw [hzre, hwre]; norm_num
  have hzleI : z.im ≤ w.im := by rw [hzim, hwim]; linarith
  by_cases hχ : χ = 1
  · subst hχ
    have hp_re : (1 - s).re = 1 / 2 := by simp [hs]; norm_num
    have hp_im : (1 - s).im = -s.im := by simp
    have hpint : z.Rectangle w ∈ 𝓝 (1 - s) := by
      rw [rectangle_mem_nhds_iff, Complex.mem_reProdIm, hzre, hwre, hzim, hwim,
        Set.uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1),
        Set.uIoo_of_le (by linarith : -(n : ℝ) ≤ (n : ℝ)),
        Set.mem_Ioo, Set.mem_Ioo, hp_re, hp_im]
      have habs := abs_lt.mp hn
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith [habs.2], by linarith [habs.1]⟩⟩
    have hholo : HolomorphicOn F (z.Rectangle w \ {(1 - s)}) := by
      intro u hu
      have hne : s + u ≠ 1 := by
        intro h
        have hu' : u = 1 - s := by linear_combination h
        exact hu.2 (by simp [hu'])
      have hLd : DifferentiableAt ℂ (fun u : ℂ => (1 : DirichletCharacter ℂ q).LFunction (s + u)) u := by
        have h1 : DifferentiableAt ℂ (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) (s + u) :=
          DirichletCharacter.differentiableAt_LFunction (1 : DirichletCharacter ℂ q) (s + u) (Or.inl hne)
        exact h1.comp u (by fun_prop)
      exact ((hWdiff u).mul (hYdiff u)).mul hLd |>.differentiableWithinAt
    have hnear : (F - fun u : ℂ => A / (u - (1 - s))) =O[𝓝[≠] (1 - s)] (1 : ℂ → ℂ) := by
      let hfun : ℂ → ℂ := fun u => W u * (Y : ℂ) ^ u
      have hhdiff : Differentiable ℂ hfun := hWdiff.mul hYdiff
      let pr := LeanLab.BHP1997.Decomp530a.poleResidue (1 : DirichletCharacter ℂ q)
      let gfun : ℂ → ℂ := fun u => hfun u *
          LeanLab.BHP1997.Decomp530a.regularPart (1 : DirichletCharacter ℂ q) (s + u) +
        pr * dslope hfun (1 - s) u
      have hgcont : ContinuousAt gfun (1 - s) := by
        have hreg : ContinuousAt (fun u : ℂ =>
            LeanLab.BHP1997.Decomp530a.regularPart (1 : DirichletCharacter ℂ q) (s + u)) (1 - s) :=
          (LeanLab.BHP1997.Decomp530a.regularPart_entire _).continuous.continuousAt.comp
            (by fun_prop)
        have hdiffds : DifferentiableAt ℂ (dslope hfun (1 - s)) (1 - s) := by
          have hds : DifferentiableOn ℂ (dslope hfun (1 - s)) Set.univ :=
            (Complex.differentiableOn_dslope (f := hfun) (c := 1 - s)
              (s := Set.univ) (by simp)).mpr hhdiff.differentiableOn
          exact hds.differentiableAt (by simp)
        exact (hhdiff.continuous.continuousAt.mul hreg).add
          (continuousAt_const.mul hdiffds.continuousAt)
      have hbound : (F - fun u : ℂ => A / (u - (1 - s))) =ᶠ[𝓝[≠] (1 - s)] gfun := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hup : u ≠ 1 - s := hu
        have hsone : s + u ≠ 1 := by
          intro h
          have hu' : u = 1 - s := by linear_combination h
          exact hup hu'
        have hdslope : dslope hfun (1 - s) u = (hfun u - hfun (1 - s)) / (u - (1 - s)) := by
          rw [dslope_of_ne _ hup, slope_def_field]
        simp only [Pi.sub_apply]
        dsimp only [F, gfun, A, pr, hfun]
        rw [LeanLab.BHP1997.Decomp530a.LFunction_eq_regularPart_add_pole
          (χ := (1 : DirichletCharacter ℂ q)) (s := s + u) hsone]
        have hden : s + u - 1 = u - (1 - s) := by ring
        rw [hden, hdslope]
        field_simp [hup]
        ring
      have hcont_O : gfun =O[𝓝[≠] (1 - s)] (1 : ℂ → ℂ) :=
        (hgcont.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      exact hcont_O.congr' hbound.symm (by filter_upwards; simp)
    have hres := ResidueTheoremOnRectangleWithSimplePole' (f := F) (z := z) (w := w)
      (p := 1 - s) (A := A) hzle hzleI hpint hholo hnear
    simpa [RectangleIntegral', A, F, W, z, w] using hres
  · have hholo : HolomorphicOn F (z.Rectangle w) := by
      intro u _
      have hLd : DifferentiableAt ℂ (fun u : ℂ => χ.LFunction (s + u)) u := by
        have h1 : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) (s + u) :=
          (DirichletCharacter.differentiable_LFunction hχ) (s + u)
        exact h1.comp u (by fun_prop)
      exact ((hWdiff u).mul (hYdiff u)).mul hLd |>.differentiableWithinAt
    have hv : RectangleIntegral F z w = 0 := hholo.vanishesOnRectangle subset_rfl
    have hpzero : LeanLab.BHP1997.Decomp530a.poleResidue χ = 0 := by
      simp [LeanLab.BHP1997.Decomp530a.poleResidue, hχ]
    have hzero : RectangleIntegral' F z w = 0 := by
      rw [RectangleIntegral', hv, smul_zero]
    simpa [F, z, w, A, hpzero] using hzero
theorem contour_vertical_step
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y : ℝ} (hY : 0 < Y)
    (s : ℂ) (hs : s.re = 1 / 2) (n : ℕ) (hn : |s.im| < n) :
    (∫ v in (-(n : ℝ))..(n : ℝ),
        mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 + (v : ℂ) * I) *
          (Y : ℂ) ^ (1 + (v : ℂ) * I) * χ.LFunction (s + (1 + (v : ℂ) * I)))
      - (∫ v in (-(n : ℝ))..(n : ℝ),
        mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I) *
          (Y : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I))
      = 2 * Real.pi *
          (LeanLab.BHP1997.Decomp530a.poleResidue χ *
            mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (Y : ℂ) ^ (1 - s)) +
        I * ((∫ x in (0 : ℝ)..1,
            mellin (fun y : ℝ => (taper 1 y : ℂ)) ((x : ℂ) + (-(n : ℝ) : ℂ) * I) *
              (Y : ℂ) ^ ((x : ℂ) + (-(n : ℝ) : ℂ) * I) *
              χ.LFunction (s + ((x : ℂ) + (-(n : ℝ) : ℂ) * I)))
          - (∫ x in (0 : ℝ)..1,
            mellin (fun y : ℝ => (taper 1 y : ℂ)) ((x : ℂ) + ((n : ℝ) : ℂ) * I) *
              (Y : ℂ) ^ ((x : ℂ) + ((n : ℝ) : ℂ) * I) *
              χ.LFunction (s + ((x : ℂ) + ((n : ℝ) : ℂ) * I)))) := by
  let F : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u * (Y : ℂ) ^ u *
    χ.LFunction (s + u)
  let A : ℂ := LeanLab.BHP1997.Decomp530a.poleResidue χ *
    mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (Y : ℂ) ^ (1 - s)
  let H : ℂ := (∫ x in (0 : ℝ)..1, F ((x : ℂ) + ((↑(-(n : ℝ)) : ℂ)) * I)) -
    (∫ x in (0 : ℝ)..1, F ((x : ℂ) + ((↑(n : ℝ) : ℂ)) * I))
  let V1 : ℂ := ∫ y in (-(n : ℝ))..(n : ℝ), F (((1 : ℝ) : ℂ) + (y : ℂ) * I)
  let V0 : ℂ := ∫ y in (-(n : ℝ))..(n : ℝ), F (((0 : ℝ) : ℂ) + (y : ℂ) * I)
  have hres := contour_residue_step q χ hY s hs n hn
  change RectangleIntegral' F (-((n : ℝ) : ℂ) * I) (1 + ((n : ℝ) : ℂ) * I) = A at hres
  unfold RectangleIntegral' RectangleIntegral HIntegral VIntegral at hres
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, neg_zero,
    zero_mul, one_mul, sub_self, neg_neg] at hres
  have hres' : (1 / (2 * (Real.pi : ℂ) * I)) * (H + I * V1 - I * V0) = A := by
    rw [← hres]
    simp only [smul_eq_mul, H, V1, V0]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hc : (2 * (Real.pi : ℂ) * I) * (1 / (2 * (Real.pi : ℂ) * I)) = 1 := by
    field_simp [hpi]
  have hstep : H + I * V1 - I * V0 = 2 * (Real.pi : ℂ) * I * A := by
    have := congrArg (fun z => (2 * (Real.pi : ℂ) * I) * z) hres'
    rw [← mul_assoc, hc, one_mul] at this
    exact this
  have hI2 : (I : ℂ) * I = -1 := I_mul_I
  have hsol : V1 - V0 = 2 * (Real.pi : ℂ) * A + I * H := by
    have := congrArg (fun z => I * z) hstep
    have hleft : I * (H + I * V1 - I * V0) = I * H - V1 + V0 := by
      linear_combination (V1 - V0) * hI2
    have hright : I * (2 * (Real.pi : ℂ) * I * A) = -(2 * (Real.pi : ℂ) * A) := by
      linear_combination (2 * (Real.pi : ℂ) * A) * hI2
    rw [hleft, hright] at this
    linear_combination -this
  have hfin : V1 - V0 = 2 * Real.pi * A + I * H := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sub] using hsol
  simpa [F, A, H, V1, V0, Complex.ofReal_neg] using hfin
theorem integrable_one_add_abs_rpow :
    Integrable (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) := by
  have ha : (-(3 / 2 : ℝ)) < -1 := by norm_num
  have hpos : IntegrableOn (fun x : ℝ => (x + 1) ^ (-(3 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by norm_num : -(1 : ℝ) < 0)
  have hpos' : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (Set.Ioi (0 : ℝ)) := by
    apply hpos.congr_fun _ measurableSet_Ioi
    intro x hx
    dsimp only
    have hx' : 0 ≤ x := le_of_lt (Set.mem_Ioi.mp hx)
    rw [abs_of_nonneg hx']
    ring_nf
  have hneg0 : IntegrableOn (fun x : ℝ => (1 - x) ^ (-(3 / 2 : ℝ))) (Set.Iio (0 : ℝ)) := by
    have h := hpos.comp_neg
    have hset : -(Set.Ioi (0 : ℝ)) = Set.Iio (0 : ℝ) := by
      ext x; simp [Set.mem_neg]
    rw [hset] at h
    apply h.congr_fun _ measurableSet_Iio
    intro x _
    dsimp only
    ring_nf
  have hneg : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (Set.Iio (0 : ℝ)) := by
    apply hneg0.congr_fun _ measurableSet_Iio
    intro x hx
    dsimp only
    have hx' : x < 0 := Set.mem_Iio.mp hx
    rw [abs_of_neg hx']
    ring_nf
  have hIic : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ))) (Set.Iic (0 : ℝ)) :=
    (integrableOn_Iic_iff_integrableOn_Iio).mpr hneg
  have hunion : IntegrableOn (fun x : ℝ => (1 + |x|) ^ (-(3 / 2 : ℝ)))
      (Set.Iic 0 ∪ Set.Ioi 0) := hIic.union hpos'
  have hu : (Set.Iic (0 : ℝ) ∪ Set.Ioi 0) = Set.univ := by
    ext x
    by_cases h : x ≤ 0
    · simp [h]
    · simp [h, le_of_lt (lt_of_not_ge h)]
  rw [hu, integrableOn_univ] at hunion
  exact hunion
theorem blockF_differentiableAt (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (s u : ℂ) (h : χ ≠ 1 ∨ s + u ≠ 1) :
    DifferentiableAt ℂ (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u * (Y : ℂ) ^ u *
      χ.LFunction (s + u)) u := by
  have hW : DifferentiableAt ℂ (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u) u :=
    taper1_mellin_differentiable u
  have hYd : DifferentiableAt ℂ (fun u : ℂ => (Y : ℂ) ^ u) u := cpow_Y_differentiable hY u
  have hL : DifferentiableAt ℂ (fun u : ℂ => χ.LFunction (s + u)) u := by
    have h1 : DifferentiableAt ℂ (DirichletCharacter.LFunction χ) (s + u) := by
      rcases h with h | h
      · exact DirichletCharacter.differentiable_LFunction h (s + u)
      · exact DirichletCharacter.differentiableAt_LFunction χ (s + u) (Or.inl h)
    exact h1.comp u (by fun_prop)
  exact (hW.mul hYd).mul hL
theorem blockF_cont_linear (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (s c d : ℂ)
    (h : ∀ x : ℝ, χ ≠ 1 ∨ s + ((x : ℂ) * d + c) ≠ 1) :
    Continuous (fun x : ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) ((x : ℂ) * d + c) *
      (Y : ℂ) ^ ((x : ℂ) * d + c) * χ.LFunction (s + ((x : ℂ) * d + c))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hd : DifferentiableAt ℂ (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u *
      (Y : ℂ) ^ u * χ.LFunction (s + u)) ((x : ℂ) * d + c) :=
    blockF_differentiableAt q χ hY s ((x : ℂ) * d + c) (h x)
  have hp : DifferentiableAt ℝ (fun x : ℝ => (x : ℂ) * d + c) x := by fun_prop
  have hdR : DifferentiableAt ℝ (fun u : ℂ => mellin (fun y : ℝ => (taper 1 y : ℂ)) u *
      (Y : ℂ) ^ u * χ.LFunction (s + u)) ((x : ℂ) * d + c) := hd.restrictScalars ℝ
  exact (hdR.comp x hp).continuousAt
theorem blockF_vertical_bounds (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (s : ℂ) (hs : s.re = 1 / 2) :
    ∃ K1 K0 : ℝ, 0 ≤ K1 ∧ 0 ≤ K0 ∧
      (∀ v : ℝ, ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 + (v : ℂ) * I) *
          (Y : ℂ) ^ (1 + (v : ℂ) * I) * χ.LFunction (s + (1 + (v : ℂ) * I))‖ ≤
        K1 * (1 + v ^ 2)⁻¹) ∧
      (∀ v : ℝ, ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I) *
          (Y : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I)‖ ≤
        K0 * (1 + |v|) ^ (-(3 / 2 : ℝ))) := by
  obtain ⟨CW, hCW0, hCW⟩ := taper1_mellin_bound_strip
  obtain ⟨CL1, hCL10, hCL1⟩ := LFunction_half_bound
  have hnormY (u : ℂ) (h0 : 0 ≤ u.re) (h1 : u.re ≤ 1) : ‖(Y : ℂ) ^ u‖ ≤ max 1 Y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    rcases le_total 1 Y with h | h
    · rw [max_eq_right h]
      calc Y ^ u.re ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h h1
        _ = Y := Real.rpow_one Y
    · rw [max_eq_left h]
      exact Real.rpow_le_one hY.le h h0
  refine ⟨CW * (max 1 Y) * 3,
    2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (CW * CL1 * (q : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ)),
    by positivity, by positivity, ?_, ?_⟩
  · intro v
    have hW := hCW (1 + (v : ℂ) * I) (by simp) (by simp)
    have him : ((1 : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [him] at hW
    have hYb := hnormY (1 + (v : ℂ) * I) (by simp) (by simp)
    have hLb : ‖χ.LFunction (s + (1 + (v : ℂ) * I))‖ ≤ 3 := by
      have heq : s + (1 + (v : ℂ) * I) = ((3 / 2 : ℝ) : ℂ) + ((s.im + v : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hs] <;> push_cast <;> ring
      rw [heq]
      exact LFunction_right_line_bound q χ (s.im + v)
    rw [norm_mul, norm_mul]
    calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 + (v : ℂ) * I)‖ *
          ‖(Y : ℂ) ^ (1 + (v : ℂ) * I)‖ *
          ‖χ.LFunction (s + (1 + (v : ℂ) * I))‖
        ≤ (CW / (1 + |v| ^ 2)) * max 1 Y * 3 := by
          apply mul_le_mul (mul_le_mul hW hYb (norm_nonneg _) (by positivity)) hLb
            (norm_nonneg _) (by positivity)
      _ = CW * (max 1 Y) * 3 * (1 + v ^ 2)⁻¹ := by rw [sq_abs, div_eq_mul_inv]; ring
  · intro v
    have hW := hCW ((v : ℂ) * I) (by simp) (by simp)
    have him : (((v : ℂ) * I).im) = v := by simp
    rw [him] at hW
    have hYb : ‖(Y : ℂ) ^ ((v : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp
    have hLb : ‖χ.LFunction (s + (v : ℂ) * I)‖ ≤
        CL1 * ((q : ℝ) * (|s.im + v| + 1)) ^ (1 / 2 : ℝ) := by
      have heq : s + (v : ℂ) * I = Thm4.half (s.im + v) := by
        apply Complex.ext <;> simp [Thm4.half, hs] <;> push_cast <;> ring
      rw [heq]
      exact hCL1 q χ (s.im + v) (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    rw [norm_mul, norm_mul, hYb, mul_one]
    have h1 : ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I)‖ ≤ CW * (1 + v ^ 2)⁻¹ := by
      rw [div_eq_mul_inv] at hW; simpa [sq_abs] using hW
    have hsqv : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by
      nlinarith [sq_abs v, abs_nonneg v, sq_nonneg (|v| - 1)]
    have h2 : (1 + v ^ 2)⁻¹ ≤ 2 * (1 + |v|) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + |v|) 2, Real.rpow_two]
      have hpos2 : (0 : ℝ) < (1 + |v|) ^ 2 := by positivity
      have h2' : 2 * ((1 + |v|) ^ 2)⁻¹ = 2 / (1 + |v|) ^ 2 := by rw [div_eq_mul_inv]
      rw [h2', le_div_iff₀ hpos2]
      calc (1 + v ^ 2)⁻¹ * (1 + |v|) ^ 2 ≤ (1 + v ^ 2)⁻¹ * (2 * (1 + v ^ 2)) := by
              apply mul_le_mul_of_nonneg_left hsqv (by positivity)
        _ = 2 := by field_simp
    have hbase2 : ((q : ℝ) * (|s.im + v| + 1)) ≤
        (q : ℝ) * (2 * (|s.im| + 1) * (1 + |v|)) := by
      have h1 : |s.im + v| + 1 ≤ 2 * (|s.im| + 1) * (1 + |v|) := by
        have := abs_add_le s.im v
        nlinarith [abs_nonneg s.im, abs_nonneg v]
      exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
    have hstep : ((q : ℝ) * (|s.im + v| + 1)) ^ (1 / 2 : ℝ) ≤
        (q : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ) *
          (1 + |v|) ^ (1 / 2 : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) hbase2 (by norm_num)).trans_eq ?_
      rw [show (q : ℝ) * (2 * (|s.im| + 1) * (1 + |v|)) =
          (q : ℝ) * (2 : ℝ) * (|s.im| + 1) * (1 + |v|) by ring]
      rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have hmul : ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I)‖ *
        ‖χ.LFunction (s + (v : ℂ) * I)‖ ≤
        CW * CL1 * (q : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ) *
          ((1 + |v|) ^ (1 / 2 : ℝ) * (1 + v ^ 2)⁻¹) := by
      calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I)‖ *
            ‖χ.LFunction (s + (v : ℂ) * I)‖
          ≤ (CW * (1 + v ^ 2)⁻¹) * (CL1 * ((q : ℝ) * (|s.im + v| + 1)) ^ (1 / 2 : ℝ)) :=
            mul_le_mul h1 hLb (norm_nonneg _) (by positivity)
        _ ≤ (CW * (1 + v ^ 2)⁻¹) * (CL1 * ((q : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) *
              (|s.im| + 1) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (1 / 2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hstep (le_of_lt hCL10)
        _ = CW * CL1 * (q : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ) *
              ((1 + |v|) ^ (1 / 2 : ℝ) * (1 + v ^ 2)⁻¹) := by ring
    refine hmul.trans ?_
    have hup : (1 + |v|) ^ (1 / 2 : ℝ) * (1 + v ^ 2)⁻¹ ≤ 2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by
      calc (1 + |v|) ^ (1 / 2 : ℝ) * (1 + v ^ 2)⁻¹
          ≤ (1 + |v|) ^ (1 / 2 : ℝ) * (2 * (1 + |v|) ^ (-(2 : ℝ))) := by gcongr
        _ = 2 * ((1 + |v|) ^ (1 / 2 : ℝ) * (1 + |v|) ^ (-(2 : ℝ))) := by ring
        _ = 2 * (1 + |v|) ^ ((1 / 2 : ℝ) + -(2 : ℝ)) := by
            rw [Real.rpow_add (by positivity : (0:ℝ) < 1 + |v|)]
        _ = 2 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by norm_num
    calc CW * CL1 * (q : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ) *
          ((1 + |v|) ^ (1 / 2 : ℝ) * (1 + v ^ 2)⁻¹)
        ≤ CW * CL1 * (q : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ) *
            (2 * (1 + |v|) ^ (-(3 / 2 : ℝ))) := by gcongr
      _ = 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (CW * CL1 * (q : ℝ) ^ (1 / 2 : ℝ) * (|s.im| + 1) ^ (1 / 2 : ℝ)) *
            (1 + |v|) ^ (-(3 / 2 : ℝ)) := by ring
theorem blockF_horizontal_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (s : ℂ) (hs : s.re = 1 / 2) :
    ∃ KH : ℝ, 0 ≤ KH ∧ ∀ (n : ℕ), 4 + |s.im| ≤ (n : ℝ) → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 →
      ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + ((-(n : ℝ)) : ℂ) * I) *
          (Y : ℂ) ^ ((σ : ℂ) + ((-(n : ℝ)) : ℂ) * I) *
          χ.LFunction (s + ((σ : ℂ) + ((-(n : ℝ)) : ℂ) * I))‖ ≤
        KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) ∧
      ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + ((n : ℝ) : ℂ) * I) *
          (Y : ℂ) ^ ((σ : ℂ) + ((n : ℝ) : ℂ) * I) *
          χ.LFunction (s + ((σ : ℂ) + ((n : ℝ) : ℂ) * I))‖ ≤
        KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
  obtain ⟨CW, hCW0, hCW⟩ := taper1_mellin_bound_strip
  obtain ⟨CL2, hCL20, hCL2⟩ := LFunction_strip_bound
  have hnormY (u : ℂ) (h0 : 0 ≤ u.re) (h1 : u.re ≤ 1) : ‖(Y : ℂ) ^ u‖ ≤ max 1 Y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]
    rcases le_total 1 Y with h | h
    · rw [max_eq_right h]
      calc Y ^ u.re ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h h1
        _ = Y := Real.rpow_one Y
    · rw [max_eq_left h]
      exact Real.rpow_le_one hY.le h h0
  refine ⟨CW * (max 1 Y) * (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)), by positivity, ?_⟩
  intro n hn σ hσ0 hσ1
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ |s.im| := abs_nonneg _
    linarith
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hgen : ∀ τ : ℝ, |τ| = (n : ℝ) →
      ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + (τ : ℂ) * I) *
        (Y : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I) *
        χ.LFunction (s + ((σ : ℂ) + (τ : ℂ) * I))‖ ≤
        CW * (max 1 Y) * (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
    intro τ hτ
    have hτabs : |τ| = (n : ℝ) := hτ
    have hτge : (4 : ℝ) + |s.im| ≤ |τ| := by rw [hτabs]; exact hn
    have hτpos : (0 : ℝ) < |τ| := by linarith [abs_nonneg s.im]
    have hτ2 : (2 : ℝ) ≤ |s.im + τ| := by
      have h := abs_add_le (s.im + τ) (-s.im)
      have he : s.im + τ + -s.im = τ := by ring
      rw [he, abs_neg] at h
      have habs : |s.im| = |-s.im| := (abs_neg s.im).symm
      linarith
    have hW := hCW ((σ : ℂ) + (τ : ℂ) * I) (by simp [hσ0]) (by simp [hσ1])
    have him : (((σ : ℂ) + (τ : ℂ) * I).im) = τ := by simp
    rw [him] at hW
    have hYb := hnormY ((σ : ℂ) + (τ : ℂ) * I) (by simp [hσ0]) (by simp [hσ1])
    have hLb : ‖χ.LFunction (s + ((σ : ℂ) + (τ : ℂ) * I))‖ ≤
        CL2 * ((q : ℝ) * (|s.im + τ| + 1)) ^ (3 / 8 : ℝ) := by
      have hre : (s + ((σ : ℂ) + (τ : ℂ) * I)).re = 1 / 2 + σ := by simp [hs]
      have him2 : (s + ((σ : ℂ) + (τ : ℂ) * I)).im = s.im + τ := by simp
      have h1 : (1 / 2 : ℝ) ≤ (s + ((σ : ℂ) + (τ : ℂ) * I)).re := by rw [hre]; linarith
      have h2 : (s + ((σ : ℂ) + (τ : ℂ) * I)).re ≤ 3 / 2 := by rw [hre]; linarith
      have h3 : (2 : ℝ) ≤ |(s + ((σ : ℂ) + (τ : ℂ) * I)).im| := by rw [him2]; exact hτ2
      have h := hCL2 q χ ((s + ((σ : ℂ) + (τ : ℂ) * I)).re) ((s + ((σ : ℂ) + (τ : ℂ) * I)).im)
          (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)) h1 h2 h3
      rwa [Complex.re_add_im, him2] at h
    have hW' : ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        CW * |τ| ^ (-(2 : ℝ)) := by
      have hW0 : ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
          CW * (1 + |τ| ^ 2)⁻¹ := by
        rw [div_eq_mul_inv] at hW
        simpa [sq_abs] using hW
      have hsq : |τ| ^ 2 ≤ 1 + |τ| ^ 2 := by linarith
      calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)‖
          ≤ CW * (1 + |τ| ^ 2)⁻¹ := hW0
        _ ≤ CW * |τ| ^ (-(2 : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ hCW0
            rw [Real.rpow_neg (le_of_lt hτpos) 2, Real.rpow_two]
            exact inv_anti₀ (by positivity) hsq
    have hbase : (q : ℝ) * (|s.im + τ| + 1) ≤ (2 * (q : ℝ)) * |τ| := by
      have h1 : |s.im + τ| + 1 ≤ 2 * |τ| := by
        have := abs_add_le s.im τ
        have h2 : (1 : ℝ) ≤ |τ| := by linarith
        linarith
      calc (q : ℝ) * (|s.im + τ| + 1) ≤ (q : ℝ) * (2 * |τ|) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q)
        _ = (2 * (q : ℝ)) * |τ| := by ring
    have hLb2 : ‖χ.LFunction (s + ((σ : ℂ) + (τ : ℂ) * I))‖ ≤
        (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) * |τ| ^ (3 / 8 : ℝ) := by
      refine hLb.trans ?_
      have hr := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 3 / 8)
      calc CL2 * ((q : ℝ) * (|s.im + τ| + 1)) ^ (3 / 8 : ℝ)
          ≤ CL2 * ((2 * (q : ℝ)) * |τ|) ^ (3 / 8 : ℝ) := by
            exact mul_le_mul_of_nonneg_left hr (le_of_lt hCL20)
        _ = (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) * |τ| ^ (3 / 8 : ℝ) := by
            rw [Real.mul_rpow (by positivity) (le_of_lt hτpos)]
            ring
    rw [norm_mul, norm_mul]
    calc ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)‖ *
          ‖(Y : ℂ) ^ ((σ : ℂ) + (τ : ℂ) * I)‖ *
          ‖χ.LFunction (s + ((σ : ℂ) + (τ : ℂ) * I))‖
        ≤ (CW * |τ| ^ (-(2 : ℝ))) * max 1 Y * ((CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) * |τ| ^ (3 / 8 : ℝ)) := by
          apply mul_le_mul (mul_le_mul hW' hYb (norm_nonneg _) (by positivity)) hLb2
            (norm_nonneg _) (by positivity)
      _ = CW * (max 1 Y) * (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) *
            (|τ| ^ (-(2 : ℝ)) * |τ| ^ (3 / 8 : ℝ)) := by ring
      _ = CW * (max 1 Y) * (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) * |τ| ^ (-(13 / 8 : ℝ)) := by
            rw [← Real.rpow_add hτpos]; congr 2; norm_num
      _ = CW * (max 1 Y) * (CL2 * (2 * (q : ℝ)) ^ (3 / 8 : ℝ)) * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
            rw [hτabs]
  constructor
  · have h := hgen (-(n : ℝ)) (by rw [abs_neg, abs_of_nonneg (le_of_lt hnpos)])
    simpa only [Complex.ofReal_neg] using h
  · have h := hgen (n : ℝ) (abs_of_nonneg (le_of_lt hnpos))
    simpa only [Complex.ofReal_natCast] using h
theorem smoothed_L_sum_identity
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {Y : ℝ} (hY : 0 < Y)
    (s : ℂ) (hs : s.re = 1 / 2) :
    (∑ j ∈ Finset.Icc 1 ⌊2 * Y⌋₊,
        χ (j : ZMod q) * (taper 1 ((j : ℝ) / Y) : ℂ) * (j : ℂ) ^ (-s))
      = LeanLab.BHP1997.Decomp530a.poleResidue χ *
          mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (Y : ℂ) ^ (1 - s) +
        (1 / (2 * Real.pi) : ℂ) *
          ∫ v : ℝ, mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I) *
            (Y : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I) := by
  let F : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u * (Y : ℂ) ^ u *
    χ.LFunction (s + u)
  let A : ℂ := LeanLab.BHP1997.Decomp530a.poleResidue χ *
    mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (Y : ℂ) ^ (1 - s)
  obtain ⟨K1, K0, hK10, hK00, h1b, h0b⟩ := blockF_vertical_bounds q χ hY s hs
  obtain ⟨KH, hKH0, hHb⟩ := blockF_horizontal_bound q χ hY s hs
  -- continuity along the two vertical lines
  have hv1 : ∀ v : ℝ, s + (1 + (v : ℂ) * I) ≠ 1 := by
    intro v hh
    have hre := congrArg Complex.re hh
    simp [hs] at hre
  have hv0 : ∀ v : ℝ, s + ((v : ℂ) * I) ≠ 1 := by
    intro v hh
    have hre := congrArg Complex.re hh
    simp [hs] at hre
  have hv1' : ∀ v : ℝ, s + ((v : ℂ) * I + 1) ≠ 1 := by
    intro v hh
    have hre := congrArg Complex.re hh
    simp [hs] at hre
  have hv0' : ∀ v : ℝ, s + ((v : ℂ) * I + 0) ≠ 1 := by
    intro v hh
    have hre := congrArg Complex.re hh
    simp [hs] at hre
  have hcont1 : Continuous (fun v : ℝ => F (1 + (v : ℂ) * I)) := by
    have he : (fun v : ℝ => F (1 + (v : ℂ) * I)) = (fun v : ℝ => F ((v : ℂ) * I + 1)) := by
      funext v; dsimp only [F]; rw [show (v : ℂ) * I + 1 = 1 + (v : ℂ) * I by ring]
    rw [he]
    exact blockF_cont_linear q χ hY s 1 I (fun v => by
      by_cases hχ : χ = 1
      · right; subst hχ; exact hv1' v
      · left; exact hχ)
  have hcont0 : Continuous (fun v : ℝ => F ((v : ℂ) * I)) := by
    have he : (fun v : ℝ => F ((v : ℂ) * I)) = (fun v : ℝ => F ((v : ℂ) * I + 0)) := by
      funext v; dsimp only [F]; rw [add_zero]
    rw [he]
    exact blockF_cont_linear q χ hY s 0 I (fun v => by
      by_cases hχ : χ = 1
      · right; subst hχ; exact hv0' v
      · left; exact hχ)
  have hint1 : Integrable (fun v : ℝ => F (1 + (v : ℂ) * I)) := by
    refine (integrable_inv_one_add_sq.const_mul K1).mono' hcont1.aestronglyMeasurable ?_
    filter_upwards with v
    have hb := h1b v
    have hnn : 0 ≤ K1 * (1 + v ^ 2)⁻¹ := by positivity
    dsimp only [F]
    rw [norm_mul, norm_mul]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hb
  have hint0 : Integrable (fun v : ℝ => F ((v : ℂ) * I)) := by
    refine (integrable_one_add_abs_rpow.const_mul K0).mono' hcont0.aestronglyMeasurable ?_
    filter_upwards with v
    have hb := h0b v
    have hnn : 0 ≤ K0 * (1 + |v|) ^ (-(3 / 2 : ℝ)) := by positivity
    dsimp only [F]
    rw [norm_mul, norm_mul]
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hb
  -- limits of the vertical integrals
  have ha : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
  have hbt : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ => ∫ v in (-(n : ℝ))..(n : ℝ), F (1 + (v : ℂ) * I))
      atTop (𝓝 (∫ v : ℝ, F (1 + (v : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint1 ha hbt
  have hlim0 : Tendsto (fun n : ℕ => ∫ v in (-(n : ℝ))..(n : ℝ), F ((v : ℂ) * I))
      atTop (𝓝 (∫ v : ℝ, F ((v : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint0 ha hbt
  -- horizontal remainder
  let Hfun : ℕ → ℂ := fun n => (∫ x in (0 : ℝ)..1, F ((x : ℂ) + (-(n : ℝ) : ℂ) * I)) -
    (∫ x in (0 : ℝ)..1, F ((x : ℂ) + ((n : ℝ) : ℂ) * I))
  have hlimH : Tendsto Hfun atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ => 2 * KH * (n : ℝ) ^ (-(13 / 8 : ℝ))) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 13 / 8)).comp hbt
      simpa using h.const_mul (2 * KH)
    apply squeeze_zero_norm' (a := fun n : ℕ => 2 * KH * (n : ℝ) ^ (-(13 / 8 : ℝ))) _ hmaj
    filter_upwards [eventually_ge_atTop (⌈4 + |s.im|⌉₊ : ℕ)] with n hn
    have hnR : (4 : ℝ) + |s.im| ≤ (n : ℝ) := by
      have hle : (⌈4 + |s.im|⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil (4 + |s.im|)]
    have hb := hHb n hnR
    -- continuity of the horizontal integrands
    have hcr : Continuous (fun x : ℝ => F ((x : ℂ) * 1 + (-(n : ℝ) : ℂ) * I)) := by
      apply blockF_cont_linear q χ hY s ((-(n : ℝ) : ℂ) * I) 1
      intro x
      by_cases hχ : χ = 1
      · right; subst hχ
        intro hh
        have hre := congrArg Complex.re hh
        have him := congrArg Complex.im hh
        simp [hs] at hre him
        nlinarith [abs_nonneg s.im, le_abs_self s.im, neg_le_abs s.im]
      · left; exact hχ
    have hcl : Continuous (fun x : ℝ => F ((x : ℂ) * 1 + ((n : ℝ) : ℂ) * I)) := by
      apply blockF_cont_linear q χ hY s (((n : ℝ) : ℂ) * I) 1
      intro x
      by_cases hχ : χ = 1
      · right; subst hχ
        intro hh
        have hre := congrArg Complex.re hh
        have him := congrArg Complex.im hh
        simp [hs] at hre him
        nlinarith [abs_nonneg s.im, le_abs_self s.im, neg_le_abs s.im]
      · left; exact hχ
    have hsplit : ‖Hfun n‖ ≤ 2 * KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
      dsimp only [Hfun]
      refine (norm_sub_le _ _).trans ?_
      have hI1 : ‖∫ x in (0 : ℝ)..1, F ((x : ℂ) + (-(n : ℝ) : ℂ) * I)‖ ≤
          KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
        refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
        calc ∫ x in (0 : ℝ)..1, ‖F ((x : ℂ) + (-(n : ℝ) : ℂ) * I)‖
            ≤ ∫ _ in (0 : ℝ)..1, (KH * (n : ℝ) ^ (-(13 / 8 : ℝ))) := by
              apply intervalIntegral.integral_mono_on (by norm_num)
              · have he : (fun x : ℝ => ‖F ((x : ℂ) + (-(n : ℝ) : ℂ) * I)‖) =
                    fun x : ℝ => ‖F ((x : ℂ) * 1 + (-(n : ℝ) : ℂ) * I)‖ := by
                  funext x; simp
                rw [he]
                exact hcr.norm.continuousOn.intervalIntegrable
              · exact intervalIntegrable_const
              · intro x hx
                have h := (hb x hx.1 hx.2).1
                have hnn : 0 ≤ KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by positivity
                dsimp only [F]
                rw [norm_mul, norm_mul]
                simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using h
          _ = KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      have hI2 : ‖∫ x in (0 : ℝ)..1, F ((x : ℂ) + ((n : ℝ) : ℂ) * I)‖ ≤
          KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
        refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
        calc ∫ x in (0 : ℝ)..1, ‖F ((x : ℂ) + ((n : ℝ) : ℂ) * I)‖
            ≤ ∫ _ in (0 : ℝ)..1, (KH * (n : ℝ) ^ (-(13 / 8 : ℝ))) := by
              apply intervalIntegral.integral_mono_on (by norm_num)
              · have he : (fun x : ℝ => ‖F ((x : ℂ) + ((n : ℝ) : ℂ) * I)‖) =
                    fun x : ℝ => ‖F ((x : ℂ) * 1 + ((n : ℝ) : ℂ) * I)‖ := by
                  funext x; simp
                rw [he]
                exact hcl.norm.continuousOn.intervalIntegrable
              · exact intervalIntegrable_const
              · intro x hx
                have h := (hb x hx.1 hx.2).2
                have hnn : 0 ≤ KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by positivity
                dsimp only [F]
                rw [norm_mul, norm_mul]
                simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using h
          _ = KH * (n : ℝ) ^ (-(13 / 8 : ℝ)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
      linarith
    exact hsplit
  -- combine via uniqueness of limits
  have hlimdiff : Tendsto (fun n : ℕ => (∫ v in (-(n : ℝ))..(n : ℝ), F (1 + (v : ℂ) * I)) -
      (∫ v in (-(n : ℝ))..(n : ℝ), F ((v : ℂ) * I))) atTop
      (𝓝 ((∫ v : ℝ, F (1 + (v : ℂ) * I)) - (∫ v : ℝ, F ((v : ℂ) * I)))) :=
    hlim1.sub hlim0
  have hlimR : Tendsto (fun n : ℕ => 2 * (Real.pi : ℂ) * A + I * Hfun n) atTop
      (𝓝 (2 * (Real.pi : ℂ) * A + I * 0)) :=
    tendsto_const_nhds.add (hlimH.const_mul I)
  have hevent : (fun n : ℕ => (∫ v in (-(n : ℝ))..(n : ℝ), F (1 + (v : ℂ) * I)) -
      (∫ v in (-(n : ℝ))..(n : ℝ), F ((v : ℂ) * I))) =ᶠ[atTop]
      (fun n : ℕ => 2 * (Real.pi : ℂ) * A + I * Hfun n) := by
    filter_upwards [eventually_ge_atTop (⌈4 + |s.im|⌉₊ : ℕ)] with n hn
    have hnR : (4 : ℝ) + |s.im| ≤ (n : ℝ) := by
      have hle : (⌈4 + |s.im|⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Nat.le_ceil (4 + |s.im|)]
    have hlt : |s.im| < (n : ℝ) := by
      have := abs_nonneg s.im
      linarith
    exact contour_vertical_step q χ hY s hs n hlt
  have hlimL : Tendsto (fun n : ℕ => (∫ v in (-(n : ℝ))..(n : ℝ), F (1 + (v : ℂ) * I)) -
      (∫ v in (-(n : ℝ))..(n : ℝ), F ((v : ℂ) * I))) atTop (𝓝 (2 * (Real.pi : ℂ) * A + I * 0)) :=
    hlimR.congr' hevent.symm
  have heq := tendsto_nhds_unique hlimdiff hlimL
  rw [mul_zero, add_zero] at heq
  -- conclude the smoothed sum identity
  have h2pi : (1 / (2 * (Real.pi : ℂ)) : ℂ) * (2 * (Real.pi : ℂ)) = 1 := by
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    field_simp
  have hgoal : (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, F (1 + (v : ℂ) * I) =
      A + (1 / (2 * Real.pi) : ℂ) * ∫ v : ℝ, F ((v : ℂ) * I) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have h2pi : (1 / (2 * (Real.pi : ℂ))) * (2 * (Real.pi : ℂ)) = 1 := by field_simp
    have h1 : (1 / (2 * (Real.pi : ℂ))) * ((∫ v : ℝ, F (1 + (v : ℂ) * I)) -
        (∫ v : ℝ, F ((v : ℂ) * I))) = A := by
      rw [heq, ← mul_assoc, h2pi, one_mul]
    linear_combination h1
  rw [← hgoal]
  rw [taper1_series_eq_line1 q χ hY s hs]
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  dsimp only [F]
  have harg : s + (1 + (v : ℂ) * I) = s + 1 + (v : ℂ) * I := by ring
  rw [harg]
theorem sum_divisors_Ioc_reindex (M : ℝ) (hM : 0 ≤ M) (g : ℕ → ℝ)
    {k : ℕ} (hk : k ≠ 0) :
    (∑ m ∈ k.divisors, if M < m ∧ (m : ℝ) ≤ 2 * M then g m else 0)
      = ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, if m ∣ k then g m else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext m
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · intro h
    rcases h with ⟨⟨hmk, hk'⟩, h1, h2⟩
    have hm0 : m ≠ 0 := (Nat.pos_of_dvd_of_pos hmk (Nat.pos_of_ne_zero hk')).ne'
    exact ⟨Finset.mem_Ioc.mpr ⟨(Nat.floor_lt' hm0).mpr h1,
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * M)).mpr h2⟩, hmk⟩
  · intro h
    rcases h with ⟨hmI, hmk⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hmI
    have hm0 : m ≠ 0 := by omega
    exact ⟨⟨hmk, hk⟩, (Nat.floor_lt' hm0).mp h1,
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 2 * M)).mp h2⟩
theorem finiteConvolution_eq_dyadic_sum
    {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (a b r : ℕ → ℝ)
    {k : ℕ} (hk : k ≠ 0) :
    finiteConvolution M N a b r k =
      ∑ p ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊ ×ˢ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        if p.1 * p.2 ∣ k then a p.1 * b p.2 * r (k / (p.1 * p.2)) else 0 := by
  unfold finiteConvolution
  have hinner : ∀ m : ℕ,
      (∑ n ∈ k.divisors,
        if M < m ∧ (m : ℝ) ≤ 2 * M ∧ N < n ∧ (n : ℝ) ≤ 2 * N ∧ m * n ∣ k
          then a m * b n * r (k / (m * n)) else 0)
      = if M < m ∧ (m : ℝ) ≤ 2 * M then
          ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            if n ∣ k then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0
        else 0 := by
    intro m
    by_cases hm : M < m ∧ (m : ℝ) ≤ 2 * M
    · rw [if_pos hm]
      have h1 : (∑ n ∈ k.divisors,
          if M < m ∧ (m : ℝ) ≤ 2 * M ∧ N < n ∧ (n : ℝ) ≤ 2 * N ∧ m * n ∣ k
            then a m * b n * r (k / (m * n)) else 0)
          = ∑ n ∈ k.divisors,
            if N < n ∧ (n : ℝ) ≤ 2 * N then
              (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        by_cases h : N < n ∧ (n : ℝ) ≤ 2 * N <;> by_cases hmn : m * n ∣ k <;>
          simp [hm, h, hmn]
      rw [h1]
      exact sum_divisors_Ioc_reindex N hN _ hk
    · rw [if_neg hm]
      apply Finset.sum_eq_zero
      intro n _
      rw [if_neg]
      intro hc
      exact hm ⟨hc.1, hc.2.1⟩
  simp_rw [hinner]
  have h2 : (∑ m ∈ k.divisors,
      if M < m ∧ (m : ℝ) ≤ 2 * M then
        ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          if n ∣ k then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0
      else 0)
      = ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          if m ∣ k then
            ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
              if n ∣ k then (if m * n ∣ k then a m * b n * r (k / (m * n)) else 0) else 0
          else 0 :=
    sum_divisors_Ioc_reindex M hM _ hk
  rw [h2, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hmk : m ∣ k
  · rw [if_pos hmk]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hnk : n ∣ k
    · rw [if_pos hnk]
    · rw [if_neg hnk]
      have hmn : ¬ m * n ∣ k := fun h => hnk (dvd_of_mul_left_dvd h)
      simp [hmn]
  · rw [if_neg hmk]
    symm
    apply Finset.sum_eq_zero
    intro n _
    have hmn : ¬ m * n ∣ k := fun h => hmk (dvd_of_mul_right_dvd h)
    rw [if_neg hmn]
theorem truncatedRough_eq_divisor_filter {n : ℕ} (hn : n ≠ 0) (z γ : ℝ) :
    truncatedRough n z γ =
      ∑ d ∈ (Thm2.primorialBelow z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ),
        if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hP : Thm2.primorialBelow z ≠ 0 := (primorial_squarefree z).ne_zero
  rw [← Finset.sum_filter]
  unfold truncatedRough
  congr 1
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, hn, hP, and_true]
  tauto
theorem section4Block_eq_dyadic_sum {x : ℝ} (hx : 0 < x) (ε m n : ℝ)
    (a b : ℝ → ℕ → ℝ) {k : ℕ} (hk : k ≠ 0) :
    section4Block ε m n a b x k =
      taper x k * ∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
          (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
            ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
              (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))),
        a x p.1 * b x p.2.1 * (ArithmeticFunction.moebius p.2.2 : ℝ) *
          (if p.1 * p.2.1 * p.2.2 ∣ k then 1 else 0) := by
  have hM0 : (0 : ℝ) ≤ x ^ m := Real.rpow_nonneg hx.le _
  have hN0 : (0 : ℝ) ≤ x ^ n := Real.rpow_nonneg hx.le _
  have hP : Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ))) ≠ 0 :=
    (primorial_squarefree _).ne_zero
  unfold section4Block auxiliaryConvolution tapered
  dsimp only
  rw [finiteConvolution_eq_dyadic_sum hM0 hN0 (a x) (b x)
      (fun l => truncatedRough l (Real.exp (Real.log x ^ (9 / 10 : ℝ))) (x ^ (ε / 12))) hk]
  congr 1
  simp only [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hij : i * j ∣ k
  · have hl : k / (i * j) ≠ 0 := by
      intro h0
      exact hk (by rw [← Nat.div_mul_cancel hij, h0, zero_mul])
    rw [if_pos hij, truncatedRough_eq_divisor_filter hl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    have heq : d ∣ k / (i * j) ↔ i * j * d ∣ k := Nat.dvd_div_iff_mul_dvd hij
    by_cases h : i * j * d ∣ k
    · rw [if_pos (heq.mpr h), if_pos h]
      ring
    · rw [if_neg (mt heq.mp h), if_neg h]
      ring
  · rw [if_neg hij]
    symm
    apply Finset.sum_eq_zero
    intro d _
    have hnd : ¬ i * j * d ∣ k := fun h => hij ((dvd_mul_right (i * j) d).trans h)
    simp [hnd]
theorem taper1_iteratedDeriv_eq_zero_of_lt_half (k : ℕ) {y : ℝ} (hy : y < 1 / 2) :
    iteratedDeriv k (taper 1) y = 0 := by
  induction k generalizing y with
  | zero => simpa [iteratedDeriv_zero] using taper1_zero_half_le hy.le
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (taper 1) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with z hz
      exact ih hz
    rw [hev.deriv_eq, deriv_const]
theorem taper1_iteratedDeriv_eq_zero_of_two_lt (k : ℕ) {y : ℝ} (hy : 2 < y) :
    iteratedDeriv k (taper 1) y = 0 := by
  induction k generalizing y with
  | zero => simpa [iteratedDeriv_zero] using taper1_zero_two_le hy.le
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (taper 1) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z hz
      exact ih hz
    rw [hev.deriv_eq, deriv_const]
theorem taper1_iteratedDeriv_at_half (k : ℕ) :
    iteratedDeriv k (taper 1) (1 / 2) = 0 := by
  have hcont : Continuous (iteratedDeriv k (taper 1)) :=
    taper1_contDiff.continuous_iteratedDeriv k (by simp)
  have h1 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (𝓝[<] (1 / 2))
      (𝓝 (iteratedDeriv k (taper 1) (1 / 2))) :=
    (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (𝓝[<] (1 / 2)) (𝓝 (0 : ℝ)) := by
    have hev : (fun z : ℝ => iteratedDeriv k (taper 1) z) =ᶠ[𝓝[<] (1 / 2)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact taper1_iteratedDeriv_eq_zero_of_lt_half k hz
    exact hev.tendsto
  exact tendsto_nhds_unique h1 h2
theorem taper1_iteratedDeriv_at_two (k : ℕ) :
    iteratedDeriv k (taper 1) 2 = 0 := by
  have hcont : Continuous (iteratedDeriv k (taper 1)) :=
    taper1_contDiff.continuous_iteratedDeriv k (by simp)
  have h1 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (𝓝[>] (2 : ℝ))
      (𝓝 (iteratedDeriv k (taper 1) 2)) :=
    (hcont.tendsto _).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun z : ℝ => iteratedDeriv k (taper 1) z) (𝓝[>] (2 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hev : (fun z : ℝ => iteratedDeriv k (taper 1) z) =ᶠ[𝓝[>] (2 : ℝ)] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact taper1_iteratedDeriv_eq_zero_of_two_lt k hz
    exact hev.tendsto
  exact tendsto_nhds_unique h1 h2
theorem taper1_ibp3 (u : ℂ) (hu : u + 2 ≠ 0) :
    (∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)) =
      - (1 / (u + 2)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
          (y : ℂ) ^ (u + 2) * ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ) := by
  have hderivU : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (u + 2) / (u + 2)) ((y : ℂ) ^ (u + 1)) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy0 : 0 < y := by linarith [hy.1]
    have h := (taper1_hasDerivAt_cpow y hy0 (u + 2)).div_const (u + 2)
    have he : (u + 2) * (y : ℂ) ^ (u + 2 - 1) / (u + 2) = (y : ℂ) ^ (u + 1) := by
      rw [show u + 2 - 1 = u + 1 by ring]
      field_simp [hu]
    rwa [he] at h
  have hderivV : ∀ y ∈ Set.uIcc (1 / 2 : ℝ) 2,
      HasDerivAt (fun t : ℝ => ((iteratedDeriv 2 (taper 1) t : ℝ) : ℂ))
        (((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ)) y := by
    intro y _
    have hd : DifferentiableAt ℝ (iteratedDeriv 2 (taper 1)) y := by
      have hc := taper1_contDiff.iterate_deriv 2
      have hdiff : Differentiable ℝ (iteratedDeriv 2 (taper 1)) := by
        rw [iteratedDeriv_eq_iterate]
        exact hc.differentiable (by simp)
      exact hdiff y
    have := hd.hasDerivAt
    have he : deriv (iteratedDeriv 2 (taper 1)) y = iteratedDeriv 3 (taper 1) y := by
      simp only [iteratedDeriv_eq_iterate, Function.iterate_succ, Function.comp_apply,
        Function.iterate_zero, Function.id_def]
    rw [he] at this
    exact this.ofReal_comp
  have hcU : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (u + 1)) (Set.uIcc (1 / 2 : ℝ) 2) := by
    apply continuousOn_of_forall_continuousAt
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    exact Complex.continuousAt_ofReal_cpow_const y _ (Or.inr (by linarith [hy.1] : y ≠ 0))
  have hcV : ContinuousOn (fun y : ℝ => ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ))
      (Set.uIcc (1 / 2 : ℝ) 2) :=
    (Complex.continuous_ofReal.comp
      (taper1_contDiff.continuous_iteratedDeriv 3 (by simp))).continuousOn
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hderivU hderivV
    (hcU.intervalIntegrable) (hcV.intervalIntegrable)
  have hbdry : (((2 : ℝ) : ℂ) ^ (u + 2) / (u + 2)) *
        ((iteratedDeriv 2 (taper 1) 2 : ℝ) : ℂ) -
      ((((1 / 2 : ℝ) : ℂ)) ^ (u + 2) / (u + 2)) *
        ((iteratedDeriv 2 (taper 1) ((1 / 2 : ℝ)) : ℝ) : ℂ) = 0 := by
    rw [taper1_iteratedDeriv_at_two 2, taper1_iteratedDeriv_at_half 2]
    simp
  have h' : (∫ x in (1 / 2 : ℝ)..(2 : ℝ),
      (x : ℂ) ^ (u + 2) / (u + 2) * ((iteratedDeriv 3 (taper 1) x : ℝ) : ℂ)) =
      -(∫ x in (1 / 2 : ℝ)..(2 : ℝ),
        (x : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) x : ℝ) : ℂ)) := by
    rw [h, hbdry, zero_sub]
  have h2 : (1 / (u + 2)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
      (y : ℂ) ^ (u + 2) * ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ) =
      -(∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [show (fun y : ℝ => (1 / (u + 2)) * ((y : ℂ) ^ (u + 2) *
          ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ))) =
        fun y : ℝ => (y : ℂ) ^ (u + 2) / (u + 2) *
          ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ) from by funext y; ring]
    exact h'
  calc (∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ))
      = -(-(∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 1) * ((iteratedDeriv 2 (taper 1) y : ℝ) : ℂ))) := by ring
    _ = -((1 / (u + 2)) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
          (y : ℂ) ^ (u + 2) * ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ)) := by rw [h2]
    _ = _ := by ring
theorem taper1_mellin_decay3 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℂ, 0 ≤ u.re → u.re ≤ 1 → 1 ≤ |u.im| →
      ‖mellin (fun y : ℝ => (taper 1 y : ℂ)) u‖ ≤ C / |u.im| ^ 3 := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp
      (taper1_contDiff.continuous_iteratedDeriv 3 (by simp))).continuousOn
  refine ⟨max B 0 * 12, by positivity, fun u hre0 hre1 him => ?_⟩
  have hu0 : u ≠ 0 := by intro h; rw [h] at him; norm_num at him
  have hu1 : u + 1 ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; rw [this] at him; norm_num at him
  have hu2 : u + 2 ≠ 0 := by intro h; have := congrArg Complex.im h; simp at this; rw [this] at him; norm_num at him
  -- combine ibp1, ibp2, ibp3
  have hcomb : mellin (fun y : ℝ => (taper 1 y : ℂ)) u =
      (-(1 / (u * (u + 1) * (u + 2)))) * ∫ y in (1 / 2 : ℝ)..(2 : ℝ),
        (y : ℂ) ^ (u + 2) * ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ) := by
    rw [mellin_taper1_eq u, taper1_ibp1 u hu0, taper1_ibp2 u hu1, taper1_ibp3 u hu2]
    field_simp [hu0, hu1, hu2]
  rw [hcomb, norm_mul]
  have hint : ‖∫ y in (1 / 2 : ℝ)..(2 : ℝ),
      (y : ℂ) ^ (u + 2) * ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ)‖ ≤ max B 0 * 12 := by
    have hcont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (u + 2) *
        ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ)) (Set.uIcc (1 / 2 : ℝ) 2) := by
      apply ContinuousOn.mul
      · apply continuousOn_of_forall_continuousAt
        intro y hy
        rw [Set.uIcc_of_le (by norm_num)] at hy
        exact Complex.continuousAt_ofReal_cpow_const y _ (Or.inr (by linarith [hy.1] : y ≠ 0))
      · exact (Complex.continuous_ofReal.comp
          (taper1_contDiff.continuous_iteratedDeriv 3 (by simp))).continuousOn
    refine (intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (by norm_num : (1 / 2 : ℝ) ≤ 2) (f := fun y : ℝ => (y : ℂ) ^ (u + 2) *
        ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ))).trans ?_
    have hbound : ∀ y ∈ Set.Icc (1 / 2 : ℝ) 2, ‖(y : ℂ) ^ (u + 2) *
        ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ)‖ ≤ max B 0 * 8 := by
      intro y hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1] : (0:ℝ) < y),
        Complex.norm_real, Real.norm_eq_abs]
      have h1 : y ^ (u + 2).re ≤ (2 : ℝ) ^ (3 : ℝ) := by
        have hre : (u + 2).re = u.re + 2 := by simp
        rw [hre]
        have hstep := Real.rpow_le_rpow (by linarith [hy.1] : (0:ℝ) ≤ y) hy.2
          (by linarith [hre1] : (0:ℝ) ≤ u.re + 2)
        have h2 : (2:ℝ) ^ (u.re + 2) ≤ (2:ℝ) ^ (3:ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact hstep.trans h2
      have h2 : |iteratedDeriv 3 (taper 1) y| ≤ B := by
        have hh := hB y ⟨hy.1, hy.2⟩
        simpa only [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs] using hh
      have h3 : |iteratedDeriv 3 (taper 1) y| ≤ max B 0 := le_trans h2 (le_max_left _ _)
      have h4 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc y ^ (u + 2).re * |iteratedDeriv 3 (taper 1) y| ≤ (2 : ℝ) ^ (3 : ℝ) * max B 0 :=
            mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
        _ = max B 0 * 8 := by rw [h4]; ring
    calc ∫ x in (1 / 2 : ℝ)..(2 : ℝ), ‖(x : ℂ) ^ (u + 2) *
            ((iteratedDeriv 3 (taper 1) x : ℝ) : ℂ)‖
        ≤ ∫ _ in (1 / 2 : ℝ)..(2 : ℝ), (max B 0 * 8) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact hcont.norm.intervalIntegrable
          · exact intervalIntegrable_const
          · intro y hy
            exact hbound y hy
      _ = max B 0 * 12 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num; ring
  have hden : |u.im| ^ 3 ≤ ‖u‖ * ‖u + 1‖ * ‖u + 2‖ := by
    have h0 : |u.im| ≤ ‖u‖ := Complex.abs_im_le_norm u
    have h1 : |u.im| ≤ ‖u + 1‖ := by
      have := Complex.abs_im_le_norm (u + 1); simpa using this
    have h2 : |u.im| ≤ ‖u + 2‖ := by
      have := Complex.abs_im_le_norm (u + 2); simpa using this
    have him0 : 0 ≤ |u.im| := abs_nonneg _
    have h01 : |u.im| * |u.im| ≤ ‖u‖ * ‖u + 1‖ := mul_le_mul h0 h1 him0 (norm_nonneg _)
    have h012 : |u.im| * |u.im| * |u.im| ≤ (‖u‖ * ‖u + 1‖) * ‖u + 2‖ :=
      mul_le_mul h01 h2 him0 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc |u.im| ^ 3 = |u.im| * |u.im| * |u.im| := by ring
      _ ≤ (‖u‖ * ‖u + 1‖) * ‖u + 2‖ := h012
      _ = ‖u‖ * ‖u + 1‖ * ‖u + 2‖ := by ring
  have hcoefnorm : ‖-(1 / (u * (u + 1) * (u + 2)))‖ = 1 / (‖u‖ * ‖u + 1‖ * ‖u + 2‖) := by
    rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul]
  rw [hcoefnorm]
  calc (1 / (‖u‖ * ‖u + 1‖ * ‖u + 2‖)) *
        ‖∫ y in (1 / 2 : ℝ)..(2 : ℝ), (y : ℂ) ^ (u + 2) *
          ((iteratedDeriv 3 (taper 1) y : ℝ) : ℂ)‖
      ≤ (1 / |u.im| ^ 3) * (max B 0 * 12) := by
        apply mul_le_mul _ hint (norm_nonneg _) (by positivity)
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = max B 0 * 12 / |u.im| ^ 3 := by ring
theorem taper_eq_taper1 {x : ℝ} (t : ℕ) :
    taper x (t : ℝ) = taper 1 ((t : ℝ) / x) := by
  unfold taper
  simp only [div_one, one_mul]
theorem block_sum_reindex
    {x : ℝ} (hx : 1 < x) (ε m n : ℝ) (a b : ℝ → ℕ → ℝ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = ∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
            (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
              ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))),
          (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            (χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q) *
              ((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-s)) *
            (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊,
              χ (j : ZMod q) * (taper 1 (((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * j / x) : ℂ) *
                (j : ℂ) ^ (-s)) := by
  have hx0 : 0 < x := by linarith
  let S : Finset ℕ := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let J : Finset ℕ := Finset.Icc 1 ⌊2 * x⌋₊
  let Z : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ : ℝ := x ^ (ε / 12)
  let D : Finset ℕ := (Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)
  let Pset : Finset (ℕ × ℕ × ℕ) :=
    Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ D)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  -- step 1: expand section4Block
  have hexp : (∑ k ∈ S, (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = ∑ k ∈ S, ∑ p ∈ Pset,
          (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            (if sp p ∣ k then (1 : ℂ) else 0) *
            (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkpos : k ≠ 0 := by
      obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hk
      have : 0 ≤ ⌊x / 2⌋₊ := Nat.zero_le _
      omega
    rw [section4Block_eq_dyadic_sum hx0 ε m n a b hkpos]
    simp only [Z, γ, D, Pset, sp]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr (M := ℂ) rfl
    intro p hp
    by_cases h : p.1 * p.2.1 * p.2.2 ∣ k
    · rw [if_pos h, if_pos h]
      simp only [Complex.ofReal_one, mul_one]
      ring
    · rw [if_neg h, if_neg h]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul]
  rw [hexp]
  -- step 2: interchange the k and p sums
  rw [Finset.sum_comm]
  -- step 3: inner k-sum for fixed p
  have hinner : ∀ p ∈ Pset,
      (∑ k ∈ S,
          (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            (if sp p ∣ k then (1 : ℂ) else 0) *
            (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
          (χ ((sp p : ℕ) : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
            (∑ j ∈ J, χ (j : ZMod q) * (taper 1 (((sp p : ℕ) : ℝ) * j / x) : ℂ) *
              (j : ℂ) ^ (-s)) := by
    intro p hp
    set r : ℕ := sp p with hrdef
    have hr1 : 1 ≤ r := by
      dsimp only [r, sp]
      have h1 : 1 ≤ p.1 := by
        have := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
        omega
      have h2 : 1 ≤ p.2.1 := by
        have := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1
        omega
      have h3 : 1 ≤ p.2.2 := by
        have hd := (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2
        have hdP := (Finset.mem_filter.mp hd).1
        exact Nat.pos_of_mem_divisors hdP
      have h12 : 1 ≤ p.1 * p.2.1 := Nat.mul_pos (by omega) (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hr0 : r ≠ 0 := by omega
    -- rewrite the k-sum as a sum over S.filter (r ∣ ·)
    have hsp : sp p = r := hrdef.symm
    have hSf : (∑ k ∈ S,
          (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            (if sp p ∣ k then (1 : ℂ) else 0) *
            (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
        = (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
            ∑ k ∈ S.filter (fun k => r ∣ k),
              (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
      rw [hsp, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro k hk
      by_cases h : r ∣ k
      · rw [if_pos h, if_pos h]
        ring
      · rw [if_neg h, if_neg h]
        ring
    rw [hSf]
    -- show the j-sum can be restricted to J.filter
    have hJf : (∑ j ∈ J, χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s))
        = ∑ j ∈ J.filter (fun j => r * j ∈ S),
            χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j hjJ hjNot
      have hnotS : r * j ∉ S := fun h => hjNot (Finset.mem_filter.mpr ⟨hjJ, h⟩)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjJ).1
      have hk1 : 1 ≤ r * j := Nat.mul_pos (by omega) (by omega)
      have hz : taper 1 ((r : ℝ) * j / x) = 0 := by
        by_cases hhalf : (r * j : ℕ) ≤ ⌊x / 2⌋₊
        · apply taper1_zero_half_le
          have : ((r * j : ℕ) : ℝ) ≤ x / 2 := by
            calc ((r * j : ℕ) : ℝ) ≤ (⌊x / 2⌋₊ : ℝ) := by exact_mod_cast hhalf
              _ ≤ x / 2 := Nat.floor_le (by linarith)
          have he : (r : ℝ) * j / x = ((r * j : ℕ) : ℝ) / x := by push_cast; ring
          rw [he, div_le_iff₀ hx0]
          linarith
        · apply taper1_zero_two_le
          have hgt : ⌊2 * x⌋₊ < r * j := by
            by_contra hle
            apply hnotS
            exact Finset.mem_Ioc.mpr ⟨lt_of_not_ge hhalf, le_of_not_gt hle⟩
          have h2x : 2 * x ≤ ((r * j : ℕ) : ℝ) := by
            have h1 := Nat.lt_floor_add_one (2 * x)
            have h2 : ((⌊2 * x⌋₊ + 1 : ℕ) : ℝ) ≤ ((r * j : ℕ) : ℝ) := by
              exact_mod_cast hgt
            push_cast at h2 ⊢
            linarith
          have he : (r : ℝ) * j / x = ((r * j : ℕ) : ℝ) / x := by push_cast; ring
          rw [he, le_div_iff₀ hx0]
          exact h2x
      rw [hz]
      simp
    rw [hJf]
    -- bijection between J.filter and S.filter
    have hbij : (∑ j ∈ J.filter (fun j => r * j ∈ S),
          χ (r : ZMod q) * (r : ℂ) ^ (-s) *
            (χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s)))
        = ∑ k ∈ S.filter (fun k => r ∣ k),
            (taper x (k : ℝ) : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s) := by
      refine Finset.sum_bij (fun j hj => r * j) ?_ ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, dvd_mul_right r j⟩
      · intro j1 h1 j2 h2 heq
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) heq
      · intro k hk
        obtain ⟨hkS, hdvd⟩ := Finset.mem_filter.mp hk
        obtain ⟨j, rfl⟩ := hdvd
        have hj1 : 1 ≤ j := by
          obtain ⟨h1, _⟩ := Finset.mem_Ioc.mp hkS
          by_contra h0
          have : j = 0 := by omega
          rw [this, mul_zero] at h1
          exact absurd h1 (by omega)
        have hk2 : r * j ≤ ⌊2 * x⌋₊ := (Finset.mem_Ioc.mp hkS).2
        have hk4 : ((r * j : ℕ) : ℝ) ≤ 2 * x := by
          calc ((r * j : ℕ) : ℝ) ≤ (⌊2 * x⌋₊ : ℝ) := by exact_mod_cast hk2
            _ ≤ 2 * x := Nat.floor_le (by positivity)
        have hj2 : j ≤ ⌊2 * x⌋₊ := by
          apply Nat.le_floor
          have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
          have hjle : (j : ℝ) ≤ ((r * j : ℕ) : ℝ) := by
            rw [Nat.cast_mul]
            calc (j : ℝ) = 1 * (j : ℝ) := by ring
              _ ≤ (r : ℝ) * (j : ℝ) :=
                mul_le_mul_of_nonneg_right hr1R (Nat.cast_nonneg j)
          linarith
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj1, hj2⟩, hkS⟩, rfl⟩
      · intro j hj
        have hrj : r * j ∈ S := (Finset.mem_filter.mp hj).2
        have hχ : χ (((r * j : ℕ) : ZMod q)) = χ (r : ZMod q) * χ (j : ZMod q) := by
          rw [Nat.cast_mul]; exact map_mul χ _ _
        have hcp : (((r * j : ℕ) : ℂ)) ^ (-s) = ((r : ℂ) ^ (-s)) * ((j : ℂ) ^ (-s)) := by
          have hcast : ((r * j : ℕ) : ℂ) = ((r : ℝ) : ℂ) * ((j : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg j) (-s)]
          simp only [Complex.ofReal_natCast]
        have htap : (taper x ((r * j : ℕ) : ℝ) : ℂ) =
            (taper 1 ((r : ℝ) * j / x) : ℂ) := by
          rw [taper_eq_taper1 (x := x) (t := r * j)]
          congr 1; push_cast; ring
        rw [htap, hχ, hcp]
        ring
    rw [← hbij]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr (M := ℂ) rfl
    intro j hj
    ring
  -- assemble
  apply Finset.sum_congr rfl
  intro p hp
  simpa only [sp, J] using hinner p hp
theorem cpow_div_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (u : ℂ) :
    (((a / b : ℝ) : ℂ) ^ u) = (a : ℂ) ^ u * ((b : ℂ) ^ (-u)) := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg ha hb.le, div_eq_mul_inv,
    ← Complex.cpow_neg]
theorem taper1_sum_extend
    {x : ℝ} (hx : 1 < x) (r : ℕ) (hr : 1 ≤ r)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊,
        χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s))
      = ∑ j ∈ Finset.Icc 1 ⌊2 * (x / (r : ℝ))⌋₊,
        χ (j : ZMod q) * (taper 1 ((j : ℝ) / (x / (r : ℝ))) : ℂ) * (j : ℂ) ^ (-s) := by
  have hx0 : 0 < x := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  let A : Finset ℕ := Finset.Icc 1 ⌊2 * (x / (r : ℝ))⌋₊
  let B : Finset ℕ := Finset.Icc 1 ⌊2 * x⌋₊
  have hsub : A ⊆ B := by
    intro j hj
    simp only [A, B, Finset.mem_Icc] at hj ⊢
    refine ⟨hj.1, hj.2.trans ?_⟩
    apply Nat.floor_mono
    have hxr : x / (r : ℝ) ≤ x := by
      rw [div_le_iff₀ hr0]
      nlinarith [show (1 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr, hx0.le]
    nlinarith
  have hzero : ∀ j ∈ B, j ∉ A →
      χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s) = 0 := by
    intro j hjB hjA
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjB).1
    have hjgt : ⌊2 * (x / (r : ℝ))⌋₊ < j := by
      by_contra h
      exact hjA (Finset.mem_Icc.mpr ⟨hj1, le_of_not_gt h⟩)
    have h2 : 2 * (x / (r : ℝ)) < (j : ℝ) := by
      have h1 := Nat.lt_floor_add_one (2 * (x / (r : ℝ)))
      have h2 : ((⌊2 * (x / (r : ℝ))⌋₊ + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjgt
      push_cast at h2
      linarith
    have harg : (j : ℝ) / (x / (r : ℝ)) = (r : ℝ) * j / x := by
      field_simp [hx0.ne', hr0.ne']
    have hz : taper 1 ((r : ℝ) * j / x) = 0 := by
      apply taper1_zero_two_le
      rw [← harg]
      exact (le_div_iff₀ (div_pos hx0 hr0)).mpr h2.le
    rw [hz]
    simp
  calc
    (∑ j ∈ B, χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s))
        = ∑ j ∈ A, χ (j : ZMod q) * (taper 1 ((r : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s) :=
          (Finset.sum_subset hsub hzero).symm
    _ = ∑ j ∈ A, χ (j : ZMod q) * (taper 1 ((j : ℝ) / (x / (r : ℝ))) : ℂ) * (j : ℂ) ^ (-s) := by
          apply Finset.sum_congr rfl
          intro j hj
          have harg : (j : ℝ) / (x / (r : ℝ)) = (r : ℝ) * j / x := by
            field_simp [hx0.ne', hr0.ne']
          rw [harg]
theorem blockF_vertical_integrable (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    {Y : ℝ} (hY : 0 < Y) (s : ℂ) (hs : s.re = 1 / 2) :
    Integrable (fun v : ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I) *
      (Y : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I)) := by
  obtain ⟨K1, K0, hK10, hK00, h1b, h0b⟩ := blockF_vertical_bounds q χ hY s hs
  have hv0 : ∀ v : ℝ, χ ≠ 1 ∨ s + ((v : ℂ) * I + 0) ≠ 1 := by
    intro v
    by_cases hχ : χ = 1
    · right; subst hχ
      intro hh
      have hre := congrArg Complex.re hh
      simp [hs] at hre
    · left; exact hχ
  have hcont : Continuous (fun v : ℝ => mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I) *
      (Y : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I)) := by
    have := blockF_cont_linear q χ hY s 0 I hv0
    simpa only [add_zero] using this
  refine (integrable_one_add_abs_rpow.const_mul K0).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with v
  simpa only [Complex.ofReal_natCast] using h0b v
set_option maxHeartbeats 1000000 in
theorem block_sum_representation
    {x : ℝ} (hx : 1 < x) (ε m n : ℝ) (a b : ℝ → ℕ → ℝ)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : ℂ) (hs : s.re = 1 / 2) :
    (∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊,
        (section4Block ε m n a b x k : ℂ) * χ (k : ZMod q) * (k : ℂ) ^ (-s))
      = LeanLab.BHP1997.Decomp530a.poleResidue χ *
          mellin (fun y : ℝ => (taper 1 y : ℂ)) (1 - s) * (x : ℂ) ^ (1 - s) *
            (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
                (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
                  ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                    (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))),
              (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
                χ (((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q)) *
                (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-1 : ℂ)))
        + (1 / (2 * Real.pi) : ℂ) *
            ∫ v : ℝ, mellin (fun y : ℝ => (taper 1 y : ℂ)) ((v : ℂ) * I) *
              (x : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I) *
              (∑ p ∈ Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ
                (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ
                  ((Thm2.primorialBelow (Real.exp (Real.log x ^ (9 / 10 : ℝ)))).divisors.filter
                    (fun d : ℕ => (d : ℝ) ≤ x ^ (ε / 12)))),
                (a x p.1 : ℂ) * (b x p.2.1 : ℂ) * (ArithmeticFunction.moebius p.2.2 : ℂ) *
                  (χ (((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q))) *
                  (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-(s + (v : ℂ) * I)))) := by
  classical
  have hx0 : 0 < x := by linarith
  let Z : ℝ := Real.exp (Real.log x ^ (9 / 10 : ℝ))
  let γ : ℝ := x ^ (ε / 12)
  let D : Finset ℕ := (Thm2.primorialBelow Z).divisors.filter (fun d : ℕ => (d : ℝ) ≤ γ)
  let Pset : Finset (ℕ × ℕ × ℕ) :=
    Finset.Ioc ⌊x ^ m⌋₊ ⌊2 * x ^ m⌋₊ ×ˢ (Finset.Ioc ⌊x ^ n⌋₊ ⌊2 * x ^ n⌋₊ ×ˢ D)
  let sp : ℕ × ℕ × ℕ → ℕ := fun p => p.1 * p.2.1 * p.2.2
  let cc : ℕ × ℕ × ℕ → ℂ := fun p => (a x p.1 : ℂ) * (b x p.2.1 : ℂ) *
    (ArithmeticFunction.moebius p.2.2 : ℂ)
  let W : ℂ → ℂ := fun u => mellin (fun y : ℝ => (taper 1 y : ℂ)) u
  let A : ℂ := LeanLab.BHP1997.Decomp530a.poleResidue χ
  let πc : ℂ := 1 / (2 * Real.pi)
  have hsp_pos : ∀ p ∈ Pset, 0 < sp p := by
    intro p hp
    have hp1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1).1
    have hp2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).1).1
    have hp3 := Nat.pos_of_mem_divisors
      (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hp).2).2).1
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hp3
  have hinner : ∀ p ∈ Pset,
      (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          χ (j : ZMod q) * (taper 1 ((sp p : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s))
      = A * W (1 - s) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) +
        πc * ∫ v : ℝ, W ((v : ℂ) * I) *
          ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) * χ.LFunction (s + (v : ℂ) * I) := by
    intro p hp
    have hr1 : 1 ≤ sp p := by have := hsp_pos p hp; omega
    have hr0 : 0 < (sp p : ℝ) := by exact_mod_cast hsp_pos p hp
    have hY : 0 < x / (sp p : ℝ) := div_pos hx0 hr0
    rw [taper1_sum_extend hx (sp p) hr1 q χ s]
    simpa only [A, W, πc] using smoothed_L_sum_identity q χ hY s hs
  have hH : ∀ p ∈ Pset,
      cc p * (χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
        (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          χ (j : ZMod q) * (taper 1 ((sp p : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s))
      = A * W (1 - s) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
          (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) +
        πc * (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
          ∫ v : ℝ, W ((v : ℂ) * I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) *
            χ.LFunction (s + (v : ℂ) * I) := by
    intro p hp
    rw [hinner p hp]
    ring
  have hpole : ∀ p ∈ Pset,
      ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
          (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s)))
        = (x : ℂ) ^ (1 - s) * (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ))) := by
    intro p hp
    have hsp0r : (0 : ℝ) < sp p := by exact_mod_cast hsp_pos p hp
    have hsp0c : ((sp p : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.pos_iff_ne_zero.mp (hsp_pos p hp))
    have hdiv := cpow_div_of_nonneg (a := x) (b := (sp p : ℝ)) hx0.le hsp0r (1 - s)
    rw [hdiv]
    have hcomb : (((sp p : ℕ) : ℂ) ^ (-(1 - s))) * (((sp p : ℕ) : ℂ) ^ (-s)) =
        ((sp p : ℕ) : ℂ) ^ (-1 : ℂ) := by
      rw [← Complex.cpow_add _ _ hsp0c]
      congr 1; ring
    calc (x : ℂ) ^ (1 - s) * ((sp p : ℕ) : ℂ) ^ (-(1 - s)) *
          (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s))
        = (x : ℂ) ^ (1 - s) * (cc p * χ (sp p : ZMod q)) *
            ((((sp p : ℕ) : ℂ) ^ (-(1 - s))) * (((sp p : ℕ) : ℂ) ^ (-s))) := by ring
      _ = _ := by rw [hcomb]; ring
  have hint_eq :
      (∑ p ∈ Pset, (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
          ∫ v : ℝ, W ((v : ℂ) * I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) *
            χ.LFunction (s + (v : ℂ) * I))
      = ∫ v : ℝ, W ((v : ℂ) * I) * (x : ℂ) ^ ((v : ℂ) * I) *
          χ.LFunction (s + (v : ℂ) * I) *
          (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) *
            (((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * I)))) := by
    have hrew : ∀ p ∈ Pset,
        (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
          ∫ v : ℝ, W ((v : ℂ) * I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) *
            χ.LFunction (s + (v : ℂ) * I)
        = ∫ v : ℝ, (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
            (W ((v : ℂ) * I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) *
              χ.LFunction (s + (v : ℂ) * I)) := by
      intro p hp
      rw [MeasureTheory.integral_const_mul]
    rw [Finset.sum_congr rfl hrew]
    rw [← MeasureTheory.integral_finsetSum Pset (fun p hp => ?_)]
    · apply MeasureTheory.integral_congr_ae
      filter_upwards with v
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hsp0r : (0 : ℝ) < sp p := by exact_mod_cast hsp_pos p hp
      have hsp0c : ((sp p : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp (hsp_pos p hp))
      have hdiv := cpow_div_of_nonneg (a := x) (b := (sp p : ℝ)) hx0.le hsp0r ((v : ℂ) * I)
      have hcomb : (((sp p : ℕ) : ℂ) ^ (-s)) * (((sp p : ℕ) : ℂ) ^ (-((v : ℂ) * I))) =
          ((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * I)) := by
        rw [← Complex.cpow_add _ _ hsp0c]
        congr 1; ring
      rw [hdiv]
      calc (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s)) *
            (W ((v : ℂ) * I) * ((x : ℂ) ^ ((v : ℂ) * I) * ((sp p : ℕ) : ℂ) ^ (-((v : ℂ) * I))) *
              χ.LFunction (s + (v : ℂ) * I))
          = W ((v : ℂ) * I) * (x : ℂ) ^ ((v : ℂ) * I) * χ.LFunction (s + (v : ℂ) * I) *
              (cc p * χ (sp p : ZMod q) *
                ((((sp p : ℕ) : ℂ) ^ (-s)) * (((sp p : ℕ) : ℂ) ^ (-((v : ℂ) * I))))) := by ring
        _ = _ := by rw [hcomb]
    · exact (blockF_vertical_integrable q χ (div_pos hx0 (by exact_mod_cast hsp_pos p hp)) s hs).const_mul
        (cc p * χ (sp p : ZMod q) * ((sp p : ℕ) : ℂ) ^ (-s))
  rw [block_sum_reindex hx ε m n a b q χ s]
  have hgoal : (∑ p ∈ Pset,
      cc p * (χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
        (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊,
          χ (j : ZMod q) * (taper 1 ((sp p : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s)))
      = A * W (1 - s) * (x : ℂ) ^ (1 - s) *
          (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ))) +
        πc * ∫ v : ℝ, W ((v : ℂ) * I) * (x : ℂ) ^ ((v : ℂ) * I) *
            χ.LFunction (s + (v : ℂ) * I) *
            (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) *
              ((sp p : ℂ) ^ (-(s + (v : ℂ) * I)))) := by
    calc (∑ p ∈ Pset,
        cc p * (χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
          (∑ j ∈ Finset.Icc 1 ⌊2 * x⌋₊,
            χ (j : ZMod q) * (taper 1 ((sp p : ℝ) * j / x) : ℂ) * (j : ℂ) ^ (-s)))
        = ∑ p ∈ Pset,
            (A * W (1 - s) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
                (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) +
              πc * (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
                ∫ v : ℝ, W ((v : ℂ) * I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) *
                  χ.LFunction (s + (v : ℂ) * I)) := by
          apply Finset.sum_congr rfl
          intro p hp
          exact hH p hp
        _ = A * W (1 - s) *
              (∑ p ∈ Pset, ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ (1 - s)) *
                (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s)))) +
            πc * (∑ p ∈ Pset, (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-s))) *
              ∫ v : ℝ, W ((v : ℂ) * I) * ((((x / (sp p : ℝ)) : ℝ) : ℂ) ^ ((v : ℂ) * I)) *
                χ.LFunction (s + (v : ℂ) * I)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl
            intro p hp
            ring
          · apply Finset.sum_congr rfl
            intro p hp
            ring
        _ = A * W (1 - s) *
              (∑ p ∈ Pset, (x : ℂ) ^ (1 - s) *
                (cc p * χ (sp p : ZMod q) * ((sp p : ℂ) ^ (-1 : ℂ)))) +
            πc * ∫ v : ℝ, W ((v : ℂ) * I) * (x : ℂ) ^ ((v : ℂ) * I) *
              χ.LFunction (s + (v : ℂ) * I) *
              (∑ p ∈ Pset, cc p * χ (sp p : ZMod q) *
                (((sp p : ℕ) : ℂ) ^ (-(s + (v : ℂ) * I)))) := by
          rw [Finset.sum_congr rfl (fun p hp => hpole p hp), hint_eq]
        _ = _ := by
          rw [← Finset.mul_sum]
          ring
  simpa only [Pset, sp, cc, W, A, πc, Z, γ, D] using hgoal

set_option maxHeartbeats 4000000 in
theorem fiber_norm_sq_div_le (s : Finset (ℕ × ℕ)) (N : ℕ)
    (hg : ∀ p ∈ s, p.1 * p.2 ∈ Finset.Icc 1 N) (f : ℕ × ℕ → ℂ) :
    (∑ k ∈ Finset.Icc 1 N,
      ‖∑ p ∈ s.filter (fun p => p.1 * p.2 = k), f p‖ ^ 2 / (k : ℝ))
    ≤ ∑ p ∈ s, (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖f p‖ ^ 2 / (p.1 * p.2 : ℝ) := by
  classical
  calc (∑ k ∈ Finset.Icc 1 N,
        ‖∑ p ∈ s.filter (fun p => p.1 * p.2 = k), f p‖ ^ 2 / (k : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 N,
          (((k.divisors.card : ℕ) : ℝ) / (k : ℝ)) *
            ∑ p ∈ s.filter (fun p => p.1 * p.2 = k), ‖f p‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
        let F := s.filter (fun p => p.1 * p.2 = k)
        have hcard : F.card ≤ k.divisors.card := by
          let φ : ℕ × ℕ → ℕ := fun p => p.1
          have hmap : Set.MapsTo φ ↑F ↑k.divisors := by
            intro p hp
            simp only [F, Finset.mem_coe, Finset.mem_filter] at hp
            have h1 : p.1 ∣ k := ⟨p.2, hp.2.symm⟩
            have h10 : p.1 ≠ 0 := by intro h; rw [h, zero_mul] at hp; omega
            simp only [Finset.mem_coe, Nat.mem_divisors]
            exact ⟨by simpa only [φ] using h1, by omega⟩
          have hinj : Set.InjOn φ ↑F := by
            intro p hp q hq heq
            simp only [F, Finset.mem_coe, Finset.mem_filter] at hp hq
            have h1 : p.1 = q.1 := heq
            have hp10 : p.1 ≠ 0 := by intro h; rw [h, zero_mul] at hp; omega
            have h2 : p.2 = q.2 := by
              have hp' : p.1 * p.2 = k := hp.2
              have hq' : q.1 * q.2 = k := hq.2
              rw [h1] at hp'
              exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by simpa only [h1] using hp10)) (hp'.trans hq'.symm)
            exact Prod.ext h1 h2
          exact Finset.card_le_card_of_injOn φ hmap hinj
        have hcs : ‖∑ p ∈ F, f p‖ ^ 2 ≤ (F.card : ℝ) * ∑ p ∈ F, ‖f p‖ ^ 2 := by
          have hnorm := norm_sum_le F f
          have h := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ : ℕ × ℕ => (1 : ℝ)) (fun p => ‖f p‖)
          have h2 : (∑ p ∈ F, ‖f p‖) ^ 2 ≤ (F.card : ℝ) * ∑ p ∈ F, ‖f p‖ ^ 2 := by
            simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h
          exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans h2
        have hcs' : ‖∑ p ∈ F, f p‖ ^ 2 ≤ (k.divisors.card : ℝ) * ∑ p ∈ F, ‖f p‖ ^ 2 :=
          hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
        calc ‖∑ p ∈ F, f p‖ ^ 2 / (k : ℝ)
            ≤ ((k.divisors.card : ℝ) * ∑ p ∈ F, ‖f p‖ ^ 2) / (k : ℝ) :=
              div_le_div_of_nonneg_right hcs' hk0.le
          _ = (((k.divisors.card : ℕ) : ℝ) / (k : ℝ)) * ∑ p ∈ F, ‖f p‖ ^ 2 := by ring
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ s.filter (fun p => p.1 * p.2 = k),
          (((k.divisors.card : ℕ) : ℝ) / (k : ℝ)) * ‖f p‖ ^ 2 := by
        simp_rw [Finset.mul_sum]
    _ = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ s.filter (fun p => p.1 * p.2 = k),
          ((((p.1 * p.2).divisors.card : ℕ) : ℝ) / (p.1 * p.2 : ℝ)) * ‖f p‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro k hk
        apply Finset.sum_congr rfl; intro p hp
        rw [← (Finset.mem_filter.mp hp).2]
        push_cast; ring
    _ = ∑ p ∈ s, ((((p.1 * p.2).divisors.card : ℕ) : ℝ) / (p.1 * p.2 : ℝ)) * ‖f p‖ ^ 2 :=
        Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Icc 1 N)
          (g := fun p : ℕ × ℕ => p.1 * p.2) hg
          (fun p => ((((p.1 * p.2).divisors.card : ℕ) : ℝ) / (p.1 * p.2 : ℝ)) * ‖f p‖ ^ 2)
    _ = ∑ p ∈ s, (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖f p‖ ^ 2 / (p.1 * p.2 : ℝ) := by
        apply Finset.sum_congr rfl; intro p hp; ring

set_option maxHeartbeats 1000000 in
theorem mean_square_poly (a : ℕ → ℂ) (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (∫ τ in (-T)..T,
      ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2)
    ≤ 2 * Real.pi ^ 3 * (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / (n : ℝ) := by
  let b : ℕ → ℂ := fun n => a n * ((n : ℂ) ^ (-(1 / 2 : ℂ)))
  have hpoly : ∀ τ : ℝ,
      (∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))))
        = LeanLab.BHP1997.Gallagher605.characterPolynomial (1 : DirichletCharacter ℂ 1) b N τ := by
    intro τ
    simp only [LeanLab.BHP1997.Gallagher605.characterPolynomial]
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0c : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have h1 : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := by
      rw [show (n : ZMod 1) = 1 by exact Subsingleton.elim _ _]
      exact map_one (1 : DirichletCharacter ℂ 1)
    rw [h1, mul_one]
    have hsplit : (n : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)) =
        ((n : ℂ) ^ (-(1 / 2 : ℂ))) * ((n : ℂ) ^ (-((τ : ℂ) * I))) := by
      rw [← Complex.cpow_add _ _ hn0c]; congr 1; ring
    have hexp : (n : ℂ) ^ (-((τ : ℂ) * I)) =
        Complex.exp (-((Real.log n * τ : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero hn0c]
      congr 1
      rw [← Complex.ofReal_natCast n, ← Complex.ofReal_log (by positivity : (0 : ℝ) ≤ (n : ℝ))]
      push_cast; ring
    rw [hsplit, hexp]
    simp only [b]
    ring
  have hint : (∫ τ in (-T)..T,
      ‖∑ n ∈ Finset.Icc 1 N, a n * ((n : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2)
      = ∫ τ in (-T)..T,
          ‖LeanLab.BHP1997.Gallagher605.characterPolynomial (1 : DirichletCharacter ℂ 1) b N τ‖ ^ 2 := by
    congr 1; funext τ; rw [hpoly τ]
  rw [hint]
  have hsingle := Finset.single_le_sum (s := Finset.univ)
    (f := fun ψ : DirichletCharacter ℂ 1 => ∫ τ in (-T)..T,
      ‖LeanLab.BHP1997.Gallagher605.characterPolynomial ψ b N τ‖ ^ 2)
    (fun ψ _ => intervalIntegral.integral_nonneg (by linarith) (fun τ _ => sq_nonneg _))
    (Finset.mem_univ (1 : DirichletCharacter ℂ 1))
  have hfixed := hsingle.trans (LeanLab.BHP1997.Decomp513a.fixed_modulus_hybrid_mean_value 1 N b hT)
  refine hfixed.trans ?_
  have hsum_eq : (∑ n ∈ Finset.Icc 1 N, (((1 : ℕ) : ℝ) * T + n) * ‖b n‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 N, (T + (n : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hbnorm : ‖b n‖ ^ 2 = ‖a n‖ ^ 2 / (n : ℝ) := by
      simp only [b, norm_mul]
      have hnpow : ‖(n : ℂ) ^ (-(1 / 2 : ℂ))‖ = (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Complex.ofReal_natCast n]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
        norm_num
      rw [hnpow, mul_pow]
      have hsq : ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        norm_num
        rw [Real.rpow_neg_one]
      rw [hsq, div_eq_mul_inv]
    rw [hbnorm]
    have h1 : (((1 : ℕ) : ℝ) * T + (n : ℝ)) = T + n := by norm_num
    rw [h1]
  have hle : (∑ n ∈ Finset.Icc 1 N, (T + (n : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)))
      ≤ (T + N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / (n : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg n))
  calc 2 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 N, (((1 : ℕ) : ℝ) * T + n) * ‖b n‖ ^ 2
      = 2 * Real.pi ^ 3 * ∑ n ∈ Finset.Icc 1 N, (T + (n : ℝ)) * (‖a n‖ ^ 2 / (n : ℝ)) := by rw [hsum_eq]
    _ ≤ 2 * Real.pi ^ 3 * ((T + N) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / (n : ℝ)) := by gcongr
    _ = _ := by ring


set_option maxHeartbeats 1000000 in
theorem interval_cs {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) :
    (∫ t in a..b, f t * g t) ^ 2 ≤
      (∫ t in a..b, f t ^ (2 : ℝ)) * (∫ t in a..b, g t ^ (2 : ℝ)) := by
  have hc : (2 : ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have h := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume.restrict (Set.Ioc a b)) hc
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0)
    (LeanLab.BHP1997.DecompC165a.Contour230.continuous_memLp_interval f hf a b (ENNReal.ofReal 2))
    (LeanLab.BHP1997.DecompC165a.Contour230.continuous_memLp_interval g hg a b (ENNReal.ofReal 2))
  simp_rw [← intervalIntegral.integral_of_le hab] at h
  have h1 : 0 ≤ ∫ t in a..b, f t * g t :=
    intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (hf0 t) (hg0 t))
  have h2 : 0 ≤ ∫ t in a..b, f t ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg hab (fun t _ => Real.rpow_nonneg (hf0 t) _)
  have h3 : 0 ≤ ∫ t in a..b, g t ^ (2 : ℝ) :=
    intervalIntegral.integral_nonneg hab (fun t _ => Real.rpow_nonneg (hg0 t) _)
  have e2 : ((∫ t in a..b, f t ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 = ∫ t in a..b, f t ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2]; norm_num
  have e3 : ((∫ t in a..b, g t ^ (2 : ℝ)) ^ (1 / (2 : ℝ))) ^ 2 = ∫ t in a..b, g t ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h3]; norm_num
  have hp := pow_le_pow_left₀ h1 h 2
  rw [mul_pow, e2, e3] at hp
  exact hp

set_option maxHeartbeats 1000000 in
theorem interval_244_sq {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hh0 : ∀ t, 0 ≤ h t) :
    (∫ t in a..b, f t * g t * h t) ^ 2 ≤
      (∫ t in a..b, f t ^ 2) *
        Real.sqrt ((∫ t in a..b, g t ^ 4) * (∫ t in a..b, h t ^ 4)) := by
  have hg' : Continuous (fun t => g t ^ (2 : ℝ)) := hg.rpow_const (fun t => Or.inr (by norm_num))
  have hh' : Continuous (fun t => h t ^ (2 : ℝ)) := hh.rpow_const (fun t => Or.inr (by norm_num))
  have hgh : Continuous (fun t => g t * h t) := hg.mul hh
  have h1 := interval_cs hab hf hgh hf0 (fun t => mul_nonneg (hg0 t) (hh0 t))
  have h2 := interval_cs hab hg' hh' (fun t => Real.rpow_nonneg (hg0 t) _)
    (fun t => Real.rpow_nonneg (hh0 t) _)
  have e1 : (∫ t in a..b, f t * (g t * h t)) = ∫ t in a..b, f t * g t * h t := by
    congr 1; funext t; ring
  have e2 : (∫ t in a..b, (g t * h t) ^ (2 : ℝ)) = ∫ t in a..b, (g t ^ (2 : ℝ)) * (h t ^ (2 : ℝ)) := by
    congr 1; funext t; rw [Real.mul_rpow (hg0 t) (hh0 t)]
  have e3 : (∫ t in a..b, (g t ^ (2 : ℝ)) * (h t ^ (2 : ℝ))) = ∫ t in a..b, g t ^ 2 * h t ^ 2 := by
    congr 1; funext t; rw [Real.rpow_two, Real.rpow_two]
  have e4 : (∫ t in a..b, (g t ^ (2 : ℝ)) ^ (2 : ℝ)) = ∫ t in a..b, g t ^ 4 := by
    congr 1; funext t; rw [← Real.rpow_mul (hg0 t)]; norm_num
  have e5 : (∫ t in a..b, (h t ^ (2 : ℝ)) ^ (2 : ℝ)) = ∫ t in a..b, h t ^ 4 := by
    congr 1; funext t; rw [← Real.rpow_mul (hh0 t)]; norm_num
  have e6 : (∫ t in a..b, f t ^ (2 : ℝ)) = ∫ t in a..b, f t ^ 2 := by
    congr 1; funext t; rw [Real.rpow_two]
  rw [e1, e2, e3, e6] at h1
  rw [e3, e4, e5] at h2
  have hG : 0 ≤ ∫ t in a..b, g t ^ 2 * h t ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hsqrt : (∫ t in a..b, g t ^ 2 * h t ^ 2) ≤
      Real.sqrt ((∫ t in a..b, g t ^ 4) * (∫ t in a..b, h t ^ 4)) := by
    have hs := Real.sqrt_le_sqrt h2
    rw [Real.sqrt_sq hG] at hs
    exact hs
  exact h1.trans (mul_le_mul_of_nonneg_left hsqrt (intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)))


theorem dirichlet_pair_L2
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → ℂ) (N : ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hg : ∀ p ∈ s, p.1 * p.2 ∈ Finset.Icc 1 N) :
    (∫ τ in (-T)..T,
      ‖∑ p ∈ s, f p * χ ((p.1 * p.2 : ℕ) : ZMod q) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2)
    ≤ 2 * Real.pi ^ 3 * (T + N) *
      ∑ p ∈ s, (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖f p‖ ^ 2 / (p.1 * p.2 : ℝ) := by
  classical
  let A : ℕ → ℂ := fun k => ∑ p ∈ s.filter (fun p => p.1 * p.2 = k),
    f p * χ ((p.1 * p.2 : ℕ) : ZMod q)
  have hpoly : ∀ τ : ℝ,
      (∑ p ∈ s, f p * χ ((p.1 * p.2 : ℕ) : ZMod q) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))))
      = ∑ k ∈ Finset.Icc 1 N, A k * ((k : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))) := by
    intro τ
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Icc 1 N)
      (g := fun p : ℕ × ℕ => p.1 * p.2) hg
      (fun p => f p * χ ((p.1 * p.2 : ℕ) : ZMod q) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hint : (∫ τ in (-T)..T,
      ‖∑ p ∈ s, f p * χ ((p.1 * p.2 : ℕ) : ZMod q) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2)
      = ∫ τ in (-T)..T,
          ‖∑ k ∈ Finset.Icc 1 N, A k * ((k : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2 := by
    congr 1
    funext τ
    rw [hpoly τ]
  rw [hint]
  refine (mean_square_poly A N hT).trans ?_
  have hsum : (∑ k ∈ Finset.Icc 1 N, ‖A k‖ ^ 2 / (k : ℝ))
      ≤ ∑ p ∈ s, (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖f p‖ ^ 2 / (p.1 * p.2 : ℝ) := by
    refine (fiber_norm_sq_div_le s N hg
      (fun p : ℕ × ℕ => f p * χ ((p.1 * p.2 : ℕ) : ZMod q))).trans ?_
    apply Finset.sum_le_sum
    intro p hp
    have hχ : ‖χ ((p.1 * p.2 : ℕ) : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hmul : ‖f p * χ ((p.1 * p.2 : ℕ) : ZMod q)‖ ^ 2 ≤ ‖f p‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      have h1 : ‖χ ((p.1 * p.2 : ℕ) : ZMod q)‖ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hχ 2
        simpa using this
      nlinarith [sq_nonneg ‖f p‖, norm_nonneg (f p)]
    gcongr
  calc 2 * Real.pi ^ 3 * (T + N) * ∑ k ∈ Finset.Icc 1 N, ‖A k‖ ^ 2 / (k : ℝ)
      ≤ 2 * Real.pi ^ 3 * (T + N) *
          ∑ p ∈ s, (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖f p‖ ^ 2 / (p.1 * p.2 : ℝ) := by
        apply mul_le_mul_of_nonneg_left hsum
        positivity
    _ = _ := by ring


theorem plan_exponent_bound
    (x ε m n T : ℝ) (hx : 1 ≤ x) (hε : 0 < ε) (hε20 : ε < 1 / 20)
    (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hlg : max (0.45 : ℝ) m + max (0.225 : ℝ) n ≤ 0.775)
    (hT0 : 0 ≤ T) (hT : T ≤ 2 * x ^ (0.45 - 2 * ε / 3)) :
    (T + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) *
      (T + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ) ≤
      4 * x ^ (1 / 2 - ε / 8) := by
  set θ : ℝ := 0.45 - 2 * ε / 3 with hθ
  have hx0 : 0 < x := by linarith
  have hxle : (0 : ℝ) ≤ x := hx0.le
  have hTθ : T ≤ 2 * x ^ θ := by simpa [hθ] using hT
  have hb1 : T + 2 * x ^ (m + ε / 12) ≤ 4 * x ^ (max θ (m + ε / 12)) := by
    have h2 : x ^ θ ≤ x ^ (max θ (m + ε / 12)) :=
      Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    have h3 : x ^ (m + ε / 12) ≤ x ^ (max θ (m + ε / 12)) :=
      Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
    linarith
  have hb2 : T + 4 * x ^ (2 * n) ≤ 6 * x ^ (max θ (2 * n)) := by
    have h2 : x ^ θ ≤ x ^ (max θ (2 * n)) :=
      Real.rpow_le_rpow_of_exponent_le hx (le_max_left _ _)
    have h3 : x ^ (2 * n) ≤ x ^ (max θ (2 * n)) :=
      Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _)
    linarith
  have hb3 : T ^ (1 / 4 : ℝ) ≤ (2 * x ^ θ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hT0 hTθ (by norm_num)
  have hE : max θ (m + ε / 12) / 2 + max θ (2 * n) / 4 + θ / 4 ≤ 1 / 2 - ε / 8 := by
    rw [hθ]
    by_cases hm45 : m ≤ 0.45
    · have hmax1 : max (0.45 : ℝ) m = 0.45 := max_eq_left hm45
      have hn325 : n ≤ 0.325 := by
        have h2 : n ≤ max (0.225 : ℝ) n := le_max_right _ _
        rw [hmax1] at hlg
        linarith
      have ha : max (0.45 - 2 * ε / 3) (m + ε / 12) ≤ 0.45 + ε / 12 := by
        apply max_le <;> linarith
      have hb : max (0.45 - 2 * ε / 3) (2 * n) ≤ 0.65 := by
        apply max_le <;> linarith
      linarith
    · push_neg at hm45
      by_cases hn225 : n ≤ 0.225
      · have hm55 : m ≤ 0.55 := by
          have hmax2 : max (0.225 : ℝ) n = 0.225 := max_eq_left hn225
          have hmax1 : max (0.45 : ℝ) m = m := max_eq_right hm45.le
          rw [hmax2, hmax1] at hlg
          linarith
        have ha : max (0.45 - 2 * ε / 3) (m + ε / 12) = m + ε / 12 := by
          apply max_eq_right
          linarith
        have hb : max (0.45 - 2 * ε / 3) (2 * n) ≤ 0.45 := by
          apply max_le <;> linarith
        rw [ha]
        linarith
      · push_neg at hn225
        have hmax1 : max (0.45 : ℝ) m = m := max_eq_right hm45.le
        have hmax2 : max (0.225 : ℝ) n = n := max_eq_right hn225.le
        rw [hmax1, hmax2] at hlg
        have ha : max (0.45 - 2 * ε / 3) (m + ε / 12) = m + ε / 12 := by
          apply max_eq_right
          linarith
        rw [ha]
        by_cases h2n : 2 * n ≤ 0.45 - 2 * ε / 3
        · have hb : max (0.45 - 2 * ε / 3) (2 * n) = 0.45 - 2 * ε / 3 := max_eq_left h2n
          rw [hb]
          linarith
        · push_neg at h2n
          have hb : max (0.45 - 2 * ε / 3) (2 * n) = 2 * n := max_eq_right h2n.le
          rw [hb]
          linarith
  have hp1 : (4 * x ^ (max θ (m + ε / 12))) ^ (1 / 2 : ℝ) =
      (4 : ℝ) ^ (1 / 2 : ℝ) * x ^ (max θ (m + ε / 12) * (1 / 2)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxle _), ← Real.rpow_mul hxle]
  have hp2 : (6 * x ^ (max θ (2 * n))) ^ (1 / 4 : ℝ) =
      (6 : ℝ) ^ (1 / 4 : ℝ) * x ^ (max θ (2 * n) * (1 / 4)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxle _), ← Real.rpow_mul hxle]
  have hp3 : (2 * x ^ θ) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (θ * (1 / 4)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hxle _), ← Real.rpow_mul hxle]
  have hmid : (4 * x ^ (max θ (m + ε / 12))) ^ (1 / 2 : ℝ) *
      (6 * x ^ (max θ (2 * n))) ^ (1 / 4 : ℝ) * (2 * x ^ θ) ^ (1 / 4 : ℝ)
      = (4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        x ^ (max θ (m + ε / 12) / 2 + max θ (2 * n) / 4 + θ / 4) := by
    rw [hp1, hp2, hp3]
    have e1 : x ^ (max θ (m + ε / 12) * (1 / 2)) * x ^ (max θ (2 * n) * (1 / 4)) *
        x ^ (θ * (1 / 4)) =
        x ^ (max θ (m + ε / 12) * (1 / 2) + max θ (2 * n) * (1 / 4) + θ * (1 / 4)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    calc (4 : ℝ) ^ (1 / 2 : ℝ) * x ^ (max θ (m + ε / 12) * (1 / 2)) *
          ((6 : ℝ) ^ (1 / 4 : ℝ) * x ^ (max θ (2 * n) * (1 / 4))) *
          ((2 : ℝ) ^ (1 / 4 : ℝ) * x ^ (θ * (1 / 4)))
        = ((4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            (x ^ (max θ (m + ε / 12) * (1 / 2)) * x ^ (max θ (2 * n) * (1 / 4)) *
              x ^ (θ * (1 / 4))) := by ring
      _ = ((4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) *
            x ^ (max θ (m + ε / 12) * (1 / 2) + max θ (2 * n) * (1 / 4) + θ * (1 / 4)) := by
            rw [e1]
      _ = _ := by congr 2; ring
  have h12 : (12 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 12) (by norm_num : (12 : ℝ) ≤ 16)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rwa [h16] at h
  have hc : (4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h62 : (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = (12 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    calc (4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)
        = (2 : ℝ) * ((6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) := by rw [h4]; ring
      _ = (2 : ℝ) * (12 : ℝ) ^ (1 / 4 : ℝ) := by rw [h62]
      _ ≤ 4 := by linarith
  have hxe : 0 ≤ x ^ (1 / 2 - ε / 8) := Real.rpow_nonneg hxle _
  calc (T + 2 * x ^ (m + ε / 12)) ^ (1 / 2 : ℝ) *
        (T + 4 * x ^ (2 * n)) ^ (1 / 4 : ℝ) * T ^ (1 / 4 : ℝ)
      ≤ (4 * x ^ (max θ (m + ε / 12))) ^ (1 / 2 : ℝ) *
        (6 * x ^ (max θ (2 * n))) ^ (1 / 4 : ℝ) * (2 * x ^ θ) ^ (1 / 4 : ℝ) := by
        gcongr
    _ = (4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        x ^ (max θ (m + ε / 12) / 2 + max θ (2 * n) / 4 + θ / 4) := hmid
    _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) * (6 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) *
        x ^ (1 / 2 - ε / 8) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le hx hE
    _ ≤ 4 * x ^ (1 / 2 - ε / 8) := by
        exact mul_le_mul_of_nonneg_right hc hxe


theorem pair_fiber_sum_le
    (S D : Finset ℕ) (A B : ℕ → ℂ) (kB NS ND : ℕ)
    (hA : ∀ m ∈ S, ‖A m‖ ≤ (((m.divisors.card : ℕ) : ℝ) ^ kB))
    (hB : ∀ d ∈ D, ‖B d‖ ≤ (((d.divisors.card : ℕ) : ℝ) ^ kB))
    (hS : ∀ m ∈ S, m ∈ Finset.Icc 1 NS)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ND) :
    (∑ p ∈ S ×ˢ D,
        (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖A p.1‖ ^ 2 * ‖B p.2‖ ^ 2 / (p.1 * p.2 : ℝ))
      ≤ (1 + Real.log (NS : ℝ)) ^ (2 ^ (2 * kB + 1)) *
        (1 + Real.log (ND : ℝ)) ^ (2 ^ (2 * kB + 1)) := by
  classical
  have hstep : (∑ p ∈ S ×ˢ D,
        (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖A p.1‖ ^ 2 * ‖B p.2‖ ^ 2 / (p.1 * p.2 : ℝ))
      ≤ (∑ m ∈ S, (((m.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (m : ℝ)) *
        (∑ d ∈ D, (((d.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (d : ℝ)) := by
    rw [Finset.sum_product, Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro m hm
    apply Finset.sum_le_sum
    intro d hd
    have hm1 : 0 < m := (Finset.mem_Icc.mp (hS m hm)).1
    have hd1 : 0 < d := (Finset.mem_Icc.mp (hD d hd)).1
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    set τm : ℝ := ((m.divisors.card : ℕ) : ℝ) with hτm
    set τd : ℝ := ((d.divisors.card : ℕ) : ℝ) with hτd
    have hτm1 : (1 : ℝ) ≤ τm := by
      have hc : 0 < m.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hc' : 1 ≤ m.divisors.card := by omega
      rw [hτm]
      exact_mod_cast hc'
    have hτd1 : (1 : ℝ) ≤ τd := by
      have hc : 0 < d.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
      have hc' : 1 ≤ d.divisors.card := by omega
      rw [hτd]
      exact_mod_cast hc'
    have hAm : ‖A m‖ ^ 2 ≤ τm ^ (2 * kB) := by
      calc ‖A m‖ ^ 2 ≤ (τm ^ kB) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA m hm) 2
        _ = τm ^ (2 * kB) := by rw [← pow_mul]; congr 1; ring
    have hBd : ‖B d‖ ^ 2 ≤ τd ^ (2 * kB) := by
      calc ‖B d‖ ^ 2 ≤ (τd ^ kB) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB d hd) 2
        _ = τd ^ (2 * kB) := by rw [← pow_mul]; congr 1; ring
    have hτmd : (((m * d).divisors.card : ℕ) : ℝ) ≤ τm * τd := by
      rw [hτm, hτd]
      exact_mod_cast LeanLab.BHP1997.EnergyLogC165.card_divisors_mul_le m d
    have hτm0 : 0 ≤ τm := by positivity
    have hτd0 : 0 ≤ τd := by positivity
    have hA0 : 0 ≤ ‖A m‖ ^ 2 := sq_nonneg _
    have hB0 : 0 ≤ ‖B d‖ ^ 2 := sq_nonneg _
    calc (((m * d).divisors.card : ℕ) : ℝ) * ‖A m‖ ^ 2 * ‖B d‖ ^ 2 / (m * d : ℝ)
        ≤ ((τm * τd) * τm ^ (2 * kB) * τd ^ (2 * kB)) / (m * d : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          calc (((m * d).divisors.card : ℕ) : ℝ) * ‖A m‖ ^ 2 * ‖B d‖ ^ 2
              ≤ (τm * τd) * ‖A m‖ ^ 2 * ‖B d‖ ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ hB0
                exact mul_le_mul_of_nonneg_right hτmd hA0
            _ ≤ (τm * τd) * τm ^ (2 * kB) * ‖B d‖ ^ 2 := by
                apply mul_le_mul_of_nonneg_right _ hB0
                exact mul_le_mul_of_nonneg_left hAm (by positivity)
            _ ≤ (τm * τd) * τm ^ (2 * kB) * τd ^ (2 * kB) := by
                exact mul_le_mul_of_nonneg_left hBd (by positivity)
      _ = (τm ^ (2 * kB + 1) / (m : ℝ)) * (τd ^ (2 * kB + 1) / (d : ℝ)) := by
          rw [pow_add, pow_add, pow_one, pow_one]
          field_simp [hm0.ne', hd0.ne']
  refine hstep.trans ?_
  have hSsum : (∑ m ∈ S, (((m.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (m : ℝ))
      ≤ (1 + Real.log (NS : ℝ)) ^ (2 ^ (2 * kB + 1)) := by
    have hsub : S ⊆ Finset.Icc 1 NS := fun m hm => hS m hm
    calc (∑ m ∈ S, (((m.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc 1 NS, (((m.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment (2 * kB + 1) NS := by
          simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      _ ≤ (1 + Real.log (NS : ℝ)) ^ (2 ^ (2 * kB + 1)) :=
          LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le (2 * kB + 1) NS
  have hDsum : (∑ d ∈ D, (((d.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (d : ℝ))
      ≤ (1 + Real.log (ND : ℝ)) ^ (2 ^ (2 * kB + 1)) := by
    have hsub : D ⊆ Finset.Icc 1 ND := fun d hd => hD d hd
    calc (∑ d ∈ D, (((d.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 ND, (((d.divisors.card : ℕ) : ℝ) ^ (2 * kB + 1)) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment (2 * kB + 1) ND := by
          simp [LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment]
      _ ≤ (1 + Real.log (ND : ℝ)) ^ (2 ^ (2 * kB + 1)) :=
          LeanLab.BHP1997.EnergyLogC165.harmonicDivisorMoment_le (2 * kB + 1) ND
  exact mul_le_mul hSsum hDsum (by positivity) (by positivity)

theorem pair_poly_L2
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (S D : Finset ℕ) (A B : ℕ → ℂ) (kB NS ND N1 : ℕ) {T : ℝ} (hT : 1 ≤ T)
    (hA : ∀ m ∈ S, ‖A m‖ ≤ (((m.divisors.card : ℕ) : ℝ) ^ kB))
    (hB : ∀ d ∈ D, ‖B d‖ ≤ (((d.divisors.card : ℕ) : ℝ) ^ kB))
    (hS : ∀ m ∈ S, m ∈ Finset.Icc 1 NS)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ND)
    (hg : ∀ p ∈ S ×ˢ D, p.1 * p.2 ∈ Finset.Icc 1 N1) :
    (∫ τ in (-T)..T,
      ‖∑ m ∈ S, ∑ d ∈ D, A m * B d * χ ((m * d : ℕ) : ZMod q) *
        (((m * d : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2)
    ≤ 2 * Real.pi ^ 3 * (T + N1) *
      ((1 + Real.log (NS : ℝ)) ^ (2 ^ (2 * kB + 1)) *
        (1 + Real.log (ND : ℝ)) ^ (2 ^ (2 * kB + 1))) := by
  classical
  have hrew : ∀ τ : ℝ,
      (∑ m ∈ S, ∑ d ∈ D, A m * B d * χ ((m * d : ℕ) : ZMod q) *
        (((m * d : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))))
      = ∑ p ∈ S ×ˢ D, (A p.1 * B p.2) * χ ((p.1 * p.2 : ℕ) : ZMod q) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I))) := by
    intro τ
    rw [Finset.sum_product]
  have hint : (∫ τ in (-T)..T,
      ‖∑ m ∈ S, ∑ d ∈ D, A m * B d * χ ((m * d : ℕ) : ZMod q) *
        (((m * d : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2)
      = ∫ τ in (-T)..T,
        ‖∑ p ∈ S ×ˢ D, (A p.1 * B p.2) * χ ((p.1 * p.2 : ℕ) : ZMod q) *
          (((p.1 * p.2 : ℕ) : ℂ) ^ (-(1 / 2 + (τ : ℂ) * I)))‖ ^ 2 := by
    congr 1
    funext τ
    rw [hrew τ]
  rw [hint]
  refine (dirichlet_pair_L2 q χ (S ×ˢ D) (fun p : ℕ × ℕ => A p.1 * B p.2) N1 hT hg).trans ?_
  have hfib := pair_fiber_sum_le S D A B kB NS ND hA hB hS hD
  have heq : (∑ p ∈ S ×ˢ D,
        (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖A p.1 * B p.2‖ ^ 2 / (p.1 * p.2 : ℝ))
      = ∑ p ∈ S ×ˢ D,
        (((p.1 * p.2).divisors.card : ℕ) : ℝ) * ‖A p.1‖ ^ 2 * ‖B p.2‖ ^ 2 / (p.1 * p.2 : ℝ) := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [norm_mul, mul_pow]
    ring
  rw [heq]
  exact mul_le_mul_of_nonneg_left hfib (by positivity)

theorem Pfun_factor
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (Mset Nset D : Finset ℕ) (A B μ : ℕ → ℂ) (u : ℂ)
    (hM : ∀ m ∈ Mset, 0 < m) (hN : ∀ n ∈ Nset, 0 < n) (hD : ∀ d ∈ D, 0 < d) :
    (∑ m ∈ Mset, ∑ d ∈ D, A m * μ d * χ ((m * d : ℕ) : ZMod q) *
        (((m * d : ℕ) : ℂ) ^ (-u))) *
      (∑ n ∈ Nset, B n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-u)))
    = ∑ p ∈ Mset ×ˢ (Nset ×ˢ D),
        A p.1 * B p.2.1 * μ p.2.2 *
          χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q) *
          (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-u)) := by
  classical
  have h1 : (∑ m ∈ Mset, ∑ d ∈ D, A m * μ d * χ ((m * d : ℕ) : ZMod q) *
        (((m * d : ℕ) : ℂ) ^ (-u)))
      = ∑ p ∈ Mset ×ˢ D, A p.1 * μ p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) *
        (((p.1 * p.2 : ℕ) : ℂ) ^ (-u)) := by
    rw [Finset.sum_product]
  rw [h1]
  calc (∑ p ∈ Mset ×ˢ D, A p.1 * μ p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) *
          (((p.1 * p.2 : ℕ) : ℂ) ^ (-u))) *
        (∑ n ∈ Nset, B n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-u)))
      = ∑ p ∈ Mset ×ˢ D, ∑ n ∈ Nset,
          (A p.1 * μ p.2 * χ ((p.1 * p.2 : ℕ) : ZMod q) *
            (((p.1 * p.2 : ℕ) : ℂ) ^ (-u))) *
          (B n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-u))) := by
        rw [Finset.sum_mul_sum]
    _ = ∑ m ∈ Mset, ∑ d ∈ D, ∑ n ∈ Nset,
          (A m * μ d * χ ((m * d : ℕ) : ZMod q) *
            (((m * d : ℕ) : ℂ) ^ (-u))) *
          (B n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-u))) := by
        rw [Finset.sum_product]
    _ = ∑ m ∈ Mset, ∑ n ∈ Nset, ∑ d ∈ D,
          A m * B n * μ d * χ ((m * n * d : ℕ) : ZMod q) *
            (((m * n * d : ℕ) : ℂ) ^ (-u)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro n hn
        apply Finset.sum_congr rfl
        intro d hd
        have hchi : χ ((m * d : ℕ) : ZMod q) * χ ((n : ℕ) : ZMod q) =
            χ ((m * n * d : ℕ) : ZMod q) := by
          rw [← map_mul]
          congr 1
          push_cast
          ring
        have hpow : (((m * d : ℕ) : ℂ) ^ (-u)) * ((n : ℂ) ^ (-u)) =
            (((m * n * d : ℕ) : ℂ) ^ (-u)) := by
          have hmd0 : (0 : ℝ) ≤ ((m * d : ℕ) : ℝ) := by positivity
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
          have hco : (((m * d : ℕ) : ℂ)) = ((((m * d : ℕ) : ℝ) : ℂ)) := by push_cast; ring
          have hnco : ((n : ℂ)) = (((n : ℝ) : ℂ)) := by push_cast; ring
          rw [hco, hnco, ← Complex.mul_cpow_ofReal_nonneg hmd0 hn0 (-u)]
          congr 1
          push_cast
          ring
        calc (A m * μ d * χ ((m * d : ℕ) : ZMod q) * (((m * d : ℕ) : ℂ) ^ (-u))) *
              (B n * χ ((n : ℕ) : ZMod q) * ((n : ℂ) ^ (-u)))
            = A m * B n * μ d * (χ ((m * d : ℕ) : ZMod q) * χ ((n : ℕ) : ZMod q)) *
                ((((m * d : ℕ) : ℂ) ^ (-u)) * ((n : ℂ) ^ (-u))) := by ring
          _ = A m * B n * μ d * χ ((m * n * d : ℕ) : ZMod q) *
                (((m * n * d : ℕ) : ℂ) ^ (-u)) := by rw [hchi, hpow]
    _ = ∑ p ∈ Mset ×ˢ (Nset ×ˢ D),
          A p.1 * B p.2.1 * μ p.2.2 *
            χ ((p.1 * p.2.1 * p.2.2 : ℕ) : ZMod q) *
            (((p.1 * p.2.1 * p.2.2 : ℕ) : ℂ) ^ (-u)) := by
        rw [Finset.sum_product]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.sum_product]


theorem interval_244_le {a b : ℝ} (hab : a ≤ b) {f g h : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hf0 : ∀ t, 0 ≤ f t) (hg0 : ∀ t, 0 ≤ g t) (hh0 : ∀ t, 0 ≤ h t) :
    (∫ t in a..b, f t * g t * h t) ≤
      (∫ t in a..b, f t ^ 2) ^ (1 / 2 : ℝ) *
        (∫ t in a..b, g t ^ 4) ^ (1 / 4 : ℝ) *
        (∫ t in a..b, h t ^ 4) ^ (1 / 4 : ℝ) := by
  have hsq := interval_244_sq hab hf hg hh hf0 hg0 hh0
  have hF0 : 0 ≤ ∫ t in a..b, f t ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun t _ => sq_nonneg _)
  have hG0 : 0 ≤ ∫ t in a..b, g t ^ 4 :=
    intervalIntegral.integral_nonneg hab (fun t _ => by positivity)
  have hH0 : 0 ≤ ∫ t in a..b, h t ^ 4 :=
    intervalIntegral.integral_nonneg hab (fun t _ => by positivity)
  have hL0 : 0 ≤ ∫ t in a..b, f t * g t * h t :=
    intervalIntegral.integral_nonneg hab (fun t _ => by
      exact mul_nonneg (mul_nonneg (hf0 t) (hg0 t)) (hh0 t))
  have hsqrtGH : Real.sqrt ((∫ t in a..b, g t ^ 4) * (∫ t in a..b, h t ^ 4)) =
      (∫ t in a..b, g t ^ 4) ^ (1 / 2 : ℝ) * (∫ t in a..b, h t ^ 4) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hG0 hH0]
  have hLle : (∫ t in a..b, f t * g t * h t) ≤
      Real.sqrt ((∫ t in a..b, f t ^ 2) *
        Real.sqrt ((∫ t in a..b, g t ^ 4) * (∫ t in a..b, h t ^ 4))) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hL0] at h1
  have hRHSeq : Real.sqrt ((∫ t in a..b, f t ^ 2) *
        Real.sqrt ((∫ t in a..b, g t ^ 4) * (∫ t in a..b, h t ^ 4))) =
      (∫ t in a..b, f t ^ 2) ^ (1 / 2 : ℝ) *
        (∫ t in a..b, g t ^ 4) ^ (1 / 4 : ℝ) *
        (∫ t in a..b, h t ^ 4) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow hF0 (Real.sqrt_nonneg _), hsqrtGH]
    have e1 : ((∫ t in a..b, g t ^ 4) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
        (∫ t in a..b, g t ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hG0]; norm_num
    have e2 : ((∫ t in a..b, h t ^ 4) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) =
        (∫ t in a..b, h t ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_mul hH0]; norm_num
    rw [Real.mul_rpow (Real.rpow_nonneg hG0 _) (Real.rpow_nonneg hH0 _), e1, e2]
    ring
  exact hLle.trans_eq hRHSeq




end LeanLab.BHP1997.Decomp528a
