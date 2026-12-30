import LeanLab.BhowmikGrimmelt2026.DecompF6237

namespace LeanLab.BhowmikGrimmelt2026

open Complex Real MeasureTheory Filter Topology Set

attribute [local instance] Classical.propDecidable

/-- A nonreal zeta zero lies strictly inside the critical strip. -/
private theorem zeta_zero_strip_f6237q :
    ∃ ρ : ℂ, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im ≠ 0 := by
  obtain ⟨ρ, him, hρ⟩ := LeanLab.HardyLittlewood1923.DecompJ1131.zeta_has_complex_zero_sym
  have hne1 : ρ ≠ 1 := by
    intro h; exact him (by simp [h])
  have hneg : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
    intro n h; exact him (by simp [h])
  have href : riemannZeta (1 - ρ) = 0 := by
    rw [riemannZeta_one_sub hneg hne1, hρ, mul_zero]
  have hrlt1 : ρ.re < 1 := by
    by_contra h
    have hge : 1 ≤ ρ.re := le_of_not_gt h
    exact riemannZeta_ne_zero_of_one_le_re hge hρ
  have hrpos : 0 < ρ.re := by
    by_contra h
    have hle : ρ.re ≤ 0 := le_of_not_gt h
    have hre1 : 1 ≤ (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hre1 href
  exact ⟨ρ, hρ, hrpos, hrlt1, him⟩

/-- The logarithmic bump kernel: smooth, compactly supported above one, and with
positive Mellin transform at the fixed nonreal zeta zero. -/
private theorem exists_bump_kernel_f6237q (ρ0 : ℂ) (hγ : ρ0.im ≠ 0) :
    ∃ (φ : ℝ → ℝ) (M : ℕ → ℝ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
      HasCompactSupport φ ∧ tsupport φ ⊆ Set.Ioi (1 : ℝ) ∧
      (∀ k x, |iteratedDeriv k φ x| ≤ M k) ∧
      0 < (Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * mellinR φ ρ0).re := by
  let γ : ℝ := ρ0.im
  have hγ' : γ ≠ 0 := hγ
  have hγabs : 0 < |γ| := abs_pos.mpr hγ'
  let δ : ℝ := min (1 / 2) (1 / (2 * |γ|))
  have hδ0 : 0 < δ := by
    apply lt_min (by norm_num)
    positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδγ : δ * |γ| ≤ 1 / 2 := by
    have hle : δ ≤ 1 / (2 * |γ|) := min_le_right _ _
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |γ|)).mp hle
    linarith
  let b : ContDiffBump (1 : ℝ) :=
    { rIn := δ / 2, rOut := δ, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let φ : ℝ → ℝ := fun x => if 0 < x then (b (Real.log x) : ℝ) else 0
  have hbzero : ∀ u : ℝ, δ ≤ dist u 1 → (b u : ℝ) = 0 := by
    intro u hu
    have := b.zero_of_le_dist (x := u) (by simpa [b, Real.dist_eq] using hu)
    simpa using this
  -- smoothness
  have hcont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : 0 < x
    · have hlogd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Real.log x :=
        Real.contDiffAt_log.mpr hx.ne'
      have hbc : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : ℝ => (b (Real.log y) : ℝ)) x :=
        (b.contDiff.contDiffAt).comp x hlogd
      refine hbc.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      have hy' : 0 < y := hy
      simp [φ, hy']
    · have hxle : x ≤ 0 := le_of_not_gt hx
      have hxlt : x < Real.exp (1 - δ) := lt_of_le_of_lt hxle (Real.exp_pos _)
      have hev : ∀ᶠ y in 𝓝 x, y < Real.exp (1 - δ) :=
        (isOpen_Iio.mem_nhds hxlt)
      have h0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun _ : ℝ => (0 : ℝ)) x :=
        contDiffAt_const
      refine h0.congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      by_cases hy0 : 0 < y
      · have hloglt : Real.log y < 1 - δ := by
          have h1 : Real.log y < Real.log (Real.exp (1 - δ)) :=
            Real.log_lt_log hy0 hy
          simpa using h1
        have hdist : δ ≤ dist (Real.log y) 1 := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith : Real.log y - 1 ≤ 0)]
          linarith
        have hz := hbzero (Real.log y) hdist
        simp [φ, hy0, hz]
      · simp [φ, hy0]
  -- compact support and support above one
  have hsupp : Function.support φ ⊆ Set.Icc (Real.exp (1 - δ)) (Real.exp (1 + δ)) := by
    intro x hx
    have hxne : φ x ≠ 0 := hx
    have hx0 : 0 < x := by
      by_contra h
      exact hxne (by simp [φ, h])
    have hbne : (b (Real.log x) : ℝ) ≠ 0 := by
      intro h; exact hxne (by simp [φ, hx0, h])
    have hdistlt : dist (Real.log x) 1 < δ := by
      by_contra h
      have hge : δ ≤ dist (Real.log x) 1 := le_of_not_gt h
      exact hbne (hbzero (Real.log x) hge)
    have hdist : |Real.log x - 1| < δ := by simpa [Real.dist_eq] using hdistlt
    have hl : 1 - δ < Real.log x := by
      have := (abs_lt.mp hdist).1; linarith
    have hr : Real.log x < 1 + δ := by
      have := (abs_lt.mp hdist).2; linarith
    have hxexp : Real.exp (Real.log x) = x := Real.exp_log hx0
    constructor
    · exact le_of_lt (by rw [← hxexp]; exact Real.exp_lt_exp.mpr hl)
    · exact le_of_lt (by rw [← hxexp]; exact Real.exp_lt_exp.mpr hr)
  have htsuppIcc : tsupport φ ⊆ Set.Icc (Real.exp (1 - δ)) (Real.exp (1 + δ)) :=
    closure_minimal hsupp isClosed_Icc
  have htsupp : tsupport φ ⊆ Set.Ioi (1 : ℝ) := by
    intro x hx
    have hx1 : Real.exp (1 - δ) ≤ x := (htsuppIcc hx).1
    have hpos : 0 < 1 - δ := by linarith
    have hgt : (1 : ℝ) < Real.exp (1 - δ) := by
      have := Real.exp_lt_exp.mpr hpos
      simpa using this
    exact lt_of_lt_of_le hgt hx1
  have hcs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  have hh := hcs.exists_bound_iteratedFDeriv hcont
  choose M hM using hh
  refine ⟨φ, M, hcont, hcs, htsupp, ?_, ?_⟩
  · intro k x
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] using
      (hM k).2 k le_rfl x
  · -- positivity of the Mellin transform at rho0
    let F : ℝ → ℂ := fun u => (b u : ℂ) * Complex.exp (ρ0 * (u : ℂ))
    have hFcont : Continuous F := by
      have h1 : Continuous (fun u : ℝ => (b u : ℂ)) :=
        Complex.continuous_ofReal.comp b.continuous
      have h2 : Continuous (fun u : ℝ => Complex.exp (ρ0 * (u : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc := h1.mul h2
      convert hc
    have hbcsC : HasCompactSupport (fun u : ℝ => (b u : ℂ)) :=
      b.hasCompactSupport.comp_left Complex.ofReal_zero
    have hFcs : HasCompactSupport F := hbcsC.mul_right
    have hFint : Integrable F := hFcont.integrable_of_hasCompactSupport hFcs
    have hmellin : mellinR φ ρ0 = ∫ u : ℝ, F u := by
      unfold mellinR
      rw [← integral_comp_exp
        (fun y : ℝ => (φ y : ℂ) * (y : ℂ) ^ (ρ0 - 1))]
      apply integral_congr_ae
      filter_upwards with u
      dsimp only [F]
      have hpos : 0 < Real.exp u := Real.exp_pos _
      have hlogexp : Real.log (Real.exp u) = u := Real.log_exp u
      have hcaste : ((Real.exp u : ℝ) : ℂ) = Complex.exp (u : ℂ) := by
        rw [Complex.ofReal_exp]
      have hφu : φ (Real.exp u) = b u := by simp [φ, hpos, hlogexp]
      rw [hφu]
      change ((Real.exp u : ℝ) : ℂ) * ((b u : ℂ) * (((Real.exp u : ℝ) : ℂ) ^ (ρ0 - 1))) =
        (b u : ℂ) * Complex.exp (ρ0 * (u : ℂ))
      rw [hcaste]
      have hcp : (Complex.exp (u : ℂ)) ^ (ρ0 - 1) =
          Complex.exp ((u : ℂ) * (ρ0 - 1)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
          Complex.log_exp (by simp [Complex.ofReal_im]; linarith [Real.pi_pos])
            (by simp [Complex.ofReal_im]; linarith [Real.pi_pos])]
      rw [hcp]
      have hprod : Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (ρ0 - 1)) =
          Complex.exp (ρ0 * (u : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (u : ℂ) * ((b u : ℂ) * Complex.exp ((u : ℂ) * (ρ0 - 1)))
            = (b u : ℂ) * (Complex.exp (u : ℂ) * Complex.exp ((u : ℂ) * (ρ0 - 1))) := by ring
        _ = (b u : ℂ) * Complex.exp (ρ0 * (u : ℂ)) := by rw [hprod]
    have hconstint : Integrable (fun u : ℝ =>
        Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * F u) := by
      exact hFint.const_mul _
    have hre : (Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * ∫ u : ℝ, F u).re =
        ∫ u : ℝ, (Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * F u).re := by
      rw [← integral_const_mul]
      change Complex.reCLM (∫ u : ℝ,
        Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * F u) =
        ∫ u : ℝ, Complex.reCLM (Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * F u)
      exact (Complex.reCLM.integral_comp_comm hconstint).symm
    rw [hmellin, hre]
    let f : ℝ → ℝ := fun u => b u * (Real.exp (ρ0.re * u) * Real.cos (γ * (u - 1)))
    have hfcont : Continuous f := by
      have h1 : Continuous (fun u : ℝ => (b u : ℝ)) := b.continuous
      have h2 : Continuous (fun u : ℝ => Real.exp (ρ0.re * u)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      have h3 : Continuous (fun u : ℝ => Real.cos (γ * (u - 1))) :=
        Real.continuous_cos.comp (continuous_const.mul
          (continuous_id.sub continuous_const))
      dsimp only [f]
      exact h1.mul (h2.mul h3)
    have hfcs : HasCompactSupport f := by
      have hf_eq : f = (fun u : ℝ => (b u : ℝ)) *
          (fun u : ℝ => Real.exp (ρ0.re * u) * Real.cos (γ * (u - 1))) := by
        ext u; rfl
      rw [hf_eq]
      exact b.hasCompactSupport.mul_right
    have hfint : Integrable f := hfcont.integrable_of_hasCompactSupport hfcs
    have hcongr : ∫ u : ℝ, (Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ))) * F u).re =
        ∫ u : ℝ, f u := by
      apply integral_congr_ae
      filter_upwards with u
      dsimp only [f, F]
      let c : ℂ := Complex.exp (-(Complex.I * ((ρ0.im : ℝ) : ℂ)))
      have h_exp : c * Complex.exp (ρ0 * (u : ℂ)) =
          Complex.exp (ρ0 * (u : ℂ) - Complex.I * ((ρ0.im : ℝ) : ℂ)) := by
        dsimp only [c]
        rw [← Complex.exp_add]
        ring_nf
      have hre_mul : (c * ((b u : ℂ) * Complex.exp (ρ0 * (u : ℂ)))).re =
          (b u : ℝ) * (c * Complex.exp (ρ0 * (u : ℂ))).re := by
        calc
          (c * ((b u : ℂ) * Complex.exp (ρ0 * (u : ℂ)))).re
              = ((c * Complex.exp (ρ0 * (u : ℂ))) * (b u : ℂ)).re := by ring_nf
          _ = (b u : ℝ) * (c * Complex.exp (ρ0 * (u : ℂ))).re := by
              rw [Complex.mul_re]
              simp [Complex.mul_im, mul_comm, mul_left_comm, mul_assoc]
      rw [hre_mul, h_exp, Complex.exp_re]
      have harg : (ρ0 * (u : ℂ) - Complex.I * ((ρ0.im : ℝ) : ℂ)).re = ρ0.re * u := by
        simp [Complex.mul_re, Complex.mul_im, Complex.sub_re]
        try ring
      have himarg : (ρ0 * (u : ℂ) - Complex.I * ((ρ0.im : ℝ) : ℂ)).im = γ * (u - 1) := by
        simp [Complex.mul_re, Complex.mul_im, Complex.sub_im, γ]
        try ring
      rw [harg, himarg]
    rw [hcongr]
    have hnonneg : ∀ u, 0 ≤ f u := by
      intro u
      dsimp only [f]
      have hb0 : 0 ≤ b u := b.nonneg' u
      have hexp0 : 0 ≤ Real.exp (ρ0.re * u) := (Real.exp_pos _).le
      by_cases hbu : b u = 0
      · simp [hbu]
      · have hdistlt : dist u 1 < δ := by
          by_contra h
          exact hbu (hbzero u (le_of_not_gt h))
        have hu1 : |u - 1| ≤ δ := by
          have : |u - 1| < δ := by simpa [Real.dist_eq] using hdistlt
          linarith
        have harg : |γ * (u - 1)| ≤ 1 / 2 := by
          rw [abs_mul]
          have h2 := mul_le_mul_of_nonneg_left hu1 (abs_nonneg γ)
          have h3 : |γ| * δ ≤ 1 / 2 := by rw [mul_comm]; exact hδγ
          exact h2.trans h3
        have hcos : 0 ≤ Real.cos (γ * (u - 1)) := by
          apply Real.cos_nonneg_of_mem_Icc
          have hpi : (1 / 2 : ℝ) ≤ Real.pi / 2 := by
            have := Real.pi_gt_three
            linarith
          have h := abs_le.mp harg
          constructor <;> linarith
        positivity
    have hposval : f 1 ≠ 0 := by
      dsimp only [f]
      have hb1 : b 1 = 1 := by
        apply b.one_of_mem_closedBall
        rw [Metric.mem_closedBall, Real.dist_eq]
        have : (0 : ℝ) ≤ δ / 2 := by positivity
        simp only [sub_self, abs_zero]
        simpa [b] using this
      simp [hb1, Real.exp_pos]
    have hposint : 0 < ∫ u : ℝ, f u :=
      hfcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hfcs hnonneg (x := 1) hposval
    exact hposint

private theorem zeta_zero_strip_of_nonreal_f6237q {ρ : ℂ}
    (hρ : riemannZeta ρ = 0) (him : ρ.im ≠ 0) :
    0 < ρ.re ∧ ρ.re < 1 := by
  have hne1 : ρ ≠ 1 := by
    intro h; exact him (by simp [h])
  have hneg : ∀ n : ℕ, ρ ≠ -(n : ℂ) := by
    intro n h; exact him (by simp [h])
  have href : riemannZeta (1 - ρ) = 0 := by
    rw [riemannZeta_one_sub hneg hne1, hρ, mul_zero]
  have hrlt1 : ρ.re < 1 := by
    by_contra h
    have hge : 1 ≤ ρ.re := le_of_not_gt h
    exact riemannZeta_ne_zero_of_one_le_re hge hρ
  have hrpos : 0 < ρ.re := by
    by_contra h
    have hle : ρ.re ≤ 0 := le_of_not_gt h
    have hre1 : 1 ≤ (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hre1 href
  exact ⟨hrpos, hrlt1⟩

private theorem cpow_inv_neg_f6237q {S : ℝ} (hS : 0 < S) (ρ : ℂ) :
    (((1 / S : ℝ) : ℂ) ^ (-ρ)) = (S : ℂ) ^ ρ := by
  have hne1 : ((1 / S : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (1 / S : ℝ) ≠ 0)
  have hneS : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  rw [Complex.cpow_def_of_ne_zero hne1, Complex.cpow_def_of_ne_zero hneS]
  have hinv : ((1 / S : ℝ) : ℂ) = (S : ℂ)⁻¹ := by
    push_cast
    field_simp
  have hlog1 : Complex.log (((1 / S : ℝ) : ℂ)) = - Complex.log (S : ℂ) := by
    rw [hinv, Complex.log_inv]
    · rw [Complex.arg_ofReal_of_nonneg hS.le]
      exact Real.pi_ne_zero.symm
  have hlogS : Complex.log (S : ℂ) = (Real.log S : ℂ) := (Complex.ofReal_log hS.le).symm
  rw [hlog1, hlogS]
  congr 1
  ring

private theorem high_zero_expansion_f6237q
    (M : ℕ → ℝ) (B T : ℝ) (hB : 0 < B) (hT : 0 < T)
    (φ : ℝ → ℝ)
    (hsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hcs : HasCompactSupport φ)
    (hsupp : tsupport φ ⊆ Set.Ioi (1 : ℝ))
    (hb : ∀ k x, |iteratedDeriv k φ x| ≤ M k)
    (χ : DirichletCharacter ℂ 1) (hχ : χ.IsPrimitive) (hχ1 : χ = 1) :
    let Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T}
    (∀ ρ : Z, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1) ∧
    Summable (fun ρ : Z => (mult χ (ρ : ℂ) : ℂ) * mellinR φ (ρ : ℂ)) ∧
    (∀ S : ℝ, 1 ≤ S →
      (∑' ρ : Z, (mult χ (ρ : ℂ) : ℂ) * mellinR (fun x => φ (x / S)) (ρ : ℂ)) =
      ∑' ρ : Z, ((mult χ (ρ : ℂ) : ℂ) * mellinR φ (ρ : ℂ)) * (S : ℂ) ^ (ρ : ℂ)) := by
  let Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T}
  have hL1 : DirichletCharacter.LFunction χ = riemannZeta := by
    rw [hχ1]
    exact DirichletCharacter.LFunction_modOne_eq
  have hstrip : ∀ ρ : Z, 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1 := by
    intro ρ
    have hz : riemannZeta (ρ : ℂ) = 0 := by
      simpa [hL1] using ρ.2.1
    have him : (ρ : ℂ).im ≠ 0 := by
      have hgt := ρ.2.2
      intro h0
      rw [h0, abs_zero] at hgt
      linarith
    exact zeta_zero_strip_of_nonreal_f6237q hz him
  refine ⟨hstrip, ?_, ?_⟩
  · have hs0 := leaf_zero_sum_summable_F6237 M B T hB hT 1 χ hχ 1 φ
      le_rfl hsm hcs hsupp hb
    have hs1 := hs0.subtype (p := fun ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0} =>
      |(ρ : ℂ).im| > T)
    let e := Equiv.subtypeSubtypeEquivSubtypeInter
      (p := fun ρ : ℂ => DirichletCharacter.LFunction χ ρ = 0)
      (q := fun ρ : ℂ => |ρ.im| > T)
    have hs2 : Summable (fun x => (mult χ ((e x) : ℂ) : ℂ) * mellinR φ ((e x) : ℂ)) := by
      refine hs1.congr (fun x => ?_)
      rfl
    have hs3 : Summable (fun ρ : Z => (mult χ (ρ : ℂ) : ℂ) * mellinR φ (ρ : ℂ)) := by
      let f : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T} → ℂ :=
        fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR φ (ρ : ℂ)
      have h := (e.summable_iff (f := f)).mp ?_
      · exact h
      · have hc := hs2
        refine hc.congr (fun x => ?_)
        rfl
    exact hs3
  · intro S hS
    have hSpos : 0 < S := by linarith
    apply tsum_congr
    intro ρ
    have hm := mellinR_dilation469 φ (ρ : ℂ) (1 / S) (by positivity)
    have hfun : (fun x : ℝ => φ ((1 / S) * x)) = fun x : ℝ => φ (x / S) := by
      ext x
      rw [one_div, inv_mul_eq_div]
    rw [hfun] at hm
    have hpow := cpow_inv_neg_f6237q hSpos (ρ : ℂ)
    rw [hm, hpow]
    ring

private theorem series_analyticAt_f6237q
    {ι : Type*} (a : ι → ℂ) (z : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖)) (w0 : ℂ)
    (hball : ∃ r > 0, ∀ i, r ≤ dist w0 (z i)) :
    AnalyticAt ℂ (fun w : ℂ => ∑' i, a i / (w - z i)) w0 := by
  obtain ⟨r, hr0, hr⟩ := hball
  have hr2 : 0 < r / 2 := by linarith
  have hne_ball : ∀ i w, w ∈ Metric.ball w0 (r / 2) → w - z i ≠ 0 := by
    intro i w hw
    have hwdist : dist w w0 < r / 2 := by simpa [Metric.mem_ball, dist_comm] using hw
    have hh : r ≤ dist w0 (z i) := hr i
    have htri : dist w0 (z i) ≤ dist w0 w + dist w (z i) := dist_triangle _ _ _
    have hdist : r / 2 ≤ dist w (z i) := by
      rw [dist_comm w0 w] at htri
      linarith
    intro h0
    have : w = z i := sub_eq_zero.mp h0
    rw [this, dist_self] at hdist
    linarith
  have hbound : ∀ i w, w ∈ Metric.ball w0 (r / 2) →
      ‖a i / (w - z i)‖ ≤ ‖a i‖ * (2 / r) := by
    intro i w hw
    have hwdist : dist w w0 < r / 2 := by simpa [Metric.mem_ball, dist_comm] using hw
    have hh : r ≤ dist w0 (z i) := hr i
    have htri : dist w0 (z i) ≤ dist w0 w + dist w (z i) := dist_triangle _ _ _
    have hdist : r / 2 ≤ dist w (z i) := by
      rw [dist_comm w0 w] at htri
      linarith
    have hden : r / 2 ≤ ‖w - z i‖ := by simpa [dist_eq_norm] using hdist
    rw [norm_div, div_eq_mul_inv]
    have hinv : ‖w - z i‖⁻¹ ≤ 2 / r := by
      rw [inv_eq_one_div, show (2 / r : ℝ) = 1 / (r / 2) by field_simp]
      exact one_div_le_one_div_of_le hr2 hden
    exact mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
  have hdiff : DifferentiableOn ℂ (fun w : ℂ => ∑' i, a i / (w - z i))
      (Metric.ball w0 (r / 2)) := by
    apply differentiableOn_tsum_of_summable_norm
      (u := fun i => ‖a i‖ * (2 / r)) (ha.mul_right (2 / r))
    · intro i w hw
      have hne := hne_ball i w hw
      have hder : DifferentiableAt ℂ (fun w : ℂ => a i / (w - z i)) w :=
        (differentiableAt_const (a i)).div
          ((differentiableAt_id : DifferentiableAt ℂ (fun w : ℂ => w) w).sub
            (differentiableAt_const (z i))) hne
      exact hder.differentiableWithinAt
    · exact Metric.isOpen_ball
    · intro i w hw
      exact hbound i w hw
  exact hdiff.analyticAt (Metric.ball_mem_nhds w0 hr2)

private theorem segment_vert_unique_f6237q (a z : ℂ) (hza : z ≠ a) (hre : z.re < 1)
    {t t' : ℝ}
    (ht : z ∈ segment ℝ a ((3 : ℂ) + (t : ℂ) * Complex.I))
    (ht' : z ∈ segment ℝ a ((3 : ℂ) + (t' : ℂ) * Complex.I)) : t = t' := by
  rcases ht with ⟨α, β, hα, hβ, hαβ, hz⟩
  rcases ht' with ⟨α', β', hα', hβ', hα'β', hz'⟩
  have hpre : ∀ r : ℝ, ((3 : ℂ) + (r : ℂ) * Complex.I).re = 3 := by
    intro r
    simp [Complex.add_re, Complex.mul_re]
  have hpim : ∀ r : ℝ, ((3 : ℂ) + (r : ℂ) * Complex.I).im = r := by
    intro r
    simp [Complex.add_im, Complex.mul_im]
  have hre_eq : α * a.re + β * 3 = z.re := by
    have := congrArg Complex.re hz
    simpa [Complex.add_re, Complex.smul_re, hpre] using this
  have hre_eq' : α' * a.re + β' * 3 = z.re := by
    have := congrArg Complex.re hz'
    simpa [Complex.add_re, Complex.smul_re, hpre] using this
  have him_eq : α * a.im + β * t = z.im := by
    have := congrArg Complex.im hz
    simpa [Complex.add_im, Complex.smul_im, hpim] using this
  have him_eq' : α' * a.im + β' * t' = z.im := by
    have := congrArg Complex.im hz'
    simpa [Complex.add_im, Complex.smul_im, hpim] using this
  have ha3 : a.re ≠ 3 := by
    intro h3
    have h1 : α = 1 - β := by linarith
    rw [h1, h3] at hre_eq
    have : z.re = 3 := by linarith
    linarith
  have hβeq : β = β' := by
    have h1 : α = 1 - β := by linarith
    have h2 : α' = 1 - β' := by linarith
    rw [h1] at hre_eq
    rw [h2] at hre_eq'
    have e1 : β * (3 - a.re) = z.re - a.re := by linarith
    have e2 : β' * (3 - a.re) = z.re - a.re := by linarith
    have hne : 3 - a.re ≠ 0 := by intro h; apply ha3; linarith
    have hsame : β * (3 - a.re) = β' * (3 - a.re) := by rw [e1, e2]
    exact mul_right_cancel₀ hne hsame
  have hβ0 : β ≠ 0 := by
    intro hb
    have hα1 : α = 1 := by linarith
    rw [hα1, hb] at hz
    simp only [one_smul, zero_smul, add_zero] at hz
    exact hza hz.symm
  have h1 : α = 1 - β := by linarith
  have h2 : α' = 1 - β' := by linarith
  rw [h1] at him_eq
  rw [h2, ← hβeq] at him_eq'
  have ht_eq : β * t = β * t' := by linarith
  exact mul_left_cancel₀ hβ0 ht_eq

private theorem isPreconnected_halfplane_compl_f6237q (Z : Set ℂ) (hZc : Z.Countable)
    (hZre : ∀ z ∈ Z, z.re < 1) :
    IsPreconnected {w : ℂ | -2 < w.re ∧ w ∉ Z} := by
  let S : Set ℂ := {w : ℂ | -2 < w.re ∧ w ∉ Z}
  have hconv : Convex ℝ {w : ℂ | -2 < w.re} := convex_halfSpace_re_gt (-2)
  have hconv2 : Convex ℝ {w : ℂ | 2 ≤ w.re} := convex_halfSpace_re_ge 2
  have h2S : (2 : ℂ) ∈ S := by
    constructor
    · norm_num
    · intro h
      have h1 := hZre 2 h
      norm_num at h1
  have key : ∀ a ∈ S, JoinedIn S a 2 := by
    intro a ha
    let p : ℝ → ℂ := fun t => (3 : ℂ) + (t : ℂ) * Complex.I
    have hp_re : ∀ t : ℝ, (p t).re = 3 := by
      intro t; simp [p, Complex.add_re, Complex.mul_re]
    have hp_im : ∀ t : ℝ, (p t).im = t := by
      intro t; simp [p, Complex.add_im, Complex.mul_im]
    let B : Set ℝ := {t | ∃ z ∈ Z, z ∈ segment ℝ a (p t)}
    have hBc : B.Countable := by
      have hsub : ∀ z ∈ Z, {t : ℝ | z ∈ segment ℝ a (p t)}.Subsingleton := by
        intro z hz t ht t' ht'
        have hza : z ≠ a := by
          intro h
          apply ha.2
          rw [← h]
          exact hz
        exact segment_vert_unique_f6237q a z hza (hZre z hz) ht ht'
      have hBeq : B = ⋃ z ∈ Z, {t : ℝ | z ∈ segment ℝ a (p t)} := by
        ext t
        simp [B]
      rw [hBeq]
      exact hZc.biUnion (fun z hz => (hsub z hz).countable)
    obtain ⟨t, htB⟩ : Bᶜ.Nonempty := (hBc.dense_compl ℝ).nonempty
    have hpS : p t ∈ S := by
      constructor
      · rw [hp_re]; norm_num
      · intro hZ
        have h1 := hZre (p t) hZ
        rw [hp_re] at h1
        norm_num at h1
    have hseg1 : segment ℝ a (p t) ⊆ S := by
      intro w hw
      refine ⟨hconv.segment_subset ha.1 hpS.1 hw, ?_⟩
      intro hwZ
      exact htB ⟨w, hwZ, hw⟩
    have hseg2 : segment ℝ (p t) 2 ⊆ S := by
      intro w hw
      have hp_ge : p t ∈ {w : ℂ | 2 ≤ w.re} := by
        change 2 ≤ (p t).re
        rw [hp_re]
        norm_num
      have h2_ge : (2 : ℂ) ∈ {w : ℂ | 2 ≤ w.re} := by
        change 2 ≤ (2 : ℂ).re
        norm_num
      have hre2 : 2 ≤ w.re := hconv2.segment_subset hp_ge h2_ge hw
      refine ⟨by linarith, ?_⟩
      intro hwZ
      have h1 := hZre w hwZ
      linarith
    exact (JoinedIn.of_segment_subset hseg1).trans (JoinedIn.of_segment_subset hseg2)
  have hpath : IsPathConnected S := ⟨2, h2S, fun a ha => (key a ha).symm⟩
  exact hpath.isConnected.isPreconnected

private theorem laplace_differentiableOn_f6237q (G : ℝ → ℂ)
    (hmeas : Measurable G) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ y : ℝ, 0 < y → ‖G y‖ ≤ C * Real.exp (-2 * y)) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∫ y : ℝ in Set.Ioi (0 : ℝ),
        G y * Complex.exp (-(w * (y : ℂ))))
      {w : ℂ | -2 < w.re} := by
  intro w0 hw0
  have hw0' : -2 < w0.re := hw0
  let ε : ℝ := (w0.re + 2) / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let r : ℝ := ε / 2
  have hr : 0 < r := by positivity
  let S : Set ℂ := Metric.ball w0 r
  have hS : S ∈ 𝓝 w0 := Metric.ball_mem_nhds w0 hr
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun w y => G y * Complex.exp (-(w * (y : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w y =>
    G y * (Complex.exp (-(w * (y : ℂ))) * (-(y : ℂ)))
  have hbase_meas : AEStronglyMeasurable (F w0) μ := by
    have h1 : AEStronglyMeasurable G μ := hmeas.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y : ℝ => Complex.exp (-(w0 * (y : ℂ)))) μ := by
      have hcont : Continuous (fun y : ℝ => Complex.exp (-(w0 * (y : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg
      exact hcont.aestronglyMeasurable
    exact h1.mul h2
  have hbase_int : Integrable (F w0) μ := by
    have hExpInt : Integrable (fun y : ℝ => Real.exp (-(2 + w0.re) * y)) μ := by
      have h := integrableOn_exp_mul_Ioi (a := -(2 + w0.re)) (by linarith) 0
      simpa [μ, IntegrableOn] using h
    have hBoundInt : Integrable (fun y : ℝ => C * Real.exp (-(2 + w0.re) * y)) μ :=
      hExpInt.const_mul C
    refine Integrable.mono' hBoundInt hbase_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(w0 * (y : ℂ))).re = -w0.re * y := by
      simp [Complex.mul_re]
    rw [hre]
    have hFb := hbound y hy0
    calc
      ‖G y‖ * Real.exp (-w0.re * y)
          ≤ (C * Real.exp (-2 * y)) * Real.exp (-w0.re * y) := by
            exact mul_le_mul_of_nonneg_right hFb (Real.exp_pos _).le
      _ = C * Real.exp (-(2 + w0.re) * y) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
  have hF'_meas : AEStronglyMeasurable (F' w0) μ := by
    have h1 : AEStronglyMeasurable G μ := hmeas.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y : ℝ =>
        Complex.exp (-(w0 * (y : ℂ))) * (-(y : ℂ))) μ := by
      have hcont : Continuous (fun y : ℝ =>
          Complex.exp (-(w0 * (y : ℂ))) * (-(y : ℂ))) :=
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal).neg).mul
          Complex.continuous_ofReal.neg
      exact hcont.aestronglyMeasurable
    exact h1.mul h2
  have hboundInt : Integrable (fun y : ℝ => C * (y * Real.exp (-(ε * y)))) μ := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := ε)
      (by norm_num) one_pos hε
    have hpow : IntegrableOn (fun y : ℝ => y * Real.exp (-(ε * y))) (Set.Ioi 0) := by
      simpa only [Real.rpow_one, neg_mul] using h
    simpa [μ, IntegrableOn, mul_assoc] using hpow.const_mul C
  have h_bound_ae : ∀ᵐ y ∂μ, ∀ w ∈ S, ‖F' w y‖ ≤ C * (y * Real.exp (-(ε * y))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    intro w hw
    have hy0 : 0 < y := hy
    have hw_dist : dist w w0 < r := by simpa [S, Metric.mem_ball] using hw
    have hw_re : w.re > w0.re - r := by
      have hnorm_lt : ‖w - w0‖ < r := by simpa [dist_eq_norm] using hw_dist
      have h1 : |w.re - w0.re| ≤ ‖w - w0‖ := by
        simpa using Complex.abs_re_le_norm (w - w0)
      have h : |w.re - w0.re| < r := h1.trans_lt hnorm_lt
      have hlow : -r < w.re - w0.re := (abs_lt.mp h).1
      linarith
    have hwre_lo : ε ≤ 2 + w.re := by
      have hw0re : w0.re = -2 + 4 * ε := by dsimp [ε]; ring
      have hr_eq : r = ε / 2 := rfl
      linarith
    dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_exp, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hy0]
    have hre : (-(w * (y : ℂ))).re = -w.re * y := by
      simp [Complex.mul_re]
    rw [hre]
    have hFb := hbound y hy0
    have hprod_exp : Real.exp (-2 * y) * Real.exp (-w.re * y) =
        Real.exp (-(2 + w.re) * y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_le : Real.exp (-(2 + w.re) * y) ≤ Real.exp (-(ε * y)) := by
      apply Real.exp_le_exp.mpr
      have hyn : 0 ≤ y := hy0.le
      nlinarith
    calc
      ‖G y‖ * (Real.exp (-w.re * y) * y)
          ≤ (C * Real.exp (-2 * y)) * (Real.exp (-w.re * y) * y) := by
            exact mul_le_mul_of_nonneg_right hFb
              (mul_nonneg (Real.exp_pos _).le hy0.le)
      _ = C * (y * (Real.exp (-2 * y) * Real.exp (-w.re * y))) := by ring
      _ = C * (y * Real.exp (-(2 + w.re) * y)) := by rw [hprod_exp]
      _ ≤ C * (y * Real.exp (-(ε * y))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_le hy0.le) hC
  have hF_meas : ∀ᶠ w in 𝓝 w0, AEStronglyMeasurable (F w) μ := by
    filter_upwards with w
    have h1 : AEStronglyMeasurable G μ := hmeas.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun y : ℝ => Complex.exp (-(w * (y : ℂ)))) μ := by
      have hcont : Continuous (fun y : ℝ => Complex.exp (-(w * (y : ℂ)))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal).neg
      exact hcont.aestronglyMeasurable
    exact h1.mul h2
  have h_diff : ∀ᵐ y ∂μ, ∀ w ∈ S, HasDerivAt (fun z : ℂ => F z y) (F' w y) w := by
    filter_upwards with y
    intro w hw
    dsimp only [F, F']
    have hlin : HasDerivAt (fun z : ℂ => -(z * (y : ℂ))) (-(y : ℂ)) w := by
      have h1 : HasDerivAt (fun z : ℂ => z * (y : ℂ)) (y : ℂ) w := by
        simpa using (hasDerivAt_id' w).mul_const (y : ℂ)
      have h2 := h1.neg
      have hfun : (-(fun z : ℂ => z * (y : ℂ))) =
          fun z : ℂ => -(z * (y : ℂ)) := by
        ext z
        rfl
      rw [hfun] at h2
      exact h2
    have hexp : HasDerivAt (fun z : ℂ => Complex.exp (-(z * (y : ℂ))))
        (Complex.exp (-(w * (y : ℂ))) * (-(y : ℂ))) w := by
      have hm := (hasDerivAt_exp (-(w * (y : ℂ)))).comp w hlin
      have hfun : (Complex.exp ∘ fun z : ℂ => -(z * (y : ℂ))) =
          fun z : ℂ => Complex.exp (-(z * (y : ℂ))) := rfl
      rw [hfun] at hm
      exact hm
    exact hexp.const_mul (G y)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (E := ℂ) (F := F) (x₀ := w0) (s := S) (μ := μ)
    hS hF_meas hbase_int hF'_meas h_bound_ae hboundInt h_diff
  have hdiffAt : DifferentiableAt ℂ
      (fun w : ℂ => ∫ y : ℝ in Set.Ioi (0 : ℝ),
        G y * Complex.exp (-(w * (y : ℂ)))) w0 := by
    have hh := hmain.2.differentiableAt
    simpa [μ, F] using hh
  exact hdiffAt.differentiableWithinAt

private theorem laplace_eq_series_f6237q
    {ι : Type*} [Countable ι] (a : ι → ℂ) (z : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖))
    (hre1 : ∀ i, (z i).re < 1)
    (G : ℝ → ℂ)
    (hG : ∀ y : ℝ, G y = ∑' i, a i * Complex.exp ((z i) * (y : ℂ)))
    {w : ℂ} (hw : 1 < w.re) :
    (∫ y : ℝ in Set.Ioi (0 : ℝ), G y * Complex.exp (-(w * (y : ℂ)))) =
      ∑' i, a i / (w - z i) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let T : ι → ℝ → ℂ := fun i y =>
    (a i * Complex.exp ((z i) * (y : ℂ))) * Complex.exp (-(w * (y : ℂ)))
  have hT_eq : ∀ i y, T i y = a i * Complex.exp ((z i - w) * (y : ℂ)) := by
    intro i y
    dsimp only [T]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hre_neg : ∀ i, (z i - w).re < 0 := by
    intro i
    simp only [Complex.sub_re]
    linarith [hre1 i]
  have hT_int : ∀ i, Integrable (T i) μ := by
    intro i
    have hbase : Integrable (fun y : ℝ => Complex.exp ((z i - w) * (y : ℂ))) μ := by
      have h := integrableOn_exp_mul_complex_Ioi (a := z i - w) (hre_neg i) 0
      simpa [μ, IntegrableOn] using h
    have hc : Integrable (fun y : ℝ => a i * Complex.exp ((z i - w) * (y : ℂ))) μ :=
      hbase.const_mul (a i)
    refine hc.congr ?_
    filter_upwards with y
    exact (hT_eq i y).symm
  have hT_intval : ∀ i, ∫ y : ℝ, T i y ∂μ = a i / (w - z i) := by
    intro i
    calc
      ∫ y : ℝ, T i y ∂μ
          = ∫ y : ℝ, a i * Complex.exp ((z i - w) * (y : ℂ)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with y
            exact hT_eq i y
      _ = a i * ∫ y : ℝ, Complex.exp ((z i - w) * (y : ℂ)) ∂μ := by
            rw [integral_const_mul]
      _ = a i * (-(1 : ℂ) / (z i - w)) := by
            have h := integral_exp_mul_complex_Ioi (a := z i - w) (hre_neg i) 0
            have h' : (∫ y : ℝ, Complex.exp ((z i - w) * (y : ℂ)) ∂μ) =
                - Complex.exp ((z i - w) * 0) / (z i - w) := by
              simpa [μ] using h
            rw [h']
            simp
      _ = a i / (w - z i) := by
            have hne : z i - w ≠ 0 := by
              intro h0
              have h1 : z i = w := sub_eq_zero.mp h0
              have hwz : (z i).re = w.re := by rw [h1]
              linarith [hre1 i]
            have hwz : w - z i ≠ 0 := by
              intro h0
              apply hne
              linear_combination -h0
            have hval : (-(1 : ℂ) / (z i - w)) = 1 / (w - z i) := by
              field_simp [hne, hwz]
              ring
            rw [hval]
            ring
  have hT_norm : ∀ i, ∫ y : ℝ, ‖T i y‖ ∂μ =
      ‖a i‖ * (1 / (w.re - (z i).re)) := by
    intro i
    calc
      ∫ y : ℝ, ‖T i y‖ ∂μ
          = ∫ y : ℝ, ‖a i‖ * Real.exp ((z i - w).re * y) ∂μ := by
            apply integral_congr_ae
            filter_upwards with y
            rw [hT_eq i y, norm_mul, Complex.norm_exp]
            simp [Complex.mul_re]
      _ = ‖a i‖ * ∫ y : ℝ, Real.exp ((z i - w).re * y) ∂μ := by
            rw [integral_const_mul]
      _ = ‖a i‖ * (-(1 : ℝ) / (z i - w).re) := by
            have h := integral_exp_mul_Ioi (a := (z i - w).re) (hre_neg i) 0
            have h' : (∫ y : ℝ, Real.exp ((z i - w).re * y) ∂μ) =
                - Real.exp ((z i - w).re * 0) / (z i - w).re := by
              simpa [μ] using h
            rw [h']
            simp
      _ = ‖a i‖ * (1 / (w.re - (z i).re)) := by
            have h1 : (z i - w).re = (z i).re - w.re := by simp
            have hne : w.re - (z i).re ≠ 0 := by linarith [hre1 i]
            rw [h1]
            congr 1
            rw [show (z i).re - w.re = -(w.re - (z i).re) by ring]
            field_simp [hne]
  have hint_sum : Summable (fun i => ∫ y : ℝ, ‖T i y‖ ∂μ) := by
    have hbf : Summable (fun i => ‖a i‖ * (1 / (w.re - 1))) :=
      ha.mul_right (1 / (w.re - 1))
    refine Summable.of_nonneg_of_le
      (fun i => integral_nonneg (fun y => norm_nonneg (T i y))) (fun i => ?_) hbf
    rw [hT_norm i]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (a i))
    have hpos : 0 < w.re - 1 := by linarith
    have hle : w.re - 1 ≤ w.re - (z i).re := by linarith [hre1 i]
    exact one_div_le_one_div_of_le hpos hle
  have heq := integral_tsum_of_summable_integral_norm (μ := μ) (F := T)
    hT_int hint_sum
  have hpoint : ∀ y : ℝ, (∑' i, T i y) = G y * Complex.exp (-(w * (y : ℂ))) := by
    intro y
    rw [hG y]
    dsimp only [T]
    rw [tsum_mul_right]
  calc
    ∫ y : ℝ in Set.Ioi (0 : ℝ), G y * Complex.exp (-(w * (y : ℂ)))
        = ∫ y : ℝ, G y * Complex.exp (-(w * (y : ℂ))) ∂μ := rfl
    _ = ∫ y : ℝ, (∑' i, T i y) ∂μ := by
          apply integral_congr_ae
          filter_upwards with y
          exact (hpoint y).symm
    _ = ∑' i, ∫ y : ℝ, T i y ∂μ := heq.symm
    _ = ∑' i, a i / (w - z i) := tsum_congr (fun i => hT_intval i)

private theorem exp_series_summable_f6237q
    {ι : Type*} (a : ι → ℂ) (z : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖))
    (hre0 : ∀ i, 0 < (z i).re) (hre1 : ∀ i, (z i).re < 1)
    (y : ℝ) :
    Summable (fun i => a i * Complex.exp ((z i) * (y : ℂ))) := by
  refine Summable.of_norm_bounded (g := fun i => ‖a i‖ * Real.exp |y|)
    (ha.mul_right (Real.exp |y|)) ?_
  intro i
  rw [norm_mul, Complex.norm_exp]
  have hre : ((z i) * (y : ℂ)).re = (z i).re * y := by simp [Complex.mul_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  rcases le_or_gt 0 y with hy | hy
  · have h1 : (z i).re * y ≤ 1 * y := mul_le_mul_of_nonneg_right (hre1 i).le hy
    rw [abs_of_nonneg hy]
    linarith
  · have h1 : (z i).re * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hre0 i).le hy.le
    rw [abs_of_neg hy]
    linarith

private theorem exp_series_continuous_f6237q
    {ι : Type*} (a : ι → ℂ) (z : ι → ℂ)
    (ha : Summable (fun i => ‖a i‖))
    (hre0 : ∀ i, 0 < (z i).re) (hre1 : ∀ i, (z i).re < 1) :
    Continuous (fun y : ℝ => ∑' i, a i * Complex.exp ((z i) * (y : ℂ))) := by
  rw [continuous_iff_continuousAt]
  intro y0
  let Y : ℝ := |y0| + 1
  have hY : |y0| < Y := by dsimp [Y]; linarith [abs_nonneg y0]
  have hcontOn : ContinuousOn
      (fun y : ℝ => ∑' i, a i * Complex.exp ((z i) * (y : ℂ)))
      (Set.Icc (-Y) Y) := by
    refine continuousOn_tsum
      (f := fun (i : ι) (y : ℝ) => a i * Complex.exp ((z i) * (y : ℂ)))
      (u := fun i => ‖a i‖ * Real.exp Y) (s := Set.Icc (-Y) Y)
      (fun i => ?_) (ha.mul_right (Real.exp Y)) (fun i y hy => ?_)
    · apply Continuous.continuousOn
      exact continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    · rw [norm_mul, Complex.norm_exp]
      have hre : ((z i) * (y : ℂ)).re = (z i).re * y := by simp [Complex.mul_re]
      rw [hre]
      have hyY : |y| ≤ Y := by
        rw [abs_le]
        constructor
        · linarith [(Set.mem_Icc.mp hy).1]
        · linarith [(Set.mem_Icc.mp hy).2]
      rcases le_or_gt 0 y with hpos | hneg
      · have hle : (z i).re * y ≤ y := by
          have := mul_le_mul_of_nonneg_right (hre1 i).le hpos
          simpa using this
        rw [abs_of_nonneg hpos] at hyY
        calc ‖a i‖ * Real.exp ((z i).re * y) ≤ ‖a i‖ * Real.exp y := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (norm_nonneg _)
          _ ≤ ‖a i‖ * Real.exp Y := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyY) (norm_nonneg _)
      · have hleY : (z i).re * y ≤ |y| := by
          have h1 : (z i).re * y ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hre0 i).le hneg.le
          rw [abs_of_neg hneg]
          linarith
        calc ‖a i‖ * Real.exp ((z i).re * y) ≤ ‖a i‖ * Real.exp |y| := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hleY) (norm_nonneg _)
          _ ≤ ‖a i‖ * Real.exp Y := by
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hyY) (norm_nonneg _)
  have hmem : Set.Icc (-Y) Y ∈ 𝓝 y0 := by
    have hlo : -Y < y0 := (abs_lt.mp hY).1
    have hhi : y0 < Y := (abs_lt.mp hY).2
    exact Icc_mem_nhds (by linarith) (by linarith)
  exact hcontOn.continuousAt hmem

private theorem riemannZetaZeros_countable_f6237q : riemannZetaZeros.Countable := by
  have hcov : riemannZetaZeros ⊆ ⋃ n : ℕ,
      (Metric.closedBall (0 : ℂ) (n : ℝ) ∩ riemannZetaZeros) := by
    intro z hz
    rw [Set.mem_iUnion]
    refine ⟨⌈‖z‖⌉₊ + 1, ?_⟩
    refine ⟨?_, hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hle : ‖z‖ ≤ (⌈‖z‖⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  refine (Set.countable_iUnion (fun n => ?_)).mono hcov
  exact ((isCompact_closedBall (0 : ℂ) (n : ℝ)).inter_riemannZetaZeros_finite).countable

private theorem exists_ball_LOne_high_f6237q (T : ℝ) (w0 : ℂ)
    (hw0 : w0 ∉ Set.range (fun ρ : {ρ : ℂ //
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 ∧ |ρ.im| > T} =>
        (ρ : ℂ))) :
    ∃ r > 0, ∀ ρ : {ρ : ℂ //
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 ∧ |ρ.im| > T},
      r ≤ dist w0 (ρ : ℂ) := by
  by_cases hz : riemannZeta w0 = 0
  · have hmem : w0 ∈ riemannZetaZeros := hz
    obtain ⟨U, hUopen, hUinter⟩ :=
      isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros w0 hmem
    have hwU : w0 ∈ U := by
      have : w0 ∈ U ∩ riemannZetaZeros := by rw [hUinter]; simp
      exact this.1
    obtain ⟨r, hr0, hballU⟩ := Metric.isOpen_iff.mp hUopen w0 hwU
    refine ⟨r / 2, by linarith, ?_⟩
    intro ρ
    by_contra hlt
    have hdist : dist w0 (ρ : ℂ) < r / 2 := by
      simpa [dist_comm] using lt_of_not_ge hlt
    have hmemU : (ρ : ℂ) ∈ U :=
      hballU (by simpa [Metric.mem_ball, dist_comm] using (lt_trans hdist (by linarith : r / 2 < r)))
    have hzρ : riemannZeta (ρ : ℂ) = 0 := by
      simpa [DirichletCharacter.LFunction_modOne_eq] using ρ.2.1
    have hmemZ : (ρ : ℂ) ∈ riemannZetaZeros := hzρ
    have hin : (ρ : ℂ) ∈ ({w0} : Set ℂ) := by
      rw [← hUinter]
      exact ⟨hmemU, hmemZ⟩
    have heq : (ρ : ℂ) = w0 := by simpa using hin
    exact hw0 ⟨ρ, heq⟩
  · have hz' : w0 ∈ riemannZetaZerosᶜ := by
      simp [riemannZetaZeros, hz]
    have hopen : IsOpen riemannZetaZerosᶜ := isClosed_riemannZetaZeros.isOpen_compl
    obtain ⟨r, hr0, hball⟩ := Metric.isOpen_iff.mp hopen w0 hz'
    refine ⟨r, hr0, ?_⟩
    intro ρ
    by_contra hlt
    have hdist : dist w0 (ρ : ℂ) < r := by
      simpa [dist_comm] using lt_of_not_ge hlt
    have hmem : (ρ : ℂ) ∈ Metric.ball w0 r := by simpa [Metric.mem_ball, dist_comm] using hdist
    have hnot := hball hmem
    have hzρ : riemannZeta (ρ : ℂ) = 0 := by
      simpa [DirichletCharacter.LFunction_modOne_eq] using ρ.2.1
    exact hnot hzρ

private theorem H_lower_bound_f6237q
    {Z : Type*} [Countable Z] (a : Z → ℂ) (z : Z → ℂ)
    (ha : Summable (fun ρ => ‖a ρ‖))
    (P : Z) (w : ℂ) (r : ℝ) (hr : 0 < r)
    (hwP : w ≠ z P)
    (hwd : dist w (z P) < r / 2)
    (hPdist : ∀ ρ : Z, ρ ≠ P → r ≤ dist (z P) (z ρ)) :
    ‖∑' ρ : Z, a ρ / (w - z ρ)‖ ≥
      ‖a P / (w - z P)‖ - (2 / r) * (∑' ρ : Z, ‖a ρ‖) := by
  classical
  let f : Z → ℂ := fun ρ => a ρ / (w - z ρ)
  have hden_other : ∀ ρ : Z, ρ ≠ P → r / 2 ≤ dist w (z ρ) := by
    intro ρ hρ
    have h1 : r ≤ dist (z P) (z ρ) := hPdist ρ hρ
    have h2 : dist (z P) (z ρ) ≤ dist (z P) w + dist w (z ρ) :=
      dist_triangle (z P) w (z ρ)
    have h3 : dist (z P) w = dist w (z P) := dist_comm _ _
    linarith
  have hnorm_bound : ∀ ρ : Z, ρ ≠ P → ‖f ρ‖ ≤ ‖a ρ‖ * (2 / r) := by
    intro ρ hρ
    have hden := hden_other ρ hρ
    have hle : r / 2 ≤ ‖w - z ρ‖ := by simpa [dist_eq_norm] using hden
    dsimp only [f]
    rw [norm_div, div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hinv : ‖w - z ρ‖⁻¹ ≤ 2 / r := by
      rw [inv_eq_one_div, show (2 / r : ℝ) = 1 / (r / 2) by field_simp]
      exact one_div_le_one_div_of_le (by linarith) hle
    exact hinv
  have hfsum : Summable f := by
    refine Summable.of_norm_bounded_eventually
      (g := fun ρ : Z => ‖a ρ‖ * (2 / r)) (ha.mul_right (2 / r)) ?_
    filter_upwards [eventually_cofinite_ne P] with ρ hρ
    exact hnorm_bound ρ hρ
  have hiter_le : ∀ ρ : Z,
      ‖(if ρ = P then (0 : ℂ) else f ρ)‖ ≤ ‖a ρ‖ * (2 / r) := by
    intro ρ
    by_cases hρ : ρ = P
    · have h2r : 0 ≤ 2 / r := by positivity
      simp [hρ, mul_nonneg (norm_nonneg _) h2r]
    · simp only [hρ, ite_false]
      exact hnorm_bound ρ hρ
  have hiter_sum : Summable (fun ρ : Z => ‖if ρ = P then (0 : ℂ) else f ρ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => hiter_le ρ)
      (ha.mul_right (2 / r))
  have hrest_bound : ‖∑' ρ : Z, (if ρ = P then (0 : ℂ) else f ρ)‖
      ≤ (2 / r) * (∑' ρ : Z, ‖a ρ‖) := by
    calc
      ‖∑' ρ : Z, (if ρ = P then (0 : ℂ) else f ρ)‖
          ≤ ∑' ρ : Z, ‖if ρ = P then (0 : ℂ) else f ρ‖ :=
            norm_tsum_le_tsum_norm hiter_sum
      _ ≤ ∑' ρ : Z, ‖a ρ‖ * (2 / r) :=
            hiter_sum.tsum_le_tsum (fun ρ => hiter_le ρ) (ha.mul_right (2 / r))
      _ = (∑' ρ : Z, ‖a ρ‖) * (2 / r) := tsum_mul_right
      _ = (2 / r) * (∑' ρ : Z, ‖a ρ‖) := by ring
  have hsplit := hfsum.tsum_eq_add_tsum_ite P
  have htri : ‖f P‖ ≤ ‖∑' ρ : Z, f ρ‖ +
      ‖∑' ρ : Z, (if ρ = P then (0 : ℂ) else f ρ)‖ := by
    have heq : f P = (∑' ρ : Z, f ρ) -
        (∑' ρ : Z, (if ρ = P then (0 : ℂ) else f ρ)) := by
      rw [hsplit]
      ring
    rw [heq]
    exact norm_sub_le _ _
  have hfP : f P = a P / (w - z P) := rfl
  rw [hfP] at htri
  linarith

theorem not_leaf_high_zero_tail_F6237 :
    ¬ (type_of% @leaf_high_zero_tail_F6237) := by
  intro hleaf
  obtain ⟨ρ0, hz0, hre0pos, hre0lt, him0⟩ := zeta_zero_strip_f6237q
  obtain ⟨φ, M, hsm, hcs, hsupp, hb, hposmellin⟩ :=
    exists_bump_kernel_f6237q ρ0 him0
  let B : ℝ := 2
  let T : ℝ := |ρ0.im| / 2
  have hB : 0 < B := by norm_num [B]
  have hT : 0 < T := by
    dsimp [T]
    exact half_pos (abs_pos.mpr him0)
  obtain ⟨C, hC0, hCbound⟩ := hleaf M B T hB hT
  let χ : DirichletCharacter ℂ 1 := 1
  have hχprim : χ.IsPrimitive := by
    dsimp [χ]
    exact DirichletCharacter.isPrimitive_one_level_one
  have hχeq : χ = 1 := rfl
  have hsplit0 := high_zero_expansion_f6237q M B T hB hT φ hsm hcs hsupp hb χ hχprim hχeq
  obtain ⟨hstrip, hsumA, hexpand⟩ := hsplit0
  let Z := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T}
  let a : Z → ℂ := fun ρ => (mult χ (ρ : ℂ) : ℂ) * mellinR φ (ρ : ℂ)
  have hsumA' : Summable a := hsumA
  have hsumNorm : Summable (fun ρ : Z => ‖a ρ‖) := hsumA'.norm
  have hZset_countable : ({ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
      |ρ.im| > T} : Set ℂ).Countable := by
    refine riemannZetaZeros_countable_f6237q.mono ?_
    intro z hz
    have hL : DirichletCharacter.LFunction χ z = 0 := hz.1
    change riemannZeta z = 0
    simpa [χ, DirichletCharacter.LFunction_modOne_eq] using hL
  haveI : Countable Z := hZset_countable.to_subtype
  let Zset : Set ℂ := Set.range (fun ρ : Z => (ρ : ℂ))
  have hZsetC : Zset.Countable := by
    refine riemannZetaZeros_countable_f6237q.mono ?_
    intro z hz
    obtain ⟨ρ, rfl⟩ := hz
    have hL : DirichletCharacter.LFunction χ (ρ : ℂ) = 0 := ρ.2.1
    change riemannZeta (ρ : ℂ) = 0
    simpa [χ, DirichletCharacter.LFunction_modOne_eq] using hL
  have hZreSet : ∀ z ∈ Zset, z.re < 1 := by
    rintro z ⟨ρ, rfl⟩
    exact (hstrip ρ).2
  let F : ℝ → ℂ := fun y => ∑' ρ : Z, a ρ * Complex.exp ((ρ : ℂ) * (y : ℂ))
  have hFsum : ∀ y : ℝ,
      Summable (fun ρ : Z => a ρ * Complex.exp ((ρ : ℂ) * (y : ℂ))) := by
    intro y
    exact exp_series_summable_f6237q a (fun ρ : Z => (ρ : ℂ)) hsumNorm
      (fun ρ => (hstrip ρ).1) (fun ρ => (hstrip ρ).2) y
  have hFcont : Continuous F := by
    dsimp only [F]
    exact exp_series_continuous_f6237q a (fun ρ : Z => (ρ : ℂ)) hsumNorm
      (fun ρ => (hstrip ρ).1) (fun ρ => (hstrip ρ).2)
  have hF_expand : ∀ S : ℝ, 1 ≤ S →
      (∑' ρ : Z, (mult χ (ρ : ℂ) : ℂ) *
        mellinR (fun x => φ (x / S)) (ρ : ℂ)) = F (Real.log S) := by
    intro S hS
    have hSpos : 0 < S := by linarith
    rw [hexpand S hS]
    apply tsum_congr
    intro ρ
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hSpos.ne')]
    have hlog : Complex.log (S : ℂ) = (Real.log S : ℂ) :=
      (Complex.ofReal_log hSpos.le).symm
    rw [hlog]
    congr 1
    rw [mul_comm]
  have hF_bound : ∀ y : ℝ, 0 ≤ y → ‖F y‖ ≤ C * Real.exp (-2 * y) := by
    intro y hy
    have hS1 : 1 ≤ Real.exp y := by
      have := Real.exp_le_exp.mpr hy
      simpa using this
    have hSpos : 0 < Real.exp y := Real.exp_pos y
    let aS : ℝ := 1 / Real.exp y
    have haSpos : 0 < aS := by positivity
    have haSle1 : aS ≤ 1 := by
      dsimp [aS]
      rw [one_div]
      exact inv_le_one_of_one_le₀ hS1
    let ΨS : ℝ → ℝ := fun x => φ (x / Real.exp y)
    have hΨfun : ΨS = fun x => φ (aS * x) := by
      ext x
      dsimp [ΨS, aS]
      rw [one_div, inv_mul_eq_div]
    have hΨsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ΨS := by
      rw [hΨfun]
      exact hsm.comp (contDiff_const.mul contDiff_id)
    have hΨcs : HasCompactSupport ΨS := by
      rw [hΨfun]
      exact hcs.comp_homeomorph (Homeomorph.mulLeft₀ aS haSpos.ne')
    have hΨsupp : tsupport ΨS ⊆ Set.Ioi (Real.exp y) := by
      rw [hΨfun]
      intro x hx
      have hm : aS * x ∈ tsupport φ :=
        tsupport_comp_subset_preimage φ (continuous_const.mul continuous_id) hx
      have h1 : (1 : ℝ) < aS * x := hsupp hm
      have h2 : Real.exp y * 1 < Real.exp y * (aS * x) :=
        mul_lt_mul_of_pos_left h1 hSpos
      have h3 : Real.exp y * (aS * x) = x := by
        dsimp [aS]
        field_simp [hSpos.ne']
      rw [Set.mem_Ioi]
      have h2' : Real.exp y < Real.exp y * (aS * x) := by simpa using h2
      linarith [h2', h3]
    have hΨb : ∀ k x, |iteratedDeriv k ΨS x| ≤ M k := by
      intro k x
      rw [hΨfun]
      rw [iteratedDeriv_comp_const_mul (hsm.of_le (by exact_mod_cast le_top)) aS]
      dsimp
      rw [abs_mul, abs_of_nonneg (pow_nonneg haSpos.le k)]
      have hpow : aS ^ k ≤ 1 := pow_le_one₀ haSpos.le haSle1
      have hMk : 0 ≤ M k := le_trans (abs_nonneg _) (hb k 0)
      calc
        aS ^ k * |iteratedDeriv k φ (aS * x)| ≤ 1 * M k :=
          mul_le_mul hpow (hb k (aS * x)) (abs_nonneg _) (by positivity)
        _ = M k := one_mul _
    have hleaf_y := hCbound 1 χ hχprim (Real.exp y) ΨS hS1 hΨsm hΨcs hΨsupp hΨb
    have htsum_eq : (∑' ρ : Z, (mult χ (ρ : ℂ) : ℂ) * mellinR ΨS (ρ : ℂ)) = F y := by
      have h := hF_expand (Real.exp y) hS1
      rw [Real.log_exp] at h
      exact h
    rw [htsum_eq] at hleaf_y
    have hpow : (Real.exp y) ^ (-B) = Real.exp (-2 * y) := by
      dsimp [B]
      rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp]
      congr 1
      ring
    rwa [hpow] at hleaf_y
  let g : ℂ → ℂ := fun w => ∫ y : ℝ in Set.Ioi (0 : ℝ),
    F y * Complex.exp (-(w * (y : ℂ)))
  have hgDiff : DifferentiableOn ℂ g {w : ℂ | -2 < w.re} := by
    have h := laplace_differentiableOn_f6237q F hFcont.measurable C hC0
      (fun y hy => hF_bound y hy.le)
    simpa [g] using h
  let H : ℂ → ℂ := fun w => ∑' ρ : Z, a ρ / (w - (ρ : ℂ))
  have hHanalytic : ∀ w0 ∈ {w : ℂ | -2 < w.re ∧ w ∉ Zset}, AnalyticAt ℂ H w0 := by
    intro w0 hw0
    have hball : ∃ r > 0, ∀ ρ : Z, r ≤ dist w0 (ρ : ℂ) := by
      have h0 : w0 ∉ Set.range (fun ρ : {ρ : ℂ //
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) ρ = 0 ∧
            |ρ.im| > T} => (ρ : ℂ)) := by
        intro hrange
        apply hw0.2
        obtain ⟨ρ, hρ⟩ := hrange
        refine ⟨⟨ρ.1, ?_, ρ.2.2⟩, hρ⟩
        simpa [χ, DirichletCharacter.LFunction_modOne_eq] using ρ.2.1
      obtain ⟨rb, hrb, hb'⟩ := exists_ball_LOne_high_f6237q T w0 h0
      refine ⟨rb, hrb, fun ρ => ?_⟩
      have hz1 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) (ρ : ℂ) = 0 := by
        simpa [χ] using ρ.2.1
      exact hb' ⟨ρ.1, hz1, ρ.2.2⟩
    have h := series_analyticAt_f6237q a (fun ρ : Z => (ρ : ℂ)) hsumNorm w0 hball
    simpa [H] using h
  let D : Set ℂ := {w : ℂ | -2 < w.re ∧ w ∉ Zset}
  have hDpre : IsPreconnected D := by
    have h := isPreconnected_halfplane_compl_f6237q Zset hZsetC hZreSet
    simpa [D] using h
  have hganalyticD : AnalyticOnNhd ℂ g D := by
    intro w0 hw0
    have hopen : IsOpen {w : ℂ | -2 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    exact hgDiff.analyticAt (hopen.mem_nhds hw0.1)
  have hHanalyticD : AnalyticOnNhd ℂ H D := fun w0 hw0 => hHanalytic w0 hw0
  have h2D : (2 : ℂ) ∈ D := by
    constructor
    · norm_num
    · intro h
      rcases h with ⟨ρ, hρ⟩
      have hρ' : (ρ : ℂ) = 2 := by simpa using hρ
      have hre : (ρ : ℂ).re = 2 := by rw [hρ']; norm_num
      linarith [(hstrip ρ).2]
  have hevent : g =ᶠ[𝓝 (2 : ℂ)] H := by
    have hmem : Metric.ball (2 : ℂ) (1 / 2) ∈ 𝓝 (2 : ℂ) :=
      Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hmem] with w hw
    have hwre : 1 < w.re := by
      have hdist : dist w 2 < 1 / 2 := by simpa [Metric.mem_ball] using hw
      have hnorm : ‖w - 2‖ < 1 / 2 := by simpa [dist_eq_norm] using hdist
      have habs : |w.re - (2 : ℂ).re| ≤ ‖w - 2‖ := by
        simpa using Complex.abs_re_le_norm (w - 2)
      norm_num at habs
      have hlt : |w.re - 2| < 1 / 2 := habs.trans_lt hnorm
      have hlow := (abs_lt.mp hlt).1
      linarith
    dsimp only [g, H]
    exact laplace_eq_series_f6237q a (fun ρ : Z => (ρ : ℂ)) hsumNorm
      (fun ρ => (hstrip ρ).2) F (fun y => rfl) hwre
  have heqDH : EqOn g H D :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hganalyticD hHanalyticD hDpre h2D hevent
  have hρ0memZ : ρ0 ∈ {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ |ρ.im| > T} := by
    constructor
    · simpa [χ, DirichletCharacter.LFunction_modOne_eq] using hz0
    · dsimp [T]
      have hpos : 0 < |ρ0.im| := abs_pos.mpr him0
      linarith
  let P : Z := ⟨ρ0, hρ0memZ⟩
  have haPne : a P ≠ 0 := by
    have hρ0ne1 : ρ0 ≠ 1 := by
      intro h
      exact him0 (by simp [h])
    have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ0 := by
      rw [hχeq, DirichletCharacter.LFunction_modOne_eq]
      exact analyticOn_riemannZeta ρ0 hρ0ne1
    have hLzero : DirichletCharacter.LFunction χ ρ0 = 0 := hρ0memZ.1
    have hOrd : analyticOrderAt (DirichletCharacter.LFunction χ) ρ0 ≠ 0 := by
      rw [analyticOrderAt_ne_zero]
      exact ⟨hAn, hLzero⟩
    have hNotTop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ0 ≠ ⊤ := by
      intro htop
      have hEv : ∀ᶠ z in 𝓝 ρ0, riemannZeta z = 0 := by
        rw [hχeq, DirichletCharacter.LFunction_modOne_eq] at htop
        exact analyticOrderAt_eq_top.mp htop
      have hAnOn : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) := analyticOn_riemannZeta
      have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      have heqOn := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hAnOn
        (fun _ _ => analyticAt_const) hconn (z₀ := ρ0) (by simp [hρ0ne1]) hEv
      have h2 : riemannZeta 2 = 0 := heqOn (by norm_num)
      exact riemannZeta_ne_zero_of_one_le_re (by norm_num) h2
    have hNat : analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ0 ≠ 0 := by
      intro h0
      apply hOrd
      rw [← Nat.cast_analyticOrderNatAt hNotTop, h0]
      simp
    have hmultne : (mult χ ρ0 : ℂ) ≠ 0 := by
      dsimp only [mult]
      exact_mod_cast hNat
    have hmellin_ne : mellinR φ ρ0 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, Complex.zero_re] at hposmellin
      linarith
    dsimp only [a, P]
    exact mul_ne_zero hmultne hmellin_ne
  have haPnorm : 0 < ‖a P‖ := norm_pos_iff.mpr haPne
  have hAr_nonneg : 0 ≤ ∑' ρ : Z, ‖a ρ‖ := tsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨U, hUopen, hUinter⟩ :=
    isDiscrete_iff_forall_mem_exists_isOpen.mp isDiscrete_riemannZetaZeros ρ0 hz0
  have hρ0U : ρ0 ∈ U := by
    have : ρ0 ∈ U ∩ riemannZetaZeros := by rw [hUinter]; simp
    exact this.1
  obtain ⟨r0, hr00, hballU⟩ := Metric.isOpen_iff.mp hUopen ρ0 hρ0U
  have hPdist : ∀ ρ : Z, ρ ≠ P → r0 ≤ dist (P : ℂ) (ρ : ℂ) := by
    intro ρ hρ
    by_contra hlt
    have hdist : dist ρ0 (ρ : ℂ) < r0 := by
      have hlt' : dist (P : ℂ) (ρ : ℂ) < r0 := lt_of_not_ge hlt
      simpa [P] using hlt'
    have hmemU : (ρ : ℂ) ∈ U := hballU (by
      rw [Metric.mem_ball, dist_comm]
      exact hdist)
    have hzρ : riemannZeta (ρ : ℂ) = 0 := by
      simpa [χ, DirichletCharacter.LFunction_modOne_eq] using ρ.2.1
    have hin : (ρ : ℂ) ∈ ({ρ0} : Set ℂ) := by
      rw [← hUinter]
      exact ⟨hmemU, hzρ⟩
    have heq : (ρ : ℂ) = ρ0 := by simpa using hin
    apply hρ
    apply Subtype.ext
    simpa [P] using heq
  have hg_cont : ContinuousAt g ρ0 := by
    have hopen : IsOpen {w : ℂ | -2 < w.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hAn : AnalyticAt ℂ g ρ0 := hgDiff.analyticAt
      (hopen.mem_nhds (by show -2 < ρ0.re; linarith))
    exact hAn.continuousAt
  have hcont_bound : ∃ δg > 0, ∀ w : ℂ, dist w ρ0 < δg →
      ‖g w - g ρ0‖ < 1 := by
    have h := Metric.continuousAt_iff.mp hg_cont 1 (by norm_num)
    obtain ⟨δg, hδg, hb⟩ := h
    exact ⟨δg, hδg, fun w hw => by
      have h' := hb (show dist w ρ0 < δg from hw)
      simpa [dist_eq_norm] using h'⟩
  obtain ⟨δg, hδgpos, hδgb⟩ := hcont_bound
  let K : ℝ := ‖g ρ0‖ + (2 / r0) * (∑' ρ : Z, ‖a ρ‖) + 1
  have hKpos : 0 < K := by
    dsimp [K]
    have h2 : 0 < 2 / r0 := by positivity
    have h3 : 0 ≤ (2 / r0) * (∑' ρ : Z, ‖a ρ‖) := mul_nonneg h2.le hAr_nonneg
    have h4 : 0 ≤ ‖g ρ0‖ := norm_nonneg _
    linarith
  let ε : ℝ := min (r0 / 4) (min (δg / 2) (‖a P‖ / (2 * K)))
  have hεpos : 0 < ε := by
    dsimp [ε]
    apply lt_min (by positivity)
    apply lt_min (by positivity)
    positivity
  have hε_r : ε < r0 / 2 := by
    have h1 : ε ≤ r0 / 4 := min_le_left _ _
    linarith
  have hε_g : ε < δg := by
    have h1 : ε ≤ min (δg / 2) (‖a P‖ / (2 * K)) := min_le_right _ _
    have h2 : ε ≤ δg / 2 := le_trans h1 (min_le_left _ _)
    linarith
  have hε_aP : K < ‖a P‖ / ε := by
    have h1 : ε ≤ min (δg / 2) (‖a P‖ / (2 * K)) := min_le_right _ _
    have h2 : ε ≤ ‖a P‖ / (2 * K) := le_trans h1 (min_le_right _ _)
    have hmul : ε * (2 * K) ≤ ‖a P‖ := by
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp h2
    rw [lt_div_iff₀ hεpos]
    have hKε : K * ε < (2 * K) * ε := by nlinarith [hεpos, hKpos]
    linarith
  let w : ℂ := ρ0 + (ε : ℂ)
  have hwd : dist w ρ0 = ε := by
    have hsub : w - ρ0 = (ε : ℂ) := by dsimp [w]; ring
    rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
  have hwne : w ≠ ρ0 := by
    intro h
    have : (ε : ℂ) = 0 := by
      have := congrArg (fun z : ℂ => z - ρ0) h
      simpa [w] using this
    have : ε = 0 := by exact_mod_cast this
    linarith
  have hwD : w ∈ D := by
    constructor
    · have hre : w.re = ρ0.re + ε := by
        simp [w, Complex.add_re]
      linarith [hre0pos, hεpos]
    · intro hrange
      obtain ⟨ρ, hρ⟩ := hrange
      have hρ' : (ρ : ℂ) = w := by simpa using hρ
      have hmemU : (ρ : ℂ) ∈ U := by
        apply hballU
        rw [Metric.mem_ball, hρ', hwd]
        linarith [hε_r, hr00]
      have hzρ : riemannZeta (ρ : ℂ) = 0 := by
        simpa [χ, DirichletCharacter.LFunction_modOne_eq] using ρ.2.1
      have hin : (ρ : ℂ) ∈ ({ρ0} : Set ℂ) := by
        rw [← hUinter]
        exact ⟨hmemU, hzρ⟩
      have heq : (ρ : ℂ) = ρ0 := by simpa using hin
      have hw_eq : w = ρ0 := by rw [← hρ', heq]
      exact hwne hw_eq
  have hgw_bound : ‖g w‖ ≤ ‖g ρ0‖ + 1 := by
    have h1 : ‖g w - g ρ0‖ < 1 := hδgb w (by rw [hwd]; exact hε_g)
    have h2 := norm_add_le (g ρ0) (g w - g ρ0)
    have h3 : g ρ0 + (g w - g ρ0) = g w := by ring
    rw [h3] at h2
    linarith
  have hHlower0 := H_lower_bound_f6237q a (fun ρ : Z => (ρ : ℂ)) hsumNorm P w r0 hr00
    (by intro h; apply hwne; simpa [P] using h) (by rw [hwd]; linarith) hPdist
  have hg_eq_H : g w = H w := heqDH hwD
  have hterm : ‖a P / (w - ρ0)‖ = ‖a P‖ / ε := by
    have hsub : w - ρ0 = (ε : ℂ) := by dsimp [w]; ring
    rw [hsub, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεpos]
  have hHlower : ‖g ρ0‖ + 1 < ‖H w‖ := by
    have h1 : ‖a P / (w - (P : ℂ))‖ = ‖a P‖ / ε := by
      simpa [P] using hterm
    have h2 : (2 / r0) * (∑' ρ : Z, ‖a ρ‖) ≤ K := by
      dsimp [K]
      have h4 : 0 ≤ ‖g ρ0‖ := norm_nonneg _
      linarith
    have hmain : ‖g ρ0‖ + 1 < ‖a P / (w - (P : ℂ))‖ - (2 / r0) * (∑' ρ : Z, ‖a ρ‖) := by
      rw [h1]
      linarith [hε_aP, h2]
    have hHw : H w = ∑' ρ : Z, a ρ / (w - (ρ : ℂ)) := rfl
    rw [hHw]
    linarith [hHlower0, hmain]
  have hcontra : ‖H w‖ ≤ ‖g ρ0‖ + 1 := by
    rw [← hg_eq_H]
    exact hgw_bound
  linarith

end LeanLab.BhowmikGrimmelt2026
