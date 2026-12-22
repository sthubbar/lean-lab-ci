import LeanLab.HelfgottMajor.Decomp269b
import LeanLab.HelfgottMajor.Inverse388

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- The sum of 1/|ρ.im| over zeros with 1 < |ρ.im| ≤ T. -/
noncomputable def invImSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
    Set.indicator {ρ | |ρ.val.im| ≤ 1}ᶜ (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) / |ρ.val.im|) ρ

/-- The sum of |ρ.im| * ‖gaussianMellin δ ρ‖^2 over zeros with 1 < |ρ.im| ≤ T. -/
noncomputable def gaussianMomentSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (δ T : ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
    Set.indicator {ρ | |ρ.val.im| ≤ 1}ᶜ (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) * |ρ.val.im| * ‖gaussianMellin δ ρ.val‖^2) ρ

/-- The zeros of `L χ` in the strip `0 < re < 1` with `|im| ≤ T` are finite.

Multiplier trick: `s ↦ (s - 1) * L χ s` is entire (for the trivial character the
pole-removed `LFunctionTrivChar₁` is used instead), it vanishes at every zero of `L χ`
inside the strip, and it is not identically zero. Hence its zero set is discrete, and a
closed bounded box meets it finitely. -/
private theorem zeros_strip_finite (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ) :
    {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}.Finite := by
  classical
  set K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ |z.im| ≤ T}
  have hKc : IsCompact K := by
    have himg : K = (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-T) T) := by
      ext z
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨(z.re, z.im), ⟨⟨h1, h2⟩, abs_le.mp h3⟩, by apply Complex.ext <;> simp⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        exact ⟨by simpa using h1, by simpa using h2, by simpa using abs_le.mpr h3⟩
    rw [himg]
    exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  set g : ℂ → ℂ := if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q
    else fun s => (s - 1) * DirichletCharacter.LFunction χ s with hg
  have hg1 : χ = 1 → g = DirichletCharacter.LFunctionTrivChar₁ q := by
    intro h; rw [hg, if_pos h]
  have hg2 : χ ≠ 1 → g = fun s => (s - 1) * DirichletCharacter.LFunction χ s := by
    intro h; rw [hg, if_neg h]
  have hgd : Differentiable ℂ g := by
    by_cases h : χ = 1
    · rw [hg1 h]
      exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
    · rw [hg2 h]
      have h1' : Differentiable ℂ fun s : ℂ => s - 1 := by fun_prop
      exact h1'.mul (DirichletCharacter.differentiable_LFunction h)
  have hex : ∃ w, g w ≠ 0 := by
    by_cases h : χ = 1
    · refine ⟨1, ?_⟩
      rw [hg1 h]
      exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
    · refine ⟨2, ?_⟩
      rw [hg2 h]
      have h2 : DirichletCharacter.LFunction χ (2 : ℂ) ≠ 0 :=
        DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (s := 2) (Or.inl h) (by norm_num)
      exact mul_ne_zero (by norm_num) h2
  have hne : ∀ z : ℂ, DirichletCharacter.LFunction χ z = 0 → z.re < 1 → g z = 0 := by
    intro z hL h1
    by_cases h : χ = 1
    · have hz1 : z ≠ 1 := by
        rintro rfl
        rw [Complex.one_re] at h1
        exact absurd h1 (by norm_num)
      have hL1 : DirichletCharacter.LFunctionTrivChar q z = 0 := by
        have h' : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) z = 0 := by
          rw [← h]; exact hL
        exact h'
      rw [hg1 h]
      simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hz1, hL1, mul_zero]
    · rw [hg2 h]
      simp only [hL, mul_zero]
  have hcod : g ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ :=
    AnalyticOnNhd.preimage_zero_mem_codiscrete (f := g)
      (hgd.differentiableOn.analyticOnNhd isOpen_univ) hex.choose_spec
  rw [Set.preimage_compl] at hcod
  obtain ⟨hclosed, hdisc⟩ := compl_mem_codiscrete_iff.mp hcod
  refine Set.Finite.subset ((hKc.inter_right hclosed).finite (hdisc.mono Set.inter_subset_right)) ?_
  rintro z ⟨hL, h0, h1, him⟩
  exact ⟨⟨le_of_lt h0, le_of_lt h1, him⟩, hne z hL h1⟩

/-- LEAF. Page 40, display 4.31. Cauchy-Schwarz inequality for sums over zeros. -/
theorem middle_mass_cauchy_schwarz (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    middleMass χ δ T ≤ sqrt (invImSum χ T) * sqrt (gaussianMomentSum χ δ T) := by
  classical
  set ι := {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}
    with hι
  have hfin : (Set.Finite {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
      ρ.re < 1 ∧ |ρ.im| ≤ T}) := zeros_strip_finite q χ T
  haveI : Fintype ι := hι.symm ▸ hfin.fintype
  let a : ι → ℝ := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) (ρ : ℂ) : ℝ)
  let b : ι → ℝ := fun ρ => ‖gaussianMellin δ (ρ : ℂ)‖
  let m : ι → ℝ := fun ρ => max |(ρ : ℂ).im| 1
  let ind : ι → ℝ := fun ρ => if |(ρ : ℂ).im| ≤ 1 then 0 else 1
  have ha : ∀ ρ, 0 ≤ a ρ := fun ρ => Nat.cast_nonneg _
  have hb : ∀ ρ, 0 ≤ b ρ := fun ρ => norm_nonneg _
  have hm : ∀ ρ, 0 < m ρ := fun ρ => lt_of_lt_of_le one_pos (le_max_right _ _)
  have hind : ∀ ρ, 0 ≤ ind ρ := by
    intro ρ; simp only [ind]; split <;> norm_num
  have hM : middleMass χ δ T = ∑ ρ : ι, ind ρ * (a ρ * b ρ) := by
    simp only [middleMass]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    show Set.indicator {ρ : ι | |(ρ : ℂ).im| ≤ 1}ᶜ (fun ρ => mellinMassTerm χ δ (ρ : ℂ)) ρ
      = ind ρ * (a ρ * b ρ)
    rw [Set.indicator_apply]
    by_cases h : |(ρ : ℂ).im| ≤ 1
    · rw [if_neg (by simp [h])]
      simp [ind, h]
    · rw [if_pos (by simp [h])]
      simp [ind, h, a, b, mellinMassTerm]
  have hI : invImSum χ T = ∑ ρ : ι, ind ρ * (a ρ / m ρ) := by
    simp only [invImSum]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    show Set.indicator {ρ : ι | |(ρ : ℂ).im| ≤ 1}ᶜ
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) (ρ : ℂ) : ℝ) / |(ρ : ℂ).im|) ρ
      = ind ρ * (a ρ / m ρ)
    rw [Set.indicator_apply]
    by_cases h : |(ρ : ℂ).im| ≤ 1
    · rw [if_neg (by simp [h])]
      simp [ind, h]
    · rw [if_pos (by simp [h])]
      have hgt : (1 : ℝ) ≤ |(ρ : ℂ).im| := le_of_lt (not_le.mp h)
      have hmv : m ρ = |(ρ : ℂ).im| := by simp only [m]; exact max_eq_left hgt
      simp [ind, h, a, hmv]
  have hG : gaussianMomentSum χ δ T
      = ∑ ρ : ι, ind ρ * (a ρ * m ρ * (b ρ) ^ 2) := by
    simp only [gaussianMomentSum]
    rw [tsum_fintype]
    refine Finset.sum_congr rfl ?_
    intro ρ _
    show Set.indicator {ρ : ι | |(ρ : ℂ).im| ≤ 1}ᶜ
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) (ρ : ℂ) : ℝ) * |(ρ : ℂ).im| *
        ‖gaussianMellin δ (ρ : ℂ)‖ ^ 2) ρ = ind ρ * (a ρ * m ρ * (b ρ) ^ 2)
    rw [Set.indicator_apply]
    by_cases h : |(ρ : ℂ).im| ≤ 1
    · rw [if_neg (by simp [h])]
      simp [ind, h]
    · rw [if_pos (by simp [h])]
      have hgt : (1 : ℝ) ≤ |(ρ : ℂ).im| := le_of_lt (not_le.mp h)
      have hmv : m ρ = |(ρ : ℂ).im| := by simp only [m]; exact max_eq_left hgt
      simp [ind, h, a, b, hmv]
  have hcs : ∑ ρ : ι, ind ρ * (a ρ * b ρ) ≤
      sqrt (∑ ρ : ι, ind ρ * (a ρ / m ρ)) *
        sqrt (∑ ρ : ι, ind ρ * (a ρ * m ρ * (b ρ) ^ 2)) := by
    have hstep : ∑ ρ : ι, ind ρ * (a ρ * b ρ) =
        ∑ ρ : ι, sqrt (ind ρ * (a ρ / m ρ)) *
          sqrt (ind ρ * (a ρ * m ρ * (b ρ) ^ 2)) := by
      refine Finset.sum_congr rfl ?_
      intro ρ _
      have hf0 : 0 ≤ ind ρ * (a ρ / m ρ) :=
        mul_nonneg (hind ρ) (div_nonneg (ha ρ) (le_of_lt (hm ρ)))
      have hprod : ind ρ * (a ρ / m ρ) * (ind ρ * (a ρ * m ρ * (b ρ) ^ 2)) =
          (ind ρ * (a ρ * b ρ)) ^ 2 := by
        have hmne : m ρ ≠ 0 := ne_of_gt (hm ρ)
        field_simp
        try ring
      rw [← Real.sqrt_mul (x := ind ρ * (a ρ / m ρ)) hf0]
      rw [hprod, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (mul_nonneg (hind ρ) (mul_nonneg (ha ρ) (hb ρ)))]
    rw [hstep]
    have h := Real.sum_sqrt_mul_sqrt_le (s := Finset.univ)
      (f := fun ρ : ι => ind ρ * (a ρ / m ρ))
      (g := fun ρ : ι => ind ρ * (a ρ * m ρ * (b ρ) ^ 2))
      (fun ρ => mul_nonneg (hind ρ) (div_nonneg (ha ρ) (le_of_lt (hm ρ))))
      (fun ρ => mul_nonneg (hind ρ) (mul_nonneg (mul_nonneg (ha ρ) (le_of_lt (hm ρ)))
        (sq_nonneg _)))
    simpa using h
  rw [hM, hI, hG]
  exact hcs


/-- LEAF. Pages 38 to 40, Lemma 4.3 with display 4.26, and page 43, display 4.42.
Partial summation against the zero count of display 4.26 turns the zero sum into an integral
of t times the squared Mellin norm against log of qt over 2 pi, which Plancherel bounds by
nTwo times T log qT, plus count error terms of the same order. The factor sqrt of log qT is
needed: the zero count to height T grows like T log qT, so the old right side with no log
fails for large q at T = 2 and for q = 1 near T = 3.3e8. Restated by architect
arch20261108T1030Z, which also added the primitive and critical line hypotheses of Lemma 4.4. -/
theorem gaussian_moment_sum_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    sqrt (gaussianMomentSum χ δ T) ≤
      (sqrt Sec45.nTwo * sqrt T + sqrt Sec45.nLog * sqrt T) * sqrt (log (q * T)) := by
  sorry

/-- LEAF. Page 40. Riemann-Stieltjes zero count error integrals. -/
theorem inv_im_sum_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (T : ℝ) (hT : 1 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    sqrt (invImSum χ T) * (sqrt Sec45.nTwo * sqrt T + sqrt Sec45.nLog * sqrt T) ≤
      (sqrt Sec45.nTwo + sqrt Sec45.nLog) * sqrt T * log (q * T) +
      (17.21 * sqrt Sec45.nLog - log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo) * sqrt T +
      2.15581 * (0.5 * log q + 17.7) := by
  classical
  let zeroWeight : ℝ → ℂ → ℝ := fun t ρ =>
    Set.indicator {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ t}
      (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) ρ
  let zeroCount : ℝ → ℝ := fun t => ∑' ρ : ℂ, zeroWeight t ρ
  have hcount : ∀ t : ℝ, 1 ≤ t → t ≤ T →
      zeroCount t ≤ t / π * log (q * t) + 0.5 * log (q * t) + 17.7 := by
    intro t ht _
    have h := ZeroCount1623.strip_count χ hχ t ht
    have e : zeroCount t = ∑' ρ : ZeroCount1623.ZeroIdx χ t,
        (ZeroCount1623.mult χ ρ.val : ℝ) := by
      dsimp [zeroCount, zeroWeight]
      exact (tsum_subtype _ _).symm
    rw [e]
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    have ht0 : 0 < t := by linarith
    rw [log_div (mul_pos hq ht0).ne' (by positivity)] at h
    have hc : 0 ≤ log (2 * π * exp 1) := by
      rw [log_mul (by positivity) (by positivity), log_exp]
      have := LeanLab.HelfgottMajor.log_two_pi_gt
      linarith
    have hs : 0 ≤ t / π := div_nonneg ht0.le pi_pos.le
    nlinarith [mul_nonneg hs hc]
  have hfin_supp (u : ℝ) : (Function.support (zeroWeight u)).Finite := by
    apply (ZeroCount1623.stripZeros_finite χ u).subset
    intro ρ hρ
    have hmem : DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
        ρ.re < 1 ∧ |ρ.im| ≤ u := by
      by_contra hh
      exact hρ (by
        simp only [zeroWeight, Set.indicator_apply, Set.mem_ofPred_eq]
        exact ite_eq_right hh)
    exact hmem
  have hi : invImSum χ T ≤ 0.5 * log (q * T) ^ 2 + log (q * T) + 17.7 := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
    have hq0 : (0 : ℝ) < q := by linarith
    have hT0 : 0 < T := by linarith
    have hL : 0 ≤ log (q * T) := log_nonneg (by nlinarith)
    have hlogT : log T ≤ log (q * T) := log_le_log hT0 (by nlinarith)
    have hlogT0 : 0 ≤ log T := log_nonneg hT
    have hfin := hfin_supp T
    let s : Finset ℂ := hfin.toFinset.filter (fun ρ => 1 < |ρ.im|)
    have hs (ρ : ℂ) (hρ : ρ ∈ s) : 1 < |ρ.im| ∧ |ρ.im| ≤ T := by
      have hm : zeroWeight T ρ ≠ 0 := hfin.mem_toFinset.mp (Finset.mem_filter.mp hρ).1
      have hp : DirichletCharacter.LFunction χ ρ = 0 ∧ 0 < ρ.re ∧
          ρ.re < 1 ∧ |ρ.im| ≤ T := by
        by_contra hh
        exact hm (by
          simp only [zeroWeight, Set.indicator_apply, Set.mem_ofPred_eq]
          exact ite_eq_right hh)
      exact ⟨(Finset.mem_filter.mp hρ).2, hp.2.2.2⟩
    have hinv : invImSum χ T = ∑ ρ ∈ s, zeroWeight T ρ / |ρ.im| := by
      let A : Set ℂ := {ρ : ℂ | DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}
      calc
        invImSum χ T = ∑' ρ : A,
            (if 1 < |ρ.val.im| then
              (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) / |ρ.val.im|
             else 0) := by
          unfold invImSum
          apply tsum_congr
          intro ρ
          simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
        _ = ∑' ρ : ℂ, A.indicator (fun ρ => if 1 < |ρ.im| then
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / |ρ.im| else 0) ρ :=
          tsum_subtype A (fun ρ : ℂ => if 1 < |ρ.im| then
            (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) / |ρ.im| else 0)
        _ = ∑' ρ : ℂ, if 1 < |ρ.im| then zeroWeight T ρ / |ρ.im| else 0 := by
          apply tsum_congr
          intro ρ
          by_cases hρ : ρ ∈ A <;> by_cases hi : 1 < |ρ.im| <;>
            simp [zeroWeight, A, hρ, hi] at *
        _ = ∑ ρ ∈ s, (if 1 < |ρ.im| then zeroWeight T ρ / |ρ.im| else 0) := by
          apply tsum_eq_sum
          intro ρ hρ
          by_cases hi : 1 < |ρ.im|
          · rw [ite_eq_left hi]
            have hm : zeroWeight T ρ = 0 := by
              by_contra hh
              apply hρ
              exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr hh, hi⟩
            rw [hm, zero_div]
          · rw [ite_eq_right hi]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro ρ hρ
          rw [ite_eq_left (hs ρ hρ).1]
    have hcount' : ∀ t : ℝ, 1 ≤ t → t ≤ T →
        (∑ ρ ∈ s, if |ρ.im| ≤ t then zeroWeight T ρ else 0) ≤
          (log (q * T) / π) * t + (0.5 * log (q * T) + 17.7) := by
      intro t ht htT
      have ht0 : 0 < t := by linarith
      have hlog : log (q * t) ≤ log (q * T) :=
        log_le_log (mul_pos hq0 ht0) (mul_le_mul_of_nonneg_left htT hq0.le)
      have hcut (ρ : ℂ) : (if |ρ.im| ≤ t then zeroWeight T ρ else 0) = zeroWeight t ρ := by
        by_cases hh : |ρ.im| ≤ t
        · have hhT := hh.trans htT
          simp [hh, zeroWeight, Set.indicator_apply, hhT]
        · simp [hh, zeroWeight, Set.indicator_apply]
      have hsum : Summable (zeroWeight t) := summable_of_hasFiniteSupport (hfin_supp t)
      have hc : (∑ ρ ∈ s, zeroWeight t ρ) ≤ zeroCount t := by
        change (∑ ρ ∈ s, zeroWeight t ρ) ≤ ∑' ρ : ℂ, zeroWeight t ρ
        apply hsum.sum_le_tsum
        intro ρ _
        unfold zeroWeight
        simp only [Set.indicator_apply]
        split_ifs <;> positivity
      simp_rw [hcut]
      apply hc.trans ((hcount t ht htT).trans ?_)
      have htpi : 0 ≤ t / π := div_nonneg ht0.le pi_pos.le
      have heq : log (q * T) / π * t = t / π * log (q * T) := by ring
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left hlog htpi]
    have hb := Inverse388.reciprocal_sum_le_of_count s (fun ρ : ℂ => |ρ.im|)
      (zeroWeight T) T (log (q * T) / π) (0.5 * log (q * T) + 17.7)
      hT hs hcount'
    rw [← hinv] at hb
    have ha : log (q * T) / π ≤ 0.5 * log (q * T) := by
      rw [div_le_iff₀ pi_pos]
      have hp : 2 ≤ π := by have := pi_gt_three; linarith
      nlinarith [mul_nonneg hL (sub_nonneg.mpr hp)]
    have ha0 : 0 ≤ log (q * T) / π := div_nonneg hL pi_pos.le
    nlinarith [mul_le_mul_of_nonneg_left hlogT ha0,
      mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 + log (q * T) by linarith)]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL : 0 ≤ log (q * T) := log_nonneg (by nlinarith)
  have hsqrt_budget (L : ℝ) (hL : 0 ≤ L) :
      sqrt (0.5 * L ^ 2 + L + 17.7) ≤ L + 5 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg L]
  have hs := (Real.sqrt_le_sqrt hi).trans (hsqrt_budget _ hL)
  have hnTwo_nLog : Sec45.nTwo ≤ Sec45.nLog := by
    have hp := Real.pi_gt_three
    have hg := LeanLab.Helfgott2013.GammaFine.gamma_gt_fine
    have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    have hs := Real.sqrt_nonneg π
    have hb : 8 ≤ π ^ 2 + 2 * eulerMascheroniConstant ^ 2 +
        8 * eulerMascheroniConstant * log 2 + 8 * log 2 ^ 2 := by
      nlinarith [sq_nonneg eulerMascheroniConstant, sq_nonneg (log 2),
        mul_nonneg (show 0 ≤ eulerMascheroniConstant by linarith) hl.le]
    unfold Sec45.nTwo Sec45.nLog
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hb)]
  have hlogcoeff : log (2 * π * sqrt (exp 1)) ≤ 3 := by
    rw [log_mul (by positivity) (by positivity), Real.log_sqrt (exp_pos 1).le, log_exp]
    have hp : 2 * π ≤ (2 : ℝ) ^ 3 := by have := Real.pi_lt_four; norm_num; linarith
    have hl := log_le_log (by positivity : 0 < 2 * π) hp
    rw [log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    have htwo := Real.log_two_lt_d9
    linarith
  have hfive : 5 * (sqrt Sec45.nTwo + sqrt Sec45.nLog) ≤
      17.21 * sqrt Sec45.nLog - log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo := by
    have h := Real.sqrt_le_sqrt hnTwo_nLog
    have ha := Real.sqrt_nonneg Sec45.nTwo
    have hb := Real.sqrt_nonneg Sec45.nLog
    have hc := mul_le_mul_of_nonneg_right hlogcoeff ha
    nlinarith
  have hc := mul_le_mul_of_nonneg_right hfive (sqrt_nonneg T)
  have htail : 0 ≤ 2.15581 * (0.5 * log q + 17.7) := by
    have := log_nonneg hq
    positivity
  have hm := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ sqrt Sec45.nTwo * sqrt T + sqrt Sec45.nLog * sqrt T by positivity)
  nlinarith

/-- What the two leaves give together: the Cauchy Schwarz product with the restated Gaussian
moment leaf. CONDITIONAL ON gaussian_moment_sum_bound. This is the left side of
inv_im_sum_bound times sqrt of log qT, so the leaves miss middle_mass_bound by exactly
that factor. -/
theorem middle_mass_le_of_leaves (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    middleMass χ δ T ≤
      sqrt (invImSum χ T) * (sqrt Sec45.nTwo * sqrt T + sqrt Sec45.nLog * sqrt T) *
        sqrt (log (q * T)) := by
  have h1 := middle_mass_cauchy_schwarz q χ δ T hT
  have h2 := gaussian_moment_sum_bound q χ hχ δ T hT hzeros
  have h4 := mul_le_mul_of_nonneg_left h2 (sqrt_nonneg (invImSum χ T))
  calc middleMass χ δ T ≤ sqrt (invImSum χ T) * sqrt (gaussianMomentSum χ δ T) := h1
    _ ≤ _ := h4
    _ = _ := by ring

/-- Assembly target, exactly Decomp269b.middle_mass_bound. BLOCKED GAP, architect
arch20261108T1030Z: after the restatement of gaussian_moment_sum_bound the leaves give only
middle_mass_le_of_leaves, a factor sqrt of log qT above what inv_im_sum_bound controls. The
gap is in the split itself: for q = 1, by the zero density and stationary phase, invImSum is
near log T squared over 2 pi and the worst Gaussian moment near 0.313 T log T, so the Cauchy
Schwarz product passes this right side once log T is about 130. The paper on pages 39 and 40
applies Cauchy Schwarz to integrals after partial summation, not to the zero sum. -/
theorem middle_mass_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (δ T : ℝ) (hT : 1 ≤ T)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ T → s.re = 1 / 2) :
    middleMass χ δ T ≤
      (sqrt Sec45.nTwo + sqrt Sec45.nLog) * sqrt T * log (q * T) +
      (17.21 * sqrt Sec45.nLog - log (2 * π * sqrt (exp 1)) * sqrt Sec45.nTwo) * sqrt T +
      2.15581 * (0.5 * log q + 17.7) := by
  exact Decomp526a.middle_mass_bound q χ hχ δ T hT hzeros

end LeanLab.HelfgottMajor.DecompJ1153
