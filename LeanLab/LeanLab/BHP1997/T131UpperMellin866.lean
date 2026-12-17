/-
P0069 page 24 display 4.1. Mellin smoothing for the exact bump in the upper leaf.
The argument uses the Mellin to Fourier reduction already used in Decomp528d.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp528d
import LeanLab.BHP1997.MinorantDefs1208
import LeanLab.BHP1997.SPLIT_leaf_section4Block_mean_value_positive_small_low
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Tactic

namespace LeanLab.BHP1997.T131UpperMellin866

open Complex MeasureTheory Filter Set
open scoped FourierTransform SchwartzMap Topology

/-- P0069 page 24 display 4.1. The lab upper taper admits Mellin inversion
on the imaginary axis and its Mellin kernel decays at every polynomial rate. -/
theorem upper_bump_mellin (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2) :
    Complex.VerticalIntegrable (mellin (fun u : ℝ => (φ u : ℂ))) 0 ∧
    (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ^ n *
      ‖mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I)‖ ≤ C) ∧
    (∀ r : ℝ, 0 < r → (φ r : ℂ) = (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (r : ℂ) ^ (-((t : ℂ) * I)) * mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I)) := by
  have hzero (u : ℝ) (hu : u ≤ 5 / 8 ∨ 13 / 8 ≤ u) : φ u = 0 := by
    apply φ.zero_of_le_dist
    rw [hφ, Real.dist_eq]
    rcases hu with hl | hh
    · linarith [neg_le_abs (u - 9 / 8)]
    · linarith [le_abs_self (u - 9 / 8)]
  let g : ℝ → ℂ := fun s => (φ (Real.exp (-s)) : ℂ)
  have hsm : ContDiff ℝ (⊤ : ℕ∞) g :=
    Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp (by fun_prop))
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)) ?_
    intro s hs
    have hr : s < -2 ∨ 2 < s := by simpa only [mem_Icc, not_and_or, not_le] using hs
    have hbig : (3 : ℝ) ≤ Real.exp 2 := by
      have h := Real.add_one_le_exp (2 : ℝ)
      linarith
    have hsmall : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, one_div, inv_le_inv₀ (Real.exp_pos _) (by norm_num : 0 < (3 : ℝ))]
      exact hbig
    have hz : φ (Real.exp (-s)) = 0 := by
      apply hzero
      rcases hr with h | h
      · right
        have hle := Real.exp_le_exp.mpr (show 2 ≤ -s by linarith)
        linarith
      · left
        have hle := Real.exp_le_exp.mpr (show -s ≤ -2 by linarith)
        linarith
    simp [g, hz]
  let F := 𝓕 (hg.toSchwartzMap hsm)
  have hFourier (t : ℝ) :
      mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I) = F (t / (2 * Real.pi)) := by
    rw [mellin_eq_fourier]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, neg_zero, Real.exp_zero,
      one_smul, Complex.mul_im, mul_one, add_zero]
    rfl
  have hInt : Complex.VerticalIntegrable (mellin (fun u : ℝ => (φ u : ℂ))) 0 := by
    unfold Complex.VerticalIntegrable
    simp only [Complex.ofReal_zero, zero_add, hFourier]
    exact (SchwartzMap.integrable F).comp_div (by positivity : 2 * Real.pi ≠ 0)
  refine ⟨hInt, ?_, ?_⟩
  · intro n
    let C := (2 * Real.pi) ^ n * (SchwartzMap.seminorm ℂ n 0) F
    refine ⟨C, mul_nonneg (by positivity) (apply_nonneg _ _), fun t => ?_⟩
    rw [hFourier]
    have hb := SchwartzMap.norm_pow_mul_le_seminorm ℂ F n (t / (2 * Real.pi))
    rw [Real.norm_eq_abs] at hb
    have hp : |t| ^ n = (2 * Real.pi) ^ n * |t / (2 * Real.pi)| ^ n := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_pow]
      field_simp
    rw [hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  · have hc : Continuous (fun u : ℝ => (φ u : ℂ)) :=
      Complex.continuous_ofReal.comp φ.continuous
    have hTop : (fun u : ℝ => (φ u : ℂ)) =O[atTop] (fun u : ℝ => u ^ (-1 : ℝ)) := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_ge_atTop (13 / 8 : ℝ)] with u hu
      simp [hzero u (Or.inr hu)]
    have hBot : (fun u : ℝ => (φ u : ℂ)) =O[𝓝[>] 0] (fun u : ℝ => u ^ (1 : ℝ)) := by
      apply Asymptotics.IsBigO.of_bound 1
      have hi : ∀ᶠ u : ℝ in 𝓝 (0 : ℝ), u < 5 / 8 := eventually_lt_nhds (by norm_num)
      filter_upwards [hi.filter_mono nhdsWithin_le_nhds] with u hu
      simp [hzero u (Or.inl hu.le)]
    have hM : MellinConvergent (fun u : ℝ => (φ u : ℂ)) (0 : ℂ) :=
      mellinConvergent_of_isBigO_rpow (a := 1) (b := -1)
        (hc.continuousOn.locallyIntegrableOn measurableSet_Ioi)
        hTop (by norm_num) (by simpa using hBot) (by norm_num)
    intro r hr
    have hInv := (mellinInv_mellin_eq 0 _ hr (by simpa using hM) hInt hc.continuousAt).symm
    simpa only [mellinInv, Complex.ofReal_zero, zero_add, smul_eq_mul,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat] using hInv

/-- P0069 page 24 display 4.1. The exact upper taper can be taken outside a
finite Dirichlet sum as an absolutely convergent Mellin integral. -/
theorem finite_upper_bump_mellin (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2)
    (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < k) (c : ℕ → ℂ) {x : ℝ} (hx : 0 < x) :
    (∑ k ∈ S, (φ ((k : ℝ) / x) : ℂ) * c k) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I) *
          ∑ k ∈ S, (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * c k := by
  obtain ⟨hInt, _, hInv⟩ := upper_bump_mellin φ hφ
  let K : ℝ → ℂ := fun t => mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I)
  have hK : Integrable K := by
    simpa only [K, Complex.VerticalIntegrable, Complex.ofReal_zero, zero_add] using hInt
  have hpos (k : ℕ) (hk : k ∈ S) : 0 < (k : ℝ) / x :=
    div_pos (by exact_mod_cast hS k hk) hx
  have hterm (k : ℕ) (hk : k ∈ S) :
      Integrable (fun t : ℝ => (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * K t * c k) := by
    have hcont : Continuous (fun t : ℝ => (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I))) :=
      (show Continuous (fun t : ℝ => -((t : ℂ) * I)) by fun_prop).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr (hpos k hk).ne'))
    have hb (t : ℝ) : ‖(((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I))‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (hpos k hk)]
      simp
    exact (hK.bdd_mul hcont.aestronglyMeasurable (Filter.Eventually.of_forall hb)).mul_const (c k)
  change (∑ k ∈ S, (φ ((k : ℝ) / x) : ℂ) * c k) = (1 / (2 * Real.pi) : ℂ) *
    ∫ t : ℝ, K t * ∑ k ∈ S, (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * c k
  have he (t : ℝ) :
      K t * (∑ k ∈ S, (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * c k) =
      ∑ k ∈ S, (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * K t * c k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [he]
  rw [integral_finsetSum S hterm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hInv ((k : ℝ) / x) (hpos k hk), integral_mul_const]
  change _ * (∫ t : ℝ, (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * K t) * c k =
    _ * ((∫ t : ℝ, (((k : ℝ) / x : ℝ) : ℂ) ^ (-((t : ℂ) * I)) * K t) * c k)
  ring

/-- P0069 page 11 and page 24 display 4.1. A well-spaced bound at a fixed
character controls the integrated norm with at most a factor of two. -/
theorem integral_of_wellSpaced_norm_bound {q : ℕ} (χ : DirichletCharacter ℂ q)
    (F : ℝ × DirichletCharacter ℂ q → ℂ) (hF : Continuous fun t : ℝ => F (t, χ))
    {a b T B : ℝ} (ha : -T ≤ a) (hb : b ≤ T)
    (hbound : ∀ S : Finset (ℝ × DirichletCharacter ℂ q), Thm4.WellSpaced S →
      (∀ p ∈ S, |p.1| ≤ T) → ∑ p ∈ S, ‖F p‖ ≤ B) :
    (∫ t in a..b, ‖F (t, χ)‖) ≤ 2 * B := by
  classical
  obtain ⟨S₁, S₂, hI₁, hI₂, hsep₁, hsep₂, hsum⟩ :=
    Decomp528a.leaf_section4Block_integral_le_two_wellspaced_sums
      (fun t => ‖F (t, χ)‖) hF.norm (fun _ => norm_nonneg _) a b
  let e : ℝ ↪ ℝ × DirichletCharacter ℂ q := ⟨fun t => (t, χ), fun _ _ h => congrArg Prod.fst h⟩
  have hs (S : Finset ℝ) (hI : ∀ t ∈ S, a ≤ t ∧ t ≤ b)
      (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 1 ≤ |s - t|) : ∑ t ∈ S, ‖F (t, χ)‖ ≤ B := by
    have hWell : Thm4.WellSpaced (S.map e) := by
      intro p hp p' hp' hne _
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp'
      exact hsep s hs t ht (fun he => hne (congrArg e he))
    have hHeight : ∀ p ∈ S.map e, |p.1| ≤ T := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      exact abs_le.mpr ⟨ha.trans (hI t ht).1, (hI t ht).2.trans hb⟩
    have h := hbound (S.map e) hWell hHeight
    rw [Finset.sum_map] at h
    exact h
  linarith [hs S₁ hI₁ hsep₁, hs S₂ hI₂ hsep₂]

/-- P0069 page 24, display 4.1. Mellin separation for the upper
bump gives the untapered polynomial at the shifted height. -/
theorem finite_upper_dirichlet_mellin (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2)
    (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < k) (c : ℕ → ℂ) {x : ℝ} (hx : 0 < x)
    (s : ℂ) :
    (∑ k ∈ S, (φ ((k : ℝ) / x) : ℂ) * (c k / (k : ℂ) ^ s)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I) * (x : ℂ) ^ ((t : ℂ) * I) *
          (∑ k ∈ S, c k / (k : ℂ) ^ (s + (t : ℂ) * I)) := by
  rw [finite_upper_bump_mellin φ hφ S hS _ hx]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [Complex.ofReal_natCast] using
    Decomp528d.mellin_phase_dirichlet (by exact_mod_cast hS k hk : (0 : ℝ) < k) hx s t (c k)

/-- P0069 page 24, display 4.1. Taking the norm of the separated
polynomial leaves only the norm of the kernel and the shifted polynomial. -/
theorem finite_upper_dirichlet_mellin_norm_le
    (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2)
    (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < k) (c : ℕ → ℂ) {x : ℝ} (hx : 0 < x)
    (s : ℂ) :
    ‖∑ k ∈ S, (φ ((k : ℝ) / x) : ℂ) * (c k / (k : ℂ) ^ s)‖ ≤
      (1 / (2 * Real.pi)) * ∫ t : ℝ,
        ‖mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I)‖ *
          ‖∑ k ∈ S, c k / (k : ℂ) ^ (s + (t : ℂ) * I)‖ := by
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = (1 / (2 * Real.pi) : ℝ) := by
    norm_num [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hphase (t : ℝ) : ‖(x : ℂ) ^ ((t : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  rw [finite_upper_dirichlet_mellin φ hφ S hS c hx, norm_mul, hc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [norm_mul, hphase, mul_one] using norm_integral_le_integral_norm
    (fun t : ℝ => mellin (fun u : ℝ => (φ u : ℂ)) ((t : ℂ) * I) *
      (x : ℂ) ^ ((t : ℂ) * I) * ∑ k ∈ S, c k / (k : ℂ) ^ (s + (t : ℂ) * I))

/-- P0069 page 24, display 4.1. The integrated norm of the tapered
polynomial is bounded by the Mellin average of untapered height integrals. -/
theorem upper_dirichlet_integral_norm_le (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2)
    (S : Finset ℕ) (hS : ∀ k ∈ S, 0 < k) (c : ℕ → ℂ) {x : ℝ} (hx : 0 < x)
    (σ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    let K (v : ℝ) := mellin (fun u : ℝ => (φ u : ℂ)) ((v : ℂ) * I)
    let F (t : ℝ) := ∑ k ∈ S, c k / (k : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I)
    let Fφ (t : ℝ) := ∑ k ∈ S,
      (φ ((k : ℝ) / x) : ℂ) * (c k / (k : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I))
    (∫ t in a..b, ‖Fφ t‖) ≤
      (1 / (2 * Real.pi)) * ∫ v : ℝ, ‖K v‖ * (∫ t in a + v..b + v, ‖F t‖) := by
  intro K F Fφ
  obtain ⟨hVK, _, _⟩ := upper_bump_mellin φ hφ
  have hK : Integrable K := by
    simpa only [K, Complex.VerticalIntegrable, Complex.ofReal_zero, zero_add] using hVK
  have hkR (k : ℕ) (hk : k ∈ S) : (0 : ℝ) < k := by exact_mod_cast hS k hk
  have hkC (k : ℕ) (hk : k ∈ S) : (k : ℂ) ≠ 0 := by exact_mod_cast (hS k hk).ne'
  let s (t : ℝ) := (σ : ℂ) + (t : ℂ) * I
  have hs : Continuous s := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hFc (k : ℕ) (hk : k ∈ S) : Continuous (fun t => c k / (k : ℂ) ^ s t) :=
    continuous_const.div (hs.const_cpow (Or.inl (hkC k hk)))
      (fun t => Complex.cpow_ne_zero_iff.mpr (Or.inl (hkC k hk)))
  have hF : Continuous F := continuous_finsetSum _ hFc
  have hFφ : Continuous Fφ :=
    continuous_finsetSum _ (fun k hk => continuous_const.mul (hFc k hk))
  let B := ∑ k ∈ S, ‖c k‖ / (k : ℝ) ^ σ
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => by positivity
  have hFb (t : ℝ) : ‖F t‖ ≤ B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (hkR k hk)]
    simp
  let μ := volume.restrict (Set.uIoc a b)
  letI : IsFiniteMeasure μ := by
    apply isFiniteMeasure_restrict.mpr
    simp [Set.uIoc_of_le hab, Real.volume_Ioc]
  let G (t v : ℝ) := ‖K v‖ * ‖F (t + v)‖
  have hD : Integrable (fun z : ℝ × ℝ => B * ‖K z.2‖) (μ.prod volume) :=
    (integrable_const B).mul_prod hK.norm
  have hGI : Integrable (Function.uncurry G) (μ.prod volume) := by
    apply hD.mono'
    · exact (hK.norm.comp_snd μ).aestronglyMeasurable.mul
        (hF.norm.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
    · filter_upwards with z
      change ‖‖K z.2‖ * ‖F (z.1 + z.2)‖‖ ≤ B * ‖K z.2‖
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hFb _) (norm_nonneg _)
  let C : ℝ := 1 / (2 * Real.pi)
  have hJ : IntervalIntegrable (fun t => ∫ v : ℝ, G t v) volume a b :=
    intervalIntegrable_iff.mpr hGI.integral_prod_left
  have hpt (t : ℝ) : ‖Fφ t‖ ≤ C * ∫ v : ℝ, G t v := by
    have hp := finite_upper_dirichlet_mellin_norm_le φ hφ S hS c hx (s t)
    simpa only [Fφ, C, G, K, F, s, Complex.ofReal_add, add_mul, add_assoc] using hp
  calc
    _ ≤ ∫ t in a..b, C * (∫ v : ℝ, G t v) :=
      intervalIntegral.integral_mono_on hab (hFφ.norm.intervalIntegrable a b) (hJ.const_mul C)
        (fun t _ => hpt t)
    _ = C * ∫ v : ℝ, (∫ t in a..b, G t v) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral_integral_swap hGI]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with v
      dsimp [G]
      rw [intervalIntegral.integral_const_mul]
      exact congrArg (fun h : ℝ => ‖K v‖ * h)
        (intervalIntegral.integral_comp_add_right (fun t : ℝ => ‖F t‖) v)

/-- P0069 pages 32 and 41. Above the square-root cutoff, the prime
weight and its rough composite excess equal the starting rough count. -/
theorem upper_rough_seed_eq {x : ℝ} {k : ℕ} (hk : Real.sqrt x < (k : ℝ)) :
    Decomp132.primeWeight k +
      (if k = 0 then 0 else (1 - Decomp132.primeWeight k) * MinorantDefs1208.lowerRho x k) =
      MinorantDefs1208.lowerRho x k := by
  have hk0 : k ≠ 0 := by
    intro h
    simpa only [h, Nat.cast_zero, not_lt_of_ge (Real.sqrt_nonneg x)] using hk
  by_cases hp : k.Prime
  · have hcut : MinorantDefs1208.topCut x ≤ k := by
      exact Nat.succ_le_of_lt ((Nat.floor_lt (Real.sqrt_nonneg x)).2 hk)
    have hmin : MinorantDefs1208.topCut x ≤ k.minFac := by simpa only [hp.minFac_eq] using hcut
    have hr : MinorantDefs1208.lowerRho x k = 1 :=
      ite_eq_left (Or.inr hmin)
    simp [Decomp132.primeWeight, hp, hk0, hr]
  · simp [Decomp132.primeWeight, hp, hk0]

/-- The exact upper taper lies where the starting rough count
equals the prime weight plus its rough composite excess. -/
theorem upper_tapered_rough_seed_eq (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2)
    (c : ℝ → ℕ → ℝ) {x : ℝ} (hx : 4 ≤ x) (k : ℕ) :
    φ ((k : ℝ) / x) * DecompC165b.section4SiftedFamily (fun x k =>
      Decomp132.primeWeight k +
        ((if k = 0 then 0 else (1 - Decomp132.primeWeight k) * MinorantDefs1208.lowerRho x k) +
          c x k)) x k =
    φ ((k : ℝ) / x) * DecompC165b.section4SiftedFamily (fun x k =>
      MinorantDefs1208.lowerRho x k + c x k) x k := by
  by_cases hzero : φ ((k : ℝ) / x) = 0
  · simp only [hzero, zero_mul]
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 4).trans_le hx
  have hk : (5 / 8 : ℝ) < (k : ℝ) / x := by
    by_contra! h
    apply hzero
    apply φ.zero_of_le_dist
    rw [hφ, Real.dist_eq]
    linarith [neg_le_abs ((k : ℝ) / x - 9 / 8)]
  have hk' := (lt_div_iff₀ hx0).mp hk
  have hsqrt : Real.sqrt x ≤ x / 2 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr hx)]
  have hseed := upper_rough_seed_eq (x := x) (k := k) (by linarith)
  simp only [DecompC165b.section4SiftedFamily, ← add_assoc, hseed]

/-- Page 41, construction of the upper sequence. In display 4.1
the tapered initial coefficient can be expressed as the rough count. -/
theorem upper_tapered_rough_mean_value_iff (φ : ContDiffBump (9 / 8 : ℝ)) (hφ : φ.rOut = 1 / 2)
    (c : ℝ → ℕ → ℝ) (ε : ℝ) :
    Decomp312c.MeanValue41 ε (fun x k => φ ((k : ℝ) / x) *
      DecompC165b.section4SiftedFamily (fun x k => Decomp132.primeWeight k +
        ((if k = 0 then 0 else (1 - Decomp132.primeWeight k) * MinorantDefs1208.lowerRho x k) +
          c x k)) x k) ↔
    Decomp312c.MeanValue41 ε (fun x k => φ ((k : ℝ) / x) *
      DecompC165b.section4SiftedFamily (fun x k => MinorantDefs1208.lowerRho x k + c x k) x k) := by
  have hc {a b : ℝ → ℕ → ℝ} (hab : ∀ x : ℝ, 4 ≤ x → ∀ k, a x k = b x k)
      (h : Decomp312c.MeanValue41 ε a) : Decomp312c.MeanValue41 ε b := by
    intro A hA
    obtain ⟨C, X, hX⟩ := h A hA
    refine ⟨C, max X 4, fun x hx q hq hqA χ σ hσ => ?_⟩
    have h₄ : (4 : ℝ) ≤ x := (le_max_right _ _).trans hx
    simpa only [← hab x h₄] using hX x ((le_max_left _ _).trans hx) q hq hqA χ σ hσ
  exact ⟨hc (fun x hx k => upper_tapered_rough_seed_eq φ hφ c hx k),
    hc (fun x hx k => (upper_tapered_rough_seed_eq φ hφ c hx k).symm)⟩

end LeanLab.BHP1997.T131UpperMellin866
