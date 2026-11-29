import LeanLab.HelfgottMajor.DQTailIBPBranches
import LeanLab.HelfgottMajor.Prep1121TailRepair

/-!
Burst fable-20261129, session S3, step ibp. P0014, Helfgott, Major arcs for Goldbach's problem,
arXiv 1305.2897v4, page 41 display 4.36 and page 42 displays 4.37 to 4.41.

Proved twins of the two open LEAFs of `DQTailIBPBranches`: `exp_branch_ibp` and
`gaussian_branch_ibp`. Both follow from the integration by parts already proved in
`Prep1121TailRepair` for the two branch majorant `tailEnv`: the exponential branch is the case
of zero shift, and the Gaussian branch is the difference of the case of shift delta and the
case of zero shift. The boundary term that page 38 drops is kept. No new definitions.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DQTailIBPProved1129
open Real MeasureTheory LeanLab.HelfgottMajor
open LeanLab.HelfgottMajor.Prep1121TailRepair

/-- PROVED. Integrability on the tail of the majorant of display 4.34 against the three
densities of displays 4.28 and 4.35, page 38 and page 41. -/
theorem env_dens_integrable (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => tailEnv δ t * mainDensity q t) (Set.Ioi T) ∧
    IntegrableOn (fun t => tailEnv δ t * (0.15 / t)) (Set.Ioi T) ∧
    IntegrableOn (fun t => tailEnv δ t * TailIntegral123.countDensity q t) (Set.Ioi T) := by
  have h1 := (integrable_env_mul δ hT _ (C := (q : ℝ) + 7) (by
    unfold mainDensity
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log (by fun_prop)
    intro t ht
    have : (1:ℝ) ≤ t := hT.trans ht
    have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
    positivity) (fun t ht => mainDensity_bound q (hT.trans ht))).1
  have h2 := (integrable_env_mul δ hT (fun t => 0.15 / t) (C := 1) (by
    apply ContinuousOn.div continuousOn_const continuousOn_id
    intro t ht; have : (1:ℝ) ≤ t := hT.trans ht; simp only [id]; positivity) (by
    intro t ht
    have : (1:ℝ) ≤ t := hT.trans ht
    rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith)).1
  have h3 := (integrable_env_mul δ hT _ (continuousOn_countDensity q hT)
    (fun t ht => countDensity_bound q (hT.trans ht))).1
  exact ⟨h1, h2, h3⟩

/-- PROVED. P0014 page 38, displays 4.27 and 4.28 with the boundary term kept: integration by
parts of the weight minus f prime of the two branch majorant against
2 bookMain t + 2 bookError t - 2 bookMain T + 2 bookError T, for any shift. -/
theorem env_ibp (q : ℕ) [NeZero q] (δ : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    IntegrableOn (fun t => tailEnvDeriv δ t *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, tailEnvDeriv δ t *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) =
      2 * (∫ t in Set.Ioi T, tailEnv δ t * mainDensity q t) +
        2 * (∫ t in Set.Ioi T, tailEnv δ t * (0.15 / t)) +
          4 * (tailEnv δ T * ZeroCount1623.bookError q T) := by
  have hT0 : (0 : ℝ) ≤ T := by linarith
  obtain ⟨hgint, hGT⟩ := tailEnv_eq_integral δ hT0
  obtain ⟨hI1, hI2⟩ := ibp_integrable q δ hT
  have hgU_eq : (fun t => tailEnvDeriv δ t *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) =
      fun t => (2 * (tailEnvDeriv δ t *
          (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (tailEnvDeriv δ t * ZeroCount1623.bookError q t)) +
          (2 * ZeroCount1623.bookError q T) * tailEnvDeriv δ t := by
    funext t; ring
  have hA : IntegrableOn (fun t => 2 * (tailEnvDeriv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T))) (Set.Ioi T) :=
    hI1.const_mul 2
  have hB2 : IntegrableOn (fun t => 2 * (tailEnvDeriv δ t * ZeroCount1623.bookError q t))
      (Set.Ioi T) := hI2.const_mul 2
  have hC : IntegrableOn (fun t => 2 * ZeroCount1623.bookError q T * tailEnvDeriv δ t)
      (Set.Ioi T) := hgint.const_mul _
  have hAB : IntegrableOn (fun t => 2 * (tailEnvDeriv δ t *
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T)) +
        2 * (tailEnvDeriv δ t * ZeroCount1623.bookError q t)) (Set.Ioi T) := hA.add hB2
  rw [hgU_eq]
  refine ⟨hAB.add hC, ?_⟩
  rw [integral_add hAB hC, integral_add hA hB2,
    integral_const_mul, integral_const_mul, integral_const_mul, ← hGT,
    ibp_main q δ hT, ibp_error q δ hT]
  ring

/-- PROVED twin of the LEAF `DQTailIBPBranches.exp_branch_ibp`. P0014 page 41, display 4.36,
exponential branch f of t = e to the minus 0.1598 t. Integration by parts on Ioi T, with the
boundary term 4 f of T bookError T kept, and integrability. -/
theorem exp_branch_ibp_proved (q : ℕ) [NeZero q] (T : ℝ) (hT : 100 ≤ T) :
    IntegrableOn (fun t => 0.1598 * exp (-0.1598 * t) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T, 0.1598 * exp (-0.1598 * t) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) ≤
      2 * TailIntegral123.expTailIntegral q T +
        4 * exp (-0.1598 * |T|) * ZeroCount1623.bookError q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  obtain ⟨hi, he⟩ := env_ibp q 0 hT1
  have e : (fun t => 0.1598 * exp (-0.1598 * t) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) =
      fun t => tailEnvDeriv 0 t *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T) := by
    funext t; simp [tailEnvDeriv]
  rw [e]
  refine ⟨hi, ?_⟩
  rw [he]
  have hd := density_integral_le q 0 hT1
  rw [tailEnv_integral_split q 0 hT1] at hd
  have hG : TailIntegral123.gaussianTailIntegral (q : ℝ) 0 T = 0 := by
    simp [TailIntegral123.gaussianTailIntegral]
  have hE : tailEnv 0 T = exp (-0.1598 * |T|) := by
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ T)]; simp [tailEnv]
  rw [hG] at hd
  rw [hE]
  linarith

/-- PROVED. The Gaussian branch of the majorant against any f is the difference of the shift
delta case and the zero shift case. -/
theorem gauss_split (δ : ℝ) (hδ : δ ≠ 0) (f : ℝ → ℝ) (S : Set ℝ)
    (h0 : IntegrableOn (fun t => tailEnv 0 t * f t) S)
    (hd : IntegrableOn (fun t => tailEnv δ t * f t) S) :
    IntegrableOn (fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2) * f t) S ∧
    (∫ t in S, exp (-0.1065 * (t / (π * |δ|)) ^ 2) * f t) =
      (∫ t in S, tailEnv δ t * f t) - ∫ t in S, tailEnv 0 t * f t := by
  have e : (fun t => exp (-0.1065 * (t / (π * |δ|)) ^ 2) * f t) =
      fun t => tailEnv δ t * f t - tailEnv 0 t * f t := by
    funext t; simp only [tailEnv, hδ, ite_false, ite_true]; ring
  rw [e]
  exact ⟨hd.sub h0, integral_sub hd h0⟩

/-- PROVED. The Gaussian branch of the weight minus f prime against any f is the difference of
the shift delta case and the zero shift case; 2 times 0.1065 is 0.213. -/
theorem gauss_deriv_split (δ : ℝ) (hδ : δ ≠ 0) (f : ℝ → ℝ) (S : Set ℝ)
    (h0 : IntegrableOn (fun t => tailEnvDeriv 0 t * f t) S)
    (hd : IntegrableOn (fun t => tailEnvDeriv δ t * f t) S) :
    IntegrableOn (fun t => 0.213 * t / (π * |δ|) ^ 2 *
      exp (-0.1065 * (t / (π * |δ|)) ^ 2) * f t) S ∧
    (∫ t in S, 0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2) * f t) =
      (∫ t in S, tailEnvDeriv δ t * f t) - ∫ t in S, tailEnvDeriv 0 t * f t := by
  have e : (fun t => 0.213 * t / (π * |δ|) ^ 2 *
      exp (-0.1065 * (t / (π * |δ|)) ^ 2) * f t) =
      fun t => tailEnvDeriv δ t * f t - tailEnvDeriv 0 t * f t := by
    funext t; simp only [tailEnvDeriv, hδ, ite_false, ite_true]; ring
  rw [e]
  exact ⟨hd.sub h0, integral_sub hd h0⟩

/-- PROVED twin of the LEAF `DQTailIBPBranches.gaussian_branch_ibp`. P0014 page 42, displays
4.37 to 4.41, Gaussian branch f of t = e to the minus 0.1065 times t over pi delta squared,
delta nonzero. Integration by parts on Ioi T with the boundary term kept, and integrability. -/
theorem gaussian_branch_ibp_proved (q : ℕ) [NeZero q] (δ T : ℝ) (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    IntegrableOn (fun t => 0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) (Set.Ioi T) ∧
    (∫ t in Set.Ioi T,
        0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) ≤
      2 * TailIntegral123.gaussianTailIntegral q δ T +
        4 * exp (-0.1065 * (|T| / (π * |δ|)) ^ 2) * ZeroCount1623.bookError q T := by
  have hT1 : (1 : ℝ) ≤ T := by have := (le_max_right _ _).trans hT; linarith
  obtain ⟨hi0, he0⟩ := env_ibp q 0 hT1
  obtain ⟨hid, hed⟩ := env_ibp q δ hT1
  obtain ⟨hi, he⟩ := gauss_deriv_split δ hδ (fun t =>
    2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
      2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T) (Set.Ioi T) hi0 hid
  refine ⟨hi, ?_⟩
  rw [he, hed, he0]
  obtain ⟨a0, b0, c0⟩ := env_dens_integrable q 0 hT1
  obtain ⟨ad, bd, cd⟩ := env_dens_integrable q δ hT1
  obtain ⟨ia, ea⟩ := gauss_split δ hδ (fun t => mainDensity q t) (Set.Ioi T) a0 ad
  obtain ⟨ib, eb⟩ := gauss_split δ hδ (fun t => 0.15 / t) (Set.Ioi T) b0 bd
  obtain ⟨ic, ec⟩ := gauss_split δ hδ (fun t => TailIntegral123.countDensity q t)
    (Set.Ioi T) c0 cd
  have hmono : (∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) * mainDensity q t) +
      (∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) * (0.15 / t)) ≤
      ∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        TailIntegral123.countDensity q t := by
    rw [← integral_add ia ib]
    apply setIntegral_mono_on (ia.add ib) ic measurableSet_Ioi
    intro t ht
    have ht1 : (1:ℝ) ≤ t := hT1.trans (le_of_lt ht)
    have hG : 0 ≤ exp (-0.1065 * (t / (π * |δ|)) ^ 2) := (exp_pos _).le
    have e : TailIntegral123.countDensity q t = mainDensity q t + 1 / (4 * t) := rfl
    rw [e]
    have : 0.15 / t ≤ 1 / (4 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h3 := mul_le_mul_of_nonneg_left this hG
    simp only [Pi.add_apply]
    rw [mul_add]
    linarith
  have hGI : TailIntegral123.gaussianTailIntegral (q : ℝ) δ T =
      ∫ t in Set.Ioi T, exp (-0.1065 * (t / (π * |δ|)) ^ 2) *
        TailIntegral123.countDensity q t := by
    simp only [TailIntegral123.gaussianTailIntegral, hδ, ite_false]
  have hE : exp (-0.1065 * (|T| / (π * |δ|)) ^ 2) = tailEnv δ T - tailEnv 0 T := by
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ T)]
    simp only [tailEnv, hδ, ite_false, ite_true]; ring
  rw [hGI, hE]
  rw [ea, eb] at hmono
  nlinarith [hmono]

example : type_of% @exp_branch_ibp_proved = type_of% @DQTailIBPBranches.exp_branch_ibp := rfl
example : type_of% @gaussian_branch_ibp_proved =
    type_of% @DQTailIBPBranches.gaussian_branch_ibp := rfl

/-- PROVED twin of `DQTailCountSplit.stieltjes_integral_le_tail`, which there depends on the
two branch LEAFs; here it rests on the two proved twins above, so nothing under it is open.
P0014 page 41, displays 4.35 and 4.36, integration by parts on Ioi T keeping the boundary
term that page 38 drops. The statement is copied from `DQTailCountSplit`; that module is not
imported here, so the match of statements is by text and not by a type check. -/
theorem stieltjes_integral_le_tail_proved
    (q : ℕ) [NeZero q] (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∫ t in Set.Ioi T,
        (0.1598 * exp (-0.1598 * t) +
          if δ = 0 then 0 else
            0.213 * t / (π * |δ|) ^ 2 * exp (-0.1065 * (t / (π * |δ|)) ^ 2)) *
        (2 * ZeroCount1623.bookMain q t + 2 * ZeroCount1623.bookError q t -
          2 * ZeroCount1623.bookMain q T + 2 * ZeroCount1623.bookError q T)) ≤
      2 * (TailIntegral123.expTailIntegral q T +
        TailIntegral123.gaussianTailIntegral q δ T) +
      4 * (exp (-0.1598 * |T|) +
        if δ = 0 then 0 else exp (-0.1065 * (|T| / (π * |δ|)) ^ 2)) *
        ZeroCount1623.bookError q T := by
  have hT100 : (100 : ℝ) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hiE, hE⟩ := exp_branch_ibp_proved q T hT100
  by_cases hδ : δ = 0
  · have hG : TailIntegral123.gaussianTailIntegral (q : ℝ) δ T = 0 := by
      unfold TailIntegral123.gaussianTailIntegral; simp [hδ]
    simp only [hδ, ite_true, add_zero]
    rw [hδ] at hG
    rw [hG]
    linarith
  · obtain ⟨hiG, hG⟩ := gaussian_branch_ibp_proved q δ T hδ hT
    simp only [hδ, ite_false, add_mul]
    rw [MeasureTheory.integral_add hiE hiG]
    linarith

end LeanLab.HelfgottMajor.DQTailIBPProved1129

#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.env_dens_integrable
#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.env_ibp
#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.exp_branch_ibp_proved
#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.gauss_split
#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.gauss_deriv_split
#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.gaussian_branch_ibp_proved
#print axioms LeanLab.HelfgottMajor.DQTailIBPProved1129.stieltjes_integral_le_tail_proved
