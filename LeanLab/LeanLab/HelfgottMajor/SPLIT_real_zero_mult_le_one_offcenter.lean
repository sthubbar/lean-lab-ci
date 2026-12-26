import LeanLab.HelfgottMajor.DecompF1602
import LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip

/-!
Split of `real_zero_mult_le_one_offcenter` in
`LeanLab.HelfgottMajor.SPLIT_at_most_two_real_zeros_in_strip`.

The target bounds by one the analytic multiplicity of an off-central real
zero of a Dirichlet `L`-function in the open critical strip. The split
isolates the passage to the underlying primitive character, the reflection
of real zeros and multiplicities about the central line, and the
nonvanishing of the derivative at a real zero in the right half of the
strip. The assembly theorem `real_zero_mult_le_one_offcenter_split` proves
the exact target from these leaves with no remaining open proof hole.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF10073
open Real DecompJ1153
open LeanLab.HelfgottMajor.Decomp388a

/-- LEAF: Reduction to the primitive character, the vanishing step. On the
open critical strip the `L`-function of a Dirichlet character vanishes at a
point exactly when the `L`-function of its primitive inducing character
vanishes there, since the extra Euler factors are nonzero in the right
half plane. -/

private lemma euler_factor_ne_of_re_pos_z4x9c {r : ℕ} (χ : DirichletCharacter ℂ r) {p : ℕ}
    (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ (p : ZMod r) * (p : ℂ) ^ (-s) ≠ 0 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hn : ‖χ (p : ZMod r) * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0, Complex.neg_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (-s.re) := mul_le_mul_of_nonneg_right
        (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ < 1 := by
        rw [one_mul]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
  intro hz
  have hh : χ (p : ZMod r) * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hz).symm
  rw [hh, norm_one] at hn
  exact (lt_irrefl 1) hn

private lemma euler_product_ne_of_re_pos_z4x9c {r : ℕ} (χ : DirichletCharacter ℂ r) (Q : ℕ) {s : ℂ}
    (hs : 0 < s.re) :
    (∏ p ∈ Q.primeFactors, (1 - χ (p : ZMod r) * (p : ℂ) ^ (-s))) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  exact euler_factor_ne_of_re_pos_z4x9c χ (Nat.prime_of_mem_primeFactors hp) hs

private lemma lfunction_changeLevel_eq_zero_z4x9c {r q : ℕ} [NeZero r] [NeZero q]
    (hd : r ∣ q) (χ : DirichletCharacter ℂ r) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction (DirichletCharacter.changeLevel hd χ) s = 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  have hs : s ≠ 1 := by intro h; simp [h] at hs1
  rw [DirichletCharacter.LFunction_changeLevel hd χ (Or.inr hs),
    mul_eq_zero, or_iff_left (euler_product_ne_of_re_pos_z4x9c χ q hs0)]

private lemma lfunction_primitiveCharacter_eq_zero_z4x9c {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    [NeZero χ.conductor] {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    DirichletCharacter.LFunction χ s = 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter s = 0 := by
  have h : DirichletCharacter.LFunction
      (DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter) s = 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter s = 0 :=
    lfunction_changeLevel_eq_zero_z4x9c (χ := χ.primitiveCharacter) χ.conductor_dvd_level hs0 hs1
  rwa [DirichletCharacter.changeLevel_primitiveCharacter] at h

theorem real_zero_primitiveCharacter_eq_zero (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ ρ = 0 ↔
      DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 := by
  exact lfunction_primitiveCharacter_eq_zero_z4x9c χ h0 h1

/-- LEAF: Reduction to the primitive character, the multiplicity identity.
On the open critical strip the analytic order of vanishing of the
`L`-function of a Dirichlet character at a zero equals the analytic order of
vanishing of the `L`-function of its primitive inducing character at the
same point. -/
theorem real_zero_mult_offcenter_eq_primitive (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) [NeZero χ.conductor] {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1)
    (hz : DirichletCharacter.LFunction χ ρ = 0) :
    ZeroCount1623.mult χ ρ =
      ZeroCount1623.mult χ.primitiveCharacter ρ := by
  exact _root_.LeanLab.HelfgottMajor.SplitGaussian123.mult_eq_primitiveCharacter q χ h0 h1 hz

/-- LEAF: Reflection symmetry on the real axis, the vanishing step. For a
primitive character and a real point of the open critical strip, the
`L`-function vanishes at the reflected point one minus the point exactly
when it vanishes at the point itself, by the functional equation and
conjugation symmetry. -/

private lemma gammaFactor_ne_zero_of_re_pos_z4x9c {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Complex.Gammaℝ_ne_zero_of_re_pos (by
      rw [Complex.add_re, Complex.one_re]
      linarith)

private lemma completed_eq_L_mul_gf_z4x9c {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : s ≠ 0 ∨ q ≠ 1) (hΓ : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DirichletCharacter.completedLFunction χ s =
      DirichletCharacter.LFunction χ s * DirichletCharacter.gammaFactor χ s := by
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s h, div_mul_cancel₀ _ hΓ]

private lemma ne_one_of_primitive_z4x9c {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hq : q ≠ 1) : χ ≠ 1 := by
  intro h
  apply hq
  rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hχ
  exact hχ.symm

private lemma rootNumber_ne_zero_z4x9c {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : DirichletCharacter.rootNumber χ ≠ 0 := by
  rcases eq_or_ne q 1 with rfl | hN
  · rw [DirichletCharacter.rootNumber_modOne]; exact one_ne_zero
  have hne := ne_one_of_primitive_z4x9c hχ hN
  intro hRoot
  have h := hχ.completedLFunction_one_sub (-1 : ℂ)
  rw [hRoot, mul_zero, zero_mul] at h
  have h2 : DirichletCharacter.completedLFunction χ (2 : ℂ) = 0 := by
    convert h using 2; ring
  have hΓ := gammaFactor_ne_zero_of_re_pos_z4x9c χ (s := 2) (by norm_num)
  rw [completed_eq_L_mul_gf_z4x9c χ (Or.inr hN) hΓ] at h2
  exact mul_ne_zero (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne)
    (by norm_num)) hΓ h2

private lemma isPrimitive_inv_z4x9c {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : (χ⁻¹).IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def] at hχ ⊢
  rwa [DirichletCharacter.conductor_inv]

private lemma LFunction_eq_zero_iff_inv_one_sub_z4x9c {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ ρ = 0 ↔
      DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hρne0 : ρ ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have h1ρre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1ρne0 : 1 - ρ ≠ 0 := by intro h; rw [h] at h1ρre; simp at h1ρre
  have hΓ0 := gammaFactor_ne_zero_of_re_pos_z4x9c χ h0
  have hΓ1 := gammaFactor_ne_zero_of_re_pos_z4x9c χ⁻¹ h1ρre
  have hCne : (q : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ ≠ 0 :=
    mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) (rootNumber_ne_zero_z4x9c hχ)
  have hfe := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel] at hfe
  have hfe' : DirichletCharacter.completedLFunction χ ρ =
      ((q : ℂ) ^ ((1 - ρ) - 1 / 2) * DirichletCharacter.rootNumber χ) *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) := by
    simpa [mul_assoc] using hfe
  constructor
  · intro hz
    have hc0 : DirichletCharacter.completedLFunction χ ρ = 0 := by
      rw [completed_eq_L_mul_gf_z4x9c χ (Or.inl hρne0) hΓ0, hz, zero_mul]
    rw [hfe'] at hc0
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 :=
      (mul_eq_zero.mp hc0).resolve_left hCne
    rw [completed_eq_L_mul_gf_z4x9c χ⁻¹ (Or.inl h1ρne0) hΓ1] at hc1
    exact (mul_eq_zero.mp hc1).resolve_right hΓ1
  · intro hz
    have hχinv := isPrimitive_inv_z4x9c hχ
    have hc1 : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) = 0 := by
      rw [completed_eq_L_mul_gf_z4x9c χ⁻¹ (Or.inl h1ρne0) hΓ1, hz, zero_mul]
    have hfei := hχinv.completedLFunction_one_sub ρ
    have hC'ne : (q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹ ≠ 0 :=
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) (rootNumber_ne_zero_z4x9c hχinv)
    have hfei' : DirichletCharacter.completedLFunction χ⁻¹ (1 - ρ) =
        ((q : ℂ) ^ (ρ - 1 / 2) * DirichletCharacter.rootNumber χ⁻¹) *
          DirichletCharacter.completedLFunction χ ρ := by
      simpa [mul_assoc] using hfei
    rw [hfei'] at hc1
    have hc0 : DirichletCharacter.completedLFunction χ ρ = 0 :=
      (mul_eq_zero.mp hc1).resolve_left hC'ne
    rw [completed_eq_L_mul_gf_z4x9c χ (Or.inl hρne0) hΓ0] at hc0
    exact (mul_eq_zero.mp hc0).resolve_right hΓ0

private lemma LFunction_inv_eq_conj_z4x9c {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    DirichletCharacter.LFunction χ⁻¹ s =
      starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ s)) := by
  have hχi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hf : Differentiable ℂ (DirichletCharacter.LFunction χ⁻¹) :=
    DirichletCharacter.differentiable_LFunction hχi
  have hg : Differentiable ℂ
      (fun s => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ s))) := by
    intro z
    have h := (DirichletCharacter.differentiable_LFunction hχ (starRingEnd ℂ z)).conj_conj
    simp only [Complex.conj_conj] at h
    exact h
  have hc : ∀ a : ZMod q, starRingEnd ℂ (χ a) = χ⁻¹ a := fun a => by
    rw [starRingEnd_apply]; exact MulChar.star_apply' χ a
  have key : ∀ z : ℂ, 1 < z.re →
      DirichletCharacter.LFunction χ⁻¹ z =
        starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) := by
    intro z hz
    have hz' : 1 < (starRingEnd ℂ z).re := by simpa using hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ⁻¹ hz,
      DirichletCharacter.LFunction_eq_LSeries χ hz', LSeries, LSeries,
      Complex.conj_tsum]
    congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hc]
    congr 1
    have harg : (n : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
    rw [← Complex.conj_cpow _ _ harg, Complex.conj_natCast]
  have hfa : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ⁻¹) Set.univ :=
    fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ
      (fun s => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ s))) Set.univ :=
    fun z _ => hg.analyticAt z
  have hev : DirichletCharacter.LFunction χ⁻¹ =ᶠ[nhds 2]
      (fun s => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ s))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  exact congrFun (hfa.eq_of_eventuallyEq hga hev) s

theorem real_zero_offcenter_reflect_primitive_eq_zero (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im = 0) :
    DirichletCharacter.LFunction ψ (1 - ρ) = 0 ↔
      DirichletCharacter.LFunction ψ ρ = 0 := by
  have hconj : (DirichletCharacter.LFunction ψ⁻¹ (1 - ρ) = 0) ↔
      (DirichletCharacter.LFunction ψ (1 - ρ) = 0) := by
    rcases eq_or_ne r 1 with hr | hr
    · subst hr
      have hψ1 : ψ = 1 := Subsingleton.elim ψ 1
      simp [hψ1]
    · have hne := ne_one_of_primitive_z4x9c hψ hr
      have hc : starRingEnd ℂ (1 - ρ) = 1 - ρ := by
        apply Complex.ext
        · simp
        · simp [him]
      rw [LFunction_inv_eq_conj_z4x9c ψ hne (1 - ρ), hc]
      exact map_eq_zero (starRingEnd ℂ)
  rw [LFunction_eq_zero_iff_inv_one_sub_z4x9c hψ h0 h1, hconj]

/-- LEAF: Reflection symmetry on the real axis, the multiplicity identity.
For a primitive character and a real point of the open critical strip, the
multiplicity at the reflected point one minus the point equals the
multiplicity at the point itself. -/

private lemma gammaFactor_differentiableAt_of_ne_z4x9c {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (h : DirichletCharacter.gammaFactor χ s ≠ 0) :
    DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) s := by
  rcases χ.even_or_odd with he | ho
  · have e : DirichletCharacter.gammaFactor χ = fun s => ((Complex.Gammaℝ s)⁻¹)⁻¹ := by
      funext s; rw [he.gammaFactor_def, inv_inv]
    rw [he.gammaFactor_def] at h
    rw [e]
    exact (Complex.differentiable_Gammaℝ_inv s).inv (inv_ne_zero h)
  · have e : DirichletCharacter.gammaFactor χ = fun s => ((Complex.Gammaℝ (s + 1))⁻¹)⁻¹ := by
      funext s; rw [ho.gammaFactor_def, inv_inv]
    rw [ho.gammaFactor_def] at h
    rw [e]
    have hd : DifferentiableAt ℂ (fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹) s :=
      DifferentiableAt.comp (g := fun s : ℂ => (Complex.Gammaℝ s)⁻¹) s
        (Complex.differentiable_Gammaℝ_inv _) (differentiableAt_id.add_const 1)
    exact hd.inv (inv_ne_zero h)

private lemma analyticOrderAt_L_inv_one_sub_z4x9c {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let A : ℂ → ℂ := fun s => (q : ℂ) ^ (1 / 2 - s) * DirichletCharacter.rootNumber χ
  let B : ℂ → ℂ := fun s => DirichletCharacter.gammaFactor χ⁻¹ (1 - s)
  let D : ℂ → ℂ := fun s => DirichletCharacter.gammaFactor χ s
  let F : ℂ → ℂ := fun s => A s * B s / D s
  let C : ℂ → ℂ := fun s => DirichletCharacter.LFunction χ⁻¹ (1 - s)
  let U : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hUopen : IsOpen U := by
    have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    exact h1.inter h2
  have hFdiff : DifferentiableOn ℂ F U := by
    intro s hs
    have hs0 : 0 < s.re := hs.1
    have hs1 : s.re < 1 := hs.2
    have h1sre : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hAd : DifferentiableAt ℂ A s := by
      have hlin : DifferentiableAt ℂ (fun s : ℂ => (1 / 2 : ℂ) - s) s :=
        (differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id
      exact (hlin.const_cpow (c := (q : ℂ)) (Or.inl hq0)).mul_const _
    have hBd : DifferentiableAt ℂ B s := by
      have hlin : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) - s) s :=
        (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
      exact (gammaFactor_differentiableAt_of_ne_z4x9c χ⁻¹
        (gammaFactor_ne_zero_of_re_pos_z4x9c χ⁻¹ h1sre)).comp s hlin
    have hDd : DifferentiableAt ℂ D s :=
      gammaFactor_differentiableAt_of_ne_z4x9c χ
        (gammaFactor_ne_zero_of_re_pos_z4x9c χ hs0)
    have hDne : D s ≠ 0 := gammaFactor_ne_zero_of_re_pos_z4x9c χ hs0
    exact ((hAd.mul hBd).div hDd hDne).differentiableWithinAt
  have hFan : AnalyticAt ℂ F ρ :=
    DifferentiableOn.analyticAt hFdiff (hUopen.mem_nhds ⟨h0, h1⟩)
  have hCdiff : DifferentiableOn ℂ C U := by
    intro s hs
    have hs1 : s.re < 1 := hs.2
    have h1s : 1 - s ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith [hs.1]
    have hlin : DifferentiableAt ℂ (fun s : ℂ => (1 : ℂ) - s) s :=
      (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
    exact ((DirichletCharacter.differentiableAt_LFunction χ⁻¹ (1 - s)
      (Or.inl h1s)).comp s hlin).differentiableWithinAt
  have hCan : AnalyticAt ℂ C ρ :=
    DifferentiableOn.analyticAt hCdiff (hUopen.mem_nhds ⟨h0, h1⟩)
  have hev : DirichletCharacter.LFunction χ =ᶠ[nhds ρ] F * C := by
    filter_upwards [hUopen.mem_nhds ⟨h0, h1⟩] with s hs
    have hs0 : 0 < s.re := hs.1
    have hs1 : s.re < 1 := hs.2
    have hsne : s ≠ 0 := by intro h; rw [h] at hs0; simp at hs0
    have h1sre : 0 < (1 - s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have h1sne0 : 1 - s ≠ 0 := by intro h; rw [h] at h1sre; simp at h1sre
    have hΓs := gammaFactor_ne_zero_of_re_pos_z4x9c χ hs0
    have hΓ1 := gammaFactor_ne_zero_of_re_pos_z4x9c χ⁻¹ h1sre
    have hfe := hχ.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at hfe
    rw [show (1 - s) - 1 / 2 = 1 / 2 - s by ring] at hfe
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hsne), hfe,
      completed_eq_L_mul_gf_z4x9c χ⁻¹ (Or.inl h1sne0) hΓ1]
    simp only [F, A, B, C, D, Pi.mul_apply]
    field_simp [hΓs]
  have hFne : F ρ ≠ 0 := by
    have hqpow : (q : ℂ) ^ (1 / 2 - ρ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
    have hroot := rootNumber_ne_zero_z4x9c hχ
    have h1ρre : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hΓ1 := gammaFactor_ne_zero_of_re_pos_z4x9c χ⁻¹ h1ρre
    have hΓ0 := gammaFactor_ne_zero_of_re_pos_z4x9c χ h0
    simp only [F, A, B, D]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hqpow hroot) hΓ1) hΓ0
  have hordF : analyticOrderAt F ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hFne)
  have hgan : AnalyticAt ℂ (fun s : ℂ => 1 - s) ρ := by
    apply DifferentiableOn.analyticAt (s := Set.univ)
    · intro s _
      exact ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).differentiableWithinAt
    · exact Filter.univ_mem
  have hgd : HasDerivAt (fun s : ℂ => 1 - s) (-1) ρ :=
    (hasDerivAt_id ρ).const_sub (1 : ℂ)
  have hg' : deriv (fun s : ℂ => 1 - s) ρ ≠ 0 := by
    rw [hgd.deriv]; norm_num
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero
    (f := DirichletCharacter.LFunction χ⁻¹) (g := fun s : ℂ => 1 - s) hgan hg'
  calc
    analyticOrderAt (DirichletCharacter.LFunction χ) ρ =
        analyticOrderAt (F * C) ρ := analyticOrderAt_congr hev
    _ = analyticOrderAt F ρ + analyticOrderAt C ρ := analyticOrderAt_mul hFan hCan
    _ = analyticOrderAt C ρ := by rw [hordF, zero_add]
    _ = analyticOrderAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
          simpa [C, Function.comp_def] using hcomp

private lemma analyticOrderNatAt_inv_one_sub_z4x9c {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction χ⁻¹) (1 - ρ) := by
  simp [analyticOrderNatAt, analyticOrderAt_L_inv_one_sub_z4x9c hχ h0 h1]

private lemma iterate_deriv_conj_conj_z4x9c (f : ℂ → ℂ) (k : ℕ) :
    deriv^[k] (fun w => starRingEnd ℂ (f (starRingEnd ℂ w)))
      = fun z => starRingEnd ℂ ((deriv^[k] f) (starRingEnd ℂ z)) := by
  have hT : ∀ g : ℂ → ℂ,
      deriv (fun z => starRingEnd ℂ (g (starRingEnd ℂ z)))
        = fun z => starRingEnd ℂ (deriv g (starRingEnd ℂ z)) := by
    intro g
    simpa [Function.comp_def] using (deriv_conj_conj (𝕜 := ℂ) (f := g))
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ih, hT (deriv^[k] f)]
      funext z
      rw [Function.iterate_succ_apply']

private lemma iteratedDeriv_conj_conj_z4x9c (f : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) z
      = starRingEnd ℂ (iteratedDeriv k f (starRingEnd ℂ z)) := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
  simpa using congrFun (iterate_deriv_conj_conj_z4x9c f k) z

private lemma analyticOrderAt_conj_conj_z4x9c {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f (starRingEnd ℂ z))
    (hg : AnalyticAt ℂ (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) z) :
    analyticOrderAt (fun w => starRingEnd ℂ (f (starRingEnd ℂ w))) z =
      analyticOrderAt f (starRingEnd ℂ z) := by
  refine ENat.eq_of_forall_natCast_le_iff fun n => ?_
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hg,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf]
  constructor
  · intro h i hi
    have hh := h i hi
    rw [iteratedDeriv_conj_conj_z4x9c f i z] at hh
    exact (map_eq_zero (starRingEnd ℂ)).mp hh
  · intro h i hi
    rw [iteratedDeriv_conj_conj_z4x9c f i z, h i hi, map_zero]

theorem real_zero_mult_offcenter_reflect_primitive (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) {ρ : ℂ}
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (him : ρ.im = 0) :
    ZeroCount1623.mult ψ (1 - ρ) = ZeroCount1623.mult ψ ρ := by
  change analyticOrderNatAt (DirichletCharacter.LFunction ψ) (1 - ρ) =
    analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ
  have h1ρ0 : 0 < (1 - ρ).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have h1ρ1 : (1 - ρ).re < 1 := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hA := analyticOrderNatAt_inv_one_sub_z4x9c hψ (ρ := ρ) h0 h1
  have hB := analyticOrderNatAt_inv_one_sub_z4x9c hψ (ρ := 1 - ρ) h1ρ0 h1ρ1
  rw [show 1 - (1 - ρ) = ρ by ring] at hB
  have hC : analyticOrderNatAt (DirichletCharacter.LFunction ψ⁻¹) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ := by
    rcases eq_or_ne r 1 with hr | hr
    · subst hr
      have hψ1 : ψ = 1 := Subsingleton.elim ψ 1
      simp [hψ1]
    · have hne := ne_one_of_primitive_z4x9c hψ hr
      have hconjρ : starRingEnd ℂ ρ = ρ := by
        apply Complex.ext
        · simp
        · simp [him]
      have hρne1 : ρ ≠ 1 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hLψ : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ := by
        apply DifferentiableOn.analyticAt (s := {1}ᶜ)
        · intro z hz
          exact (DirichletCharacter.differentiableAt_LFunction ψ z (Or.inl hz)).differentiableWithinAt
        · exact isOpen_compl_singleton.mem_nhds hρne1
      have hLψinv : AnalyticAt ℂ (DirichletCharacter.LFunction ψ⁻¹) ρ := by
        apply DifferentiableOn.analyticAt (s := {1}ᶜ)
        · intro z hz
          exact (DirichletCharacter.differentiableAt_LFunction ψ⁻¹ z (Or.inl hz)).differentiableWithinAt
        · exact isOpen_compl_singleton.mem_nhds hρne1
      have hg_eq : (fun s => starRingEnd ℂ (DirichletCharacter.LFunction ψ (starRingEnd ℂ s)))
          = DirichletCharacter.LFunction ψ⁻¹ :=
        funext fun s => (LFunction_inv_eq_conj_z4x9c ψ hne s).symm
      have hord := analyticOrderAt_conj_conj_z4x9c
        (f := DirichletCharacter.LFunction ψ) (z := ρ)
        (by rw [hconjρ]; exact hLψ)
        (by rw [hg_eq]; exact hLψinv)
      rw [hconjρ, hg_eq] at hord
      simp only [analyticOrderNatAt]
      exact congrArg ENat.toNat hord
  exact hB.trans hC

/-- LEAF: Nonvanishing of the derivative in the right half of the strip.
For a primitive character, a real strip zero with real part strictly
greater than one half is not a critical point of the `L`-function, so the
derivative of the `L`-function does not vanish at that zero. -/
theorem real_zero_deriv_ne_zero_right_half_of_isPrimitive (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) (hψ : ψ.IsPrimitive) {ρ : ℂ}
    (hright : (1 / 2 : ℝ) < ρ.re) (h1 : ρ.re < 1) (him : ρ.im = 0)
    (hz : DirichletCharacter.LFunction ψ ρ = 0) :
    deriv (DirichletCharacter.LFunction ψ) ρ ≠ 0 := by
  sorry

/-- A zero of an `L`-function of a Dirichlet character at which the
derivative does not vanish has analytic multiplicity at most one. Proved
from analyticity off the point one. -/
private lemma real_zero_mult_le_one_of_deriv_ne_zero (r : ℕ) [NeZero r]
    (ψ : DirichletCharacter ℂ r) {ρ : ℂ} (h1 : ρ.re < 1)
    (hL : DirichletCharacter.LFunction ψ ρ = 0)
    (hd : deriv (DirichletCharacter.LFunction ψ) ρ ≠ 0) :
    ZeroCount1623.mult ψ ρ ≤ 1 := by
  have hne1 : ρ ≠ 1 := by
    intro h
    rw [h] at h1
    norm_num at h1
  have hdiff : DifferentiableOn ℂ (DirichletCharacter.LFunction ψ) {s : ℂ | s ≠ 1} :=
    fun s hs =>
      (DirichletCharacter.differentiableAt_LFunction ψ s (Or.inl hs)).differentiableWithinAt
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_ne
  have han : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) ρ :=
    hdiff.analyticAt (hopen.mem_nhds hne1)
  have hord := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hL hd
  simp [ZeroCount1623.mult, analyticOrderNatAt, hord]

/-- Assembly: the exact target statement follows from the five leaves by
reducing to the primitive character, splitting the off-central real point
between the right and left halves of the strip, handling the right half
with the nonvanishing derivative leaf and reflecting the left half onto
the right half by the two symmetry leaves. -/
theorem real_zero_mult_le_one_offcenter_split (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hρ : ρ ∈ (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).toFinset)
    (him : ρ.im = 0) (hne : ρ ≠ (1 / 2 : ℂ)) :
    ZeroCount1623.mult χ ρ ≤ 1 := by
  classical
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hmem : ρ ∈ ZeroCount1623.stripZeros χ (2 * π * exp 1 * exp 1 * exp 1 / q) :=
    (ZeroCount1623.stripZeros_finite χ (2 * π * exp 1 * exp 1 * exp 1 / q)).mem_toFinset.mp hρ
  obtain ⟨hLχ, hre0, hre1, _⟩ := hmem
  have hLψ : DirichletCharacter.LFunction χ.primitiveCharacter ρ = 0 :=
    (real_zero_primitiveCharacter_eq_zero q χ hre0 hre1).mp hLχ
  have hmult : ZeroCount1623.mult χ ρ = ZeroCount1623.mult χ.primitiveCharacter ρ :=
    real_zero_mult_offcenter_eq_primitive q χ hre0 hre1 hLχ
  have hψ : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hre_ne : ρ.re ≠ (1 / 2 : ℝ) := by
    intro h
    apply hne
    apply Complex.ext
    · simpa using h
    · simpa using him
  by_cases hright : (1 / 2 : ℝ) < ρ.re
  · have hd := real_zero_deriv_ne_zero_right_half_of_isPrimitive
      χ.conductor χ.primitiveCharacter hψ hright hre1 him hLψ
    have hle := real_zero_mult_le_one_of_deriv_ne_zero χ.conductor
      χ.primitiveCharacter hre1 hLψ hd
    omega
  · have hlt : ρ.re < (1 / 2 : ℝ) :=
      lt_of_le_of_ne (le_of_not_gt hright) hre_ne
    have hre'_0 : 0 < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hre'_1 : (1 - ρ).re < 1 := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have him' : (1 - ρ).im = 0 := by
      simp only [Complex.sub_im, Complex.one_im, zero_sub, him, neg_zero]
    have hLψ' : DirichletCharacter.LFunction χ.primitiveCharacter (1 - ρ) = 0 :=
      (real_zero_offcenter_reflect_primitive_eq_zero χ.conductor
        χ.primitiveCharacter hψ hre0 hre1 him).mpr hLψ
    have hright' : (1 / 2 : ℝ) < (1 - ρ).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have hd' := real_zero_deriv_ne_zero_right_half_of_isPrimitive
      χ.conductor χ.primitiveCharacter hψ hright' hre'_1 him' hLψ'
    have hle' := real_zero_mult_le_one_of_deriv_ne_zero χ.conductor
      χ.primitiveCharacter hre'_1 hLψ' hd'
    have hrel := real_zero_mult_offcenter_reflect_primitive χ.conductor
      χ.primitiveCharacter hψ hre0 hre1 him
    have hleψ : ZeroCount1623.mult χ.primitiveCharacter ρ ≤ 1 := by
      rw [← hrel]
      exact hle'
    omega

end LeanLab.HelfgottMajor.DecompF10073
