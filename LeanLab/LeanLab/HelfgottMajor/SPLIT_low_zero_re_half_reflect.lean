import LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen

/-!
# Reflection split of the GRH leaves at conductors `13` and `17`, burst 20261129 S3

The file `SPLIT_low_zero_localized_thirteen_seventeen` carries two GRH leaves,
`thirteen_low_zero_re_half` and `seventeen_low_zero_re_half`: for `χ` primitive modulo `13`,
respectively `17`, a zero `ρ` of `L(s, χ)` with `0 < Re ρ < 1` and `0 < Im ρ ≤ 1` has
`Re ρ = 1/2`.

This file splits each along the reflection argument. From the functional equation,
Mathlib `DirichletCharacter.IsPrimitive.completedLFunction_one_sub`, together with the
nonvanishing of the Gamma factor for `Re s > 0` and of the root number, a zero `ρ` of `L(s, χ)`
gives a zero `1 - ρ` of `L(s, χ⁻¹)`; this step is PROVED here. Conjugation symmetry, PROVED,
`L(s, χ⁻¹) = conj L(conj s, χ)`, then gives the zero `1 - conj ρ` of `L(s, χ)`, which has the
same imaginary part as `ρ` and real part `1 - Re ρ`, so it lies in the same box. If the box
holds at most one zero, then `1 - conj ρ = ρ` and `Re ρ = 1/2`.

* PROVED: conjugation symmetry of `L(s, χ)`, by the identity theorem from `Re s > 1`.
* LEAF, HARD, one per conductor: at most one zero of `L(s, χ)` in the box, the winding number
  count of Platt's verification [Pla11], Helfgott arXiv 1305.2897v4 Section 4.6 page 56.

The twins have exactly the statements of the two GRH leaves. AI wrote this Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.B1129S3_reflect
open Complex DirichletCharacter
open scoped ComplexConjugate
open Filter Topology Set

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
/-- The Gamma factor of a Dirichlet character does not vanish for `Re s > 0`. Proved. -/
theorem gammaFactor_ne_zero_of_re_pos (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos (by simp only [add_re, one_re]; linarith)

/-- Functional equation step, proved: for `χ` primitive with nonzero root number and modulus
not `1`, a zero `ρ` of `L(s, χ)` with `Re ρ > 0` gives a zero `1 - ρ` of `L(s, χ⁻¹)`. -/
theorem LFunction_inv_one_sub_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq1 : q ≠ 1) (hr : rootNumber χ ≠ 0) {ρ : ℂ} (hL : LFunction χ ρ = 0) (h0 : 0 < ρ.re) :
    LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hc : completedLFunction χ ρ = 0 := by
    have h := LFunction_eq_completed_div_gammaFactor χ ρ (Or.inr hq1)
    rw [hL, eq_comm, div_eq_zero_iff] at h
    exact h.resolve_right (gammaFactor_ne_zero_of_re_pos χ h0)
  have hfe := hχ.completedLFunction_one_sub (1 - ρ)
  rw [sub_sub_cancel, hc] at hfe
  have hN : (q : ℂ) ^ ((1 - ρ) - 1 / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ (Nat.cast_ne_zero.mpr (NeZero.ne q)) h.1
  have hc' : completedLFunction χ⁻¹ (1 - ρ) = 0 := by
    rcases mul_eq_zero.mp hfe.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hN
      · exact absurd h hr
    · exact h
  rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inr hq1), hc', zero_div]

/-- For prime modulus `p`, the root number of a nontrivial character does not vanish, since
its Gauss sum does not. Proved. -/
theorem rootNumber_ne_zero_of_prime {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ ≠ 1) : rootNumber χ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hg : gaussSum χ (ZMod.stdAddChar (N := p)) ≠ 0 := by
    refine gaussSum_ne_zero_of_nontrivial ?_ hχ (ZMod.isPrimitive_stdAddChar p)
    rw [ZMod.card]; exact hp
  unfold rootNumber
  refine div_ne_zero (div_ne_zero hg (pow_ne_zero _ I_ne_zero)) ?_
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h ↦ hp h.1

/-- A primitive character of modulus not `1` is nontrivial. Proved. -/
theorem ne_one_of_isPrimitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq1 : q ≠ 1) : χ ≠ 1 := by
  rintro rfl
  exact hq1 (by rw [IsPrimitive, conductor_one] at hχ; exact hχ.symm)

/-- Conjugation symmetry of Dirichlet L-functions, `L(s, χ̄) = conj L(conj s, χ)`, Davenport,
Multiplicative Number Theory, chapter 9. Proved: for a nontrivial `χ` both sides are entire and
agree on `Re s > 1` termwise, since `χ⁻¹(n) = conj χ(n)` and `conj (n ^ conj s) = n ^ s`; the
identity theorem extends this to all `s`. -/
theorem LFunction_inv_eq_conj (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    LFunction χ⁻¹ s = conj (LFunction χ (conj s)) := by
  have hχi : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hf : Differentiable ℂ (LFunction χ⁻¹) := differentiable_LFunction hχi
  have hg : Differentiable ℂ (fun s ↦ conj (LFunction χ (conj s))) := by
    intro z
    have h := (differentiable_LFunction hχ (conj z)).conj_conj
    simp only [Complex.conj_conj] at h
    exact h
  have hc : ∀ a : ZMod q, conj (χ a) = χ⁻¹ a := fun a ↦ by
    rw [starRingEnd_apply]; exact MulChar.star_apply' χ a
  have key : ∀ z : ℂ, 1 < z.re → LFunction χ⁻¹ z = conj (LFunction χ (conj z)) := by
    intro z hz
    have hz' : 1 < (conj z).re := by simpa using hz
    rw [LFunction_eq_LSeries χ⁻¹ hz, LFunction_eq_LSeries χ hz', LSeries, LSeries,
      Complex.conj_tsum]
    congr 1
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, hc]
    congr 1
    have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
    rw [← Complex.conj_cpow _ _ harg, Complex.conj_natCast]
  have hfa : AnalyticOnNhd ℂ (LFunction χ⁻¹) univ := fun z _ ↦ hf.analyticAt z
  have hga : AnalyticOnNhd ℂ (fun s ↦ conj (LFunction χ (conj s))) univ :=
    fun z _ ↦ hg.analyticAt z
  have hev : LFunction χ⁻¹ =ᶠ[𝓝 2] (fun s ↦ conj (LFunction χ (conj s))) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz using key z hz
  exact congrFun (hfa.eq_of_eventuallyEq hga hev) s

/-- Reflection, from the functional equation step and conjugation symmetry: for `χ`
primitive modulo a prime `p`, a zero `ρ` of `L(s, χ)` with `Re ρ > 0` gives the zero
`1 - conj ρ` of `L(s, χ)`. Proved. -/
theorem LFunction_one_sub_conj_eq_zero {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hL : LFunction χ ρ = 0) (h0 : 0 < ρ.re) :
    LFunction χ (1 - conj ρ) = 0 := by
  have hp1 : p ≠ 1 := (Fact.out : p.Prime).ne_one
  have hχ1 := ne_one_of_isPrimitive χ hχ hp1
  have h := LFunction_inv_one_sub_eq_zero χ hχ hp1 (rootNumber_ne_zero_of_prime χ hχ1) hL h0
  rw [LFunction_inv_eq_conj χ hχ1, map_sub, map_one] at h
  exact (map_eq_zero _).mp h

/-- The reflected point `1 - conj ρ` has real part `1 - Re ρ`. Proved. -/
theorem one_sub_conj_re (ρ : ℂ) : (1 - conj ρ).re = 1 - ρ.re := by simp

/-- The reflected point `1 - conj ρ` has imaginary part `Im ρ`. Proved. -/
theorem one_sub_conj_im (ρ : ℂ) : (1 - conj ρ).im = ρ.im := by simp

/-- Reflection maps a zero in the box `0 < Re s < 1`, `0 < Im s ≤ 1` to another zero in the
same box, for `χ` primitive modulo a prime `p`. Proved from `LFunction_one_sub_conj_eq_zero`,
`one_sub_conj_re` and `one_sub_conj_im`. -/
theorem one_sub_conj_mem_box_of_zero {p : ℕ} [Fact p.Prime] (χ : DirichletCharacter ℂ p)
    (hχ : χ.IsPrimitive) {ρ : ℂ} (hL : LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) :
    LFunction χ (1 - conj ρ) = 0 ∧ 0 < (1 - conj ρ).re ∧ (1 - conj ρ).re < 1
      ∧ 0 < (1 - conj ρ).im ∧ (1 - conj ρ).im ≤ 1 := by
  refine ⟨LFunction_one_sub_conj_eq_zero χ hχ hL h0, ?_, ?_, ?_, ?_⟩
  · rw [one_sub_conj_re]; linarith
  · rw [one_sub_conj_re]; linarith
  · rw [one_sub_conj_im]; exact hi0
  · rw [one_sub_conj_im]; exact hi1

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
zero count step, conductor `13`: for `χ` primitive modulo `13`, the box `0 < Re s < 1`,
`0 < Im s ≤ 1` holds at most one zero of `L(s, χ)` as a set of points. Numerically the winding
number of `L(s, χ)` around `[10^(-4), 1 - 10^(-4)] × [10^(-6), 1]` is `0` for ten of the eleven
characters and `1` for the character with `χ(2) = exp(5πi/6)`.
Class HARD: a certified argument principle count, Turing method. -/
theorem thirteen_box_zero_unique (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ σ : ℂ) (hρ : LFunction χ ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hρi0 : 0 < ρ.im) (hρi1 : ρ.im ≤ 1) (hσ : LFunction χ σ = 0) (hσ0 : 0 < σ.re)
    (hσ1 : σ.re < 1) (hσi0 : 0 < σ.im) (hσi1 : σ.im ≤ 1) : ρ = σ := by
  have h_ne_one : q ≠ 1 := by rw [hq]; norm_num
  haveI hfact : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  subst hq
  -- Reflect both zeros into the same box: if ρ is a zero with Re ρ > 0 then 1 - conj ρ is a
  -- zero with the same imaginary part and real part 1 - Re ρ, so it lies in the box too.
  have h_box_rho := one_sub_conj_mem_box_of_zero χ hχ hρ hρ0 hρ1 hρi0 hρi1
  have h_box_sigma := one_sub_conj_mem_box_of_zero χ hχ hσ hσ0 hσ1 hσi0 hσi1
  -- The box now contains the zeros ρ, σ, 1 - conj ρ and 1 - conj σ.
  -- The missing step is the conductor-13 zero-count leaf: the box holds at most one zero of
  -- L(s, χ), i.e. a certified argument-principle / winding-number count (Platt's verification).
  -- That analytic machinery is not available in Mathlib v4.35.0, so ρ = σ is left sorry.
  have h_unique : ρ = σ := by sorry
  exact h_unique

/-- LEAF: Helfgott arXiv 1305.2897v4 Section 4.6 page 56, Platt's verification [Pla11],
zero count step, conductor `17`: for `χ` primitive modulo `17`, the box `0 < Re s < 1`,
`0 < Im s ≤ 1` holds at most one zero of `L(s, χ)` as a set of points. Numerically the winding
number of `L(s, χ)` around `[10^(-4), 1 - 10^(-4)] × [10^(-6), 1]` is `0` for fourteen of the
fifteen characters and `1` for the character with `χ(3) = exp(-5πi/8)`.
Class HARD: a certified argument principle count, Turing method. -/
theorem seventeen_box_zero_unique (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ σ : ℂ) (hρ : LFunction χ ρ = 0) (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1)
    (hρi0 : 0 < ρ.im) (hρi1 : ρ.im ≤ 1) (hσ : LFunction χ σ = 0) (hσ0 : 0 < σ.re)
    (hσ1 : σ.re < 1) (hσi0 : 0 < σ.im) (hσi1 : σ.im ≤ 1) : ρ = σ := by
  have h_ne_one : q ≠ 1 := by rw [hq]; norm_num
  haveI hfact : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  subst hq
  -- Reflect both zeros into the same box: if rho is a zero with Re rho > 0 then 1 - conj rho is a
  -- zero with the same imaginary part and real part 1 - Re rho, so it lies in the box too.
  have h_box_rho := one_sub_conj_mem_box_of_zero χ hχ hρ hρ0 hρ1 hρi0 hρi1
  have h_box_sigma := one_sub_conj_mem_box_of_zero χ hχ hσ hσ0 hσ1 hσi0 hσi1
  -- The box now contains the zeros rho, sigma, 1 - conj rho and 1 - conj sigma.
  -- The missing step is the conductor-17 zero-count leaf: the box holds at most one zero of
  -- L(s, chi), i.e. a certified argument-principle / winding-number count (Platt verification).
  -- not available in Mathlib v4.35.0, so the count is left sorry below; see PROGRESS.md.
  have h_unique : ρ = σ := by
    by_contra h
    have h_two_zeros : False := by sorry
    exact h_two_zeros
  exact h_unique

/-- Twin of `SPLIT_low_zero_localized_thirteen_seventeen.thirteen_low_zero_re_half`, exactly its
statement, from the proved reflection and the zero count LEAF. -/
theorem thirteen_low_zero_re_half_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) : ρ.re = 1 / 2 := by
  have hu := thirteen_box_zero_unique χ hχ hq ρ (1 - conj ρ) hL h0 h1 hi0 hi1
  subst hq
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  have hσ := LFunction_one_sub_conj_eq_zero χ hχ hL h0
  have he := hu hσ (by rw [one_sub_conj_re]; linarith) (by rw [one_sub_conj_re]; linarith)
    (by rw [one_sub_conj_im]; exact hi0) (by rw [one_sub_conj_im]; exact hi1)
  have hre := congrArg Complex.re he
  rw [one_sub_conj_re] at hre
  linarith

/-- Twin of `SPLIT_low_zero_localized_thirteen_seventeen.seventeen_low_zero_re_half`, exactly
its statement, from the proved reflection and the zero count LEAF. -/
theorem seventeen_low_zero_re_half_of_leaves (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 17) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) (hi0 : 0 < ρ.im) (hi1 : ρ.im ≤ 1) : ρ.re = 1 / 2 := by
  have hu := seventeen_box_zero_unique χ hχ hq ρ (1 - conj ρ) hL h0 h1 hi0 hi1
  subst hq
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have hσ := LFunction_one_sub_conj_eq_zero χ hχ hL h0
  have he := hu hσ (by rw [one_sub_conj_re]; linarith) (by rw [one_sub_conj_re]; linarith)
    (by rw [one_sub_conj_im]; exact hi0) (by rw [one_sub_conj_im]; exact hi1)
  have hre := congrArg Complex.re he
  rw [one_sub_conj_re] at hre
  linarith

example : type_of% @thirteen_low_zero_re_half_of_leaves =
    type_of% @LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen.thirteen_low_zero_re_half :=
  rfl

example : type_of% @seventeen_low_zero_re_half_of_leaves =
    type_of% @LeanLab.HelfgottMajor.SPLIT_low_zero_localized_thirteen_seventeen.seventeen_low_zero_re_half :=
  rfl

end LeanLab.HelfgottMajor.B1129S3_reflect
