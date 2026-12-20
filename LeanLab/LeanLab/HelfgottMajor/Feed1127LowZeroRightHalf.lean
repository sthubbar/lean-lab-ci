import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Star
import LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf

/-!
# Right half box reduction for the low zero leaves of `Feed1122VeryLowNoZero`, burst 20261127 S1

The leaves `noLowZero_level_k` of `Feed1122VeryLowNoZero` ask that a primitive `L`-function of
conductor `k` have no zero in the box `0 < Re ρ < 1`, `0 < Im ρ ≤ 1`. Helfgott, Major arcs for
Goldbach's problem, arXiv 1305.2897v4, Section 4.6 page 56, takes this from Platt's rigorous
verification [Pla11]. This file halves the box with the functional equation.

* PROVED `conj_LFunction`: `conj (L(conj s, χ)) = L(s, χ⁻¹)` for `χ ≠ 1`, from the Dirichlet
  series in `Re s > 1` and the identity theorem; Davenport, Multiplicative Number Theory,
  Chapter 9.
* PROVED `LFunction_inv_one_sub_eq_zero`: a strip zero `ρ` of `L(s, χ)`, `χ` primitive, gives
  the zero `1 - ρ` of `L(s, χ⁻¹)`, from Mathlib's functional equation
  `IsPrimitive.completedLFunction_one_sub`, Davenport Chapter 9 display 9.
* PROVED `LFunction_one_sub_conj_eq_zero`: so `1 - conj ρ` is a zero of `L(s, χ)`, with the same
  imaginary part and real part `1 - Re ρ`.
* PROVED `noLowZero_of_rightHalf`: the box statement follows from the right half box
  `1/2 ≤ Re ρ < 1`, `0 < Im ρ ≤ 1`, for every modulus `q ≠ 1`.
* `rightHalfNoZero_level_k`, was LEAF HARD, now from the Euler Maclaurin leaves of
  `Feed1127LowZeroEMHalf`, for `k ∈ {3, 4, 5, 7, 8, 9, 11, 12, 15, 16}`: Platt's
  verification restricted to the right half box. Conductor `17` gets no leaf: its box statement
  is FALSE, numerical counterexample in `Feed1122VeryLowRepair2`, and the zero
  `1/2 + 0.3913 i` lies on the critical line, so the right half box statement is FALSE there too.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
open Complex

variable {q : ℕ} [NeZero q]

/-- Conjugation of `n ^ conj s` for a natural number `n`, whose argument is `0`. -/
lemma conj_natCast_cpow (n : ℕ) (s : ℂ) : (starRingEnd ℂ) ((n : ℂ) ^ (starRingEnd ℂ) s) = (n : ℂ) ^ s := by
  have hx : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
  rw [cpow_conj _ _ hx, Complex.conj_conj, Complex.conj_natCast]

/-- Termwise conjugation of the Dirichlet series of a character: the conjugate of `χ` is `χ⁻¹`. -/
lemma conj_LSeries (χ : DirichletCharacter ℂ q) (s : ℂ) :
    (starRingEnd ℂ) (LSeries (fun n => χ n) ((starRingEnd ℂ) s)) = LSeries (fun n => χ⁻¹ n) s := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, conj_natCast_cpow]
  congr 1
  exact MulChar.star_apply' χ n

/-- Schwarz reflection for Dirichlet `L`-functions, Davenport Chapter 9: for `χ ≠ 1`, both sides are
entire and agree on `Re s > 1` by `conj_LSeries`, so they agree everywhere. -/
lemma conj_LFunction (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) :
    (starRingEnd ℂ) (DirichletCharacter.LFunction χ ((starRingEnd ℂ) s)) =
      DirichletCharacter.LFunction χ⁻¹ s := by
  have hχ' : χ⁻¹ ≠ 1 := inv_ne_one.mpr hχ
  have hf : Differentiable ℂ ((starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ)) := by
    intro z
    have := (DirichletCharacter.differentiable_LFunction hχ ((starRingEnd ℂ) z)).conj_conj
    simpa using this
  have hg := DirichletCharacter.differentiable_LFunction hχ'
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
  have hev : ((starRingEnd ℂ) ∘ DirichletCharacter.LFunction χ ∘ (starRingEnd ℂ)) =ᶠ[nhds (2 : ℂ)]
      DirichletCharacter.LFunction χ⁻¹ := by
    filter_upwards [hopen.mem_nhds (show 1 < (2 : ℂ).re by norm_num)] with z hz
    have hz' : 1 < ((starRingEnd ℂ) z).re := by simpa using hz
    simp only [Function.comp_apply]
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz', DirichletCharacter.LFunction_eq_LSeries _ hz]
    exact conj_LSeries χ z
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) hev
  exact congrFun this s

/-- The archimedean factor `Gammaℝ s` or `Gammaℝ (s + 1)` does not vanish in `Re s > 0`. -/
lemma gammaFactor_ne_zero (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos hs
  · rw [h.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

/-- Functional equation step: a zero `ρ` of `L(s, χ)` in the open strip, `χ` primitive, gives the zero
`1 - ρ` of `L(s, χ⁻¹)`, via `IsPrimitive.completedLFunction_one_sub` applied to `χ⁻¹`. -/
lemma LFunction_inv_one_sub_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) {ρ : ℂ}
    (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
    DirichletCharacter.LFunction χ⁻¹ (1 - ρ) = 0 := by
  have hρ0 : ρ ≠ 0 := by rintro rfl; simp at h0
  have h1ρ : 1 - ρ ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hΛ : DirichletCharacter.completedLFunction χ ρ = 0 := by
    have e := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρ0)
    rw [hL, eq_comm, div_eq_zero_iff] at e
    exact e.resolve_right (gammaFactor_ne_zero χ h0)
  have hinv : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_inv]
    exact (DirichletCharacter.isPrimitive_def χ).mp hχ
  have hFE := hinv.completedLFunction_one_sub ρ
  rw [inv_inv, hΛ, mul_zero] at hFE
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - ρ) (Or.inl h1ρ), hFE,
    zero_div]

/-- A primitive character of modulus `q ≠ 1` is not the trivial character. -/
lemma ne_one_of_isPrimitive (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1) :
    χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  exact hq hχ.symm

/-- A strip zero `ρ` of a primitive `L(s, χ)` with `q ≠ 1` gives the zero `1 - conj ρ` of the same
`L(s, χ)`: functional equation, then Schwarz reflection. -/
theorem LFunction_one_sub_conj_eq_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q ≠ 1) {ρ : ℂ} (hL : DirichletCharacter.LFunction χ ρ = 0) (h0 : 0 < ρ.re)
    (h1 : ρ.re < 1) : DirichletCharacter.LFunction χ (1 - (starRingEnd ℂ) ρ) = 0 := by
  have h := LFunction_inv_one_sub_eq_zero χ hχ hL h0 h1
  have hne : χ⁻¹ ≠ 1 := inv_ne_one.mpr (ne_one_of_isPrimitive χ hχ hq)
  have e := conj_LFunction χ⁻¹ hne (1 - (starRingEnd ℂ) ρ)
  rw [inv_inv] at e
  rw [← e]
  simp [h]

/-- The box statement of `Feed1122VeryLowNoZero.noLowZero_level_k` from its right half: a zero `ρ` with
`Re ρ < 1/2` reflects to `1 - conj ρ`, real part in `(1/2, 1)`, same imaginary part. -/
theorem noLowZero_of_rightHalf (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hright : ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 →
      0 < ρ.im → 1 < ρ.im) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 0 < ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  intro ρ hL h0 h1 ht
  rcases le_or_gt (1 / 2) ρ.re with h | h
  · exact hright ρ hL h h1 ht
  · have hz := LFunction_one_sub_conj_eq_zero χ hχ hq hL h0 h1
    have := hright _ hz (by simp; linarith) (by simp; linarith) (by simpa using ht)
    simpa using this

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_three_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 3,
restricted to the right half box.
The primitive character of conductor `3` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_three_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_four_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 4,
restricted to the right half box.
The primitive character of conductor `4` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_four_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_five_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 5,
restricted to the right half box.
The three primitive characters of conductor `5` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_five_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_seven_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 7,
restricted to the right half box.
The five primitive characters of conductor `7` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_seven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_seven_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_eight_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 8,
restricted to the right half box.
The two primitive characters of conductor `8` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_eight (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_eight_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_nine_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 9,
restricted to the right half box.
The four primitive characters of conductor `9` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_nine (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_nine_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_eleven_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 11,
restricted to the right half box.
The nine primitive characters of conductor `11` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_eleven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_eleven_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_twelve_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 12,
restricted to the right half box.
The primitive character of conductor `12` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_twelve (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_twelve_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_fifteen_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 15,
restricted to the right half box.
The primitive characters of conductor `15` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_fifteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_fifteen_of_EM χ hχ hq

/-- Reduced burst-20261127 S1 p5 to the Euler Maclaurin leaves of `Feed1127LowZeroEMHalf` by
`Feed1127LowZeroEMHalf.rightHalfNoZero_level_sixteen_of_EM`; was a HARD LEAF, Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 16,
restricted to the right half box.
The primitive characters of conductor `16` have no zero in `[1/2, 1) × (0, 1]`. -/
theorem rightHalfNoZero_level_sixteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  exact LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf.rightHalfNoZero_level_sixteen_of_EM χ hχ hq

end LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
