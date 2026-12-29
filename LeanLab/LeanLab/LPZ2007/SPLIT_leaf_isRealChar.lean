import LeanLab.LPZ2007.SPLIT_iwaniec_faithful

/-!
Split of `leaf_isRealChar` in `LeanLab.LPZ2007.SPLIT_iwaniec_faithful`.
The leaves separate the conjugation symmetry of the region and of the L function,
the behaviour of conjugation on characters, and the uniqueness of a non-principal
character carrying a zero in the region.

AI wrote this Lean code. Goldbach is open.
-/

noncomputable section

namespace LeanLab.LPZ2007

namespace IwaniecFaithful

/-- LEAF: the height function depends only on the absolute value of the height, so
its value at the negated height equals its value at the original height. -/
theorem leaf_thetaInv_neg (q : ℕ) (t : ℝ) :
    thetaInv q (-t) = thetaInv q t := by
  simp [thetaInv]

open Complex Set Filter in
open scoped ComplexConjugate Topology in
/-- LEAF: if the L function of a character vanishes at a point, the L function of
the pointwise conjugate character vanishes at the conjugate point. -/
theorem leaf_lfun_conj_zero {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hzero : Lfun χ ρ = 0) :
    Lfun (star χ) (starRingEnd ℂ ρ) = 0 := by
  have hq₀ : q ≠ 0 := by omega
  letI : NeZero q := ⟨hq₀⟩
  simp only [Lfun, dite_eq_right hq₀] at hzero ⊢
  by_cases hspecial : ρ = 1 ∧ χ = 1
  · obtain ⟨rfl, rfl⟩ := hspecial
    simpa only [star_one, map_one] using hzero
  let U : Set ℂ := {z | z ≠ 1 ∨ χ ≠ 1}
  let F (z : ℂ) := conj (DirichletCharacter.LFunction χ (conj z))
  have hUo : IsOpen U := isOpen_compl_singleton.union isOpen_const
  have hUp : IsPreconnected U := by
    by_cases hχ : χ = 1
    · have hU : U = ({1}ᶜ : Set ℂ) := by
        ext z
        simp [U, hχ]
      rw [hU]
      exact (isConnected_compl_singleton_of_one_lt_rank (by simp) _).isPreconnected
    · have hU : U = univ := by ext z; simp [U, hχ]
      rw [hU]
      exact isPreconnected_univ
  have hF : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hc : conj z ≠ 1 ∨ χ ≠ 1 := (show z ≠ 1 ∨ χ ≠ 1 from hz).imp_left
      (fun h hs => h (by simpa using congrArg (starRingEnd ℂ) hs))
    exact (differentiableAt_conj_conj_iff.mpr
      (DirichletCharacter.differentiableAt_LFunction χ (conj z) hc)).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (DirichletCharacter.LFunction (star χ)) U := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    exact (DirichletCharacter.differentiableAt_LFunction _ z
      ((show z ≠ 1 ∨ χ ≠ 1 from hz).imp_right (fun h hs => h (by simpa using congrArg (fun ψ : DirichletCharacter ℂ q => star ψ) hs)))).differentiableWithinAt
  have hFG : F =ᶠ[𝓝 2] DirichletCharacter.LFunction (star χ) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    unfold F
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by rwa [conj_re]),
      DirichletCharacter.LFunction_eq_LSeries (star χ) hz, LSeries, LSeries, conj_tsum]
    refine tsum_congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← conj_cpow _ _ (by rw [natCast_arg]; positivity), conj_natCast, MulChar.star_apply,
      RCLike.star_def]
  have hρ : conj ρ ∈ U := by
    change conj ρ ≠ 1 ∨ χ ≠ 1
    by_cases hχ : χ = 1
    · exact Or.inl (fun hs => hspecial ⟨by simpa using congrArg (starRingEnd ℂ) hs, hχ⟩)
    · exact Or.inr hχ
  have hEq := hF.eqOn_of_preconnected_of_eventuallyEq hG hUp
    (show (2 : ℂ) ∈ U from Or.inl (by norm_num)) hFG hρ
  simpa [F, hzero] using hEq.symm

/-- LEAF: the conjugate of a non-principal character is non-principal. -/
theorem leaf_conj_char_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    star χ ≠ 1 := by
  intro hs
  apply hχ
  simpa using congrArg (fun ψ : DirichletCharacter ℂ q => star ψ) hs

/-- LEAF: a character with some non-real value is different from its pointwise
conjugate character. -/
theorem leaf_star_ne_self_of_im_ne {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ∃ a, (χ a).im ≠ 0) : star χ ≠ χ := by
  rintro hs
  obtain ⟨a, ha⟩ := h
  have hh := congrArg (fun ψ : DirichletCharacter ℂ q => (ψ a).im) hs
  change ((star χ) a).im = (χ a).im at hh
  simp only [MulChar.star_apply, RCLike.star_def, Complex.conj_im] at hh
  exact ha (by linarith)

/-- LEAF: two distinct non-principal characters modulo `q` cannot both carry a zero
in the exceptional region, expressed as the disjunction that at least one of the two
points lies outside the region. -/
theorem leaf_distinct_chars_no_zeros {q : ℕ} (hq : 3 ≤ q)
    (χ χ' : DirichletCharacter ℂ q) (ρ ρ' : ℂ)
    (hχ : χ ≠ 1) (hχ' : χ' ≠ 1) (hne : χ' ≠ χ)
    (hzero : Lfun χ ρ = 0) (hzero' : Lfun χ' ρ' = 0) :
    ρ.re ≤ 1 - 1 / thetaInv q ρ.im ∨ ρ'.re ≤ 1 - 1 / thetaInv q ρ'.im := by
  sorry

end IwaniecFaithful

open IwaniecFaithful

/-- Assembly of the conjugation symmetry leaves into the faithful statement that the
exceptional character is real valued. -/
theorem leaf_isRealChar_split {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ∀ a, (χ a).im = 0 := by
  by_contra h
  push Not at h
  have hstar_im : (starRingEnd ℂ ρ).im = -ρ.im := by simp
  have hstar_re : (starRingEnd ℂ ρ).re = ρ.re := by simp
  have hθ : thetaInv q (starRingEnd ℂ ρ).im = thetaInv q ρ.im := by
    rw [hstar_im, leaf_thetaInv_neg]
  have hre' : 1 - 1 / thetaInv q (starRingEnd ℂ ρ).im < (starRingEnd ℂ ρ).re := by
    rw [hθ, hstar_re]
    exact hre
  have hzero' : Lfun (star χ) (starRingEnd ℂ ρ) = 0 :=
    leaf_lfun_conj_zero hq χ ρ hzero
  have hne : star χ ≠ χ := leaf_star_ne_self_of_im_ne χ h
  have hχ' : star χ ≠ 1 := leaf_conj_char_ne_one χ hχ
  have hnot := leaf_distinct_chars_no_zeros hq χ (star χ) ρ (starRingEnd ℂ ρ)
    hχ hχ' hne hzero hzero'
  rcases hnot with h1 | h2
  · exact not_lt_of_ge h1 hre
  · exact not_lt_of_ge h2 hre'

end LeanLab.LPZ2007
