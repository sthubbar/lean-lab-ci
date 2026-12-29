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
  simp [thetaInv, abs_neg]

private lemma star_one_q7m4x2 (q : ℕ) : star (1 : DirichletCharacter ℂ q) = 1 := by
  ext a
  simp [MulChar.one_apply]

private theorem LFunction_star_conj_ne_one_q7m4x2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunction (star χ) (starRingEnd ℂ s) =
      starRingEnd ℂ (DirichletCharacter.LFunction χ s) := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (1 : ℂ)).isPreconnected
  have hf_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction (star χ)) ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    exact (DirichletCharacter.differentiableAt_LFunction (star χ) z
      (Or.inl (by simpa using hz))).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ
      (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)))
      ({1}ᶜ : Set ℂ) := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_compl_singleton
    have hz' : starRingEnd ℂ z ≠ 1 := by
      intro h
      apply hz
      have := congrArg (starRingEnd ℂ) h
      simpa using this
    exact (differentiableAt_conj_conj_iff.mpr
      (DirichletCharacter.differentiableAt_LFunction χ (starRingEnd ℂ z)
        (Or.inl hz'))).differentiableWithinAt
  have hgz (z : ℂ) (hz : 1 < z.re) :
      starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)) =
        DirichletCharacter.LFunction (star χ) z := by
    rw [DirichletCharacter.LFunction_eq_LSeries (star χ) hz,
      DirichletCharacter.LFunction_eq_LSeries χ (by rwa [Complex.conj_re]),
      LSeries, LSeries, Complex.conj_tsum]
    refine tsum_congr (fun n => ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀,
      ← Complex.conj_cpow _ _ (by rw [Complex.natCast_arg]; positivity), Complex.conj_natCast]
    congr 1
  have heq : Set.EqOn
      (fun z => starRingEnd ℂ (DirichletCharacter.LFunction χ (starRingEnd ℂ z)))
      (DirichletCharacter.LFunction (star χ)) ({1}ᶜ : Set ℂ) := by
    refine hg_an.eqOn_of_preconnected_of_eventuallyEq hf_an hpc
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by simp) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    exact hgz z hz
  have h := heq (show starRingEnd ℂ s ∈ ({1}ᶜ : Set ℂ) by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro hconj
    apply hs
    have := congrArg (starRingEnd ℂ) hconj
    simpa using this)
  simp only [Complex.conj_conj] at h
  exact h.symm

/-- LEAF: if the L function of a character vanishes at a point, the L function of
the pointwise conjugate character vanishes at the conjugate point. -/
theorem leaf_lfun_conj_zero {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hzero : Lfun χ ρ = 0) :
    Lfun (star χ) (starRingEnd ℂ ρ) = 0 := by
  have hq0 : q ≠ 0 := by omega
  haveI : NeZero q := ⟨hq0⟩
  have hz : DirichletCharacter.LFunction χ ρ = 0 := by
    simpa [Lfun, hq0] using hzero
  by_cases hρ : ρ = 1
  · subst ρ
    have hstar1 : star (1 : DirichletCharacter ℂ q) = 1 := star_one_q7m4x2 q
    have hconj1 : starRingEnd ℂ (1 : ℂ) = 1 := by simp
    rw [hconj1]
    by_cases hχ1 : χ = 1
    · subst hχ1
      rw [hstar1]
      simpa [Lfun, hq0] using hzero
    · exfalso
      exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1)
        (by norm_num : (1 : ℂ).re ≥ 1) hz
  · have hEq := LFunction_star_conj_ne_one_q7m4x2 χ (s := ρ) hρ
    have h0 : DirichletCharacter.LFunction (star χ) (starRingEnd ℂ ρ) = 0 := by
      rw [hEq, hz, map_zero]
    simpa [Lfun, hq0] using h0

/-- LEAF: the conjugate of a non-principal character is non-principal. -/
theorem leaf_conj_char_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    star χ ≠ 1 := by
  intro h
  apply hχ
  have h2 := congrArg star h
  rw [star_star] at h2
  rw [h2, star_one_q7m4x2 q]

/-- LEAF: a character with some non-real value is different from its pointwise
conjugate character. -/
theorem leaf_star_ne_self_of_im_ne {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ∃ a, (χ a).im ≠ 0) : star χ ≠ χ := by
  intro hstar
  obtain ⟨a, ha⟩ := h
  have hap := congrArg (fun ψ : DirichletCharacter ℂ q => ψ a) hstar
  simp only [MulChar.star_apply] at hap
  have him := congrArg Complex.im hap
  simp at him
  have hz : (χ a).im = 0 := by linarith
  exact ha hz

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
