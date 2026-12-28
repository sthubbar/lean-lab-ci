import LeanLab.LPZ2007.SPLIT_iwaniec_faithful

/-!
Split of `leaf_im_eq_zero` in `LeanLab.LPZ2007.SPLIT_iwaniec_faithful`. The three leaves
isolate the nonreal character zero-free inequality, the conjugation identity of the real
character L function and the uniqueness of a zero in the region for a real character.

AI wrote this Lean code. Goldbach is open.
-/

noncomputable section

namespace LeanLab.LPZ2007

namespace IwaniecFaithful

/-- LEAF: a character with a nonreal value has no zero of its L function in the
exceptional region, written as the inequality that the norm of the value is positive. -/
theorem leaf_imeq_nonreal_char_free {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (ρ : ℂ) (hnr : ∃ a, (χ a).im ≠ 0)
    (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) : 0 < ‖Lfun χ ρ‖ := by
  sorry

/-- LEAF: for a real valued nonprincipal character, the L function at the conjugate
point is the conjugate of the L function value. -/
theorem leaf_imeq_real_char_conj {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hreal : ∀ a, (χ a).im = 0) (ρ : ℂ) :
    Lfun χ (starRingEnd ℂ ρ) = starRingEnd ℂ (Lfun χ ρ) := by
  sorry

/-- LEAF: a real valued nonprincipal character has at most one zero of its L function
in the exceptional region, with the height of each zero entering through its own
imaginary part. -/
theorem leaf_imeq_real_char_unique {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (ρ ρ' : ℂ) (hχ : χ ≠ 1) (hreal : ∀ a, (χ a).im = 0)
    (hre : 1 - 1 / thetaInv q ρ.im < ρ.re)
    (hre' : 1 - 1 / thetaInv q ρ'.im < ρ'.re)
    (hzero : Lfun χ ρ = 0) (hzero' : Lfun χ ρ' = 0) : ρ = ρ' := by
  sorry

/-- Assembly of the three leaves into the sealed statement. -/
theorem leaf_im_eq_zero_split {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hχ : χ ≠ 1) (hre : 1 - 1 / thetaInv q ρ.im < ρ.re) (hzero : Lfun χ ρ = 0) :
    ρ.im = 0 := by
  have hreal : ∀ a, (χ a).im = 0 := by
    by_contra h
    push Not at h
    have hpos := leaf_imeq_nonreal_char_free hq χ ρ h hre
    rw [hzero, norm_zero] at hpos
    exact lt_irrefl 0 hpos
  have hstar_zero : Lfun χ (starRingEnd ℂ ρ) = 0 := by
    rw [leaf_imeq_real_char_conj hq χ hχ hreal ρ, hzero]
    simp
  have hstar_re : 1 - 1 / thetaInv q (starRingEnd ℂ ρ).im < (starRingEnd ℂ ρ).re := by
    simpa [Complex.star_def, thetaInv, abs_neg] using hre
  have heq : ρ = starRingEnd ℂ ρ :=
    leaf_imeq_real_char_unique hq χ ρ (starRingEnd ℂ ρ) hχ hreal hre hstar_re hzero hstar_zero
  have him := congrArg Complex.im heq
  simp at him
  linarith

end IwaniecFaithful

end LeanLab.LPZ2007
