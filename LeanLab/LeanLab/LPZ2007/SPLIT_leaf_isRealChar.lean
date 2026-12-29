import LeanLab.LPZ2007.SPLIT_iwaniec_faithful
import LeanLab.LPZ2007.IwaniecSymmetry939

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

/-- LEAF: if the L function of a character vanishes at a point, the L function of
the pointwise conjugate character vanishes at the conjugate point. -/
theorem leaf_lfun_conj_zero {q : ℕ} (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q) (ρ : ℂ)
    (hzero : Lfun χ ρ = 0) :
    Lfun (star χ) (starRingEnd ℂ ρ) = 0 := by
  exact SplitDensity837.lfun_star_conj_zero_t939 χ ρ hzero

/-- LEAF: the conjugate of a non-principal character is non-principal. -/
theorem leaf_conj_char_ne_one {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    star χ ≠ 1 := by
  intro h
  apply hχ
  simpa only [star_star, star_one] using congrArg star h

/-- LEAF: a character with some non-real value is different from its pointwise
conjugate character. -/
theorem leaf_star_ne_self_of_im_ne {q : ℕ} (χ : DirichletCharacter ℂ q)
    (h : ∃ a, (χ a).im ≠ 0) : star χ ≠ χ := by
  intro hs
  obtain ⟨a, ha⟩ := h
  have hv := congrArg (fun ψ : DirichletCharacter ℂ q => (ψ a).im) hs
  change (star (χ a)).im = (χ a).im at hv
  simp at hv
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
