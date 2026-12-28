import LeanLab.PNTPort.DirichletZF.SiegelSigns
import LeanLab.PNTPort.ZetaZeros.Sym

/-!
Ramaré 2013 page 118, the finite-height critical-line input for equation 5.1.
The real axis is handled by the sign of zeta. The open certificate uses
the positive upper-right strip.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.Decomp536aVerifiedHeight

open scoped ComplexConjugate

/-- LEAF: Ramaré 2013 page 118. A strip zero can be taken at nonnegative height
with the same real part and absolute ordinate. -/
theorem strip_zero_at_abs_im (z : ℂ)
    (hz : riemannZeta z = 0) (hlo : 0 < z.re) (hhi : z.re < 1) :
    ∃ w : ℂ, riemannZeta w = 0 ∧ 0 < w.re ∧ w.re < 1 ∧
      w.re = z.re ∧ w.im = |z.im| := by
  by_cases h : 0 ≤ z.im
  · exact ⟨z, hz, hlo, hhi, rfl, (abs_of_nonneg h).symm⟩
  · refine ⟨conj z, ?_, ?_, ?_, Complex.conj_re z, ?_⟩
    · rw [riemannZeta_conj, hz, map_zero]
    · simpa only [Complex.conj_re] using hlo
    · simpa only [Complex.conj_re] using hhi
    · rw [Complex.conj_im, abs_of_neg (lt_of_not_ge h)]

/-- LEAF: Ramaré 2013 page 118. Reflection in the critical line sends the left
half of the strip to its right half, preserves the ordinate and sends zeros to zeros. -/
theorem reflect_off_line_left (z : ℂ) (hlo : 0 < z.re) (hhalf : z.re < 1 / 2) :
    1 / 2 < (1 - conj z).re ∧ (1 - conj z).re < 1 ∧ (1 - conj z).im = z.im ∧
      (riemannZeta z = 0 → riemannZeta (1 - conj z) = 0) := by
  refine ⟨?_, ?_, by simp, ?_⟩
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]
    linarith
  · intro hz
    apply LeanLab.PNTPort.ZetaZeros.zeta_one_sub_eq_zero
    · simpa only [Complex.conj_re] using hlo
    · rw [Complex.conj_re]
      linarith
    · rw [riemannZeta_conj, hz, map_zero]

/-- LEAF: Ramaré 2013 page 118, the observation before the paired sum in
equation 5.1. There is no zero on the real segment strictly between zero and one. -/
theorem strip_real_axis_nonzero {z : ℂ}
    (hlo : 0 < z.re) (hhi : z.re < 1) (him : z.im = 0) : riemannZeta z ≠ 0 := by
  have hz : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [him]
  have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hlo hhi).2
  rw [hz] at hneg
  intro hzero
  rw [hzero, Complex.zero_re] at hneg
  exact (lt_irrefl 0) hneg

/-- LEAF: Ramaré 2013 page 118 and Platt and Trudgian 2021 Theorem 1,
arXiv page 2. The Platt and Trudgian height covers the Ramaré cutoff. -/
theorem ramare_height_le_platt_height : (2.44 : ℝ) * 10 ^ 12 ≤ 3000175332800 := by
  norm_num

/-- LEAF: Platt and Trudgian 2021 Theorem 1, arXiv page 2.
CITED. The part of their positive-height computation strictly to the right of
the critical line.
https://doi.org/10.1112/blms.12460 -/
theorem platt_trudgian_upper_right (z : ℂ)
    (hhalf : 1 / 2 < z.re) (hhi : z.re < 1)
    (him : 0 < z.im) (hheight : z.im ≤ 3000175332800) :
    riemannZeta z ≠ 0 := by
  sorry

/-- Ramaré 2013 page 118. The exact height and strip of the original leaf.
CONDITIONAL ON the upper-right part of the Platt and Trudgian computation. -/
theorem ramare_verified_height_of_upper_right
    (hcert : ∀ w : ℂ, 1 / 2 < w.re → w.re < 1 →
      0 < w.im → w.im ≤ 3000175332800 → riemannZeta w ≠ 0)
    (z : ℂ)
    (hz : riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2.44 * 10 ^ 12) :
    z.re = 1 / 2 := by
  obtain ⟨w, hw, hwlo, hwhi, hre, him⟩ :=
    strip_zero_at_abs_im z hz.1 hz.2.1 hz.2.2.1
  rw [← hre]
  have habove : 0 < w.im := by
    refine lt_of_le_of_ne (by rw [him]; exact abs_nonneg _) ?_
    intro hzero
    exact strip_real_axis_nonzero hwlo hwhi hzero.symm hw
  have hheight : w.im ≤ 3000175332800 := by
    rw [him]
    exact hz.2.2.2.trans ramare_height_le_platt_height
  rcases lt_trichotomy w.re (1 / 2 : ℝ) with hleft | hhalf | hright
  · obtain ⟨hhalf', hhi', him', hzero'⟩ := reflect_off_line_left w hwlo hleft
    exact (hcert (1 - conj w) hhalf' hhi'
      (by rwa [him']) (by rwa [him']) (hzero' hw)).elim
  · exact hhalf
  · exact (hcert w hright hwhi habove hheight hw).elim

end LeanLab.ChirreHagen2025.Decomp536aVerifiedHeight
