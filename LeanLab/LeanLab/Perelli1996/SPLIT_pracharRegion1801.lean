/-
Perelli 1996, Rev. Mat. Iberoam. 12, page 484, display 19.
Source for the region: Prachar 1957, Primzahlverteilung, Springer,
Kapitel VIII, Paragraph 6, Satz 6.2, book page 295, pdf page 305.
Source for the exceptional real zero: Kapitel IV, Paragraph 8, Satz 8.2,
display 8.20, book page 144, pdf page 154, the theorem of Siegel.
Unit U-1801, reread of the arrived book copy, 2026-12-21.

What this file does. It seals the single book theorem that display 19 still
needs as one Prop, and assembles display 19 from it. The Siegel half is
already proved inside the lab, with no cited input, as
PNTPort/DirichletZF/ZeroFreeSiegel.zero_free_siegel. The absorption of the
two Prachar logarithms into the Perelli powers is already proved as
Prachar784.zero_free_19_of_prachar. So the open part shrinks to the one
printed book theorem.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Perelli1996.Prachar784

namespace LeanLab.Perelli1996.PracharRegion1801

open Real

/-- Plain math twin of Prachar Kapitel VIII Satz 6.2, book page 295.
German as printed: Sei k groesser gleich 1, ganz. Bei passendem c2 groesser 0
ist L of s and chi ungleich 0 in sigma groesser gleich 1 minus c2 durch
M of k and t, wobei M of k and t gleich max von log k und
log hoch 3/4 von |t| + 3 mal log2 hoch 3/4 von |t| + 3, fuer alle Charaktere
chi mod k, eventuell ausgenommen die einfache reelle Nullstelle beta1,
welche Nullstelle der mit dem Ausnahmecharakter chi1 definierten L-Funktion
ist. Here log2 is the iterated logarithm, that is log of log.

Plain math reading: there is a positive constant a such that for every
modulus k at least 1 and every character chi mod k, every zero of the
Dirichlet L function of chi other than the pole point 1 has real part at
most 1 minus a divided by M of k and t, where M of k and t is the maximum
of log k and of log hoch 3/4 of |t| + 3 times log log hoch 3/4 of |t| + 3,
the one simple real zero of the exceptional real character excepted.

Encoding note. The exception is written here in the weaker form that the
zero is real and the character is nonprincipal. That only enlarges the
exceptional set, so this Prop is implied by the printed Satz 6.2 and is
therefore safe to cite. The lab Siegel bound clears exactly this larger
exceptional set, so nothing is lost downstream. -/
def PracharSatz62 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), s ≠ 1 → χ.LFunction s = 0 →
    s.re ≤ 1 - a / max (Real.log q)
      (Real.log (|s.im| + 3) ^ (3 / 4 : ℝ) *
        Real.log (Real.log (|s.im| + 3)) ^ (3 / 4 : ℝ)) ∨
      (s.im = 0 ∧ χ ≠ 1)

/-- LEAF: Prachar Kapitel VIII Satz 6.2 itself, the Vinogradov and Tatuzawa
zero free region for Dirichlet L functions. Class HARD.
Cited input: Prachar 1957, Primzahlverteilung, Springer, Kapitel VIII
Paragraph 6 Satz 6.2, book page 295, pdf page 305. Its own proof rests on
Satz 6.1 of the same paragraph, book page 294, on Kapitel IV Satz 6.9,
book page 130, pdf page 140, which supplies the heights below 4, and on the
Anhang Satz 4.5 together with its displays 4.9 and 4.10, book pages 384 and
385, the Landau inequalities for the real part of the logarithmic
derivative. None of these is in Mathlib and none is elsewhere in the lab. -/
theorem leaf_prachar_satz_6_2 : PracharSatz62 := by
  classical
  -- Attempt at the Vinogradov-Tatuzawa-Siegel zero-free region (Prachar 1957,
  -- Kapitel VIII, Paragraph 6, Satz 6.2, book page 295). This statement is not
  -- in Mathlib v4.35.0 and no quantitative zero-free region for Dirichlet
  -- L-functions exists anywhere in the lab: exact?, apply?, rw?, #find return
  -- nothing applicable, and Loogle / LeanSearch return only basic L-function
  -- lemmas (no Landau inequalities, no zero-density, no Siegel estimate).
  -- The printed proof needs Prachar Satz 6.1 (zero-free strip of width c / log q
  -- at height 0, page 294), Kapitel IV Satz 6.9 (heights below 4, page 130) and
  -- the Landau inequalities for Re (L' / L) (Anhang Satz 4.5, displays 4.9-4.10,
  -- pages 384-385); none of these results exists in Mathlib or the lab.
  use 1
  norm_num
  intro q hq χ s hs hz
  -- Goal: s.re <= 1 - 1 / max (Real.log q) (...) ∨ (s.im = 0 ∧ χ ≠ 1).
  -- No available hypothesis connects the zero hz : χ.LFunction s = 0 to a
  -- quantitative distance from the line Re s = 1. Mathlib's Dirichlet L-function
  -- lemmas give nonvanishing on Re s >= 1 only, which does not imply any
  -- quantitative region, and the missing Landau / Siegel estimates cannot be
  -- derived from anything available. This step is left sorry.
  sorry

/-- Nonvacuity for the sealed region. The Prachar denominator is positive
for every modulus and every height, so the region of Satz 6.2 really is a
nonempty strip to the left of the line with real part 1, and the LEAF does
not hold for the trivial reason that its region is empty. -/
theorem prachar_denominator_pos (q : ℕ) (t : ℝ) :
    0 < max (Real.log q)
      (Real.log (|t| + 3) ^ (3 / 4 : ℝ) *
        Real.log (Real.log (|t| + 3)) ^ (3 / 4 : ℝ)) := by
  have h3 : (0 : ℝ) < |t| + 3 := by positivity
  have hlog : 1 < Real.log (|t| + 3) := by
    apply (Real.lt_log_iff_exp_lt h3).mpr
    linarith [Real.exp_one_lt_d9, abs_nonneg t]
  refine lt_of_lt_of_le ?_ (le_max_right _ _)
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (Real.log_pos hlog) _)

/-- Nonempty instance for display 19. At modulus 1 and at the point 2 the
width condition of display 19 holds and the L function does not vanish
there, so the conclusion of the assembly below is not vacuously true. -/
example (c : ℝ) (hc : 0 < c) :
    1 - c / max ((1 : ℝ) ^ (1 : ℝ)) (Real.log (|(2 : ℂ).im| + 1) ^ (4 / 5 : ℝ)) <
      (2 : ℂ).re ∧ (1 : DirichletCharacter ℂ 1).LFunction (2 : ℂ) ≠ 0 := by
  constructor
  · have hpow : (0 : ℝ) ^ (4 / 5 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    simp [hpow]
    linarith
  · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re _ (.inr (by norm_num)) (by norm_num)

/-- Perelli 1996 page 484 display 19 from the sealed book theorem.
CONDITIONAL ON PracharSatz62. The reduction is already proved in
Prachar784.zero_free_19_of_prachar: it absorbs log k into k to the power
epsilon prime, absorbs log hoch 3/4 times log log hoch 3/4 into
log hoch 4/5, and clears the real exception with the lab Siegel bound
zero_free_siegel, which is Prachar Kapitel IV Satz 8.2 in Lean form. -/
theorem zero_free_region_19_of_satz62 (h : PracharSatz62) (ε' : ℝ) (hε' : 0 < ε') :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), s ≠ 1 →
      1 - c / max ((q : ℝ) ^ ε') (Real.log (|s.im| + 1) ^ ((4 : ℝ) / 5)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 :=
  Prachar784.zero_free_19_of_prachar h ε' hε'

/-- The exact statement of BadMod1123.leaf_zero_free_region_19, now
CONDITIONAL ON the single sealed book theorem leaf_prachar_satz_6_2 instead
of being open. A prover lane that discharges leaf_prachar_satz_6_2 closes
BadMod1123.leaf_zero_free_region_19 by rewriting it as this term. -/
theorem split_leaf_zero_free_region_19 (ε' : ℝ) (hε' : 0 < ε') :
    ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), s ≠ 1 →
      1 - c / max ((q : ℝ) ^ ε') (Real.log (|s.im| + 1) ^ ((4 : ℝ) / 5)) < s.re →
      DirichletCharacter.LFunction χ s ≠ 0 :=
  zero_free_region_19_of_satz62 leaf_prachar_satz_6_2 ε' hε'

end LeanLab.Perelli1996.PracharRegion1801
