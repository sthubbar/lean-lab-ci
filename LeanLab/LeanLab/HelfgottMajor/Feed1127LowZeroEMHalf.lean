import LeanLab.HelfgottMajor.Feed1127LowZeroRightHalf
import LeanLab.HelfgottMajor.Feed1127HurwitzEM2

/-!
# Euler Maclaurin split of the right half box leaves, burst 20261127 S1 p2

The leaves `rightHalfNoZero_level_k` of `Feed1127LowZeroRightHalf` ask that a primitive
`L`-function of conductor `k` have no zero with `1/2 ≤ Re ρ < 1`, `0 < Im ρ ≤ 1`. Helfgott,
arXiv 1305.2897v4 Section 4.6 page 56, cites Platt [Pla11] for this. As for conductor one in
`Feed1122ZetaLowBox`, at this height the Euler Maclaurin formula with two Bernoulli terms is
enough, applied to the Hurwitz zeta functions in `L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`,
Davenport, Multiplicative Number Theory, Chapter 9:

`ζ(s, α) = Σ_{n<N} (n+α)^(-s) + (N+α)^(1-s)/(s-1) + (N+α)^(-s)/2 + s (N+α)^(-s-1)/12 - R`,
`R = s(s+1)/2 ∫_N^∞ B₂({u}) (u+α)^(-s-2) du`, `|B₂| ≤ 1/6`, so
`|R| ≤ |s| |s+1| (N+α)^(-σ-1) / (12 (σ+1))`, Edwards, Riemann's Zeta Function, Chapter 6, and
Titchmarsh Section 2.1 display 2.1.5, with the shift `u ↦ u + α`.

* `LFunction_EM2_bound`: that formula and bound, summed over `a` with weights `χ(a)`; was LEAF
  MEDIUM, now proved in `Feed1127HurwitzEM2` from one Hurwitz leaf.
* PROVED `rightHalf_of_EM_main_beats`: if the main term beats the bound on the right half box,
  there is no zero there.
* LEAF HARD `EM_main_beats_level_k`, `N = 3`, for the ten conductors: an inequality between
  explicit finite sums of complex powers of rationals on the half box. Numerically TRUE on a
  grid, smallest margin about `0.12` at conductor `11`, see the note.
* PROVED twins `rightHalfNoZero_level_k_of_EM` of the `Feed1127LowZeroRightHalf` leaves.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
open Complex

variable {q : ℕ} [NeZero q]

/-- Reduced burst-20261127 S1 p3 to the single Hurwitz leaf `Feed1127HurwitzEM2.hurwitzZeta_EM2` by
`Feed1127HurwitzEM2.LFunction_EM2_bound_of_hurwitz`; was a LEAF MEDIUM.
Euler Maclaurin with two Bernoulli terms for the Hurwitz zeta functions of
`L(s, χ) = q^(-s) Σ_{a=1}^{q} χ(a) ζ(s, a/q)`, Davenport Chapter 9, Edwards Chapter 6, Titchmarsh
display 2.1.5 shifted by `a/q`, with the remainder bound from `|B₂| ≤ 1/6`, the shifted analogue
of `Feed1122ZetaLowBox.riemannZeta_eq_EM2` and `norm_EM2_int_le`. Class MEDIUM. -/
theorem LFunction_EM2_bound (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1)
    (N : ℕ) :
    ‖DirichletCharacter.LFunction χ s - (q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
      ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
        ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
        s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ ≤
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) := by
  exact LeanLab.HelfgottMajor.Feed1127HurwitzEM2.LFunction_EM2_bound_of_hurwitz χ hs h1 N

/-- No zero in the right half box once the Euler Maclaurin main term beats the remainder bound
there, from `LFunction_EM2_bound`. -/
theorem rightHalf_of_EM_main_beats (χ : DirichletCharacter ℂ q) (N : ℕ)
    (hbeat : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((N : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range N, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((N : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((N : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((N : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im := by
  intro ρ hL h0 h1 ht
  by_contra hle
  have hρ1 : ρ ≠ 1 := by
    rintro rfl
    simp at ht
  have hA := LFunction_EM2_bound χ (by linarith) hρ1 N
  rw [hL, zero_sub, norm_neg] at hA
  have hB := hbeat ρ h0 h1 ht (not_lt.mp hle)
  linarith

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 3,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_three (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 3) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_three` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_three_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 3) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_three χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 4,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_four (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 4) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_four` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_four_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 4) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_four χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 5,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_five (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 5) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_five` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_five_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 5) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_five χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 7,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_seven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 7) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_seven` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_seven_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 7) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_seven χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 8,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_eight (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 8) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_eight` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_eight_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 8) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_eight χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 9,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_nine (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 9) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_nine` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_nine_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 9) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_nine χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 11,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_eleven (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 11) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_eleven` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_eleven_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 11) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_eleven χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 12,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_twelve (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 12) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_twelve` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_twelve_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 12) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_twelve χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 15,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_fifteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 15) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_fifteen` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_fifteen_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 15) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_fifteen χ hχ hq)

/-- LEAF: Section 4.6 page 56 of arXiv 1305.2897v4, Platt's verification [Pla11], conductor 16,
right half box, in the explicit form of a certified evaluation: the Euler Maclaurin main term
with `N = 3` beats the remainder bound of `LFunction_EM2_bound`. HARD. -/
theorem EM_main_beats_level_sixteen (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q = 16) :
    ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 → 0 < s.im → s.im ≤ 1 →
      ‖s‖ * ‖s + 1‖ / 12 * (q : ℝ) ^ (-s.re) *
        (∑ a ∈ Finset.Icc 1 q, ‖χ a‖ * ((3 : ℝ) + (a : ℝ) / q) ^ (-s.re - 1)) / (s.re + 1) <
      ‖(q : ℂ) ^ (-s) * ∑ a ∈ Finset.Icc 1 q, χ a *
        ((∑ n ∈ Finset.range 3, ((n : ℂ) + (a : ℂ) / q) ^ (-s)) +
          ((3 : ℂ) + (a : ℂ) / q) ^ (1 - s) / (s - 1) + ((3 : ℂ) + (a : ℂ) / q) ^ (-s) / 2 +
          s * ((3 : ℂ) + (a : ℂ) / q) ^ (-s - 1) / 12)‖ := by
  sorry

/-- Twin of `Feed1127LowZeroRightHalf.rightHalfNoZero_level_sixteen` from the Euler Maclaurin leaves. -/
theorem rightHalfNoZero_level_sixteen_of_EM (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 16) :
    ∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → 1 / 2 ≤ ρ.re → ρ.re < 1 → 0 < ρ.im →
      1 < ρ.im :=
  rightHalf_of_EM_main_beats χ 3 (EM_main_beats_level_sixteen χ hχ hq)

end LeanLab.HelfgottMajor.Feed1127LowZeroEMHalf
