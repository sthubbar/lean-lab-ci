import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.BookFiniteArgument756

/-!
# Split of the low-height bound on `zetaS`, FREE-nv-10 task6926

The target is the finite-height estimate `|zetaS T| ≤ 2.5167` for
`14 ≤ T ≤ 30610046000`, away from ordinates of zeros of the Riemann zeta function.
The source records this bound as a computation using the rigorously isolated zeros
of the Riemann zeta function through the stated height.

The split follows the certified bracket method already formalized in
`BookFiniteArgument756`.  The first leaf is the finite endpoint certificate.
The second leaf is the analytic passage from one certified bracket to the bound
at every height inside that bracket.  The assembly has no gap of its own.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.ZeroCount1623 LeanLab.HelfgottMajor.BookZeroSplit1122
open LeanLab.HelfgottMajor.BookZeroHonest1123 LeanLab.HelfgottMajor.BookZeroBW1123
open LeanLab.HelfgottMajor.BookZeroS1127b
open Complex Set Filter Topology

/-- LEAF: Finite endpoint certificate for the low-height computation.  There is a finite
collection of height intervals which covers every height from fourteen through
`30610046000`.  At the two endpoints of each interval, the book count and the Riemann
Siegel phase give the two opposite inequalities needed for the argument estimate.  This
leaf contains the finite certified data and only the endpoint comparisons.  Paper step:
Bellotti and Wong, display 1.2, page 3, the recorded computation of the bound from the
rigorously isolated zeros through that height. -/
theorem leaf_F6926_low_finite_certificate :
    ∃ cover : Finset (ℝ × ℝ),
      (∀ T : ℝ, 14 ≤ T → T ≤ 30610046000 →
        ∃ p ∈ cover, p.1 ≤ T ∧ T ≤ p.2) ∧
      (∀ p ∈ cover,
        14 ≤ p.1 ∧
        rsTheta p.2 / Real.pi + 1 - 2.5167 ≤
          bookCount (1 : DirichletCharacter ℂ 1) p.1 ∧
        bookCount (1 : DirichletCharacter ℂ 1) p.2 ≤
          rsTheta p.1 / Real.pi + 1 + 2.5167) := by
  sorry

/-- PROVED: Analytic bracket step, the twin of
`BookFiniteArgument756.abs_zetaS_le_of_count_bracket` with the error fixed at `2.5167`.  If
the count and phase have the two opposite endpoint comparisons on an interval containing
`T`, then the absolute value of `zetaS T` is at most `2.5167`.  Paper step: Bellotti and
Wong, display 1.2, page 3, the passage from the count and theta at the two bracket
endpoints to the value at every height inside the bracket.  The proof is the in-tree twin,
so this step carries no sorry and no new argument. -/
theorem leaf_F6926_low_bracket_bound {T a b : ℝ} (hT : 14 ≤ T) (ha : 14 ≤ a)
    (haT : a ≤ T) (hTb : T ≤ b)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (hlower : rsTheta b / Real.pi + 1 - 2.5167 ≤
      bookCount (1 : DirichletCharacter ℂ 1) a)
    (hupper : bookCount (1 : DirichletCharacter ℂ 1) b ≤
      rsTheta a / Real.pi + 1 + 2.5167) :
    |zetaS T| ≤ 2.5167 :=
  BookFiniteArgument756.abs_zetaS_le_of_count_bracket ha haT hTb hord hlower hupper

/-- Assembly of the low-height bound on `zetaS`.  The finite certificate supplies a bracket
containing the given height, and the analytic bracket step supplies the uniform bound on
that bracket. -/
theorem bw_S_low_F6926 {T : ℝ} (hT : 14 ≤ T) (hT1 : T ≤ 30610046000)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 2.5167 := by
  obtain ⟨cover, hcover, hcheck⟩ := leaf_F6926_low_finite_certificate
  obtain ⟨p, hp, hleft, hright⟩ := hcover T hT hT1
  obtain ⟨hmin, hlower, hupper⟩ := hcheck p hp
  exact leaf_F6926_low_bracket_bound hT hmin hleft hright hord hlower hupper

end LeanLab.HelfgottMajor.BookZeroS1127
