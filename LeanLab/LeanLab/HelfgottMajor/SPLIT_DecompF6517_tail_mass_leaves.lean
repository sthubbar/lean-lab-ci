import LeanLab.HelfgottMajor.MainTail123

/-!
# Leaves behind the two-sided to one-sided tail mass reduction `DecompF6517`

`DecompF6517.tail_mass_two_sided_to_branches_F6517` reduces the two-sided Mellin mass over
strip zeros above the cutoff to the two one-sided weighted envelope branches. Its proof
needs the pointwise envelope bound of P0014 page 41 display 4.33, obtained from Corollary
3.2, page 10, display 3.4, with `k = 0` and `c0 = 4.226`, and the decomposition of the
envelope into its exponential and Gaussian branches. The pointwise bound is stated here as
the open LEAF theorem. The branch decomposition is proved here from
`SplitGaussian123.corEnvelope_le`.

AI wrote this Lean code.  Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.MainTail123

open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.SplitGaussian123

/-- LEAF: P0014 page 41 display 4.33, the pointwise zero mass step from Corollary 3.2,
page 10, display 3.4 with `k = 0` and `c0 = 4.226`, at a strip zero above the cutoff.
This statement omits the range hypotheses `hT : max (4 * pi ^ 2 * |delta|) 100 <= T` and
`hcor` used by `zero_mass_le_envelope`; without them the pointwise Mellin decay bound is
the missing input. -/
theorem tail_mass_pointwise_envelope_unconditional_F6517 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) :
    ∀ (ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ T < |ρ.im|}),
      mellinMassTerm χ δ ρ.val ≤
        (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ) *
          (4.226 * corEnvelope δ ρ.val.im) := by
  sorry

/-- The envelope of P0014 page 10 display 3.4 is at most the sum of its two nonnegative
branches, the Gaussian branch being absent at zero shift, from
`SplitGaussian123.corEnvelope_le`. -/
theorem corEnvelope_le_branches_F6517 (δ τ : ℝ) :
    corEnvelope δ τ ≤ Real.exp (-0.1598 * |τ|) +
      (if δ = 0 then 0 else Real.exp (-0.1065 * (|τ| / (π * |δ|)) ^ 2)) := by
  exact corEnvelope_le δ τ

end LeanLab.HelfgottMajor.MainTail123
