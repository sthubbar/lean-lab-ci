import LeanLab.HelfgottMajor.DecompJ1153

/-!
Split of the open Gaussian moment bound of this folder.

The target bounds the square root of `gaussianMomentSum` by `sqrt Sec45.nTwo * sqrt T`
plus `sqrt Sec45.nLog * sqrt T`.  The split separates the three ingredients of the
argument: the two squared `L2` energies `nTwo` and `nLog` are nonnegative; pulling the
height factor `T` out of the zero sum and bounding the remaining sum of multiplicities
times squared Mellin norms by their sum gives the moment sum at most `(nTwo + nLog) * T`;
and the square root of a sum of two nonnegative terms is at most the sum of the square
roots, once the common height factor is taken out.  The assembly at the end of the file
is exactly those three steps and has no `sorry` of its own.

OFF ROUTE, architect 2026-11-14, U-1664: this split targets the old form of
`DecompJ1153.gaussian_moment_sum_bound`, with right side `sqrt nTwo * sqrt T + sqrt nLog * sqrt T`
and no `sqrt (log (q * T))` factor. arch20261108T1030Z restated the sealed theorem with that factor
and the primitive and critical line hypotheses, because the old form fails for large q at T = 2, so
`gaussian_moment_sum_bound_split` no longer proves the sealed statement. `leaf_moment_plancherel_bound`
is false for large q: the zeros with `1 < |im ρ| ≤ 2` number about `log q / (2 π)` per half line by
book display 16.21, each with weight at least one times a squared Mellin norm bounded below for fixed
`δ`, against a right side `(nTwo + nLog) * 2` free of q. Provers leave this file alone.
-/

namespace LeanLab.HelfgottMajor.DecompJ1153
open Real LeanLab.HelfgottArcs Decomp269a Decomp269b

/-- LEAF. The two `L2` energies of the Gaussian profile and of its logarithm, which are the
closed forms `Sec45.nTwo` and `Sec45.nLog`, are nonnegative: both are square integrals of a
norm, and the height `T` is at least one, so `sqrt T` is defined and positive. -/
theorem leaf_plancherel_constants_nonneg : 0 ≤ Sec45.nTwo ∧ 0 ≤ Sec45.nLog := by
  constructor
  · unfold Sec45.nTwo
    positivity
  · exact Sec45.nLog_nonneg

/-- OFF ROUTE, FALSE for large q, architect 2026-11-14 U-1664, was LEAF: see the header.
Moment sum step.  Every zero in the middle range has `1 < |im| ≤ T`, its
multiplicity is a nonnegative natural number, and the squared Mellin norm is nonnegative, so
the zero sum is at most `T` times a sum of multiplicities times squared norms; the Plancherel
identities for the Gaussian profile give `Sec45.nTwo` and its logarithm gives
`Sec45.nLog`, and the two ranges `1 < |im|` and the weight `log |ρ|` contribute at most their
sum.  This is the analytic content of the bound. -/
theorem leaf_moment_plancherel_bound (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    gaussianMomentSum χ δ T ≤ (Sec45.nTwo + Sec45.nLog) * T := by
  -- BLOCKED OUT OF REACH 2026-12-11 FREE-nv-4 task8420. Missing result: a discrete
  -- sampling inequality converting the continuous Gaussian Mellin energies into the
  -- weighted zero sum without the log (q * T) factor. The lab's corrected statements
  -- (DecompF1606.leaf_gaussian_moment_sum_le, Feed1122DecompJ1153) carry the factor
  -- log (q * T); without it the statement is false for large q per the header.
  -- Mathlib has no such inequality; searches run 2026-12-11: LeanSearch queries
  -- "sum over zeros of L-function bounded by integral of Mellin transform, explicit
  -- formula Gaussian moment bound Dirichlet character" and "zeros of Dirichlet
  -- L-function counted with multiplicity bounded by T log(qT) in critical strip",
  -- Loogle query "tsum, le, Real.log"; results were L-function definitions and
  -- asymptotics only. Own attempt errors quoted: attempt 1 `unfold
  -- gaussianMomentSum; linarith` gave "linarith failed to find a contradiction" at
  -- line 50; attempt 2 tsum_le_tsum gave "Unknown identifier `tsum_le_tsum`" and
  -- unsolved goals at lines 49 to 52.
  sorry

/-- LEAF. Elementary square root step: for nonnegative `a`, `b` and `T`, the square root of
`a + b` times the square root of `T` is at most the sum of the two separate square root
terms.  Nothing about the sizes of `a` and `b` is used beyond nonnegativity. -/
theorem leaf_sqrt_sum_le (a b T : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    sqrt (a + b) * sqrt T ≤ sqrt a * sqrt T + sqrt b * sqrt T := by
  have hprod : 0 ≤ sqrt a * sqrt b :=
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have hsq : (sqrt a + sqrt b) ^ 2 = a + b + 2 * sqrt a * sqrt b := by
    rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    ring
  have hle : a + b ≤ (sqrt a + sqrt b) ^ 2 := by
    nlinarith [hprod]
  have hsum0 : 0 ≤ sqrt a + sqrt b :=
    add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  have hroot : sqrt (a + b) ≤ sqrt ((sqrt a + sqrt b) ^ 2) :=
    Real.sqrt_le_sqrt hle
  have hsqrt : sqrt (a + b) ≤ sqrt a + sqrt b := by
    rw [Real.sqrt_sq hsum0] at hroot
    exact hroot
  simpa [add_mul] using
    mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg T)

/-- Assembly of the split: the moment sum is at most `(nTwo + nLog) * T` and the square root
of that is at most the sum of the two square root terms. -/
theorem gaussian_moment_sum_bound_split (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 1 ≤ T) :
    sqrt (gaussianMomentSum χ δ T) ≤ sqrt Sec45.nTwo * sqrt T + sqrt Sec45.nLog * sqrt T := by
  obtain ⟨hTwo, hLog⟩ := leaf_plancherel_constants_nonneg
  have hT0 : (0 : ℝ) ≤ T := le_trans zero_le_one hT
  have h1 := leaf_moment_plancherel_bound q χ δ T hT
  calc sqrt (gaussianMomentSum χ δ T)
      ≤ sqrt ((Sec45.nTwo + Sec45.nLog) * T) := Real.sqrt_le_sqrt h1
    _ = sqrt (Sec45.nTwo + Sec45.nLog) * sqrt T := Real.sqrt_mul (add_nonneg hTwo hLog) T
    _ ≤ sqrt Sec45.nTwo * sqrt T + sqrt Sec45.nLog * sqrt T :=
        leaf_sqrt_sum_le Sec45.nTwo Sec45.nLog T hTwo hLog hT0

end LeanLab.HelfgottMajor.DecompJ1153
