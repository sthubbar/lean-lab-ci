import LeanLab.HelfgottMajor.BookZeroS1127
import LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high
import Mathlib

/-!
# Split of `BookZeroS1127.bw_S_high`, Bellotti and Wong Theorem 1.4, burst-20261207, S1, task6925

Source: Bellotti and Wong, Theorem 1.4 with Table 2 row 3, T0 = 30610046000, C1 = 0.11200,
C2 = 0.12567, C3 tilde = 2.89916: abs S of T at most C1 log T + C2 log log T + C3 tilde for T
at least T0, off ordinates. The faithful proof splits pi S of T into two pieces: the vertical
side up to sigma_1 + iT and the horizontal piece from sigma_1 + iT to 1/2 + iT. Each piece is
one analytic display; the assembly is `SPLIT_S1_bw_S_high.bw_S_high_of_C3_le` with C3 =
3.774159, which reduces exactly to C3 tilde = 2.89916 once 1 / T <= 1 / 1000000 is absorbed.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF6925
open LeanLab.HelfgottMajor.BookZeroS1127
open LeanLab.HelfgottMajor.SPLIT_S1_bw_S_high
open Complex Set Filter Topology

/-- sigma_1 = c + (c - 1/2)^2 / r with c = 1.0434 and r = 1.25045, the contour parameter of
Bellotti and Wong Theorem 1.4, Table 2 row 3. Numerically sigma_1 is about 1.27954, so
1/2 <= sigma_1 <= 3/2. -/
def σ₁ : ℝ := 1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045

/-- LEAF: the first analytic display bounding the vertical part of pi S of T: the change of
argument of zeta up to sigma_1 + iT is at most log zeta of sigma_1. One piece of the sum,
strictly easier than the full bound on S of T. -/
theorem LEAF_zeta_vertical {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |((∫ t in (0 : ℝ)..T, logDeriv riemannZeta (2 + (t : ℂ) * I) * I) -
        ∫ σ in σ₁..2, logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I)).im| ≤
      Real.log (riemannZeta (σ₁ : ℂ)).re := by sorry

/-- LEAF: the second analytic display bounding one horizontal piece of pi S of T: one over pi
times the change of argument of (s - 1) zeta of s from sigma_1 + iT to 1/2 + iT is at most
C1 log T + C2 log log T + C3 - 7/8 - 1/(50T) minus log zeta of sigma_1 over pi, with C3 =
3.774159. One piece of the sum, strictly easier than the full bound on S of T. -/
theorem LEAF_horizontal {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |(∫ σ in (1 / 2 : ℝ)..σ₁, (logDeriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) +
        1 / ((σ : ℂ) + (T : ℂ) * I - 1))).im| / Real.pi ≤
      0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 3.774159 - 7 / 8 - 1 / (50 * T) -
        Real.log (riemannZeta (σ₁ : ℂ)).re / Real.pi := by sorry

/-- Assembly of `bw_S_high` from the two leaves: `bw_S_high_of_C3_le` with C3 = 3.774159 gives
C3 - 7/8 + 1/T = 2.899159 + 1/T <= 2.89916 for T >= 30610046000, so the printed C3 tilde =
2.89916 follows exactly. No sorry in this assembly. -/
theorem bw_S_high_F6925 {T : ℝ} (hT : 30610046000 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T) :
    |zetaS T| ≤ 0.112 * Real.log T + 0.12567 * Real.log (Real.log T) + 2.89916 := by
  have hσ₁ : σ₁ = 1.0434 + (1.0434 - 1 / 2) ^ 2 / 1.25045 := rfl
  have hC3 : (3.774159 : ℝ) ≤ 3.774159 := by norm_num
  have hC1 := LEAF_zeta_vertical T hord
  have hC2 := LEAF_horizontal T hord
  exact bw_S_high_of_C3_le T σ₁ 3.774159 hσ₁ hC3 hord hC1 hC2

end LeanLab.HelfgottMajor.DecompF6925
