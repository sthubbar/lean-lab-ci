/-
P0045 Languasco, Pintz, Zaccagnini 2007: DECOMPOSITION of the SPLIT of the repaired (25),
FREE-nv-3 task5642. The target is `Eq25Split.eq25_R3_asymp`, the statement of `R3Asymp`
from `Eq14FromCor42`, i.e. `R^(3)_k(N) = 2c0 C(k, N) N L^k + o(N L^k)` uniformly in even `N ∈ J(X)`.

This file imports the target's module and proves the assembly theorem from LEAF lemmas.
AI-written Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.LPZ2007.Eq25Split
import LeanLab.LPZ2007.D4Final

namespace LeanLab.LPZ2007

open Finset Real Filter
open LeanLab.LPZ2007.D4Final LeanLab.LPZ2007.R3FromS3 LeanLab.LPZ2007.Eq14FromCor42

noncomputable section

/-- LEAF 1: The uniform D4 asymptotic. The divisor-count sum defining D4(k, X, N) differs
from C(k, N) L^k by at most η L^k, uniformly in even N ∈ J(X). This is the arithmetic heart
of Section 4, proved in D4Final from the finite period estimates and the uniform tail. -/
theorem LEAF_D4_asymp : D4Asymp :=
  d4Asymp_proved

/-- LEAF 2: The unweighted singular series sum S3(k, X, N) = Σ_ν 𝔖(N − 2^{ν_1} − … − 2^{ν_k})
has asymptotic 2c0 C(k, N) L^k + o(L^k) uniformly in even N ∈ J(X). This step converts the
divisor asymptotic of LEAF 1 into the singular series asymptotic via S3 = 2c0 · D4. -/
theorem LEAF_S3_asymp : S3Asymp :=
  s3Asymp_proved

/-- LEAF 3: The weighted singular series sum R3(k, X, N) = Σ_ν n_ν 𝔖(n_ν) has asymptotic
2c0 C(k, N) N L^k + o(N L^k) uniformly in even N ∈ J(X). This step weights the unweighted
sum of LEAF 2 by n_ν = N(1 + o(1)) on the tuples. -/
theorem LEAF_R3_asymp : R3Asymp :=
  r3Asymp_proved

/-- The assembly theorem: the target statement of Eq25Split.eq25_R3_asymp, proved from the
LEAF lemmas with NO sorry. The statement is exactly R3Asymp with R3 expanded inline. -/
theorem eq25_R3_asymp_F5642 : ∀ k : ℕ, 1 ≤ k → ∀ η : ℝ, 0 < η → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
    ∀ N : ℕ, Even N → InJ X N →
      |(∑ ν ∈ tuples k ⌊Lp X⌋₊, ((N - pow2sum ν : ℕ) : ℝ) * sing (N - pow2sum ν)) -
        twoC0 * Ckn k N * N * Lg X ^ k| ≤ η * N * Lg X ^ k := by
  intro k hk η hη
  have hR3 : R3Asymp := LEAF_R3_asymp
  have h1 : ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ N : ℕ, Even N → InJ X N →
      |R3 k X N - twoC0 * Ckn k N * N * Lg X ^ k| ≤ η * N * Lg X ^ k := hR3 k hk η hη
  obtain ⟨X0, hX0⟩ := h1
  refine ⟨X0, fun X hX N hNe hNJ => _⟩
  have h2 := hX0 X hX N hNe hNJ
  simp only [R3] at h2 ⊢
  exact h2

end LeanLab.LPZ2007
