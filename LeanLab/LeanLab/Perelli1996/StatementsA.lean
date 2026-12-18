/-
P0083 Perelli 1996. Encoding A uses the existing proof assemblies.
The statements and their elementary consequences come from StatementsACore.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Perelli1996.StatementsACore
import LeanLab.Perelli1996.Decomp400a
import LeanLab.Perelli1996.DecompJ228
import LeanLab.Perelli1996.Cor2
import LeanLab.Perelli1996.Decomp400d
import LeanLab.Perelli1996.SPLIT_corollary1bShort
import LeanLab.Perelli1996.Wire1122

namespace LeanLab.Perelli1996.EncA
open LeanLab.ExceptionalSet.Pintz2021 (PolyLogPowerSaving)
open Finset Real Polynomial

/-- Existing encoding A statement supplied by its decomposition. -/
theorem theorem1 (F : ℤ[X]) : Theorem1 F :=
  LeanLab.Perelli1996.Decomp400a.theorem1_encA_of LeanLab.Perelli1996.Wire1122.theorem1_of_split F

/-- Existing encoding A statement supplied by its decomposition. -/
theorem corollary1b (F : ℤ[X]) : Corollary1b F :=
  corollary1b_of_theorem1 (theorem1 F)

/-- Existing encoding A statement supplied by its decomposition. -/
theorem corollary1bShort (F : ℤ[X]) : Corollary1bShort F :=
  corollary1bShort_split F

/-- Existing encoding A statement supplied by its decomposition. -/
theorem theorem2 (F : ℤ[X]) : Theorem2 F :=
  by
    intro hF A ε hA hε
    obtain ⟨C, N₀, hb⟩ := DecompJ228.theorem2 F hF A ε hA hε
    refine ⟨C, max 3 N₀, ?_⟩
    intro N H hN hH hHu
    have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
    have hL : 0 < Real.log N := Real.log_pos (by linarith)
    have ht := hb N H ((le_max_right _ _).trans hN) hH hHu
    have hsum : (∑ n ∈ win F N H, LeanLab.Perelli1996.R (Fv F n).toNat) =
        ∑ n ∈ nRange (N ^ (1 / deg F)) H, R (Fn F n) := by
      apply Finset.sum_congr rfl
      intro n _
      exact Decomp400a.R_eq_encA _
    have hconst : Section3.averageConstant F = CF F := by
      have hrho (d : ℕ) : (Roots.rootResidues F d).card = rhoF F d := rfl
      unfold Section3.averageConstant CF
      simp only [hrho]
      change (F.leadingCoeff : ℝ) * (rhoF F 2 : ℝ) / 2 * SingConst * _ = _
      ring
    rw [hsum, hconst, Real.rpow_neg hL.le, ← div_eq_mul_inv] at ht
    exact ht

/-- Existing encoding A statement supplied by its decomposition. -/
theorem corollary2 (F : ℤ[X]) : Corollary2 F :=
  corollary2_of_theorem2 (theorem2 F)

/-- Existing encoding A statement supplied by its decomposition. -/
theorem weylLemma (F : ℤ[X]) : WeylLemma F :=
  LeanLab.Perelli1996.Decomp400d.weylLemma F

/-- Corollary 1, first part, CONDITIONAL ON the cited Theorem 1. -/
theorem corollary1a (F : ℤ[X]) : Corollary1a F := corollary1a_of_theorem1 (theorem1 F)

/-- (5.4) of Pintz 2021 for every `k ≥ 1`, CONDITIONAL ON the cited Corollary 1. -/
theorem perelli54 {k : ℕ} (hk : 1 ≤ k) : PolyLogPowerSaving k :=
  polyLog_of_corollary1b hk (corollary1b (F2 k))

end LeanLab.Perelli1996.EncA
