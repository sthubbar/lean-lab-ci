/-
Split of `leaf_c1_tail_supplied` in `SPLIT_P02_buchstab`.
The threshold from Theorem 4 is separated from the Buchstab decomposition,
the mean value estimate for each retained region, and the cutoff or band
saving estimate for each retained region.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_P02_buchstab

namespace LeanLab.BHP1997.P02Buchstab

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

/-- P0069 page 12, Theorem 4 at coefficient exponent eight.
CONDITIONAL on the cited Theorem 4. Restrict its positive epsilon threshold
to at most one tenth. -/
theorem leaf_c1_thm4_threshold (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 10 ∧
      ∀ ε : ℝ, 0 < ε → ε < η → Thm4.Theorem4 ε 8 := by
  obtain ⟨η, hη, htheorem⟩ := h4 8
  exact ⟨min η (1 / 10), lt_min hη (by norm_num), min_le_right _ _,
    fun ε hε hsmall => htheorem ε hε (hsmall.trans_le (min_le_left _ _))⟩

/-- LEAF: the Buchstab decomposition step. For an admissible small positive ε,
the remainder `c1Tail` is exactly a fixed finite signed sum of retained regions
of depth at most six, with truncation levels eventually at least one. This is the
algebraic identity of Lemmas 13 to 16 before any height integral estimate. -/
theorem leaf_c1_tail_decomposition (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) :
    ∃ (J : ℕ) (P : Fin J → Piece),
      (∀ i, (P i).j ≤ 6) ∧
      (∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x) ∧
      ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
        c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k := by
  sorry

/-- LEAF: the height integral estimate step. Every retained region of a tail
decomposition of depth at most six satisfies display 4.1 after truncation, that is
its signed tapered truncated coefficient has `MeanValue41`. -/
theorem leaf_c1_tail_region_mean_value (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i, MeanValue41 ε (fun x k => (-1 : ℝ) ^ (P i).j *
      Decomp528a.tapered (P i).trunc x k) := by
  sorry

/-- LEAF: the cutoff or band saving step. Every retained region of a tail
decomposition of depth at most six either satisfies the outer cutoff and the
truncation level x to the power ε over twelve, or has the band savings on the
short interval I and on the reference interval I1. -/
theorem leaf_c1_tail_region_cutoff_or_band (ε : ℝ) (hε : 0 < ε) (hε10 : ε < 1 / 10)
    (h4ε : Thm4.Theorem4 ε 8) (J : ℕ) (P : Fin J → Piece)
    (hdepth : ∀ i, (P i).j ≤ 6)
    (hgamma : ∀ i, ∀ᶠ x : ℝ in atTop, 1 ≤ (P i).γ x)
    (hexact : ∀ᶠ x : ℝ in atTop, ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊,
      c1Tail x k = ∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw x k) :
    ∀ i,
      (((∀ᶠ x : ℝ in atTop, ∀ n, (P i).R x n →
          (P i).z x n (Fin.last (P i).j) ≤ Real.exp (Real.log x ^ (9 / 10 : ℝ))) ∧
        (∀ᶠ x : ℝ in atTop, (P i).γ x = x ^ (ε / 12))) ∨
      ((∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ leftInterval ε x, (P i).band x k) ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ∧
        (∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
          (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (P i).band x k) ≤
            C * referenceWidth x * Real.log x ^ (-A)))) := by
  sorry

/-- Assembly of the split target: the four leaves give the threshold, the finite
signed decomposition, and the two good-region properties, hence `Supplied ε c1Tail`. -/
theorem leaf_c1_tail_supplied_split (h4 : Thm4.Theorem4Paper) :
    ∃ η : ℝ, 0 < η ∧ ∀ ε : ℝ, 0 < ε → ε < η → Supplied ε c1Tail := by
  obtain ⟨η, hη0, hη10, hηthm⟩ := leaf_c1_thm4_threshold h4
  refine ⟨η, hη0, ?_⟩
  intro ε hε hεη
  have hε10 : ε < 1 / 10 := hεη.trans_le hη10
  have h4ε : Thm4.Theorem4 ε 8 := hηthm ε hε hεη
  obtain ⟨J, P, hdepth, hgamma, hexact⟩ :=
    leaf_c1_tail_decomposition ε hε hε10 h4ε
  refine ⟨J, P, ?_, hexact⟩
  intro i
  exact ⟨hdepth i, hgamma i,
    leaf_c1_tail_region_mean_value ε hε hε10 h4ε J P hdepth hgamma hexact i,
    leaf_c1_tail_region_cutoff_or_band ε hε hε10 h4ε J P hdepth hgamma hexact i⟩

end LeanLab.BHP1997.P02Buchstab
