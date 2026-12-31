import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Tactic.Linarith

/-!
The bounded-height part of the zeta zero-free input to the short interval
method cited by Kumchev and Liu on arXiv page 15. Ford, Vinogradov's
Integral and Bounds for the Riemann Zeta Function, page 1, gives the
large-height form. https://arxiv.org/abs/1910.08209
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open scoped Classical

/-- On each fixed height range the shifted Vinogradov Korobov
denominator admits a positive gap constant by finiteness of the zero set. -/
theorem psc_zeta_zero_free_bounded_height (T : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ T →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  let denom (t : ℝ) := Real.log (|t| + 3) ^ ((2 : ℝ) / 3) *
    Real.log (Real.log (|t| + 3)) ^ ((1 : ℝ) / 3)
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) Real.exp_one_lt_three
  have hdenom (t : ℝ) : 0 < denom t := by
    have hlog : 1 < Real.log (|t| + 3) :=
      hlog3.trans_le (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos hlog) _)
  let S : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T}
  have hcompact : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-T) T) :=
    isCompact_Icc.reProdIm isCompact_Icc
  have hS : S.Finite := hcompact.inter_riemannZetaZeros_finite.subset (by
    rintro ρ ⟨hzero, hleft, hright, hheight⟩
    exact ⟨⟨⟨hleft.le, hright.le⟩, abs_le.mp hheight⟩, hzero⟩)
  let weight (ρ : ℂ) := (1 - ρ.re) * denom ρ.im
  let W := insert (1 : ℝ) (hS.toFinset.image weight)
  have hW : W.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  refine ⟨W.min' hW, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (Finset.min'_mem W hW) with hunit | hmem
    · rw [hunit]
      exact zero_lt_one
    · obtain ⟨ρ, hρ, heq⟩ := Finset.mem_image.mp hmem
      have hρS : ρ ∈ S := hS.mem_toFinset.mp hρ
      have hre : ρ.re < 1 := hρS.2.2.1
      rw [← heq]
      exact mul_pos (sub_pos.mpr hre) (hdenom ρ.im)
  · intro ρ hzero hleft hright hheight
    have hρS : ρ ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨hzero, hleft, hright, hheight⟩
    have hρW : weight ρ ∈ W := Finset.mem_insert.mpr
      (.inr (Finset.mem_image.mpr ⟨ρ, hρS, rfl⟩))
    have hgap : W.min' hW / denom ρ.im ≤ 1 - ρ.re :=
      (div_le_iff₀ (hdenom ρ.im)).mpr (Finset.min'_le W _ hρW)
    change ρ.re ≤ 1 - W.min' hW / denom ρ.im
    linarith

/-- CONDITIONAL on the Vinogradov Korobov region at absolute ordinate at
least three, in the unshifted form recorded by Ford on arXiv page 1.
The shift by three weakens that bound, and the compact range gives
a positive gap for the other zeros. -/
theorem psc_zeta_zero_free_of_unshifted_tail
    (hTail : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      3 ≤ |ρ.im| →
      ρ.re ≤ 1 - c / (Real.log |ρ.im| ^ ((2 : ℝ) / 3) *
        Real.log (Real.log |ρ.im|) ^ ((1 : ℝ) / 3))) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      ρ.re ≤ 1 - c / (Real.log (|ρ.im| + 3) ^ ((2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 3)) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨A, hA, hhigh⟩ := hTail
  obtain ⟨B, hB, hlow⟩ := psc_zeta_zero_free_bounded_height 3
  let denom (t : ℝ) := Real.log t ^ ((2 : ℝ) / 3) *
    Real.log (Real.log t) ^ ((1 : ℝ) / 3)
  have hlog (t : ℝ) (ht : 3 ≤ t) : 1 < Real.log t := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos _) (Real.exp_one_lt_three.trans_le ht)
  have hpos (t : ℝ) (ht : 3 ≤ t) : 0 < denom t := by
    have h := hlog t ht
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos (Real.log_pos h) _)
  refine ⟨min A B, lt_min hA hB, ?_⟩
  intro ρ hzero hleft hright
  let t := |ρ.im|
  have hshift : 3 ≤ t + 3 := by linarith [abs_nonneg ρ.im]
  have hshiftpos := hpos (t + 3) hshift
  change ρ.re ≤ 1 - min A B / denom (t + 3)
  by_cases ht : 3 ≤ t
  · have hl := hlog t ht
    have hlpos : 0 < Real.log t := by linarith
    have hLt : Real.log t ≤ Real.log (t + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    have hLLt : Real.log (Real.log t) ≤ Real.log (Real.log (t + 3)) :=
      Real.log_le_log hlpos hLt
    have hcompare : denom t ≤ denom (t + 3) :=
      mul_le_mul (Real.rpow_le_rpow hlpos.le hLt (by norm_num))
        (Real.rpow_le_rpow (Real.log_nonneg hl.le) hLLt (by norm_num))
        (Real.rpow_nonneg (Real.log_nonneg hl.le) _)
        (Real.rpow_nonneg (hlpos.le.trans hLt) _)
    have hcoef : min A B / denom (t + 3) ≤ A / denom (t + 3) :=
      div_le_div_of_nonneg_right (min_le_left _ _) hshiftpos.le
    have hshifted : A / denom (t + 3) ≤ A / denom t :=
      div_le_div_of_nonneg_left hA.le (hpos t ht) hcompare
    exact (hhigh ρ hzero hleft hright ht).trans (sub_le_sub_left (hcoef.trans hshifted) 1)
  · have hcoef : min A B / denom (t + 3) ≤ B / denom (t + 3) :=
      div_le_div_of_nonneg_right (min_le_right _ _) hshiftpos.le
    exact (hlow ρ hzero hleft hright (le_of_not_ge ht)).trans (sub_le_sub_left hcoef 1)

end LeanLab.KumchevLiu2007.Task556a
