/-
Kumchev and Liu 2007, arXiv 0801.0130, on the corrected Type I statement, burst-20261208 S2-01.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_upper_half_square_window_integral_le
import LeanLab.KumchevLiu2007.SPLIT_upper_half_lemma34_unit_corrected
import LeanLab.KumchevLiu2007.SPLIT_upper_half_window_parameters

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 and page 15 display 52, same statement as block_rough_upper_half,
proved from upper_half_lemma34_unit_corrected, so it no longer rests on the false
upper_half_type_one. CONDITIONAL ON type_one_offdiagonal and upper_half_type_two. -/
theorem block_rough_upper_half_corrected (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in windowY X ε / 2..(windowY X ε - H),
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, hlemma⟩ := upper_half_lemma34_unit_corrected A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ?_⟩
  have hBpos := hB0.trans_le hB
  obtain ⟨C, x0, hC, _, hbound⟩ := hlemma B hB
  obtain ⟨X0, hX0, hrange⟩ := upper_half_window_parameters B ε x0 hBpos hε hεhi
  refine ⟨C * 2 ^ A, X0, by positivity, hX0, ?_⟩
  intro X H hX hHlo hHhi α q a hcop hqP hqQ hclose z hz2 hz
  let x := windowY X ε / 2
  obtain ⟨hx0, _, hlogx, hlogs, hlog, hsx, hHx, hcut⟩ := hrange X H hX hHlo hHhi
  have hP0 : 0 < Real.log X ^ B :=
    Real.rpow_pos_of_pos (hlogx.trans_le hlogs) _
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have hPlo : Real.log x ^ B ≤ Real.log X ^ B :=
    Real.rpow_le_rpow hlogx.le hlogs hBpos.le
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg x).trans hsx
  have hq1 := hPlo.trans hqP.le
  have hq2 := hqQ.trans (div_le_div_of_nonneg_left hH0
    (Real.rpow_pos_of_pos hlogx _) hPlo)
  have hdir := display41_of_minor hq0 hqQ hclose
  have hmain := hbound x H hx0 hsx hHx α q a hcop hq1 hq2 hdir z hz2.le (hz.trans hcut)
  dsimp only [x] at hmain
  rw [show 2 * (windowY X ε / 2) = windowY X ε by ring] at hmain
  refine (upper_half_square_window_integral_le (windowY X ε) H hH0 hHx _).trans (hmain.trans ?_)
  exact upper_half_log_saving C H x (Real.log X) A hC.le hA (hlogx.trans_le hlogs) hlog

#print axioms block_rough_upper_half_corrected

end LeanLab.KumchevLiu2007.BlockSplit628
