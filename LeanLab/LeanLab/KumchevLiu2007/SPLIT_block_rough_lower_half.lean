/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.SPLIT_lower_half_parameters
import LeanLab.KumchevLiu2007.SPLIT_lower_half_unit_from_cases
import LeanLab.KumchevLiu2007.SPLIT_lower_half_window

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4 and page 15 display 52.
Apply the three divisor cases with the first coefficient supported at one.
Use the interval from Y over four to Y over two. -/
theorem block_rough_lower_half (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in windowY X ε / 4..windowY X ε / 2,
          ‖∑ m ∈ (squareWindow (windowY X ε)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            roughWeight z m *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log X ^ A := by
  obtain ⟨b, hb, h⟩ := lower_half_unit_from_cases A hA
  obtain ⟨C, x0, hC, hx0, hmain⟩ := h b le_rfl
  refine ⟨4 * b + A + 12, by positivity, ?_⟩
  intro B hB ε hε hε'
  have hBp : 0 < B := by linarith
  obtain ⟨X0, hX0, hparams⟩ := lower_half_parameters b B ε x0 hb.le hBp hε hε'
  refine ⟨C * 2 ^ A, X0, by positivity, hX0, ?_⟩
  intro X H hX hlo hhi α q a hcop hqP hqQ hclose z hz2 hz
  obtain ⟨hx, hy, hHx, hlx, hlog, hlog', hcut⟩ := hparams X H hX hlo hhi
  let Y := windowY X ε
  let x := Y / 4
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hY : 0 < Y := by
    change 0 < windowY X ε
    exact Real.rpow_pos_of_pos (by linarith [hX0.trans hX]) _
  have hL : 0 < Real.log X := hlx.trans_le hlog
  have hLone : 1 ≤ Real.log X :=
    ((Real.le_log_iff_exp_le hxpos).mpr (Real.exp_one_lt_three.le.trans hx3)).trans hlog
  have hpow : Real.log x ^ (4 * b + A + 12) ≤ Real.log X ^ B :=
    (Real.rpow_le_rpow hlx.le hlog (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hLone hB)
  have hH : 0 ≤ H := (Real.rpow_nonneg hxpos.le (3 / 5 : ℝ)).trans hy
  have hqpos : (0 : ℝ) < q :=
    (Real.rpow_pos_of_pos hL B).trans hqP
  have hdir := display41_of_minor (by exact_mod_cast hqpos : 0 < q) hqQ hclose
  have hbound := hmain x H ((le_max_left _ _).trans hx) hy hHx α q a hcop
    (hpow.trans hqP.le)
    (hqQ.trans (div_le_div_of_nonneg_left hH (Real.rpow_pos_of_pos hlx _) hpow))
    hdir z hz2.le (hz.trans hcut)
  rw [show 2 * x = Y / 2 by dsimp [x]; ring] at hbound
  refine le_trans (b := C * H ^ 2 / Real.log x ^ A) ?_ ?_
  · refine le_of_eq_of_le (intervalIntegral.integral_congr fun t ht => ?_) hbound
    rw [Set.uIcc_of_le (by linarith)] at ht
    rw [lower_half_filter_eq Y H t hY hHx ht.1 ht.2]
  · have hs : (Real.log X / 2) ^ A ≤ Real.log x ^ A :=
      Real.rpow_le_rpow (by positivity) (by linarith) hA.le
    calc
      C * H ^ 2 / Real.log x ^ A ≤ C * H ^ 2 / (Real.log X / 2) ^ A :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hs
      _ = C * 2 ^ A * H ^ 2 / Real.log X ^ A := by
        rw [Real.div_rpow hL.le (by norm_num)]
        have hTwo : 0 < (2 : ℝ) ^ A := by positivity
        field_simp

end LeanLab.KumchevLiu2007.BlockSplit628
