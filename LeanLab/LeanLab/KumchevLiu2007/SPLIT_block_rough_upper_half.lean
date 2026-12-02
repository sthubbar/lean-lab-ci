/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Eq33RouteD
import LeanLab.KumchevLiu2007.Split1122KLFirstRoughHalves

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- REDUCED by this chat to the in-tree right half `Split1122KLFirstRoughHalves.block_rough_right_half`
of S43 0149 of burst-20261122: this statement differs from it only in the right endpoint of the
interval, `Y - H` in place of `Y`, and the integrand is a square of a norm, so the integral over the
shorter interval is at most the integral over the longer one. The two cases `Y / 2 <= Y - H` and
`Y - H < Y / 2` (where the interval is reversed and the integral is nonpositive) are separate.
Formerly a leaf, class MEDIUM. P0088 page 11 Lemma 3.4 and page 15 display 52: the first sum with
coefficient supported at one and a cutoff above two, taken with x = Y / 2 on the interval from Y / 2
to Y minus H, retaining the square window. The inherited input is the three case leaves of
`Prep1122KLLemma34Cases` (cased by the size of D), which are Lemma 3.1, Lemma 3.2 and Lemma 3.3 of
Kumchev's reference 14, cited left with the proof omitted in the paper, so the axioms of this leaf
carry `sorryAx` through that chain. -/
theorem block_rough_upper_half (A : ℝ) (hA : 0 < A) :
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
  obtain ⟨B0, hB0, hright⟩ := Split1122KLFirstRoughHalves.block_rough_right_half A hA
  refine ⟨B0, hB0, fun B hB ε hε hε7 => ?_⟩
  obtain ⟨C, X0, hC, hX0, hbound⟩ := hright B hB ε hε hε7
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hlow hhigh α q a hcop hqP hqQ hclose z hz2 hz1
  have hwide := hbound X H hX hlow hhigh α q a hcop hqP hqQ hclose z hz2 hz1
  have hX2 : (0 : ℝ) < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hlog B
  have hP4 : 0 < (Real.log X ^ B) ^ (-4 : ℤ) := by
    rw [zpow_neg]
    exact inv_pos.mpr (zpow_pos hP 4)
  have hH0 : 0 ≤ H := le_trans (mul_pos (Real.rpow_pos_of_pos hX2 (7 / 18 + ε)) hP4).le hlow
  set Y : ℝ := windowY X ε with hY
  set c : ℕ → ℂ := fun m : ℕ =>
    roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) with hc
  set F : ℝ → ℝ := fun t : ℝ =>
    ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      c m‖ ^ 2 with hF
  have hFnn : ∀ t : ℝ, 0 ≤ F t := fun t => by positivity
  have hint : IntervalIntegrable F volume (Y / 2) Y := by
    simpa only [hF] using
      short_sum_sq_intervalIntegrable (squareWindow Y) c H (Y / 2) Y
  have hwide' : (∫ t in Y / 2..Y, F t) ≤ C * H ^ 2 / Real.log X ^ A := by
    simpa only [← hY, ← hc, ← hF] using hwide
  have hrhs : (0 : ℝ) ≤ C * H ^ 2 / Real.log X ^ A := by
    have hpow : (0 : ℝ) < Real.log X ^ A := Real.rpow_pos_of_pos hlog A
    positivity
  rcases lt_or_ge (Y / 2) (Y - H) with hlt | hge
  · have hmono : (∫ t in Y / 2..(Y - H), F t) ≤ ∫ t in Y / 2..Y, F t :=
      intervalIntegral.integral_mono_interval (μ := volume) (f := F) (a := Y / 2) (b := Y - H)
        (c := Y / 2) (d := Y) le_rfl hlt.le (by linarith) (Filter.Eventually.of_forall hFnn) hint
    exact hmono.trans hwide'
  · have hsym : (∫ t in Y / 2..(Y - H), F t) = -(∫ t in (Y - H)..(Y / 2), F t) :=
      intervalIntegral.integral_symm (μ := volume) (f := F) (a := Y - H) (b := Y / 2)
    rw [hsym]
    have hnn : (0 : ℝ) ≤ ∫ t in (Y - H)..(Y / 2), F t :=
      intervalIntegral.integral_nonneg hge (fun t _ => hFnn t)
    linarith

end LeanLab.KumchevLiu2007.BlockSplit628
