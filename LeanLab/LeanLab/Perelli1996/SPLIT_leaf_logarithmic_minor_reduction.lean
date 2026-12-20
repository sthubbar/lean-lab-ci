/-
Split of the logarithmic-window minor-arc reduction into a Parseval
reduction, a Weyl localization estimate, a Farey short-interval cover,
and the logarithmic Farey order growth estimate.
-/
import LeanLab.Perelli1996.SPLIT_leaf_logarithmic_minor_estimate

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- LEAF: Parseval reduction for the minor arcs.  Given a nonnegative uniform
bound `U` on the kernel moment over the minor arcs, the minor-arc square error
is at most `C * N * log N * U` for large `N`. -/
theorem leaf_lmr_parseval_reduction (F : ℤ[X]) (c : ℝ) (hc : 0 < c) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H B U : ℝ, N₀ ≤ N →
      0 ≤ U →
      (∀ n ∈ win F N H, 0 ≤ Fv F n) →
      (∀ ξ ∈ minorArcs N B, kernelMoment F ⌊c * N⌋₊ N H B ξ ≤ U) →
      minorError F ⌊c * N⌋₊ N H B ≤ C * N * Real.log N * U := by
  sorry

/-- LEAF: logarithmic-window Weyl localization.  From the Weyl lemma, the
kernel moment over the minor arcs is controlled by the short-interval prime
mass and a residual logarithmic power at the secondary-arc scale. -/
theorem leaf_lmr_weyl_localization (F : ℤ[X]) (hF : Admissible F)
    (hW : Section2.WeylLemma F) (c : ℝ) (hc : 0 < c)
    (D B : ℝ) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ ξ ∈ minorArcs N B,
      kernelMoment F ⌊c * N⌋₊ N H B ξ ≤
        C * H * Real.log N ^ (B / 2) *
          shortMass ⌊c * N⌋₊ N B (fareyOrder F N H B) +
        C * H * N * Real.log N ^
          (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F) - 1) := by
  exact logwin_leaf_weyl_localization F hF hW c hc D B hD hB hscale

/-- LEAF: Farey covering of short intervals.  When the Farey order is at
least two, every short-interval prime mass is at most twice the local mass. -/
theorem leaf_lmr_farey_cover (M : ℕ) (N B Q : ℝ) (hQ : 2 ≤ Q) :
    shortMass M N B Q ≤ 2 * localMass M N B Q := by
  sorry

/-- LEAF: logarithmic-window Farey order growth.  On a logarithmic window
with `B ≤ D`, the smaller Farey order eventually dominates two. -/
theorem leaf_lmr_arc_parameters (F : ℤ[X]) (hF : Admissible F) (D B : ℝ)
    (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ N₀ : ℝ, 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      2 ≤ fareyOrder F N H B := by
  sorry

/-- Assembly of the logarithmic-window minor-arc reduction from the Parseval,
Weyl localization, Farey cover and order-growth leaves. -/
theorem leaf_logarithmic_minor_reduction_split (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      minorError F ⌊c * N⌋₊ N H B ≤
        C * H * N * Real.log N ^ (B / 2 + 1) * localMass ⌊c * N⌋₊ N B (fareyOrder F N H B) +
        C * H * N ^ 2 * Real.log N ^
          (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
            (8 * Section2.weylExponent F)) := by
  obtain ⟨CP, NP, hCP, hNP, hp⟩ := leaf_lmr_parseval_reduction F c hc
  obtain ⟨CW, NW, hCW, hNW, hw⟩ :=
    leaf_lmr_weyl_localization F hF (leaf_weyl F) c hc D B hD hB hscale
  obtain ⟨NG, hNG, hg⟩ := leaf_lmr_arc_parameters F hF D B hD hB hscale
  refine ⟨2 * CP * CW, max NP (max NW NG), by positivity,
    hNP.trans (le_max_left _ _), ?_⟩
  intro N H hN hHlo hHhi hcut
  have hNP' : NP ≤ N := (le_max_left _ _).trans hN
  have hNW' : NW ≤ N :=
    (le_max_left NW NG).trans ((le_max_right NP (max NW NG)).trans hN)
  have hNG' : NG ≤ N :=
    (le_max_right NW NG).trans ((le_max_right NP (max NW NG)).trans hN)
  have hN3 : 3 ≤ N := hNP.trans hNP'
  have hN0 : 0 < N := by linarith
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  let Q := fareyOrder F N H B
  let M := ⌊c * N⌋₊
  let E := -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
    (8 * Section2.weylExponent F)
  let U := 2 * CW * H * Real.log N ^ (B / 2) * localMass M N B Q +
    CW * H * N * Real.log N ^ (E - 1)
  have hm := localMass_nonneg M N B Q
  have hH0 : 0 < H := by
    have hp0 : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hL _)
    exact hp0.trans_le hHlo
  have hU : 0 ≤ U := by
    dsimp [U]
    positivity
  have hQ : 2 ≤ Q := hg N H hNG' hHlo
  have hcover := leaf_lmr_farey_cover M N B Q hQ
  have hinner : ∀ ξ ∈ minorArcs N B, kernelMoment F M N H B ξ ≤ U := by
    intro ξ hξ
    calc
      kernelMoment F M N H B ξ
          ≤ CW * H * Real.log N ^ (B / 2) * shortMass M N B Q +
              CW * H * N * Real.log N ^ (E - 1) :=
            hw N H hNW' hHlo hHhi ξ hξ
      _ ≤ CW * H * Real.log N ^ (B / 2) * (2 * localMass M N B Q) +
              CW * H * N * Real.log N ^ (E - 1) := by gcongr
      _ = U := by dsimp [U, Q, M]; ring
  have hp' := hp N H B U hNP' hU (fun n hn => (hcut n hn).1) hinner
  calc
    minorError F M N H B
        ≤ CP * N * Real.log N * U := hp'
    _ = 2 * CP * CW * H * N * Real.log N ^ (B / 2 + 1) * localMass M N B Q +
          CP * CW * H * N ^ 2 * Real.log N ^ E := by
        dsimp [U]
        rw [Real.rpow_add hL, Real.rpow_one,
          show Real.log N ^ E = Real.log N * Real.log N ^ (E - 1) by
            calc
              _ = Real.log N ^ (1 + (E - 1)) := by congr 1; ring
              _ = _ := by rw [Real.rpow_add hL, Real.rpow_one]]
        ring
    _ ≤ 2 * CP * CW * H * N * Real.log N ^ (B / 2 + 1) * localMass M N B Q +
          2 * CP * CW * H * N ^ 2 * Real.log N ^ E := by
        have hcoef : CP * CW ≤ 2 * CP * CW := by nlinarith [mul_pos hCP hCW]
        have h0 : 0 ≤ H * N ^ 2 * Real.log N ^ E := by positivity
        gcongr

end LeanLab.Perelli1996.LogarithmicWindows
