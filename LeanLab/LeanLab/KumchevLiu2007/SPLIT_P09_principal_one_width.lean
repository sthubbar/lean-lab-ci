import LeanLab.KumchevLiu2007.SPLIT_P09_nonprincipal_one_width

/-!
Kumchev and Liu 2007, P0088 page 5 hypothesis A2.2 and page 15.
Single-window reduction for the centered principal distinct semiprime term.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF. CITED. P0088 page 5 hypothesis A2.2 and page 15.
Use the principal mean square at the single relative width equal to
exp of one over the cutoff minus one. Subtract the prime term from both
the indicator and the model. The remaining integral is the principal
model for the semiprime contribution. The cutoff boundary and the
equal-factor diagonal contribute bounded counts in each window.
https://arxiv.org/abs/0801.0130 -/
theorem leaf_P09_principal_one_width (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ K X0 : ℝ, 0 < K ∧ ∀ X : ℝ, X0 ≤ X →
      let Y := windowY X ε
      let P := Real.log X ^ B
      let T := highCutoff Y P
      relativeSquareEnergy Y (Real.exp (1 / T) - 1)
        (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
        K * (Y / T) ^ 2 * P ^ (-4 : ℤ) := by
  sorry

/-- P0088 page 5 hypothesis A2.2 and page 15. The sealed estimate follows
from the principal one-width input and the logarithmic window leaves.
CONDITIONAL ON those inputs. -/
theorem p09_principal_energy_of_one_width (B ε : ℝ)
    (hB : 0 < B) (hBig : 1 / 2 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ δ : ℝ, 0 < δ → windowY X ε ^ (3 / 5 : ℝ) ≤ δ * windowY X ε →
        δ ≤ W / windowY X ε →
        relativeSquareEnergy (windowY X ε) δ
          (fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨K, XK, hK, hfixed⟩ := leaf_P09_principal_one_width B ε hB hε hε'
  obtain ⟨C, hC, henergy⟩ := p09_energy_from_one_width K hK
  obtain ⟨XS, hscalar⟩ := Filter.eventually_atTop.mp (p09_scalar_conditions B ε hB hε)
  obtain ⟨XM, hmodel⟩ := eventual_semiprime_model_norm_bound B ε hB hε hε'
  refine ⟨C, max XK (max XS XM), hC, ?_⟩
  intro X hX W hW _ δ hδ _ hδhi
  have hX' := (le_max_right XK (max XS XM)).trans hX
  obtain ⟨hY, hP, hT, hPT, hTN, hbudget⟩ := hscalar X ((le_max_left _ _).trans hX')
  let c : ℕ → ℂ := fun m => (if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m) - ((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)
  have hc (m : ℕ) (hm : m ∈ squareWindow (windowY X ε)) : ‖c m‖ ≤ 4 := by
    have hw : ‖(if IsSquare m then 0 else blockSquareSemiprimeWeight X B ε m)‖ ≤ 1 := by
      unfold blockSquareSemiprimeWeight
      split_ifs <;> simp
    have hf : ‖((f2Weight (Task506b.z0 X B ε) (m : ℝ) -
          1 / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ 3 :=
      hmodel X ((le_max_right _ _).trans hX') m hm
    exact (norm_sub_le _ _).trans (by linarith)
  exact henergy hY hP hT hPT hTN hδ hδhi (hbudget W hW) c hc
    (hfixed X ((le_max_left _ _).trans hX))

end LeanLab.KumchevLiu2007.BlockSplit628
