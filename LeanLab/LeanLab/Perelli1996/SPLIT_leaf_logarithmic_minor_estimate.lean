/-
Split of the logarithmic-window minor-arc estimate into the character
remainder square-integral estimate, the local mass bound, and the
minor-arc reduction.  The assembly combines the three leaves with the
logarithmic exponent comparisons.
-/
import LeanLab.Perelli1996.SPLIT_theorem1_logarithmic_window

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical
open MeasureTheory LeanLab.Perelli1996.Decomp88 LeanLab.Perelli1996.Decomp103

/-- LEAF: character-remainder square-integral estimate on the logarithmic
window.  For every modulus up to the smaller Farey order and every reduced
residue, the squared norm of the character remainder over the punctured arc
is bounded by a constant times `N` times `(log N) ^ (-B)`. -/
theorem leaf_logarithmic_character_remainder (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B) := by
  sorry

/-- LEAF: local mass bound on the logarithmic window.  Given the character
remainder square-integral estimate, the supremum of the squared prime sums
over the punctured Farey arcs is bounded by `N` times `(log N) ^ (-B)`. -/
theorem leaf_logarithmic_local_mass (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (D B : ℝ) (hD : 0 < D) (hB : 0 < B) (hscale : B ≤ D)
    (hR : ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∀ q : ℕ, 0 < q → (q : ℝ) ≤ fareyOrder F N H B →
      ∀ a : ℤ, Nat.Coprime a.natAbs q →
      (∫ η in (-(1 / ((q : ℝ) * fareyOrder F N H B)))..
        (1 / ((q : ℝ) * fareyOrder F N H B)),
        ‖characterRemainder ⌊c * N⌋₊ q a η‖ ^ 2) ≤ C * N * Real.log N ^ (-B)) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      localMass ⌊c * N⌋₊ N B (fareyOrder F N H B) ≤ C * N * Real.log N ^ (-B) := by
  sorry

/-- LEAF: minor-arc reduction on the logarithmic window.  Parseval, Weyl
localization and the Farey cover bound the minor-arc square error by a
local mass term and the residual logarithmic power. -/
theorem leaf_logarithmic_minor_reduction (F : ℤ[X]) (hF : Admissible F)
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
  sorry

/-- The logarithmic-window minor-arc estimate assembled from the three
leaves. -/
theorem leaf_logarithmic_minor_estimate_split (F : ℤ[X]) (hF : Admissible F) (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B) (hexp : -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) / (8 * Section2.weylExponent F) ≤ -A) (hmass : -B / 2 + 1 ≤ -A) (hscale : B ≤ D) : ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N → N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H → H ≤ N ^ (1 / (F.natDegree : ℝ)) → (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) → LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B ≤ C * H * N ^ 2 * Real.log N ^ (-A) := by
  classical
  have _ : 0 < A := hA
  obtain ⟨C0, N0, hC0, hN0, hchar⟩ :=
    leaf_logarithmic_character_remainder F hF c hc D B hD hB
  obtain ⟨CL, NL, hCL, hNL, hloc⟩ :=
    leaf_logarithmic_local_mass F hF c hc D B hD hB hscale ⟨C0, N0, hC0, hN0, hchar⟩
  obtain ⟨CR, NR, hCR, hNR, hred⟩ :=
    leaf_logarithmic_minor_reduction F hF c hc D B hD hB hscale
  refine ⟨CR * (CL + 1), max (Real.exp 1) (max NR NL), by positivity, ?_, ?_⟩
  · exact hNR.trans ((le_max_left NR NL).trans (le_max_right (Real.exp 1) (max NR NL)))
  · intro N H hN hHlo hHhi hcut
    have hNR' : NR ≤ N :=
      (le_max_left NR NL).trans ((le_max_right (Real.exp 1) (max NR NL)).trans hN)
    have hNL' : NL ≤ N :=
      (le_max_right NR NL).trans ((le_max_right (Real.exp 1) (max NR NL)).trans hN)
    have hNe : Real.exp 1 ≤ N :=
      (le_max_left (Real.exp 1) (max NR NL)).trans hN
    have hN3 : 3 ≤ N := hNR.trans hNR'
    have hN0' : 0 < N := by linarith
    have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
    have hH0 : 0 < H := by
      have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
        mul_pos (Real.rpow_pos_of_pos hN0' _) (Real.rpow_pos_of_pos hlog0 _)
      exact hp.trans_le hHlo
    have hlog : 1 ≤ Real.log N := by
      have h := Real.log_le_log (Real.exp_pos 1) hNe
      simpa using h
    have hredN := hred N H hNR' hHlo hHhi hcut
    have hlocN := hloc N H hNL' hHlo hHhi
    have hpowR := Real.rpow_le_rpow_of_exponent_le hlog hexp
    have hpowL := Real.rpow_le_rpow_of_exponent_le hlog hmass
    calc
      LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B
          ≤ CR * H * N * Real.log N ^ (B / 2 + 1) *
              LeanLab.Perelli1996.Decomp88.localMass ⌊c * N⌋₊ N B
                (LeanLab.Perelli1996.Decomp88.fareyOrder F N H B) +
            CR * H * N ^ 2 * Real.log N ^
              (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
                (8 * Section2.weylExponent F)) := hredN
      _ ≤ CR * H * N * Real.log N ^ (B / 2 + 1) *
            (CL * N * Real.log N ^ (-B)) +
          CR * H * N ^ 2 * Real.log N ^
            (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F)) := by gcongr
      _ = CR * CL * H * N ^ 2 * Real.log N ^ (-B / 2 + 1) +
          CR * H * N ^ 2 * Real.log N ^
            (-(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
              (8 * Section2.weylExponent F)) := by
        rw [show CR * H * N * Real.log N ^ (B / 2 + 1) *
              (CL * N * Real.log N ^ (-B)) =
            CR * CL * H * N ^ 2 *
              (Real.log N ^ (B / 2 + 1) * Real.log N ^ (-B)) by ring]
        rw [← Real.rpow_add hlog0]
        congr 3
        ring
      _ ≤ CR * CL * H * N ^ 2 * Real.log N ^ (-A) +
          CR * H * N ^ 2 * Real.log N ^ (-A) := by gcongr
      _ = CR * (CL + 1) * H * N ^ 2 * Real.log N ^ (-A) := by ring

end LeanLab.Perelli1996.LogarithmicWindows
