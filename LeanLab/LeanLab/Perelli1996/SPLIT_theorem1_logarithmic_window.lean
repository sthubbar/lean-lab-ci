/-
The logarithmic-window mean square estimate is assembled from separate
 major-arc and minor-arc estimates on a common logarithmic scale.
-/
import LeanLab.Perelli1996.LogarithmicWindows

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical

/-- LEAF: Major-arc estimate on the logarithmic window. Once the window's
logarithmic exponent dominates the arc exponent, the major-arc square error
has the two logarithmic error terms used in the final balancing step. -/
theorem leaf_logarithmic_major_estimate (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ A D B : ℝ, 0 < A → 0 < D → 0 < B → B ≤ D →
      ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
        N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
        H ≤ N ^ (1 / (F.natDegree : ℝ)) →
        (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
        LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B ≤
          C * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) := by
  sorry

/-- LEAF: Minor-arc estimate on the same logarithmic window. When the two
Weyl exponents save the requested logarithmic power and the window exponent
is at least the arc exponent, the minor-arc square error has that saving. -/
theorem leaf_logarithmic_minor_estimate (F : ℤ[X]) (hF : Admissible F)
    (c : ℝ) (hc : 0 < c) (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B)
    (hexp :
      -(B - 4 * (F.natDegree : ℝ) ^ 2 - 16 * Section2.weylExponent F) /
        (8 * Section2.weylExponent F) ≤ -A)
    (hmass : -B / 2 + 1 ≤ -A) (hscale : B ≤ D) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      (∀ n ∈ win F N H, 0 ≤ Fv F n ∧ (Fv F n).toNat ≤ ⌊c * N⌋₊) →
      LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B ≤
        C * H * N ^ 2 * Real.log N ^ (-A) := by
  sorry

/-- Assembly of the logarithmic-window bound from the two arc estimates. -/
theorem theorem1_logarithmic_window_split (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, Delta F n ^ 2 ≤ K * H * N ^ 2 * Real.log N ^ (-A) := by
  classical
  obtain ⟨c, Nc, hc, hNc, hcut⟩ :=
    LeanLab.Perelli1996.Decomp88.leaf_cutoff F hF
  obtain ⟨d, hd, hmajor⟩ := leaf_logarithmic_major_estimate F hF c hc
  let k : ℝ := F.natDegree
  let W : ℝ := Section2.weylExponent F
  have hk : 1 ≤ k := by
    dsimp [k]
    exact_mod_cast hF.1
  have hW : 1 ≤ W := by
    dsimp [W, Section2.weylExponent]
    exact one_le_pow₀ (by norm_num)
  let B := 8 * W * (A + 2) + 4 * k ^ 2 + d + A + 1
  obtain ⟨hB, heM, heR, _, _, _⟩ := Section2.parameter_choice hA.le hd hk hW
  change 0 < B at hB
  change -2 * B + d ≤ -A at heM
  change -(B - 4 * k ^ 2 - 16 * W) / (8 * W) ≤ -A at heR
  have hmass : -B / 2 + 1 ≤ -A := by
    dsimp [B]
    have hWA : 0 ≤ W * A := mul_nonneg (by linarith) hA.le
    have hk2 : 0 ≤ k ^ 2 := sq_nonneg k
    nlinarith
  let D := max 1 B
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hscale : B ≤ D := le_max_right _ _
  obtain ⟨CM, NM, hCM, hNM, hM⟩ := hmajor A D B hA hD hB hscale
  obtain ⟨CR, NR, hCR, hNR, hR⟩ :=
    leaf_logarithmic_minor_estimate F hF c hc A D B hA hD hB heR hmass hscale
  refine ⟨D, 4 * CM + 2 * CR,
    max 3 (max (Real.exp 1) (max Nc (max NM NR))),
    hD, by positivity, le_max_left _ _, ?_⟩
  intro N H hN hlo hhi
  have hN3 : 3 ≤ N := (le_max_left 3 _).trans hN
  have hN0 : 0 < N := by linarith
  have hexpN : Real.exp 1 ≤ N :=
    (le_max_left (Real.exp 1) _).trans ((le_max_right 3 _).trans hN)
  have hNcN : Nc ≤ N := (le_max_left Nc _).trans
    ((le_max_right (Real.exp 1) _).trans ((le_max_right 3 _).trans hN))
  have hNMN : NM ≤ N := (le_max_left NM NR).trans ((le_max_right Nc _).trans
    ((le_max_right (Real.exp 1) _).trans ((le_max_right 3 _).trans hN)))
  have hNRN : NR ≤ N := (le_max_right NM NR).trans ((le_max_right Nc _).trans
    ((le_max_right (Real.exp 1) _).trans ((le_max_right 3 _).trans hN)))
  have hlog0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 1) hexpN
    simpa using h
  have hH0 : 0 < H := by
    have hp : 0 < N ^ (1 / (3 * (F.natDegree : ℝ))) * Real.log N ^ D :=
      mul_pos (Real.rpow_pos_of_pos hN0 _) (Real.rpow_pos_of_pos hlog0 _)
    exact hp.trans_le hlo
  have hcutN := hcut N H hNcN hH0.le hhi
  have hmajorN := hM N H hNMN hlo hhi hcutN
  have hminorN := hR N H hNRN hlo hhi hcutN
  have hpowM := Real.rpow_le_rpow_of_exponent_le hlog heM
  have hmain : LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B ≤
      2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by
    calc
      _ ≤ CM * H * N ^ 2 * (Real.log N ^ (-2 * B + d) + Real.log N ^ (-A)) :=
        hmajorN
      _ ≤ CM * H * N ^ 2 * (Real.log N ^ (-A) + Real.log N ^ (-A)) := by
        gcongr
      _ = 2 * CM * H * N ^ 2 * Real.log N ^ (-A) := by ring
  have hsplit := LeanLab.Perelli1996.Decomp88.leaf_split F ⌊c * N⌋₊ N H B
    (fun n hn => (hcutN n hn).2)
  calc
    _ ≤ 2 * LeanLab.Perelli1996.Decomp88.majorError F ⌊c * N⌋₊ N H B +
        2 * LeanLab.Perelli1996.Decomp88.minorError F ⌊c * N⌋₊ N H B := hsplit
    _ ≤ 2 * (2 * CM * H * N ^ 2 * Real.log N ^ (-A)) +
        2 * (CR * H * N ^ 2 * Real.log N ^ (-A)) := by gcongr
    _ = (4 * CM + 2 * CR) * H * N ^ 2 * Real.log N ^ (-A) := by ring

end LeanLab.Perelli1996.LogarithmicWindows
