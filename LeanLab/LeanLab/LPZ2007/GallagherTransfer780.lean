import LeanLab.Romanov.GallagherBridge
import LeanLab.LPZ2007.Elementary

/-!
Gallagher 1975 page 125, Theorem 2, as quoted on P0045 page 1.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Filter
/-- P0045 page 1 and Gallagher 1975 pages 125 and 132.
Replacing the integer binary logarithm in the main term by the real
binary logarithm changes a uniform constant A to its absolute value plus one. -/
theorem gallagherAsymp_of_integer_log780
    (h : ∃ A : ℝ, ∀ k : ℕ, 2 ≤ k → ∃ Nk : ℕ, ∀ N : ℕ, Nk ≤ N → Even N →
      |(rpp k N N : ℝ) - 2 * N * (Nat.log 2 N : ℝ) ^ k / Real.log N ^ 2| ≤
        A * (Real.log k ^ 2 / k) * (2 * N * (Nat.log 2 N : ℝ) ^ k / Real.log N ^ 2)) :
    GallagherAsymp := by
  obtain ⟨A, hA⟩ := h
  refine ⟨|A| + 1, fun k hk => ?_⟩
  obtain ⟨Nk, hNk⟩ := hA k hk
  let η := Real.log k ^ 2 / k
  have hkR : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hη : 0 < η := by dsimp [η]; positivity [Real.log_pos hkR]
  have hlim : Tendsto (fun N : ℕ => ((Nat.log 2 N : ℝ) / Lg N) ^ k) atTop (nhds 1) := by
    have hlog := (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have hrat := tendsto_nat_floor_div_atTop.comp hlog
    have hf (N : ℕ) : ⌊Real.logb 2 (N : ℝ)⌋₊ = Nat.log 2 N := Real.natFloor_logb_natCast 2 N
    simpa only [Function.comp_def, Lg, hf, one_pow] using hrat.pow k
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hlim.eventually
    (lt_mem_nhds (show 1 - η < 1 by linarith)))
  refine ⟨max 2 (max Nk N0), fun N hNe hN => ?_⟩
  have hbig := (le_max_right 2 (max Nk N0)).trans hN
  have hN2 := (le_max_left 2 (max Nk N0)).trans hN
  have hNR : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hL : 0 < Lg N := Real.logb_pos (by norm_num) hNR
  let q := (Nat.log 2 N : ℝ) / Lg N
  have hq : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) hL.le
  have hq1 : q ≤ 1 := (div_le_one hL).mpr (Real.natLog_le_logb N 2)
  have hqk : q ^ k ≤ 1 := pow_le_one₀ hq hq1
  have hsmall : 1 - η < q ^ k := hN0 N ((le_max_right _ _).trans hbig)
  let m := 2 * N * Lg N ^ k / Real.log N ^ 2
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have heq : 2 * N * (Nat.log 2 N : ℝ) ^ k / Real.log N ^ 2 = q ^ k * m := by
    dsimp [q, m]
    rw [div_pow]
    field_simp
  have hsource := hNk N ((le_max_left _ _).trans hbig) hNe
  rw [heq] at hsource
  change |(rpp k N N : ℝ) - q ^ k * m| ≤ A * η * (q ^ k * m) at hsource
  change |(rpp k N N : ℝ) - m| ≤ (|A| + 1) * η * m
  have hqm : q ^ k * m ≤ m := mul_le_of_le_one_left hm hqk
  have hma : A * η * (q ^ k * m) ≤ |A| * η * m :=
    mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self A) hη.le) hqm (by positivity) (by positivity)
  have hdiff : |q ^ k * m - m| ≤ η * m := by
    rw [abs_of_nonpos (sub_nonpos.mpr hqm)]
    nlinarith only [mul_le_mul_of_nonneg_right hsmall.le hm]
  exact (abs_sub_le _ (q ^ k * m) _).trans (by linarith only [hsource, hma, hdiff])

/-- Gallagher 1975 pages 125 and 139 to 141. The large parameter case of
display 6 implies the exact Gallagher statement quoted on P0045 page 1. -/
theorem gallagherAsymp_of_display6Large780 (h : LeanLab.Linnik.U7206.Display6Large) :
    GallagherAsymp := by
  apply gallagherAsymp_of_integer_log780
  obtain ⟨A, hA⟩ := LeanLab.Romanov.gallagher_theorem2_of_large h
  refine ⟨A, fun k hk => ?_⟩
  obtain ⟨Nk, hNk⟩ := hA k hk
  refine ⟨Nk, fun N hN he => ?_⟩
  have hcount : rpp k N N = LeanLab.Linnik.Gallagher1975Thm2.rpp k N := by
    unfold rpp LeanLab.Linnik.Gallagher1975Thm2.rpp Lg
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natFloor_logb_natCast]
  rw [hcount]
  exact hNk N hN he

end LeanLab.LPZ2007
