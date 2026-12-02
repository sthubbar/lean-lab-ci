/-
Derived estimates for the character sum on P0088 pages 5 and 15.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.ThetaCommonEndpoint749
import LeanLab.KumchevLiu2007.SPLIT_thetaChi_short

namespace LeanLab.KumchevLiu2007.Split1122A12Corr

open LeanLab.KumchevLiu2007 Task556a
open scoped Classical

/-- The short interval character theorem in PP1993 page 45 display 6 implies
the full theta form of corrected A1.2 on P0088 pages 5 and 15. -/
theorem thetaChi_short_of_shortSW (hSW : LeanLab.Halupczok2012.Split398aMajor.ShortSW) :
    type_of% @thetaChi_short := by
  classical
  intro A hA B hB ε hε hε'
  obtain ⟨K, N, hK, hpsi⟩ := psi_subinterval_of_shortSW hSW A B (ε / 4) hA hB (by positivity)
  obtain ⟨T, M, hT, htail⟩ := vonMangoldt_prime_tail A hA ε hε hε'
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (common_end_window_power ε hε hε')
  refine ⟨K + T, max (max R N) (max M 512), by positivity, ?_⟩
  intro X hX q hq hqX χ u v hu huv hv
  have hRN := (le_max_left _ _).trans hX
  have hM5 := (le_max_right _ _).trans hX
  have h512 : 512 ≤ X := (le_max_right _ _).trans hM5
  have hstart := window_start_ge ε hε hε' X h512
  have hu0 : 0 < u := by linarith
  have hv0 : 0 ≤ v := by linarith
  have hY : 1 ≤ windowY X ε := Real.one_le_rpow (by linarith) (by positivity)
  let S := (Finset.range (⌊X⌋₊ + 1)).filter (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) < v)
  let f := fun m : ℕ => ((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) * χ m
  let g := fun m : ℕ => if m.Prime then χ m * ((Real.log (m : ℝ) : ℝ) : ℂ) else 0
  let d : ℂ := if χ = 1 then 1 else 0
  have hp : ‖∑ m ∈ S, (f m - d)‖ ≤ K * windowY X ε * Real.log X ^ (-A) := by
    dsimp only [S]
    rw [filter_eq_Ico X u v hu0.le hv]
    exact hpsi X _ ((le_max_right _ _).trans hRN) hY (hR X ((le_max_left _ _).trans hRN))
      q hq hqX χ _ _ (Nat.one_le_ceil_iff.mpr hu0) (Nat.ceil_mono huv)
      (hu.trans (Nat.le_ceil u)) ((Nat.ceil_lt_add_one hv0).le.trans (by linarith))
  have ht : ‖∑ m ∈ S, (f m - g m)‖ ≤ T * windowY X ε * Real.log X ^ (-A) :=
    htail X ((le_max_left _ _).trans hM5) q hq χ u v hu huv hv
  change ‖∑ m ∈ S, (g m - d)‖ ≤ _
  have he : (∑ m ∈ S, (g m - d)) =
      (∑ m ∈ S, (f m - d)) - (∑ m ∈ S, (f m - g m)) := by
    simp only [Finset.sum_sub_distrib]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hp ht).trans_eq (by ring))

end LeanLab.KumchevLiu2007.Split1122A12Corr
