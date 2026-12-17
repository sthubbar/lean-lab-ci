/-
P0088 page 10 Lemma 3.2 and pages 11 and 12 display 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoWrittenWindow858
import LeanLab.KumchevLiu2007.SPLIT_leaf_large_cutoff_right_half
import LeanLab.KumchevLiu2007.SPLIT_leaf_case3_block_right

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 10 Lemma 3.2, with a unit bounded first coefficient and
divisor bounded cofactor coefficient on the two clipped halves. -/
theorem type_two_lemma34_weighted_halves (A : ℝ) (hA : 0 < A) (p : ℕ) :
    (type_of% (leaf_lemma32_divisor_bounded A hA p)) ∧
    (type_of% (leaf_lemma32_tau_right A hA p)) := by
  obtain ⟨B0, C, hB0, hC, h⟩ := type_two_written_window p A hA
  have hX2 : (2 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hcard (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) (n : ℕ) (hn : n ≠ 0) :
      ‖w n‖ ≤ (n.divisors.card : ℝ) ^ p := by
    have hk : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩
    exact (hw n).trans (one_le_pow₀ (by exact_mod_cast hk))
  refine ⟨⟨B0, hB0, ?_⟩, ⟨B0, hB0, ?_⟩⟩
  · intro B hB ε hε
    refine ⟨C, Real.exp 3, hC, hX2, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir c d hc hd R hRlo hRhi
    have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX2.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 4) = windowY X ε / 2 by ring] using
      h B hB ε hε X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (windowY X ε / 4) R le_rfl
        (by linarith) hRlo hRhi c d (hcard c hc) (fun n _ => hd n)
  · intro B hB ε hε
    refine ⟨C, Real.exp 3, hC, hX2, ?_⟩
    intro X H hX hHlo hHhi α q a hcop hqlo hqhi hdir c d hc hd R hRlo hRhi
    have hY0 : 0 ≤ windowY X ε := Real.rpow_nonneg (by linarith [hX2.trans hX]) _
    simpa only [quadraticEnergy, show 2 * (windowY X ε / 2) = windowY X ε by ring] using
      h B hB ε hε X H hX hHlo hHhi α q a hcop hqlo hqhi hdir (windowY X ε / 2) R
        (by linarith) (by linarith) hRlo hRhi c d (hcard c hc) (fun n _ => hd n)

/-- P0088 page 10 Lemma 3.2 with both coefficients unit bounded on the two
clipped halves. This is the divisor exponent zero case. -/
theorem type_two_lemma34_unit_halves (A : ℝ) (hA : 0 < A) :
    (type_of% (leaf_lemma32_type_two A hA)) ∧ (type_of% (leaf_lemma32_type_two_right A hA)) := by
  simpa only [pow_zero] using type_two_lemma34_weighted_halves A hA 0

/-- P0088 page 10 Lemma 3.2 on the right half of the clipped square window.
Both coefficients may have any fixed divisor power bound. -/
theorem type_two_liu_zhan_right_clean (p : ℕ) (A : ℝ) (hA : 0 < A) :
    type_of% (Eq33RouteD.LargeRight1122.leaf_lemma32_liu_zhan p A hA) :=
  Eq33RouteD.LargeRight1122.leaf_lemma32_liu_zhan p A hA

end LeanLab.KumchevLiu2007.BlockSplit628
