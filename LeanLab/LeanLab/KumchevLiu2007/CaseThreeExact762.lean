/-
P0088 page 12, Case 3 of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34Case3General1122
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_general
import LeanLab.KumchevLiu2007.SPLIT_upper_half_bilinear_reindex

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 12, Case 3 of Lemma 3.4.
The finite restriction removal gives the exact earlier statement in product
coordinates. The first coefficient has norm at most one and the second
has norm at most the divisor count. The allowed additive error is unused. -/
theorem case_three_removal_clean762 :
    type_of% @Lemma34Case3General1122.leaf_case3_lemma33_general := by
  refine ⟨20, by norm_num, fun B hB => ⟨max 6 (Real.exp 3), by norm_num, ?_⟩⟩
  intro x y hx _hsqrt hy α z hz2 hz D _hD
  have hx6 : 6 ≤ x := (le_max_left _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hlog : 3 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hxpos).mpr ((le_max_right _ _).trans hx)
  obtain ⟨M, hMlo, hMhi, w, v, hw, hv, hE⟩ :=
    upper_half_case_three_general B x y z D α hB hx6 hlog hy hz2 hz
  have htau (n : ℕ) (hn : n ≠ 0) : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast (show 1 ≤ n.divisors.card from
      Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩)
  refine ⟨M, hMlo, hMhi, w, v, ?_, ?_, ?_⟩
  · exact fun n hn => (hw n).trans (Real.one_le_rpow (htau n hn) (by norm_num))
  · intro n hn
    refine (hv n).trans ?_
    calc
      (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n.divisors.card : ℝ) ^ (20 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (htau n hn) (by norm_num)
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let R := Finset.range (N + 1)
  let T := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let W (t : ℝ) (n : ℕ) := t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let χ (n : ℕ) : ℂ := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  have hP : 0 < Real.log x ^ B :=
    Real.rpow_pos_of_pos (by linarith) _
  have hT (m : ℕ) (hm : m ∈ T) : 0 < m := by
    exact_mod_cast hP.trans_le (hMlo.trans (Finset.mem_filter.mp hm).2.1)
  have hEeq :
      (∫ t in x..2 * x,
        ‖∑ n ∈ R.filter (W t),
          (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
            w d * v (n / d)) * χ n‖ ^ 2) =
      ∫ t in x..2 * x,
        ‖∑ m ∈ T, ∑ k ∈ R.filter (fun k => W t (m * k)), w m * v k * χ (m * k)‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hW (n : ℕ) (hn : W t n) : 0 < n ∧ n ≤ N := by
      obtain ⟨hn0, hnN⟩ := Prep1122KLLemma31Cases.window_n_bound hxpos hy ht.1 ht.2 n hn
      exact ⟨Nat.pos_of_ne_zero hn0, hnN⟩
    dsimp only
    rw [upper_half_bilinear_reindex T N w v χ (W t) hT hW]
    refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m
    constructor
    · intro hm
      obtain ⟨hd, hmM, hm2⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hd, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hm2.le)), hmM, hm2⟩⟩
    · intro hm
      obtain ⟨hd, hmT⟩ := Finset.mem_filter.mp hm
      exact Finset.mem_filter.mpr ⟨hd, (Finset.mem_filter.mp hmT).2⟩
  exact hE.trans ((mul_le_mul_of_nonneg_left hEeq.le (by positivity)).trans
    (le_add_of_nonneg_right (by positivity)))

end LeanLab.KumchevLiu2007.BlockSplit628
