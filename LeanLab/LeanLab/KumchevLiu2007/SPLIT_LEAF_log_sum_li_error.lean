/-
Split of the sealed elementary comparison between a reciprocal-logarithm
sum and its integral.  One leaf gives a uniform discrepancy bound and the
other shows that the window envelope eventually dominates that bound.
-/
import LeanLab.KumchevLiu2007.SPLIT_LEAF_siegel_walfisz_subinterval

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: Step 1, compare the sum and integral at one real endpoint.
The absolute discrepancy is at most four for every real w.  For w at most
two both sides are zero; for w above two, monotonicity of 1 / log controls
both the integer-endpoint discrepancy and the partial last interval. -/
theorem LEAF_log_sum_li_uniform (w : ℝ) :
    |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4 := by
  classical
  by_cases hw : w ≤ 2
  · have hN : ⌈w⌉₊ ≤ 2 := Nat.ceil_le.mpr hw
    have hsum : (∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      have hn2 : n < 2 := lt_of_lt_of_le (Finset.mem_range.mp hn) hN
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have hint : (∫ t in Set.Ioc 2 w, 1 / Real.log t) = 0 := by
      rw [Set.Ioc_eq_empty_of_le hw]
      simp
    rw [hsum, hint]
    norm_num
  · have hw2 : 2 < w := lt_of_not_ge hw
    let g : ℝ → ℝ := fun t => 1 / Real.log t
    let N : ℕ := ⌈w⌉₊
    change |(∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ))
      - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ 4
    have hN3 : 3 ≤ N := by
      have h : 2 < N := by
        dsimp [N]
        exact Nat.lt_ceil.mpr hw2
      omega
    have hNceil : ((N - 1 : ℕ) : ℝ) < w ∧ w ≤ (N : ℝ) := by
      have h := (Nat.ceil_eq_iff (a := w) (n := ⌈w⌉₊) (by omega)).mp rfl
      simpa [N] using h
    set b : ℝ := ((N - 1 : ℕ) : ℝ) with hbdef
    have hb2 : 2 ≤ b := by
      dsimp [b]
      exact_mod_cast (by omega : 2 ≤ N - 1)
    have hbw : b ≤ w := le_of_lt hNceil.1
    have hwN : w ≤ (N : ℝ) := hNceil.2
    have hbN : b + 1 = (N : ℝ) := by
      dsimp [b]
      exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N))
    have hanti : AntitoneOn g (Set.Icc 2 w) := by
      intro x hx y hy hxy
      simp only [Set.mem_Icc] at hx hy
      have hx0 : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
      have hxy' : Real.log x ≤ Real.log y := Real.log_le_log (by linarith [hx.1]) hxy
      exact one_div_le_one_div_of_le hx0 hxy'
    have hcont : ContinuousOn g (Set.Icc 2 w) := by
      have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc 2 w) :=
        Real.continuousOn_log.mono (fun t ht => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [ht.1])
      exact continuousOn_const.div hlogc (fun t ht => (Real.log_pos (by linarith [ht.1])).ne')
    have hanti2b : AntitoneOn g (Set.Icc (2:ℝ) b) :=
      hanti.mono (Set.Icc_subset_Icc le_rfl hbw)
    have hcont2b : ContinuousOn g (Set.Icc 2 b) :=
      hcont.mono (Set.Icc_subset_Icc le_rfl hbw)
    have hcontbw : ContinuousOn g (Set.Icc b w) :=
      hcont.mono (Set.Icc_subset_Icc hb2 le_rfl)
    have hint2b : IntervalIntegrable g volume 2 b :=
      ContinuousOn.intervalIntegrable_of_Icc hb2 hcont2b
    have hintbw : IntervalIntegrable g volume b w :=
      ContinuousOn.intervalIntegrable_of_Icc hbw hcontbw
    have hIsplit : (∫ t in Set.Ioc 2 w, 1 / Real.log t) =
        (∫ t in (2:ℝ)..b, g t) + ∫ t in b..w, g t := by
      change (∫ t in Set.Ioc 2 w, g t) = _
      rw [← intervalIntegral.integral_of_le (le_of_lt hw2)]
      exact (intervalIntegral.integral_add_adjacent_intervals hint2b hintbw).symm
    have hf00 : (∑ n ∈ (Finset.Ico 0 2 : Finset ℕ), 1 / Real.log (n : ℝ)) = 0 := by
      have : (Finset.Ico 0 2 : Finset ℕ) = ({0, 1} : Finset ℕ) := by decide
      rw [this]
      simp
    have hSrange : (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) =
        ∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ) := by
      have hsplit := Finset.sum_Ico_consecutive
        (fun n : ℕ => 1 / Real.log (n : ℝ)) (by omega : 0 ≤ 2) (by omega : 2 ≤ N)
      calc (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ))
          = ∑ n ∈ Finset.Ico 0 N, 1 / Real.log (n : ℝ) := by rw [Nat.Ico_zero_eq_range]
        _ = (∑ n ∈ (Finset.Ico 0 2 : Finset ℕ), 1 / Real.log (n : ℝ)) +
              ∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ) := hsplit.symm
        _ = ∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ) := by rw [hf00, zero_add]
    have hSsplit : (∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ)) =
        (∑ n ∈ Finset.Ico 2 (N - 1), 1 / Real.log (n : ℝ)) +
          1 / Real.log ((N - 1 : ℕ) : ℝ) := by
      have hs := Finset.sum_Ico_succ_top (a := 2) (b := N - 1) (by omega : 2 ≤ N - 1)
        (fun n : ℕ => 1 / Real.log (n : ℝ))
      rwa [show N - 1 + 1 = N by omega] at hs
    have htail_le : (∫ t in b..w, g t) ≤ 1 / Real.log ((N - 1 : ℕ) : ℝ) := by
      have hmono : (∫ t in b..w, g t) ≤ ∫ t in b..w, (fun _ : ℝ => g b) t := by
        apply intervalIntegral.integral_mono_on hbw hintbw intervalIntegrable_const
        intro t ht
        have ht2 : 2 ≤ t := le_trans hb2 ht.1
        exact hanti ⟨hb2, hbw⟩ ⟨ht2, ht.2⟩ ht.1
      have hconst : (∫ t in b..w, (fun _ : ℝ => g b) t) = (w - b) * g b := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
      have hgb_nonneg : 0 ≤ g b :=
        div_nonneg zero_le_one (Real.log_pos (by linarith [hb2])).le
      calc (∫ t in b..w, g t) ≤ (w - b) * g b := by rw [← hconst]; exact hmono
        _ ≤ 1 * g b := by
          apply mul_le_mul_of_nonneg_right _ hgb_nonneg
          linarith [hwN, hbN]
        _ = 1 / Real.log ((N - 1 : ℕ) : ℝ) := by
          simp [g, b]
    have hint_le_sum : (∫ t in (2:ℝ)..b, g t) ≤
        ∑ n ∈ Finset.Ico 2 (N - 1), 1 / Real.log (n : ℝ) := by
      have h := AntitoneOn.integral_le_sum_Ico (a := 2) (b := N - 1)
        (by omega : 2 ≤ N - 1) (f := g) hanti2b
      simpa [b, g] using h
    have hI_le_S : (∫ t in Set.Ioc 2 w, 1 / Real.log t) ≤
        ∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ) := by
      rw [hIsplit, hSrange, hSsplit]
      exact add_le_add hint_le_sum htail_le
    have hS_decomp : (∑ n ∈ Finset.Ico 2 N, 1 / Real.log (n : ℝ)) =
        (1 / Real.log 2) + ∑ i ∈ Finset.Ico 2 (N - 1), 1 / Real.log (((i + 1 : ℕ) : ℝ)) := by
      have hins : Finset.Ico 2 N = insert 2 (Finset.Ico 3 N) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp)]
      congr 1
      refine Finset.sum_bij (fun (x : ℕ) (_ : x ∈ Finset.Ico 3 N) => x - 1) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_Ico] at hx ⊢
        omega
      · intro x hx y hy hxy
        simp only [Finset.mem_Ico] at hx hy
        omega
      · intro y hy
        simp only [Finset.mem_Ico] at hy
        refine ⟨y + 1, ?_, by omega⟩
        simp only [Finset.mem_Ico]
        omega
      · intro x hx
        simp only [Finset.mem_Ico] at hx
        have : x - 1 + 1 = x := by omega
        rw [this]
    have hsum_le_int : (∑ i ∈ Finset.Ico 2 (N - 1), 1 / Real.log (((i + 1 : ℕ) : ℝ))) ≤
        ∫ t in (2:ℝ)..b, g t := by
      have h := AntitoneOn.sum_le_integral_Ico (a := 2) (b := N - 1)
        (by omega : 2 ≤ N - 1) (f := g) hanti2b
      simpa [b, g] using h
    have htail_nonneg : 0 ≤ ∫ t in b..w, g t := by
      apply intervalIntegral.integral_nonneg hbw
      intro t ht
      exact div_nonneg zero_le_one (Real.log_pos (by linarith [hb2, ht.1])).le
    have hS_le : (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) ≤
        (1 / Real.log 2) + ∫ t in Set.Ioc 2 w, 1 / Real.log t := by
      rw [hSrange, hS_decomp, hIsplit]
      linarith [hsum_le_int, htail_nonneg]
    have hf2 : (1 / Real.log 2) ≤ 4 := by
      have hlog2 : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [div_le_iff₀ hlog2]
      linarith [Real.log_two_gt_d9]
    have h1 : (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) -
        ∫ t in Set.Ioc 2 w, 1 / Real.log t ≤ 4 := by
      linarith [hS_le, hf2]
    have h2 : 0 ≤ (∑ n ∈ Finset.range N, 1 / Real.log (n : ℝ)) -
        ∫ t in Set.Ioc 2 w, 1 / Real.log t := by
      linarith [hI_le_S]
    exact abs_le.mpr ⟨by linarith [h2], by linarith [h1]⟩

/-- LEAF: Step 2, show that the window envelope eventually dominates the
fixed discrepancy.  For positive A and ε there is a threshold above which
four is at most windowY X ε times (log X)^(-A). -/
theorem LEAF_log_sum_li_envelope (A : ℝ) (hA : 0 < A) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₂ : ℝ, ∀ X : ℝ, X₂ ≤ X →
      (4 : ℝ) ≤ windowY X ε * (Real.log X) ^ (-A) := by
  have hθ : 0 < (7 / 12 + ε / 2 : ℝ) := by positivity
  have hlittle := (isLittleO_log_rpow_rpow_atTop A hθ).bound (show (0:ℝ) < 1 / 5 by norm_num)
  have hev : ∀ᶠ X in Filter.atTop,
      ‖Real.log X ^ A‖ ≤ (1 / 5) * ‖X ^ (7 / 12 + ε / 2 : ℝ)‖ ∧ 1 ≤ X :=
    hlittle.and (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max X1 (Real.exp 1), fun X hX => ?_⟩
  have hX1le : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hXexp : Real.exp 1 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hle, hXge1⟩ := hX1 X hX1le
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXexp
  have hlogpos : 0 < Real.log X := by
    have hlog1 : (1 : ℝ) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos 1) hXexp
      rwa [Real.log_exp] at this
    exact lt_of_lt_of_le zero_lt_one hlog1
  have hlog_nonneg : 0 ≤ Real.log X := hlogpos.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at hle
  have hXθpos : 0 < X ^ (7 / 12 + ε / 2 : ℝ) := Real.rpow_pos_of_pos hXpos _
  have hmul : (Real.log X) ^ A * (Real.log X) ^ (-A) = 1 := by
    rw [← Real.rpow_add hlogpos]
    have : A + -A = 0 := by ring
    rw [this, Real.rpow_zero]
  have h4A : (4 : ℝ) * (Real.log X) ^ A ≤ X ^ (7 / 12 + ε / 2 : ℝ) := by
    nlinarith [hle, hXθpos]
  calc (4 : ℝ) = 4 * ((Real.log X) ^ A * (Real.log X) ^ (-A)) := by rw [hmul, mul_one]
    _ = (4 * (Real.log X) ^ A) * (Real.log X) ^ (-A) := by ring
    _ ≤ X ^ (7 / 12 + ε / 2 : ℝ) * (Real.log X) ^ (-A) :=
        mul_le_mul_of_nonneg_right h4A (Real.rpow_nonneg hlog_nonneg _)
    _ = windowY X ε * (Real.log X) ^ (-A) := by rw [windowY]

/-- Exact sealed statement, assembled from the two leaves above. -/
theorem LEAF_log_sum_li_error_split (A : ℝ) (hA : 0 < A) (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) : ∃ C₂ X₂ : ℝ, 0 < C₂ ∧ ∀ X : ℝ, X₂ ≤ X → ∀ (w : ℝ), X - windowY X ε ≤ w → w ≤ X → |(∑ n ∈ Finset.range ⌈w⌉₊, 1 / Real.log (n : ℝ)) - ∫ t in Set.Ioc 2 w, 1 / Real.log t| ≤ C₂ * windowY X ε * (Real.log X) ^ (-A) := by
  obtain ⟨X₂, hX₂⟩ := LEAF_log_sum_li_envelope A hA ε hε
  refine ⟨1, X₂, zero_lt_one, ?_⟩
  intro X hX w _ _
  simpa only [one_mul, mul_assoc] using
    (LEAF_log_sum_li_uniform w).trans (hX₂ X hX)

end LeanLab.KumchevLiu2007.Task768e
