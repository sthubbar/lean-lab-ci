import LeanLab.BHP1997.DecompF9994

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

private lemma window_norm_sum_sq_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖ ^ 2 =
      (∑ i ∈ s, ‖f i‖ ^ 2) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, (f i * (starRingEnd ℂ) (f j)).re := by
  classical
  have full : ‖∑ i ∈ s, f i‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (f i * (starRingEnd ℂ) (f j)).re := by
    rw [Complex.sq_norm]
    have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ s, f i))
    simp only [Complex.ofReal_re] at h
    rw [← h]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
  rw [full, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_erase_add _ _ hi]
  have h : (f i * (starRingEnd ℂ) (f i)).re = ‖f i‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
      congrArg Complex.re (Complex.mul_conj (f i))
  rw [h, add_comm]

private lemma window_ite_intervalIntegrable {P : ℝ → Prop} [DecidablePred P]
    (hP : MeasurableSet {u | P u}) (r A B : ℝ) :
    IntervalIntegrable (fun u => if P u then r else 0) volume A B := by
  have hmeas : Measurable (fun u => if P u then r else 0) :=
    Measurable.ite hP measurable_const measurable_const
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas.aestronglyMeasurable ‖r‖
    (Filter.Eventually.of_forall fun u => ?_)
  split_ifs <;> simp

/-- LEAF Expand the squared norm of the finite window sum and integrate term by term.
The diagonal consists of equal-index terms, while the second sum ranges over ordered
pairs of distinct indices. This is an identity for every finite coefficient family. -/
theorem LEAF_g_piece_window_integral_diagonal_identity
    (S : Finset ℕ) (c : ℕ → ℂ) (z A B : ℝ) :
    (∫ u in A..B, ‖∑ m ∈ S.filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) =
      (∑ m ∈ S, ∫ u in A..B,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) +
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m), ∫ u in A..B,
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re
        else 0 := by
  classical
  let P : ℝ → ℕ → Prop := fun u m => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z
  have hP (m : ℕ) : MeasurableSet {u : ℝ | P u m} := by
    exact (measurableSet_le measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add (measurable_id.mul_const z)))
  have hPand (m n : ℕ) : MeasurableSet {u : ℝ | P u m ∧ P u n} := by
    change MeasurableSet ({u : ℝ | P u m} ∩ {u : ℝ | P u n})
    exact (hP m).inter (hP n)
  have hpoint (u : ℝ) :
      ‖∑ m ∈ S.filter (P u), c m‖ ^ 2 =
        (∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) +
        ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 := by
    rw [window_norm_sum_sq_split]
    congr 1
    · exact Finset.sum_filter _ _
    · calc
        (∑ m ∈ S.filter (P u), ∑ n ∈ (S.filter (P u)).erase m,
            (c m * (starRingEnd ℂ) (c n)).re) =
            ∑ m ∈ S, if P u m then
              ∑ n ∈ (S.filter (P u)).erase m,
                (c m * (starRingEnd ℂ) (c n)).re else 0 := by
            rw [Finset.sum_filter]
        _ = ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
              if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 := by
            apply Finset.sum_congr rfl
            intro m hm
            by_cases hmu : P u m
            · have hset : (S.filter (P u)).erase m =
                  (S.filter (fun n : ℕ => n ≠ m)).filter (P u) := by
                ext n
                simp only [Finset.mem_erase, Finset.mem_filter]
                tauto
              rw [hset, Finset.sum_filter]
              simp [hmu, P]
            · simp [hmu]
  have hDi (m : ℕ) : IntervalIntegrable
      (fun u => if P u m then ‖c m‖ ^ 2 else 0) volume A B :=
    window_ite_intervalIntegrable (hP m) _ _ _
  have hOi (m n : ℕ) : IntervalIntegrable (fun u =>
      if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B :=
    window_ite_intervalIntegrable (hPand m n) _ _ _
  have hOs (m : ℕ) : IntervalIntegrable (fun u =>
      ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B := by
    have h := IntervalIntegrable.sum (S.filter (fun n : ℕ => n ≠ m))
      (fun n _ => hOi m n)
    simpa only [Finset.sum_fn] using h
  have hD : IntervalIntegrable
      (fun u => ∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) volume A B := by
    have h := IntervalIntegrable.sum S (fun m _ => hDi m)
    simpa only [Finset.sum_fn] using h
  have hO : IntervalIntegrable (fun u =>
      ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
        if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) volume A B := by
    have h := IntervalIntegrable.sum S (fun m _ => hOs m)
    simpa only [Finset.sum_fn] using h
  change (∫ u in A..B, ‖∑ m ∈ S.filter (P u), c m‖ ^ 2) = _
  calc
    (∫ u in A..B, ‖∑ m ∈ S.filter (P u), c m‖ ^ 2) =
        ∫ u in A..B, ((∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) +
          ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
            if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0) := by
      apply intervalIntegral.integral_congr
      intro u hu
      exact hpoint u
    _ = (∫ u in A..B, ∑ m ∈ S, if P u m then ‖c m‖ ^ 2 else 0) +
        ∫ u in A..B, ∑ m ∈ S, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 :=
      intervalIntegral.integral_add hD hO
    _ = (∑ m ∈ S, ∫ u in A..B, if P u m then ‖c m‖ ^ 2 else 0) +
        ∑ m ∈ S, ∫ u in A..B, ∑ n ∈ S.filter (fun n : ℕ => n ≠ m),
          if P u m ∧ P u n then (c m * (starRingEnd ℂ) (c n)).re else 0 := by
      rw [intervalIntegral.integral_finsetSum (fun m _ => hDi m),
        intervalIntegral.integral_finsetSum (fun m _ => hOs m)]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      exact intervalIntegral.integral_finsetSum fun n _ => hOi m n

/-- LEAF Bound the ordered unequal-index character correlations after removing the
diagonal mass. The remaining slack is the requested first-power window factor times
the integration length, less that diagonal mass. -/
theorem LEAF_g_piece_window_off_diagonal_bound
    (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz1 : ((q : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z)
    (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    (∑ m ∈ rightInterval ε x, ∑ n ∈ (rightInterval ε x).filter (fun n : ℕ => n ≠ m),
        ∫ u in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
              (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
            ((((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)) *
              (starRingEnd ℂ)
                (((upperG ε (x ^ (11 / 20 + ε)) n : ℝ) : ℂ) * χ (n : ZMod q))).re
          else 0) ≤
      (y * z + 1) * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) -
        ∑ m ∈ rightInterval ε x, ∫ u in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then
            ‖((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2
          else 0 := by
  sorry

/-- The window estimate assembled from its diagonal identity and the unequal-index
correlation bound. -/
theorem LEAF_g_piece_window_integral_bound_split
    (ε : ℝ) (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {x : ℝ} (hx : 4 ≤ x) {q : ℕ} (hq : 1 ≤ q) (hqQ : q ≤ sieveQ ε x)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hz1 : ((q : ℝ) * sieveQ ε x) / (6 * x ^ (11 / 20 + ε)) ≤ z)
    (hz2 : z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε)) :
    ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ^ 2
      ≤ (y * z + 1) * (3 * x ^ (11 / 20 + ε) - x ^ (11 / 20 + ε) / 2) := by
  have h_identity := LEAF_g_piece_window_integral_diagonal_identity
    (rightInterval ε x)
    (fun m => ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q))
    z (x ^ (11 / 20 + ε) / 2) (3 * x ^ (11 / 20 + ε))
  have h_off_diagonal := LEAF_g_piece_window_off_diagonal_bound
    ε hε hε8 hx hq hqQ hχ hy hz hz1 hz2
  linarith

end LeanLab.BHP1997.DecompC165d
