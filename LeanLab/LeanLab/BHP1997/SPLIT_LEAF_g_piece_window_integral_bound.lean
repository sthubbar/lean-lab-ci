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

private theorem g_window_overlap
    {Y z a b : ℝ} (hY : 0 < Y) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    (ha : Y ≤ a ∧ a ≤ 2 * Y) (hb : Y ≤ b ∧ b ≤ 2 * Y) (C : ℝ) :
    (∫ u in Y / 2..3 * Y,
      if (u ≤ a ∧ a ≤ u + u * z) ∧ (u ≤ b ∧ b ≤ u + u * z) then C else 0) =
      C * max 0 (min a b - max a b / (1 + z)) := by
  classical
  have hz : 0 < 1 + z := by linarith
  let L := max a b / (1 + z)
  let U := min a b
  have hL : Y / 2 ≤ L := by
    apply (le_div_iff₀ hz).mpr
    calc
      _ ≤ Y := by nlinarith [mul_nonneg hY.le (sub_nonneg.mpr hz1)]
      _ ≤ max a b := ha.1.trans (le_max_left _ _)
  have hU : U ≤ 3 * Y := (min_le_left _ _).trans (ha.2.trans (by linarith))
  have hf : (fun u : ℝ =>
      if (u ≤ a ∧ a ≤ u + u * z) ∧ (u ≤ b ∧ b ≤ u + u * z) then C else 0) =
      (Set.Icc L U).indicator (fun _ => C) := by
    funext u
    rw [Set.indicator_apply]
    congr 1
    simp only [Set.mem_Icc, L, U, div_le_iff₀ hz, max_le_iff, le_min_iff]
    rw [show u * (1 + z) = u + u * z by ring]
    exact propext (by tauto)
  have hs : Set.Icc L U ⊆ Set.Icc (Y / 2) (3 * Y) := Set.Icc_subset_Icc hL hU
  change (∫ u in Y / 2..3 * Y, _) = C * max 0 (U - L)
  rw [hf, intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_left.mpr hs, setIntegral_const, measureReal_def, Real.volume_Icc]
  by_cases h : 0 ≤ U - L
  · rw [ENNReal.toReal_ofReal h, max_eq_right h, smul_eq_mul, mul_comm]
  · have hn : U - L ≤ 0 := le_of_lt (lt_of_not_ge h)
    rw [ENNReal.ofReal_eq_zero.mpr hn, ENNReal.toReal_zero, zero_smul, max_eq_left hn, mul_zero]

/-- The second moment over the lab window equals the signed sum of pair overlaps. -/
theorem g_window_integral_pair_overlaps
    {Y z : ℝ} (hY : 0 < Y) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (S : Finset ℕ) (hS : ∀ m ∈ S, Y ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y) (c : ℕ → ℂ) :
    (∫ u in Y / 2..3 * Y, ‖∑ m ∈ S.filter
        (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) =
      ∑ m ∈ S, ∑ n ∈ S, (c m * (starRingEnd ℂ) (c n)).re *
        max 0 (min (m : ℝ) n - max (m : ℝ) n / (1 + z)) := by
  let F : ℕ → ℕ → ℝ := fun m n => (c m * (starRingEnd ℂ) (c n)).re *
    max 0 (min (m : ℝ) n - max (m : ℝ) n / (1 + z))
  change _ = ∑ m ∈ S, ∑ n ∈ S, F m n
  rw [LEAF_g_piece_window_integral_diagonal_identity S c z (Y / 2) (3 * Y)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hself : (c m * (starRingEnd ℂ) (c m)).re = ‖c m‖ ^ 2 := by
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
      congrArg Complex.re (Complex.mul_conj (c m))
  have hdiag : (∫ u in Y / 2..3 * Y,
        if u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z then ‖c m‖ ^ 2 else 0) = F m m := by
    simpa only [and_self, F, hself] using
      g_window_overlap hY hz hz1 (hS m hm) (hS m hm) (‖c m‖ ^ 2)
  rw [hdiag]
  have hoff : (∑ n ∈ S.filter (fun n : ℕ => n ≠ m), ∫ u in Y / 2..3 * Y,
        if (u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z) ∧
            (u ≤ (n : ℝ) ∧ (n : ℝ) ≤ u + u * z) then
          (c m * (starRingEnd ℂ) (c n)).re else 0) = ∑ n ∈ S.erase m, F m n := by
    have hf : S.filter (fun n : ℕ => n ≠ m) = S.erase m := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_erase, and_comm]
    rw [hf]
    exact Finset.sum_congr rfl fun n hn =>
      g_window_overlap hY hz hz1 (hS m hm) (hS n (Finset.mem_of_mem_erase hn)) _
  rw [hoff, add_comm, Finset.sum_erase_add _ _ hm]

private theorem sum_pair_eq_diagonal_add_upper (S : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (hs : ∀ m n, F m n = F n m) :
    (∑ m ∈ S, ∑ n ∈ S, F m n) =
      (∑ m ∈ S, F m m) + 2 * (∑ m ∈ S, ∑ n ∈ S.filter (m < ·), F m n) := by
  classical
  have hsplit (m : ℕ) (hm : m ∈ S) :
      (∑ n ∈ S, F m n) = F m m +
        (∑ n ∈ S.filter (m < ·), F m n) + ∑ n ∈ S.filter (· < m), F m n := by
    rw [← Finset.sum_erase_add _ _ hm, add_comm]
    have h : (∑ n ∈ S.erase m, F m n) =
        (∑ n ∈ S.filter (m < ·), F m n) + ∑ n ∈ S.filter (· < m), F m n := by
      have he : S.erase m = S.filter (· ≠ m) := by
        ext n
        simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
      rw [he, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      rcases lt_trichotomy n m with h | rfl | h
      · simp [h, h.ne, h.not_gt]
      · simp
      · simp [h, h.ne', h.not_gt]
    rw [h, add_assoc]
  have hreorder :
      (∑ m ∈ S, ∑ n ∈ S.filter (· < m), F m n) =
        ∑ m ∈ S, ∑ n ∈ S.filter (m < ·), F m n := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    rw [hs n m]
  calc
    _ = ∑ m ∈ S, (F m m + (∑ n ∈ S.filter (m < ·), F m n) +
          ∑ n ∈ S.filter (· < m), F m n) := Finset.sum_congr rfl hsplit
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hreorder]; ring

/-- The exact window energy grouped by the difference of the two indices.
For a relative width W over Y, the only positive shifts are below twice W. -/
theorem g_window_integral_shift_sum
    {Y W : ℕ} (hW : 0 < W) (hWY : W ≤ Y) (c : ℕ → ℂ) :
    let z : ℝ := (W : ℝ) / Y
    ((Y : ℝ) + W) * (∫ u in (Y : ℝ) / 2..3 * Y,
        ‖∑ m ∈ (Finset.Ioc Y (2 * Y)).filter
            (fun m : ℕ => u ≤ (m : ℝ) ∧ (m : ℝ) ≤ u + u * z), c m‖ ^ 2) =
      (∑ m ∈ Finset.Ioc Y (2 * Y), ‖c m‖ ^ 2 * ((W : ℝ) * m)) +
        2 * (∑ d ∈ Finset.Ioo 0 (2 * W),
          ∑ m ∈ Finset.Ioc (max Y (d * Y / W)) (2 * Y - d),
            (c m * (starRingEnd ℂ) (c (m + d))).re * ((W : ℝ) * m - (d : ℝ) * Y)) := by
  dsimp only
  let S := Finset.Ioc Y (2 * Y)
  let z : ℝ := (W : ℝ) / Y
  let P : ℕ → ℕ → ℝ := fun m n => (c m * (starRingEnd ℂ) (c n)).re
  let F : ℕ → ℕ → ℝ := fun m n =>
    ((Y : ℝ) + W) * (P m n * max 0 (min (m : ℝ) n - max (m : ℝ) n / (1 + z)))
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hW.trans_le hWY
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hz : 0 ≤ z := div_nonneg hWr.le hYr.le
  have hz1 : z ≤ 1 := (div_le_one hYr).mpr (by exact_mod_cast hWY)
  have hSum : ∀ m ∈ S, (Y : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * Y := by
    intro m hm
    have h := Finset.mem_Ioc.mp hm
    exact ⟨by exact_mod_cast h.1.le, by exact_mod_cast h.2⟩
  have hsym : ∀ m n, F m n = F n m := by
    intro m n
    have h : P m n = P n m := by
      dsimp [P]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp only [F, h, min_comm, max_comm (m : ℝ) (n : ℝ)]
  have hYWr : (0 : ℝ) ≤ (Y : ℝ) + W := by positivity
  have hweight (m d : ℕ) :
      F m (m + d) = P m (m + d) * max 0 ((W : ℝ) * m - (d : ℝ) * Y) := by
    have hmd : (m : ℝ) ≤ ((m + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m d
    have hyz : 1 + z = ((Y : ℝ) + W) / Y := by
      dsimp [z]
      field_simp
    dsimp [F]
    rw [min_eq_left hmd, max_eq_right hmd, hyz]
    calc
      _ = P m (m + d) *
          (((Y : ℝ) + W) * max 0 ((m : ℝ) - (↑(m + d) : ℝ) / ((↑Y + ↑W) / ↑Y))) := by ring
      _ = _ := by
        rw [mul_max_of_nonneg _ _ hYWr, mul_zero]
        congr 2
        push_cast
        field_simp
        ring
  have hdiag (m : ℕ) : F m m = ‖c m‖ ^ 2 * ((W : ℝ) * m) := by
    have hp : P m m = ‖c m‖ ^ 2 := by
      simpa only [P, Complex.ofReal_re, Complex.normSq_eq_norm_sq] using
        congrArg Complex.re (Complex.mul_conj (c m))
    simpa [hp, max_eq_right (show 0 ≤ (W : ℝ) * m by positivity)] using hweight m 0
  have hoff : (∑ m ∈ S, ∑ n ∈ S.filter (m < ·), F m n) =
      ∑ d ∈ Finset.Ioo 0 (2 * W), ∑ m ∈ Finset.Ioc (max Y (d * Y / W)) (2 * Y - d),
        P m (m + d) * ((W : ℝ) * m - (d : ℝ) * Y) := by
    have hshift (m : ℕ) (hm : m ∈ S) :
        (∑ n ∈ S.filter (m < ·), F m n) =
          ∑ d ∈ Finset.Ioc 0 (2 * Y - m), F m (m + d) := by
      have hmf := (Finset.mem_Ioc.mp hm).1
      symm
      refine Finset.sum_bij (fun d _ => m + d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        simp only [Finset.mem_filter, S, Finset.mem_Ioc] at *
        omega
      · intro d hd d' hd' h
        omega
      · intro n hn
        have hh := Finset.mem_filter.mp hn
        have hnU := (Finset.mem_Ioc.mp hh.1).2
        refine ⟨n - m, Finset.mem_Ioc.mpr ?_, by omega⟩
        omega
    have htrunc (m : ℕ) (hm : m ∈ S) :
        (∑ d ∈ Finset.Ioc 0 (2 * Y - m), F m (m + d)) =
          ∑ d ∈ Finset.Ioo 0 (2 * W), if m + d ≤ 2 * Y then F m (m + d) else 0 := by
      have hmU := (Finset.mem_Ioc.mp hm).2
      rw [← Finset.sum_filter]
      let I := Finset.Ioc 0 (2 * Y - m)
      let J := (Finset.Ioo 0 (2 * W)).filter (fun d => m + d ≤ 2 * Y)
      change (∑ d ∈ I, F m (m + d)) = ∑ d ∈ J, F m (m + d)
      symm
      refine Finset.sum_subset (fun d hd => ?_) ?_
      · simp only [I, J, Finset.mem_Ioc, Finset.mem_filter, Finset.mem_Ioo] at *
        omega
      · intro d hdi hdj
        have hdI := Finset.mem_Ioc.mp hdi
        have hdW : 2 * W ≤ d := by
          by_contra h
          apply hdj
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hdI.1, by omega⟩, by omega⟩
        have hmU' : (m : ℝ) ≤ 2 * (Y : ℝ) := by exact_mod_cast hmU
        have hdW' : 2 * (W : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdW
        have hnonpos : (W : ℝ) * m - (d : ℝ) * Y ≤ 0 := by
          have h1 := mul_le_mul_of_nonneg_left hmU' hWr.le
          have h2 := mul_le_mul_of_nonneg_right hdW' hYr.le
          linarith
        rw [hweight, max_eq_left hnonpos, mul_zero]
    calc
      _ = ∑ m ∈ S, ∑ d ∈ Finset.Ioo 0 (2 * W),
          if m + d ≤ 2 * Y then F m (m + d) else 0 :=
        Finset.sum_congr rfl fun m hm => (hshift m hm).trans (htrunc m hm)
      _ = ∑ d ∈ Finset.Ioo 0 (2 * W), ∑ m ∈ (S.filter (fun m => m + d ≤ 2 * Y)),
          F m (m + d) := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro d hd
        have hdY : d ≤ 2 * Y := le_trans (Finset.mem_Ioo.mp hd).2.le (by omega)
        have hset : S.filter (fun m => m + d ≤ 2 * Y) = Finset.Ioc Y (2 * Y - d) := by
          ext m
          simp only [S, Finset.mem_Ioc, Finset.mem_filter]
          omega
        rw [hset]
        have htest (m : ℕ) :
            (0 : ℝ) < (W : ℝ) * m - (d : ℝ) * Y ↔ d * Y / W < m := by
          rw [sub_pos]
          have hdiv := Nat.div_lt_iff_lt_mul hW (x := d * Y) (y := m)
          rw [hdiv, mul_comm m W]
          exact_mod_cast Iff.rfl
        have hfilter : (Finset.Ioc Y (2 * Y - d)).filter (fun m => d * Y / W < m) =
            Finset.Ioc (max Y (d * Y / W)) (2 * Y - d) := by
          ext m
          simp only [Finset.mem_Ioc, Finset.mem_filter, max_lt_iff]
          tauto
        rw [← hfilter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m hm
        rw [hweight]
        by_cases h : d * Y / W < m
        · rw [ite_eq_left h, max_eq_right ((htest m).2 h).le]
        · rw [ite_eq_right h, max_eq_left (le_of_not_gt (fun h' => h ((htest m).1 h'))), mul_zero]
  rw [g_window_integral_pair_overlaps hYr hz hz1 S hSum c]
  simp only [Finset.mul_sum]
  change (∑ m ∈ S, ∑ n ∈ S, F m n) = _
  rw [sum_pair_eq_diagonal_add_upper S F hsym, hoff]
  simp only [hdiag, P, S, Finset.mul_sum]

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
