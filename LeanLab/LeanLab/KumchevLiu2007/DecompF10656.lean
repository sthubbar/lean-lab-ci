/-
Kumchev and Liu 2007, P0088. Decomposition of leaf_termA_low_theta for
FREE-nv-14 task10656. This file splits the low-theta₂ major arc term A
into 8 LEAF lemmas (L3–L10 from the dossier) plus an assembly theorem.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail
import Mathlib.NumberTheory.Harmonic.Bounds

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: L3: Refined Abel bound for decreasing weights.
Let N ∈ ℕ, s ∈ ℤ, 0 < b ≤ 1/2, and real w₀ ≥ w₁ ≥ … ≥ w_N ≥ 0.
Then |∑_{i=0}^N w_i K_b(s+i)| ≤ 4 [w_N g_b(s+N) + w_0 g_b(s-1) + ∑_{i=0}^{N-1} (w_i - w_{i+1}) g_b(s+i)],
where g_b(k) = min(1, 1/(b(|k|+1))).
Proof: kernel_weighted_range, then triangle inequality with L1 applied termwise. -/
theorem LEAF_L3_refined_abel_bound {N : ℕ} {s : ℤ} {b : ℝ} {w : ℕ → ℝ}
    (hb : 0 < b) (hb' : b ≤ 1 / 2)
    (hmono : ∀ i, i < N → w i ≥ w (i + 1))
    (hnonneg : ∀ i, i ≤ N → 0 ≤ w i) :
    |∑ i ∈ Finset.range (N + 1), w i *
      (if (s + i : ℤ) = 0 then (1 : ℝ) - 2 * b else -Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ)))|
    ≤ 4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
            w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
  have hk (k : ℤ) :
      (if k = 0 then (1 : ℝ) - 2 * b else -Real.sin (2 * Real.pi * (k : ℝ) * b) / (Real.pi * (k : ℝ))) =
        (if k = 0 then (1 : ℝ) else 0) -
          (if k = 0 then 2 * b else Real.sin (2 * Real.pi * (k : ℝ) * b) / (Real.pi * (k : ℝ))) := by
    split_ifs <;> simp [neg_div]
  have hrewrite :
      |∑ i ∈ Finset.range (N + 1), w i *
        (if (s + i : ℤ) = 0 then (1 : ℝ) - 2 * b else
          -Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ)))| =
      |∑ i ∈ Finset.range (N + 1), w i *
        ((if (s + i : ℤ) = 0 then (1 : ℝ) else 0) -
          (if (s + i : ℤ) = 0 then 2 * b else
            Real.sin (2 * Real.pi * (s + i : ℝ) * b) / (Real.pi * (s + i : ℝ))))| := by
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hki := hk (s + (i : ℤ))
    push_cast at hki
    rw [hki]
  rw [hrewrite]
  have hsum := BlockSplit628.kernel_weighted_range b s w N
  push_cast at hsum
  rw [hsum]
  generalize hP : (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) = P
  have hpform (k : ℤ) :
      (if 0 ≤ k then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) b k.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * Real.pi * (i : ℝ) * tt) - 1) NN tt) b (-k-1).toNat) / 2) = P b k :=
    congrFun (congrFun hP b) k
  simp_rw [hpform]
  change |w N * P b (s + N) - w 0 * P b (s - 1) -
    ∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| ≤ _
  have hp (k : ℤ) : |P b k| ≤ 4 * min 1 (1 / (b * (|(k : ℝ)| + 1))) := by
    rw [← hP]
    exact BlockSplit628.kernelPrimitive_min_bound b k hb hb'
  have hendN : |w N * P b (s + N)| ≤ w N * (4 * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) := by
    rw [abs_mul, abs_of_nonneg (hnonneg N le_rfl)]
    exact mul_le_mul_of_nonneg_left (hp (s + N)) (hnonneg N le_rfl)
  have hend0 : |w 0 * P b (s - 1)| ≤ w 0 * (4 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) := by
    rw [abs_mul, abs_of_nonneg (hnonneg 0 (Nat.zero_le N))]
    exact mul_le_mul_of_nonneg_left (hp (s - 1)) (hnonneg 0 (Nat.zero_le N))
  have hvar : |∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| ≤
      ∑ i ∈ Finset.range N, (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(w (i + 1) - w i) * P b (s + i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hmono' : w (i + 1) ≤ w i := hmono i (Finset.mem_range.mp hi)
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hmono'), neg_sub]
        exact mul_le_mul_of_nonneg_left (hp (s + i)) (sub_nonneg.mpr hmono')
  have hfactor : (∑ i ∈ Finset.range N,
      (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))))) =
      4 * ∑ i ∈ Finset.range N,
        (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have htri := norm_sub_le (w N * P b (s + N) - w 0 * P b (s - 1))
    (∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i))
  have htri' := norm_sub_le (w N * P b (s + N)) (w 0 * P b (s - 1))
  simp only [Real.norm_eq_abs] at htri htri'
  calc
    |w N * P b (s + N) - w 0 * P b (s - 1) -
        ∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| ≤
      |w N * P b (s + N)| + |w 0 * P b (s - 1)| +
        |∑ i ∈ Finset.range N, (w (i + 1) - w i) * P b (s + i)| := by
          linarith
    _ ≤ w N * (4 * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1)))) +
        w 0 * (4 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1)))) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) * (4 * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) :=
      add_le_add (add_le_add hendN hend0) hvar
    _ = 4 * (w N * min 1 (1 / (b * (|((s + N : ℤ) : ℝ)| + 1))) +
        w 0 * min 1 (1 / (b * (|((s - 1 : ℤ) : ℝ)| + 1))) +
        ∑ i ∈ Finset.range N, (w i - w (i + 1)) * min 1 (1 / (b * (|((s + i : ℤ) : ℝ)| + 1)))) := by
      rw [hfactor]
      ring

/-- LEAF: L4: The log weight on the window.
For X ≥ 3 and 0 < Y ≤ X, let W' = {m ∈ ℕ : max(2, X-Y) ≤ m < X}. Then:
(i) W' is empty or equals {m_lo, …, m_lo+N};
(ii) ∑_{m∈W} w(m) c_m = ∑_{m∈W'} w(m) c_m for any c (since w(0)=w(1)=0 in Lean);
(iii) m ↦ 1/log m is positive and decreasing on W', with 1/log m_lo ≤ 1/log 2 < 3/2. -/
theorem LEAF_L4_log_weight_on_window {X Y : ℝ} (hX : 3 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X) :
    ∃ (W' : Finset ℕ) (m_lo N : ℕ),
      (W' = ∅ ∨ W' = Finset.Icc m_lo (m_lo + N)) ∧
      (∀ (c : ℕ → ℂ), ∑ m ∈ primeWindow X Y, (1 / Real.log (m : ℝ) : ℂ) * c m = ∑ m ∈ W', (1 / Real.log (m : ℝ) : ℂ) * c m) ∧
      (W' = ∅ ∨ (∀ m ∈ W', 1 < (m : ℝ) ∧ 0 < Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≥ Real.log (m_lo : ℝ))) ∧
      (W' = ∅ ∨ (1 / Real.log (m_lo : ℝ) : ℝ) < 3 / 2) := by
  rw [Task556d.primeWindow_eq_Ico]
  generalize ha : ⌈X - Y⌉₊ = a
  generalize hu : ⌈X⌉₊ = u
  generalize hl : max 2 a = l
  have ha_l : a ≤ l := by
    rw [← hl]
    exact le_max_right _ _
  have h2_l : 2 ≤ l := by
    rw [← hl]
    exact le_max_left _ _
  have hsum : ∀ (c : ℕ → ℂ),
      (∑ m ∈ Finset.Ico a u, (1 / Real.log (m : ℝ) : ℂ) * c m) =
        ∑ m ∈ Finset.Ico l u, (1 / Real.log (m : ℝ) : ℂ) * c m := by
    intro c
    symm
    apply Finset.sum_subset
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      exact Finset.mem_Ico.mpr ⟨ha_l.trans hm'.1, hm'.2⟩
    · intro m hmI hmnot
      have hm2 : m < 2 := by
        by_contra h
        apply hmnot
        apply Finset.mem_Ico.mpr
        refine ⟨?_, (Finset.mem_Ico.mp hmI).2⟩
        rw [← hl]
        exact max_le (le_of_not_gt h) (Finset.mem_Ico.mp hmI).1
      have hmc : m = 0 ∨ m = 1 := by omega
      rcases hmc with rfl | rfl <;> simp
  by_cases he : Finset.Ico l u = ∅
  · exact ⟨Finset.Ico l u, l, 0, Or.inl he, hsum, Or.inl he, Or.inl he⟩
  · have hne : (Finset.Ico l u).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨m, hm⟩ := hne
    have hlu : l < u := by
      have hm' := Finset.mem_Ico.mp hm
      omega
    refine ⟨Finset.Ico l u, l, u - 1 - l, Or.inr ?_, hsum, Or.inr ?_, Or.inr ?_⟩
    · ext m
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      have hm2 : 2 ≤ m := h2_l.trans hm'.1
      have hm1 : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
      have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      have hcast : (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'.1
      exact ⟨hm1, Real.log_pos hm1, Real.log_le_log hlpos hcast⟩
    · have hlpos : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
      have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have h2le : Real.log 2 ≤ Real.log (l : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast h2_l)
      have hrec : 1 / Real.log (l : ℝ) ≤ 1 / Real.log 2 :=
        one_div_le_one_div_of_le h2pos h2le
      apply hrec.trans_lt
      apply (div_lt_iff₀ h2pos).2
      have hh := Real.log_two_gt_d9
      norm_num at hh ⊢
      nlinarith

/-- LEAF: L5: Shell lemma for squares.
For real R ≥ 2, 0 < b ≤ 1/2 and every t ∈ ℤ:
∑_{m ∈ ℕ, R/2 ≤ m < R} g_b(t + m²) ≤ 2 + 2(1 + log R)/(bR),
where g_b(k) = min(1, 1/(b(|k|+1))).
Proof: Consecutive squares in the range differ by 2m+1 ≥ R+1. Hence the k-th square
on either side of -t has |t+m²| ≥ kR. Each side contributes ≤ 1 + ∑_{k=1}^# 1/(bkR) ≤ 1 + (1+log #)/(bR).
Finally # {m} ≤ R/2+1 ≤ R. -/
theorem LEAF_L5_shell_lemma_for_squares {R b : ℝ} {t : ℤ}
    (hR : 2 ≤ R) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    (∑ m ∈ Finset.Icc (⌈R / 2⌉₊) (⌈R⌉₊ - 1),
      min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
    2 + 2 * (1 + Real.log R) / (b * R) := by
  have hRpos : 0 < R := by linarith
  have hlog0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
  have hbRpos : 0 < b * R := mul_pos hb hRpos
  generalize hz : (fun m : ℕ => ((t + (m : ℤ) ^ 2 : ℤ) : ℝ)) = z
  have hz_def (m : ℕ) : z m = ((t + (m : ℤ) ^ 2 : ℤ) : ℝ) := (congrFun hz m).symm
  simp_rw [← hz_def]
  generalize ha : ⌈R / 2⌉₊ = a
  generalize hu : ⌈R⌉₊ = u
  by_cases hua : u < a
  · have hempty : Finset.Icc a (u - 1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [hempty]
    simp only [Finset.sum_empty]
    positivity
  · have hau : a ≤ u := le_of_not_gt hua
    have hu_pos : 0 < u := by
      rw [← hu]
      exact Nat.ceil_pos.mpr (by linarith)
    have hI : Finset.Icc a (u - 1) = Finset.Ico a u := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · intro hm
        exact ⟨hm.1, by omega⟩
      · intro hm
        exact ⟨hm.1, by omega⟩
    rw [hI]
    generalize hIset : Finset.Ico a u = I
    have hImem (m : ℕ) : m ∈ I ↔ a ≤ m ∧ m < u := by rw [← hIset, Finset.mem_Ico]
    rw [← Finset.sum_filter_add_sum_filter_not I (fun m => 0 ≤ z m)]
    generalize hPset : I.filter (fun m => 0 ≤ z m) = P
    generalize hNset : I.filter (fun m => ¬0 ≤ z m) = N
    have hPmem (m : ℕ) : m ∈ P ↔ m ∈ I ∧ 0 ≤ z m := by rw [← hPset, Finset.mem_filter]
    have hNmem (m : ℕ) : m ∈ N ↔ m ∈ I ∧ ¬0 ≤ z m := by rw [← hNset, Finset.mem_filter]
    have hz_mono {m c : ℕ} (hmc : c ≤ m) : z c ≤ z m := by
      rw [hz_def, hz_def]
      have hcr : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmc
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr hcr) (Nat.cast_nonneg (α := ℝ) (m + c))]
    have hsquare_gap (m c : ℕ) (hcm : c ≤ m) (hc : R / 2 ≤ (c : ℝ)) :
        (((m - c : ℕ) : ℝ) * R) ≤ z m - z c := by
      have hcr : (c : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcm
      have hcR : R ≤ (m : ℝ) + (c : ℝ) := by
        have hmhalf : R / 2 ≤ (m : ℝ) := hc.trans hcr
        linarith
      rw [hz_def, hz_def]
      push_cast
      calc
        (((m - c : ℕ) : ℝ) * R) = ((m : ℝ) - (c : ℝ)) * R := by rw [Nat.cast_sub hcm]
        _ ≤ ((m : ℝ) - (c : ℝ)) * ((m : ℝ) + (c : ℝ)) :=
          mul_le_mul_of_nonneg_left hcR (sub_nonneg.mpr hcr)
        _ = (m : ℝ) ^ 2 - (c : ℝ) ^ 2 := by ring
        _ = ((t : ℝ) + (m : ℝ) ^ 2) - ((t : ℝ) + (c : ℝ) ^ 2) := by ring
    have hcard : ((u - a : ℕ) : ℝ) ≤ R := by
      rw [Nat.cast_sub hau]
      have haHalf : R / 2 ≤ (a : ℝ) := by rw [← ha]; exact Nat.le_ceil _
      have huCeil : (u : ℝ) < R + 1 := by rw [← hu]; exact Nat.ceil_lt_add_one (by linarith)
      linarith
    have hharm (N : ℕ) (hN : N ≤ ⌊R⌋₊) :
        (∑ j ∈ Finset.range N, 1 / (b * (((j : ℝ) + 1) * R))) ≤
          (1 + Real.log R) / (b * R) := by
      have hH : ((harmonic ⌊R⌋₊ : ℚ) : ℝ) =
          ∑ j ∈ Finset.range ⌊R⌋₊, 1 / ((j : ℝ) + 1) := by
        simp [harmonic, Rat.cast_sum]
      have hlog : (∑ j ∈ Finset.range ⌊R⌋₊, 1 / ((j : ℝ) + 1)) ≤ 1 + Real.log R := by
        rw [← hH]
        exact harmonic_floor_le_one_add_log R (by linarith)
      calc
        (∑ j ∈ Finset.range N, 1 / (b * (((j : ℝ) + 1) * R))) ≤
            ∑ j ∈ Finset.range ⌊R⌋₊, 1 / (b * (((j : ℝ) + 1) * R)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
            (fun j _ _ => by positivity)
        _ = (1 / (b * R)) * ∑ j ∈ Finset.range ⌊R⌋₊, 1 / ((j : ℝ) + 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          field_simp [hb.ne', hRpos.ne']
        _ ≤ (1 / (b * R)) * (1 + Real.log R) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (1 + Real.log R) / (b * R) := by ring
    have htail (N : ℕ) (hN : N ≤ ⌊R⌋₊) :
        (∑ j ∈ Finset.range N, 1 / (b * (((j : ℝ) + 1) * R + 1))) ≤
          (1 + Real.log R) / (b * R) := by
      calc
        (∑ j ∈ Finset.range N, 1 / (b * (((j : ℝ) + 1) * R + 1))) ≤
            ∑ j ∈ Finset.range N, 1 / (b * (((j : ℝ) + 1) * R)) := by
          apply Finset.sum_le_sum
          intro j hj
          have hkpos : 0 < ((j : ℝ) + 1) * R := mul_pos (by positivity) hRpos
          exact one_div_le_one_div_of_le (mul_pos hb hkpos) (by nlinarith [hb.le])
        _ ≤ _ := hharm N hN
    have hbound_of_abs {k : ℕ} {x : ℝ} (hk : 0 < k) (habs : (k : ℝ) * R ≤ |x|) :
        min 1 (1 / (b * (|x| + 1))) ≤ 1 / (b * ((k : ℝ) * R + 1)) := by
      have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
      have hden : b * ((k : ℝ) * R + 1) ≤ b * (|x| + 1) := by nlinarith [hb.le]
      exact (min_le_right 1 _).trans
        (one_div_le_one_div_of_le (by positivity : 0 < b * ((k : ℝ) * R + 1)) hden)
    have hPbound : (∑ m ∈ P, min 1 (1 / (b * (|z m| + 1)))) ≤
        1 + (1 + Real.log R) / (b * R) := by
      by_cases hP : P = ∅
      · rw [hP]
        simp only [Finset.sum_empty, zero_add]
        positivity
      · generalize hc : P.min' (Finset.nonempty_iff_ne_empty.mpr hP) = c
        have hcP : c ∈ P := by rw [← hc]; exact P.min'_mem (Finset.nonempty_iff_ne_empty.mpr hP)
        have hcI : c ∈ I := (hPmem c).mp hcP |>.1
        have hzc : 0 ≤ z c := (hPmem c).mp hcP |>.2
        have hneg : ∀ m ∈ I, m < c → m ∈ N := by
          intro m hmI hmc
          have hmnotP : m ∉ P := by
            intro hmP
            have hle := P.min'_le m hmP
            omega
          apply (hNmem m).mpr
          refine ⟨hmI, ?_⟩
          intro hzm
          exact hmnotP ((hPmem m).mpr ⟨hmI, hzm⟩)
        have hPIco : P = Finset.Ico c u := by
          ext m
          constructor
          · intro hm
            have hle : c ≤ m := by rw [← hc]; exact P.min'_le m hm
            have hmI := (hPmem m).mp hm |>.1
            exact Finset.mem_Ico.mpr ⟨hle, (hImem m).mp hmI |>.2⟩
          · intro hm
            have hm' := Finset.mem_Ico.mp hm
            have hmI : m ∈ I := (hImem m).mpr
              ⟨((hImem c).mp hcI |>.1).trans hm'.1, hm'.2⟩
            exact (hPmem m).mpr ⟨hmI, hzc.trans (hz_mono hm'.1)⟩
        have hNIco : N = Finset.Ico a c := by
          ext m
          constructor
          · intro hm
            have hm' := hm
            have hmI : m ∈ I := (hNmem m).mp hm' |>.1
            have hmc : m < c := by
              by_contra h
              have hcm : c ≤ m := le_of_not_gt h
              exact (hNmem m).mp hm' |>.2 (hzc.trans (hz_mono hcm))
            exact Finset.mem_Ico.mpr ⟨(hImem m).mp hmI |>.1, hmc⟩
          · intro hm
            have hm' := Finset.mem_Ico.mp hm
            have hmI : m ∈ I := (hImem m).mpr
              ⟨hm'.1, hm'.2.trans ((hImem c).mp hcI |>.2)⟩
            exact hneg m hmI hm'.2
        have hlen : u - c = (u - c - 1) + 1 := by
          have := (hImem c).mp hcI |>.2
          omega
        have hNfloor : u - c - 1 ≤ ⌊R⌋₊ := by
          apply Nat.le_floor
          have hacl : a ≤ c := (hImem c).mp hcI |>.1
          have hle : u - c - 1 ≤ u - a := by omega
          have hleR : ((u - c - 1 : ℕ) : ℝ) ≤ ((u - a : ℕ) : ℝ) := by exact_mod_cast hle
          exact hleR.trans hcard
        have hpoint : ∀ j ∈ Finset.range (u - c - 1),
            min 1 (1 / (b * (|z (c + (j + 1))| + 1))) ≤
              1 / (b * (((j : ℝ) + 1) * R + 1)) := by
          intro j hj
          have hk : 0 < j + 1 := by omega
          have hm' : c ≤ c + (j + 1) := Nat.le_add_right _ _
          have hci : c + (j + 1) ∈ Finset.Ico c u := by
            have := Finset.mem_range.mp hj
            exact Finset.mem_Ico.mpr ⟨hm', by omega⟩
          have hdiff := hsquare_gap (c + (j + 1)) c hm' (by
            have hbase : R / 2 ≤ (a : ℝ) := by rw [← ha]; exact Nat.le_ceil _
            have hacR : (a : ℝ) ≤ (c : ℝ) := by
              exact_mod_cast (hImem c).mp hcI |>.1
            exact hbase.trans hacR)
          simp only [Nat.add_sub_cancel_left] at hdiff
          have hpos : 0 ≤ z (c + (j + 1)) := hzc.trans (hz_mono hm')
          have habs : ((j + 1 : ℕ) : ℝ) * R ≤ |z (c + (j + 1))| := by
            rw [abs_of_nonneg hpos, Nat.cast_add, Nat.cast_one]
            simpa only [Nat.cast_add, Nat.cast_one] using hdiff.trans (sub_le_self _ hzc)
          simpa only [Nat.cast_add, Nat.cast_one] using hbound_of_abs hk habs
        calc
          (∑ m ∈ P, min 1 (1 / (b * (|z m| + 1)))) =
              ∑ j ∈ Finset.range (u - c), min 1 (1 / (b * (|z (c + j)| + 1))) := by
                rw [hPIco, Finset.sum_Ico_eq_sum_range]
          _ = (∑ j ∈ Finset.range (u - c - 1),
                min 1 (1 / (b * (|z (c + (j + 1))| + 1)))) +
              min 1 (1 / (b * (|z (c + 0)| + 1))) := by rw [hlen, Finset.sum_range_succ', Nat.add_sub_cancel]
          _ ≤ (∑ j ∈ Finset.range (u - c - 1),
                1 / (b * (((j : ℝ) + 1) * R + 1))) + 1 :=
            add_le_add (Finset.sum_le_sum hpoint) (min_le_left 1 _)
          _ ≤ (1 + Real.log R) / (b * R) + 1 := add_le_add_left (htail _ hNfloor) 1
          _ = 1 + (1 + Real.log R) / (b * R) := by ring
    have hnegative_core (c : ℕ) (hcpos : 0 < c) (hac : a ≤ c - 1)
        (hcu : c ≤ u) (hNIco : N = Finset.Ico a c) :
        (∑ m ∈ N, min 1 (1 / (b * (|z m| + 1)))) ≤
          1 + (1 + Real.log R) / (b * R) := by
      have hqN : c - 1 ∈ N := by
        rw [hNIco]
        exact Finset.mem_Ico.mpr ⟨hac, by omega⟩
      have hqI : c - 1 ∈ I := (hImem (c - 1)).mpr ⟨hac, by omega⟩
      have hzq : ¬0 ≤ z (c - 1) := (hNmem (c - 1)).mp hqN |>.2
      have hlen : c - a = (c - a - 1) + 1 := by omega
      have hKfloor : c - a - 1 ≤ ⌊R⌋₊ := by
        apply Nat.le_floor
        have hle : c - a - 1 ≤ u - a := by omega
        have hleR : ((c - a - 1 : ℕ) : ℝ) ≤ ((u - a : ℕ) : ℝ) := by exact_mod_cast hle
        exact hleR.trans hcard
      have hpoint : ∀ j ∈ Finset.range (c - a - 1),
          min 1 (1 / (b * (|z (a + j)| + 1))) ≤
            1 / (b * (((c - a - 1 - j : ℕ) : ℝ) * R + 1)) := by
        intro j hj
        have hjK : j < c - a - 1 := Finset.mem_range.mp hj
        have hm : a + j ∈ N := by
          rw [hNIco]
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hzm : ¬0 ≤ z (a + j) := (hNmem (a + j)).mp hm |>.2
        have hmq : a + j ≤ c - 1 := by omega
        have hdiff := hsquare_gap (c - 1) (a + j) hmq (by
          have hbase : R / 2 ≤ (a : ℝ) := by rw [← ha]; exact Nat.le_ceil _
          have hajN : a ≤ a + j := by omega
          have haj : (a : ℝ) ≤ ((a + j : ℕ) : ℝ) := by exact_mod_cast hajN
          exact hbase.trans haj)
        have hkj : c - a - 1 - j = (c - 1) - (a + j) := by omega
        rw [← hkj] at hdiff
        have hk : 0 < c - a - 1 - j := by omega
        apply hbound_of_abs hk
        rw [abs_of_neg (lt_of_not_ge hzm)]
        have hq : z (c - 1) < 0 := lt_of_not_ge hzq
        linarith
      calc
        (∑ m ∈ N, min 1 (1 / (b * (|z m| + 1)))) =
            ∑ j ∈ Finset.range (c - a), min 1 (1 / (b * (|z (a + j)| + 1))) := by
              rw [hNIco, Finset.sum_Ico_eq_sum_range]
        _ = (∑ j ∈ Finset.range (c - a - 1),
              min 1 (1 / (b * (|z (a + j)| + 1)))) +
            min 1 (1 / (b * (|z (a + (c - a - 1))| + 1))) := by
              rw [hlen, Finset.sum_range_succ, Nat.add_sub_cancel]
        _ ≤ (∑ j ∈ Finset.range (c - a - 1),
              1 / (b * (((c - a - 1 - j : ℕ) : ℝ) * R + 1))) + 1 :=
          add_le_add (Finset.sum_le_sum hpoint) (min_le_left 1 _)
        _ = (∑ j ∈ Finset.range (c - a - 1),
              1 / (b * (((j : ℝ) + 1) * R + 1))) + 1 := by
            congr 1
            calc
              (∑ j ∈ Finset.range (c - a - 1),
                  1 / (b * (((c - a - 1 - j : ℕ) : ℝ) * R + 1))) =
                ∑ j ∈ Finset.range (c - a - 1),
                  1 / (b * (((c - a - 1 - 1 - j + 1 : ℕ) : ℝ) * R + 1)) := by
                apply Finset.sum_congr rfl
                intro j hj
                have h : c - a - 1 - j = c - a - 1 - 1 - j + 1 := by
                  have := Finset.mem_range.mp hj
                  omega
                rw [h]
              _ = _ := by
                simpa only [Nat.cast_add, Nat.cast_one] using
                  (Finset.sum_range_reflect
                    (fun j => 1 / (b * (((j : ℝ) + 1) * R + 1))) (c - a - 1))
        _ ≤ (1 + Real.log R) / (b * R) + 1 := add_le_add_left (htail _ hKfloor) 1
        _ = 1 + (1 + Real.log R) / (b * R) := by ring
    have hNbound : (∑ m ∈ N, min 1 (1 / (b * (|z m| + 1)))) ≤
        1 + (1 + Real.log R) / (b * R) := by
      by_cases hN : N = ∅
      · rw [hN]
        simp only [Finset.sum_empty, zero_add]
        positivity
      · obtain ⟨m, hmN⟩ := Finset.nonempty_iff_ne_empty.mpr hN
        have hmI : m ∈ I := (hNmem m).mp hmN |>.1
        by_cases hP : P = ∅
        · have hNI : N = I := by
            ext x
            constructor
            · intro hx
              exact (hNmem x).mp hx |>.1
            · intro hxI
              apply (hNmem x).mpr
              refine ⟨hxI, ?_⟩
              intro hzx
              have hxempty : x ∈ (∅ : Finset ℕ) := by
                simpa [hP] using (hPmem x).mpr ⟨hxI, hzx⟩
              simpa using hxempty
          apply hnegative_core u (by have := (hImem m).mp hmI |>.2; omega)
            (by have := (hImem m).mp hmI |>.1; have := (hImem m).mp hmI |>.2; omega)
            le_rfl
          exact hNI.trans hIset.symm
        · generalize hc : P.min' (Finset.nonempty_iff_ne_empty.mpr hP) = c
          have hcP : c ∈ P := by rw [← hc]; exact P.min'_mem (Finset.nonempty_iff_ne_empty.mpr hP)
          have hcI : c ∈ I := (hPmem c).mp hcP |>.1
          have hzc : 0 ≤ z c := (hPmem c).mp hcP |>.2
          have hneg : ∀ x ∈ I, x < c → x ∈ N := by
            intro x hxI hxc
            have hxnotP : x ∉ P := by
              intro hxP
              have hle : c ≤ x := by rw [← hc]; exact P.min'_le x hxP
              omega
            apply (hNmem x).mpr
            refine ⟨hxI, ?_⟩
            intro hzx
            exact hxnotP ((hPmem x).mpr ⟨hxI, hzx⟩)
          have hmc : m < c := by
            by_contra h
            have hcm : c ≤ m := le_of_not_gt h
            exact (hNmem m).mp hmN |>.2 (hzc.trans (hz_mono hcm))
          have hcpos : 0 < c := by omega
          have hac : a ≤ c - 1 := by
            have ham : a ≤ m := (hImem m).mp hmI |>.1
            omega
          have hNIco : N = Finset.Ico a c := by
            ext x
            constructor
            · intro hx
              have hxI : x ∈ I := (hNmem x).mp hx |>.1
              have hxc : x < c := by
                by_contra h
                have hcx : c ≤ x := le_of_not_gt h
                exact (hNmem x).mp hx |>.2 (hzc.trans (hz_mono hcx))
              exact Finset.mem_Ico.mpr ⟨(hImem x).mp hxI |>.1, hxc⟩
            · intro hx
              have hx' := Finset.mem_Ico.mp hx
              have hxI : x ∈ I := (hImem x).mpr
                ⟨hx'.1, hx'.2.trans ((hImem c).mp hcI |>.2)⟩
              exact hneg x hxI hx'.2
          exact hnegative_core c hcpos hac ((hImem c).mp hcI |>.2).le hNIco
    calc
      (∑ m ∈ P, min 1 (1 / (b * (|z m| + 1)))) +
          (∑ m ∈ N, min 1 (1 / (b * (|z m| + 1)))) ≤
        (1 + (1 + Real.log R) / (b * R)) + (1 + (1 + Real.log R) / (b * R)) :=
      add_le_add hPbound hNbound
      _ = 2 + 2 * (1 + Real.log R) / (b * R) := by ring

/-- LEAF: L6: Square-side weight (f2 bound).
Let Y ≥ 4, P ≥ 1, z₀ = Y^(1/4) P^(-2), and assume e ≤ z₀ and z₀² ≤ √Y/2.
Then for every m ∈ SW (the square root window):
0 ≤ f2Weight(z₀, m) ≤ 2 / log z₀.
Proof: z₀ ≤ √m since m ≥ √Y/2 ≥ z₀². Nonnegativity is proved `f2Weight_nonneg`.
By `f2_integral_le`, f2Weight(z₀, m) ≤ 1/log m + 1/log z₀. Since m ≥ z₀, 1/log m ≤ 1/log z₀. -/
theorem LEAF_L6_square_side_weight {Y P : ℝ} (hY : 4 ≤ Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2) :
    ∀ m ∈ squareWindow Y, 0 ≤ f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) ∧
      f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) ≤ 2 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := by
  intro m hm
  generalize hz0 : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = z0 at hz0e hz0sq ⊢
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
  have hz1 : 1 < z0 := he1.trans_le hz0e
  have hzpos : 0 < z0 := by linarith
  have hmlo : Real.sqrt Y / 2 ≤ (m : ℝ) := (Finset.mem_filter.mp hm).2.1
  have hzmsq : z0 ^ 2 ≤ (m : ℝ) := hz0sq.trans hmlo
  have hzu : z0 ≤ Real.sqrt (m : ℝ) := by
    have h := Real.sqrt_le_sqrt hzmsq
    rwa [Real.sqrt_sq hzpos.le] at h
  have hzm : z0 ≤ (m : ℝ) := by
    have hzle : z0 ≤ z0 ^ 2 := by nlinarith
    exact hzle.trans hzmsq
  have hlog : Real.log z0 ≤ Real.log (m : ℝ) := Real.log_le_log hzpos hzm
  have hrec : 1 / Real.log (m : ℝ) ≤ 1 / Real.log z0 :=
    one_div_le_one_div_of_le (Real.log_pos hz1) hlog
  refine ⟨BlockSplit628.f2Weight_nonneg z0 (m : ℝ) hz0e hzu, ?_⟩
  have hint := BlockSplit628.f2_integral_le z0 (m : ℝ) hz0e hzu
  unfold f2Weight
  calc
    1 / Real.log (m : ℝ) + ∫ t in z0..Real.sqrt (m : ℝ),
        1 / (t * Real.log t * Real.log ((m : ℝ) / t)) ≤
        1 / Real.log z0 + 1 / Real.log z0 := add_le_add hrec hint
    _ = 2 / Real.log z0 := by ring

/-- LEAF: L7: Tail bound for one q, uniform in the window.
For all real X ≥ 3 and 0 < Y ≤ X with R = √Y ≥ 2, all P ≥ 1 with z₀ as in L6
(so e ≤ z₀ and z₀² ≤ R/2), all 0 < b ≤ 1/2 and all n:
|∫_{-1/2}^{1/2} F - ∫_{-b}^{b} F| ≤ (24 / log z₀) (2 + 2(1 + log R)/(bR)),
where F = e(-nβ) T₁(X,Y,β) T₂(Y,P,β).
No relation between Y and X beyond Y ≤ X is needed.
This lemma replaces `tail_bound`/`kernel_sum_bound` and removes their ε ≤ 7/18 restriction. -/
theorem LEAF_L7_tail_bound_uniform {X Y P : ℝ} {n : ℕ} {b : ℝ}
    (hX : 3 ≤ X) (hY : 0 < Y) (hYX : Y ≤ X)
    (hR : 2 ≤ Real.sqrt Y) (hP : 1 ≤ P)
    (hz0e : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))
    (hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2)
    (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β -
      ∫ β in (-b)..b,
        (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
          T1 X Y β * T2 Y P β‖ ≤
    24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) *
      (2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) := by
  generalize hz0 : Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = z at hz0e hz0sq ⊢
  generalize hRdef : Real.sqrt Y = R at hR hz0sq ⊢
  have hR1 : 1 ≤ R := by linarith
  have hRlog : 0 ≤ Real.log R := Real.log_nonneg hR1
  have hbRpos : 0 < b * R := mul_pos hb (by linarith)
  have hEpos : 0 < 2 + 2 * (1 + Real.log R) / (b * R) := by positivity
  have he1 : (1 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    norm_num at h ⊢
  have hzlog : 0 < Real.log z := Real.log_pos (he1.trans_le hz0e)
  have hf (β : ℝ) :
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) =
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply]
    congr 2
    push_cast
    ring
  simp_rw [hf]
  have hprod (β : ℝ) :
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * T1 X Y β * T2 Y P β =
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) :=
    mul_assoc _ _ _
  simp_rw [hprod]
  have hcont : Continuous (fun β : ℝ =>
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) :=
    ((fourier (-(n : ℤ))).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (T1T2_continuous X Y P)
  have hFi : IntervalIntegrable (fun β : ℝ =>
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β))
      MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) := hcont.intervalIntegrable _ _
  have hlen : (1 / 2 : ℝ) - (-(1 / 2)) = 1 := by ring
  rw [intervalIntegral.integral_sub hFi intervalIntegrable_const,
    intervalIntegral.integral_const, hlen, one_smul]
  have ht := BlockSplit628.tail_kernel_identity X Y P b n
  rw [hz0] at ht
  have hn := congrArg norm ht
  rw [Complex.norm_real, Real.norm_eq_abs] at hn
  rw [hn, Finset.sum_comm]
  have hk (k : ℤ) :
      (if k = 0 then (1 : ℝ) else 0) -
        (if k = 0 then 2 * b else Real.sin (2 * Real.pi * (k : ℝ) * b) /
          (Real.pi * (k : ℝ))) =
      (if k = 0 then (1 : ℝ) - 2 * b else
        -Real.sin (2 * Real.pi * (k : ℝ) * b) / (Real.pi * (k : ℝ))) := by
    split_ifs <;> simp [neg_div]
  simp_rw [hk]
  have hopen : Real.exp 1 ≤ z := hz0e
  have hsquare : squareWindow Y = Finset.Ico ⌈Real.sqrt Y / 2⌉₊ ⌈Real.sqrt Y⌉₊ := by
    ext m
    simp only [squareWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
      Nat.ceil_le, Nat.lt_ceil]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.le), h⟩
  rw [hRdef] at hsquare
  have hsqIcc : ∀ (a u : ℕ), 0 < u → Finset.Ico a u = Finset.Icc a (u - 1) := by
    intro a u hu
    ext m
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · intro hm
      exact ⟨hm.1, by omega⟩
    · intro hm
      exact ⟨hm.1, by omega⟩
  have hshell (t : ℤ) :
      (∑ m ∈ squareWindow Y, min 1 (1 / (b * (|((t + (m : ℤ) ^ 2 : ℤ) : ℝ)| + 1)))) ≤
        2 + 2 * (1 + Real.log R) / (b * R) := by
    have hceilR : 0 < ⌈R⌉₊ := Nat.ceil_pos.mpr (by linarith)
    rw [hsquare, hsqIcc (⌈R / 2⌉₊) (⌈R⌉₊) hceilR]
    exact LEAF_L5_shell_lemma_for_squares hR hb hb'
  obtain ⟨W, m_lo, N, hshape, hSum, hlog, hlo⟩ :=
    LEAF_L4_log_weight_on_window hX hY hYX
  have hSumReal (c : ℕ → ℝ) :
      (∑ m ∈ primeWindow X Y, (1 / Real.log (m : ℝ)) * c m) = ∑ m ∈ W, (1 / Real.log (m : ℝ)) * c m := by
    have hh := hSum (fun m => (c m : ℂ))
    exact_mod_cast hh
  by_cases hW : W = ∅
  · have hzero (m2 : ℕ) :
        (∑ m1 ∈ primeWindow X Y,
          1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
            (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) = 0 := by
      have hh := hSumReal (fun m1 => f2Weight z (m2 : ℝ) *
        (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)))
      rw [hW] at hh
      simpa only [Finset.sum_empty, ← mul_assoc] using hh
    rw [show (∑ m2 ∈ squareWindow Y, ∑ m1 ∈ primeWindow X Y,
      1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
        (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else
          -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b
          (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) =
        ∑ m2 ∈ squareWindow Y, (0 : ℝ) by
      apply Finset.sum_congr rfl
      intro m2 hm2
      exact hzero m2]
    simp only [Finset.sum_const_zero, abs_zero]
    positivity
  · have hshape' := hshape.resolve_left hW
    have hlog := hlog.resolve_left hW
    have hlo := hlo.resolve_left hW
    have hWI : W = Finset.Ico m_lo (m_lo + N + 1) := by
      rw [hshape']
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · intro hm
        exact ⟨hm.1, by omega⟩
      · intro hm
        exact ⟨hm.1, by omega⟩
    have hY4 : 4 ≤ Y := by
      have hs : (2 : ℝ) ≤ Real.sqrt Y := by rw [hRdef]; exact hR
      have hsq := Real.sq_sqrt hY.le
      nlinarith [mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 2) hs]
    generalize hw : (fun i : ℕ => 1 / Real.log ((m_lo + i : ℕ) : ℝ)) = w
    have hw0 : w 0 = 1 / Real.log (m_lo : ℝ) := by rw [← hw]; simp
    have hwN : w N = 1 / Real.log ((m_lo + N : ℕ) : ℝ) := by rw [← hw]
    have hmem (m : ℕ) (hm : m ∈ Finset.Icc m_lo (m_lo + N)) :
        1 < (m : ℝ) ∧ 0 < Real.log (m : ℝ) ∧ Real.log (m : ℝ) ≥ Real.log (m_lo : ℝ) :=
      hlog m (by rw [hshape']; exact hm)
    have hwmono : ∀ i, i < N → w i ≥ w (i + 1) := by
      intro i hi
      have hmi := hmem (m_lo + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hmip := hmem (m_lo + (i + 1))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← hw]
      apply one_div_le_one_div_of_le hmi.2.1
      have hcast : ((m_lo + i : ℕ) : ℝ) ≤ ((m_lo + (i + 1) : ℕ) : ℝ) := by
        apply Nat.cast_le.mpr
        exact (by omega : m_lo + i ≤ m_lo + (i + 1))
      exact Real.log_le_log (by linarith [hmi.1]) hcast
    have hwnnonneg : ∀ i, i ≤ N → 0 ≤ w i := by
      intro i hi
      have hmi := hmem (m_lo + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [← hw]
      exact div_nonneg zero_le_one hmi.2.1.le
    have hw0lt : w 0 < 3 / 2 := by rw [hw0]; exact hlo
    have hwNnonneg : 0 ≤ w N := hwnnonneg N le_rfl
    have hvarnonneg : ∀ i, i < N → 0 ≤ w i - w (i + 1) := by
      intro i hi
      exact sub_nonneg.mpr (hwmono i hi)
    generalize hE : (2 + 2 * (1 + Real.log R) / (b * R)) = E
    have hEnonneg : 0 ≤ E := by rw [← hE]; exact hEpos.le
    have hfac (m2 : ℕ) :
        (∑ m1 ∈ primeWindow X Y,
          1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
            (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) =
          f2Weight z m2 * ∑ i ∈ Finset.range (N + 1),
            w i * (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (((m_lo : ℤ) + (m2 : ℤ) ^ 2 - (n : ℤ)) + i) := by
      have hr := hSumReal (fun m1 => f2Weight z m2 *
        (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)))
      simp only [← mul_assoc] at hr
      rw [hr, hWI, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      have hlen : m_lo + N + 1 - m_lo = N + 1 := by omega
      rw [hlen]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hw]
      have hind : -(n : ℤ) + ((m_lo + i : ℕ) : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) =
          (((m_lo : ℤ) + (m2 : ℤ) ^ 2 - (n : ℤ)) + i) := by push_cast; ring
      rw [hind]
      push_cast
      ring
    have hinner (m2 : ℕ) (hm2 : m2 ∈ squareWindow Y) :
        |∑ m1 ∈ primeWindow X Y,
          1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
            (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
          (2 / Real.log z) * (4 * (
            w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
            w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1))))) := by
      have hf2 : 0 ≤ f2Weight z (m2 : ℝ) ∧
          f2Weight z (m2 : ℝ) ≤ 2 / Real.log z := by
        have he := hz0e
        have hs := hz0sq
        rw [← hz0] at he hs ⊢
        rw [← hRdef] at hs
        exact LEAF_L6_square_side_weight hY4 hP he hs m2 hm2
      rw [hfac, abs_mul, abs_of_nonneg hf2.1]
      have hAbel := LEAF_L3_refined_abel_bound
        (N := N) (s := ((m_lo : ℤ) + (m2 : ℤ) ^ 2 - (n : ℤ))) (b := b) (w := w)
        hb hb' hwmono hwnnonneg
      have hf2nonneg := hf2.1
      have hf2upper := hf2.2
      have hbound : |∑ i ∈ Finset.range (N + 1),
          w i * (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (((m_lo : ℤ) + (m2 : ℤ) ^ 2 - (n : ℤ)) + i)| ≤
          4 * (w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
            w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1)))) := by
        simpa only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one,
          Int.cast_pow, Nat.cast_pow] using hAbel
      have hleft := mul_le_mul_of_nonneg_left hbound hf2nonneg
      have hAnon : 0 ≤ 4 * (
            w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
            w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1)))) := by
        have hw0nonneg := hwnnonneg 0 (Nat.zero_le N)
        have hweight : ∀ i ∈ Finset.range N, 0 ≤ w i - w (i + 1) := by
          intro i hi
          exact hvarnonneg i (Finset.mem_range.mp hi)
        have hg0 : 0 ≤ min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) :=
          le_min zero_le_one (div_nonneg zero_le_one (by positivity))
        have hg1 : 0 ≤ min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) :=
          le_min zero_le_one (div_nonneg zero_le_one (by positivity))
        have hiter : ∀ i ∈ Finset.range N, 0 ≤
            min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1))) :=
          fun i _ => le_min zero_le_one (div_nonneg zero_le_one (by positivity))
        exact mul_nonneg (by norm_num)
          (add_nonneg (add_nonneg (mul_nonneg hwNnonneg hg0) (mul_nonneg (hwnnonneg 0 (Nat.zero_le N)) hg1))
            (Finset.sum_nonneg (fun i hi => mul_nonneg (hweight i hi) (hiter i hi))))
      exact hleft.trans (mul_le_mul_of_nonneg_right hf2upper hAnon)
    have hsum_bound :
        (∑ m2 ∈ squareWindow Y, (2 / Real.log z) * (4 * (
          w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
          w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
          ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
            min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1)))))) ≤
        (2 / Real.log z) * (4 * (
          w N * E + w 0 * E + ∑ i ∈ Finset.range N, (w i - w (i + 1)) * E)) := by
      have hterms :
          (∑ m2 ∈ squareWindow Y, (
            w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
            w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
            ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1))))) ≤
          w N * E + w 0 * E + ∑ i ∈ Finset.range N, (w i - w (i + 1)) * E := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have htN := hshell (((m_lo : ℤ) + N - (n : ℤ)))
        have ht0 := hshell (((m_lo : ℤ) - 1 - (n : ℤ)))
        have hNle : (∑ m2 ∈ squareWindow Y, w N *
            min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1)))) ≤ w N * E := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ hwNnonneg
          have hh := hshell ((m_lo : ℤ) + N - (n : ℤ))
          rw [hE] at hh
          convert hh using 1
          apply Finset.sum_congr rfl
          intro m hm
          push_cast
          ring
        have h0le : (∑ m2 ∈ squareWindow Y, w 0 *
            min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1)))) ≤ w 0 * E := by
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (hwnnonneg 0 (Nat.zero_le N))
          have hh := hshell ((m_lo : ℤ) - 1 - (n : ℤ))
          rw [hE] at hh
          convert hh using 1
          apply Finset.sum_congr rfl
          intro m hm
          push_cast
          ring
        have hvle :
            (∑ m2 ∈ squareWindow Y, ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
              min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1)))) ≤
              ∑ i ∈ Finset.range N, (w i - w (i + 1)) * E := by
          rw [Finset.sum_comm]
          apply Finset.sum_le_sum
          intro i hi
          rw [← Finset.mul_sum]
          have hvi : 0 ≤ w i - w (i + 1) := hvarnonneg i (Finset.mem_range.mp hi)
          apply mul_le_mul_of_nonneg_left _ hvi
          have hh := hshell ((m_lo : ℤ) + i - (n : ℤ))
          rw [hE] at hh
          convert hh using 1
          apply Finset.sum_congr rfl
          intro m hm
          push_cast
          ring
        exact add_le_add (add_le_add hNle h0le) hvle
      calc
        (∑ m2 ∈ squareWindow Y, (2 / Real.log z) * (4 * (
          w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
          w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
          ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
            min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1)))))) =
          (2 / Real.log z) * (4 * (
            ∑ m2 ∈ squareWindow Y, (
              w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
              w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
              ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
                min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1)))))) := by
              symm
              rw [Finset.mul_sum, Finset.mul_sum]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left hterms (by norm_num)
          · exact div_nonneg (by norm_num) hzlog.le
    have houter :
        |∑ m2 ∈ squareWindow Y, ∑ m1 ∈ primeWindow X Y,
          1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
            (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
          (2 / Real.log z) * (4 * (
            w N * E + w 0 * E + ∑ i ∈ Finset.range N, (w i - w (i + 1)) * E)) := by
      calc
        |∑ m2 ∈ squareWindow Y, ∑ m1 ∈ primeWindow X Y,
          1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
            (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
          ∑ m2 ∈ squareWindow Y, |∑ m1 ∈ primeWindow X Y,
            1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
              (fun (bb : ℝ) (kk : ℤ) => if kk = 0 then (1 : ℝ) - 2 * bb else -Real.sin (2 * Real.pi * (kk : ℝ) * bb) / (Real.pi * (kk : ℝ))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m2 ∈ squareWindow Y, (2 / Real.log z) * (4 * (
          w N * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + N)| + 1))) +
          w 0 * min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n - 1)| + 1))) +
          ∑ i ∈ Finset.range N, (w i - w (i + 1)) *
            min 1 (1 / (b * (|((m_lo : ℝ) + (m2 : ℝ) ^ 2 - n + i)| + 1))))) := by
            apply Finset.sum_le_sum
            intro m2 hm2
            exact hinner m2 hm2
        _ ≤ _ := hsum_bound
    have hvar : (∑ i ∈ Finset.range N, (w i - w (i + 1)) * E) = (w 0 - w N) * E := by
      rw [← Finset.sum_mul, Finset.sum_range_sub']
    have hB : w N * E + w 0 * E + ∑ i ∈ Finset.range N, (w i - w (i + 1)) * E = 2 * w 0 * E := by
      rw [hvar]
      ring
    calc
      _ ≤ (2 / Real.log z) * (4 * (
          w N * E + w 0 * E + ∑ i ∈ Finset.range N, (w i - w (i + 1)) * E)) := houter
      _ = (2 / Real.log z) * (4 * (2 * w 0 * E)) := by rw [hB]
      _ ≤ (2 / Real.log z) * (4 * (2 * (3 / 2) * E)) := by
        have hw0nonneg : 0 ≤ w 0 := hwnnonneg 0 (Nat.zero_le N)
        gcongr
      _ = 24 / Real.log z * E := by ring

/-- LEAF: L8: Arc sum on the low-θ₂ range.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₈ such that for X ≥ X₈ and
Y^(2/3+η) P^(-4) ≤ H ≤ Y P^(-4), the identity of Step 1 holds.
Proof: apply `widths_small` with K = Y^(2/3), using 4P^6 ≤ X^(7/18) ≤ K ≤ Y;
K P^(-4) ≤ Y^(2/3+η) P^(-4) ≤ H (needs Y ≥ 1); then apply `termA_eq_general`. -/
theorem LEAF_L8_arc_sum_low_theta {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X8 : ℝ, ∀ X H : ℝ, X8 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
              ∫ β in Set.Ioc (0 : ℝ) 1 ∩ arc (H / (Real.log X ^ B)) v,
                (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
                  T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β := by
  sorry

/-- LEAF: L9: Parameters and constant.
For all B > 0, 0 < ε ≤ 5/6, η > 0 there is X₉ such that for X ≥ X₉, with
L = log X, P = L^B, Y = X^(7/12+ε/2), R = √Y, z₀ = Y^(1/4) P^(-2):
(a) L ≥ 2 and P ≥ 1;
(b) 4P^6 ≤ X^(7/18);
(c) P^3/Y ≤ 1/2 (so 0 < b_q ≤ 1/2 for 1 ≤ q ≤ P) and Y P^(-3) > 1;
(d) z₀ ≥ e;
(e) P^4 ≥ 2 (equivalent to z₀² ≤ R/2);
(f) log z₀ ≥ L/10 (from log z₀ ≥ 7/48 L - 2B log L);
(g) 480 P/L ≤ 480 R P^(-1/4); also 1+log R ≤ L, since Y ≤ X.
All of (a)–(g) are "a fixed power of X beats a power of log X", uniform in ε because X^(7/12) ≤ Y ≤ X.
Then the leaf holds with C = 960, X₀ = max(X₈, X₉, threshold of R_gt_one). -/
theorem LEAF_L9_parameters {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X9 : ℝ, ∀ X : ℝ, X9 ≤ X →
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
  have hG6 : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 6)‖ ≤ (1 / 4 : ℝ) * ‖X ^ (7 / 18 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 6)
      (show (0 : ℝ) < 7 / 18 by norm_num)).bound (by norm_num)
  have hG3 : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 3)‖ ≤ (1 / 2 : ℝ) * ‖X ^ (7 / 12 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 3)
      (show (0 : ℝ) < 7 / 12 by norm_num)).bound (by norm_num)
  have hGz : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 2)‖ ≤ (Real.exp 1)⁻¹ * ‖X ^ (7 / 48 : ℝ)‖ :=
    (isLittleO_log_rpow_rpow_atTop (B * 2)
      (show (0 : ℝ) < 7 / 48 by norm_num)).bound (inv_pos.mpr (Real.exp_pos 1))
  have hGP : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * (5 / 4))‖ ≤ ‖X ^ (7 / 24 : ℝ)‖ := by
    have h := (isLittleO_log_rpow_rpow_atTop (B * (5 / 4))
      (show (0 : ℝ) < 7 / 24 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    simpa only [one_mul] using h
  have hloglogO : (fun x : ℝ => Real.log (Real.log x)) =o[Filter.atTop]
      (fun x : ℝ => Real.log x) := by
    change ((Real.log ∘ Real.log) =o[Filter.atTop] ((fun x : ℝ => x) ∘ Real.log))
    simpa only [Real.rpow_one] using
      ((isLittleO_log_rpow_rpow_atTop (1 : ℝ)
        (show (0 : ℝ) < 1 by norm_num)).comp_tendsto Real.tendsto_log_atTop)
  have hGloglog : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log (Real.log X)‖ ≤ (11 / (480 * B)) * ‖Real.log X‖ := by
    have hbound := hloglogO.bound (div_pos (by norm_num : (0 : ℝ) < 11)
      (by positivity : 0 < 480 * B))
    simpa only [Function.comp_def] using hbound
  have hP2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((Filter.Tendsto.comp (tendsto_rpow_atTop hB) Real.tendsto_log_atTop).eventually_ge_atTop 2)
  obtain ⟨Xr, hR⟩ := BlockSplit628.R_gt_one B hB ε hε
  have hL2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have hall : ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧
      let L := Real.log X
      let P := L ^ B
      let Y := windowY X ε
      let R := Real.sqrt Y
      let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
      2 ≤ L ∧ 1 ≤ P ∧
      4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) ∧
      P ^ 3 / Y ≤ 1 / 2 ∧ 1 < Y * P ^ (-3 : ℤ) ∧
      Real.exp 1 ≤ z0 ∧
      P ^ 4 ≥ 2 ∧
      Real.log z0 ≥ L / 10 ∧
      480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) ∧
      1 + Real.log R ≤ L := by
    filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hG6, hG3, hGz, hGP,
      hGloglog, hP2, hL2, Filter.eventually_atTop.mpr ⟨Xr, hR⟩] with X hX hb6 hb3 hbz hbP
      hLoglog P2 hL hRone
    dsimp only
    let L := Real.log X
    let P := L ^ B
    let Y := windowY X ε
    let R := Real.sqrt Y
    let s := 7 / 12 + ε / 2
    have hX0 : 0 < X := by linarith
    have hX1 : 1 ≤ X := by linarith
    have hL0 : 0 < L := by dsimp [L]; linarith
    have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
    have hP1 : 1 ≤ P := by dsimp [P, L]; linarith
    have hYlo : X ^ (7 / 12 : ℝ) ≤ Y := by
      dsimp [Y, windowY]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hY0 : 0 < Y := (Real.rpow_pos_of_pos hX0 _).trans_le hYlo
    have hlogY : Real.log Y = s * L := by
      dsimp [Y, windowY, s, L]
      exact Real.log_rpow hX0 _
    have hnormL : ‖Real.log X‖ = L := by
      rw [Real.norm_of_nonneg hL0.le]
    have hpow6 : L ^ (B * 6) = P ^ (6 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow6] at hb6
    have hfour : 4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) := by linarith
    have hpow3 : L ^ (B * 3) = P ^ (3 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow3] at hb3
    have hthird : P ^ 3 / Y ≤ 1 / 2 := by
      apply (div_le_iff₀ hY0).2
      nlinarith
    have hpow2 : L ^ (B * 2) = P ^ (2 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow2] at hbz
    have hA : X ^ (7 / 48 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      change X ^ (7 / 48 : ℝ) ≤ (X ^ s) ^ (1 / 4 : ℝ)
      rw [← Real.rpow_mul hX0.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      dsimp [s]
      linarith
    have he : Real.exp 1 * P ^ (2 : ℕ) ≤ Y ^ (1 / 4 : ℝ) := by
      calc
        Real.exp 1 * P ^ (2 : ℕ) ≤ Real.exp 1 * ((Real.exp 1)⁻¹ * Y ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hbz.trans (mul_le_mul_of_nonneg_left hA
            (inv_nonneg.mpr (Real.exp_pos 1).le))) (Real.exp_pos 1).le
        _ = Y ^ (1 / 4 : ℝ) := by field_simp [Real.exp_ne_zero]
    have hz : Real.exp 1 ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv]
      exact (le_div_iff₀ (pow_pos hP0 2)).2 he
    have hpfour : P ^ 4 ≥ 2 := by
      calc
        (2 : ℝ) ≤ 2 ^ 4 := by norm_num
        _ ≤ P ^ 4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) P2 4
    have hll0 : 0 ≤ Real.log L := Real.log_nonneg (by dsimp [L]; linarith)
    rw [Real.norm_of_nonneg hll0, hnormL] at hLoglog
    have hsmall : 2 * B * Real.log L ≤ (7 / 48 - 1 / 10) * L := by
      calc
        2 * B * Real.log L ≤ 2 * B * ((11 / (480 * B)) * L) :=
          mul_le_mul_of_nonneg_left hLoglog (by positivity)
        _ = (7 / 48 - 1 / 10) * L := by field_simp [hB.ne']; ring
    have hlogz : Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) =
        (1 / 4 : ℝ) * (s * L) - 2 * (B * Real.log L) := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hY0 _).ne' (zpow_pos hP0 _).ne',
        Real.log_rpow hY0, hlogY, Real.log_zpow]
      have hlogP : Real.log P = B * Real.log L := by
        dsimp [P]
        exact Real.log_rpow hL0 _
      rw [hlogP]
      push_cast
      ring
    have hsL : 7 / 12 * L ≤ s * L := by
      apply mul_le_mul_of_nonneg_right _ hL0.le
      dsimp [s]
      linarith
    have hstrong : Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ≥ L / 10 := by
      calc
        L / 10 ≤ (1 / 4 : ℝ) * (7 / 12 * L) - (7 / 48 - 1 / 10) * L := by ring_nf; linarith
        _ ≤ (1 / 4 : ℝ) * (s * L) - 2 * (B * Real.log L) := sub_le_sub
          (mul_le_mul_of_nonneg_left hsL (by norm_num)) (by simpa only [mul_assoc] using hsmall)
        _ = Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := hlogz.symm
    have hpow54 : L ^ (B * (5 / 4)) = P ^ (5 / 4 : ℝ) := by
      dsimp [P]
      rw [← Real.rpow_mul hL0.le]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow54] at hbP
    have hRlow : X ^ (7 / 24 : ℝ) ≤ R := by
      rw [show R = Y ^ (1 / 2 : ℝ) from by dsimp [R]; exact Real.sqrt_eq_rpow _]
      change X ^ (7 / 24 : ℝ) ≤ (X ^ s) ^ (1 / 2 : ℝ)
      rw [← Real.rpow_mul hX0.le]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      dsimp [s]
      linarith
    have hP54 : P ^ (5 / 4 : ℝ) ≤ L * R := by
      calc
        P ^ (5 / 4 : ℝ) ≤ X ^ (7 / 24 : ℝ) := hbP
        _ ≤ R := hRlow
        _ ≤ L * R := by
          have hR0 : 0 ≤ R := Real.sqrt_nonneg _
          calc
            R = 1 * R := by ring
            _ ≤ L * R := mul_le_mul_of_nonneg_right (by linarith) hR0
    have hP5 : P * P ^ (1 / 4 : ℝ) ≤ L * R := by
      calc
        P * P ^ (1 / 4 : ℝ) = P ^ (1 : ℝ) * P ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = P ^ (1 + 1 / 4 : ℝ) := (Real.rpow_add hP0 _ _).symm
        _ = P ^ (5 / 4 : ℝ) := by norm_num
        _ ≤ L * R := hP54
    have hmain : P ≤ L * R * P ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hP0.le]
      change P ≤ (L * R) / P ^ (1 / 4 : ℝ)
      exact (le_div_iff₀ (Real.rpow_pos_of_pos hP0 _)).2 hP5
    have hratio : P / L ≤ R * P ^ (-(1 / 4 : ℝ)) := by
      apply (div_le_iff₀ hL0).2
      calc
        P ≤ L * R * P ^ (-(1 / 4 : ℝ)) := hmain
        _ = R * P ^ (-(1 / 4 : ℝ)) * L := by ring
    have hratio' : 480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) := by
      calc
        480 * P / L = 480 * (P / L) := by ring
        _ ≤ 480 * (R * P ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by norm_num)
        _ = 480 * R * P ^ (-(1 / 4 : ℝ)) := by ring
    have hlogR : Real.log R = s * L / 2 := by
      dsimp [R]
      rw [Real.log_sqrt hY0.le, hlogY]
    have hsle : s * L ≤ L := by
      calc
        s * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by dsimp [s]; linarith) hL0.le
        _ = L := one_mul _
    have hRone' : 1 < windowY X ε * (Real.log X ^ B) ^ (-3 : ℤ) := by
      have hr' := hRone
      change 1 < Y * P ^ (-2 : ℤ) / P at hr'
      have hp : P ^ (-3 : ℤ) = P ^ (-2 : ℤ) / P := by
        rw [show (-3 : ℤ) = -2 - 1 by norm_num, zpow_sub₀ hP0.ne', zpow_one]
      change 1 < Y * P ^ (-3 : ℤ)
      rw [mul_div_assoc, ← hp] at hr'
      exact hr'
    exact ⟨hX, hL, hP1, hfour, hthird, hRone', hz, hpfour,
      hstrong, hratio', by rw [hlogR]; nlinarith⟩
  obtain ⟨X9, hX9⟩ := Filter.eventually_atTop.mp hall
  exact ⟨X9, fun X hX => (hX9 X hX).2⟩

/-- LEAF: L10: Assembly of the tail bound for one q using L3–L7.
For all B > 0, 0 < ε ≤ 5/6, η > 0, there exists C₇ such that for all X ≥ max(X₈, X₉)
and H in the range, for all n : ℕ and all q ≤ P = log X ^ B,
|T_q| ≤ C₇ * √Y * P^(-1/4), where T_q = ∫_{-1/2}^{1/2} F - ∫_{-b_q}^{b_q} F.
This combines L3 (refined Abel), L4 (log weight), L5 (shell lemma), L6 (f2 weight),
and L7 (uniform tail bound). -/
theorem LEAF_L10_tail_assembly {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C7 X10 : ℝ, 0 < C7 ∧ ∀ X H : ℝ, X10 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n : ℕ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        let Y := windowY X ε
        let P := Real.log X ^ B
        let b_q := P ^ 3 / (q * Y)
        let z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
        ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β -
          ∫ β in (-b_q)..b_q,
            (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
              T1 X Y β * T2 Y P β‖ ≤
          960 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  refine ⟨960, max X9 (Real.exp 12), by norm_num, ?_⟩
  intro X H hX hlo hhi n q hq1 hqP
  dsimp only
  let L := Real.log X
  let P := L ^ B
  let Y := windowY X ε
  let R := Real.sqrt Y
  let z := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let b := P ^ 3 / ((q : ℝ) * Y)
  have hX9 : X9 ≤ X := (le_max_left _ _).trans hX
  have hparams' := hparams X hX9
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hXe : Real.exp 12 ≤ X := (le_max_right _ _).trans hX
  have hX3 : 3 ≤ X := by
    have hh := Real.add_one_le_exp (12 : ℝ)
    norm_num at hh ⊢
    linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLbig : 12 ≤ L := by
    have hh := Real.log_le_log (Real.exp_pos 12) hXe
    rw [Real.log_exp] at hh
    exact hh
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hYlo : X ^ (7 / 12 : ℝ) ≤ Y := by
    dsimp [Y, windowY]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hY0 : 0 < Y := (Real.rpow_pos_of_pos hX0 _).trans_le hYlo
  have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := by
    dsimp [Y, windowY, L]
    exact Real.log_rpow hX0 _
  have hseven : 7 ≤ Real.log Y := by
    rw [hlogY]
    calc
      (7 : ℝ) = (7 / 12 : ℝ) * 12 := by norm_num
      _ ≤ (7 / 12 : ℝ) * L := mul_le_mul_of_nonneg_left hLbig (by norm_num)
      _ ≤ (7 / 12 + ε / 2) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hY4 : 4 ≤ Y := by
    have hY7 : Real.exp 7 ≤ Y := by rw [← Real.exp_log hY0]; exact Real.exp_le_exp.mpr hseven
    have hh := Real.add_one_le_exp (7 : ℝ)
    norm_num at hh ⊢
    linarith
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    calc
      X ^ (7 / 12 + ε / 2 : ℝ) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one _
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR2 : 2 ≤ R := by
    have hsqrt := Real.sqrt_le_sqrt hY4
    have hs4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4] at hsqrt
    exact hsqrt
  have hlogR0 : 0 ≤ Real.log R := Real.log_nonneg (by linarith [hR2])
  have hYs : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num [R, Real.sqrt_eq_rpow]
  have hp4sq : (P ^ (-2 : ℤ)) ^ (2 : ℕ) = (P ^ (4 : ℕ))⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num [zpow_neg, zpow_ofNat]
  have hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2 := by
    change (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ R / 2
    have hinv : (P ^ (4 : ℕ))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hP4
    rw [mul_pow, hYs, hp4sq]
    calc
      R * (P ^ (4 : ℕ))⁻¹ ≤ R * (2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv hR0.le
      _ = R / 2 := by ring
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b ≤ 1 / 2 := by
    have hh := (div_le_iff₀ hY0).mp hthird
    have hqY : Y ≤ (q : ℝ) * Y := by
      calc
        Y = 1 * Y := by ring
        _ ≤ (q : ℝ) * Y := mul_le_mul_of_nonneg_right hq1r hY0.le
    change P ^ 3 / ((q : ℝ) * Y) ≤ 1 / 2
    apply (div_le_iff₀ (mul_pos hq0 hY0)).2
    nlinarith
  have ht := LEAF_L7_tail_bound_uniform (X := X) (Y := Y) (P := P) (n := n)
    (b := b) hX3 hY0 hYX hR2 hP1 hz0e hz0sq hb hb'
  change ‖∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β -
    ∫ β in (-b)..b,
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) *
        T1 X Y β * T2 Y P β‖ ≤ 960 * R * P ^ (-(1 / 4 : ℝ))
  change _ ≤ 24 / Real.log z * (2 + 2 * (1 + Real.log R) / (b * R)) at ht
  have hz1 : 1 < z := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have hh := Real.add_one_le_exp (1 : ℝ)
      norm_num at hh ⊢
    exact he1.trans_le hz0e
  have hzlog : 0 < Real.log z := Real.log_pos hz1
  have hYR : Y = R * R := by
    dsimp [R]
    exact (Real.mul_self_sqrt hY0.le).symm
  have hBR : b * R = P ^ 3 / ((q : ℝ) * R) := by
    dsimp [b]
    rw [hYR]
    field_simp [hR0.ne', hq0.ne']
    <;> ring
  have hrec : 1 / (b * R) ≤ R * P ^ (-2 : ℤ) := by
    calc
      1 / (b * R) = (q : ℝ) * R / P ^ 3 := by
        rw [hBR]
        field_simp [hP0.ne', hR0.ne', hq0.ne']
      _ ≤ P * R / P ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hqP hR0.le) (by positivity)
      _ = R * P ^ (-2 : ℤ) := by
        rw [zpow_neg, zpow_ofNat]
        field_simp [hP0.ne']
        <;> ring
  have hterm : (1 + Real.log R) / (b * R) ≤ L * (R * P ^ (-2 : ℤ)) := by
    calc
      (1 + Real.log R) / (b * R) = (1 + Real.log R) * (1 / (b * R)) := by ring
      _ ≤ (1 + Real.log R) * (R * P ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hrec (add_nonneg zero_le_one hlogR0)
      _ ≤ L * (R * P ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_right hlogR (by positivity)
  have hE : 2 + 2 * (1 + Real.log R) / (b * R) ≤
      2 + 2 * (L * (R * P ^ (-2 : ℤ))) := by
    calc
      2 + 2 * (1 + Real.log R) / (b * R) =
          2 + 2 * ((1 + Real.log R) / (b * R)) := by ring
      _ ≤ 2 + 2 * (L * (R * P ^ (-2 : ℤ))) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hterm (by norm_num))
  have hcoef : 24 / Real.log z ≤ 240 / L := by
    apply (div_le_div_iff₀ hzlog hL0).2
    nlinarith
  have hqtr : (P ^ (1 / 4 : ℝ)) ≤ P ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hinv' : (P ^ (2 : ℕ))⁻¹ ≤ (P ^ (1 / 4 : ℝ))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le
      (Real.rpow_pos_of_pos hP0 (1 / 4)) hqtr
  have hsecond : 480 * R * P ^ (-2 : ℤ) ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) hR0.le)
    rw [zpow_neg, zpow_ofNat, Real.rpow_neg hP0.le]
    exact hinv'
  have hfirst : 480 / L ≤ 480 * P / L := by
    apply div_le_div_of_nonneg_right _ hL0.le
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hP1 (by norm_num : (0 : ℝ) ≤ 480)
  have hratioA := hratio
  change 480 * P / L ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) at hratioA
  refine ht.trans ?_
  calc
    (24 / Real.log z) * (2 + 2 * (1 + Real.log R) / (b * R)) ≤
        (24 / Real.log z) * (2 + 2 * (L * (R * P ^ (-2 : ℤ)))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (240 / L) * (2 + 2 * (L * (R * P ^ (-2 : ℤ)))) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = 480 / L + 480 * R * P ^ (-2 : ℤ) := by field_simp; ring
    _ ≤ 480 * P / L + 480 * R * P ^ (-2 : ℤ) := add_le_add hfirst le_rfl
    _ ≤ 480 * R * P ^ (-(1 / 4 : ℝ)) + 480 * R * P ^ (-(1 / 4 : ℝ)) := by
      apply add_le_add hratioA hsecond
    _ = 960 * R * P ^ (-(1 / 4 : ℝ)) := by ring

private theorem tail_bound_q {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hε' : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ n q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
        let Y := windowY X ε
        let P := Real.log X ^ B
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2 : ℝ),
          fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) -
          ∫ β in -(P ^ 3 / ((q : ℝ) * Y))..(P ^ 3 / ((q : ℝ) * Y)),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)‖ ≤
        960 * Real.sqrt Y * P ^ (-2 : ℤ) := by
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  have hpow : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 2)‖ ≤ ‖X ^ (7 / 24 : ℝ)‖ := by
    have h := (isLittleO_log_rpow_rpow_atTop (B * 2)
      (show (0 : ℝ) < 7 / 24 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    simpa only [one_mul] using h
  obtain ⟨Xb, hXb⟩ := Filter.eventually_atTop.mp hpow
  refine ⟨max X9 (max Xb (Real.exp 12)), ?_⟩
  intro X H hX hlo hhi n q hq1 hqP
  dsimp only
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  let b : ℝ := P ^ 3 / ((q : ℝ) * Y)
  have hbq : b = P ^ 3 / ((q : ℝ) * Y) := rfl
  have hparams' := hparams X (le_trans (le_max_left _ _) hX)
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hXe : Real.exp 12 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  have hX3 : 3 ≤ X := by
    have hh := Real.add_one_le_exp (12 : ℝ)
    norm_num at hh ⊢
    linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hXb' : Xb ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hP0 : 0 < P := by dsimp [P]; positivity
  have hY0 : 0 < Y := by dsimp [Y, windowY]; positivity
  have hY1 : 1 ≤ Y := by dsimp [Y, windowY]; exact Real.one_le_rpow hX1 (by positivity)
  have hLbig : 12 ≤ Real.log X := by
    have hh := Real.log_le_log (Real.exp_pos 12) hXe
    rwa [Real.log_exp] at hh
  have hlogYbig : 7 ≤ Real.log Y := by
    rw [hY]
    dsimp [windowY]
    rw [Real.log_rpow hX0]
    calc
      (7 : ℝ) = (7 / 12 : ℝ) * 12 := by norm_num
      _ ≤ (7 / 12 : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_left hLbig (by norm_num)
      _ ≤ (7 / 12 + ε / 2) * Real.log X :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hY4 : 4 ≤ Y := by
    have hY7 : Real.exp 7 ≤ Y := by
      rw [← Real.exp_log hY0]
      exact Real.exp_le_exp.mpr hlogYbig
    have hh := Real.add_one_le_exp (7 : ℝ)
    norm_num at hh ⊢
    linarith
  have hR2 : 2 ≤ Real.sqrt Y := by
    have hsqrt := Real.sqrt_le_sqrt hY4
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hs4] at hsqrt
  have hYs : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num [Real.sqrt_eq_rpow]
  have hp4sq : (P ^ (-2 : ℤ)) ^ (2 : ℕ) = (P ^ (4 : ℕ))⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_num [zpow_neg, zpow_ofNat]
  have hz0sq : (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ^ 2 ≤ Real.sqrt Y / 2 := by
    have hinv : (P ^ (4 : ℕ))⁻¹ ≤ (2 : ℝ)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hP4
    rw [mul_pow, hYs, hp4sq]
    calc
      Real.sqrt Y * (P ^ (4 : ℕ))⁻¹ ≤ Real.sqrt Y * (2 : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
      _ = Real.sqrt Y / 2 := by ring
  have hb : 0 < b := by rw [hbq]; positivity
  have hb' : b ≤ 1 / 2 := by
    rw [hbq]
    have hh := (div_le_iff₀ hY0).mp hthird
    have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqY : Y ≤ (q : ℝ) * Y := by
      calc
        Y = 1 * Y := by ring
        _ ≤ (q : ℝ) * Y := mul_le_mul_of_nonneg_right hq1r hY0.le
    apply (div_le_iff₀ (mul_pos hq0 hY0)).2
    nlinarith
  have hYX : Y ≤ X := by
    dsimp [Y, windowY]
    calc
      X ^ (7 / 12 + ε / 2 : ℝ) ≤ X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ = X := Real.rpow_one _
  have ht := LEAF_L7_tail_bound_uniform (X := X) (Y := Y) (P := P) (n := n)
    (b := b) hX3 hY0 hYX hR2 hP1 hz0e hz0sq hb hb'
  have hL0 : 0 < Real.log X := by linarith [hL2]
  have hz1 : 1 < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := by
    have he1 : (1 : ℝ) < Real.exp 1 := by
      have hh := Real.add_one_le_exp (1 : ℝ)
      norm_num at hh ⊢
    exact he1.trans_le hz0e
  have hzlog : 0 < Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) := Real.log_pos hz1
  have hYR : Y = Real.sqrt Y * Real.sqrt Y := (Real.mul_self_sqrt hY0.le).symm
  have hfield (y r v c : ℝ) (hy : y = r * r) (hr : r ≠ 0) (hc : c ≠ 0) :
      (v / (c * y)) * r = v / (c * r) := by
    rw [hy]
    field_simp
  have hBR : b * Real.sqrt Y = P ^ 3 / ((q : ℝ) * Real.sqrt Y) := by
    rw [hbq]
    exact hfield Y (Real.sqrt Y) (P ^ 3) (q : ℝ) (Real.mul_self_sqrt hY0.le).symm
      (Real.sqrt_ne_zero'.mpr hY0) hq0.ne'
  have hrec : 1 / (b * Real.sqrt Y) = (q : ℝ) * Real.sqrt Y / P ^ 3 := by
    rw [hBR]
    field_simp [hP0.ne', hq0.ne', Real.sqrt_ne_zero'.mpr hY0]
  have hlogR0 : 0 ≤ Real.log (Real.sqrt Y) := Real.log_nonneg (by linarith)
  have hterm : (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y) ≤
      Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3) := by
    calc
      (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y) =
          (1 + Real.log (Real.sqrt Y)) * (1 / (b * Real.sqrt Y)) := by ring
      _ = (1 + Real.log (Real.sqrt Y)) * ((q : ℝ) * Real.sqrt Y / P ^ 3) := by rw [hrec]
      _ ≤ Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3) :=
        mul_le_mul_of_nonneg_right hlogR (by positivity)
  have hcoef : 24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) ≤ 240 / Real.log X := by
    apply (div_le_div_iff₀ hzlog hL0).2
    calc
      24 * Real.log X = 240 * (Real.log X / 10) := by ring
      _ ≤ 240 * Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) :=
        mul_le_mul_of_nonneg_left hlogz (by norm_num)
  have hRpow : X ^ (7 / 24 : ℝ) ≤ Real.sqrt Y := by
    rw [show Real.sqrt Y = Y ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _]
    change X ^ (7 / 24 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 2 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hPLR : P ^ (2 : ℕ) ≤ Real.log X * Real.sqrt Y := by
    have hbound := hXb X hXb'
    have hpow2 : Real.log X ^ (B * 2) = P ^ (2 : ℕ) := by
      dsimp [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      congr 1 <;> ring
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), hpow2] at hbound
    calc
      P ^ (2 : ℕ) ≤ X ^ (7 / 24 : ℝ) := hbound
      _ ≤ Real.sqrt Y := hRpow
      _ ≤ Real.log X * Real.sqrt Y := by
        calc
          Real.sqrt Y = 1 * Real.sqrt Y := by ring
          _ ≤ Real.log X * Real.sqrt Y :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hfirst : 480 / Real.log X ≤ 480 * Real.sqrt Y * P ^ (-2 : ℤ) := by
    have hmul : 480 * P ^ (2 : ℕ) ≤ 480 * Real.sqrt Y * Real.log X := by
      calc
        480 * P ^ (2 : ℕ) ≤ 480 * (Real.log X * Real.sqrt Y) :=
          mul_le_mul_of_nonneg_left hPLR (show (0 : ℝ) ≤ 480 by norm_num)
        _ = 480 * Real.sqrt Y * Real.log X := by ring
    have hinv : 480 / Real.log X ≤ 480 * Real.sqrt Y / P ^ (2 : ℕ) :=
      (div_le_div_iff₀ (a := 480) (b := Real.log X) (c := 480 * Real.sqrt Y)
        (d := P ^ (2 : ℕ)) hL0 (pow_pos hP0 2)).2 hmul
    simpa only [zpow_neg, zpow_ofNat, div_eq_mul_inv] using hinv
  have hsecond : 480 * ((q : ℝ) * Real.sqrt Y / P ^ 3) ≤ 480 * Real.sqrt Y * P ^ (-2 : ℤ) := by
    have hcomp : (q : ℝ) * Real.sqrt Y / P ^ 3 ≤ Real.sqrt Y / P ^ 2 := by
      exact (div_le_div_iff₀ (a := (q : ℝ) * Real.sqrt Y) (b := P ^ 3)
        (c := Real.sqrt Y) (d := P ^ 2) (pow_pos hP0 3) (pow_pos hP0 2)).2 (by
      calc
        (q : ℝ) * Real.sqrt Y * P ^ 2 ≤ P * Real.sqrt Y * P ^ 2 := by
          have hqr : (q : ℝ) * Real.sqrt Y ≤ P * Real.sqrt Y :=
            mul_le_mul_of_nonneg_right hqP (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_right hqr (pow_nonneg hP0.le _)
        _ = Real.sqrt Y * P ^ 3 := by ring)
    calc
      480 * ((q : ℝ) * Real.sqrt Y / P ^ 3) ≤ 480 * (Real.sqrt Y / P ^ 2) :=
        mul_le_mul_of_nonneg_left hcomp (by norm_num)
      _ = 480 * Real.sqrt Y * P ^ (-2 : ℤ) := by rw [zpow_neg, zpow_ofNat]; ring
  have hE : 2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y) ≤
      2 + 2 * (Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3)) := by
    have hscaled : (2 : ℝ) * ((1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) ≤
        2 * (Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3)) :=
      mul_le_mul_of_nonneg_left hterm (by norm_num)
    calc
      2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y) =
          2 + 2 * ((1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) := by ring
      _ ≤ 2 + 2 * (Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3)) :=
        add_le_add le_rfl hscaled
  have hstrong : (24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))) *
      (2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) ≤
      960 * Real.sqrt Y * P ^ (-2 : ℤ) := by
    calc
      (24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))) *
          (2 + 2 * (1 + Real.log (Real.sqrt Y)) / (b * Real.sqrt Y)) ≤
          (24 / Real.log (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ))) *
            (2 + 2 * (Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3))) :=
        mul_le_mul_of_nonneg_left hE (by positivity)
      _ ≤ (240 / Real.log X) *
          (2 + 2 * (Real.log X * ((q : ℝ) * Real.sqrt Y / P ^ 3))) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 480 / Real.log X + 480 * ((q : ℝ) * Real.sqrt Y / P ^ 3) := by
        field_simp; ring
      _ ≤ 480 * Real.sqrt Y * P ^ (-2 : ℤ) + 480 * Real.sqrt Y * P ^ (-2 : ℤ) :=
        add_le_add hfirst hsecond
      _ = 960 * Real.sqrt Y * P ^ (-2 : ℤ) := by ring
  have ht := ht.trans hstrong
  have hf (β : ℝ) :
      (Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) : ℂ) =
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply]
    congr 2
    push_cast
    ring
  simp_rw [hf] at ht
  have hprod (β : ℝ) :
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * T1 X Y β * T2 Y P β =
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) :=
    mul_assoc _ _ _
  simp_rw [hprod] at ht
  have hcont : Continuous (fun β : ℝ => (fourier (-(n : ℤ))) (β : AddCircle (1 : ℝ)) *
      (T1 X Y β * T2 Y P β)) :=
    ((fourier (-(n : ℤ))).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (BlockSplit628.T1T2_continuous X Y P)
  have hFi : IntervalIntegrable (fun β : ℝ => (fourier (-(n : ℤ))) (β : AddCircle (1 : ℝ)) *
      (T1 X Y β * T2 Y P β)) MeasureTheory.volume (-(1 / 2 : ℝ)) (1 / 2 : ℝ) :=
    hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hFi intervalIntegrable_const,
    intervalIntegral.integral_const] at ht
  have hlen : (1 / 2 : ℝ) - (-(1 / 2 : ℝ)) = 1 := by ring
  rw [hlen, one_smul] at ht

  simpa only [b] using ht
set_option Elab.async false in
private theorem tail_power_quarter {P : ℝ} (hP0 : 0 < P) (hP1 : 1 ≤ P) :
    P * P ^ (-2 : ℤ) ≤ P ^ (-(1 / 4 : ℝ)) := by
  have e1 : P * P ^ (-2 : ℤ) = P ^ (-1 : ℝ) := by
    rw [show (-1 : ℝ) = ((-2 : ℤ) : ℝ) + 1 by norm_num,
      Real.rpow_add hP0, Real.rpow_intCast, Real.rpow_one, mul_comm]
  rw [e1]
  exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)

/-- LEAF: Assembly of the exact low-theta term-A statement from L3-L10.
The former proof delegated to the parent theorem and was removed under the no-circles rule.
This declaration remains OPEN; no assembly from the other leaves is claimed here. -/
theorem leaf_termA_low_theta_F10656 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε' η hη
  obtain ⟨X9, hparams⟩ := LEAF_L9_parameters hB hε hε' hη
  obtain ⟨Xr, hRg⟩ := BlockSplit628.R_gt_one B hB ε hε
  have hpow : ∀ᶠ X : ℝ in Filter.atTop,
      ‖Real.log X ^ (B * 2)‖ ≤ ‖X ^ (7 / 24 : ℝ)‖ := by
    have h := (isLittleO_log_rpow_rpow_atTop (B * 2)
      (show (0 : ℝ) < 7 / 24 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    simpa only [one_mul] using h
  obtain ⟨Xb, hXb⟩ := Filter.eventually_atTop.mp hpow
  obtain ⟨Xs, hTailB⟩ := tail_bound_q hB hε hε' hη
  refine ⟨960, max Xr (max Xs (max X9 (max Xb (Real.exp 12)))), by norm_num, ?_⟩
  intro X H hX hlo hmid hhi n
  have hXX : max Xs (max X9 (max Xb (Real.exp 12))) ≤ X := (le_max_right _ _).trans hX
  have hXs : Xs ≤ X := (le_max_left _ _).trans hXX
  have hX9' : max X9 (max Xb (Real.exp 12)) ≤ X := (le_max_right _ _).trans hXX
  have hXE : max Xb (Real.exp 12) ≤ X := (le_max_right _ _).trans hX9' 
  have hXr : Xr ≤ X := (le_max_left _ _).trans hX
  have hX9 : X9 ≤ X := (le_max_left _ _).trans hX9'
  have hXb' : Xb ≤ X := (le_max_left _ _).trans hXE
  have hXe : Real.exp 12 ≤ X := (le_max_right _ _).trans hXE
  have hX3 : (3 : ℝ) ≤ X := by
    have hh := Real.add_one_le_exp (12 : ℝ)
    norm_num at hh ⊢
    linarith
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  have hparams' := hparams X hX9
  dsimp only at hparams'
  obtain ⟨hL2, hP1, hK, hthird, hRone, hz0e, hP4, hlogz, hratio, hlogR⟩ := hparams'
  have hP0 : 0 < P := by dsimp [P]; positivity
  have hY0 : 0 < Y := by dsimp [Y, windowY]; positivity
  have hY1 : 1 ≤ Y := by dsimp [Y, windowY]; exact Real.one_le_rpow hX1 (by positivity)
  have hwidths : ∀ K : ℝ, Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ K → K ≤ Y * P ^ (-4 : ℤ) →
      (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (K / P)⁻¹ ∧
        P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (K / P)⁻¹) < 1 ∧
        0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by
    intro K hloK hhiK
    have hKY : X ^ (7 / 18 : ℝ) ≤ Y := by
      dsimp [Y, windowY]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hKbase : X ^ (7 / 18 : ℝ) ≤ Y ^ (2 / 3 : ℝ) := by
      change X ^ (7 / 18 : ℝ) ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (2 / 3 : ℝ)
      rw [← Real.rpow_mul hX0.le]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hlo' : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ K := by
      calc
        X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ Y ^ (2 / 3 : ℝ) * P ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right hKbase (zpow_nonneg hP0.le _)
        _ ≤ Y ^ (2 / 3 + η : ℝ) * P ^ (-4 : ℤ) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hY1 (by linarith))
            (zpow_nonneg hP0.le _)
        _ ≤ K := hloK
    exact BlockSplit628.widths_small hP1 hK hKY hlo' hhiK
  by_cases hη13 : η ≤ 1 / 3
  · let H' := Y * P ^ (-4 : ℤ)
    have hOld : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ H' := by
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hP0.le _)
      change X ^ (7 / 18 : ℝ) ≤ Y
      dsimp [Y, windowY]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hhi' : H' ≤ Y * P ^ (-4 : ℤ) := le_rfl
    have hlo' : Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H' := by
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hP0.le _)
      calc
        Y ^ (2 / 3 + η) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
        _ = Y := Real.rpow_one Y
    have hwH := hwidths H hlo hhi
    have hwH' := hwidths H' hlo' hhi'
    have hSame : termA X Y H P n = termA X Y H' P n := by
      rw [BlockSplit628.termA_eq_general X Y H P n hP1 hwH.1 hwH.2.1 hwH.2.2,
        BlockSplit628.termA_eq_general X Y H' P n hP1 hwH'.1 hwH'.2.1 hwH'.2.2]
    rw [hSame]
    have hblock : ‖termA X Y H' P n - series2 n P * (singInt X Y P n : ℂ)‖ ≤
        960 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by
      have hA : termA X Y H' P n =
          ∑ v ∈ arcPairs P,
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
        obtain ⟨hδ, hs, hδ0⟩ := hwidths H' hlo' hhi'
        exact BlockSplit628.termA_eq_general X Y H' P n hP1 hδ hs hδ0
      have hR : (∑ v ∈ arcPairs P,
          ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
            (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
          ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
            fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
              (T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1))) =
          ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
            ∫ β in -((Y * P ^ (-2 : ℤ) / P)⁻¹ / (q : ℝ))..
              ((Y * P ^ (-2 : ℤ) / P)⁻¹ / (q : ℝ)),
              fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
                (T1 X Y β * T2 Y P β) := by
        exact BlockSplit628.regroup_general P _ (hRg X hXr) n
          (fun β => T1 X Y β * T2 Y P β) (BlockSplit628.T1T2_continuous _ _ _)
      set F : ℝ → ℂ := fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
        (T1 X Y β * T2 Y P β) with hF
      set b : ℕ → ℝ := fun q => (Y * P ^ (-2 : ℤ) / P)⁻¹ / q with hb
      have hfull : (singInt X Y P n : ℂ) = ∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β :=
        (BlockSplit628.fourier_completion X Y P n).symm
      have hser : series2 n P = ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q := rfl
      have hid : termA X Y H' P n - series2 n P * (singInt X Y P n : ℂ) =
          -∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
            ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β) := by
        rw [hA, hR, hfull, hser, Finset.sum_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        ring
      rw [hid, norm_neg]
      have hterm : ∀ q ∈ Finset.Icc 1 ⌊P⌋₊, ‖U1534.A2 n q *
          ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β)‖ ≤
            960 * Real.sqrt Y * P ^ (-2 : ℤ) := by
        intro q hq
        rw [Finset.mem_Icc] at hq
        have hq1 : 1 ≤ q := hq.1
        have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hP0.le)
        have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
        have hbq : b q = P ^ 3 / ((q : ℝ) * Y) := by
          rw [hb]
          dsimp only
          rw [zpow_neg, zpow_ofNat]
          field_simp [hP0.ne', hY0.ne', hq0.ne']
          <;> ring
        have ht := hTailB X H' hXs hlo' hhi' n q hq1 hqP
        dsimp only at ht
        rw [← hbq] at ht
        simp_rw [← hY, ← hP] at ht
        have hFun (β : ℝ) : fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
            (T1 X Y β * T2 Y P β) = F β := (congrFun hF β).symm
        simp_rw [hFun] at ht
        rw [norm_mul]
        calc ‖U1534.A2 n q‖ * ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) -
              ∫ β in -(b q)..(b q), F β‖
            ≤ 1 * (960 * Real.sqrt Y * P ^ (-2 : ℤ)) :=
              mul_le_mul (BlockSplit628.A2_norm_le_one n q) ht (norm_nonneg _) zero_le_one
          _ = 960 * Real.sqrt Y * P ^ (-2 : ℤ) := one_mul _
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      have hfl : ((⌊P⌋₊ : ℕ) : ℝ) ≤ P := Nat.floor_le hP0.le
      have hs : 0 ≤ (960 : ℝ) * Real.sqrt Y := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      have hzpos : 0 ≤ P ^ (-2 : ℤ) := (zpow_pos hP0 _).le
      calc ((⌊P⌋₊ : ℕ) : ℝ) * (960 * Real.sqrt Y * P ^ (-2 : ℤ))
          ≤ P * (960 * Real.sqrt Y * P ^ (-2 : ℤ)) :=
            mul_le_mul_of_nonneg_right hfl (mul_nonneg hs hzpos)
        _ = 960 * Real.sqrt Y * (P * P ^ (-2 : ℤ)) := by ring
        _ ≤ 960 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (@tail_power_quarter P hP0 hP1) hs
    exact hblock
  · exfalso
    push_neg at hη13
    have hYgt1 : 1 < Y := Real.one_lt_rpow (by linarith [hX3]) (by positivity)
    have hbad : Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ Y ^ (1 : ℝ) * P ^ (-4 : ℤ) := by
      have hh := hlo.trans hhi
      simpa only [Real.rpow_one] using hh
    have hle : Y ^ (2 / 3 + η) ≤ Y ^ (1 : ℝ) :=
      le_of_mul_le_mul_right hbad (zpow_pos hP0 _)
    have he := (Real.rpow_le_rpow_left_iff hYgt1).mp hle
    linarith
