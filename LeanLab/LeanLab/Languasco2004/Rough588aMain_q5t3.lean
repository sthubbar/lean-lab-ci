/-
Jia 1996 page 262 Lemma 21 and page 261 displays 40 and 41.
Source https://doi.org/10.4064/aa-77-3-207-287.
Split of Decomp588a.rough_below_square_root into two cited leaves:
the uniform Buchstab count of rough integers up to x, the source Lemma 5 of reference 9,
and the Lipschitz regularity of the Buchstab function from displays 40 and 41.
The dyadic interval form is then proved from the leaves.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Languasco2004.Sieve565
import LeanLab.Languasco2004.Buchstab578
import LeanLab.BHP1997.Prime514


namespace LeanLab.Languasco2004.Rough588a
open Real Finset intervalIntegral
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma sum_primeWeight_eq_card_k7q2 (s : Finset ℕ) :
    (∑ m ∈ s, LeanLab.BHP1997.Decomp132.primeWeight m) =
      ((s.filter Nat.Prime).card : ℝ) := by
  simp only [LeanLab.BHP1997.Decomp132.primeWeight]
  rw [← Finset.sum_filter]
  simp

private lemma pnt_discrete_k7q2 :
    ∃ C T : ℝ, 0 < C ∧ 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ))| ≤
        C * t / (Real.log t) ^ 2 := by
  obtain ⟨C0, hC0⟩ := LeanLab.BHP1997.Prime514.pnt_short_interval 2 (by norm_num)
  let C : ℝ := max C0 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, max 2 C, hCpos, le_max_left _ _, ?_⟩
  intro t ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have hCt : C ≤ t := (le_max_right _ _).trans ht
  have ht1 : (1 : ℝ) < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht1
  have h0 := hC0 t (le_trans (le_max_left C0 1) hCt) (0 : ℝ) t le_rfl (by linarith) le_rfl
  simp only [Nat.floor_zero] at h0
  have hsub : (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊,
      (LeanLab.BHP1997.Decomp132.primeWeight m - (1 : ℝ) / Real.log (m : ℝ)))
      = (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ)) :=
    Finset.sum_sub_distrib (s := Finset.Ioc 0 ⌊t⌋₊)
      (f := fun m : ℕ => LeanLab.BHP1997.Decomp132.primeWeight m)
      (g := fun m : ℕ => (1 : ℝ) / Real.log (m : ℝ))
  rw [hsub] at h0
  have hrpow : C0 * t * Real.log t ^ (-(2 : ℝ)) = C0 * t / (Real.log t) ^ 2 := by
    rw [Real.rpow_neg hlog.le, Real.rpow_two, div_eq_mul_inv]
  rw [hrpow] at h0
  have hC0le : C0 ≤ C := le_max_left _ _
  calc |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ))|
      ≤ C0 * t / (Real.log t) ^ 2 := h0
    _ ≤ C * t / (Real.log t) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hC0le (by linarith)

private lemma one_div_log_anti_k7q2 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (1 : ℝ) / Real.log b ≤ 1 / Real.log a := by
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  exact one_div_le_one_div_of_le hla (Real.log_le_log (by linarith) hab)

private lemma liD_integral_bound_k7q2 (t : ℝ) (ht : 2 ≤ t) :
    |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ)) -
      ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s| ≤ 1 / Real.log 2 := by
  let g : ℝ → ℝ := fun s => (1 : ℝ) / Real.log s
  change |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, g (m : ℝ)) -
      ∫ s in (2 : ℝ)..t, g s| ≤ 1 / Real.log 2
  set N : ℕ := ⌊t⌋₊ with hNdef
  have ht0 : 0 ≤ t := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using ht : (2 : ℝ) ≤ t)
  have hNle : (N : ℝ) ≤ t := Nat.floor_le ht0
  have htN : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hg_cont_Icc : ∀ {a b : ℝ}, 2 ≤ a → a ≤ b →
      ContinuousOn g (Set.Icc a b) := by
    intro a b ha hab
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.log (by fun_prop)
      intro s hs
      linarith [hs.1, ha]
    · intro s hs
      exact (Real.log_pos (by linarith [hs.1, ha])).ne'
  have hint2N : IntervalIntegrable g MeasureTheory.volume (2 : ℝ) (N : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : (2 : ℝ) ≤ (N : ℝ))
    exact hg_cont_Icc (by norm_num) hN2R
  have hintNt : IntervalIntegrable g MeasureTheory.volume (N : ℝ) t := by
    apply ContinuousOn.intervalIntegrable_of_Icc hNle
    exact hg_cont_Icc hN2R hNle
  have hs2N : (∑ m ∈ Finset.Ioc 0 N, g (m : ℝ)) = ∑ m ∈ Finset.Icc 2 N, g (m : ℝ) := by
    have hIoc : Finset.Ioc 0 N = Finset.Icc 1 N := by
      ext k
      simp only [Finset.mem_Ioc, Finset.mem_Icc]
      omega
    have hins : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hIoc, hins, Finset.sum_insert (by
      simp only [Finset.mem_Icc]; omega)]
    simp [g]
  have hstep_le (m : ℕ) (hm : 2 ≤ m) :
      ∫ s in (m : ℝ)..((m : ℝ) + 1), g s ≤ g (m : ℝ) := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hintg : IntervalIntegrable g MeasureTheory.volume (m : ℝ) ((m : ℝ) + 1) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      exact hg_cont_Icc hmR (by linarith)
    have hintc : IntervalIntegrable (fun _ : ℝ => g (m : ℝ)) MeasureTheory.volume
        (m : ℝ) ((m : ℝ) + 1) :=
      (continuous_const : Continuous (fun _ : ℝ => g (m : ℝ))).intervalIntegrable _ _
    have hmono : ∀ s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), g s ≤ g (m : ℝ) := by
      intro s hs
      exact one_div_log_anti_k7q2 hmR hs.1
    have h := intervalIntegral.integral_mono_on (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      hintg hintc hmono
    have hval : (∫ _s in (m : ℝ)..((m : ℝ) + 1), g (m : ℝ)) = g (m : ℝ) := by
      rw [intervalIntegral.integral_const]
      simp
    rwa [hval] at h
  have hstep_ge (m : ℕ) (hm : 2 ≤ m) :
      g ((m : ℝ) + 1) ≤ ∫ s in (m : ℝ)..((m : ℝ) + 1), g s := by
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hintg : IntervalIntegrable g MeasureTheory.volume (m : ℝ) ((m : ℝ) + 1) := by
      apply ContinuousOn.intervalIntegrable_of_Icc (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      exact hg_cont_Icc hmR (by linarith)
    have hintc : IntervalIntegrable (fun _ : ℝ => g ((m : ℝ) + 1)) MeasureTheory.volume
        (m : ℝ) ((m : ℝ) + 1) :=
      (continuous_const : Continuous (fun _ : ℝ => g ((m : ℝ) + 1))).intervalIntegrable _ _
    have hmono : ∀ s ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1), g ((m : ℝ) + 1) ≤ g s := by
      intro s hs
      exact one_div_log_anti_k7q2 (by linarith [hs.1, hmR]) hs.2
    have h := intervalIntegral.integral_mono_on (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
      hintc hintg hmono
    have hval : (∫ _s in (m : ℝ)..((m : ℝ) + 1), g ((m : ℝ) + 1)) = g ((m : ℝ) + 1) := by
      rw [intervalIntegral.integral_const]
      simp
    rwa [hval] at h
  have hstep_int : ∀ k ∈ Set.Ico 2 N,
      IntervalIntegrable g MeasureTheory.volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
    intro k hk
    have hk2 : 2 ≤ k := (Set.mem_Ico.mp hk).1
    have hkN : k < N := (Set.mem_Ico.mp hk).2
    have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hcast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    apply ContinuousOn.intervalIntegrable_of_Icc hcast
    exact hg_cont_Icc hk2R (by push_cast; linarith)
  have hsplit : ∑ k ∈ Finset.Ico 2 N, ∫ (x : ℝ) in (k : ℝ)..((k : ℝ) + 1), g x =
      ∫ (x : ℝ) in (2 : ℝ)..(N : ℝ), g x := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := g) (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ))
      (m := 2) (n := N) hN2 hstep_int
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_upper :
      ∫ s in (2 : ℝ)..(N : ℝ), g s ≤ ∑ k ∈ Finset.Ico 2 N, g (k : ℝ) := by
    rw [← hsplit]
    refine Finset.sum_le_sum ?_
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have h := hstep_le k hk2
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_lower :
      ∑ k ∈ Finset.Ico 2 N, g ((k : ℝ) + 1) ≤ ∫ s in (2 : ℝ)..(N : ℝ), g s := by
    rw [← hsplit]
    refine Finset.sum_le_sum ?_
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
    have h := hstep_ge k hk2
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hshift : ∑ k ∈ Finset.Ico 2 N, g ((k : ℝ) + 1)
      = ∑ k ∈ Finset.Icc 3 N, g (k : ℝ) := by
    have himg : (Finset.Ico 2 N).image (fun k : ℕ => k + 1) = Finset.Icc 3 N := by
      ext k
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨j, hj, rfl⟩
        omega
      · intro hk
        exact ⟨k - 1, by omega, by omega⟩
    rw [← himg, Finset.sum_image]
    · refine Finset.sum_congr rfl ?_
      intro k hk
      congr 1
      norm_num
    · intro x hx y hy hxy
      dsimp only at hxy
      omega
  have hIcc_insert : Finset.Icc 2 N = insert N (Finset.Ico 2 N) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsum_split : (∑ k ∈ Finset.Icc 2 N, g (k : ℝ)) =
      ∑ k ∈ Finset.Ico 2 N, g (k : ℝ) + g (N : ℝ) := by
    rw [hIcc_insert, Finset.sum_insert (by
      simp only [Finset.mem_Ico]; omega)]
    ring
  have hNt_le : ∫ s in (N : ℝ)..t, g s ≤ g (N : ℝ) := by
    have hgN_nonneg : 0 ≤ g (N : ℝ) := by
      dsimp [g]
      exact le_of_lt (one_div_pos.mpr (Real.log_pos (by linarith : (1 : ℝ) < (N : ℝ))))
    have hintc : IntervalIntegrable (fun _ : ℝ => g (N : ℝ)) MeasureTheory.volume
        (N : ℝ) t :=
      (continuous_const : Continuous (fun _ : ℝ => g (N : ℝ))).intervalIntegrable _ _
    have hmono : ∀ s ∈ Set.Icc (N : ℝ) t, g s ≤ g (N : ℝ) := by
      intro s hs
      exact one_div_log_anti_k7q2 hN2R hs.1
    have h := intervalIntegral.integral_mono_on hNle hintNt hintc hmono
    have hval : (∫ _s in (N : ℝ)..t, g (N : ℝ)) = (t - (N : ℝ)) * g (N : ℝ) := by
      rw [intervalIntegral.integral_const]
      simp [smul_eq_mul]
    rw [hval] at h
    have hlen : t - (N : ℝ) ≤ 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hlen hgN_nonneg
    have h2 : (t - (N : ℝ)) * g (N : ℝ) ≤ g (N : ℝ) := by
      simpa using hmul
    exact h.trans h2
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint2N hintNt
  have hI_le_S : ∫ s in (2 : ℝ)..t, g s ≤ ∑ m ∈ Finset.Ioc 0 N, g (m : ℝ) := by
    rw [← hadd, hs2N, hsum_split]
    linarith [hsum_upper, hNt_le]
  have hINt_nonneg : 0 ≤ ∫ s in (N : ℝ)..t, g s := by
    apply intervalIntegral.integral_nonneg hNle
    intro s hs
    dsimp [g]
    exact le_of_lt (one_div_pos.mpr (Real.log_pos (by linarith [hs.1, hN2R])))
  have hS_decomp : ∑ m ∈ Finset.Ioc 0 N, g (m : ℝ) =
      g 2 + ∑ m ∈ Finset.Icc 3 N, g (m : ℝ) := by
    rw [hs2N]
    have hins : Finset.Icc 2 N = insert 2 (Finset.Icc 3 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert (by
      simp only [Finset.mem_Icc]; omega)]
    ring
  have hlower_int : ∑ m ∈ Finset.Icc 3 N, g (m : ℝ) ≤ ∫ s in (2 : ℝ)..t, g s := by
    rw [← hshift]
    have h2 := hsum_lower
    rw [← hadd]
    linarith [h2, hINt_nonneg]
  have hS_sub_le : (∑ m ∈ Finset.Ioc 0 N, g (m : ℝ)) - ∫ s in (2 : ℝ)..t, g s
      ≤ g 2 := by
    rw [hS_decomp]
    linarith [hlower_int]
  have hnonneg : 0 ≤ (∑ m ∈ Finset.Ioc 0 N, g (m : ℝ)) - ∫ s in (2 : ℝ)..t, g s := by
    linarith [hI_le_S]
  rw [abs_of_nonneg hnonneg]
  simpa [g] using hS_sub_le

private lemma pnt_li_bound_k7q2 :
    ∃ K T : ℝ, 0 < K ∧ 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s| ≤ K * t / (Real.log t) ^ 2 := by
  obtain ⟨C, T1, hCpos, hT12, hP⟩ := pnt_discrete_k7q2
  let K : ℝ := C + 1 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hKpos : 0 < K := by
    dsimp [K]
    have : 0 < 1 / Real.log 2 := one_div_pos.mpr hlog2
    linarith
  have hcomp : Filter.Tendsto (fun t : ℝ => t / (Real.log t) ^ 2)
      Filter.atTop Filter.atTop := by
    have h1 := (Real.tendsto_exp_div_pow_atTop 2).comp Real.tendsto_log_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_def]
    rw [Real.exp_log ht]
  have hev : ∀ᶠ t in Filter.atTop, (1 : ℝ) ≤ t / (Real.log t) ^ 2 :=
    hcomp.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨T2, hT2⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, max T1 (max 2 T2), hKpos, ?_, ?_⟩
  · exact le_trans hT12 (le_max_left _ _)
  · intro t ht
    have hT1t : T1 ≤ t := (le_max_left _ _).trans ht
    have ht2 : 2 ≤ t :=
      le_trans (le_max_left 2 T2) (le_trans (le_max_right T1 (max 2 T2)) ht)
    have hT2t : T2 ≤ t :=
      le_trans (le_max_right 2 T2) (le_trans (le_max_right T1 (max 2 T2)) ht)
    have hlog : 0 < Real.log t := Real.log_pos (by linarith)
    have hp := hP t hT1t
    have hl := liD_integral_bound_k7q2 t ht2
    have htri : |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s|
        ≤ |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
            (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ))| +
          |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ)) -
            ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s| := by
      have hdecomp : (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
          ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s =
          ((∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
            (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ))) +
          ((∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) / Real.log (m : ℝ)) -
            ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) := by ring
      rw [hdecomp]
      exact abs_add_le _ _
    have hu_ge : 1 ≤ t / (Real.log t) ^ 2 := hT2 t hT2t
    have hconst_le : (1 : ℝ) / Real.log 2 ≤
        (1 / Real.log 2) * (t / (Real.log t) ^ 2) := by
      have hposc : 0 ≤ 1 / Real.log 2 := le_of_lt (one_div_pos.mpr hlog2)
      have := mul_le_mul_of_nonneg_left hu_ge hposc
      simpa using this
    have h1 : C * t / (Real.log t) ^ 2 = C * (t / (Real.log t) ^ 2) := by ring
    calc |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
          ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s|
        ≤ C * t / (Real.log t) ^ 2 + 1 / Real.log 2 := htri.trans (add_le_add hp hl)
      _ ≤ C * (t / (Real.log t) ^ 2) + (1 / Real.log 2) * (t / (Real.log t) ^ 2) := by
        rw [h1]
        linarith [hconst_le]
      _ = K * (t / (Real.log t) ^ 2) := by
        dsimp [K]
        ring
      _ = K * t / (Real.log t) ^ 2 := by ring

private lemma layer_card_k7q2 {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : p.Prime) :
    ((Sieve565.layer (Finset.Ioc 0 ⌊x⌋₊) 1 p).card : ℝ) =
      ((Sieve565.sieved (Finset.Ioc 0 ⌊x / (p : ℝ)⌋₊) 1 p).card : ℝ) := by
  let s := Finset.Ioc 0 ⌊x⌋₊
  let t := Finset.Ioc 0 ⌊x / (p : ℝ)⌋₊
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hL : Sieve565.layer s 1 p =
      (Sieve565.sieved t 1 p).image (fun m : ℕ => p * m) := by
    ext a
    simp only [s, t, Sieve565.layer, Sieve565.sieved, Finset.mem_filter,
      Finset.mem_image, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨ha0, hax⟩, haS⟩, ⟨m, hm⟩⟩
      have hpm_pos : 0 < p * m := by rw [← hm]; exact ha0
      have hmpos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmpos
        · subst m; simp at hpm_pos
        · exact hmpos
      have hfloor : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx
      have haxR : (a : ℝ) ≤ (⌊x⌋₊ : ℕ) := by exact_mod_cast hax
      have hpm_le_x : ((p * m : ℕ) : ℝ) ≤ x := by
        have : (a : ℝ) ≤ x := le_trans haxR hfloor
        simpa [hm] using this
      have hm_le_div : (m : ℝ) ≤ x / (p : ℝ) := by
        rw [le_div_iff₀ hpR]
        simpa [Nat.cast_mul, mul_comm] using hpm_le_x
      have hm_le : m ≤ ⌊x / (p : ℝ)⌋₊ := Nat.le_floor hm_le_div
      refine ⟨m, ⟨⟨hmpos, hm_le⟩, ?_⟩, hm.symm⟩
      intro q hq hqp hqnot1 hqdm
      apply haS q hq (by exact_mod_cast hqp) hqnot1
      rw [hm]
      exact dvd_mul_of_dvd_right hqdm p
    · rintro ⟨m, ⟨⟨hmpos, hmle⟩, hmS⟩, hma⟩
      have hm_le_xdiv : (m : ℝ) ≤ x / (p : ℝ) := (Nat.le_floor_iff (by positivity)).mp hmle
      have hpm_le_x : ((p * m : ℕ) : ℝ) ≤ x := by
        have := (le_div_iff₀ hpR).mp hm_le_xdiv
        simpa [Nat.cast_mul, mul_comm] using this
      have hpm_le : p * m ≤ ⌊x⌋₊ := Nat.le_floor hpm_le_x
      have hpm_pos : 0 < p * m := Nat.mul_pos hp.pos hmpos
      have ha_pos : 0 < a := by rw [← hma]; exact hpm_pos
      have ha_le : a ≤ ⌊x⌋₊ := by rw [← hma]; exact hpm_le
      refine ⟨⟨⟨ha_pos, ha_le⟩, ?_⟩, ⟨m, hma.symm⟩⟩
      · intro q hq hqp hqnot1 hqdiv
        rw [← hma] at hqdiv
        rcases (Nat.Prime.dvd_mul hq).mp hqdiv with hqp' | hqm
        · have hqqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp'
          have : (q : ℝ) < (p : ℝ) := hqp
          rw [hqqp] at this
          linarith
        · exact hmS q hq hqp hqnot1 hqm
  rw [hL]
  have hinj : Function.Injective (fun m : ℕ => p * m) := by
    intro m₁ m₂ h
    exact Nat.mul_left_cancel hp.pos h
  rw [Finset.card_image_of_injective (Sieve565.sieved t 1 p) hinj]

private lemma buchstab_abs_le_one_aux_k7q2 : ∀ n : ℕ, ∀ u : ℝ, 1 ≤ u → u ≤ (n : ℝ) + 2 →
    |Buchstab578.buchstab u| ≤ 1 := by
  intro n
  induction n with
  | zero =>
    intro u hu1 hu2
    rw [Buchstab578.buchstab_initial u hu1 (by simpa using hu2), abs_of_pos (by positivity)]
    exact (div_le_one (by linarith : (0 : ℝ) < u)).mpr hu1
  | succ n ih =>
    intro u hu1 huK
    by_cases hsmall : u ≤ (n : ℝ) + 2
    · exact ih u hu1 hsmall
    · push Not at hsmall
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have huK' : u ≤ (n : ℝ) + 3 := by
        push_cast at huK
        linarith
      have hu2 : 2 ≤ u := by linarith
      have hu0 : 0 < u := by linarith
      have hrec := Buchstab578.buchstab_recurrence u hu2
      have hInt : |∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s| ≤ u - 2 := by
        have hb : ∀ x ∈ Set.uIoc (1 : ℝ) (u - 1), ‖Buchstab578.buchstab x‖ ≤ 1 := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith : (1 : ℝ) ≤ u - 1)] at hx
          have hx1 : 1 ≤ x := le_of_lt hx.1
          have hxn : x ≤ (n : ℝ) + 2 := by linarith [hx.2, huK']
          simpa [Real.norm_eq_abs] using ih x hx1 hxn
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (1 : ℝ)) (b := u - 1) (f := Buchstab578.buchstab) (C := 1) hb
        rw [Real.norm_eq_abs, show (u - 1) - 1 = u - 2 from by ring,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ u - 2), one_mul] at h
        exact h
      have hkey : Buchstab578.buchstab u
          = (1 + ∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s) / u := by
        rw [eq_div_iff (ne_of_gt hu0), mul_comm]
        exact hrec
      rw [hkey, abs_div, abs_of_pos hu0, div_le_one hu0]
      have h1 : |1 + ∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s|
          ≤ 1 + |∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s| := by
        simpa using abs_add_le (1 : ℝ) (∫ s in (1 : ℝ)..(u - 1), Buchstab578.buchstab s)
      linarith

private lemma buchstab_abs_le_one_k7q2 (u : ℝ) (hu : 1 ≤ u) : |Buchstab578.buchstab u| ≤ 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (u - 2)
  exact buchstab_abs_le_one_aux_k7q2 n u hu (by linarith)

private lemma buchstab_hasDerivAt_one_two_k7q2 {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    HasDerivAt Buchstab578.buchstab (-(1 / r ^ 2)) r := by
  have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) / x) (-(1 / r ^ 2)) r := by
    have h := (hasDerivAt_const (x := r) (c := (1 : ℝ))).div (hasDerivAt_id r)
      (ne_of_gt (by linarith : 0 < r))
    have hfun : (fun x : ℝ => (1 : ℝ) / x) = ((fun _ : ℝ => (1 : ℝ)) / id) := by
      funext x
      simp
    have hd' : HasDerivAt (fun x : ℝ => (1 : ℝ) / x) ((0 * r - 1 * 1) / r ^ 2) r := by
      rw [hfun]
      convert h using 1
      simp
    convert hd' using 1
    field_simp
    ring
  have hδ : 0 < min (r - 1) (2 - r) := lt_min (by linarith) (by linarith)
  have hmem : Metric.ball r (min (r - 1) (2 - r)) ∈ nhds r :=
    Metric.ball_mem_nhds r hδ
  have hev : Buchstab578.buchstab =ᶠ[nhds r] fun x : ℝ => (1 : ℝ) / x := by
    filter_upwards [hmem] with x hx
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hx1 : 1 ≤ x := by
      have hlt := (abs_lt.mp hx).1
      have hle : min (r - 1) (2 - r) ≤ r - 1 := min_le_left _ _
      linarith
    have hx2 : x ≤ 2 := by
      have hlt := (abs_lt.mp hx).2
      have hle : min (r - 1) (2 - r) ≤ 2 - r := min_le_right _ _
      linarith
    exact Buchstab578.buchstab_initial x hx1 hx2
  exact hd.congr_of_eventuallyEq hev

private lemma buchstab_deriv_abs_le_one_one_two_k7q2 {r : ℝ} (hr1 : 1 < r) (hr2 : r < 2) :
    |deriv Buchstab578.buchstab r| ≤ 1 := by
  rw [(buchstab_hasDerivAt_one_two_k7q2 hr1 hr2).deriv]
  rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / r ^ 2)]
  rw [div_le_one (by positivity : 0 < r ^ 2)]
  nlinarith

private lemma buchstab_deriv_eq_two_k7q2 {r : ℝ} (hr : 2 < r) :
    deriv Buchstab578.buchstab r =
      (Buchstab578.buchstab (r - 1) - Buchstab578.buchstab r) / r := by
  exact (Buchstab578.buchstab_derivative r hr).deriv

private lemma buchstab_deriv_abs_le_two_k7q2 {r : ℝ} (hr : 2 < r) :
    |deriv Buchstab578.buchstab r| ≤ 2 / r := by
  rw [buchstab_deriv_eq_two_k7q2 hr, abs_div, abs_of_pos (by linarith : 0 < r)]
  apply (div_le_iff₀ (by linarith : 0 < r)).mpr
  have h1 := buchstab_abs_le_one_k7q2 (r - 1) (by linarith)
  have h2 := buchstab_abs_le_one_k7q2 r (by linarith)
  have hmul : (2 / r) * r = 2 := by
    field_simp [show r ≠ 0 by linarith]
  have htri := abs_sub (Buchstab578.buchstab (r - 1)) (Buchstab578.buchstab r)
  linarith [htri, h1, h2, hmul]

private lemma buchstab_deriv_factorial_k7q2 :
    ∀ k : ℕ, 2 ≤ k → ∀ r : ℝ, (k : ℝ) < r →
      |deriv Buchstab578.buchstab r| ≤ 2 / (Nat.factorial k : ℝ) := by
  intro k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  clear hk
  induction n with
  | zero =>
    intro r hr
    have h := buchstab_deriv_abs_le_two_k7q2 hr
    norm_num at hr
    have h1 : 2 / r ≤ 1 := by
      rw [div_le_one (by linarith : 0 < r)]
      linarith
    have h2 : (2 : ℝ) / (Nat.factorial 2 : ℝ) = 1 := by norm_num
    rw [h2]
    exact h.trans h1
  | succ n ih =>
    intro r hr
    have hdiff : |Buchstab578.buchstab r - Buchstab578.buchstab (r - 1)| ≤
        2 / (Nat.factorial (n + 2) : ℝ) := by
      have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
        (f := Buchstab578.buchstab) (s := Set.Icc (r - 1) r)
        (C := 2 / (Nat.factorial (n + 2) : ℝ)) (x := r - 1) (y := r)
        (fun x hx => (Buchstab578.buchstab_derivative x (by
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          push_cast at hr
          linarith [hx.1])).differentiableAt)
        (fun x hx => by
          have hn : ((n + 2 : ℕ) : ℝ) < x := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            push_cast at hr ⊢
            linarith [hx.1]
          have h := ih x hn
          simpa [Real.norm_eq_abs] using h)
        (convex_Icc (r - 1) r) ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
      simpa [Real.norm_eq_abs, abs_sub_comm] using hmvt
    have hrpos : 0 < r := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast at hr
      linarith
    rw [buchstab_deriv_eq_two_k7q2 (by push_cast at hr; linarith), abs_div, abs_of_pos hrpos]
    calc |Buchstab578.buchstab (r - 1) - Buchstab578.buchstab r| / r
        = |Buchstab578.buchstab r - Buchstab578.buchstab (r - 1)| / r := by
            rw [abs_sub_comm]
      _ ≤ (2 / (Nat.factorial (n + 2) : ℝ)) / r :=
            div_le_div_of_nonneg_right hdiff (le_of_lt hrpos)
      _ = 2 / ((Nat.factorial (n + 2) : ℝ) * r) := by rw [div_div]
      _ ≤ 2 / ((Nat.factorial (n + 2) : ℝ) * ((n + 3 : ℕ) : ℝ)) := by
            apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
              (by positivity)
            have hrge : ((n + 3 : ℕ) : ℝ) ≤ r := by push_cast at hr ⊢; linarith
            gcongr
      _ = 2 / (Nat.factorial (n + 3) : ℝ) := by
            congr 1
            rw [show n + 3 = (n + 2) + 1 by omega, Nat.factorial_succ (n + 2)]
            push_cast
            ring

private lemma eventually_one_le_div_log_sq_k7q2 :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t : ℝ, T ≤ t → (1 : ℝ) ≤ t / (Real.log t) ^ 2 := by
  have hcomp : Filter.Tendsto (fun t : ℝ => t / (Real.log t) ^ 2)
      Filter.atTop Filter.atTop := by
    have h1 := (Real.tendsto_exp_div_pow_atTop 2).comp Real.tendsto_log_atTop
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [Function.comp_def]
    rw [Real.exp_log ht]
  have hev : ∀ᶠ t in Filter.atTop, (1 : ℝ) ≤ t / (Real.log t) ^ 2 :=
    hcomp.eventually (Filter.eventually_ge_atTop (1 : ℝ))
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max 2 T0, le_max_left _ _, ?_⟩
  intro t ht
  exact hT0 t ((le_max_right 2 T0).trans ht)

private lemma hasDerivAt_logIntegral_k7q2 {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun u : ℝ => ∫ s in (2 : ℝ)..u, (1 : ℝ) / Real.log s)
      ((1 : ℝ) / Real.log x) x := by
  have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcAt : ContinuousAt (fun s : ℝ => (1 : ℝ) / Real.log s) x := by
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · exact continuousAt_log (by linarith : x ≠ 0)
    · exact hlogpos.ne'
  have hInt : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / Real.log s)
      MeasureTheory.volume (2 : ℝ) x := by
    apply ContinuousOn.intervalIntegrable_of_Icc hx
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.log (by fun_prop)
      intro s hs
      linarith [hs.1]
    · intro s hs
      exact (Real.log_pos (by linarith [hs.1])).ne'
  have hstrong : StronglyMeasurableAtFilter
      (fun s : ℝ => (1 : ℝ) / Real.log s) (nhds x) MeasureTheory.volume := by
    have hopen : IsOpen (Set.Ioi (1 : ℝ)) := isOpen_Ioi
    have hcontOn : ∀ y ∈ Set.Ioi (1 : ℝ),
        ContinuousAt (fun s : ℝ => (1 : ℝ) / Real.log s) y := by
      intro y hy
      have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
      refine ContinuousAt.div continuousAt_const (continuousAt_log (by linarith)) ?_
      exact (Real.log_pos hy1).ne'
    exact (ContinuousAt.stronglyMeasurableAtFilter
      (f := fun s : ℝ => (1 : ℝ) / Real.log s) hopen hcontOn) x (by
        show (1 : ℝ) < x
        linarith)
  exact intervalIntegral.integral_hasDerivAt_right hInt hstrong hcAt

private lemma logIntegral_sub_log_div_k7q2 (t : ℝ) (ht : 2 ≤ t) :
    (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) - t / Real.log t =
      -2 / Real.log 2 + ∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2 := by
  have hder : ∀ x ∈ Set.uIcc (2 : ℝ) t,
      HasDerivAt (fun u : ℝ => (∫ s in (2 : ℝ)..u, (1 : ℝ) / Real.log s) - u / Real.log u)
        ((1 : ℝ) / (Real.log x) ^ 2) x := by
    intro x hx
    rw [Set.uIcc_of_le ht] at hx
    have hx2 : 2 ≤ x := hx.1
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith)
    have hcAt : ContinuousAt (fun s : ℝ => (1 : ℝ) / Real.log s) x := by
      refine ContinuousAt.div continuousAt_const ?_ ?_
      · exact continuousAt_log (by linarith : x ≠ 0)
      · exact hlogpos.ne'
    have hInt : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / Real.log s)
        MeasureTheory.volume (2 : ℝ) x := by
      apply ContinuousOn.intervalIntegrable_of_Icc hx2
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · apply ContinuousOn.log (by fun_prop)
        intro s hs
        linarith [hs.1]
      · intro s hs
        exact (Real.log_pos (by linarith [hs.1])).ne'
    have hstrong : StronglyMeasurableAtFilter
        (fun s : ℝ => (1 : ℝ) / Real.log s) (nhds x) MeasureTheory.volume := by
      have hopen : IsOpen (Set.Ioi (1 : ℝ)) := isOpen_Ioi
      have hcontOn : ∀ y ∈ Set.Ioi (1 : ℝ),
          ContinuousAt (fun s : ℝ => (1 : ℝ) / Real.log s) y := by
        intro y hy
        have hy1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy
        refine ContinuousAt.div continuousAt_const (continuousAt_log (by linarith)) ?_
        exact (Real.log_pos hy1).ne'
      exact (ContinuousAt.stronglyMeasurableAtFilter
        (f := fun s : ℝ => (1 : ℝ) / Real.log s) hopen hcontOn) x (by
          show (1 : ℝ) < x
          linarith)
    have hdInt := intervalIntegral.integral_hasDerivAt_right hInt hstrong hcAt
    have hdDiv : HasDerivAt (fun u : ℝ => u / Real.log u)
        ((1 * Real.log x - x * x⁻¹) / (Real.log x) ^ 2) x :=
      (hasDerivAt_id x).div (hasDerivAt_log (by linarith : x ≠ 0)) hlogpos.ne'
    have hdDiv' : HasDerivAt (fun u : ℝ => u / Real.log u)
        (1 / Real.log x - 1 / (Real.log x) ^ 2) x := by
      convert hdDiv using 1
      field_simp [hlogpos.ne']
      try ring
    have hsub := hdInt.sub hdDiv'
    convert hsub using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / (Real.log s) ^ 2)
      MeasureTheory.volume (2 : ℝ) t := by
    apply ContinuousOn.intervalIntegrable_of_Icc ht
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.pow
      apply ContinuousOn.log continuousOn_id
      intro s hs
      show s ≠ 0
      linarith [hs.1]
    · intro s hs
      exact pow_ne_zero 2 (Real.log_pos (by linarith [hs.1])).ne'
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (2 : ℝ)) (b := t)
    (f := fun u : ℝ => (∫ s in (2 : ℝ)..u, (1 : ℝ) / Real.log s) - u / Real.log u)
    (f' := fun s : ℝ => (1 : ℝ) / (Real.log s) ^ 2) hder hint
  have hAt2 : (∫ s in (2 : ℝ)..(2 : ℝ), (1 : ℝ) / Real.log s) - 2 / Real.log 2 =
      -2 / Real.log 2 := by
    rw [intervalIntegral.integral_same]
    ring
  rw [hAt2] at hfund
  linarith

private lemma li_log_bound_k7q2 :
    ∃ C T : ℝ, 0 ≤ C ∧ 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      |(∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) - t / Real.log t|
        ≤ C * t / (Real.log t) ^ 2 := by
  obtain ⟨C, hC⟩ := Chebyshev.integral_one_div_log_sq_isBigO.bound
  obtain ⟨T1, hT1⟩ := Filter.eventually_atTop.mp hC
  obtain ⟨T0, hT0two, hT0⟩ := eventually_one_le_div_log_sq_k7q2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : ℝ := max C 0 + 2 / Real.log 2
  refine ⟨D, max (max 2 T0) T1, ?_, ?_, ?_⟩
  · dsimp [D]
    have h1 : 0 < 2 / Real.log 2 := by positivity
    have h2 : 0 ≤ max C 0 := le_max_right _ _
    linarith
  · exact le_trans hT0two (le_trans (le_max_right 2 T0) (le_max_left (max 2 T0) T1))
  · intro t ht
    have ht2 : 2 ≤ t := le_trans hT0two (le_trans (le_max_right 2 T0)
      (le_trans (le_max_left (max 2 T0) T1) ht))
    have hT0t : T0 ≤ t := le_trans (le_max_right 2 T0)
      (le_trans (le_max_left (max 2 T0) T1) ht)
    have hT1t : T1 ≤ t := le_trans (le_max_right (max 2 T0) T1) ht
    have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
    have hId := logIntegral_sub_log_div_k7q2 t ht2
    have hb := hT1 t hT1t
    have hb' : |∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2|
        ≤ max C 0 * (t / (Real.log t) ^ 2) := by
      have hnorm1 : ‖∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2‖ =
          |∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2| := Real.norm_eq_abs _
      have hnorm2 : ‖t / (Real.log t) ^ 2‖ = t / (Real.log t) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [hnorm1, hnorm2] at hb
      exact le_trans hb (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hu_one := hT0 t hT0t
    have hform : max C 0 * (t / (Real.log t) ^ 2) =
        max C 0 * t / (Real.log t) ^ 2 := by ring
    have hform2 : (2 / Real.log 2) * (t / (Real.log t) ^ 2) =
        2 / Real.log 2 * t / (Real.log t) ^ 2 := by ring
    have hconst : 2 / Real.log 2 ≤ (2 / Real.log 2) * (t / (Real.log t) ^ 2) := by
      have hpos : 0 ≤ 2 / Real.log 2 := by positivity
      simpa using mul_le_mul_of_nonneg_left hu_one hpos
    have htri : |(∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) - t / Real.log t|
        ≤ 2 / Real.log 2 +
          |∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2| := by
      rw [hId]
      calc |-2 / Real.log 2 + ∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2|
          = |-(2 / Real.log 2) + ∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2| := by ring_nf
        _ ≤ |-(2 / Real.log 2)| +
            |∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2| := abs_add_le _ _
        _ = 2 / Real.log 2 +
            |∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2| := by
            rw [abs_neg, abs_of_pos (by positivity)]
    have hsum : 2 / Real.log 2 +
        |∫ s in (2 : ℝ)..t, (1 : ℝ) / (Real.log s) ^ 2|
        ≤ (2 / Real.log 2) * (t / (Real.log t) ^ 2) +
          max C 0 * (t / (Real.log t) ^ 2) := by
      linarith [hconst, hb']
    calc |(∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) - t / Real.log t|
        ≤ (2 / Real.log 2) * (t / (Real.log t) ^ 2) +
          max C 0 * (t / (Real.log t) ^ 2) := htri.trans hsum
      _ = D * t / (Real.log t) ^ 2 := by
        dsimp [D]
        ring

private lemma prime_prefix_log_bound_k7q2 :
    ∃ K T : ℝ, 0 ≤ K ∧ 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        t / Real.log t| ≤ K * t / (Real.log t) ^ 2 := by
  obtain ⟨K1, T1, hK1, hT12, h1⟩ := pnt_li_bound_k7q2
  obtain ⟨C2, T2, hC2, hT22, h2⟩ := li_log_bound_k7q2
  refine ⟨K1 + C2, max T1 T2, by linarith, ?_, ?_⟩
  · exact le_trans hT12 (le_max_left _ _)
  · intro t ht
    have hT1t : T1 ≤ t := (le_max_left T1 T2).trans ht
    have hT2t : T2 ≤ t := (le_max_right T1 T2).trans ht
    have htri : |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        t / Real.log t|
        ≤ |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
            ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s| +
          |(∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) - t / Real.log t| := by
      have hdecomp : (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
          t / Real.log t =
          ((∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
            ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) +
          ((∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) - t / Real.log t) := by ring
      rw [hdecomp]
      exact abs_add_le _ _
    calc |(∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
          t / Real.log t|
        ≤ K1 * t / (Real.log t) ^ 2 + C2 * t / (Real.log t) ^ 2 :=
          htri.trans (add_le_add (h1 t hT1t) (h2 t hT2t))
      _ = (K1 + C2) * t / (Real.log t) ^ 2 := by ring

private lemma prime_prefix_le_two_k7q2 :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ t : ℝ, T ≤ t →
      (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m)
        ≤ 2 * t / Real.log t := by
  obtain ⟨K, T1, hK, hT12, h⟩ := prime_prefix_log_bound_k7q2
  let T : ℝ := max T1 (Real.exp (max K 1))
  refine ⟨T, le_trans hT12 (le_max_left _ _), ?_⟩
  intro t ht
  have hT1t : T1 ≤ t := (le_max_left _ _).trans ht
  have hEt : Real.exp (max K 1) ≤ t := (le_max_right _ _).trans ht
  have hlogK : K ≤ Real.log t := by
    have hloge : Real.log (Real.exp (max K 1)) = max K 1 := Real.log_exp _
    have hmono := Real.log_le_log (Real.exp_pos (max K 1)) hEt
    rw [hloge] at hmono
    exact le_trans (le_max_left K 1) hmono
  have ht2 : 2 ≤ t := le_trans hT12 hT1t
  have hlogpos : 0 < Real.log t := Real.log_pos (by linarith)
  have hb := h t hT1t
  have hle : (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
      t / Real.log t ≤ K * t / (Real.log t) ^ 2 := (abs_le.mp hb).2
  have hpos : 0 < t / Real.log t := by positivity
  calc (∑ m ∈ Finset.Ioc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m)
      ≤ t / Real.log t + K * t / (Real.log t) ^ 2 := by linarith
    _ = (1 + K / Real.log t) * (t / Real.log t) := by
        field_simp [hlogpos.ne']
        try ring
    _ ≤ 2 * (t / Real.log t) := by
        apply mul_le_mul_of_nonneg_right ?_ (le_of_lt hpos)
        have hKL : K / Real.log t ≤ 1 := by
          rw [div_le_one hlogpos]
          exact hlogK
        linarith
    _ = 2 * t / Real.log t := by ring

private lemma square_range_minFac_k7q2 {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ 2)
    {n : ℕ} (hn : n ∈ Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y)
    (hn1 : n ≠ 1) (hnp : ¬ n.Prime) :
    n.minFac.Prime ∧ (n.minFac : ℝ) = y ∧ n = n.minFac * n.minFac := by
  have hx0 : 0 ≤ x := by linarith
  simp only [Sieve565.sieved, Finset.mem_filter, Finset.mem_Ioc] at hn
  obtain ⟨hnI, hnsieve⟩ := hn
  have hnpos : 0 < n := hnI.1
  have hnp' : n.minFac.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hndvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hny : y ≤ (n.minFac : ℝ) := by
    by_contra hlt
    push Not at hlt
    exact hnsieve n.minFac hnp' hlt (by
      have h2 := hnp'.two_le
      intro h
      have := Nat.le_of_dvd (by norm_num : 0 < 1) h
      omega) hndvd
  have hpsq : n.minFac * n.minFac ≤ n := by simpa [pow_two] using Nat.minFac_sq_le_self hnpos hnp
  have hnle : (n : ℝ) ≤ x := by
    have hfloor : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
    have hcast : (n : ℝ) ≤ ((⌊x⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnI.2
    exact le_trans hcast hfloor
  have hsq_cast : ((n.minFac * n.minFac : ℕ) : ℝ) = ((n.minFac : ℕ) : ℝ) ^ 2 := by
    push_cast
    ring
  have hpsqR : ((n.minFac : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
    have hle : ((n.minFac * n.minFac : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpsq
    rwa [hsq_cast] at hle
  have hy2 : y ^ 2 ≤ (n : ℝ) := by
    have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ y) hny 2
    linarith
  have hminle : (n.minFac : ℝ) ≤ y := by
    have h1 : ((n.minFac : ℕ) : ℝ) ^ 2 ≤ y ^ 2 := le_trans hpsqR (le_trans hnle hxy)
    have hmin0 : 0 ≤ (n.minFac : ℝ) := Nat.cast_nonneg _
    have hy0 : 0 ≤ y := by linarith
    nlinarith [sq_nonneg ((n.minFac : ℝ) - y), sq_nonneg ((n.minFac : ℝ) + y)]
  have hmeq : (n.minFac : ℝ) = y := le_antisymm hminle hny
  have hn_eq : ((n.minFac * n.minFac : ℕ) : ℝ) = (n : ℝ) := by
    rw [hsq_cast, hmeq]
    have hle2 : (n : ℝ) ≤ y ^ 2 := le_trans hnle hxy
    linarith
  have hnat : n.minFac * n.minFac = n := by exact_mod_cast hn_eq
  exact ⟨hnp', hmeq, hnat.symm⟩

private lemma square_range_card_k7q2 {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) (hxy : x ≤ y ^ 2) :
    |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
      (1 + (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        (∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m))| ≤ 3 := by
  let N := Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y
  let Px := (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime
  let Py := (Finset.Ioc 0 ⌊y⌋₊).filter Nat.Prime
  let B := Px.filter (fun p : ℕ => y ≤ (p : ℝ))
  let D := Px \ Py
  have hx0 : 0 ≤ x := by linarith
  have hPxsum : (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m)
      = (Px.card : ℝ) := sum_primeWeight_eq_card_k7q2 _
  have hPysum : (∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m)
      = (Py.card : ℝ) := sum_primeWeight_eq_card_k7q2 _
  rw [hPxsum, hPysum]
  have h1N : 1 ∈ N := by
    simp only [N, Sieve565.sieved, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by norm_num, ?_⟩, ?_⟩
    · have h1x : (1 : ℝ) ≤ x := by linarith [hy, hyx]
      exact Nat.le_floor (by simpa using h1x)
    · intro p hp hpy hnot1 hdiv
      have hp2 := hp.two_le
      have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hdiv
      omega
  have hBN : B ⊆ N := by
    intro a ha
    simp only [B, Px, Finset.mem_filter] at ha
    obtain ⟨⟨haI, hap⟩, hay⟩ := ha
    simp only [N, Sieve565.sieved, Finset.mem_filter]
    refine ⟨haI, ?_⟩
    intro q hq hqy _ hqdiv
    have hqp : q = a := (Nat.prime_dvd_prime_iff_eq hq hap).mp hqdiv
    rw [hqp] at hqy
    linarith
  have h1notB : (1 : ℕ) ∉ B := by
    simp only [B, Px, Finset.mem_filter]
    rintro ⟨⟨_, hprime⟩, _⟩
    exact absurd hprime (by norm_num)
  have hlow_mem : insert 1 B ⊆ N := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | hB
    · exact h1N
    · exact hBN hB
  have hN_ge : B.card + 1 ≤ N.card := by
    have := Finset.card_le_card hlow_mem
    rwa [Finset.card_insert_of_notMem h1notB] at this
  change |(N.card : ℝ) - (1 + (Px.card : ℝ) - (Py.card : ℝ))| ≤ 3
  let E := N.filter (fun n => n ∉ insert 1 B)
  have hE_card : E.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [E, Finset.mem_filter] at ha hb
    obtain ⟨haN, haI⟩ := ha
    obtain ⟨hbN, hbI⟩ := hb
    have ha1 : a ≠ 1 := by intro h; subst a; exact haI (Finset.mem_insert_self _ _)
    have hb1 : b ≠ 1 := by intro h; subst b; exact hbI (Finset.mem_insert_self _ _)
    have haB : a ∉ B := by intro hB; exact haI (Finset.mem_insert_of_mem hB)
    have hbB : b ∉ B := by intro hB; exact hbI (Finset.mem_insert_of_mem hB)
    have ha_np : ¬ a.Prime := by
      intro hap
      apply haB
      simp only [B, Px, Finset.mem_filter]
      have haIoc : a ∈ Finset.Ioc 0 ⌊x⌋₊ ∧
          (∀ q : ℕ, q.Prime → (q : ℝ) < y → ¬ q ∣ 1 → ¬ q ∣ a) := by
        simpa [N, Sieve565.sieved, Finset.mem_filter] using haN
      refine ⟨⟨haIoc.1, hap⟩, ?_⟩
      by_contra hlt
      push Not at hlt
      exact haIoc.2 a hap hlt (by
        have h2 := hap.two_le
        intro h
        have := Nat.le_of_dvd (by norm_num : 0 < 1) h
        omega) (dvd_refl a)
    have hb_np : ¬ b.Prime := by
      intro hbp
      apply hbB
      simp only [B, Px, Finset.mem_filter]
      have hbIoc : b ∈ Finset.Ioc 0 ⌊x⌋₊ ∧
          (∀ q : ℕ, q.Prime → (q : ℝ) < y → ¬ q ∣ 1 → ¬ q ∣ b) := by
        simpa [N, Sieve565.sieved, Finset.mem_filter] using hbN
      refine ⟨⟨hbIoc.1, hbp⟩, ?_⟩
      by_contra hlt
      push Not at hlt
      exact hbIoc.2 b hbp hlt (by
        have h2 := hbp.two_le
        intro h
        have := Nat.le_of_dvd (by norm_num : 0 < 1) h
        omega) (dvd_refl b)
    obtain ⟨_, haf, haeq⟩ := square_range_minFac_k7q2 hy hyx hxy haN ha1 ha_np
    obtain ⟨_, hbf, hbeq⟩ := square_range_minFac_k7q2 hy hyx hxy hbN hb1 hb_np
    have hmin : a.minFac = b.minFac := by
      have : (a.minFac : ℝ) = (b.minFac : ℝ) := by linarith
      exact_mod_cast this
    rw [haeq, hbeq, hmin]
  have hN_le : N.card ≤ B.card + 2 := by
    have hsub : N ⊆ insert 1 B ∪ E := by
      intro n hn
      by_cases h : n ∈ insert 1 B
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (by simp only [E, Finset.mem_filter]; exact ⟨hn, h⟩)
    have hdisj : Disjoint (insert 1 B) E := by
      rw [Finset.disjoint_left]
      intro n hn1 hnE
      simp only [E, Finset.mem_filter] at hnE
      exact hnE.2 hn1
    calc N.card ≤ (insert 1 B ∪ E).card := Finset.card_le_card hsub
      _ = (insert 1 B).card + E.card := Finset.card_union_of_disjoint hdisj
      _ = B.card + 1 + E.card := by rw [Finset.card_insert_of_notMem h1notB]
      _ ≤ B.card + 1 + 1 := by linarith
      _ = B.card + 2 := by omega
  have hPyPx : Py ⊆ Px := by
    intro p hp
    simp only [Py, Px, Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, le_trans hp.1.2 (Nat.floor_mono hyx)⟩, hp.2⟩
  have hDB : D ⊆ B := by
    intro p hp
    simp only [D, Finset.mem_sdiff] at hp
    obtain ⟨hpPx, hpPy⟩ := hp
    simp only [Px, Finset.mem_filter, Finset.mem_Ioc] at hpPx
    obtain ⟨hpI, hpprime⟩ := hpPx
    simp only [B, Px, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨hpI, hpprime⟩, ?_⟩
    by_contra hlt
    push Not at hlt
    apply hpPy
    simp only [Py, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨hpI.1, ?_⟩, hpprime⟩
    exact Nat.le_floor (le_of_lt hlt)
  let E2 := B.filter (fun p => p ∉ D)
  have hE2_card : E2.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [E2, B, Px, Finset.mem_filter, Finset.mem_Ioc] at ha hb
    obtain ⟨⟨⟨haI, hap⟩, hay⟩, haD⟩ := ha
    obtain ⟨⟨⟨hbI, hbp⟩, hby⟩, hbD⟩ := hb
    have haPy : a ∈ Py := by
      by_contra hPy
      apply haD
      simp only [D, Px, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨haI, hap⟩, hPy⟩
    have hbPy : b ∈ Py := by
      by_contra hPy
      apply hbD
      simp only [D, Px, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hbI, hbp⟩, hPy⟩
    have ha_floor : (a : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have h : a ≤ ⌊y⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp haPy).1).2
      exact_mod_cast h
    have hb_floor : (b : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
      have h : b ≤ ⌊y⌋₊ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hbPy).1).2
      exact_mod_cast h
    have hfloor_le_y : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
    have ha_y : (a : ℝ) = y := by linarith
    have hb_y : (b : ℝ) = y := by linarith
    exact_mod_cast (show (a : ℝ) = (b : ℝ) by rw [ha_y, hb_y])
  have hD_card_le : D.card ≤ B.card := Finset.card_le_card hDB
  have hB_card_le : B.card ≤ D.card + 1 := by
    have hsub : B ⊆ D ∪ E2 := by
      intro p hp
      by_cases hD : p ∈ D
      · exact Finset.mem_union_left _ hD
      · exact Finset.mem_union_right _ (by simp only [E2, Finset.mem_filter]; exact ⟨hp, hD⟩)
    have hdisj : Disjoint D E2 := by
      rw [Finset.disjoint_left]
      intro p hpD hpE
      simp only [E2, Finset.mem_filter] at hpE
      exact hpE.2 hpD
    calc B.card ≤ (D ∪ E2).card := Finset.card_le_card hsub
      _ = D.card + E2.card := Finset.card_union_of_disjoint hdisj
      _ ≤ D.card + 1 := by linarith
  have hDcard : D.card = Px.card - Py.card := by
    have hdisj : Disjoint Py D := by
      rw [Finset.disjoint_left]
      intro p hpPy hpD
      simp only [D, Finset.mem_sdiff] at hpD
      exact hpD.2 hpPy
    have hunion : Py ∪ D = Px := by
      ext p
      simp only [Finset.mem_union, D, Finset.mem_sdiff]
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact hPyPx h
        · exact h
      · intro hp
        by_cases hpy : p ∈ Py
        · exact Or.inl hpy
        · exact Or.inr ⟨hp, hpy⟩
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc
    omega
  have hBrel : |(B.card : ℝ) - ((Px.card : ℝ) - (Py.card : ℝ))| ≤ 1 := by
    have hDreal : (Px.card : ℝ) - (Py.card : ℝ) = (D.card : ℝ) := by
      have hc : Px.card = Py.card + D.card := by
        have hle : Py.card ≤ Px.card := Finset.card_le_card hPyPx
        omega
      have hcast : (Px.card : ℝ) = (Py.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hc
      linarith
    rw [hDreal, abs_le]
    have h1 : (D.card : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hD_card_le
    have h2 : (B.card : ℝ) ≤ (D.card : ℝ) + 1 := by exact_mod_cast hB_card_le
    constructor <;> linarith
  have h1 : (B.card : ℝ) + 1 ≤ (N.card : ℝ) := by exact_mod_cast hN_ge
  have h2 : (N.card : ℝ) ≤ (B.card : ℝ) + 2 := by exact_mod_cast hN_le
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hBrel).1, (abs_le.mp hBrel).2]

private lemma buchstab_identity_card_k7q2 {x z Z : ℝ} (hx : 0 ≤ x) (hz : 1 < z) (hzZ : z ≤ Z) :
    ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) =
      ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 Z).card : ℝ) +
        ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter
          (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z),
          ((Sieve565.sieved (Finset.Ioc 0 ⌊x / (p : ℝ)⌋₊) 1 p).card : ℝ) := by
  let s := Finset.Ioc 0 ⌊x⌋₊
  have hs : ∀ a ∈ s, 0 < a := fun a ha => (Finset.mem_Ioc.mp ha).1
  have hpart := Sieve565.sieve_partition s 1 z Z hs hzZ
  have hdisj : Disjoint (Sieve565.sieved s 1 Z)
      ((Sieve565.cutPrimes s 1 z Z).biUnion (Sieve565.layer s 1)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨p, hp, hap⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨_, hpp, _, hpZ, hpn⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hpa⟩ := Finset.mem_filter.mp hap
    exact (Finset.mem_filter.mp ha).2 p hpp hpZ hpn hpa
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_biUnion (Sieve565.layers_disjoint s 1 z Z)] at hcard
  have hsup : s.sup id = ⌊x⌋₊ := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      exact (Finset.mem_Ioc.mp ha).2
    · by_cases hN : ⌊x⌋₊ = 0
      · simp [hN]
      · have hpos : 0 < ⌊x⌋₊ := Nat.pos_of_ne_zero hN
        have hmem : ⌊x⌋₊ ∈ s := by
          show ⌊x⌋₊ ∈ Finset.Ioc 0 ⌊x⌋₊
          exact Finset.mem_Ioc.mpr ⟨hpos, le_rfl⟩
        simpa using Finset.le_sup (f := id) hmem
  have hcut_eq : Sieve565.cutPrimes s 1 z Z =
      s.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z) := by
    ext r
    simp only [Sieve565.cutPrimes, Finset.mem_filter, Finset.mem_range, hsup]
    constructor
    · rintro ⟨hr, hpr, hzr, hrZ, _⟩
      refine ⟨?_, hpr, hzr, hrZ⟩
      have h2 := hpr.two_le
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · rintro ⟨hrs, hpr, hzr, hrZ⟩
      obtain ⟨hrpos, hrle⟩ := Finset.mem_Ioc.mp hrs
      refine ⟨by omega, hpr, hzr, hrZ, ?_⟩
      intro hdiv
      have hle := Nat.le_of_dvd (by norm_num : 0 < 1) hdiv
      have h2 := hpr.two_le
      omega
  have hcardR : ((Sieve565.sieved s 1 z).card : ℝ) =
      ((Sieve565.sieved s 1 Z).card : ℝ) +
        ∑ r ∈ Sieve565.cutPrimes s 1 z Z, ((Sieve565.layer s 1 r).card : ℝ) := by
    exact_mod_cast hcard
  have hsum_eq : (∑ r ∈ Sieve565.cutPrimes s 1 z Z, ((Sieve565.layer s 1 r).card : ℝ)) =
      ∑ p ∈ s.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z),
        ((Sieve565.sieved (Finset.Ioc 0 ⌊x / (p : ℝ)⌋₊) 1 p).card : ℝ) := by
    rw [hcut_eq]
    apply Finset.sum_congr rfl
    intro p hp
    exact layer_card_k7q2 hx (Finset.mem_filter.mp hp).2.1
  rw [hsum_eq] at hcardR
  simpa [s] using hcardR

private lemma base_case_bound_k7q2 :
    ∃ B T : ℝ, 0 ≤ B ∧ 2 ≤ T ∧ ∀ y x : ℝ, T ≤ y → y ≤ x → x ≤ y ^ 2 →
      |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
        (x / Real.log x - y / Real.log y)| ≤ B * x / (Real.log y) ^ 2 := by
  obtain ⟨K, T1, hK0, hT12, hK⟩ := prime_prefix_log_bound_k7q2
  obtain ⟨T0, hT02, hT0⟩ := eventually_one_le_div_log_sq_k7q2
  let B : ℝ := 2 * K + 4
  have hB0 : 0 ≤ B := by dsimp [B]; linarith
  refine ⟨B, max T1 T0, hB0, le_trans hT12 (le_max_left _ _), ?_⟩
  intro y x hyT hyx hxy
  have hT1y : T1 ≤ y := (le_max_left T1 T0).trans hyT
  have hT0y : T0 ≤ y := (le_max_right T1 T0).trans hyT
  have hy2 : 2 ≤ y := le_trans hT02 hT0y
  have hyy : 1 < y := by linarith
  have hx1 : 1 < x := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hyy
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlogxy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
  have hsq : |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
      (1 + (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        (∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m))| ≤ 3 :=
    square_range_card_k7q2 hy2 hyx hxy
  have hxP0 := hK x (le_trans hT1y hyx)
  have hyP0 := hK y hT1y
  have hlogsq : (Real.log y) ^ 2 ≤ (Real.log x) ^ 2 := by
    exact pow_le_pow_left₀ (le_of_lt hlogy) hlogxy 2
  have hxP : |(∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
      x / Real.log x| ≤ K * x / (Real.log y) ^ 2 := by
    refine le_trans hxP0 ?_
    have hposKx : 0 ≤ K * x := mul_nonneg hK0 (by linarith)
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogx) (sq_pos_of_pos hlogy)]
    exact mul_le_mul_of_nonneg_left hlogsq hposKx
  have hyP : |(∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
      y / Real.log y| ≤ K * x / (Real.log y) ^ 2 := by
    refine le_trans hyP0 ?_
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogy) (sq_pos_of_pos hlogy)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hyx hK0) (sq_nonneg _)
  have hconst : (4 : ℝ) ≤ 4 * (x / (Real.log y) ^ 2) := by
    have hlogsqpos : 0 < (Real.log y) ^ 2 := sq_pos_of_pos hlogy
    have hle_xy : (Real.log y) ^ 2 ≤ x := by
      have hy := (le_div_iff₀ hlogsqpos).mp (hT0 y hT0y)
      linarith
    have h1 : 1 ≤ x / (Real.log y) ^ 2 := (one_le_div hlogsqpos).mpr hle_xy
    linarith
  let A : ℝ := ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
      (1 + (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m) -
        (∑ m ∈ Finset.Ioc 0 ⌊y⌋₊, LeanLab.BHP1997.Decomp132.primeWeight m))
  let Bx : ℝ := (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      LeanLab.BHP1997.Decomp132.primeWeight m) - x / Real.log x
  let By : ℝ := (∑ m ∈ Finset.Ioc 0 ⌊y⌋₊,
      LeanLab.BHP1997.Decomp132.primeWeight m) - y / Real.log y
  have htri : |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
      (x / Real.log x - y / Real.log y)| ≤ |A| + |Bx| + |By| + 1 := by
    have hdecomp : ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
        (x / Real.log x - y / Real.log y) = A + Bx - By + 1 := by
      dsimp [A, Bx, By]
      ring
    rw [hdecomp]
    have h1 : |A + Bx - By + 1| = |(A + Bx) + (-By + 1)| := by
      congr 1
      ring
    rw [h1]
    calc |(A + Bx) + (-By + 1)|
        ≤ |A + Bx| + |-By + 1| := abs_add_le _ _
      _ ≤ (|A| + |Bx|) + (|-By| + |1|) :=
          add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = |A| + |Bx| + |By| + 1 := by rw [abs_neg]; norm_num; ring
  have hsqA : |A| ≤ 3 := by simpa [A] using hsq
  have hBx : |Bx| ≤ K * x / (Real.log y) ^ 2 := by simpa [Bx] using hxP
  have hBy : |By| ≤ K * x / (Real.log y) ^ 2 := by simpa [By] using hyP
  have hu1 : (1 : ℝ) ≤ x / (Real.log y) ^ 2 := by linarith [hconst]
  have hA_bound : |A| ≤ 3 * (x / (Real.log y) ^ 2) := by nlinarith [hsqA, hu1]
  have hsum := add_le_add (add_le_add (add_le_add hA_bound hBx) hBy) hu1
  have heq : 3 * (x / (Real.log y) ^ 2) +
      K * x / (Real.log y) ^ 2 + K * x / (Real.log y) ^ 2 +
      x / (Real.log y) ^ 2 = (2 * K + 4) * x / (Real.log y) ^ 2 := by
    field_simp [hlogy.ne']
    ring
  dsimp [B]
  linarith [htri, hsum, heq]

private lemma primeWeight_sum_Icc_eq_Ioc_k7q2 (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N, LeanLab.BHP1997.Decomp132.primeWeight k) =
      ∑ k ∈ Finset.Ioc 0 N, LeanLab.BHP1997.Decomp132.primeWeight k := by
  have hIcc : Finset.Icc 0 N = insert 0 (Finset.Ioc 0 N) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hnot : ¬ Nat.Prime 0 := by
    intro h; have := h.two_le; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  simp [LeanLab.BHP1997.Decomp132.primeWeight, hnot]

private lemma buchstab_deriv_moment_integrable_k7q2 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
      MeasureTheory.volume a b := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
      MeasureTheory.volume := by
    have h1 : Measurable (fun r : ℝ => |deriv Buchstab578.buchstab r|) :=
      (measurable_deriv Buchstab578.buchstab).abs
    have h2 : Measurable (fun r : ℝ => (r + 1) ^ 3) :=
      (measurable_id.add_const (1 : ℝ)).pow_const 3
    exact (h1.mul h2).aestronglyMeasurable
  have hfin : MeasureTheory.volume (Set.uIoc a b) ≠ ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  have hmset : MeasurableSet (Set.uIoc a b) := by
    rw [Set.uIoc_of_le hab]
    exact measurableSet_Ioc
  have hbdd : ∀ᵐ r ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
      ‖|deriv Buchstab578.buchstab r| * (r + 1) ^ 3‖ ≤ (b + 1) ^ 3 := by
    filter_upwards [MeasureTheory.ae_restrict_mem hmset] with r hr
    rw [Set.uIoc_of_le hab] at hr
    have hr2 : 2 < r := lt_of_le_of_lt ha hr.1
    have hd := buchstab_deriv_factorial_k7q2 2 (by norm_num) r hr2
    have hd1 : |deriv Buchstab578.buchstab r| ≤ 1 := by
      norm_num at hd ⊢
      exact hd
    have hpow : (r + 1) ^ 3 ≤ (b + 1) ^ 3 := by
      apply pow_le_pow_left₀ (by linarith : 0 ≤ r + 1) _ 3
      linarith [hr.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc |deriv Buchstab578.buchstab r| * (r + 1) ^ 3
        ≤ 1 * (b + 1) ^ 3 := by
          exact mul_le_mul hd1 hpow (by positivity) (by norm_num)
      _ = (b + 1) ^ 3 := one_mul _
  rw [intervalIntegrable_iff]
  exact MeasureTheory.Measure.integrableOn_of_bounded hfin hmeas hbdd

private lemma buchstab_deriv_moment_unit_k7q2 (k : ℕ) (hk : 2 ≤ k) :
    ∫ r in (k : ℝ)..((k : ℝ) + 1), |deriv Buchstab578.buchstab r| * (r + 1) ^ 3
      ≤ 2 * ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ) := by
  have hbound : ∀ r ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1),
      ‖|deriv Buchstab578.buchstab r| * (r + 1) ^ 3‖ ≤
        2 * ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ) := by
    intro r hr
    rw [Set.uIoc_of_le (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)] at hr
    have hder := buchstab_deriv_factorial_k7q2 k hk r hr.1
    have hpow : (r + 1) ^ 3 ≤ ((k : ℝ) + 2) ^ 3 := by
      apply pow_le_pow_left₀ (by linarith [hr.1] : 0 ≤ r + 1) _ 3
      linarith [hr.2]
    have hr1 : 0 ≤ r + 1 := by linarith [hr.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hr1 3))]
    calc |deriv Buchstab578.buchstab r| * (r + 1) ^ 3
        ≤ (2 / (Nat.factorial k : ℝ)) * ((k : ℝ) + 2) ^ 3 :=
          mul_le_mul hder hpow (pow_nonneg hr1 3) (by positivity)
      _ = 2 * ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (k : ℝ)) (b := (k : ℝ) + 1)
    (f := fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
    (C := 2 * ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ)) hbound
  have hnonneg : 0 ≤ ∫ r in (k : ℝ)..((k : ℝ) + 1),
      |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 := by
    apply intervalIntegral.integral_nonneg (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)
    intro r hr
    have hrk : (k : ℝ) ≤ r := hr.1
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hr1 : 0 ≤ r + 1 := by linarith
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hr1 3)
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg,
    show ((k : ℝ) + 1) - (k : ℝ) = 1 by ring, abs_one, mul_one] at hnorm
  exact hnorm

private lemma buchstab_deriv_moment_k7q2 :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ R : ℝ, 2 ≤ R →
      ∫ r in (2 : ℝ)..R, |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 ≤ J := by
  let a : ℕ → ℝ := fun k => 2 * ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ)
  have ha0 : ∀ k, 0 ≤ a k := fun k => by dsimp [a]; positivity
  have hrec : ∀ k : ℕ, 3 ≤ k → a (k + 1) ≤ a k / 2 := by
    intro k hk
    have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpoly : 2 * ((k : ℝ) + 3) ^ 3 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 3 := by
      have hdiff : ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ 3 - 2 * ((k : ℝ) + 3) ^ 3
          = (k : ℝ) ^ 4 + 5 * (k : ℝ) ^ 3 - 34 * (k : ℝ) - 46 := by ring
      have hnonneg : 0 ≤ (k : ℝ) ^ 4 + 5 * (k : ℝ) ^ 3 - 34 * (k : ℝ) - 46 := by
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ k) 4,
          pow_nonneg (by linarith : (0 : ℝ) ≤ k) 3,
          sq_nonneg ((k : ℝ) - 3)]
      linarith
    have hfac : (Nat.factorial (k + 1) : ℝ) =
        ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    dsimp [a]
    rw [hfac]
    have hfk : 0 < (Nat.factorial k : ℝ) := by positivity
    have hden : 0 < ((k : ℝ) + 1) * (Nat.factorial k : ℝ) := by positivity
    have hleft : 2 * ((k : ℝ) + 3) ^ 3 / (((k : ℝ) + 1) * (Nat.factorial k : ℝ))
        ≤ ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ) := by
      rw [div_le_div_iff₀ hden hfk]
      have hmul := mul_le_mul_of_nonneg_right hpoly (le_of_lt hfk)
      nlinarith [hmul]
    have hright : ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ) =
        (2 * ((k : ℝ) + 2) ^ 3 / (Nat.factorial k : ℝ)) / 2 := by
      field_simp [hfk.ne']
      try ring
    push_cast
    have hk3 : (k : ℝ) + 1 + 2 = (k : ℝ) + 3 := by ring
    rw [hk3]
    linarith [hleft, hright]
  have ha3_le : a 3 ≤ a 2 := by
    dsimp [a]
    norm_num
  have ha_le2 : ∀ N : ℕ, 2 ≤ N → a N ≤ a 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => exact le_rfl
    | succ N hN ih =>
      by_cases h3 : 3 ≤ N
      · have h := hrec N h3
        have hN0 := ha0 N
        linarith
      · have hN2 : N = 2 := by omega
        subst N
        exact ha3_le
  have hsum3 : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Finset.Icc 3 N, a k ≤ 2 * a 3 := by
    intro N hN
    have hinv : ∀ M : ℕ, 3 ≤ M → ∑ k ∈ Finset.Icc 3 M, a k ≤ 2 * a 3 - a M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton]
        linarith [ha0 3]
      | succ M hM ih =>
        have hsplit : Finset.Icc 3 (M + 1) =
            insert (M + 1) (Finset.Icc 3 M) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hsplit, Finset.sum_insert (by
          simp only [Finset.mem_Icc]; omega)]
        have hstep := hrec M hM
        have hM0 := ha0 M
        have hM1 := ha0 (M + 1)
        linarith
    by_cases h3 : 3 ≤ N
    · have h := hinv N h3
      linarith [ha0 N]
    · have hNle : N ≤ 2 := by omega
      have hsub : Finset.Icc 3 N = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        have hk2 := (Finset.mem_Icc.mp hk).2
        omega
      rw [hsub, Finset.sum_empty]
      linarith [ha0 3]
  have hlast_bound : ∀ N : ℕ, 2 ≤ N → ∀ R : ℝ, (N : ℝ) ≤ R → R < (N : ℝ) + 1 →
      ∫ r in (N : ℝ)..R, |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 ≤ a N := by
    intro N hN R hNR hRN
    have hbdd : ∀ r ∈ Set.uIoc (N : ℝ) R,
        ‖|deriv Buchstab578.buchstab r| * (r + 1) ^ 3‖ ≤ a N := by
      intro r hr
      rw [Set.uIoc_of_le hNR] at hr
      have hder := buchstab_deriv_factorial_k7q2 N hN r hr.1
      have hpow : (r + 1) ^ 3 ≤ ((N : ℝ) + 2) ^ 3 := by
        apply pow_le_pow_left₀ (by linarith [hr.1] : 0 ≤ r + 1) _ 3
        linarith [hr.2, hRN]
      have hr1 : 0 ≤ r + 1 := by linarith [hr.1]
      have hN1 : 0 ≤ (N : ℝ) + 1 := by linarith [hN]
      have hpow1 : 0 ≤ (r + 1) ^ 3 := pow_nonneg hr1 3
      have hbnd_pos : 0 ≤ 2 / (Nat.factorial N : ℝ) := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hpow1)]
      calc |deriv Buchstab578.buchstab r| * (r + 1) ^ 3
          ≤ (2 / (Nat.factorial N : ℝ)) * ((N : ℝ) + 2) ^ 3 :=
            mul_le_mul hder hpow hpow1 hbnd_pos
        _ = a N := by dsimp [a]; ring
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (N : ℝ)) (b := R)
      (f := fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
      (C := a N) hbdd
    have hnonneg : 0 ≤ ∫ r in (N : ℝ)..R,
        |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 := by
      apply intervalIntegral.integral_nonneg hNR
      intro r hr
      have hrN : (N : ℝ) ≤ r := hr.1
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hr1 : 0 ≤ r + 1 := by linarith
      exact mul_nonneg (abs_nonneg _) (pow_nonneg hr1 3)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      abs_of_nonneg (by linarith : 0 ≤ R - (N : ℝ))] at hnorm
    have hlen : R - (N : ℝ) ≤ 1 := by linarith
    have haN0 := ha0 N
    calc ∫ r in (N : ℝ)..R, |deriv Buchstab578.buchstab r| * (r + 1) ^ 3
        ≤ a N * (R - (N : ℝ)) := hnorm
      _ ≤ a N * 1 := mul_le_mul_of_nonneg_left hlen haN0
      _ = a N := mul_one _
  refine ⟨300, by norm_num, ?_⟩
  intro R hR
  set N : ℕ := ⌊R⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by simpa using hR : (2 : ℝ) ≤ R)
  have hNle : (N : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRN : R < (N : ℝ) + 1 := Nat.lt_floor_add_one R
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hint2N : IntervalIntegrable
      (fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
      MeasureTheory.volume (2 : ℝ) (N : ℝ) :=
    buchstab_deriv_moment_integrable_k7q2 (by norm_num) hN2R
  have hintNR : IntervalIntegrable
      (fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
      MeasureTheory.volume (N : ℝ) R :=
    buchstab_deriv_moment_integrable_k7q2 hN2R hNle
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint2N hintNR
  have hsplit : ∑ k ∈ Finset.Ico 2 N, ∫ (r : ℝ) in (k : ℝ)..((k : ℝ) + 1),
      |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 =
      ∫ (r : ℝ) in (2 : ℝ)..(N : ℝ),
        |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 := by
    have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (f := fun r : ℝ => |deriv Buchstab578.buchstab r| * (r + 1) ^ 3)
      (μ := MeasureTheory.volume) (a := fun k : ℕ => (k : ℝ))
      (m := 2) (n := N) hN2 (fun k hk => by
        have hk2 : 2 ≤ k := (Set.mem_Ico.mp hk).1
        have hcast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact buchstab_deriv_moment_integrable_k7q2 (by exact_mod_cast hk2) hcast)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_unit : ∑ k ∈ Finset.Ico 2 N,
        ∫ r in (k : ℝ)..((k : ℝ) + 1),
          |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 ≤
      ∑ k ∈ Finset.Ico 2 N, a k := by
    refine Finset.sum_le_sum ?_
    intro k hk
    exact buchstab_deriv_moment_unit_k7q2 k (Finset.mem_Ico.mp hk).1
  have hIco_sub : Finset.Ico 2 N ⊆ insert 2 (Finset.Icc 3 N) := by
    intro k hk
    simp only [Finset.mem_Ico] at hk
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum_Ico_le : ∑ k ∈ Finset.Ico 2 N, a k ≤ a 2 + 2 * a 3 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hIco_sub (fun k hk hknot => ha0 k)
    have hnot : (2 : ℕ) ∉ Finset.Icc 3 N := by
      simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_insert hnot] at hle
    linarith [hsum3 N hN2]
  have h2N_bound : ∫ r in (2 : ℝ)..(N : ℝ),
      |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 ≤ a 2 + 2 * a 3 := by
    rw [← hsplit]
    exact le_trans hsum_unit hsum_Ico_le
  have hN_bound : ∫ r in (N : ℝ)..R,
      |deriv Buchstab578.buchstab r| * (r + 1) ^ 3 ≤ a 2 := by
    exact le_trans (hlast_bound N hN2 R hNle hRN) (ha_le2 N hN2)
  have hvals : a 2 + 2 * a 3 + a 2 ≤ 300 := by
    dsimp [a]
    norm_num
  rw [← hadd]
  linarith [h2N_bound, hN_bound]

private lemma measurable_primePrefix_sum_k7q2 (N : ℕ) :
    Measurable (fun t : ℝ => ∑ k ∈ Finset.Icc 0 N,
      if (k : ℝ) ≤ t then LeanLab.BHP1997.Decomp132.primeWeight k else 0) := by
  induction N with
  | zero =>
    have hzero : (fun t : ℝ => ∑ k ∈ (Finset.Icc 0 0 : Finset ℕ),
        if (k : ℝ) ≤ t then LeanLab.BHP1997.Decomp132.primeWeight k else 0) =
        fun _ : ℝ => LeanLab.BHP1997.Decomp132.primeWeight 0 := by
      funext t
      have hnot : ¬ Nat.Prime 0 := by
        intro h
        have := h.two_le
        omega
      simp [Finset.Icc_self, LeanLab.BHP1997.Decomp132.primeWeight, hnot]
    rw [hzero]
    exact measurable_const
  | succ N ih =>
    have hsplit : Finset.Icc 0 (N + 1) = insert (N + 1) (Finset.Icc 0 N) := by
      ext k
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot : (N + 1) ∉ Finset.Icc 0 N := by
      simp only [Finset.mem_Icc]
      omega
    have heq : (fun t : ℝ => ∑ k ∈ Finset.Icc 0 (N + 1),
        if (k : ℝ) ≤ t then LeanLab.BHP1997.Decomp132.primeWeight k else 0) =
        fun t : ℝ => (if ((N + 1 : ℕ) : ℝ) ≤ t then
          LeanLab.BHP1997.Decomp132.primeWeight (N + 1) else 0) +
          ∑ k ∈ Finset.Icc 0 N,
            if (k : ℝ) ≤ t then LeanLab.BHP1997.Decomp132.primeWeight k else 0 := by
      funext t
      rw [hsplit, Finset.sum_insert hnot]
    rw [heq]
    have hterm : Measurable (fun t : ℝ =>
        if ((N + 1 : ℕ) : ℝ) ≤ t then
          LeanLab.BHP1997.Decomp132.primeWeight (N + 1) else 0) := by
      have hind : (fun t : ℝ => if ((N + 1 : ℕ) : ℝ) ≤ t then
          LeanLab.BHP1997.Decomp132.primeWeight (N + 1) else 0) =
          Set.indicator (Set.Ici (((N + 1 : ℕ) : ℝ)))
            (fun _ : ℝ => LeanLab.BHP1997.Decomp132.primeWeight (N + 1)) := by
        funext t
        simp [Set.indicator, Set.mem_Ici]
      rw [hind]
      exact measurable_const.indicator measurableSet_Ici
    exact hterm.add ih

private lemma primeWeight_sum_alt_k7q2 {t : ℝ} {N : ℕ} (ht0 : 0 ≤ t) (hN : ⌊t⌋₊ ≤ N) :
    (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) =
      ∑ k ∈ Finset.Icc 0 N,
        if (k : ℝ) ≤ t then LeanLab.BHP1997.Decomp132.primeWeight k else 0 := by
  have hset : (Finset.Icc 0 N).filter (fun k : ℕ => (k : ℝ) ≤ t) = Finset.Icc 0 ⌊t⌋₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h0, _⟩, hkt⟩
      exact ⟨h0, Nat.le_floor hkt⟩
    · rintro ⟨h0, hk⟩
      refine ⟨⟨h0, ?_⟩, ?_⟩
      · exact le_trans hk hN
      · exact le_trans (Nat.cast_le.mpr hk) (Nat.floor_le ht0)
  rw [← Finset.sum_filter, hset]

private lemma abel_prime_li_k7q2 {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hfi : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b) MeasureTheory.volume)
    (hP : IntervalIntegrable (fun t : ℝ => deriv f t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k))
      MeasureTheory.volume a b)
    (hL : IntervalIntegrable (fun t : ℝ => deriv f t *
        (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s))
      MeasureTheory.volume a b) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        f (k : ℝ) * LeanLab.BHP1997.Decomp132.primeWeight k)
      - ∫ t in a..b, f t / Real.log t
    = f b * ((∑ k ∈ Finset.Icc 0 ⌊b⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ s in (2 : ℝ)..b, (1 : ℝ) / Real.log s)
      - f a * ((∑ k ∈ Finset.Icc 0 ⌊a⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ s in (2 : ℝ)..a, (1 : ℝ) / Real.log s)
      - ∫ t in a..b, deriv f t *
        ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
          ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) := by
  have hAbel := sum_mul_eq_sub_sub_integral_mul
    (c := fun k : ℕ => LeanLab.BHP1997.Decomp132.primeWeight k)
    (f := f) (a := a) (b := b) (by linarith : (0 : ℝ) ≤ a) hab hf hfi
  rw [← intervalIntegral.integral_of_le hab] at hAbel
  have hu : ∀ t ∈ Set.uIcc a b, HasDerivAt f (deriv f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact (hf t ht).hasDerivAt
  have hv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun u : ℝ => ∫ s in (2 : ℝ)..u, (1 : ℝ) / Real.log s)
        ((1 : ℝ) / Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_logIntegral_k7q2 (le_trans ha ht.1)
  have hu' : IntervalIntegrable (deriv f) MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact hfi
  have hv' : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / Real.log t)
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.log (by fun_prop)
      intro t ht
      linarith [ht.1, ha]
    · intro t ht
      exact (Real.log_pos (by linarith [ht.1, ha])).ne'
  have hIBP0 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hIBP : ∫ t in a..b, f t / Real.log t =
      f b * (∫ s in (2 : ℝ)..b, (1 : ℝ) / Real.log s) -
        f a * (∫ s in (2 : ℝ)..a, (1 : ℝ) / Real.log s) -
        ∫ t in a..b, deriv f t * (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) := by
    have hfun : (fun t : ℝ => f t / Real.log t) =
        fun t : ℝ => f t * ((1 : ℝ) / Real.log t) := by
      funext t
      ring
    rw [hfun]
    exact hIBP0
  have hdiffint : ∫ t in a..b, deriv f t *
      ((∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s) =
      (∫ t in a..b, deriv f t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k)) -
      (∫ t in a..b, deriv f t *
        (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s)) := by
    rw [← intervalIntegral.integral_sub hP hL]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    ring
  rw [hAbel, hIBP, hdiffint]
  ring

private lemma integral_omega_subst_k7q2 {x y : ℝ} (hy : 1 < y) (hyx : y ^ 2 < x) :
    (∫ t in y..Real.sqrt x,
        Buchstab578.buchstab (Real.log x / Real.log t - 1) / (t * (Real.log t)^2))
      = (Real.log x / Real.log y * Buchstab578.buchstab (Real.log x / Real.log y) - 1)
          / Real.log x := by
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by nlinarith [sq_nonneg y]
  have hL : 0 < Real.log x := Real.log_pos (by nlinarith [sq_nonneg y] : 1 < x)
  have hy_lt_sqrt : y < Real.sqrt x := by
    by_contra h
    push Not at h
    have hsq := Real.sq_sqrt hx0.le
    have hsnonneg := Real.sqrt_nonneg x
    nlinarith
  have hle_y_sqrt : y ≤ Real.sqrt x := le_of_lt hy_lt_sqrt
  have hlogy : 0 < Real.log y := Real.log_pos hy
  set L := Real.log x
  set u := L / Real.log y
  have hu2 : 2 ≤ u := by
    dsimp [u, L]
    have hloglt : 2 * Real.log y < Real.log x := by
      have := Real.log_lt_log (by positivity : 0 < y ^ 2) hyx
      rwa [Real.log_pow] at this
    rw [le_div_iff₀ hlogy]
    exact le_of_lt hloglt
  have hderiv : ∀ t ∈ Set.uIcc y (Real.sqrt x),
      HasDerivAt (fun t : ℝ => Real.log x / Real.log t - 1)
        (-(Real.log x) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hle_y_sqrt] at ht
    have ht1 : 1 < t := lt_of_lt_of_le hy ht.1
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    have hd := (hasDerivAt_const (x := t) (c := Real.log x)).div
      (hasDerivAt_log (by linarith : t ≠ 0)) hlogt
    have hsub := hd.sub_const 1
    convert hsub using 1
    field_simp [hlogt]
    ring
  have hcont : ContinuousOn (fun t : ℝ => -(Real.log x) / (t * (Real.log t) ^ 2))
      (Set.uIcc y (Real.sqrt x)) := by
    rw [Set.uIcc_of_le hle_y_sqrt]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.mul continuousOn_id ?_
      · apply ContinuousOn.pow
        apply ContinuousOn.log continuousOn_id
        intro t ht
        show t ≠ 0
        linarith [ht.1, hy]
    · intro t ht
      have hlogt : Real.log t ≠ 0 :=
        (Real.log_pos (by linarith [ht.1, hy] : 1 < t)).ne'
      exact mul_ne_zero (by linarith [ht.1, hy]) (pow_ne_zero 2 hlogt)
  have hcomp := intervalIntegral.integral_comp_mul_deriv
    (a := y) (b := Real.sqrt x)
    (f := fun t : ℝ => Real.log x / Real.log t - 1)
    (f' := fun t : ℝ => -(Real.log x) / (t * (Real.log t) ^ 2))
    (g := Buchstab578.buchstab) hderiv hcont Buchstab578.buchstab_continuous
  have hs_y : Real.log x / Real.log y - 1 = u - 1 := by dsimp [u]
  have hs_sqrt : Real.log x / Real.log (Real.sqrt x) - 1 = 1 := by
    have hLxpos : 0 < Real.log x := by change 0 < L; exact hL
    rw [Real.log_sqrt hx0.le]
    field_simp [hLxpos.ne']
    ring
  simp only [Function.comp_apply, hs_y, hs_sqrt] at hcomp
  have hscaled : (∫ t in y..Real.sqrt x,
      Buchstab578.buchstab (Real.log x / Real.log t - 1) / (t * (Real.log t)^2))
      = -(1 / Real.log x) * (∫ t in y..Real.sqrt x,
        Buchstab578.buchstab (Real.log x / Real.log t - 1) *
          (-(Real.log x) / (t * (Real.log t)^2))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hle_y_sqrt] at ht
    have hlogt : Real.log t ≠ 0 :=
      (Real.log_pos (by linarith [ht.1, hy] : 1 < t)).ne'
    have ht0 : t ≠ 0 := by linarith [ht.1, hy]
    have hLxpos : 0 < Real.log x := by change 0 < L; exact hL
    field_simp [hlogt, ht0, hLxpos.ne']
    try ring
  have hint : (∫ z in (1 : ℝ)..(u - 1), Buchstab578.buchstab z)
      = u * Buchstab578.buchstab u - 1 := by
    have hrec := Buchstab578.buchstab_recurrence u hu2
    linarith
  calc (∫ t in y..Real.sqrt x,
      Buchstab578.buchstab (Real.log x / Real.log t - 1) / (t * (Real.log t)^2))
      = -(1 / Real.log x) * (∫ t in y..Real.sqrt x,
        Buchstab578.buchstab (Real.log x / Real.log t - 1) *
          (-(Real.log x) / (t * (Real.log t)^2))) := hscaled
    _ = -(1 / Real.log x) * (∫ z in (u - 1)..(1 : ℝ), Buchstab578.buchstab z) := by
        rw [hcomp]
    _ = -(1 / Real.log x) * (-∫ z in (1 : ℝ)..(u - 1), Buchstab578.buchstab z) := by
        rw [intervalIntegral.integral_symm]
    _ = -(1 / Real.log x) * (-(u * Buchstab578.buchstab u - 1)) := by rw [hint]
    _ = (Real.log x / Real.log y * Buchstab578.buchstab (Real.log x / Real.log y) - 1)
          / Real.log x := by
        dsimp [u, L]
        field_simp [hL.ne', hlogy.ne']
        try ring

private lemma intervalIntegrable_mul_primePrefix_k7q2
    {g : ℝ → ℝ} {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hgC : ∀ t ∈ Set.Icc a b, |g t| ≤ C) :
    IntervalIntegrable (fun t : ℝ => g t *
      (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k))
      MeasureTheory.volume a b := by
  let N : ℕ := ⌊b⌋₊
  let Q : ℝ → ℝ := fun t => ∑ k ∈ Finset.Icc 0 N,
    if (k : ℝ) ≤ t then LeanLab.BHP1997.Decomp132.primeWeight k else 0
  have hQm : Measurable Q := measurable_primePrefix_sum_k7q2 N
  have hs : MeasureTheory.volume (Set.uIoc a b) < ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  have hmset : MeasurableSet (Set.uIoc a b) := by
    rw [Set.uIoc_of_le hab]
    exact measurableSet_Ioc
  have hgaes : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    have hcont : ContinuousOn g (Set.uIoc a b) := by
      rw [Set.uIoc_of_le hab]
      exact hg.mono Set.Ioc_subset_Icc_self
    exact hcont.aestronglyMeasurable (by
      rw [Set.uIoc_of_le hab]
      exact measurableSet_Ioc)
  have hQaes : MeasureTheory.AEStronglyMeasurable Q (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (hQm.aemeasurable.mono_measure MeasureTheory.Measure.restrict_le_self).aestronglyMeasurable
  have hprod_aes : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => g t * Q t) (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (hgaes.aemeasurable.mul hQaes.aemeasurable).aestronglyMeasurable
  have hcongr : (fun t : ℝ => g t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k))
      =ᵐ[MeasureTheory.volume.restrict (Set.uIoc a b)] (fun t : ℝ => g t * Q t) := by
    filter_upwards [MeasureTheory.ae_restrict_mem hmset] with t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    have ht0 : 0 ≤ t := by linarith [ht.1, ha]
    have hfloor : ⌊t⌋₊ ≤ N := Nat.floor_mono ht.2
    have halt := primeWeight_sum_alt_k7q2 ht0 hfloor
    dsimp [Q]
    rw [halt]
  have hf_aes : MeasureTheory.AEStronglyMeasurable
      (fun t : ℝ => g t *
        (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    hprod_aes.congr hcongr.symm
  have hpw0 : ∀ k : ℕ, 0 ≤ LeanLab.BHP1997.Decomp132.primeWeight k := by
    intro k
    simp only [LeanLab.BHP1997.Decomp132.primeWeight]
    split_ifs <;> norm_num
  let Pmax : ℝ := ∑ k ∈ Finset.Icc 0 N, LeanLab.BHP1997.Decomp132.primeWeight k
  have hPmax0 : 0 ≤ Pmax := Finset.sum_nonneg (fun k hk => hpw0 k)
  have hbdd : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
      ‖g t * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k)‖ ≤
        max C 0 * Pmax := by
    filter_upwards [MeasureTheory.ae_restrict_mem hmset] with t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    have htIcc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, ht.2⟩
    have hgt : |g t| ≤ max C 0 := le_trans (hgC t htIcc) (le_max_left C 0)
    have ht0 : 0 ≤ t := by linarith [ht.1, ha]
    have hfloor : ⌊t⌋₊ ≤ N := Nat.floor_mono ht.2
    have hPeq : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        LeanLab.BHP1997.Decomp132.primeWeight k) = Q t :=
      primeWeight_sum_alt_k7q2 ht0 hfloor
    have hQnonneg : 0 ≤ Q t := by
      dsimp [Q]
      exact Finset.sum_nonneg (fun k hk => by
        split_ifs with hkt
        · exact hpw0 k
        · norm_num)
    have hQle : |Q t| ≤ Pmax := by
      rw [abs_of_nonneg hQnonneg]
      dsimp [Q, Pmax]
      refine Finset.sum_le_sum ?_
      intro k hk
      split_ifs with hkt
      · exact le_rfl
      · exact hpw0 k
    rw [Real.norm_eq_abs, hPeq, abs_mul]
    exact mul_le_mul hgt hQle (abs_nonneg _) (le_max_right C 0)
  rw [intervalIntegrable_iff]
  exact MeasureTheory.IntegrableOn.of_bound hs hf_aes (max C 0 * Pmax) hbdd

private lemma intervalIntegrable_mul_logIntegral_k7q2
    {g : ℝ → ℝ} {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hg : ContinuousOn g (Set.Icc a b))
    (hgC : ∀ t ∈ Set.Icc a b, |g t| ≤ C) :
    IntervalIntegrable (fun t : ℝ => g t *
      (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s)) MeasureTheory.volume a b := by
  let L : ℝ → ℝ := fun t => ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s
  have hs : MeasureTheory.volume (Set.uIoc a b) < ⊤ := by
    rw [Set.uIoc_of_le hab, Real.volume_Ioc]
    simp
  have hmset : MeasurableSet (Set.uIoc a b) := by
    rw [Set.uIoc_of_le hab]
    exact measurableSet_Ioc
  have hLcont : ContinuousOn L (Set.Icc a b) := by
    intro t ht
    exact (hasDerivAt_logIntegral_k7q2 (le_trans ha ht.1)).continuousAt.continuousWithinAt
  have hgaes : MeasureTheory.AEStronglyMeasurable g (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    have hcont : ContinuousOn g (Set.uIoc a b) := by
      rw [Set.uIoc_of_le hab]
      exact hg.mono Set.Ioc_subset_Icc_self
    exact hcont.aestronglyMeasurable (by
      rw [Set.uIoc_of_le hab]
      exact measurableSet_Ioc)
  have hLaes : MeasureTheory.AEStronglyMeasurable L (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
    have hcont : ContinuousOn L (Set.uIoc a b) := by
      rw [Set.uIoc_of_le hab]
      exact hLcont.mono Set.Ioc_subset_Icc_self
    exact hcont.aestronglyMeasurable (by
      rw [Set.uIoc_of_le hab]
      exact measurableSet_Ioc)
  have hprod_aes : MeasureTheory.AEStronglyMeasurable (fun t : ℝ => g t * L t)
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
    (hgaes.aemeasurable.mul hLaes.aemeasurable).aestronglyMeasurable
  have hlogcont : ContinuousOn (fun s : ℝ => (1 : ℝ) / Real.log s) (Set.Icc (2 : ℝ) b) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.log (by fun_prop)
      intro s hs
      linarith [hs.1]
    · intro s hs
      exact (Real.log_pos (by linarith [hs.1])).ne'
  have hLnonneg : ∀ t ∈ Set.Icc a b, 0 ≤ L t := by
    intro t ht
    apply intervalIntegral.integral_nonneg (by linarith [ht.1, ha])
    intro s hs
    exact le_of_lt (one_div_pos.mpr (Real.log_pos (by linarith [hs.1, ha])))
  have hLle : ∀ t ∈ Set.Icc a b, |L t| ≤ L b := by
    intro t ht
    have hnon := hLnonneg t ht
    rw [abs_of_nonneg hnon]
    have hint_2t : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / Real.log s)
        MeasureTheory.volume (2 : ℝ) t :=
      ContinuousOn.intervalIntegrable_of_Icc (by linarith [ht.1, ha])      (hlogcont.mono (Set.Icc_subset_Icc_right ht.2))
    have hint_tb : IntervalIntegrable (fun s : ℝ => (1 : ℝ) / Real.log s)
        MeasureTheory.volume t b :=
      ContinuousOn.intervalIntegrable_of_Icc ht.2
        (hlogcont.mono (Set.Icc_subset_Icc_left (le_trans ha ht.1)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_2t hint_tb
    have htb_nonneg : 0 ≤ ∫ s in t..b, (1 : ℝ) / Real.log s := by
      apply intervalIntegral.integral_nonneg ht.2
      intro s hs
      exact le_of_lt (one_div_pos.mpr (Real.log_pos (by linarith [hs.1, ht.1, ha])))
    dsimp [L]
    linarith
  have hbdd : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc a b)),
      ‖g t * L t‖ ≤ max C 0 * L b := by
    filter_upwards [MeasureTheory.ae_restrict_mem hmset] with t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    have htIcc : t ∈ Set.Icc a b := ⟨le_of_lt ht.1, ht.2⟩
    have hgt : |g t| ≤ max C 0 := le_trans (hgC t htIcc) (le_max_left C 0)
    have hL : |L t| ≤ L b := hLle t htIcc
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hgt hL (abs_nonneg _) (le_max_right C 0)
  rw [intervalIntegrable_iff]
  exact MeasureTheory.IntegrableOn.of_bound hs hprod_aes (max C 0 * L b) hbdd

private lemma hasDerivAt_const_div_log_k7q2 (L t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun u : ℝ => L / Real.log u)
      (-(L) / (t * (Real.log t) ^ 2)) t := by
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have ht0 : t ≠ 0 := by linarith
  have hd := (hasDerivAt_const (x := t) (c := L)).div
    (hasDerivAt_log ht0) hlogt
  convert hd using 1
  field_simp [hlogt, ht0]
  ring

private lemma hasDerivAt_upper_kernel_k7q2 (x t : ℝ) (ht : 2 ≤ t)
    (hD : 0 < Real.log x - Real.log t) :
    HasDerivAt (fun u : ℝ => x / (u * (Real.log x - Real.log u)))
      (-(x * (Real.log x - Real.log t - 1)) /
        (t * (Real.log x - Real.log t)) ^ 2) t := by
  have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith : 1 < t)).ne'
  have hden : HasDerivAt (fun u : ℝ => u * (Real.log x - Real.log u))
      (Real.log x - Real.log t - 1) t := by
    have h1 : HasDerivAt (fun u : ℝ => Real.log x - Real.log u) (-(t⁻¹)) t := by
      have hc : HasDerivAt (fun _ : ℝ => Real.log x) 0 t := hasDerivAt_const t (Real.log x)
      have hl := hasDerivAt_log (by linarith : t ≠ 0)
      have h := hc.sub hl
      convert h using 1
      try ring
    have h := (hasDerivAt_id t).mul h1
    convert h using 1
    · funext u
      simp only [Pi.mul_apply, id_eq]
      try ring
    · field_simp [hlogt]
      simp only [id_eq]
      ring
  have hne : t * (Real.log x - Real.log t) ≠ 0 := by
    have htpos : 0 < t := by linarith
    positivity
  have hd := (hasDerivAt_const (x := t) (c := x)).div hden hne
  convert hd using 1
  field_simp [hne]
  try ring

private lemma hasDerivAt_lower_kernel_k7q2 (x t : ℝ) (hx : 1 < x) (ht : 1 < t)
    (hr : 2 < Real.log x / Real.log t - 1) :
    HasDerivAt (fun u : ℝ => x * Buchstab578.buchstab (Real.log x / Real.log u - 1) /
        (u * Real.log u))
      (-(x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
              Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
              (Real.log x / Real.log t - 1)) * Real.log x +
            Buchstab578.buchstab (Real.log x / Real.log t - 1) *
              (Real.log t + 1) * Real.log t)) /
        (t ^ 2 * (Real.log t) ^ 3)) t := by
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have ht0 : t ≠ 0 := by linarith
  have harg := hasDerivAt_const_div_log_k7q2 (Real.log x) t ht
  have harg' : HasDerivAt (fun u : ℝ => Real.log x / Real.log u - 1)
      (-(Real.log x) / (t * (Real.log t) ^ 2)) t := by
    have hsub := harg.sub_const 1
    convert hsub using 1
  have hw := (Buchstab578.buchstab_derivative (Real.log x / Real.log t - 1) hr).comp t harg'
  have hden : HasDerivAt (fun u : ℝ => u * Real.log u)
      (Real.log t + 1) t := by
    have h := (hasDerivAt_id t).mul (hasDerivAt_log ht0)
    convert h using 1
    · funext u
      simp
    · field_simp [hlogt, ht0]
      simp only [id_eq]
      ring
  have hnum : HasDerivAt
      (fun u : ℝ => x * Buchstab578.buchstab (Real.log x / Real.log u - 1))
      (x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
              Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
              (Real.log x / Real.log t - 1)) *
            (-(Real.log x) / (t * (Real.log t) ^ 2)))) t :=
    (hw.const_mul x)
  have hne : t * Real.log t ≠ 0 := by positivity
  have hquot := hnum.div hden hne
  convert hquot using 1
  field_simp [hne, hlogt, ht0]
  ring

set_option maxHeartbeats 800000 in
private lemma prime_sum_upper_error_k7q2 :
    ∃ C T : ℝ, 0 ≤ C ∧ 2 ≤ T ∧ ∀ x a b : ℝ, T ≤ x →
      2 ≤ a → a ≤ b → b ≤ Real.sqrt x → Real.exp (Real.log x / 3) ≤ a →
      |(∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
          (x / ((p : ℝ) * (Real.log x - Real.log p))) *
            LeanLab.BHP1997.Decomp132.primeWeight p) -
        ∫ t in a..b, x / (t * (Real.log x - Real.log t) * Real.log t)|
        ≤ C * x / (Real.log a) ^ 2 := by
  obtain ⟨K, T1, hKpos, hT12, hK⟩ := pnt_li_bound_k7q2
  have hK0 : 0 ≤ K := le_of_lt hKpos
  let C : ℝ := 8 * K
  have hC0 : 0 ≤ C := by dsimp [C]; linarith
  let M : ℝ := max T1 2
  let T : ℝ := Real.exp (max (3 * Real.log M) 12)
  refine ⟨C, T, hC0, ?_, ?_⟩
  · have hpos : (0 : ℝ) < T := Real.exp_pos _
    have h2 : (2 : ℝ) ≤ T := by
      dsimp [T]
      have hle : Real.exp 12 ≤ Real.exp (max (3 * Real.log M) 12) :=
        Real.exp_le_exp.mpr (le_max_right _ _)
      have h12 : (12 : ℝ) ≤ Real.exp 12 := by
        have := Real.add_one_le_exp 12
        linarith
      linarith
    linarith
  · intro x a b hxT ha hab hbsqrt haexp
    have hM2 : 2 ≤ M := le_max_right _ _
    have hT1M : T1 ≤ M := le_max_left _ _
    have hMpos : 0 < M := by linarith
    have hlogT : Real.log T = max (3 * Real.log M) 12 := Real.log_exp _
    have hxlog : max (3 * Real.log M) 12 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos _) hxT
      rw [hlogT] at h
      exact h
    have hL12 : 12 ≤ Real.log x := le_trans (le_max_right _ _) hxlog
    have hx1 : 1 < x := by
      have hge : (1 : ℝ) < Real.exp 12 := by
        have := Real.add_one_le_exp (12 : ℝ)
        linarith
      have hxexp : Real.exp 12 ≤ x := by
        have := Real.exp_pos (max (3 * Real.log M) 12) -- dummy? 
        have hle : Real.exp 12 ≤ Real.exp (max (3 * Real.log M) 12) :=
          Real.exp_le_exp.mpr (le_max_right _ _)
        exact le_trans hle hxT
      linarith
    have hx0 : 0 < x := by linarith
    have hT1a : T1 ≤ a := by
      have hme : M ≤ Real.exp (Real.log x / 3) := by
        rw [← Real.exp_log hMpos]
        apply Real.exp_le_exp.mpr
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
        have h3 : 3 * Real.log M ≤ Real.log x := le_trans (le_max_left _ _) hxlog
        nlinarith [h3]
      exact le_trans hT1M (le_trans hme haexp)
    have ha2 : 2 ≤ a := le_trans hT12 hT1a
    have hloga_ge : 4 ≤ Real.log a := by
      have hlog : Real.log (Real.exp (Real.log x / 3)) ≤ Real.log a :=
        Real.log_le_log (Real.exp_pos _) haexp
      rw [Real.log_exp] at hlog
      linarith
    have hloga_ge_L3 : Real.log x / 3 ≤ Real.log a := by
      have hlog : Real.log (Real.exp (Real.log x / 3)) ≤ Real.log a :=
        Real.log_le_log (Real.exp_pos _) haexp
      rwa [Real.log_exp] at hlog
    have hDpos_of : ∀ t ∈ Set.Icc a b, 0 < Real.log x - Real.log t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1, ha2]
      have hlogt_le : Real.log t ≤ Real.log (Real.sqrt x) :=
        Real.log_le_log htpos (le_trans ht.2 hbsqrt)
      rw [Real.log_sqrt hx0.le] at hlogt_le
      linarith
    have hDge_of : ∀ t ∈ Set.Icc a b, 1 ≤ Real.log x - Real.log t := by
      intro t ht
      have htpos : 0 < t := by linarith [ht.1, ha2]
      have hlogt_le : Real.log t ≤ Real.log x / 2 := by
        have h := Real.log_le_log htpos (le_trans ht.2 hbsqrt)
        rwa [Real.log_sqrt hx0.le] at h
      linarith
    let f : ℝ → ℝ := fun t => x / (t * (Real.log x - Real.log t))
    have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f
        (-(x * (Real.log x - Real.log t - 1)) /
          (t * (Real.log x - Real.log t)) ^ 2) t := by
      intro t ht
      exact hasDerivAt_upper_kernel_k7q2 x t (le_trans ha2 ht.1) (hDpos_of t ht)
    have hcont_D : ContinuousOn (fun t : ℝ => Real.log x - Real.log t) (Set.Icc a b) := by
      refine continuousOn_const.sub ?_
      apply ContinuousOn.log continuousOn_id
      intro t ht
      show t ≠ 0
      linarith [ht.1, ha2]
    have hcont_formula : ContinuousOn (fun t : ℝ =>
        -(x * (Real.log x - Real.log t - 1)) /
          (t * (Real.log x - Real.log t)) ^ 2) (Set.Icc a b) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · have hmul : ContinuousOn (fun t : ℝ =>
            (-x) * (Real.log x - Real.log t - 1)) (Set.Icc a b) :=
          continuousOn_const.mul (hcont_D.sub continuousOn_const)
        simpa [neg_mul] using hmul
      · exact (ContinuousOn.mul continuousOn_id hcont_D).pow 2
      · intro t ht
        have hD := hDpos_of t ht
        have htpos : 0 < t := by linarith [ht.1, ha2]
        positivity
    have hcont_deriv : ContinuousOn (deriv f) (Set.Icc a b) :=
      hcont_formula.congr (fun t ht => (hderiv t ht).deriv)
    have hfi : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b) MeasureTheory.volume :=
      hcont_deriv.integrableOn_Icc
    have hCder : ∀ t ∈ Set.Icc a b, |deriv f t| ≤ x / a ^ 2 := by
      intro t ht
      rw [(hderiv t ht).deriv]
      have hD := hDpos_of t ht
      have hD1 := hDge_of t ht
      have htpos : 0 < t := by linarith [ht.1, ha2]
      have hapos : 0 < a := by linarith
      have hdenpos : 0 < (t * (Real.log x - Real.log t)) ^ 2 := by positivity
      rw [abs_div, abs_neg, abs_of_pos hdenpos]
      have hnum : |x * (Real.log x - Real.log t - 1)| =
          x * (Real.log x - Real.log t - 1) := by
        rw [abs_of_nonneg (by nlinarith)]
      rw [hnum]
      have h1 : x * (Real.log x - Real.log t - 1) ≤ x * (Real.log x - Real.log t) := by
        nlinarith
      calc x * (Real.log x - Real.log t - 1) / (t * (Real.log x - Real.log t)) ^ 2
          ≤ x * (Real.log x - Real.log t) / (t * (Real.log x - Real.log t)) ^ 2 :=
            div_le_div_of_nonneg_right h1 (le_of_lt hdenpos)
        _ = x / (t ^ 2 * (Real.log x - Real.log t)) := by
            field_simp [show t ≠ 0 by linarith, show Real.log x - Real.log t ≠ 0 by linarith]
            try ring
        _ ≤ x / a ^ 2 := by
            apply div_le_div_of_nonneg_left (by linarith)
            · positivity
            · have ht2 : a ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hapos]
              nlinarith [hD1, ht2, hapos]
    have hPint := intervalIntegrable_mul_primePrefix_k7q2 ha2 hab hcont_deriv hCder
    have hLint := intervalIntegrable_mul_logIntegral_k7q2 ha2 hab hcont_deriv hCder
    have hAbel := abel_prime_li_k7q2 ha2 hab
      (f := f) (fun t ht => (hderiv t ht).differentiableAt) hfi hPint hLint
    let E : ℝ → ℝ := fun t => (∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        LeanLab.BHP1997.Decomp132.primeWeight k) -
      ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s
    have hAbelE : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        f (k : ℝ) * LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ t in a..b, f t / Real.log t
        = f b * E b - f a * E a - ∫ t in a..b, deriv f t * E t := by
      simpa [E] using hAbel
    have hEbound : ∀ t : ℝ, T1 ≤ t → |E t| ≤ K * t / (Real.log t) ^ 2 := by
      intro t htT
      dsimp [E]
      rw [primeWeight_sum_Icc_eq_Ioc_k7q2]
      exact hK t htT
    have hsingle : ∀ t : ℝ, a ≤ t → t ≤ b →
        |f t * E t| ≤ 2 * K * x / (Real.log a) ^ 2 := by
      intro t hat htb
      have htIcc : t ∈ Set.Icc a b := ⟨hat, htb⟩
      have htT1 : T1 ≤ t := le_trans hT1a hat
      have hlogta : Real.log a ≤ Real.log t :=
        Real.log_le_log (by linarith) hat
      have hDtwo : Real.log x / 2 ≤ Real.log x - Real.log t := by
        have htpos : 0 < t := by linarith [hat, ha2]
        have h := Real.log_le_log htpos (le_trans htb hbsqrt)
        rw [Real.log_sqrt hx0.le] at h
        linarith
      have hlogxpos : 0 < Real.log x := Real.log_pos hx1
      have htpos' : 0 < t := by linarith [hat, ha2]
      have hft_bound : |f t| ≤ 2 * x / (t * Real.log x) := by
        have hD := hDpos_of t htIcc
        have hdenpos : 0 < t * (Real.log x - Real.log t) := mul_pos htpos' hD
        have hft_pos : 0 < f t := by
          dsimp [f]
          exact div_pos hx0 hdenpos
        rw [abs_of_pos hft_pos]
        have hdenpos2 : 0 < t * Real.log x := mul_pos htpos' hlogxpos
        rw [div_le_div_iff₀ hdenpos hdenpos2]
        have hmul := mul_le_mul_of_nonneg_left hDtwo
          (le_of_lt (mul_pos hx0 htpos'))
        nlinarith [hmul, htpos', hlogxpos, hx0]
      have hEt := hEbound t htT1
      rw [abs_mul]
      calc |f t| * |E t|
          ≤ (2 * x / (t * Real.log x)) * (K * t / (Real.log t) ^ 2) := by
            exact mul_le_mul hft_bound hEt (abs_nonneg _)
              (div_nonneg (by positivity) (mul_pos htpos' hlogxpos).le)
        _ = 2 * K * x / ((Real.log x) * (Real.log t) ^ 2) := by
            field_simp [show t ≠ 0 by linarith,
              hlogxpos.ne',
              show Real.log t ≠ 0 by linarith]
            try ring
        _ ≤ 2 * K * x / (Real.log a) ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity)
            · positivity
            · have hsq : (Real.log a) ^ 2 ≤ (Real.log t) ^ 2 :=
                pow_le_pow_left₀ (by linarith) hlogta 2
              have hlogx_ge_a : Real.log a ≤ Real.log x := by
                have := Real.log_le_log (by linarith : 0 < a) (le_trans hab hbsqrt)
                rw [Real.log_sqrt hx0.le] at this
                linarith
              have hlogapos' : 0 < Real.log a := by linarith [hloga_ge]
              nlinarith only [hsq, hlogx_ge_a, hL12, hlogta, hlogapos']
    have hboundary : |f b * E b - f a * E a| ≤ 4 * K * x / (Real.log a) ^ 2 := by
      have hb := hsingle b hab le_rfl
      have ha' := hsingle a le_rfl hab
      calc |f b * E b - f a * E a|
          ≤ |f b * E b| + |f a * E a| := abs_sub _ _
        _ ≤ 2 * K * x / (Real.log a) ^ 2 + 2 * K * x / (Real.log a) ^ 2 :=
            add_le_add hb ha'
        _ = 4 * K * x / (Real.log a) ^ 2 := by ring
    have hEint : IntervalIntegrable (fun t : ℝ => deriv f t * E t)
        MeasureTheory.volume a b := by
      have hsub := hPint.sub hLint
      have hEq : Set.EqOn (fun t : ℝ => deriv f t * E t)
          (fun t : ℝ => deriv f t *
              (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
            deriv f t * (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s))
          (Set.uIoc a b) := by
        intro t ht
        rw [Set.uIoc_of_le hab] at ht
        dsimp [E]
        ring
      exact (intervalIntegrable_congr hEq).mpr hsub
    have habsint : IntervalIntegrable (fun t : ℝ => |deriv f t * E t|)
        MeasureTheory.volume a b := hEint.abs
    let C0 : ℝ := 2 * K * x / (Real.log a) ^ 3
    have hboundint : IntervalIntegrable (fun t : ℝ => C0 / t)
        MeasureTheory.volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      refine ContinuousOn.div continuousOn_const continuousOn_id ?_
      intro t ht
      linarith [ht.1, ha2]
    have hpoint : ∀ t ∈ Set.Icc a b, |deriv f t * E t| ≤ C0 / t := by
      intro t ht
      have htT1 : T1 ≤ t := le_trans hT1a ht.1
      have hD := hDpos_of t ht
      have hD1 := hDge_of t ht
      have htpos : 0 < t := by linarith [ht.1, ha2]
      have hlogxpos_pt : 0 < Real.log x := Real.log_pos hx1
      have hlogta : Real.log a ≤ Real.log t := Real.log_le_log (by linarith) ht.1
      have hDtwo : Real.log x / 2 ≤ Real.log x - Real.log t := by
        have h := Real.log_le_log htpos (le_trans ht.2 hbsqrt)
        rw [Real.log_sqrt hx0.le] at h
        linarith
      have hEt := hEbound t htT1
      rw [abs_mul]
      have hft : |deriv f t| ≤ 2 * x / (t ^ 2 * Real.log x) := by
        rw [(hderiv t ht).deriv]
        have hdenpos : 0 < (t * (Real.log x - Real.log t)) ^ 2 :=
          pow_pos (mul_pos htpos hD) 2
        rw [abs_div, abs_neg, abs_of_pos hdenpos]
        have hnum : |x * (Real.log x - Real.log t - 1)| =
            x * (Real.log x - Real.log t - 1) := by
          rw [abs_of_nonneg (mul_nonneg (le_of_lt hx0) (by linarith [hD1]))]
        rw [hnum]
        have hden2 : 0 < t ^ 2 * Real.log x :=
          mul_pos (pow_pos htpos 2) hlogxpos_pt
        rw [div_le_div_iff₀ hdenpos hden2]
        have ha1 : Real.log x - Real.log t - 1 ≤ Real.log x - Real.log t := by linarith
        have ha_nn : 0 ≤ Real.log x - Real.log t := le_of_lt hD
        have hlogx_le_2a : Real.log x ≤ 2 * (Real.log x - Real.log t) := by
          linarith [hDtwo]
        have hstep1 : x * (Real.log x - Real.log t - 1) ≤
            x * (Real.log x - Real.log t) :=
          mul_le_mul_of_nonneg_left ha1 (le_of_lt hx0)
        have ht2log_nn : 0 ≤ t ^ 2 * Real.log x :=
          mul_nonneg (pow_nonneg htpos.le 2) hlogxpos_pt.le
        have hm1 := mul_le_mul_of_nonneg_right hstep1 ht2log_nn
        have ha_logx : (Real.log x - Real.log t) * Real.log x ≤
            2 * (Real.log x - Real.log t) ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hlogx_le_2a ha_nn
          have h2 : (Real.log x - Real.log t) * (2 * (Real.log x - Real.log t)) =
              2 * (Real.log x - Real.log t) ^ 2 := by ring
          linarith [h, h2]
        have hm2 : x * (Real.log x - Real.log t) * (t ^ 2 * Real.log x) ≤
            2 * x * (t * (Real.log x - Real.log t)) ^ 2 := by
          have hxt : 0 < x * t ^ 2 := mul_pos hx0 (pow_pos htpos 2)
          have h := mul_le_mul_of_nonneg_left ha_logx (le_of_lt hxt)
          have hL : x * (Real.log x - Real.log t) * (t ^ 2 * Real.log x) =
              (x * t ^ 2) * ((Real.log x - Real.log t) * Real.log x) := by ring
          have hR : 2 * x * (t * (Real.log x - Real.log t)) ^ 2 =
              (x * t ^ 2) * (2 * (Real.log x - Real.log t) ^ 2) := by ring
          linarith [h, hL, hR]
        exact le_trans hm1 hm2
      calc |deriv f t| * |E t|
          ≤ (2 * x / (t ^ 2 * Real.log x)) * (K * t / (Real.log t) ^ 2) := by
            exact mul_le_mul hft hEt (abs_nonneg _) (by positivity)
        _ = 2 * K * x / (t * Real.log x * (Real.log t) ^ 2) := by
            field_simp [show t ≠ 0 by linarith,
              show Real.log x ≠ 0 by linarith,
              show Real.log t ≠ 0 by linarith]
            try ring
        _ ≤ C0 / t := by
            have hlogx_ge : Real.log a ≤ Real.log x := by
              have h := Real.log_le_log (by linarith : 0 < a) (le_trans hab hbsqrt)
              rw [Real.log_sqrt hx0.le] at h
              linarith
            have hsq : (Real.log a) ^ 2 ≤ (Real.log t) ^ 2 :=
              pow_le_pow_left₀ (by linarith) hlogta 2
            have hprodden : (Real.log a) ^ 3 ≤ Real.log x * (Real.log t) ^ 2 := by
              have h1 : (Real.log a) ^ 2 ≤ (Real.log t) ^ 2 := hsq
              have h2 : Real.log a ≤ Real.log x := hlogx_ge
              nlinarith [h1, h2, hloga_ge]
            have hlogapos' : 0 < Real.log a := by linarith [hloga_ge]
            have hlogtpos' : 0 < Real.log t := by linarith [hlogta, hloga_ge]
            have hlogxpos' : 0 < Real.log x := Real.log_pos hx1
            have hdenpos : 0 < (Real.log a) ^ 3 := pow_pos hlogapos' 3
            have hden2 : 0 < Real.log x * (Real.log t) ^ 2 :=
              mul_pos hlogxpos' (pow_pos hlogtpos' 2)
            have hle : 2 * K * x / (t * Real.log x * (Real.log t) ^ 2)
                ≤ 2 * K * x / (t * (Real.log a) ^ 3) := by
              apply div_le_div_of_nonneg_left (by positivity)
              · positivity
              · nlinarith [hprodden, htpos]
            have hC0eq : C0 / t = 2 * K * x / (t * (Real.log a) ^ 3) := by
              dsimp [C0]
              field_simp [show t ≠ 0 by linarith,
                show Real.log a ≠ 0 by linarith]
              try ring
            rw [hC0eq]
            exact hle
    have hint_abs : |∫ t in a..b, deriv f t * E t| ≤ ∫ t in a..b, C0 / t := by
      have h1 : |∫ t in a..b, deriv f t * E t|
          ≤ ∫ t in a..b, |deriv f t * E t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      have h2 := intervalIntegral.integral_mono_on hab habsint hboundint hpoint
      exact h1.trans h2
    have hint_val : ∫ t in a..b, C0 / t = C0 * (Real.log b - Real.log a) := by
      have hfun : (fun t : ℝ => C0 / t) = fun t : ℝ => C0 * (1 / t) := by
        funext t
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      rw [integral_one_div_of_pos (by linarith : 0 < a) (by linarith : 0 < b)]
      rw [Real.log_div (by linarith : b ≠ 0) (by linarith : a ≠ 0)]
    have hint_bound : |∫ t in a..b, deriv f t * E t|
        ≤ 3 * K * x / (Real.log a) ^ 2 := by
      have hlogb : Real.log b ≤ Real.log x / 2 := by
        have h := Real.log_le_log (by linarith : 0 < b) hbsqrt
        rwa [Real.log_sqrt hx0.le] at h
      have hLle3 : Real.log x ≤ 3 * Real.log a := by linarith
      have hdiff : Real.log b - Real.log a ≤ Real.log a / 2 := by linarith
      have hdv : C0 * (Real.log b - Real.log a) ≤ C0 * (Real.log a / 2) := by
        apply mul_le_mul_of_nonneg_left hdiff
        dsimp [C0]
        positivity
      have hcalc : C0 * (Real.log a / 2) = K * x / (Real.log a) ^ 2 := by
        dsimp [C0]
        field_simp [show Real.log a ≠ 0 by linarith]
        try ring
      have hcalc2 : K * x / (Real.log a) ^ 2 ≤ 3 * K * x / (Real.log a) ^ 2 := by
        apply div_le_div_of_nonneg_right (by nlinarith [hK0, hx0])
        positivity
      calc |∫ t in a..b, deriv f t * E t|
          ≤ ∫ t in a..b, C0 / t := hint_abs
        _ = C0 * (Real.log b - Real.log a) := hint_val
        _ ≤ C0 * (Real.log a / 2) := hdv
        _ = K * x / (Real.log a) ^ 2 := hcalc
        _ ≤ 3 * K * x / (Real.log a) ^ 2 := hcalc2
    have hmain : |(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
        f (k : ℝ) * LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ t in a..b, f t / Real.log t| ≤ 8 * K * x / (Real.log a) ^ 2 := by
      rw [hAbelE]
      calc |f b * E b - f a * E a - ∫ t in a..b, deriv f t * E t|
          ≤ |f b * E b - f a * E a| + |∫ t in a..b, deriv f t * E t| :=
            abs_sub _ _
        _ ≤ 4 * K * x / (Real.log a) ^ 2 + 3 * K * x / (Real.log a) ^ 2 :=
            add_le_add hboundary hint_bound
        _ = 7 * K * x / (Real.log a) ^ 2 := by ring
        _ ≤ 8 * K * x / (Real.log a) ^ 2 := by
            have hKx : 0 ≤ 7 * K * x := by positivity
            have hden : 0 < (Real.log a) ^ 2 := by positivity
            rw [div_le_div_iff₀ hden hden]
            nlinarith [hKx]
    have hmain' : |(∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
          (x / ((p : ℝ) * (Real.log x - Real.log p))) *
            LeanLab.BHP1997.Decomp132.primeWeight p) -
        ∫ t in a..b, x / (t * (Real.log x - Real.log t) * Real.log t)|
        ≤ C * x / (Real.log a) ^ 2 := by
      have hleft : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
          f (k : ℝ) * LeanLab.BHP1997.Decomp132.primeWeight k) =
          ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊,
            (x / ((p : ℝ) * (Real.log x - Real.log p))) *
              LeanLab.BHP1997.Decomp132.primeWeight p := by
        apply Finset.sum_congr rfl
        intro p hp
        rfl
      have hright : (∫ t in a..b, f t / Real.log t) =
          ∫ t in a..b, x / (t * (Real.log x - Real.log t) * Real.log t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hab] at ht
        have htpos : 0 < t := by linarith [ht.1, ha2]
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha2])
        have hDne : Real.log x - Real.log t ≠ 0 := by
          have hpos := hDpos_of t ht
          linarith
        dsimp [f]
        field_simp [htpos.ne', hlogt.ne', hDne]
        try ring
      rw [hleft, hright] at hmain
      dsimp [C]
      exact hmain
    exact hmain'

private lemma continuousOn_deriv_buchstab_gt_two_k7q2 :
    ContinuousOn (deriv Buchstab578.buchstab) (Set.Ioi (2 : ℝ)) := by
  have hcont : ContinuousOn (fun r : ℝ => (Buchstab578.buchstab (r - 1) -
      Buchstab578.buchstab r) / r) (Set.Ioi (2 : ℝ)) := by
    refine ContinuousOn.div ?_ continuousOn_id ?_
    · have h1 : ContinuousOn (fun r : ℝ => Buchstab578.buchstab (r - 1))
          (Set.Ioi (2 : ℝ)) :=
        Buchstab578.buchstab_continuous.comp_continuousOn' (continuousOn_id.sub continuousOn_const)
      have h2 : ContinuousOn (fun r : ℝ => Buchstab578.buchstab r)
          (Set.Ioi (2 : ℝ)) :=
        Buchstab578.buchstab_continuous.comp_continuousOn' continuousOn_id
      exact h1.sub h2
    · intro r hr
      have hr2 : (2 : ℝ) < r := hr
      linarith
  exact hcont.congr (fun r hr => (Buchstab578.buchstab_derivative r hr).deriv)

private lemma integral_comp_omega_arg_k7q2 {x y b : ℝ} (hx : 1 < x) (hy : 1 < y)
    (hyb : y ≤ b) (hb : 3 * Real.log b < Real.log x)
    {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (Real.log x / Real.log b - 1)
      (Real.log x / Real.log y - 1))) :
    ∫ t in y..b, g (Real.log x / Real.log t - 1) / (t * (Real.log t)^2)
      = (1 / Real.log x) * ∫ r in (Real.log x / Real.log b - 1)..(Real.log x / Real.log y - 1), g r := by
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hlogb : 0 < Real.log b := Real.log_pos (lt_of_lt_of_le hy hyb)
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hle_yb : y ≤ b := hyb
  have hderiv : ∀ t ∈ Set.uIcc y b,
      HasDerivAt (fun t : ℝ => Real.log x / Real.log t - 1)
        (-(Real.log x) / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hyb] at ht
    have ht1 : 1 < t := lt_of_lt_of_le hy ht.1
    have harg := hasDerivAt_const_div_log_k7q2 (Real.log x) t ht1
    have hsub := harg.sub_const 1
    convert hsub using 1
  have hcont : ContinuousOn (fun t : ℝ => -(Real.log x) / (t * (Real.log t) ^ 2))
      (Set.uIcc y b) := by
    rw [Set.uIcc_of_le hyb]
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.mul continuousOn_id ?_
      · apply ContinuousOn.pow
        apply ContinuousOn.log continuousOn_id
        intro t ht
        show t ≠ 0
        linarith [ht.1, hy]
    · intro t ht
      have hlogt : Real.log t ≠ 0 :=
        (Real.log_pos (by linarith [ht.1, hy] : 1 < t)).ne'
      exact mul_ne_zero (by linarith [ht.1, hy]) (pow_ne_zero 2 hlogt)
  have hsub : (fun t : ℝ => Real.log x / Real.log t - 1) '' Set.uIcc y b ⊆
      Set.Icc (Real.log x / Real.log b - 1) (Real.log x / Real.log y - 1) := by
    rintro u ⟨t, ht, rfl⟩
    rw [Set.uIcc_of_le hyb] at ht
    have htpos : 0 < t := by linarith [ht.1, hy]
    constructor
    · have htb : Real.log t ≤ Real.log b :=
        Real.log_le_log htpos ht.2
      have h1 : Real.log x / Real.log b ≤ Real.log x / Real.log t :=
        div_le_div_of_nonneg_left (le_of_lt hlogx)
          (Real.log_pos (by linarith [ht.1, hy])) htb
      linarith
    · have hty : Real.log y ≤ Real.log t :=
        Real.log_le_log (by linarith) ht.1
      have h1 : Real.log x / Real.log t ≤ Real.log x / Real.log y :=
        div_le_div_of_nonneg_left (le_of_lt hlogx)
          (Real.log_pos (by linarith [ht.1, hy])) hty
      linarith
  have hcomp := intervalIntegral.integral_comp_mul_deriv'
    (a := y) (b := b)
    (f := fun t : ℝ => Real.log x / Real.log t - 1)
    (f' := fun t : ℝ => -(Real.log x) / (t * (Real.log t) ^ 2))
    (g := g) hderiv hcont (hg.mono hsub)
  have hcomp' : ∫ t in y..b, g (Real.log x / Real.log t - 1) *
        (-(Real.log x) / (t * (Real.log t) ^ 2)) =
      ∫ r in (Real.log x / Real.log y - 1)..(Real.log x / Real.log b - 1), g r := by
    simpa [Function.comp_def] using hcomp
  have hscaled : (∫ t in y..b, g (Real.log x / Real.log t - 1) / (t * (Real.log t)^2))
      = -(1 / Real.log x) * (∫ t in y..b,
        g (Real.log x / Real.log t - 1) *
          (-(Real.log x) / (t * (Real.log t)^2))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hyb] at ht
    have hlogt : Real.log t ≠ 0 :=
      (Real.log_pos (by linarith [ht.1, hy] : 1 < t)).ne'
    have ht0 : t ≠ 0 := by linarith [ht.1, hy]
    have hLxpos : 0 < Real.log x := hlogx
    field_simp [hlogt, ht0, hLxpos.ne']
    try ring
  rw [hscaled, hcomp']
  rw [intervalIntegral.integral_symm]
  field_simp [hlogx.ne']
  try ring

private lemma hasDerivAt_inv_log_pow_k7q2 {t : ℝ} (ht : 1 < t) (n : ℕ) :
    HasDerivAt (fun s : ℝ => ((Real.log s) ^ n)⁻¹)
      (-(n : ℝ) / (t * (Real.log t) ^ (n + 1))) t := by
  have hlogt : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  have ht0 : t ≠ 0 := by linarith
  cases n with
  | zero =>
      simpa using hasDerivAt_const t (1 : ℝ)
  | succ n =>
      have hlog : HasDerivAt (fun s : ℝ => Real.log s) t⁻¹ t := hasDerivAt_log ht0
      have hpow := hlog.pow (n + 1)
      have hne : (Real.log t) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hlogt
      have hinv := hpow.inv hne
      convert hinv using 1
      have hsub1 : n + 1 - 1 = n := by omega
      rw [hsub1]
      have hpow2 : ((fun s : ℝ => Real.log s) ^ (n + 1)) t ^ 2 =
          (Real.log t) ^ (n + 1 + (n + 1)) := by
        simp only [Pi.pow_apply]
        rw [pow_two, ← pow_add]
      have hsplit : (Real.log t) ^ (n + 1 + (n + 1)) =
          (Real.log t) ^ n * (Real.log t) ^ (n + 2) := by
        rw [show n + 1 + (n + 1) = n + (n + 2) by omega, pow_add]
      rw [hpow2, hsplit]
      field_simp [pow_ne_zero n hlogt, hlogt, ht0]
      try ring

private lemma integral_inv_log_pow_k7q2 {a b : ℝ} (ha : 1 < a) (hab : a ≤ b)
    (n : ℕ) (hn : 1 ≤ n) :
    ∫ t in a..b, (1 : ℝ) / (t * (Real.log t) ^ (n + 1))
      = (1 / (n : ℝ)) * (((Real.log a) ^ n)⁻¹ - ((Real.log b) ^ n)⁻¹) := by
  have hne_n : (n : ℝ) ≠ 0 := by
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact hpos.ne'
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => (-(1 / (n : ℝ))) * ((Real.log s) ^ n)⁻¹)
        ((1 : ℝ) / (t * (Real.log t) ^ (n + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht1 : 1 < t := lt_of_lt_of_le ha ht.1
    have h := (hasDerivAt_inv_log_pow_k7q2 ht1 n).const_mul (-(1 / (n : ℝ)))
    convert h using 1
    field_simp [hne_n]
    try ring
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * (Real.log t) ^ (n + 1)))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · apply ContinuousOn.mul continuousOn_id ?_
      apply ContinuousOn.pow
      apply ContinuousOn.log continuousOn_id
      intro t ht
      show t ≠ 0
      linarith [ht.1, ha]
    · intro t ht
      have hlogt : Real.log t ≠ 0 :=
        (Real.log_pos (by linarith [ht.1, ha] : 1 < t)).ne'
      exact mul_ne_zero (by linarith [ht.1, ha]) (pow_ne_zero (n + 1) hlogt)
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b)
    (f := fun s : ℝ => (-(1 / (n : ℝ))) * ((Real.log s) ^ n)⁻¹)
    (f' := fun t : ℝ => (1 : ℝ) / (t * (Real.log t) ^ (n + 1)))
    hderiv hint
  have hval : (-(1 / (n : ℝ))) * ((Real.log b) ^ n)⁻¹ -
      (-(1 / (n : ℝ))) * ((Real.log a) ^ n)⁻¹ =
      (1 / (n : ℝ)) * (((Real.log a) ^ n)⁻¹ - ((Real.log b) ^ n)⁻¹) := by ring
  rw [hval] at hfund
  exact hfund


private lemma sum_filter_prime_mul_q5t3 (s : Finset ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ s, g k * LeanLab.BHP1997.Decomp132.primeWeight k) =
      ∑ p ∈ s.filter Nat.Prime, g p := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hp : k.Prime
  · simp [LeanLab.BHP1997.Decomp132.primeWeight, hp]
  · simp [LeanLab.BHP1997.Decomp132.primeWeight, hp]

private lemma hasDerivAt_inv_mul_log_sq_q5t3 {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => (1 : ℝ) / (s * (Real.log s) ^ 2))
      (-(Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) t := by
  have ht1 : 1 < t := by linarith
  have ht0 : t ≠ 0 := by linarith
  have hlogpos : 0 < Real.log t := Real.log_pos ht1
  have hlogne : Real.log t ≠ 0 := hlogpos.ne'
  have hlog := hasDerivAt_log (x := t) ht0
  have hden : HasDerivAt (fun s : ℝ => s * (Real.log s) ^ 2)
      (Real.log t ^ 2 + 2 * Real.log t) t := by
    have h := (hasDerivAt_id t).mul (hlog.pow 2)
    convert h using 1
    · funext s
      simp
    · simp only [id_eq, Pi.pow_apply]
      field_simp [ht0]
      try ring
  have hne : t * (Real.log t) ^ 2 ≠ 0 := by positivity
  have hd := (hasDerivAt_const (x := t) (c := (1 : ℝ))).div hden hne
  convert hd using 1
  · field_simp [hlogne, ht0]
    try ring

set_option maxHeartbeats 1600000 in
private lemma prime_tail_bound_q5t3 :
    ∃ Y : ℝ, 2 ≤ Y ∧ ∀ y Z : ℝ, Y ≤ y → y ≤ Z →
      (∑ p ∈ (Finset.Ioc 0 ⌊Z⌋₊).filter
          (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ)),
        (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2)) ≤
        3 / (4 * (Real.log y) ^ 2) := by
  obtain ⟨K, T1, hKpos, hT12, hK⟩ := pnt_li_bound_k7q2
  have hK0 : 0 ≤ K := le_of_lt hKpos
  let Y : ℝ := max (max T1 1024) (Real.exp (max (256 * K) 256))
  refine ⟨Y, ?_, ?_⟩
  · have hY1024 : (1024 : ℝ) ≤ Y :=
      le_trans (le_max_right T1 1024) (le_max_left _ _)
    linarith
  · intro y Z hy hZ
    have hY1024 : (1024 : ℝ) ≤ Y :=
      le_trans (le_max_right T1 1024) (le_max_left _ _)
    have hy1024 : (1024 : ℝ) ≤ y := le_trans hY1024 hy
    have hyT1 : T1 ≤ y :=
      le_trans (le_trans (le_max_left T1 1024) (le_max_left _ _)) hy
    have hyExp : Real.exp (max (256 * K) 256) ≤ y :=
      le_trans (le_max_right (max T1 1024) _) hy
    have hlogge : max (256 * K) 256 ≤ Real.log y := by
      have h := Real.log_le_log (Real.exp_pos (max (256 * K) 256)) hyExp
      rwa [Real.log_exp] at h
    have hlogy256 : (256 : ℝ) ≤ Real.log y := le_trans (le_max_right _ _) hlogge
    have hlogyK : 256 * K ≤ Real.log y := le_trans (le_max_left _ _) hlogge
    have hypos : 0 < y := by linarith
    have hy2 : 2 ≤ y := by linarith
    have hlogypos : 0 < Real.log y := by linarith
    have hy_gt1 : 1 < y := by linarith
    let f : ℝ → ℝ := fun t => (1 : ℝ) / (t * (Real.log t) ^ 2)
    have hYlog_one : ∀ t : ℝ, 1024 ≤ t → 1 ≤ Real.log t := by
      intro t ht
      have hexp : Real.exp 1 ≤ 1024 := le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))
      have hle : Real.exp 1 ≤ t := le_trans hexp ht
      have h := Real.log_le_log (Real.exp_pos 1) hle
      rwa [Real.log_exp] at h
    have hderiv : ∀ t ∈ Set.Icc y Z,
        HasDerivAt f (-(Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) t := by
      intro t ht
      exact hasDerivAt_inv_mul_log_sq_q5t3 (by linarith [ht.1, hy1024])
    have hcont_formula : ContinuousOn (fun t : ℝ =>
        -(Real.log t + 2) / (t ^ 2 * (Real.log t) ^ 3)) (Set.Icc y Z) := by
      refine ContinuousOn.div ?_ ?_ ?_
      · have hmul : ContinuousOn (fun t : ℝ => (-1) * (Real.log t + 2))
            (Set.Icc y Z) := by
          refine continuousOn_const.mul ?_
          refine (ContinuousOn.log continuousOn_id ?_).add continuousOn_const
          intro t ht
          show t ≠ 0
          linarith [ht.1, hy1024]
        simpa [neg_mul] using hmul
      · refine ContinuousOn.mul (continuousOn_id.pow 2) ?_
        refine (ContinuousOn.log continuousOn_id ?_).pow 3
        intro t ht
        show t ≠ 0
        linarith [ht.1, hy1024]
      · intro t ht
        have htpos : 0 < t := by linarith [ht.1, hy1024]
        have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1, hy1024] : 1 < t)
        positivity
    have hcont_deriv : ContinuousOn (deriv f) (Set.Icc y Z) :=
      hcont_formula.congr (fun t ht => (hderiv t ht).deriv)
    have hfi : MeasureTheory.IntegrableOn (deriv f) (Set.Icc y Z) MeasureTheory.volume :=
      hcont_deriv.integrableOn_Icc
    have hCder : ∀ t ∈ Set.Icc y Z, |deriv f t| ≤ 1 := by
      intro t ht
      rw [(hderiv t ht).deriv]
      have ht1024 : (1024 : ℝ) ≤ t := by linarith [ht.1, hy1024]
      have htpos : 0 < t := by linarith
      have hl1 : 1 ≤ Real.log t := hYlog_one t ht1024
      have hlogpos : 0 < Real.log t := by linarith
      have hdenpos : 0 < t ^ 2 * (Real.log t) ^ 3 := by positivity
      rw [abs_div, abs_neg, abs_of_pos hdenpos, abs_of_nonneg (by linarith : 0 ≤ Real.log t + 2)]
      rw [div_le_one hdenpos]
      have hnum : Real.log t + 2 ≤ 3 * Real.log t := by linarith
      have ht2ge : (3 : ℝ) ≤ t ^ 2 * (Real.log t) ^ 2 := by
        have ht2 : (3 : ℝ) ≤ t ^ 2 := by nlinarith
        have hl2 : (1 : ℝ) ≤ (Real.log t) ^ 2 := by nlinarith
        nlinarith
      have hprod : 3 * Real.log t ≤ t ^ 2 * (Real.log t) ^ 3 := by
        have hcast : t ^ 2 * (Real.log t) ^ 3 = (t ^ 2 * (Real.log t) ^ 2) * Real.log t := by ring
        rw [hcast]
        nlinarith only [ht2ge, hl1]
      linarith
    have hP := intervalIntegrable_mul_primePrefix_k7q2 hy2 hZ hcont_deriv hCder
    have hL := intervalIntegrable_mul_logIntegral_k7q2 hy2 hZ hcont_deriv hCder
    have hAbel := abel_prime_li_k7q2 hy2 hZ (f := f)
      (fun t ht => (hderiv t ht).differentiableAt) hfi hP hL
    let E : ℝ → ℝ := fun t => (∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
        LeanLab.BHP1997.Decomp132.primeWeight k) -
      ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s
    have hEbound : ∀ t : ℝ, T1 ≤ t → |E t| ≤ K * t / (Real.log t) ^ 2 := by
      intro t htT
      dsimp [E]
      rw [primeWeight_sum_Icc_eq_Ioc_k7q2]
      exact hK t htT
    have hsingle : ∀ t : ℝ, y ≤ t → |f t * E t| ≤ K / (Real.log y) ^ 4 := by
      intro t hyt
      have ht1024 : (1024 : ℝ) ≤ t := by linarith
      have htT1 : T1 ≤ t := le_trans hyT1 hyt
      have htpos : 0 < t := by linarith
      have hlogtpos : 0 < Real.log t := Real.log_pos (by linarith : 1 < t)
      have hlogty : Real.log y ≤ Real.log t := Real.log_le_log hypos hyt
      have hE := hEbound t htT1
      have hfpos : 0 < f t := by dsimp [f]; positivity
      have hft : f t = 1 / (t * (Real.log t) ^ 2) := rfl
      calc |f t * E t|
          = |f t| * |E t| := abs_mul _ _
        _ = f t * |E t| := by rw [abs_of_pos hfpos]
        _ ≤ (1 / (t * (Real.log t) ^ 2)) * (K * t / (Real.log t) ^ 2) := by
            rw [hft]
            exact mul_le_mul_of_nonneg_left hE (by positivity)
        _ = K / (Real.log t) ^ 4 := by
            field_simp [show t ≠ 0 by linarith, hlogtpos.ne']
            try ring
        _ ≤ K / (Real.log y) ^ 4 := by
            apply div_le_div_of_nonneg_left hK0 (by positivity)
            apply pow_le_pow_left₀ (le_of_lt hlogypos) hlogty 4
    have hmain_eq : ∫ t in y..Z, f t / Real.log t =
        ∫ t in y..Z, (1 : ℝ) / (t * (Real.log t) ^ 3) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hZ] at ht
      have htpos : 0 < t := by linarith [ht.1, hy1024]
      have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1, hy1024] : 1 < t)
      dsimp [f]
      field_simp [show t ≠ 0 by linarith, hlogpos.ne']
      try ring
    have hmain_nonneg : 0 ≤ ∫ t in y..Z, f t / Real.log t := by
      apply intervalIntegral.integral_nonneg hZ
      intro t ht
      have htpos : 0 < t := by linarith [ht.1, hy1024]
      have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1, hy1024] : 1 < t)
      dsimp [f]
      positivity
    have hmain_le : ∫ t in y..Z, f t / Real.log t ≤
        (1 / 2) * (1 / (Real.log y) ^ 2) := by
      rw [hmain_eq, integral_inv_log_pow_k7q2 hy_gt1 hZ 2 (by norm_num)]
      have hlogZinv : 0 ≤ ((Real.log Z) ^ 2)⁻¹ := by positivity
      have hdiff : ((Real.log y) ^ 2)⁻¹ - ((Real.log Z) ^ 2)⁻¹ ≤
          ((Real.log y) ^ 2)⁻¹ := by linarith
      calc (1 / 2 : ℝ) * (((Real.log y) ^ 2)⁻¹ - ((Real.log Z) ^ 2)⁻¹)
          ≤ (1 / 2) * ((Real.log y) ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hdiff (by norm_num)
        _ = (1 / 2) * (1 / (Real.log y) ^ 2) := by
            congr 1
            field_simp [hlogypos.ne']
            try ring
    have herr_point : ∀ t ∈ Set.Icc y Z,
        |deriv f t * E t| ≤ 3 * K / (t * (Real.log t) ^ 4) := by
      intro t ht
      have ht1024 : (1024 : ℝ) ≤ t := by linarith [ht.1, hy1024]
      have htpos : 0 < t := by linarith
      have hlogpos : 0 < Real.log t := Real.log_pos (by linarith : 1 < t)
      have hl1 : 1 ≤ Real.log t := hYlog_one t ht1024
      have hEt := hEbound t (le_trans hyT1 ht.1)
      rw [abs_mul]
      have hder : |deriv f t| ≤ 3 / (t ^ 2 * (Real.log t) ^ 2) := by
        rw [(hderiv t ht).deriv]
        have hdenpos : 0 < t ^ 2 * (Real.log t) ^ 3 := by positivity
        rw [abs_div, abs_neg, abs_of_pos hdenpos,
          abs_of_nonneg (by linarith : 0 ≤ Real.log t + 2)]
        have hnum : Real.log t + 2 ≤ 3 * Real.log t := by linarith
        have hden2 : 0 < t ^ 2 * (Real.log t) ^ 2 := by positivity
        rw [div_le_div_iff₀ hdenpos hden2]
        have hmul := mul_le_mul_of_nonneg_right hnum (le_of_lt hden2)
        nlinarith only [hmul]
      calc |deriv f t| * |E t|
          ≤ (3 / (t ^ 2 * (Real.log t) ^ 2)) * (K * t / (Real.log t) ^ 2) := by
            exact mul_le_mul hder hEt (abs_nonneg _) (by positivity)
        _ = 3 * K / (t * (Real.log t) ^ 4) := by
            field_simp [show t ≠ 0 by linarith, hlogpos.ne']
            try ring
    have hEint : IntervalIntegrable (fun t : ℝ => deriv f t * E t)
        MeasureTheory.volume y Z := by
      have hsub := hP.sub hL
      have hEq : Set.EqOn (fun t : ℝ => deriv f t * E t)
          (fun t : ℝ => deriv f t *
              (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
            deriv f t * (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s))
          (Set.uIoc y Z) := by
        intro t ht
        dsimp [E]
        try ring
      exact (intervalIntegrable_congr hEq).mpr hsub
    have habsint : IntervalIntegrable (fun t : ℝ => |deriv f t * E t|)
        MeasureTheory.volume y Z := hEint.abs
    let C0 : ℝ := 3 * K
    have hboundint : IntervalIntegrable (fun t : ℝ => C0 / (t * (Real.log t) ^ 4))
        MeasureTheory.volume y Z := by
      apply ContinuousOn.intervalIntegrable_of_Icc hZ
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.mul continuousOn_id ?_
        refine (ContinuousOn.log continuousOn_id ?_).pow 4
        intro t ht
        show t ≠ 0
        linarith [ht.1, hy1024]
      · intro t ht
        have htpos : 0 < t := by linarith [ht.1, hy1024]
        have hlogpos : 0 < Real.log t := Real.log_pos (by linarith [ht.1, hy1024] : 1 < t)
        positivity
    have hint_abs : |∫ t in y..Z, deriv f t * E t| ≤
        ∫ t in y..Z, C0 / (t * (Real.log t) ^ 4) := by
      have h1 : |∫ t in y..Z, deriv f t * E t| ≤
          ∫ t in y..Z, |deriv f t * E t| :=
        intervalIntegral.abs_integral_le_integral_abs hZ
      have h2 := intervalIntegral.integral_mono_on hZ habsint hboundint
        (fun t ht => by
          dsimp [C0]
          exact herr_point t ht)
      exact h1.trans h2
    have hint_val : ∫ t in y..Z, C0 / (t * (Real.log t) ^ 4) =
        C0 * ((1 / 3 : ℝ) * (((Real.log y) ^ 3)⁻¹ - ((Real.log Z) ^ 3)⁻¹)) := by
      have hfun : (fun t : ℝ => C0 / (t * (Real.log t) ^ 4)) =
          fun t : ℝ => C0 * (1 / (t * (Real.log t) ^ 4)) := by
        funext t
        try ring
      rw [hfun, intervalIntegral.integral_const_mul]
      have h := integral_inv_log_pow_k7q2 (a := y) (b := Z) hy_gt1 hZ 3 (by norm_num)
      exact congrArg (fun z => C0 * z) h
    have hint_le : |∫ t in y..Z, deriv f t * E t| ≤ K * (1 / (Real.log y) ^ 3) := by
      refine hint_abs.trans ?_
      rw [hint_val]
      dsimp [C0]
      have hlogZinv : 0 ≤ ((Real.log Z) ^ 3)⁻¹ := by
        apply inv_nonneg.mpr
        apply pow_nonneg
        exact Real.log_nonneg (by linarith)
      have hdiff : ((Real.log y) ^ 3)⁻¹ - ((Real.log Z) ^ 3)⁻¹ ≤
          ((Real.log y) ^ 3)⁻¹ := by linarith
      have h3K : 0 ≤ 3 * K := by linarith
      have hstep : 3 * K * ((1 / 3 : ℝ) * (((Real.log y) ^ 3)⁻¹ - ((Real.log Z) ^ 3)⁻¹))
          ≤ 3 * K * ((1 / 3 : ℝ) * ((Real.log y) ^ 3)⁻¹) := by
        apply mul_le_mul_of_nonneg_left _ h3K
        exact mul_le_mul_of_nonneg_left hdiff (by norm_num)
      calc 3 * K * ((1 / 3 : ℝ) * (((Real.log y) ^ 3)⁻¹ - ((Real.log Z) ^ 3)⁻¹))
          ≤ 3 * K * ((1 / 3 : ℝ) * ((Real.log y) ^ 3)⁻¹) := hstep
        _ = K * ((Real.log y) ^ 3)⁻¹ := by ring
        _ = K * (1 / (Real.log y) ^ 3) := by
            congr 1
            field_simp [hlogypos.ne']
            try ring
    have hSabel_abs : |∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
        LeanLab.BHP1997.Decomp132.primeWeight k|
        ≤ (1 / 2) * (1 / (Real.log y) ^ 2) + 2 * (K / (Real.log y) ^ 4) +
          K * (1 / (Real.log y) ^ 3) := by
      have hS_eq : (∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
          LeanLab.BHP1997.Decomp132.primeWeight k) -
          ∫ t in y..Z, f t / Real.log t
          = f Z * E Z - f y * E y - ∫ t in y..Z, deriv f t * E t := by
        simpa [E] using hAbel
      have hS_val : (∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
          LeanLab.BHP1997.Decomp132.primeWeight k)
          = (∫ t in y..Z, f t / Real.log t) + f Z * E Z - f y * E y -
            ∫ t in y..Z, deriv f t * E t := by
        linarith
      rw [hS_val]
      have htri : |(∫ t in y..Z, f t / Real.log t) + f Z * E Z - f y * E y -
          ∫ t in y..Z, deriv f t * E t|
          ≤ |∫ t in y..Z, f t / Real.log t| + |f Z * E Z| +
            |f y * E y| + |∫ t in y..Z, deriv f t * E t| := by
        have h1 : |(∫ t in y..Z, f t / Real.log t) + f Z * E Z - f y * E y -
            ∫ t in y..Z, deriv f t * E t|
            ≤ |(∫ t in y..Z, f t / Real.log t) + f Z * E Z| +
              |f y * E y| + |∫ t in y..Z, deriv f t * E t| := by
          have hsub := abs_sub
            ((∫ t in y..Z, f t / Real.log t) + f Z * E Z - f y * E y)
            (∫ t in y..Z, deriv f t * E t)
          have hsub2 := abs_sub
            ((∫ t in y..Z, f t / Real.log t) + f Z * E Z) (f y * E y)
          have hadd := abs_add_le (∫ t in y..Z, f t / Real.log t) (f Z * E Z)
          linarith
        have h2 : |(∫ t in y..Z, f t / Real.log t) + f Z * E Z|
            ≤ |∫ t in y..Z, f t / Real.log t| + |f Z * E Z| :=
          abs_add_le _ _
        linarith
      have hmain_abs : |∫ t in y..Z, f t / Real.log t| ≤
          (1 / 2) * (1 / (Real.log y) ^ 2) := by
        rw [abs_of_nonneg hmain_nonneg]
        exact hmain_le
      have hbZ : |f Z * E Z| ≤ K / (Real.log y) ^ 4 := hsingle Z hZ
      have hby : |f y * E y| ≤ K / (Real.log y) ^ 4 := hsingle y le_rfl
      calc |(∫ t in y..Z, f t / Real.log t) + f Z * E Z - f y * E y -
            ∫ t in y..Z, deriv f t * E t|
          ≤ |∫ t in y..Z, f t / Real.log t| + |f Z * E Z| +
            |f y * E y| + |∫ t in y..Z, deriv f t * E t| := htri
        _ ≤ (1 / 2) * (1 / (Real.log y) ^ 2) + K / (Real.log y) ^ 4 +
            K / (Real.log y) ^ 4 + K * (1 / (Real.log y) ^ 3) := by
            linarith [hmain_abs, hbZ, hby, hint_le]
        _ = (1 / 2) * (1 / (Real.log y) ^ 2) + 2 * (K / (Real.log y) ^ 4) +
            K * (1 / (Real.log y) ^ 3) := by ring
    let Bset : Finset ℕ := (Finset.Ioc 0 ⌊Z⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ))
    let Aset := (Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊).filter Nat.Prime
    have hf_nonneg : ∀ k : ℕ, 0 ≤ f (k : ℝ) := by
      intro k
      dsimp [f]
      apply one_div_nonneg.mpr
      positivity
    have hB_sub : Bset ⊆ Aset ∪ {⌊y⌋₊} := by
      intro p hp
      simp only [Bset, Aset, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union,
        Finset.mem_singleton] at hp ⊢
      obtain ⟨⟨hp0, hpZ⟩, hpp, hpy⟩ := hp
      by_cases heq : p = ⌊y⌋₊
      · exact Or.inr heq
      · left
        refine ⟨⟨?_, hpZ⟩, hpp⟩
        by_contra hle
        push Not at hle
        have hle' : p ≤ ⌊y⌋₊ := hle
        have hfloor_le_y : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_of_lt hypos)
        have hcastle : (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hle'
        have hpy' : y ≤ (p : ℝ) := hpy
        have h1 : (p : ℝ) ≤ y := le_trans hcastle hfloor_le_y
        have hp_eq_y : (p : ℝ) = y := le_antisymm h1 hpy'
        have hfloor_eq_y : ((⌊y⌋₊ : ℕ) : ℝ) = y :=
          le_antisymm hfloor_le_y (le_trans hpy' hcastle)
        have hcast : (p : ℝ) = ((⌊y⌋₊ : ℕ) : ℝ) := hp_eq_y.trans hfloor_eq_y.symm
        exact heq (by exact_mod_cast hcast)
    have hSdes_le : (∑ p ∈ Bset, f (p : ℝ)) ≤
        |∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
          LeanLab.BHP1997.Decomp132.primeWeight k| +
          (1 / 128) * (1 / (Real.log y) ^ 2) := by
      have hsplit : (∑ p ∈ Bset, f (p : ℝ)) =
          (∑ p ∈ Bset, if p = ⌊y⌋₊ then f (p : ℝ) else 0) +
          (∑ p ∈ Bset, if p ≠ ⌊y⌋₊ then f (p : ℝ) else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h : p = ⌊y⌋₊ <;> simp [h]
      have hfirst : (∑ p ∈ Bset, if p = ⌊y⌋₊ then f (p : ℝ) else 0)
          ≤ f (⌊y⌋₊ : ℝ) := by
        by_cases hmem : (⌊y⌋₊) ∈ Bset
        · have hval : (∑ p ∈ Bset, if p = ⌊y⌋₊ then f (p : ℝ) else 0) =
              f (⌊y⌋₊ : ℝ) := by
            have h := Finset.sum_eq_single (s := Bset)
              (f := fun p : ℕ => if p = ⌊y⌋₊ then f (p : ℝ) else 0) (a := ⌊y⌋₊)
              (fun b hb hne => by simp [hne]) (fun hnot => absurd hmem hnot)
            simpa using h
          rw [hval]
        · have hval : (∑ p ∈ Bset, if p = ⌊y⌋₊ then f (p : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            have hne : p ≠ ⌊y⌋₊ := by
              intro h; subst p; exact hmem hp
            simp [hne]
          rw [hval]
          exact hf_nonneg _
      have hsecond : (∑ p ∈ Bset, if p ≠ ⌊y⌋₊ then f (p : ℝ) else 0)
          ≤ ∑ p ∈ Aset, f (p : ℝ) := by
        rw [← Finset.sum_filter]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [Finset.mem_filter] at hp
          obtain ⟨hpB, hpne⟩ := hp
          have hsub := hB_sub hpB
          rcases Finset.mem_union.mp hsub with hA | hsingle
          · exact hA
          · exact absurd (Finset.mem_singleton.mp hsingle) hpne
        · intro p hp hnot
          exact hf_nonneg p
      have hA_eq : (∑ p ∈ Aset, f (p : ℝ)) =
          ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
            LeanLab.BHP1997.Decomp132.primeWeight k := by
        rw [sum_filter_prime_mul_q5t3]
        try rfl
      have hA_nonneg : 0 ≤ ∑ p ∈ Aset, f (p : ℝ) := by
        apply Finset.sum_nonneg
        intro p hp
        exact hf_nonneg p
      have hA_le_abs : (∑ p ∈ Aset, f (p : ℝ)) ≤
          |∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
            LeanLab.BHP1997.Decomp132.primeWeight k| := by
        rw [hA_eq]
        exact le_abs_self _
      have hfy_floor : f (⌊y⌋₊ : ℝ) ≤ (1 / 128) * (1 / (Real.log y) ^ 2) := by
        have hlt : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
        have hkpos : 0 < ((⌊y⌋₊ : ℕ) : ℝ) := by linarith
        have hk_ge_half : y / 2 ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by linarith
        have hk_gt1 : 1 < ((⌊y⌋₊ : ℕ) : ℝ) := by linarith
        have hlogkpos : 0 < Real.log (((⌊y⌋₊ : ℕ) : ℝ)) := Real.log_pos hk_gt1
        have hlogk_ge : Real.log y / 2 ≤ Real.log (((⌊y⌋₊ : ℕ) : ℝ)) := by
          have hle : Real.log (y / 2) ≤ Real.log (((⌊y⌋₊ : ℕ) : ℝ)) :=
            Real.log_le_log (by linarith) hk_ge_half
          have hlogdiv : Real.log (y / 2) = Real.log y - Real.log 2 := by
            rw [Real.log_div (by linarith) (by norm_num)]
          have hlog2le : Real.log 2 ≤ 1 := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          linarith
        have hden_ge : (y / 2) * (Real.log y / 2) ^ 2 ≤
            ((⌊y⌋₊ : ℕ) : ℝ) * (Real.log (((⌊y⌋₊ : ℕ) : ℝ))) ^ 2 := by
          have hlogsq : (Real.log y / 2) ^ 2 ≤
              (Real.log (((⌊y⌋₊ : ℕ) : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlogk_ge 2
          have hsq_nonneg : 0 ≤ (Real.log y / 2) ^ 2 := sq_nonneg _
          exact mul_le_mul hk_ge_half hlogsq hsq_nonneg (le_of_lt hkpos)
        have hmain : f (⌊y⌋₊ : ℝ) ≤ 8 / (y * (Real.log y) ^ 2) := by
          have hposden : 0 < (y / 2) * (Real.log y / 2) ^ 2 := by
            have : 0 < y / 2 := by linarith
            have : 0 < Real.log y / 2 := by linarith
            positivity
          calc f (⌊y⌋₊ : ℝ)
              = 1 / (((⌊y⌋₊ : ℕ) : ℝ) *
                  (Real.log (((⌊y⌋₊ : ℕ) : ℝ))) ^ 2) := rfl
            _ ≤ 1 / ((y / 2) * (Real.log y / 2) ^ 2) :=
                one_div_le_one_div_of_le hposden hden_ge
            _ = 8 / (y * (Real.log y) ^ 2) := by
                field_simp [hypos.ne', hlogypos.ne']
                try ring
        have htail : 8 / (y * (Real.log y) ^ 2) ≤
            (1 / 128) * (1 / (Real.log y) ^ 2) := by
          have hLs : 0 < (Real.log y) ^ 2 := sq_pos_of_pos hlogypos
          rw [show (1 / 128) * (1 / (Real.log y) ^ 2) =
              1 / (128 * (Real.log y) ^ 2) by field_simp]
          rw [div_le_div_iff₀ (by positivity : 0 < y * (Real.log y) ^ 2)
            (by positivity : 0 < 128 * (Real.log y) ^ 2)]
          nlinarith only [hy1024, hLs]
        exact hmain.trans htail
      calc (∑ p ∈ Bset, f (p : ℝ))
          = (∑ p ∈ Bset, if p = ⌊y⌋₊ then f (p : ℝ) else 0) +
            (∑ p ∈ Bset, if p ≠ ⌊y⌋₊ then f (p : ℝ) else 0) := hsplit
        _ ≤ f (⌊y⌋₊ : ℝ) + (∑ p ∈ Aset, f (p : ℝ)) := add_le_add hfirst hsecond
        _ ≤ (1 / 128) * (1 / (Real.log y) ^ 2) +
            |∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
              LeanLab.BHP1997.Decomp132.primeWeight k| := add_le_add hfy_floor hA_le_abs
        _ ≤ |∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊Z⌋₊, f (k : ℝ) *
              LeanLab.BHP1997.Decomp132.primeWeight k| +
            (1 / 128) * (1 / (Real.log y) ^ 2) := le_of_eq (add_comm _ _)
    have hboundary_le : 2 * (K / (Real.log y) ^ 4) ≤
        (1 / 32) * (1 / (Real.log y) ^ 2) := by
      have hLpos : 0 < Real.log y := hlogypos
      have hL2pos : 0 < (Real.log y) ^ 2 := by positivity
      have hmul : (256 * K) * 256 ≤ (Real.log y) ^ 2 := by
        have h := mul_le_mul hlogyK hlogy256 (by norm_num) (le_of_lt hLpos)
        nlinarith only [h]
      have hL4pos : 0 < (Real.log y) ^ 4 := by positivity
      have hL4_ge : (65536 * K) * (Real.log y) ^ 2 ≤
          (Real.log y) ^ 4 := by
        have h1 := mul_le_mul_of_nonneg_right hmul (le_of_lt hL2pos)
        nlinarith only [h1]
      have hLHS : 2 * (K / (Real.log y) ^ 4) =
          2 * K / (Real.log y) ^ 4 := by field_simp
      have hRHS : (1 / 32) * (1 / (Real.log y) ^ 2) =
          (1 / 32) / (Real.log y) ^ 2 := by field_simp
      rw [hLHS, hRHS, div_le_div_iff₀ hL4pos hL2pos]
      nlinarith only [hL4_ge, hK0, sq_nonneg (Real.log y)]
    have hint_le' : K * (1 / (Real.log y) ^ 3) ≤
        (1 / 128) * (1 / (Real.log y) ^ 2) := by
      have hLpos : 0 < Real.log y := hlogypos
      have hL2pos : 0 < (Real.log y) ^ 2 := by positivity
      have hL3pos : 0 < (Real.log y) ^ 3 := by positivity
      have hLHS : K * (1 / (Real.log y) ^ 3) =
          K / (Real.log y) ^ 3 := by field_simp
      have hRHS : (1 / 128) * (1 / (Real.log y) ^ 2) =
          (1 / 128) / (Real.log y) ^ 2 := by field_simp
      rw [hLHS, hRHS, div_le_div_iff₀ hL3pos hL2pos]
      have hLge : K ≤ Real.log y / 128 := by
        have h128 : 128 * K ≤ Real.log y := by linarith only [hlogyK, hK0]
        linarith only [h128]
      nlinarith only [mul_le_mul_of_nonneg_right hLge (le_of_lt hL2pos)]
    have hSfinal : (∑ p ∈ Bset, f (p : ℝ)) ≤ 3 / (4 * (Real.log y) ^ 2) := by
      have hstep : (∑ p ∈ Bset, f (p : ℝ)) ≤
          (1 / 2) * (1 / (Real.log y) ^ 2) + 2 * (K / (Real.log y) ^ 4) +
            K * (1 / (Real.log y) ^ 3) + (1 / 128) * (1 / (Real.log y) ^ 2) :=
        hSdes_le.trans (by linarith only [hSabel_abs])
      have hcomb : (1 / 2) * (1 / (Real.log y) ^ 2) +
          2 * (K / (Real.log y) ^ 4) +
          K * (1 / (Real.log y) ^ 3) +
          (1 / 128) * (1 / (Real.log y) ^ 2) ≤
          3 / (4 * (Real.log y) ^ 2) := by
        have hpos : 0 ≤ 1 / (Real.log y) ^ 2 := by positivity
        have hcoef : (1 / 2 : ℝ) + 1 / 32 + 1 / 128 + 1 / 128 ≤ 3 / 4 := by norm_num
        have hmul := mul_le_mul_of_nonneg_right hcoef hpos
        have h1 := hboundary_le
        have h2 := hint_le'
        have htarget : 3 / (4 * (Real.log y) ^ 2) =
            (3 / 4) * (1 / (Real.log y) ^ 2) := by
          field_simp
          try ring
        calc (1 / 2) * (1 / (Real.log y) ^ 2) +
              2 * (K / (Real.log y) ^ 4) +
              K * (1 / (Real.log y) ^ 3) +
              (1 / 128) * (1 / (Real.log y) ^ 2)
            ≤ (1 / 2) * (1 / (Real.log y) ^ 2) +
              (1 / 32) * (1 / (Real.log y) ^ 2) +
              (1 / 128) * (1 / (Real.log y) ^ 2) +
              (1 / 128) * (1 / (Real.log y) ^ 2) := by linarith only [h1, h2]
          _ = ((1 / 2) + 1 / 32 + 1 / 128 + 1 / 128) * (1 / (Real.log y) ^ 2) := by ring
          _ ≤ (3 / 4) * (1 / (Real.log y) ^ 2) := hmul
          _ = 3 / (4 * (Real.log y) ^ 2) := htarget.symm
      linarith only [hstep, hcomb]
    exact hSfinal

private lemma prime_sum_plog_bound_q5t3 :
    ∃ T : ℝ, 2 ≤ T ∧ ∀ (Nn : ℕ) (y : ℝ), T ≤ y → y ≤ (Nn : ℝ) →
      (∑ p ∈ (Finset.Ioc 0 Nn).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ)),
          (p : ℝ) / Real.log (p : ℝ)) ≤
        4 * (Nn : ℝ) ^ 2 / (Real.log y) ^ 2 := by
  obtain ⟨Tpi, hTpi2, hTpi⟩ := prime_prefix_le_two_k7q2
  let T : ℝ := max Tpi (Real.exp 8)
  have hT2 : 2 ≤ T := le_trans hTpi2 (le_max_left _ _)
  refine ⟨T, hT2, ?_⟩
  intro Nn y hyT hyN
  have hy2 : 2 ≤ y := le_trans hT2 hyT
  have hypos : 0 < y := by linarith
  have hy1 : 1 < y := by linarith
  have hlogy : 0 < Real.log y := Real.log_pos hy1
  have hTpiY : Tpi ≤ y := (le_max_left _ _).trans hyT
  have hTpiN : Tpi ≤ (Nn : ℝ) := le_trans hTpiY hyN
  have hN1 : (1 : ℝ) < (Nn : ℝ) := by linarith
  have hlogN : 0 < Real.log (Nn : ℝ) := Real.log_pos hN1
  have hpw0 : ∀ k : ℕ, 0 ≤ LeanLab.BHP1997.Decomp132.primeWeight k := by
    intro k
    simp only [LeanLab.BHP1997.Decomp132.primeWeight]
    split_ifs <;> norm_num
  let s : Finset ℕ := (Finset.Ioc 0 Nn).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ))
  have hterm : (∑ p ∈ s, (p : ℝ) / Real.log (p : ℝ)) ≤
      ∑ p ∈ s, ((Nn : ℝ) / Real.log y) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpI, hpprime, hyp⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp0, hpN⟩ := Finset.mem_Ioc.mp hpI
    have hp2 : 2 ≤ p := hpprime.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have hplog : (p : ℝ) ≤ (Nn : ℝ) := by exact_mod_cast hpN
    have hlogpy : Real.log y ≤ Real.log (p : ℝ) := Real.log_le_log hypos hyp
    rw [div_le_div_iff₀ hlogp hlogy]
    exact mul_le_mul hplog hlogpy (le_of_lt hlogy) (le_trans (le_of_lt hppos) hplog)
  have hcard : (s.card : ℝ) ≤ 2 * (Nn : ℝ) / Real.log (Nn : ℝ) := by
    have hs_eq : (∑ m ∈ s, LeanLab.BHP1997.Decomp132.primeWeight m) = (s.card : ℝ) := by
      have hft : s.filter Nat.Prime = s :=
        Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp hp).2.1)
      rw [sum_primeWeight_eq_card_k7q2 s, hft]
    rw [← hs_eq]
    calc (∑ m ∈ s, LeanLab.BHP1997.Decomp132.primeWeight m)
        ≤ ∑ m ∈ Finset.Ioc 0 Nn, LeanLab.BHP1997.Decomp132.primeWeight m := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            exact (Finset.mem_filter.mp hm).1
          · intro m hm _
            exact hpw0 m
      _ ≤ 2 * (Nn : ℝ) / Real.log (Nn : ℝ) := by
          simpa [Nat.floor_natCast] using hTpi (Nn : ℝ) hTpiN
  calc (∑ p ∈ s, (p : ℝ) / Real.log (p : ℝ))
      ≤ ∑ p ∈ s, ((Nn : ℝ) / Real.log y) := hterm
    _ = (s.card : ℝ) * ((Nn : ℝ) / Real.log y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Nn : ℝ) / Real.log (Nn : ℝ)) * ((Nn : ℝ) / Real.log y) := by
        apply mul_le_mul_of_nonneg_right hcard
        positivity
    _ = 2 * (Nn : ℝ) ^ 2 / (Real.log (Nn : ℝ) * Real.log y) := by
        field_simp [hlogN.ne', hlogy.ne']
        try ring
    _ ≤ 2 * (Nn : ℝ) ^ 2 / (Real.log y * Real.log y) := by
        apply div_le_div_of_nonneg_left (by positivity)
        · positivity
        · have hle : Real.log y ≤ Real.log (Nn : ℝ) := Real.log_le_log hypos hyN
          have hmul := mul_le_mul_of_nonneg_right hle hlogy.le
          linarith [hmul]
    _ = 2 * (Nn : ℝ) ^ 2 / (Real.log y) ^ 2 := by ring
    _ ≤ 4 * (Nn : ℝ) ^ 2 / (Real.log y) ^ 2 := by
        apply div_le_div_of_nonneg_right
        · nlinarith only [sq_nonneg (Nn : ℝ)]
        · positivity

set_option maxHeartbeats 2000000 in
private lemma prime_sum_lower_error_q5t3 :
    ∃ C T : ℝ, 0 ≤ C ∧ 2 ≤ T ∧ ∀ x a b : ℝ, T ≤ x → T ≤ a → a ≤ b →
      Real.log b ≤ Real.log x / 3 - Real.log 2 →
      |(∑ p ∈ (Finset.Ioc 0 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ)),
            x * Buchstab578.buchstab (Real.log x / Real.log (p : ℝ) - 1) /
              ((p : ℝ) * Real.log (p : ℝ))) -
        (∫ t in a..b, x * Buchstab578.buchstab (Real.log x / Real.log t - 1) /
              (t * (Real.log t) ^ 2))|
        ≤ C * x / (Real.log a) ^ 2 := by
  obtain ⟨K, T1, hKpos, hT12, hK⟩ := pnt_li_bound_k7q2
  obtain ⟨J, hJ0, hJ⟩ := buchstab_deriv_moment_k7q2
  have hK0 : 0 ≤ K := le_of_lt hKpos
  let C : ℝ := K * (J + 3) + 4
  have hC0 : 0 ≤ C := by
    dsimp [C]
    have h := mul_nonneg hK0 (by linarith : 0 ≤ J + 3)
    linarith
  let T : ℝ := max (max T1 (Real.exp 64)) 16
  have hT2 : 2 ≤ T := le_trans (by norm_num : (2 : ℝ) ≤ 16) (le_max_right _ _)
  refine ⟨C, T, hC0, hT2, ?_⟩
  intro x a b hxT haT hab hlogb
  have hT1x : T1 ≤ x :=
    le_trans (le_trans (le_max_left T1 (Real.exp 64)) (le_max_left _ _)) hxT
  have hT1a : T1 ≤ a :=
    le_trans (le_trans (le_max_left T1 (Real.exp 64)) (le_max_left _ _)) haT
  have hExpX : Real.exp 64 ≤ x :=
    le_trans (le_trans (le_max_right T1 (Real.exp 64)) (le_max_left _ _)) hxT
  have hExpA : Real.exp 64 ≤ a :=
    le_trans (le_trans (le_max_right T1 (Real.exp 64)) (le_max_left _ _)) haT
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_max_right _ _) hxT
  have ha16 : (16 : ℝ) ≤ a := le_trans (le_max_right _ _) haT
  have hab16 : (16 : ℝ) ≤ b := le_trans ha16 hab
  have hxpos : 0 < x := by linarith
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := by linarith
  have hx64 : (64 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 64) hExpX
    rwa [Real.log_exp] at h
  have ha64 : (64 : ℝ) ≤ Real.log a := by
    have h := Real.log_le_log (Real.exp_pos 64) hExpA
    rwa [Real.log_exp] at h
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log hapos hab
  have hb64 : (64 : ℝ) ≤ Real.log b := le_trans ha64 hlogab
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogapos : 0 < Real.log a := by linarith
  have hlogbpos : 0 < Real.log b := by linarith
  have hlogxpos : 0 < Real.log x := by linarith
  have hlogb_lt : Real.log b < Real.log x := by
    linarith [hlogb, hlog2pos, hlogxpos]
  have hb_lt_x : b < x := (Real.log_lt_log_iff hbpos hxpos).mp hlogb_lt
  have ha_le_x : a ≤ x := le_trans hab (le_of_lt hb_lt_x)
  let f : ℝ → ℝ := fun t => x * Buchstab578.buchstab (Real.log x / Real.log t - 1) /
    (t * Real.log t)
  let E : ℝ → ℝ := fun t => (∑ k ∈ Finset.Icc 0 ⌊t⌋₊,
      LeanLab.BHP1997.Decomp132.primeWeight k) -
    ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s
  have hEbound : ∀ t : ℝ, T1 ≤ t → |E t| ≤ K * t / (Real.log t) ^ 2 := by
    intro t ht
    have hEq : E t = (∑ k ∈ Finset.Ioc 0 ⌊t⌋₊,
        LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s := by
      dsimp [E]
      rw [primeWeight_sum_Icc_eq_Ioc_k7q2]
    rw [hEq]
    exact hK t ht
  have hr2 : ∀ t ∈ Set.Icc a b, (2 : ℝ) < Real.log x / Real.log t - 1 := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have ht1 : 1 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hlogt_le : Real.log t ≤ Real.log b := Real.log_le_log htpos ht.2
    have hlogt_lt : Real.log t < Real.log x / 3 := by linarith [hlogt_le, hlogb, hlog2pos]
    have h3 : (3 : ℝ) < Real.log x / Real.log t := by
      rw [lt_div_iff₀ hlogt]
      linarith
    linarith
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt f (-(x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
              Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
              (Real.log x / Real.log t - 1)) * Real.log x +
            Buchstab578.buchstab (Real.log x / Real.log t - 1) *
              (Real.log t + 1) * Real.log t)) /
        (t ^ 2 * (Real.log t) ^ 3)) t := by
    intro t ht
    exact hasDerivAt_lower_kernel_k7q2 x t (by linarith) (by linarith [ht.1, ha16]) (hr2 t ht)
  have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Icc a b) := by
    apply ContinuousOn.log continuousOn_id
    intro t ht
    show t ≠ 0
    linarith [ht.1, ha16]
  have hrcont : ContinuousOn (fun t : ℝ => Real.log x / Real.log t - 1) (Set.Icc a b) := by
    refine (ContinuousOn.div continuousOn_const hlogcont ?_).sub continuousOn_const
    intro t ht
    exact (Real.log_pos (by linarith [ht.1, ha16] : 1 < t)).ne'
  have hw1 : ContinuousOn (fun t : ℝ =>
      Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1)) (Set.Icc a b) :=
    Buchstab578.buchstab_continuous.comp_continuousOn' (hrcont.sub continuousOn_const)
  have hw2 : ContinuousOn (fun t : ℝ =>
      Buchstab578.buchstab (Real.log x / Real.log t - 1)) (Set.Icc a b) :=
    Buchstab578.buchstab_continuous.comp_continuousOn' hrcont
  have hinner1 : ContinuousOn (fun t : ℝ =>
      ((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
        Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
        (Real.log x / Real.log t - 1)) * Real.log x) (Set.Icc a b) := by
    refine ContinuousOn.mul ?_ continuousOn_const
    exact (hw1.sub hw2).div hrcont (fun t ht => by linarith [hr2 t ht])
  have hinner2 : ContinuousOn (fun t : ℝ =>
      Buchstab578.buchstab (Real.log x / Real.log t - 1) *
        (Real.log t + 1) * Real.log t) (Set.Icc a b) := by
    have hc1 : ContinuousOn (fun t : ℝ => Real.log t + 1) (Set.Icc a b) :=
      hlogcont.add continuousOn_const
    exact (hw2.mul hc1).mul hlogcont
  have hnumcont : ContinuousOn (fun t : ℝ =>
      x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
              Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
              (Real.log x / Real.log t - 1)) * Real.log x +
            Buchstab578.buchstab (Real.log x / Real.log t - 1) *
              (Real.log t + 1) * Real.log t)) (Set.Icc a b) :=
    continuousOn_const.mul (hinner1.add hinner2)
  have hdencont : ContinuousOn (fun t : ℝ => t ^ 2 * (Real.log t) ^ 3) (Set.Icc a b) :=
    (continuousOn_id.pow 2).mul (hlogcont.pow 3)
  have hcont_formula : ContinuousOn (fun t : ℝ =>
      -(x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
              Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
              (Real.log x / Real.log t - 1)) * Real.log x +
            Buchstab578.buchstab (Real.log x / Real.log t - 1) *
              (Real.log t + 1) * Real.log t)) /
        (t ^ 2 * (Real.log t) ^ 3)) (Set.Icc a b) := by
    refine hnumcont.neg.div hdencont ?_
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha16] : 1 < t)
    positivity
  have hcont_deriv : ContinuousOn (deriv f) (Set.Icc a b) :=
    hcont_formula.congr (fun t ht => (hderiv t ht).deriv)
  let Cder : ℝ := x * (Real.log x + 2 * (Real.log b) ^ 2) / (a ^ 2 * (Real.log a) ^ 3)
  have hderiv_bound : ∀ t ∈ Set.Icc a b, |deriv f t| ≤ Cder := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have ht1 : 1 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hlogt_ge : Real.log a ≤ Real.log t := Real.log_le_log hapos ht.1
    have hlogt_le : Real.log t ≤ Real.log b := Real.log_le_log htpos ht.2
    have hlogt1 : (1 : ℝ) ≤ Real.log t := by linarith [ha64, hlogt_ge]
    have hrt : (2 : ℝ) < Real.log x / Real.log t - 1 := hr2 t ht
    have hω1 := buchstab_abs_le_one_k7q2 (Real.log x / Real.log t - 1 - 1) (by linarith)
    have hω2 := buchstab_abs_le_one_k7q2 (Real.log x / Real.log t - 1) (by linarith)
    have hquot : |(Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
        Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
        (Real.log x / Real.log t - 1)| ≤ 1 := by
      rw [abs_div]
      rw [abs_of_pos (show (0 : ℝ) < Real.log x / Real.log t - 1 by linarith)]
      have htri := abs_sub (Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1))
        (Buchstab578.buchstab (Real.log x / Real.log t - 1))
      rw [div_le_one (by linarith)]
      linarith
    have hA1 : |((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
        Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
        (Real.log x / Real.log t - 1)) * Real.log x| ≤ Real.log x := by
      rw [abs_mul, abs_of_pos hlogxpos]
      exact mul_le_of_le_one_left (le_of_lt hlogxpos) hquot
    have hB1 : |Buchstab578.buchstab (Real.log x / Real.log t - 1) *
        (Real.log t + 1) * Real.log t| ≤ 2 * (Real.log b) ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 1), abs_of_pos hlogt]
      have hstep1 : |Buchstab578.buchstab (Real.log x / Real.log t - 1)| * (Real.log t + 1) ≤
          1 * (Real.log t + 1) :=
        mul_le_mul_of_nonneg_right hω2 (by linarith)
      have hstep2 : |Buchstab578.buchstab (Real.log x / Real.log t - 1)| *
          (Real.log t + 1) * Real.log t ≤ 1 * (Real.log t + 1) * Real.log t :=
        mul_le_mul_of_nonneg_right hstep1 (le_of_lt hlogt)
      have hstep3 : (1 : ℝ) * (Real.log t + 1) * Real.log t ≤
          2 * (Real.log b) ^ 2 := by
        have ht1le : Real.log t + 1 ≤ Real.log b + 1 := by linarith
        have hposb : 0 ≤ Real.log b := by linarith
        have hb2 : Real.log b ≤ Real.log b := le_rfl
        have := mul_le_mul ht1le hlogt_le (le_of_lt hlogt) (by linarith : (0:ℝ) ≤ Real.log b + 1)
        have hb1 : Real.log b + 1 ≤ 2 * Real.log b := by linarith [hb64]
        have hb1pos : 0 ≤ 2 * Real.log b := by linarith
        calc (1 : ℝ) * (Real.log t + 1) * Real.log t
            = (Real.log t + 1) * Real.log t := by ring
          _ ≤ (Real.log b + 1) * Real.log b := this
          _ ≤ (2 * Real.log b) * Real.log b := by
              apply mul_le_mul_of_nonneg_right hb1 hposb
          _ = 2 * (Real.log b) ^ 2 := by ring
      linarith
    have hinner_abs : |((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
        Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
        (Real.log x / Real.log t - 1)) * Real.log x +
        Buchstab578.buchstab (Real.log x / Real.log t - 1) *
          (Real.log t + 1) * Real.log t| ≤
        Real.log x + 2 * (Real.log b) ^ 2 :=
      (abs_add_le _ _).trans (add_le_add hA1 hB1)
    have hnum_abs : |x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
        Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
        (Real.log x / Real.log t - 1)) * Real.log x +
        Buchstab578.buchstab (Real.log x / Real.log t - 1) *
          (Real.log t + 1) * Real.log t)| ≤ x * (Real.log x + 2 * (Real.log b) ^ 2) := by
      rw [abs_mul, abs_of_pos hxpos]
      exact mul_le_mul_of_nonneg_left hinner_abs (le_of_lt hxpos)
    have hdenpos : 0 < t ^ 2 * (Real.log t) ^ 3 := by positivity
    have hdenge : a ^ 2 * (Real.log a) ^ 3 ≤ t ^ 2 * (Real.log t) ^ 3 := by
      have h1 : a ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (le_of_lt hapos) ht.1 2
      have h2 : (Real.log a) ^ 3 ≤ (Real.log t) ^ 3 :=
        pow_le_pow_left₀ (le_of_lt hlogapos) hlogt_ge 3
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    have hCnum0 : 0 ≤ x * (Real.log x + 2 * (Real.log b) ^ 2) := by positivity
    rw [(hderiv t ht).deriv, abs_div, abs_neg, abs_of_pos hdenpos]
    calc |x * (((Buchstab578.buchstab (Real.log x / Real.log t - 1 - 1) -
            Buchstab578.buchstab (Real.log x / Real.log t - 1)) /
            (Real.log x / Real.log t - 1)) * Real.log x +
          Buchstab578.buchstab (Real.log x / Real.log t - 1) *
            (Real.log t + 1) * Real.log t)| / (t ^ 2 * (Real.log t) ^ 3)
        ≤ x * (Real.log x + 2 * (Real.log b) ^ 2) / (t ^ 2 * (Real.log t) ^ 3) :=
          div_le_div_of_nonneg_right hnum_abs (le_of_lt hdenpos)
      _ ≤ x * (Real.log x + 2 * (Real.log b) ^ 2) / (a ^ 2 * (Real.log a) ^ 3) :=
          div_le_div_of_nonneg_left hCnum0 (by positivity) hdenge
      _ = Cder := rfl
  have hfi : MeasureTheory.IntegrableOn (deriv f) (Set.Icc a b) MeasureTheory.volume :=
    hcont_deriv.integrableOn_Icc
  have hP : IntervalIntegrable (fun t : ℝ => deriv f t *
      (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k))
      MeasureTheory.volume a b :=
    intervalIntegrable_mul_primePrefix_k7q2 (by linarith : (2 : ℝ) ≤ a) hab hcont_deriv hderiv_bound
  have hL : IntervalIntegrable (fun t : ℝ => deriv f t *
      (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s))
      MeasureTheory.volume a b :=
    intervalIntegrable_mul_logIntegral_k7q2 (by linarith : (2 : ℝ) ≤ a) hab hcont_deriv hderiv_bound
  have hAbel := abel_prime_li_k7q2 (by linarith : (2 : ℝ) ≤ a) hab
    (f := f) (fun t ht => (hderiv t ht).differentiableAt) hfi hP hL
  have hint_eq : ∫ t in a..b, f t / Real.log t =
      ∫ t in a..b, x * Buchstab578.buchstab (Real.log x / Real.log t - 1) /
        (t * (Real.log t) ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha16] : 1 < t)
    dsimp [f]
    field_simp [htpos.ne', hlogt.ne']
    try ring
  let gB : ℕ → ℝ := fun p => x * Buchstab578.buchstab (Real.log x / Real.log (p : ℝ) - 1) /
    ((p : ℝ) * Real.log (p : ℝ))
  have hAsum_eq : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) *
      LeanLab.BHP1997.Decomp132.primeWeight k) =
      ∑ p ∈ (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, gB p := by
    rw [← sum_filter_prime_mul_q5t3 (s := Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) (g := gB)]
    try rfl
  let sA : Finset ℕ := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
  have hAsum_eq' : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) *
      LeanLab.BHP1997.Decomp132.primeWeight k) = ∑ p ∈ sA, gB p := by
    simpa [sA] using hAsum_eq
  let sB : Finset ℕ := (Finset.Ioc 0 ⌊b⌋₊).filter (fun p : ℕ => p.Prime ∧ a ≤ (p : ℝ))
  have hsA_sub : sA ⊆ sB := by
    intro p hp
    obtain ⟨hpI, hpprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hpI
    have hpp : p.Prime := hpprime
    have hp2 : 2 ≤ p := hpp.two_le
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpb⟩, hpp, ?_⟩
    have hsucc : (⌊a⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
      have h : (⌊a⌋₊ : ℕ) + 1 ≤ p := Nat.succ_le_of_lt hpa
      exact_mod_cast h
    have hlt : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
    linarith
  have hsB_sdiff : sB \ sA ⊆ ({⌊a⌋₊} : Finset ℕ) := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpB, hpnotA⟩ := hp
    obtain ⟨hpI, hpprime, hap⟩ := Finset.mem_filter.mp hpB
    obtain ⟨hp0, hpb⟩ := Finset.mem_Ioc.mp hpI
    have hpp : p.Prime := hpprime
    have hnot : ¬ ((⌊a⌋₊ : ℕ) < p ∧ p ≤ ⌊b⌋₊) := by
      intro h
      exact hpnotA (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h, hpp⟩)
    have hle_floor : p ≤ ⌊a⌋₊ := by omega
    have hpfloorR : (p : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hle_floor
    have hfloor_le : (⌊a⌋₊ : ℝ) ≤ a := Nat.floor_le (by linarith)
    have hapR : a ≤ (p : ℝ) := hap
    have hpeq : p = ⌊a⌋₊ := by
      have : (p : ℝ) = (⌊a⌋₊ : ℝ) := by linarith
      exact_mod_cast this
    simp [hpeq]
  have hdiff_abs : |(∑ p ∈ sB, gB p) - (∑ p ∈ sA, gB p)| ≤ |gB ⌊a⌋₊| := by
    have hsumdiff : (∑ p ∈ sB, gB p) - (∑ p ∈ sA, gB p) = ∑ p ∈ sB \ sA, gB p := by
      have h := Finset.sum_sdiff hsA_sub (f := gB)
      rw [← h]
      try ring
    rw [hsumdiff]
    have h1 : |∑ p ∈ sB \ sA, gB p| ≤ ∑ p ∈ sB \ sA, |gB p| :=
      Finset.abs_sum_le_sum_abs _ _
    have h2 : ∑ p ∈ sB \ sA, |gB p| ≤ ∑ p ∈ ({⌊a⌋₊} : Finset ℕ), |gB p| :=
      Finset.sum_le_sum_of_subset_of_nonneg hsB_sdiff (fun p hp hnot => abs_nonneg _)
    have h3 : ∑ p ∈ ({⌊a⌋₊} : Finset ℕ), |gB p| = |gB ⌊a⌋₊| := by simp
    linarith
  have hfloor_bound : |gB ⌊a⌋₊| ≤ 4 * x / (Real.log a) ^ 2 := by
    have hlt : a < ((⌊a⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one a
    have hfloor_ge : a / 2 ≤ ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have hfloor_pos : 0 < ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have hfloorR : ((⌊a⌋₊ : ℕ) : ℝ) ≤ a := Nat.floor_le (by linarith)
    have hlogfloor_pos : 0 < Real.log ((⌊a⌋₊ : ℕ) : ℝ) :=
      Real.log_pos (by linarith)
    have hfloor1 : (1 : ℝ) < ((⌊a⌋₊ : ℕ) : ℝ) := by linarith
    have hlogfloor_ge : Real.log a / 2 ≤ Real.log ((⌊a⌋₊ : ℕ) : ℝ) := by
      have h1 : Real.log (a / 2) ≤ Real.log ((⌊a⌋₊ : ℕ) : ℝ) :=
        Real.log_le_log (by linarith : 0 < a / 2) hfloor_ge
      rw [Real.log_div (by linarith) (by norm_num)] at h1
      have hlog2le : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith
    have harg_ge : (1 : ℝ) ≤ Real.log x / Real.log ((⌊a⌋₊ : ℕ) : ℝ) - 1 := by
      have h2le : (2 : ℝ) ≤ Real.log x / Real.log ((⌊a⌋₊ : ℕ) : ℝ) := by
        rw [le_div_iff₀ hlogfloor_pos]
        have hlogfl_le : Real.log ((⌊a⌋₊ : ℕ) : ℝ) ≤ Real.log a :=
          Real.log_le_log (by linarith) hfloorR
        have h3 : 3 * Real.log a + 3 * Real.log 2 ≤ Real.log x := by
          linarith [hlogb, hlogab, hlog2pos]
        linarith [hlogfl_le, hlogapos, hlog2pos]
      linarith
    have hω := buchstab_abs_le_one_k7q2 (Real.log x / Real.log ((⌊a⌋₊ : ℕ) : ℝ) - 1)
      harg_ge
    dsimp [gB]
    have hnum_abs : |x * Buchstab578.buchstab
        (Real.log x / Real.log ((⌊a⌋₊ : ℕ) : ℝ) - 1)| ≤ x := by
      rw [abs_mul, abs_of_pos hxpos]
      exact mul_le_of_le_one_right (le_of_lt hxpos) hω
    have hden_pos : 0 < ((⌊a⌋₊ : ℕ) : ℝ) *
        Real.log ((⌊a⌋₊ : ℕ) : ℝ) := mul_pos hfloor_pos hlogfloor_pos
    rw [abs_div, abs_of_pos hden_pos]
    calc |x * Buchstab578.buchstab (Real.log x / Real.log ((⌊a⌋₊ : ℕ) : ℝ) - 1)| /
          (((⌊a⌋₊ : ℕ) : ℝ) * Real.log ((⌊a⌋₊ : ℕ) : ℝ))
        ≤ x / (((⌊a⌋₊ : ℕ) : ℝ) * Real.log ((⌊a⌋₊ : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_abs (le_of_lt hden_pos)
      _ ≤ x / (a * Real.log a / 4) := by
          apply div_le_div_of_nonneg_left (le_of_lt hxpos)
          · positivity
          · have hmul : (a / 2) * (Real.log a / 2) ≤
                ((⌊a⌋₊ : ℕ) : ℝ) * Real.log ((⌊a⌋₊ : ℕ) : ℝ) :=
              mul_le_mul hfloor_ge hlogfloor_ge (by linarith [hlogapos])
                (by linarith [hapos])
            have heq : (a / 2) * (Real.log a / 2) = a * Real.log a / 4 := by ring
            linarith [hmul, heq]
      _ = 4 * x / (a * Real.log a) := by
          field_simp [hapos.ne', hlogapos.ne']
          try ring
      _ ≤ 4 * x / (Real.log a) ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity)
          · positivity
          · have hle : Real.log a ≤ a := by
              have := Real.log_le_sub_one_of_pos hapos
              linarith
            nlinarith only [hlogapos, hle]
  have hf_bound : ∀ t ∈ Set.Icc a b, |f t| ≤ x / (t * Real.log t) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have ht1 : 1 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hrt : (2 : ℝ) < Real.log x / Real.log t - 1 := hr2 t ht
    have hω := buchstab_abs_le_one_k7q2 (Real.log x / Real.log t - 1) (by linarith)
    dsimp [f]
    rw [abs_div, abs_mul, abs_of_pos hxpos, abs_of_pos (by positivity : 0 < t * Real.log t)]
    have hden : 0 ≤ t * Real.log t := by positivity
    calc x * |Buchstab578.buchstab (Real.log x / Real.log t - 1)| / (t * Real.log t)
        ≤ x * 1 / (t * Real.log t) := by
          apply div_le_div_of_nonneg_right ?_ hden
          exact mul_le_mul_of_nonneg_left hω (le_of_lt hxpos)
      _ = x / (t * Real.log t) := by ring
  have hboundary : |f b * E b - f a * E a| ≤ 2 * K * x / (Real.log a) ^ 2 := by
    have hb := hf_bound b ⟨hab, le_rfl⟩
    have ha' := hf_bound a ⟨le_rfl, hab⟩
    have hEb : |E b| ≤ K * b / (Real.log b) ^ 2 := hEbound b (le_trans hT1a hab)
    have hEa : |E a| ≤ K * a / (Real.log a) ^ 2 := hEbound a hT1a
    have h1 : |f b * E b| ≤ K * x / (Real.log a) ^ 2 := by
      rw [abs_mul]
      calc |f b| * |E b| ≤ (x / (b * Real.log b)) * (K * b / (Real.log b) ^ 2) :=
            mul_le_mul hb hEb (abs_nonneg _) (by positivity)
        _ = K * x / (Real.log b) ^ 3 := by
            field_simp [hbpos.ne', hlogbpos.ne']
            try ring
        _ ≤ K * x / (Real.log a) ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity)
            · positivity
            · have hpow : (Real.log a) ^ 2 ≤ (Real.log b) ^ 3 := by
                have h1 : (Real.log a) ^ 2 ≤ (Real.log b) ^ 2 :=
                  pow_le_pow_left₀ (le_of_lt hlogapos) hlogab 2
                have h2 : (Real.log b) ^ 2 ≤ (Real.log b) ^ 3 :=
                  pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log b) (by norm_num)
                linarith
              exact hpow
    have h2 : |f a * E a| ≤ K * x / (Real.log a) ^ 2 := by
      rw [abs_mul]
      calc |f a| * |E a| ≤ (x / (a * Real.log a)) * (K * a / (Real.log a) ^ 2) :=
            mul_le_mul ha' hEa (abs_nonneg _) (by positivity)
        _ = K * x / (Real.log a) ^ 3 := by
            field_simp [hapos.ne', hlogapos.ne']
            try ring
        _ ≤ K * x / (Real.log a) ^ 2 := by
            apply div_le_div_of_nonneg_left (by positivity)
            · positivity
            · exact pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log a) (by norm_num)
    have htri : |f b * E b - f a * E a| ≤ |f b * E b| + |f a * E a| :=
      abs_sub _ _
    have hsum : K * x / (Real.log a) ^ 2 + K * x / (Real.log a) ^ 2 =
        2 * K * x / (Real.log a) ^ 2 := by ring
    linarith
  let gΩ : ℝ → ℝ := fun u => |deriv Buchstab578.buchstab u| * (u + 1) ^ 3
  have hrb_gt2 : (2 : ℝ) < Real.log x / Real.log b - 1 := hr2 b ⟨hab, le_rfl⟩
  have hra_gt2 : (2 : ℝ) < Real.log x / Real.log a - 1 := hr2 a ⟨le_rfl, hab⟩
  have hrb_le_ra : Real.log x / Real.log b - 1 ≤ Real.log x / Real.log a - 1 := by
    have h1 : Real.log x / Real.log b ≤ Real.log x / Real.log a :=
      div_le_div_of_nonneg_left (le_of_lt hlogxpos) hlogapos hlogab
    linarith
  have hgcont : ContinuousOn gΩ
      (Set.Icc (Real.log x / Real.log b - 1) (Real.log x / Real.log a - 1)) := by
    have hsub : Set.Icc (Real.log x / Real.log b - 1) (Real.log x / Real.log a - 1) ⊆
        Set.Ioi (2 : ℝ) := by
      intro u hu
      exact lt_of_lt_of_le hrb_gt2 hu.1
    have hcd : ContinuousOn (deriv Buchstab578.buchstab)
        (Set.Icc (Real.log x / Real.log b - 1) (Real.log x / Real.log a - 1)) :=
      continuousOn_deriv_buchstab_gt_two_k7q2.mono hsub
    have hlin : ContinuousOn (fun u : ℝ => (u + 1) ^ 3)
        (Set.Icc (Real.log x / Real.log b - 1) (Real.log x / Real.log a - 1)) := by
      apply ContinuousOn.pow
      exact continuousOn_id.add continuousOn_const
    exact hcd.abs.mul hlin
  have hcomp_int := integral_comp_omega_arg_k7q2 (x := x) (y := a) (b := b)
    (by linarith) (by linarith [ha16]) hab (by linarith [hlogb, hlog2pos]) hgcont
  have hgint : IntervalIntegrable gΩ MeasureTheory.volume (2 : ℝ)
      (Real.log x / Real.log a - 1) :=
    buchstab_deriv_moment_integrable_k7q2 (by norm_num) (le_of_lt hra_gt2)
  have hgnn : 0 ≤ᵐ[MeasureTheory.volume.restrict
      (Set.Ioc (2 : ℝ) (Real.log x / Real.log a - 1))] gΩ := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    have hu1 : (0 : ℝ) ≤ u + 1 := by linarith [hu.1]
    exact mul_nonneg (abs_nonneg _) (pow_nonneg hu1 3)
  have hg_le_J : ∫ u in (Real.log x / Real.log b - 1)..(Real.log x / Real.log a - 1),
      gΩ u ≤ J := by
    have h1 := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
      (f := gΩ) (c := (2 : ℝ)) (d := Real.log x / Real.log a - 1)
      (a := Real.log x / Real.log b - 1) (b := Real.log x / Real.log a - 1)
      (le_of_lt hrb_gt2) hrb_le_ra le_rfl hgnn hgint
    exact le_trans h1 (hJ _ (le_of_lt hra_gt2))
  let B1 : ℝ → ℝ := fun t => x * K * Real.log x *
      |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)| /
        (t * (Real.log t) ^ 5)
  let B2 : ℝ → ℝ := fun t => 2 * x * K / (t * (Real.log t) ^ 3)
  have hB1cont : ContinuousOn B1 (Set.Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ =>
        deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)) (Set.Icc a b) := by
      have hsub : Set.Icc a b ⊆ Set.Ioi (2 : ℝ) := by
        intro t ht; show (2 : ℝ) < t; linarith only [ht.1, ha16]
      exact continuousOn_deriv_buchstab_gt_two_k7q2.comp hrcont
        (fun t ht => hr2 t ht)
    have h2 : ContinuousOn (fun t : ℝ =>
        |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)|) (Set.Icc a b) :=
      h1.abs
    have h3 : ContinuousOn (fun t : ℝ =>
        x * K * Real.log x *
          |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)|) (Set.Icc a b) :=
      continuousOn_const.mul h2
    refine h3.div ((continuousOn_id.mul (hlogcont.pow 5))) ?_
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha16] : 1 < t)
    positivity
  have hB2cont : ContinuousOn B2 (Set.Icc a b) := by
    refine continuousOn_const.div ((continuousOn_id).mul (hlogcont.pow 3)) ?_
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha16] : 1 < t)
    positivity
  have hB1int : IntervalIntegrable B1 MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hB1cont
  have hB2int : IntervalIntegrable B2 MeasureTheory.volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab hB2cont
  have hpoint : ∀ t ∈ Set.Icc a b, |deriv f t * E t| ≤ B1 t + B2 t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have ht1 : 1 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hlogt_ge : Real.log a ≤ Real.log t := Real.log_le_log hapos ht.1
    have hlogt1 : (1 : ℝ) ≤ Real.log t := by linarith [ha64, hlogt_ge]
    have hrt : (2 : ℝ) < Real.log x / Real.log t - 1 := hr2 t ht
    have hω := buchstab_abs_le_one_k7q2 (Real.log x / Real.log t - 1) (by linarith)
    have hE := hEbound t (le_trans hT1a ht.1)
    have hdr := buchstab_deriv_eq_two_k7q2 hrt
    have hderiv_val : deriv f t =
        -(x * (deriv Buchstab578.buchstab (Real.log x / Real.log t - 1) * Real.log x +
          Buchstab578.buchstab (Real.log x / Real.log t - 1) *
            (Real.log t + 1) * Real.log t)) /
          (t ^ 2 * (Real.log t) ^ 3) := by
      rw [(hderiv t ht).deriv]
      rw [← hdr]
      try ring
    have hderiv_abs : |deriv f t| ≤
        x * (Real.log x * |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)| +
          2 * (Real.log t) ^ 2) / (t ^ 2 * (Real.log t) ^ 3) := by
      rw [hderiv_val, abs_div, abs_neg, abs_of_pos (by positivity : 0 < t ^ 2 * (Real.log t) ^ 3)]
      apply div_le_div_of_nonneg_right ?_ (by positivity)
      rw [abs_mul, abs_of_pos hxpos]
      apply mul_le_mul_of_nonneg_left ?_ (le_of_lt hxpos)
      have h1 : |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1) * Real.log x| ≤
          Real.log x * |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)| := by
        rw [abs_mul, abs_of_pos hlogxpos]
        exact le_of_eq (mul_comm _ _)
      have h2 : |Buchstab578.buchstab (Real.log x / Real.log t - 1) *
          (Real.log t + 1) * Real.log t| ≤ 2 * (Real.log t) ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 1),
          abs_of_pos hlogt]
        have hs1 : |Buchstab578.buchstab (Real.log x / Real.log t - 1)| *
            (Real.log t + 1) ≤ 1 * (Real.log t + 1) :=
          mul_le_mul_of_nonneg_right hω (by linarith)
        have hs2 : |Buchstab578.buchstab (Real.log x / Real.log t - 1)| *
            (Real.log t + 1) * Real.log t ≤ 1 * (Real.log t + 1) * Real.log t :=
          mul_le_mul_of_nonneg_right hs1 (le_of_lt hlogt)
        have hsq : Real.log t ≤ (Real.log t) ^ 2 := by
          have h := mul_le_mul_of_nonneg_left hlogt1 hlogt.le
          linarith only [h]
        have hs3 : (1 : ℝ) * (Real.log t + 1) * Real.log t ≤ 2 * (Real.log t) ^ 2 := by
          linarith only [hsq]
        linarith
      calc |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1) * Real.log x +
            Buchstab578.buchstab (Real.log x / Real.log t - 1) *
              (Real.log t + 1) * Real.log t|
          ≤ |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1) * Real.log x| +
            |Buchstab578.buchstab (Real.log x / Real.log t - 1) *
              (Real.log t + 1) * Real.log t| := abs_add_le _ _
        _ ≤ Real.log x * |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)| +
            2 * (Real.log t) ^ 2 := add_le_add h1 h2
    have hmulE : |deriv f t| * |E t| ≤
        (x * (Real.log x * |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)| +
          2 * (Real.log t) ^ 2) / (t ^ 2 * (Real.log t) ^ 3)) *
          (K * t / (Real.log t) ^ 2) :=
      mul_le_mul hderiv_abs hE (abs_nonneg _) (by positivity)
    have hEqB : (x * (Real.log x * |deriv Buchstab578.buchstab (Real.log x / Real.log t - 1)| +
          2 * (Real.log t) ^ 2) / (t ^ 2 * (Real.log t) ^ 3)) *
          (K * t / (Real.log t) ^ 2) = B1 t + B2 t := by
      dsimp [B1, B2]
      field_simp [htpos.ne', hlogt.ne']
      try ring
    rw [abs_mul]
    exact le_trans hmulE (le_of_eq hEqB)
  have hEint : IntervalIntegrable (fun t : ℝ => deriv f t * E t)
      MeasureTheory.volume a b := by
    have hsub := hP.sub hL
    have hEq : Set.EqOn (fun t : ℝ => deriv f t * E t)
        (fun t : ℝ => deriv f t *
            (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, LeanLab.BHP1997.Decomp132.primeWeight k) -
          deriv f t * (∫ s in (2 : ℝ)..t, (1 : ℝ) / Real.log s)) (Set.uIoc a b) := by
      intro t ht
      dsimp [E]
      try ring
    exact (intervalIntegrable_congr hEq).mpr hsub
  have hBint : IntervalIntegrable (fun t : ℝ => B1 t + B2 t) MeasureTheory.volume a b :=
    hB1int.add hB2int
  have hint_le1 : |∫ t in a..b, deriv f t * E t| ≤
      ∫ t in a..b, (B1 t + B2 t) := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := fun t : ℝ => deriv f t * E t)
      (μ := MeasureTheory.volume) hab
    have h2 := intervalIntegral.integral_mono_on hab hEint.abs hBint
      (fun t ht => hpoint t ht)
    exact le_trans h1 h2
  have hB1_eq : ∫ t in a..b, B1 t =
      (x * K / (Real.log x) ^ 2) *
        ∫ t in a..b, gΩ (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := by linarith [ht.1, ha16]
    have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha16] : 1 < t)
    have hLne : Real.log x ≠ 0 := hlogxpos.ne'
    dsimp [B1, gΩ]
    field_simp [htpos.ne', hlogt.ne', hLne]
    try ring
  have hB1_bound : ∫ t in a..b, B1 t ≤ x * K * J / (Real.log a) ^ 2 := by
    rw [hB1_eq, hcomp_int]
    have hcoef : 0 ≤ x * K / (Real.log x) ^ 2 := by positivity
    have hLpos : 0 < Real.log x := hlogxpos
    calc (x * K / (Real.log x) ^ 2) *
          ((1 / Real.log x) * ∫ u in (Real.log x / Real.log b - 1)..
            (Real.log x / Real.log a - 1), gΩ u)
        = (x * K / (Real.log x) ^ 3) *
            ∫ u in (Real.log x / Real.log b - 1)..(Real.log x / Real.log a - 1), gΩ u := by
          field_simp [hLpos.ne']
          try ring
      _ ≤ (x * K / (Real.log x) ^ 3) * J := by
          apply mul_le_mul_of_nonneg_left hg_le_J
          positivity
      _ = x * K * J / (Real.log x) ^ 3 := by ring
      _ ≤ x * K * J / (Real.log a) ^ 2 := by
          apply div_le_div_of_nonneg_left (by positivity)
          · positivity
          · have hlogabx : Real.log a ≤ Real.log x := Real.log_le_log hapos ha_le_x
            have h1 : (Real.log a) ^ 2 ≤ (Real.log x) ^ 3 := by
              have h2 : (Real.log a) ^ 2 ≤ (Real.log x) ^ 2 :=
                pow_le_pow_left₀ (le_of_lt hlogapos) hlogabx 2
              have h3 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 3 :=
                pow_le_pow_right₀ (by linarith only [hx64] : (1 : ℝ) ≤ Real.log x) (by norm_num)
              linarith
            exact h1
  have hB2_bound : ∫ t in a..b, B2 t ≤ x * K / (Real.log a) ^ 2 := by
    have heq1 : ∫ t in a..b, B2 t = ∫ t in a..b,
        (2 * x * K) * (1 / (t * (Real.log t) ^ 3)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have htpos : 0 < t := by linarith [ht.1, ha16]
      have hlogt : 0 < Real.log t := Real.log_pos (by linarith [ht.1, ha16] : 1 < t)
      dsimp [B2]
      field_simp [htpos.ne', hlogt.ne']
      try ring
    rw [heq1, intervalIntegral.integral_const_mul]
    rw [integral_inv_log_pow_k7q2 (a := a) (b := b) (by linarith [ha16]) hab 2 (by norm_num)]
    have hApos : 0 < (Real.log a) ^ 2 := by positivity
    have hBnn : 0 ≤ ((Real.log b) ^ 2)⁻¹ := by positivity
    have hcalc : 2 * x * K * ((1 / ((2 : ℕ) : ℝ)) *
        (((Real.log a) ^ 2)⁻¹ - ((Real.log b) ^ 2)⁻¹)) =
        x * K * ((Real.log a) ^ 2)⁻¹ - x * K * ((Real.log b) ^ 2)⁻¹ := by ring
    rw [hcalc]
    have hnonneg : 0 ≤ x * K * ((Real.log b) ^ 2)⁻¹ := by positivity
    have hfin : x * K * ((Real.log a) ^ 2)⁻¹ = x * K / (Real.log a) ^ 2 := by
      rw [div_eq_mul_inv]
    linarith
  have hint_bound : |∫ t in a..b, deriv f t * E t| ≤
      x * K * (J + 1) / (Real.log a) ^ 2 := by
    refine hint_le1.trans ?_
    have h := intervalIntegral.integral_add hB1int hB2int
    have hsumle : ∫ t in a..b, (B1 t + B2 t) = (∫ t in a..b, B1 t) + ∫ t in a..b, B2 t := h
    rw [hsumle]
    have hcomb : x * K * J / (Real.log a) ^ 2 + x * K / (Real.log a) ^ 2 =
        x * K * (J + 1) / (Real.log a) ^ 2 := by ring
    linarith [hB1_bound, hB2_bound]
  have hmain : |(∑ p ∈ sA, gB p) - ∫ t in a..b, f t / Real.log t| ≤
      K * (J + 3) * x / (Real.log a) ^ 2 := by
    have hAbel' : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) *
        LeanLab.BHP1997.Decomp132.primeWeight k) - ∫ t in a..b, f t / Real.log t =
        f b * E b - f a * E a - ∫ t in a..b, deriv f t * E t := by
      simpa [E] using hAbel
    rw [← hAsum_eq']
    have htri : |(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f (k : ℝ) *
        LeanLab.BHP1997.Decomp132.primeWeight k) - ∫ t in a..b, f t / Real.log t| ≤
        |f b * E b - f a * E a| + |∫ t in a..b, deriv f t * E t| := by
      rw [hAbel']
      exact abs_sub _ _
    have hsum : 2 * K * x / (Real.log a) ^ 2 + x * K * (J + 1) / (Real.log a) ^ 2 =
        K * (J + 3) * x / (Real.log a) ^ 2 := by ring
    linarith [htri, hboundary, hint_bound]
  have hfinal : |(∑ p ∈ sB, gB p) -
      ∫ t in a..b, x * Buchstab578.buchstab (Real.log x / Real.log t - 1) /
        (t * (Real.log t) ^ 2)| ≤ C * x / (Real.log a) ^ 2 := by
    show |(∑ p ∈ sB, gB p) -
      ∫ t in a..b, x * Buchstab578.buchstab (Real.log x / Real.log t - 1) /
        (t * (Real.log t) ^ 2)| ≤ C * x / (Real.log a) ^ 2
    rw [← hint_eq]
    have hsplit : (∑ p ∈ sB, gB p) - ∫ t in a..b, f t / Real.log t =
        ((∑ p ∈ sB, gB p) - (∑ p ∈ sA, gB p)) +
          ((∑ p ∈ sA, gB p) - ∫ t in a..b, f t / Real.log t) := by ring
    rw [hsplit]
    have htri := abs_add_le ((∑ p ∈ sB, gB p) - (∑ p ∈ sA, gB p))
      ((∑ p ∈ sA, gB p) - ∫ t in a..b, f t / Real.log t)
    have hd1 : |(∑ p ∈ sB, gB p) - (∑ p ∈ sA, gB p)| ≤ 4 * x / (Real.log a) ^ 2 :=
      le_trans hdiff_abs hfloor_bound
    have hCeq : K * (J + 3) * x / (Real.log a) ^ 2 + 4 * x / (Real.log a) ^ 2 =
        C * x / (Real.log a) ^ 2 := by
      dsimp [C]
      try ring
    linarith [htri, hd1, hmain, hCeq]
  exact hfinal

set_option maxHeartbeats 4000000 in
private lemma main_step_bound_q5t3 :
    ∃ D T : ℝ, 0 ≤ D ∧ 2 ≤ T ∧ ∀ x y : ℝ, T ≤ x → T ≤ y → y ^ 2 < x →
      |((x / Real.log x) -
          (((⌊Real.sqrt x⌋₊ : ℕ) : ℝ) + 1) /
            Real.log (((⌊Real.sqrt x⌋₊ : ℕ) : ℝ) + 1)) +
        (∑ p ∈ (Finset.Ioc 0 ⌊Real.sqrt x⌋₊).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ)),
          ((x / (p : ℝ)) * Buchstab578.buchstab (Real.log x / Real.log (p : ℝ) - 1) - (p : ℝ)) /
            Real.log (p : ℝ)) -
        (x * Buchstab578.buchstab (Real.log x / Real.log y) - y) / Real.log y|
        ≤ D * x / (Real.log y) ^ 2 := by
  obtain ⟨Cu, Tu, hCu0, hTu2, hCu⟩ := prime_sum_upper_error_k7q2
  obtain ⟨Cl, Tl, hCl0, hTl2, hCl⟩ := prime_sum_lower_error_q5t3
  obtain ⟨Tpi, hTpi2, hTpi⟩ := prime_prefix_le_two_k7q2
  obtain ⟨Tpl, hTpl2, hTpl⟩ := prime_sum_plog_bound_q5t3
  let D : ℝ := 10000 * (Cu + Cl + 1)
  have hD0 : 0 ≤ D := by dsimp [D]; nlinarith only [hCu0, hCl0]
  let T0 : ℝ := max (max Tu Tl) (max Tpi Tpl)
  let Tbase : ℝ := max T0 1000
  let T : ℝ := max (max Tbase (Real.exp 64)) (Real.exp (3 * Real.log Tpi + 24))
  have hTbase_le_T : Tbase ≤ T :=
    le_trans (le_max_left Tbase (Real.exp 64)) (le_max_left _ _)
  have hExp64_le_T : Real.exp 64 ≤ T :=
    le_trans (le_max_right Tbase (Real.exp 64)) (le_max_left _ _)
  have hExpTpi_le_T : Real.exp (3 * Real.log Tpi + 24) ≤ T :=
    le_max_right (max Tbase (Real.exp 64)) _
  have h1000_le_T : 1000 ≤ T :=
    le_trans (le_max_right T0 1000) hTbase_le_T
  have hT2 : 2 ≤ T := le_trans (by norm_num : (2 : ℝ) ≤ 1000) h1000_le_T
  refine ⟨D, T, hD0, hT2, ?_⟩
  intro x y hxT hyT hy2x
  have hTbase_x : Tbase ≤ x := le_trans hTbase_le_T hxT
  have hTbase_y : Tbase ≤ y := le_trans hTbase_le_T hyT
  have hT0_x : T0 ≤ x := le_trans (le_max_left T0 1000) hTbase_x
  have hT0_y : T0 ≤ y := le_trans (le_max_left T0 1000) hTbase_y
  have hTu_x : Tu ≤ x :=
    le_trans (le_trans (le_max_left Tu Tl) (le_max_left (max Tu Tl) (max Tpi Tpl))) hT0_x
  have hTl_x : Tl ≤ x :=
    le_trans (le_trans (le_max_right Tu Tl) (le_max_left (max Tu Tl) (max Tpi Tpl))) hT0_x
  have hTl_y : Tl ≤ y :=
    le_trans (le_trans (le_max_right Tu Tl) (le_max_left (max Tu Tl) (max Tpi Tpl))) hT0_y
  have hTpi_x : Tpi ≤ x :=
    le_trans (le_trans (le_max_left Tpi Tpl) (le_max_right (max Tu Tl) (max Tpi Tpl))) hT0_x
  have hTpi_y : Tpi ≤ y :=
    le_trans (le_trans (le_max_left Tpi Tpl) (le_max_right (max Tu Tl) (max Tpi Tpl))) hT0_y
  have hTpl_y : Tpl ≤ y :=
    le_trans (le_trans (le_max_right Tpi Tpl) (le_max_right (max Tu Tl) (max Tpi Tpl))) hT0_y
  have h1000_x : (1000 : ℝ) ≤ x := le_trans (le_max_right T0 1000) hTbase_x
  have h1000_y : (1000 : ℝ) ≤ y := le_trans (le_max_right T0 1000) hTbase_y
  have hxpos : 0 < x := by linarith
  have hypos : 0 < y := by linarith
  have hx1 : 1 < x := by linarith
  have hy1 : 1 < y := by linarith
  have hy2 : 2 ≤ y := by linarith
  have hExp64_x : Real.exp 64 ≤ x := le_trans hExp64_le_T hxT
  have hExp64_y : Real.exp 64 ≤ y := le_trans hExp64_le_T hyT
  have hExpTpi_y : Real.exp (3 * Real.log Tpi + 24) ≤ y := le_trans hExpTpi_le_T hyT
  have hlogy_ge : 3 * Real.log Tpi + 24 ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos (3 * Real.log Tpi + 24)) hExpTpi_y
    rwa [Real.log_exp] at h
  have hlogy64 : (64 : ℝ) ≤ Real.log y := by
    have h := Real.log_le_log (Real.exp_pos 64) hExp64_y
    rwa [Real.log_exp] at h
  have hlogx64 : (64 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 64) hExp64_x
    rwa [Real.log_exp] at h
  have hlogypos : 0 < Real.log y := by linarith
  have hlogxpos : 0 < Real.log x := by linarith
  let L : ℝ := Real.log x
  have hL64 : (64 : ℝ) ≤ L := hlogx64
  have h2logy_lt : 2 * Real.log y < L := by
    have h := Real.log_lt_log (by nlinarith only [hypos] : 0 < y ^ 2) hy2x
    rw [Real.log_pow] at h
    push_cast at h
    dsimp [L]
    linarith
  have hL128 : (128 : ℝ) ≤ L := by linarith [hlogy64, h2logy_lt]
  have hLpos : 0 < L := by linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  let N : ℕ := ⌊Real.sqrt x⌋₊
  let Z : ℝ := (N : ℝ) + 1
  let c : ℝ := Real.exp (L / 3)
  let M : ℕ := ⌊c⌋₊
  let M1 : ℕ := ⌊c / 2⌋₊
  let u : ℝ := L / Real.log y
  have hcpos : 0 < c := Real.exp_pos _
  have hL3gt : 2 * Real.log Tpi + 16 < L / 3 := by
    linarith [hlogy_ge, hL128]
  have hc_ge_2Tpi : 2 * Tpi ≤ c := by
    have h1 : Real.exp (2 * Real.log Tpi + 16) ≤ c :=
      Real.exp_le_exp.mpr (le_of_lt hL3gt)
    have h2 : Real.exp (2 * Real.log Tpi + 16) = Tpi ^ 2 * Real.exp 16 := by
      rw [show 2 * Real.log Tpi + 16 = Real.log Tpi + Real.log Tpi + 16 by ring,
        Real.exp_add, Real.exp_add, Real.exp_log (by linarith [hTpi2])]
      try ring
    have hTpi_sq : 2 * Tpi ≤ Tpi ^ 2 := by nlinarith only [hTpi2]
    have hexp16 : (1 : ℝ) ≤ Real.exp 16 := by
      have := Real.add_one_le_exp (16 : ℝ)
      linarith
    have hnn : 0 ≤ Tpi ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hexp16 hnn
    linarith
  have hc_ge43 : 43 ≤ c := by
    have h := Real.add_one_le_exp (L / 3)
    dsimp [c]
    linarith [hL128]
  have hc_ge2 : 2 ≤ c := by linarith [hc_ge_2Tpi, hTpi2]
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hy_lt_sqrt : y < Real.sqrt x := by
    have h1 : Real.sqrt (y ^ 2) = y := Real.sqrt_sq (le_of_lt hypos)
    rw [← h1]
    exact Real.sqrt_lt_sqrt (sq_nonneg y) hy2x
  have hsqrt_ge2 : 2 ≤ Real.sqrt x := by linarith
  have hsqrt_exp : Real.sqrt x = Real.exp (L / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hxpos]
    congr 1
    dsimp [L]
    try ring
  have hN_le : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (le_of_lt hsqrt_pos)
  have hsqrt_lt_N1 : Real.sqrt x < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt x)
  have hsqrt_lt_Z : Real.sqrt x < Z := hsqrt_lt_N1
  have hy_lt_Z : y < Z := lt_trans hy_lt_sqrt hsqrt_lt_Z
  have hZpos : 0 < Z := by linarith
  have hZge_y : y ≤ Z := le_of_lt hy_lt_Z
  have hsqrt_le_x : Real.sqrt x ≤ x := by
    have hr1 : 1 ≤ Real.sqrt x := by linarith
    have hle : Real.sqrt x ≤ Real.sqrt x ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg x)
      rw [pow_two]
      simpa using hm
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
    linarith
  have hZle_x : Z ≤ x := by
    have h1 : Z ≤ Real.sqrt x + 1 := by linarith [hN_le]
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
    have h3 : Real.sqrt x + 1 ≤ 2 * Real.sqrt x := by linarith only [hsqrt_ge2]
    have h4 : 2 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x := by
      have hm := mul_le_mul_of_nonneg_right hsqrt_ge2 (Real.sqrt_nonneg x)
      linarith only [hm]
    have h5 : Real.sqrt x * Real.sqrt x = x := by rw [← pow_two]; exact h2
    linarith only [h1, h3, h4, h5]
  have hx_le_Zsq : x ≤ Z ^ 2 := by
    have h1 : Real.sqrt x ^ 2 ≤ Z ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hsqrt_pos) (le_of_lt hsqrt_lt_Z) 2
    have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
    linarith
  have hc_le_sqrt_half : c ≤ Real.sqrt x / 2 := by
    have hlog2_le_L6 : Real.log 2 ≤ L / 6 := by linarith [hL128, hlog2le1]
    have hexpL6_ge2 : (2 : ℝ) ≤ Real.exp (L / 6) := by
      have h := Real.exp_le_exp.mpr hlog2_le_L6
      rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h
    have hsplit : Real.exp (L / 2) = c * Real.exp (L / 6) := by
      dsimp [c]
      rw [← Real.exp_add]
      congr 1
      try ring
    rw [hsqrt_exp, hsplit]
    have hm := mul_le_mul_of_nonneg_left hexpL6_ge2 (le_of_lt hcpos)
    linarith only [hm]
  have hc_le_N : c ≤ (N : ℝ) := by
    have hsqrt_ge2' : 2 ≤ Real.sqrt x := hsqrt_ge2
    have h1 : Real.sqrt x / 2 ≤ Real.sqrt x - 1 := by linarith
    have hN_gt : Real.sqrt x - 1 < (N : ℝ) := by linarith [hsqrt_lt_N1]
    linarith
  have hMc : (M : ℝ) ≤ c := Nat.floor_le (le_of_lt hcpos)
  have hc_lt_M1 : c < (M : ℝ) + 1 := Nat.lt_floor_add_one c
  have hM1c : (M1 : ℝ) ≤ c / 2 := Nat.floor_le (by positivity)
  have hc2_lt_M1 : c / 2 < (M1 : ℝ) + 1 := Nat.lt_floor_add_one (c / 2)
  have hM1_le_M : M1 ≤ M := Nat.floor_mono (by linarith : c / 2 ≤ c)
  have hM_le_N : M ≤ N := by
    have h : (M : ℝ) ≤ (N : ℝ) := le_trans hMc hc_le_N
    exact_mod_cast h
  have hM1_le_N : M1 ≤ N := le_trans hM1_le_M hM_le_N
  have hM1_ge_c4 : c / 4 ≤ (M1 : ℝ) := by
    have h : c / 2 - 1 < (M1 : ℝ) := by
      have hlt := Nat.lt_floor_add_one (c / 2)
      linarith
    linarith
  have hM_ge_c2 : c / 2 ≤ (M : ℝ) := by
    have h : c - 1 < (M : ℝ) := by
      have hlt := Nat.lt_floor_add_one c
      linarith
    linarith
  have hM1_ge2 : 2 ≤ M1 := by
    have h : (2 : ℝ) ≤ (M1 : ℝ) := by linarith [hM1_ge_c4, hc_ge43]
    exact_mod_cast h
  have hM_ge2 : 2 ≤ M := le_trans hM1_ge2 hM1_le_M
  have hTpi_le_M : Tpi ≤ (M : ℝ) := by
    have h : Tpi ≤ (M : ℝ) := by linarith [hM_ge_c2, hc_ge_2Tpi]
    exact h
  have hlogM_ge_L4 : L / 4 ≤ Real.log (M : ℝ) := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith [hM_ge_c2, hcpos]
    have h1 : Real.log (c / 2) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by positivity) hM_ge_c2
    rw [Real.log_div hcpos.ne' (by norm_num)] at h1
    have h2 : Real.log c = L / 3 := by
      dsimp [c]; rw [Real.log_exp]
    rw [h2] at h1
    linarith [hL128]
  have hlogM1_ge_L4 : L / 4 ≤ Real.log (M1 : ℝ) := by
    have h1 : Real.log (c / 4) ≤ Real.log (M1 : ℝ) :=
      Real.log_le_log (by positivity) hM1_ge_c4
    rw [Real.log_div hcpos.ne' (by norm_num)] at h1
    have h2 : Real.log c = L / 3 := by
      dsimp [c]; rw [Real.log_exp]
    rw [h2] at h1
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith [hlog2le1]
    linarith [hL128]
  have hlogM1_le : Real.log (M1 : ℝ) ≤ L / 3 - Real.log 2 := by
    have hpos : (0 : ℝ) < (M1 : ℝ) := by linarith [hM1_ge_c4, hcpos]
    have h1 : Real.log (M1 : ℝ) ≤ Real.log (c / 2) :=
      Real.log_le_log hpos hM1c
    rw [Real.log_div hcpos.ne' (by norm_num)] at h1
    have h2 : Real.log c = L / 3 := by
      dsimp [c]; rw [Real.log_exp]
    rw [h2] at h1
    exact h1
  have hlogM_le : Real.log (M : ℝ) ≤ L / 3 := by
    have hpos : (0 : ℝ) < (M : ℝ) := by linarith [hM_ge_c2, hcpos]
    have h1 : Real.log (M : ℝ) ≤ Real.log c := Real.log_le_log hpos hMc
    have h2 : Real.log c = L / 3 := by
      dsimp [c]; rw [Real.log_exp]
    linarith [h1, h2]
  have hlogN_ge_L4 : L / 4 ≤ Real.log (N : ℝ) := by
    have hN_ge : Real.sqrt x / 2 ≤ (N : ℝ) := by
      have hlt : Real.sqrt x - 1 < (N : ℝ) := by linarith [hsqrt_lt_N1]
      have hhalf : Real.sqrt x / 2 ≤ Real.sqrt x - 1 := by linarith [hsqrt_ge2]
      linarith
    have h1 : Real.log (Real.sqrt x / 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN_ge
    rw [Real.log_div hsqrt_pos.ne' (by norm_num), hsqrt_exp, Real.log_exp] at h1
    linarith [hL128, hlog2le1]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith [hlogN_ge_L4, hL128]
  have hy_le_x : y ≤ x := by
    have h1 : y ≤ y ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hy2 hypos.le
      nlinarith only [hm, hypos]
    linarith only [h1, hy2x]
  have hu_ge2 : 2 ≤ u := by
    have h1 : 2 * Real.log y ≤ L := le_of_lt h2logy_lt
    dsimp [u]
    rw [le_div_iff₀ hlogypos]
    linarith
  have hlogy_le_Lhalf : Real.log y ≤ L / 2 := by linarith [h2logy_lt]
  have hlogy_le_y : Real.log y ≤ y := by
    have := Real.log_le_sub_one_of_pos hypos
    linarith
  have hL_le_exp : L ≤ Real.exp (L / 2) := by
    have h1 : Real.exp (L / 2) = Real.exp (L / 4) * Real.exp (L / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : L / 4 + 1 ≤ Real.exp (L / 4) := Real.add_one_le_exp (L / 4)
    have h3 : (0 : ℝ) ≤ L / 4 + 1 := by linarith only [hL128]
    have h4 : L ≤ (L / 4 + 1) * (L / 4 + 1) := by
      have hs : (0 : ℝ) ≤ (L / 4 - 1) ^ 2 := sq_nonneg _
      nlinarith only [hs]
    have h5 : (L / 4 + 1) * (L / 4 + 1) ≤ Real.exp (L / 4) * Real.exp (L / 4) :=
      mul_le_mul h2 h2 h3 (le_trans h3 h2)
    rw [h1]
    linarith only [h4, h5]
  have hL_le_sqrt : L ≤ Real.sqrt x := by
    rw [hsqrt_exp]
    exact hL_le_exp
  have hZ_le_2sqrt : Z ≤ 2 * Real.sqrt x := by
    have h1 : Z = (N : ℝ) + 1 := rfl
    have h2 : (N : ℝ) + 1 ≤ Real.sqrt x + 1 := by linarith [hN_le]
    have h3 : Real.sqrt x + 1 ≤ 2 * Real.sqrt x := by linarith [hsqrt_ge2]
    linarith
  have hlogZ_ge_half : L / 2 ≤ Real.log Z := by
    have h := Real.log_le_log hsqrt_pos (le_of_lt hsqrt_lt_Z)
    rw [hsqrt_exp, Real.log_exp] at h
    exact h
  have hlogZpos : 0 < Real.log Z := by linarith [hlogZ_ge_half, hL128]
  have hsqrt_sq : Real.sqrt x * Real.sqrt x = x := by
    have h := Real.sq_sqrt (le_of_lt hxpos)
    nlinarith only [h]
  have hylog_bound : y / Real.log y ≤ x / (Real.log y) ^ 2 := by
    have h1 : y / Real.log y ≤ y ^ 2 / (Real.log y) ^ 2 := by
      rw [div_le_div_iff₀ hlogypos (by positivity)]
      have hdiff : 0 ≤ y ^ 2 * Real.log y - y * (Real.log y) ^ 2 := by
        have hp : 0 ≤ y * Real.log y := le_of_lt (mul_pos hypos hlogypos)
        have hq : 0 ≤ y - Real.log y := by linarith [hlogy_le_y]
        have hm := mul_nonneg hp hq
        nlinarith only [hm]
      linarith only [hdiff]
    have h2 : y ^ 2 / (Real.log y) ^ 2 < x / (Real.log y) ^ 2 :=
      div_lt_div_of_pos_right hy2x (by positivity)
    linarith
  have hZlog_bound : Z / Real.log Z ≤ x / (Real.log y) ^ 2 := by
    have hstep1 : Z / Real.log Z ≤ (2 * Real.sqrt x) / (L / 2) := by
      have hinv : 1 / Real.log Z ≤ 1 / (L / 2) := by
        apply one_div_le_one_div_of_le (by linarith [hL128]) hlogZ_ge_half
      calc Z / Real.log Z = Z * (1 / Real.log Z) := by ring
        _ ≤ (2 * Real.sqrt x) * (1 / (L / 2)) := by
            apply mul_le_mul hZ_le_2sqrt hinv (by positivity) (by positivity)
        _ = (2 * Real.sqrt x) / (L / 2) := by ring
    have hstep2 : (2 * Real.sqrt x) / (L / 2) = 4 * Real.sqrt x / L := by
      field_simp [hLpos.ne']
      try ring
    have hstep3 : 4 * Real.sqrt x / L ≤ x / (Real.log y) ^ 2 := by
      rw [div_le_div_iff₀ hLpos (by positivity)]
      have h1 : (Real.log y) ^ 2 ≤ L ^ 2 / 4 := by
        have hlt : Real.log y < L / 2 := by linarith [h2logy_lt]
        nlinarith only [hlogypos, hlt]
      have ha : 4 * Real.sqrt x * (Real.log y) ^ 2 ≤ 4 * Real.sqrt x * (L ^ 2 / 4) := by
        apply mul_le_mul_of_nonneg_left h1 (by positivity)
      have hb : 4 * Real.sqrt x * (L ^ 2 / 4) = Real.sqrt x * L ^ 2 := by ring
      have hc : Real.sqrt x * L ^ 2 ≤ x * L := by
        have h1' : L * L ≤ Real.sqrt x * L := mul_le_mul_of_nonneg_right hL_le_sqrt hLpos.le
        have h2' : Real.sqrt x * (L * L) ≤ Real.sqrt x * (Real.sqrt x * L) :=
          mul_le_mul_of_nonneg_left h1' (le_of_lt hsqrt_pos)
        have h3' : Real.sqrt x * (Real.sqrt x * L) = (Real.sqrt x * Real.sqrt x) * L := by ring
        rw [h3', hsqrt_sq] at h2'
        nlinarith only [h2']
      linarith [ha, hb, hc]
    calc Z / Real.log Z ≤ (2 * Real.sqrt x) / (L / 2) := hstep1
      _ = 4 * Real.sqrt x / L := hstep2
      _ ≤ x / (Real.log y) ^ 2 := hstep3
  let Fset : Finset ℕ := (Finset.Ioc 0 N).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ))
  let Bterm : ℕ → ℝ := fun p =>
    x * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) /
      ((p : ℝ) * Real.log (p : ℝ))
  let Pterm : ℕ → ℝ := fun p => (p : ℝ) / Real.log (p : ℝ)
  let bi : ℝ → ℝ := fun t =>
    x * Buchstab578.buchstab (L / Real.log t - 1) / (t * (Real.log t) ^ 2)
  let Jval : ℝ := x * (u * Buchstab578.buchstab u - 1) / L
  let Tgt : ℝ := (x * Buchstab578.buchstab u - y) / Real.log y
  have hbi_cont : ContinuousOn bi (Set.Ioi (1 : ℝ)) := by
    have hlogcont : ContinuousOn (fun t : ℝ => Real.log t) (Set.Ioi (1 : ℝ)) := by
      apply ContinuousOn.log continuousOn_id
      intro t ht
      show t ≠ 0
      linarith [Set.mem_Ioi.mp ht]
    have hargcont : ContinuousOn (fun t : ℝ => L / Real.log t - 1) (Set.Ioi (1 : ℝ)) := by
      refine (ContinuousOn.div continuousOn_const hlogcont ?_).sub continuousOn_const
      intro t ht
      exact (Real.log_pos (Set.mem_Ioi.mp ht)).ne'
    have hnum : ContinuousOn (fun t : ℝ =>
        x * Buchstab578.buchstab (L / Real.log t - 1)) (Set.Ioi (1 : ℝ)) :=
      continuousOn_const.mul (Buchstab578.buchstab_continuous.comp_continuousOn' hargcont)
    refine hnum.div (continuousOn_id.mul (hlogcont.pow 2)) ?_
    intro t ht
    have ht1 : (1 : ℝ) < t := Set.mem_Ioi.mp ht
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    positivity
  have hbi_int : ∀ a b : ℝ, 1 < a → a ≤ b →
      IntervalIntegrable bi MeasureTheory.volume a b := by
    intro a b ha hab
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact hbi_cont.mono (fun t ht => by show (1 : ℝ) < t; linarith [ht.1, ha])
  have hSummand_eq : ∀ p ∈ Fset,
      ((x / (p : ℝ)) * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) - (p : ℝ)) /
          Real.log (p : ℝ) = Bterm p - Pterm p := by
    intro p hp
    obtain ⟨_, hpprime, _⟩ := Finset.mem_filter.mp hp
    have hp2 : 2 ≤ p := hpprime.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    dsimp [Bterm, Pterm]
    field_simp [hppos.ne', hplog.ne']
    try ring
  have hFsum_eq : (∑ p ∈ Fset,
      ((x / (p : ℝ)) * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) - (p : ℝ)) /
          Real.log (p : ℝ)) = ∑ p ∈ Fset, (Bterm p - Pterm p) :=
    Finset.sum_congr rfl hSummand_eq
  have hJval_int : ∫ t in y..Real.sqrt x, bi t = Jval := by
    have h := integral_omega_subst_k7q2 (x := x) (y := y) hy1 hy2x
    have h2 : ∫ t in y..Real.sqrt x, bi t =
        x * ∫ t in y..Real.sqrt x,
          Buchstab578.buchstab (Real.log x / Real.log t - 1) / (t * (Real.log t) ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp [bi]
      try ring
    rw [h2, h]
    dsimp [Jval, u, L]
    field_simp [hLpos.ne']
    try ring
  have hId : Tgt = Jval + x / Real.log x - y / Real.log y := by
    dsimp [Tgt, Jval, u, L]
    field_simp [hlogypos.ne', hlogxpos.ne']
    try ring
  have hdecomp : ((x / Real.log x) - Z / Real.log Z) +
        (∑ p ∈ Fset,
          ((x / (p : ℝ)) * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) - (p : ℝ)) /
            Real.log (p : ℝ)) - Tgt =
      ((∑ p ∈ Fset, Bterm p) - Jval) + (y / Real.log y - Z / Real.log Z) -
        ∑ p ∈ Fset, Pterm p := by
    rw [hFsum_eq, hId]
    rw [Finset.sum_sub_distrib]
    try ring
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by
    have hlt : Real.sqrt x - 1 < (N : ℝ) := by linarith [hsqrt_lt_N1]
    have hsqrt_gt1000 : (1000 : ℝ) < Real.sqrt x := lt_of_le_of_lt h1000_y hy_lt_sqrt
    linarith
  have hN_ge_half : Real.sqrt x / 2 ≤ (N : ℝ) := by
    have hlt : Real.sqrt x - 1 < (N : ℝ) := by linarith [hsqrt_lt_N1]
    have hhalf : Real.sqrt x / 2 ≤ Real.sqrt x - 1 := by linarith [hsqrt_ge2]
    linarith
  have hlog2_le_L6 : Real.log 2 ≤ L / 6 := by linarith [hL128, hlog2le1]
  have hlogN_ge_L3 : L / 3 ≤ Real.log (N : ℝ) := by
    have h1 : Real.log (Real.sqrt x / 2) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by positivity) hN_ge_half
    rw [Real.log_div hsqrt_pos.ne' (by norm_num), hsqrt_exp, Real.log_exp] at h1
    linarith
  have hbi_tail_eq : ∀ t ∈ Set.Icc (N : ℝ) (Real.sqrt x),
      bi t = x / (t * Real.log t * (L - Real.log t)) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1, hN_gt1]
    have htpos : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hlogt_ge : L / 3 ≤ Real.log t := by
      have h := Real.log_le_log (by linarith [hN_gt1] : 0 < (N : ℝ)) ht.1
      linarith
    have hlogt_le : Real.log t ≤ L / 2 := by
      have h := Real.log_le_log htpos ht.2
      rw [hsqrt_exp, Real.log_exp] at h
      exact h
    have hr1 : (1 : ℝ) ≤ L / Real.log t - 1 := by
      have h2 : (2 : ℝ) ≤ L / Real.log t := by
        rw [le_div_iff₀ hlogt]
        linarith
      linarith
    have hr2 : L / Real.log t - 1 ≤ 2 := by
      have h3 : L / Real.log t ≤ 3 := by
        rw [div_le_iff₀ hlogt]
        linarith
      linarith
    have hb := Buchstab578.buchstab_initial (L / Real.log t - 1) hr1 hr2
    have hne : L - Real.log t ≠ 0 := by
      linarith [hLpos]
    dsimp [bi]
    rw [hb]
    field_simp [htpos.ne', hlogt.ne', hne]
    try ring
  have hTail_pt : ∀ t ∈ Set.Icc (N : ℝ) (Real.sqrt x),
      ‖bi t‖ ≤ 16 * x / (Real.exp (L / 2) * L ^ 2) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1, hN_gt1]
    have htpos : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hlogt_ge : L / 3 ≤ Real.log t := by
      have h := Real.log_le_log (by linarith [hN_gt1] : 0 < (N : ℝ)) ht.1
      linarith
    have hlogt_le : Real.log t ≤ L / 2 := by
      have h := Real.log_le_log htpos ht.2
      rw [hsqrt_exp, Real.log_exp] at h
      exact h
    have ht_ge : Real.exp (L / 2) / 2 ≤ t := by
      rw [← hsqrt_exp]
      linarith [ht.1, hN_ge_half]
    have hlogt_ge_L4 : L / 4 ≤ Real.log t := by linarith
    have hLsub_ge : L / 2 ≤ L - Real.log t := by linarith
    have hden_ge : Real.exp (L / 2) * L ^ 2 / 16 ≤
        t * Real.log t * (L - Real.log t) := by
      have hmul : (Real.exp (L / 2) / 2) * (L / 4) * (L / 2) ≤
          t * Real.log t * (L - Real.log t) := by
        apply mul_le_mul (mul_le_mul ht_ge hlogt_ge_L4 (by positivity) (by positivity))
          hLsub_ge (by positivity) (by positivity)
      have heq : (Real.exp (L / 2) / 2) * (L / 4) * (L / 2) =
          Real.exp (L / 2) * L ^ 2 / 16 := by ring
      linarith
    rw [Real.norm_eq_abs, hbi_tail_eq t ht]
    have hval_pos : 0 < x / (t * Real.log t * (L - Real.log t)) := by
      have : 0 < L - Real.log t := by linarith [hLpos, hlogt_le]
      positivity
    rw [abs_of_pos hval_pos]
    calc x / (t * Real.log t * (L - Real.log t))
        ≤ x / (Real.exp (L / 2) * L ^ 2 / 16) :=
          div_le_div_of_nonneg_left (le_of_lt hxpos) (by positivity) hden_ge
      _ = 16 * x / (Real.exp (L / 2) * L ^ 2) := by
          field_simp [(Real.exp_pos (L / 2)).ne', hLpos.ne']
          try ring
  have hTail_pt' : ∀ t ∈ Set.uIoc (N : ℝ) (Real.sqrt x),
      ‖bi t‖ ≤ 16 * x / (Real.exp (L / 2) * L ^ 2) := by
    intro t ht
    rw [Set.uIoc_of_le hN_le] at ht
    exact hTail_pt t ⟨le_of_lt ht.1, ht.2⟩
  have hTail_bound : |∫ t in (N : ℝ)..Real.sqrt x, bi t| ≤ x / (Real.log y) ^ 2 := by
    have h1 : ‖∫ t in (N : ℝ)..Real.sqrt x, bi t‖ ≤
        (16 * x / (Real.exp (L / 2) * L ^ 2)) * |Real.sqrt x - (N : ℝ)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (f := bi) hTail_pt'
    rw [Real.norm_eq_abs] at h1
    have hlen : |Real.sqrt x - (N : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (by linarith [hN_le])]
      linarith [hsqrt_lt_N1]
    have hCtail_nn : 0 ≤ 16 * x / (Real.exp (L / 2) * L ^ 2) := by positivity
    have h2 : (16 * x / (Real.exp (L / 2) * L ^ 2)) * |Real.sqrt x - (N : ℝ)| ≤
        16 * x / (Real.exp (L / 2) * L ^ 2) := by
      calc (16 * x / (Real.exp (L / 2) * L ^ 2)) * |Real.sqrt x - (N : ℝ)|
          ≤ (16 * x / (Real.exp (L / 2) * L ^ 2)) * 1 :=
            mul_le_mul_of_nonneg_left hlen hCtail_nn
        _ = 16 * x / (Real.exp (L / 2) * L ^ 2) := by ring
    have h3 : 16 * x / (Real.exp (L / 2) * L ^ 2) ≤ x / (Real.log y) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hlog2 : (Real.log y) ^ 2 ≤ L ^ 2 / 4 := by
        have hlt : Real.log y < L / 2 := by linarith [h2logy_lt]
        nlinarith only [hlogypos, hlt]
      have hexp4 : (4 : ℝ) ≤ Real.exp (L / 2) := by
        have := Real.add_one_le_exp (L / 2)
        linarith [hL128]
      have hL2nn : 0 ≤ L ^ 2 := by positivity
      calc 16 * x * (Real.log y) ^ 2 ≤ 16 * x * (L ^ 2 / 4) := by
            apply mul_le_mul_of_nonneg_left hlog2 (by positivity)
        _ = 4 * x * L ^ 2 := by ring
        _ ≤ x * (Real.exp (L / 2) * L ^ 2) := by
            have h4 : 4 * x ≤ x * Real.exp (L / 2) := by
              have := mul_le_mul_of_nonneg_left hexp4 (le_of_lt hxpos)
              linarith
            have := mul_le_mul_of_nonneg_right h4 hL2nn
            linarith [this]
    linarith
  have hBetween_bound : ∀ q : ℝ, c / 4 ≤ q → q ≤ c →
      |∫ t in q..c, bi t| ≤ 6 * x / (Real.log y) ^ 2 := by
    intro q hq4 hqc
    have hq1 : 1 < q := by
      have : (1 : ℝ) < c / 4 := by linarith [hc_ge43]
      linarith
    have hqpos : 0 < q := by linarith
    have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
    have hq_log_pos : 0 < Real.log q := Real.log_pos hq1
    have hc_log_pos : 0 < Real.log c := by linarith [hL128, hc_log]
    have hpt : ∀ t ∈ Set.Icc q c, |bi t| ≤ x / (t * (Real.log t) ^ 2) := by
      intro t ht
      have ht1 : 1 < t := lt_of_lt_of_le hq1 ht.1
      have htpos : 0 < t := by linarith
      have hlogt : 0 < Real.log t := Real.log_pos ht1
      have hlogt_le : Real.log t ≤ L / 3 := by
        have h := Real.log_le_log htpos ht.2
        linarith [h, hc_log]
      have hr_ge : (1 : ℝ) ≤ L / Real.log t - 1 := by
        have h3 : (3 : ℝ) ≤ L / Real.log t := by
          rw [le_div_iff₀ hlogt]
          linarith [hlogt_le]
        linarith
      have hω := buchstab_abs_le_one_k7q2 (L / Real.log t - 1) hr_ge
      dsimp [bi]
      rw [abs_div, abs_mul, abs_of_pos hxpos,
        abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
      have hden : 0 ≤ t * (Real.log t) ^ 2 := by positivity
      calc x * |Buchstab578.buchstab (L / Real.log t - 1)| / (t * (Real.log t) ^ 2)
          ≤ x * 1 / (t * (Real.log t) ^ 2) := by
            apply div_le_div_of_nonneg_right ?_ hden
            exact mul_le_mul_of_nonneg_left hω (le_of_lt hxpos)
        _ = x / (t * (Real.log t) ^ 2) := by ring
    have hcont_bi : ContinuousOn bi (Set.Icc q c) :=
      hbi_cont.mono (fun t ht => by show (1 : ℝ) < t; linarith [ht.1, hq1])
    have hint_abs : IntervalIntegrable (fun t : ℝ => |bi t|) MeasureTheory.volume q c :=
      ContinuousOn.intervalIntegrable_of_Icc hqc hcont_bi.abs
    have hcont_bnd : ContinuousOn (fun t : ℝ => x / (t * (Real.log t) ^ 2)) (Set.Icc q c) := by
      refine ContinuousOn.div continuousOn_const ?_ ?_
      · refine ContinuousOn.mul continuousOn_id ?_
        refine (ContinuousOn.log continuousOn_id ?_).pow 2
        intro t ht
        show t ≠ 0
        linarith only [ht.1, hq1]
      · intro t ht
        have ht1 : 1 < t := lt_of_lt_of_le hq1 ht.1
        have hlogt : 0 < Real.log t := Real.log_pos ht1
        positivity
    have hint_bnd : IntervalIntegrable (fun t : ℝ => x / (t * (Real.log t) ^ 2))
        MeasureTheory.volume q c :=
      ContinuousOn.intervalIntegrable_of_Icc hqc hcont_bnd
    have h1 := intervalIntegral.abs_integral_le_integral_abs (f := bi)
      (μ := MeasureTheory.volume) hqc
    have h2 := intervalIntegral.integral_mono_on hqc hint_abs hint_bnd
      (fun t ht => hpt t ht)
    have hint_bnd_eq : ∫ t in q..c, x / (t * (Real.log t) ^ 2) =
        x * (1 / Real.log q - 1 / Real.log c) := by
      have hinv := integral_inv_log_pow_k7q2 (a := q) (b := c) hq1 hqc 1 (by norm_num)
      have hfun : ∫ t in q..c, x / (t * (Real.log t) ^ 2) =
          x * ∫ t in q..c, 1 / (t * (Real.log t) ^ 2) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        try ring
      rw [hfun]
      have hval : ∫ t in q..c, 1 / (t * (Real.log t) ^ 2) =
          1 / Real.log q - 1 / Real.log c := by
        simpa using hinv
      rw [hval]
      try ring
    have hlog4_le2 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith [hlog2le1]
    have hlq_ge : L / 3 - Real.log 4 ≤ Real.log q := by
      have h := Real.log_le_log (by positivity : 0 < c / 4) hq4
      rw [Real.log_div hcpos.ne' (by norm_num)] at h
      linarith [h, hc_log]
    have hdiff : 1 / Real.log q - 1 / Real.log c ≤ 12 * Real.log 4 / L ^ 2 := by
      have hdenq : 0 < L / 3 - Real.log 4 := by linarith [hL128, hlog4_le2]
      have h1 : 1 / Real.log q ≤ 1 / (L / 3 - Real.log 4) :=
        one_div_le_one_div_of_le hdenq hlq_ge
      have h2 : 1 / Real.log c = 3 / L := by
        rw [hc_log]
        field_simp [hLpos.ne']
      rw [h2]
      have hL3 : 0 < L / 3 := by linarith [hL128]
      have hstep : 1 / (L / 3 - Real.log 4) - 3 / L =
          Real.log 4 / ((L / 3) * (L / 3 - Real.log 4)) := by
        have hA : L - Real.log 4 * 3 ≠ 0 := by linarith only [hdenq]
        have hL3ne : L / 3 - Real.log 4 ≠ 0 := hdenq.ne'
        have h1 : 1 / (L / 3 - Real.log 4) = 3 / (L - Real.log 4 * 3) := by
          rw [div_eq_div_iff hL3ne hA]
          ring
        have h3 : Real.log 4 / ((L / 3) * (L / 3 - Real.log 4)) =
            9 * Real.log 4 / (L * (L - Real.log 4 * 3)) := by
          rw [div_eq_div_iff (mul_ne_zero (by linarith only [hLpos] : L / 3 ≠ 0) hL3ne)
            (mul_ne_zero hLpos.ne' hA)]
          ring
        rw [h1, h3, div_sub_div (3 : ℝ) (3 : ℝ) hA hLpos.ne']
        rw [div_eq_div_iff (mul_ne_zero hA hLpos.ne') (mul_ne_zero hLpos.ne' hA)]
        ring
      have hden_ge : (L / 3) * (L / 4) ≤ (L / 3) * (L / 3 - Real.log 4) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hL3)
        linarith [hL128, hlog4_le2]
      have hlog4pos : 0 ≤ Real.log 4 := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 4)
        linarith
      have hcalc : Real.log 4 / ((L / 3) * (L / 3 - Real.log 4)) ≤
          12 * Real.log 4 / L ^ 2 := by
        calc Real.log 4 / ((L / 3) * (L / 3 - Real.log 4))
            ≤ Real.log 4 / ((L / 3) * (L / 4)) :=
              div_le_div_of_nonneg_left hlog4pos (by positivity) hden_ge
          _ = 12 * Real.log 4 / L ^ 2 := by
              field_simp [hLpos.ne']
              try ring
      linarith [h1, hstep, hcalc]
    have hlog2 : (Real.log y) ^ 2 ≤ L ^ 2 / 4 := by
      have hlt : Real.log y < L / 2 := by linarith [h2logy_lt]
      nlinarith only [hlogypos, hlt]
    have harith : 12 * Real.log 4 / L ^ 2 ≤ 6 / (Real.log y) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hlog4_le2, hlog2, hLpos]
    calc |∫ t in q..c, bi t|
        ≤ ∫ t in q..c, |bi t| := h1
      _ ≤ ∫ t in q..c, x / (t * (Real.log t) ^ 2) := h2
      _ = x * (1 / Real.log q - 1 / Real.log c) := hint_bnd_eq
      _ ≤ x * (12 * Real.log 4 / L ^ 2) := by
          apply mul_le_mul_of_nonneg_left hdiff (le_of_lt hxpos)
      _ = 12 * Real.log 4 * x / L ^ 2 := by ring
      _ ≤ 6 * x / (Real.log y) ^ 2 := by
          have hx0 : 0 ≤ x := le_of_lt hxpos
          calc 12 * Real.log 4 * x / L ^ 2 = x * (12 * Real.log 4 / L ^ 2) := by ring
            _ ≤ x * (6 / (Real.log y) ^ 2) := mul_le_mul_of_nonneg_left harith hx0
            _ = 6 * x / (Real.log y) ^ 2 := by ring
  have hMid_bound : ∀ S : Finset ℕ, S ⊆ (Finset.Ioc M1 M).filter Nat.Prime →
      |∑ p ∈ S, Bterm p| ≤ 32 * x / (Real.log y) ^ 2 := by
    intro S hS
    have hpw0 : ∀ k : ℕ, 0 ≤ LeanLab.BHP1997.Decomp132.primeWeight k := by
      intro k
      simp only [LeanLab.BHP1997.Decomp132.primeWeight]
      split_ifs <;> norm_num
    have hcard_le : (S.card : ℝ) ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
      have hsub : S ⊆ (Finset.Ioc 0 M).filter Nat.Prime := by
        intro p hp
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp (hS hp)
        obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hpI
        have hp0 : 0 < p := by
          have h2 := hpp.two_le
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp0, hpb⟩, hpp⟩
      have hcardS : (S.card : ℝ) =
          ∑ p ∈ S, LeanLab.BHP1997.Decomp132.primeWeight p := by
        have hft : S.filter Nat.Prime = S :=
          Finset.filter_true_of_mem (fun p hp => (Finset.mem_filter.mp (hS hp)).2)
        rw [sum_primeWeight_eq_card_k7q2 S, hft]
      rw [hcardS]
      calc ∑ p ∈ S, LeanLab.BHP1997.Decomp132.primeWeight p
          ≤ ∑ m ∈ Finset.Ioc 0 M, LeanLab.BHP1997.Decomp132.primeWeight m :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (hsub.trans (Finset.filter_subset Nat.Prime (Finset.Ioc 0 M)))
              (fun m hm hnot => hpw0 m)
        _ ≤ 2 * (M : ℝ) / Real.log (M : ℝ) := by
            have h := hTpi (M : ℝ) hTpi_le_M
            simpa [Nat.floor_natCast] using h
    have hterm : ∀ p ∈ S, |Bterm p| ≤ 16 * x / (c * L) := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp (hS hp)
      obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hpI
      have hp2 : 2 ≤ p := hpp.two_le
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      have hp_ge : c / 4 ≤ (p : ℝ) := by
        have h1 : (M1 : ℝ) < (p : ℝ) := by exact_mod_cast hpa
        linarith [hM1_ge_c4]
      have hp_le : (p : ℝ) ≤ c := le_trans (by exact_mod_cast hpb) hMc
      have hlog4_le2 : Real.log 4 ≤ 2 := by
        have h4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        linarith [hlog2le1]
      have hlogp_ge : L / 4 ≤ Real.log (p : ℝ) := by
        have h := Real.log_le_log (by positivity : 0 < c / 4) hp_ge
        rw [Real.log_div hcpos.ne' (by norm_num)] at h
        have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
        linarith [h, hc_log, hL128, hlog4_le2]
      have hlogp_le : Real.log (p : ℝ) ≤ L / 3 := by
        have h := Real.log_le_log hppos hp_le
        have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
        linarith [h, hc_log]
      have hr_ge : (1 : ℝ) ≤ L / Real.log (p : ℝ) - 1 := by
        have h3 : (3 : ℝ) ≤ L / Real.log (p : ℝ) := by
          rw [le_div_iff₀ hplog]
          linarith [hlogp_le]
        linarith
      have hω := buchstab_abs_le_one_k7q2 (L / Real.log (p : ℝ) - 1) hr_ge
      dsimp [Bterm]
      rw [abs_div, abs_mul, abs_of_pos hxpos,
        abs_of_pos (by positivity : 0 < (p : ℝ) * Real.log (p : ℝ))]
      have hden : 0 ≤ (p : ℝ) * Real.log (p : ℝ) := by positivity
      calc x * |Buchstab578.buchstab (L / Real.log (p : ℝ) - 1)| /
            ((p : ℝ) * Real.log (p : ℝ))
          ≤ x * 1 / ((p : ℝ) * Real.log (p : ℝ)) := by
            apply div_le_div_of_nonneg_right ?_ hden
            exact mul_le_mul_of_nonneg_left hω (le_of_lt hxpos)
        _ = x / ((p : ℝ) * Real.log (p : ℝ)) := by ring
        _ ≤ 16 * x / (c * L) := by
            have hden_ge : c * L / 16 ≤ (p : ℝ) * Real.log (p : ℝ) := by
              have h1 : (c / 4) * (L / 4) ≤ (p : ℝ) * Real.log (p : ℝ) :=
                mul_le_mul hp_ge hlogp_ge (by linarith [hL128]) (by positivity)
              have heq : (c / 4) * (L / 4) = c * L / 16 := by ring
              linarith [h1, heq]
            calc x / ((p : ℝ) * Real.log (p : ℝ))
                ≤ x / (c * L / 16) :=
                  div_le_div_of_nonneg_left (le_of_lt hxpos) (by positivity) hden_ge
              _ = 16 * x / (c * L) := by
                  field_simp [hcpos.ne', hLpos.ne']
                  try ring
    have hsumabs : |∑ p ∈ S, Bterm p| ≤ ∑ p ∈ S, |Bterm p| :=
      Finset.abs_sum_le_sum_abs _ _
    have hsumle : ∑ p ∈ S, |Bterm p| ≤ ∑ p ∈ S, (16 * x / (c * L)) :=
      Finset.sum_le_sum (fun p hp => hterm p hp)
    have hsumcard : ∑ p ∈ S, (16 * x / (c * L)) =
        (S.card : ℝ) * (16 * x / (c * L)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le2 : (S.card : ℝ) ≤ 8 * c / L := by
      have h1 : 2 * (M : ℝ) / Real.log (M : ℝ) ≤ 2 * (M : ℝ) / (L / 4) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact hlogM_ge_L4
      have h2 : 2 * (M : ℝ) / (L / 4) ≤ 2 * c / (L / 4) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hMc (by norm_num)
        · positivity
      have h3 : 2 * c / (L / 4) = 8 * c / L := by
        field_simp [hLpos.ne']
        try ring
      linarith [hcard_le, h1, h2, h3]
    have hcard_bound : (S.card : ℝ) * (16 * x / (c * L)) ≤
        (8 * c / L) * (16 * x / (c * L)) := by
      apply mul_le_mul_of_nonneg_right hcard_le2
      positivity
    have hfinal : (8 * c / L) * (16 * x / (c * L)) ≤
        32 * x / (Real.log y) ^ 2 := by
      have heq : (8 * c / L) * (16 * x / (c * L)) = 128 * x / L ^ 2 := by
        field_simp [hcpos.ne', hLpos.ne']
        try ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hlog2 : (Real.log y) ^ 2 ≤ L ^ 2 / 4 := by
        have hlt : Real.log y < L / 2 := by linarith [h2logy_lt]
        nlinarith only [hlogypos, hlt]
      nlinarith only [hlog2, hLpos, hxpos]
    linarith [hsumabs, hsumle, hsumcard, hcard_bound, hfinal]
  have hHigh_bound : ∀ (hyc : y ≤ c),
      |(∑ p ∈ Fset.filter (fun p => ¬ p ≤ M), Bterm p) -
        ∫ t in c..(N : ℝ), bi t| ≤ 9 * Cu * x / (Real.log y) ^ 2 := by
    intro hyc
    have hFhigh_eq : Fset.filter (fun p => ¬ p ≤ M) =
        (Finset.Ioc M N).filter Nat.Prime := by
      ext p
      simp only [Fset, Finset.mem_filter, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨hp0, hpN⟩, hpp, hyp⟩, hpM⟩
        have hpM' : M < p := by omega
        exact ⟨⟨hpM', hpN⟩, hpp⟩
      · rintro ⟨⟨hpM', hpN⟩, hpp⟩
        refine ⟨⟨⟨?_, hpN⟩, hpp, ?_⟩, ?_⟩
        · have hp2 := hpp.two_le
          omega
        · have hMp : (M : ℝ) < (p : ℝ) := by exact_mod_cast hpM'
          have hM1 : (M : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ p)
          linarith [hc_lt_M1]
        · omega
    let gH : ℕ → ℝ := fun k =>
      x / ((k : ℝ) * (Real.log x - Real.log (k : ℝ)))
    have hterm_eq : ∀ p ∈ (Finset.Ioc M N).filter Nat.Prime, Bterm p = gH p := by
      intro p hp
      obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hpI
      have hp2 : 2 ≤ p := hpp.two_le
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
      have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      have hp_gt_c : c < (p : ℝ) := by
        have h1 : (M : ℝ) < (p : ℝ) := by exact_mod_cast hpa
        have h2 : (M : ℝ) + 1 ≤ (p : ℝ) := by
          have h : M + 1 ≤ p := Nat.succ_le_of_lt hpa
          exact_mod_cast h
        linarith only [hc_lt_M1, h2]
      have hp_le_sqrt : (p : ℝ) ≤ Real.sqrt x :=
        le_trans (by exact_mod_cast hpb) hN_le
      have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
      have hlogp_gt : L / 3 < Real.log (p : ℝ) := by
        have h := Real.log_lt_log hcpos hp_gt_c
        linarith [h, hc_log]
      have hlogp_le : Real.log (p : ℝ) ≤ L / 2 := by
        have h := Real.log_le_log hppos hp_le_sqrt
        rw [hsqrt_exp, Real.log_exp] at h
        exact h
      have hr1 : (1 : ℝ) ≤ L / Real.log (p : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ L / Real.log (p : ℝ) := by
          rw [le_div_iff₀ hplog]
          linarith [hlogp_le]
        linarith
      have hr2 : L / Real.log (p : ℝ) - 1 ≤ 2 := by
        have h3 : L / Real.log (p : ℝ) ≤ 3 := by
          rw [div_le_iff₀ hplog]
          linarith [hlogp_gt]
        linarith
      have hb := Buchstab578.buchstab_initial (L / Real.log (p : ℝ) - 1) hr1 hr2
      have hne : L - Real.log (p : ℝ) ≠ 0 := by linarith [hLpos, hlogp_le]
      dsimp [Bterm, gH]
      rw [hb]
      have hne' : Real.log x - Real.log (p : ℝ) ≠ 0 := by simpa [L] using hne
      rw [show L = Real.log x from rfl]
      field_simp [hppos.ne', hplog.ne', hne']
      try ring
    have hsum_eq : (∑ p ∈ Fset.filter (fun p => ¬ p ≤ M), Bterm p) =
        ∑ k ∈ Finset.Ioc M N, gH k * LeanLab.BHP1997.Decomp132.primeWeight k := by
      rw [hFhigh_eq]
      have h1 : (∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, Bterm p) =
          ∑ p ∈ (Finset.Ioc M N).filter Nat.Prime, gH p :=
        Finset.sum_congr rfl hterm_eq
      rw [h1]
      exact (sum_filter_prime_mul_q5t3 (s := Finset.Ioc M N) (g := gH)).symm
    have hint_eq : ∫ t in c..(N : ℝ), bi t =
        ∫ t in c..(N : ℝ), x / (t * (Real.log x - Real.log t) * Real.log t) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hc_le_N] at ht
      have ht1 : 1 < t := by linarith [ht.1, hc_ge43]
      have htpos : 0 < t := by linarith
      have hlogt : 0 < Real.log t := Real.log_pos ht1
      have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
      have hlogt_ge : L / 3 ≤ Real.log t := by
        have h := Real.log_le_log hcpos ht.1
        linarith [h, hc_log]
      have hlogt_le : Real.log t ≤ L / 2 := by
        have h1 : Real.log t ≤ Real.log (N : ℝ) := Real.log_le_log htpos ht.2
        have h2 : Real.log (N : ℝ) ≤ Real.log (Real.sqrt x) :=
          Real.log_le_log (lt_trans zero_lt_one hN_gt1) hN_le
        rw [hsqrt_exp, Real.log_exp] at h2
        linarith only [h1, h2]
      have hr1 : (1 : ℝ) ≤ L / Real.log t - 1 := by
        have h2 : (2 : ℝ) ≤ L / Real.log t := by
          rw [le_div_iff₀ hlogt]; linarith [hlogt_le]
        linarith
      have hr2 : L / Real.log t - 1 ≤ 2 := by
        have h3 : L / Real.log t ≤ 3 := by
          rw [div_le_iff₀ hlogt]; linarith [hlogt_ge]
        linarith
      have hb := Buchstab578.buchstab_initial (L / Real.log t - 1) hr1 hr2
      have hne : L - Real.log t ≠ 0 := by linarith [hLpos, hlogt_le]
      dsimp [bi]
      rw [hb]
      have hne' : Real.log x - Real.log t ≠ 0 := by simpa [L] using hne
      rw [show L = Real.log x from rfl]
      field_simp [htpos.ne', hlogt.ne', hne']
      try ring
    have hCu_app := hCu x c (N : ℝ) hTu_x (by linarith [hc_ge43] : (2 : ℝ) ≤ c)
      hc_le_N hN_le le_rfl
    have hsum_floor : (∑ k ∈ Finset.Ioc ⌊c⌋₊ ⌊(N : ℝ)⌋₊,
        (x / ((k : ℝ) * (Real.log x - Real.log (k : ℝ)))) *
          LeanLab.BHP1997.Decomp132.primeWeight k) =
        ∑ k ∈ Finset.Ioc M N, gH k * LeanLab.BHP1997.Decomp132.primeWeight k := by
      have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
      simp only [hfloor]
      rfl
    rw [hsum_eq, hint_eq]
    have hlogcbound : Cu * x / (Real.log c) ^ 2 ≤ 9 * Cu * x / (Real.log y) ^ 2 := by
      have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
      have hL_ge_logy : Real.log y ≤ L := by
        have := Real.log_le_log hypos hy_le_x
        dsimp [L]
        linarith
      have hL2 : (Real.log y) ^ 2 ≤ L ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlogypos) hL_ge_logy 2
      have hCu_x0 : 0 ≤ Cu * x := mul_nonneg hCu0 (le_of_lt hxpos)
      rw [hc_log]
      have h1 : Cu * x / (L / 3) ^ 2 = 9 * Cu * x / L ^ 2 := by
        field_simp [hLpos.ne']
        try ring
      rw [h1]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hL2
    have hCu_app' : |(∑ k ∈ Finset.Ioc M N, gH k *
          LeanLab.BHP1997.Decomp132.primeWeight k) -
        ∫ t in c..(N : ℝ), x / (t * (Real.log x - Real.log t) * Real.log t)| ≤
        Cu * x / (Real.log c) ^ 2 := by
      simpa [hsum_floor] using hCu_app
    exact le_trans hCu_app' hlogcbound
  have hP_nonneg : 0 ≤ ∑ p ∈ Fset, Pterm p := by
    apply Finset.sum_nonneg
    intro p hp
    obtain ⟨_, hpprime, _⟩ := Finset.mem_filter.mp hp
    have hp2 : 2 ≤ p := hpprime.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    dsimp [Pterm]
    positivity
  have hP_sum_le : ∑ p ∈ Fset, Pterm p ≤ 4 * x / (Real.log y) ^ 2 := by
    by_cases hyN : y ≤ (N : ℝ)
    · have h := hTpl N y hTpl_y hyN
      have hN2 : ((N : ℝ)) ^ 2 ≤ x := by
        have h1 : (N : ℝ) ^ 2 ≤ Real.sqrt x ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hN_pos) hN_le 2
        have h2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
        linarith
      have hstep : 4 * ((N : ℝ)) ^ 2 / (Real.log y) ^ 2 ≤ 4 * x / (Real.log y) ^ 2 := by
        apply div_le_div_of_nonneg_right
        · linarith [hN2]
        · positivity
      exact le_trans h hstep
    · have hFempty : Fset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨hpI, hpp, hyp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp0, hpN'⟩ := Finset.mem_Ioc.mp hpI
        have hpNr : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN'
        linarith
      rw [hFempty, Finset.sum_empty]
      have hpos : 0 < 4 * x / (Real.log y) ^ 2 := by positivity
      linarith
  have hYZ_bound : |y / Real.log y - Z / Real.log Z| ≤ 2 * x / (Real.log y) ^ 2 := by
    have h1 := hylog_bound
    have h2 := hZlog_bound
    have hy_nn : 0 ≤ y / Real.log y := by positivity
    have hZ_nn : 0 ≤ Z / Real.log Z := by positivity
    calc |y / Real.log y - Z / Real.log Z|
        ≤ |y / Real.log y| + |Z / Real.log Z| := abs_sub _ _
      _ = y / Real.log y + Z / Real.log Z := by
          rw [abs_of_nonneg hy_nn, abs_of_nonneg hZ_nn]
      _ ≤ x / (Real.log y) ^ 2 + x / (Real.log y) ^ 2 := add_le_add h1 h2
      _ = 2 * x / (Real.log y) ^ 2 := by ring
  have hBterm_mid_formula : ∀ p : ℕ, p.Prime → c < (p : ℝ) → (p : ℝ) ≤ Real.sqrt x →
      Bterm p = x / ((p : ℝ) * (L - Real.log (p : ℝ))) := by
    intro p hpp hp_gt_c hp_le_sqrt
    have hp2 : 2 ≤ p := hpp.two_le
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
    have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
    have hlogp_gt : L / 3 < Real.log (p : ℝ) := by
      have h := Real.log_lt_log hcpos hp_gt_c
      linarith [h, hc_log]
    have hlogp_le : Real.log (p : ℝ) ≤ L / 2 := by
      have h := Real.log_le_log hppos hp_le_sqrt
      rw [hsqrt_exp, Real.log_exp] at h
      exact h
    have hr1 : (1 : ℝ) ≤ L / Real.log (p : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ L / Real.log (p : ℝ) := by
        rw [le_div_iff₀ hplog]
        linarith [hlogp_le]
      linarith
    have hr2 : L / Real.log (p : ℝ) - 1 ≤ 2 := by
      have h3 : L / Real.log (p : ℝ) ≤ 3 := by
        rw [div_le_iff₀ hplog]
        linarith [hlogp_gt]
      linarith
    have hb := Buchstab578.buchstab_initial (L / Real.log (p : ℝ) - 1) hr1 hr2
    have hne : L - Real.log (p : ℝ) ≠ 0 := by linarith [hLpos, hlogp_le]
    dsimp [Bterm]
    rw [hb]
    field_simp [hppos.ne', hplog.ne', hne]
    try ring
  have hlogy_le_half : Real.log y ≤ y / 2 := by
    have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hypos)
    have h2 : Real.log y = 2 * Real.log (Real.sqrt y) := by
      rw [show y = Real.sqrt y ^ 2 by exact (Real.sq_sqrt (le_of_lt hypos)).symm,
        Real.log_pow]
      norm_num
    have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (le_of_lt hypos)
    have h3 : (0 : ℝ) ≤ (Real.sqrt y - 2) ^ 2 := sq_nonneg _
    nlinarith only [h1, h2, h3, hsq]
  let Flow : Finset ℕ := Fset.filter (fun p : ℕ => p ≤ M)
  let FlowLow : Finset ℕ := Flow.filter (fun p : ℕ => p ≤ M1)
  let Fmid : Finset ℕ := Flow.filter (fun p : ℕ => ¬ p ≤ M1)
  let Fhigh : Finset ℕ := Fset.filter (fun p : ℕ => ¬ p ≤ M)
  have hFset_split : ∑ p ∈ Fset, Bterm p =
      (∑ p ∈ FlowLow, Bterm p) + (∑ p ∈ Fmid, Bterm p) + (∑ p ∈ Fhigh, Bterm p) := by
    have h1 : (∑ p ∈ Flow, Bterm p) + (∑ p ∈ Fhigh, Bterm p) = ∑ p ∈ Fset, Bterm p := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Fset)
        (p := fun p : ℕ => p ≤ M) (f := Bterm)
      simpa [Flow, Fhigh] using h
    have h2 : (∑ p ∈ FlowLow, Bterm p) + (∑ p ∈ Fmid, Bterm p) = ∑ p ∈ Flow, Bterm p := by
      have h := Finset.sum_filter_add_sum_filter_not (s := Flow)
        (p := fun p : ℕ => p ≤ M1) (f := Bterm)
      simpa [FlowLow, Fmid] using h
    linarith
  have hFmid_sub : Fmid ⊆ (Finset.Ioc M1 M).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpFlow, hpnotM1⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpFset, hpM⟩ := Finset.mem_filter.mp hpFlow
    obtain ⟨hpI, hpp, hyp⟩ := Finset.mem_filter.mp hpFset
    obtain ⟨hp0, hpN⟩ := Finset.mem_Ioc.mp hpI
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpM⟩, hpp⟩
  have hfinish : ∀ K : ℝ, |(∑ p ∈ Fset, Bterm p) - Jval| ≤ K * x / (Real.log y) ^ 2 →
      K + 6 ≤ D →
      |((x / Real.log x) - Z / Real.log Z) +
          (∑ p ∈ Fset,
            ((x / (p : ℝ)) * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) - (p : ℝ)) /
              Real.log (p : ℝ)) -
          Tgt| ≤ D * x / (Real.log y) ^ 2 := by
    intro K hK hKD
    have h1 : ((x / Real.log x) - Z / Real.log Z) +
          (∑ p ∈ Fset,
            ((x / (p : ℝ)) * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) - (p : ℝ)) /
              Real.log (p : ℝ)) - Tgt =
        ((∑ p ∈ Fset, Bterm p) - Jval) + (y / Real.log y - Z / Real.log Z) -
          ∑ p ∈ Fset, Pterm p := hdecomp
    rw [h1]
    have htri : |((∑ p ∈ Fset, Bterm p) - Jval) +
          (y / Real.log y - Z / Real.log Z) - ∑ p ∈ Fset, Pterm p| ≤
        |(∑ p ∈ Fset, Bterm p) - Jval| + |y / Real.log y - Z / Real.log Z| +
          |∑ p ∈ Fset, Pterm p| := by
      have ha := abs_sub (((∑ p ∈ Fset, Bterm p) - Jval) +
          (y / Real.log y - Z / Real.log Z)) (∑ p ∈ Fset, Pterm p)
      have hb := abs_add_le ((∑ p ∈ Fset, Bterm p) - Jval)
          (y / Real.log y - Z / Real.log Z)
      linarith
    have hPabs : |∑ p ∈ Fset, Pterm p| = ∑ p ∈ Fset, Pterm p := abs_of_nonneg hP_nonneg
    have hPabs_le : |∑ p ∈ Fset, Pterm p| ≤ 4 * x / (Real.log y) ^ 2 := by
      rw [hPabs]; exact hP_sum_le
    have hsum : K * x / (Real.log y) ^ 2 + 2 * x / (Real.log y) ^ 2 +
        4 * x / (Real.log y) ^ 2 = (K + 6) * x / (Real.log y) ^ 2 := by ring
    calc |((∑ p ∈ Fset, Bterm p) - Jval) +
          (y / Real.log y - Z / Real.log Z) - ∑ p ∈ Fset, Pterm p|
        ≤ |(∑ p ∈ Fset, Bterm p) - Jval| + |y / Real.log y - Z / Real.log Z| +
          |∑ p ∈ Fset, Pterm p| := htri
      _ ≤ K * x / (Real.log y) ^ 2 + 2 * x / (Real.log y) ^ 2 +
          4 * x / (Real.log y) ^ 2 := by
            linarith only [hK, hYZ_bound, hPabs_le]
      _ = (K + 6) * x / (Real.log y) ^ 2 := hsum
      _ ≤ D * x / (Real.log y) ^ 2 := by
            apply div_le_div_of_nonneg_right
            · exact mul_le_mul_of_nonneg_right hKD (le_of_lt hxpos)
            · positivity
  show |((x / Real.log x) - Z / Real.log Z) +
      (∑ p ∈ Fset,
        ((x / (p : ℝ)) * Buchstab578.buchstab (L / Real.log (p : ℝ) - 1) - (p : ℝ)) /
          Real.log (p : ℝ)) -
      Tgt| ≤ D * x / (Real.log y) ^ 2
  by_cases hyN : y ≤ (N : ℝ)
  · by_cases hyc : y ≤ c
    · by_cases hyM1 : y ≤ (M1 : ℝ)
      · -- Case A: y <= M1
        have hFlowLow_eq : FlowLow =
            (Finset.Ioc 0 M1).filter (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ)) := by
          ext p
          simp only [FlowLow, Flow, Fset, Finset.mem_filter, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨⟨⟨hp0, hpN⟩, hpp, hyp⟩, hpM⟩, hpM1⟩
            exact ⟨⟨hp0, hpM1⟩, hpp, hyp⟩
          · rintro ⟨⟨hp0, hpM1⟩, hpp, hyp⟩
            exact ⟨⟨⟨⟨hp0, le_trans hpM1 hM1_le_N⟩, hpp, hyp⟩,
              le_trans hpM1 hM1_le_M⟩, hpM1⟩
        have hLower := hCl x y (M1 : ℝ) hTl_x hTl_y hyM1 hlogM1_le
        have hLower' : |(∑ p ∈ FlowLow, Bterm p) -
            ∫ t in y..(M1 : ℝ), bi t| ≤ Cl * x / (Real.log y) ^ 2 := by
          have hfloor : ⌊(M1 : ℝ)⌋₊ = M1 := Nat.floor_natCast M1
          rw [hfloor] at hLower
          simpa [hFlowLow_eq, Bterm, bi, L] using hLower
        have hMidA : |∑ p ∈ Fmid, Bterm p| ≤ 32 * x / (Real.log y) ^ 2 :=
          hMid_bound Fmid hFmid_sub
        have hHighA := hHigh_bound hyc
        have hM1_le_c : (M1 : ℝ) ≤ c :=
          le_trans hM1c (by linarith [hcpos])
        have hM1_gt1 : (1 : ℝ) < (M1 : ℝ) := by
          have : (2 : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hM1_ge2
          linarith
        have hc_gt1 : (1 : ℝ) < c := by linarith [hc_ge43]
        have hBetA : |∫ t in (M1 : ℝ)..c, bi t| ≤ 6 * x / (Real.log y) ^ 2 :=
          hBetween_bound (M1 : ℝ) hM1_ge_c4 hM1_le_c
        have hA1 := intervalIntegral.integral_add_adjacent_intervals
          (hbi_int y (M1 : ℝ) hy1 hyM1) (hbi_int (M1 : ℝ) c hM1_gt1 hM1_le_c)
        have hyc_le : y ≤ c := hyc
        have hA2 := intervalIntegral.integral_add_adjacent_intervals
          (hbi_int y c hy1 hyc_le) (hbi_int c (N : ℝ) hc_gt1 hc_le_N)
        have hA3 := intervalIntegral.integral_add_adjacent_intervals
          (hbi_int y (N : ℝ) hy1 hyN) (hbi_int (N : ℝ) (Real.sqrt x) hN_gt1 hN_le)
        rw [hJval_int] at hA3
        have hsplit_int : Jval = (∫ t in y..(M1 : ℝ), bi t) +
            (∫ t in (M1 : ℝ)..c, bi t) + (∫ t in c..(N : ℝ), bi t) +
            (∫ t in (N : ℝ)..Real.sqrt x, bi t) := by
          linarith [hA1, hA2, hA3]
        have hDiff_eq : (∑ p ∈ Fset, Bterm p) - Jval =
            ((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t) +
            (∑ p ∈ Fmid, Bterm p) +
            ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
            (∫ t in (M1 : ℝ)..c, bi t) -
            (∫ t in (N : ℝ)..Real.sqrt x, bi t) := by
          rw [hFset_split]
          linarith [hsplit_int]
        have hSumJ_A : |(∑ p ∈ Fset, Bterm p) - Jval| ≤
            (Cl + 9 * Cu + 39) * x / (Real.log y) ^ 2 := by
          rw [hDiff_eq]
          have htri : |((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t) +
                (∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
                (∫ t in (M1 : ℝ)..c, bi t) -
                (∫ t in (N : ℝ)..Real.sqrt x, bi t)| ≤
              |(∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t| +
              |∑ p ∈ Fmid, Bterm p| +
              |(∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t| +
              |∫ t in (M1 : ℝ)..c, bi t| +
              |∫ t in (N : ℝ)..Real.sqrt x, bi t| := by
            have ha := abs_sub
              (((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t) +
                (∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
                (∫ t in (M1 : ℝ)..c, bi t))
              (∫ t in (N : ℝ)..Real.sqrt x, bi t)
            have hb := abs_sub
              (((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t) +
                (∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t))
              (∫ t in (M1 : ℝ)..c, bi t)
            have hc := abs_add_le
              (((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t) +
                (∑ p ∈ Fmid, Bterm p))
              ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t)
            have hd := abs_add_le
              ((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t)
              (∑ p ∈ Fmid, Bterm p)
            linarith
          calc |((∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t) +
                (∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
                (∫ t in (M1 : ℝ)..c, bi t) -
                (∫ t in (N : ℝ)..Real.sqrt x, bi t)|
              ≤ |(∑ p ∈ FlowLow, Bterm p) - ∫ t in y..(M1 : ℝ), bi t| +
                |∑ p ∈ Fmid, Bterm p| +
                |(∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t| +
                |∫ t in (M1 : ℝ)..c, bi t| +
                |∫ t in (N : ℝ)..Real.sqrt x, bi t| := htri
            _ ≤ Cl * x / (Real.log y) ^ 2 + 32 * x / (Real.log y) ^ 2 +
                9 * Cu * x / (Real.log y) ^ 2 + 6 * x / (Real.log y) ^ 2 +
                x / (Real.log y) ^ 2 := by
                  linarith [hLower', hMidA, hHighA, hBetA, hTail_bound]
            _ = (Cl + 9 * Cu + 39) * x / (Real.log y) ^ 2 := by ring
        have hKD : Cl + 9 * Cu + 39 + 6 ≤ D := by
          dsimp [D]
          nlinarith only [hCu0, hCl0]
        exact hfinish (Cl + 9 * Cu + 39) hSumJ_A hKD
      · -- Case B: y <= c and y > M1
        have hyM1' : (M1 : ℝ) < y := lt_of_not_ge hyM1
        have hFlowLow_empty : FlowLow = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpFlow, hpM1⟩ := Finset.mem_filter.mp hp
          obtain ⟨hpFset, _⟩ := Finset.mem_filter.mp hpFlow
          obtain ⟨_, _, hyp⟩ := Finset.mem_filter.mp hpFset
          have hpR : (p : ℝ) ≤ (M1 : ℝ) := by exact_mod_cast hpM1
          linarith
        have hMidB : |∑ p ∈ Fmid, Bterm p| ≤ 32 * x / (Real.log y) ^ 2 :=
          hMid_bound Fmid hFmid_sub
        have hHighB := hHigh_bound hyc
        have hc_gt1 : (1 : ℝ) < c := by linarith [hc_ge43]
        have hyc_le : y ≤ c := hyc
        have hBetB : |∫ t in y..c, bi t| ≤ 6 * x / (Real.log y) ^ 2 := by
          apply hBetween_bound y
          · exact le_trans hM1_ge_c4 (le_of_lt hyM1')
          · exact hyc
        have hA1 := intervalIntegral.integral_add_adjacent_intervals
          (hbi_int y c hy1 hyc_le) (hbi_int c (N : ℝ) hc_gt1 hc_le_N)
        have hA2 := intervalIntegral.integral_add_adjacent_intervals
          (hbi_int y (N : ℝ) hy1 hyN) (hbi_int (N : ℝ) (Real.sqrt x) hN_gt1 hN_le)
        rw [hJval_int] at hA2
        have hsplit_int : Jval = (∫ t in y..c, bi t) +
            (∫ t in c..(N : ℝ), bi t) + (∫ t in (N : ℝ)..Real.sqrt x, bi t) := by
          linarith [hA1, hA2]
        have hDiff_eq : (∑ p ∈ Fset, Bterm p) - Jval =
            (∑ p ∈ Fmid, Bterm p) +
            ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
            (∫ t in y..c, bi t) -
            (∫ t in (N : ℝ)..Real.sqrt x, bi t) := by
          rw [hFset_split, hFlowLow_empty]
          simp only [Finset.sum_empty, zero_add]
          linarith [hsplit_int]
        have hSumJ_B : |(∑ p ∈ Fset, Bterm p) - Jval| ≤
            (9 * Cu + 39) * x / (Real.log y) ^ 2 := by
          rw [hDiff_eq]
          have htri : |(∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
                (∫ t in y..c, bi t) -
                (∫ t in (N : ℝ)..Real.sqrt x, bi t)| ≤
              |∑ p ∈ Fmid, Bterm p| +
              |(∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t| +
              |∫ t in y..c, bi t| +
              |∫ t in (N : ℝ)..Real.sqrt x, bi t| := by
            have ha := abs_sub
              ((∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
                (∫ t in y..c, bi t))
              (∫ t in (N : ℝ)..Real.sqrt x, bi t)
            have hb := abs_sub
              ((∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t))
              (∫ t in y..c, bi t)
            have hc := abs_add_le (∑ p ∈ Fmid, Bterm p)
              ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t)
            linarith
          calc |(∑ p ∈ Fmid, Bterm p) +
                ((∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t) -
                (∫ t in y..c, bi t) -
                (∫ t in (N : ℝ)..Real.sqrt x, bi t)|
              ≤ |∑ p ∈ Fmid, Bterm p| +
                |(∑ p ∈ Fhigh, Bterm p) - ∫ t in c..(N : ℝ), bi t| +
                |∫ t in y..c, bi t| +
                |∫ t in (N : ℝ)..Real.sqrt x, bi t| := htri
            _ ≤ 32 * x / (Real.log y) ^ 2 + 9 * Cu * x / (Real.log y) ^ 2 +
                6 * x / (Real.log y) ^ 2 + x / (Real.log y) ^ 2 := by
                  linarith [hMidB, hHighB, hBetB, hTail_bound]
            _ = (9 * Cu + 39) * x / (Real.log y) ^ 2 := by ring
        have hKD : 9 * Cu + 39 + 6 ≤ D := by
          dsimp [D]
          nlinarith only [hCu0, hCl0]
        exact hfinish (9 * Cu + 39) hSumJ_B hKD
    · -- Case C: c < y <= N
      have hcy : c < y := lt_of_not_ge hyc
      let Sy : Finset ℕ := (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime
      have hSy_sub : Sy ⊆ Fset := by
        intro p hp
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpy, hpN⟩ := Finset.mem_Ioc.mp hpI
        have hp2 := hpp.two_le
        have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
        have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_of_lt hypos)
        have hlt : (⌊y⌋₊ : ℝ) < (p : ℝ) := by exact_mod_cast hpy
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hpN⟩, hpp, ?_⟩
        have hlt_y : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
        have hsucc : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
          have h : (⌊y⌋₊ : ℕ) + 1 ≤ p := Nat.succ_le_of_lt hpy
          exact_mod_cast h
        linarith only [hlt_y, hsucc]
      have hFset_sdiff : Fset \ Sy ⊆ ({⌊y⌋₊} : Finset ℕ) := by
        intro p hp
        rw [Finset.mem_sdiff] at hp
        obtain ⟨hpF, hpnotSy⟩ := hp
        obtain ⟨hpI, hpp, hyp⟩ := Finset.mem_filter.mp hpF
        obtain ⟨hp0, hpN'⟩ := Finset.mem_Ioc.mp hpI
        have hnot : ¬ ((⌊y⌋₊ : ℕ) < p ∧ p ≤ N) := by
          intro h
          exact hpnotSy (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr h, hpp⟩)
        have hle_floor : p ≤ ⌊y⌋₊ := by omega
        have hpR : (p : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hle_floor
        have hfloor_le : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (le_of_lt hypos)
        have hypR : y ≤ (p : ℝ) := hyp
        have hpeq : p = ⌊y⌋₊ := by
          have : (p : ℝ) = (⌊y⌋₊ : ℝ) := by linarith
          exact_mod_cast this
        simp [hpeq]
      have hdiffC : |(∑ p ∈ Fset, Bterm p) - (∑ p ∈ Sy, Bterm p)| ≤ |Bterm ⌊y⌋₊| := by
        have hsumdiff : (∑ p ∈ Fset, Bterm p) - (∑ p ∈ Sy, Bterm p) =
            ∑ p ∈ Fset \ Sy, Bterm p := by
          have h := Finset.sum_sdiff hSy_sub (f := Bterm)
          linarith
        rw [hsumdiff]
        have h1 := Finset.abs_sum_le_sum_abs (s := Fset \ Sy) (f := Bterm)
        have h2 : ∑ p ∈ Fset \ Sy, |Bterm p| ≤
            ∑ p ∈ ({⌊y⌋₊} : Finset ℕ), |Bterm p| :=
          Finset.sum_le_sum_of_subset_of_nonneg hFset_sdiff (fun p hp hnot => abs_nonneg _)
        have h3 : ∑ p ∈ ({⌊y⌋₊} : Finset ℕ), |Bterm p| = |Bterm ⌊y⌋₊| := by simp
        linarith
      have htermfloor : |Bterm ⌊y⌋₊| ≤ 2 * x / (Real.log y) ^ 2 := by
        have hlt : y < ((⌊y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one y
        have hfloor_ge : y / 2 ≤ ((⌊y⌋₊ : ℕ) : ℝ) := by linarith [hy2]
        have hfloorpos : (0 : ℝ) < ((⌊y⌋₊ : ℕ) : ℝ) := by linarith
        have hfloor1 : (1 : ℝ) < ((⌊y⌋₊ : ℕ) : ℝ) := by linarith
        have hfloor_le : ((⌊y⌋₊ : ℕ) : ℝ) ≤ y := Nat.floor_le (le_of_lt hypos)
        have hlogfloor_ge : Real.log y / 2 ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
          have h1 : Real.log (y / 2) ≤ Real.log ((⌊y⌋₊ : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) hfloor_ge
          rw [Real.log_div hypos.ne' (by norm_num)] at h1
          linarith [hlog2le1, hlogy64]
        have hlogfloor_pos : 0 < Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
          linarith [hlogfloor_ge, hlogypos]
        have hlogfloor_le : Real.log ((⌊y⌋₊ : ℕ) : ℝ) ≤ Real.log y :=
          Real.log_le_log (by linarith) hfloor_le
        have harg_ge : (1 : ℝ) ≤ L / Real.log ((⌊y⌋₊ : ℕ) : ℝ) - 1 := by
          have h2 : (2 : ℝ) ≤ L / Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
            rw [le_div_iff₀ hlogfloor_pos]
            linarith [hlogfloor_le, hlogypos, h2logy_lt]
          linarith
        have hω := buchstab_abs_le_one_k7q2 (L / Real.log ((⌊y⌋₊ : ℕ) : ℝ) - 1) harg_ge
        dsimp [Bterm]
        rw [abs_div, abs_mul, abs_of_pos hxpos,
          abs_of_pos (by positivity : 0 < ((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ))]
        have hden_nn : 0 ≤ ((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by positivity
        have h1 : x * |Buchstab578.buchstab (L / Real.log ((⌊y⌋₊ : ℕ) : ℝ) - 1)| /
            (((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ≤
            x * 1 / (((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ)) := by
          apply div_le_div_of_nonneg_right ?_ hden_nn
          exact mul_le_mul_of_nonneg_left hω (le_of_lt hxpos)
        have h2 : x * 1 / (((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ)) =
            x / (((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ)) := by ring
        have hden_ge : y * Real.log y / 4 ≤
            ((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ) := by
          have hm := mul_le_mul hfloor_ge hlogfloor_ge (by linarith [hlogypos]) (by linarith [hypos])
          have heq : (y / 2) * (Real.log y / 2) = y * Real.log y / 4 := by ring
          linarith [hm, heq]
        have h3 : x / (((⌊y⌋₊ : ℕ) : ℝ) * Real.log ((⌊y⌋₊ : ℕ) : ℝ)) ≤
            x / (y * Real.log y / 4) :=
          div_le_div_of_nonneg_left (le_of_lt hxpos) (by positivity) hden_ge
        have h4 : x / (y * Real.log y / 4) = 4 * x / (y * Real.log y) := by
          field_simp [hypos.ne', hlogypos.ne']
          try ring
        have h5 : 4 * x / (y * Real.log y) ≤ 2 * x / (Real.log y) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hlogy_le_half
            (by linarith [hlogypos] : 0 ≤ 2 * Real.log y)
          nlinarith only [hmul, hxpos]
        linarith
      have hCu_app := hCu x y (N : ℝ) hTu_x (by linarith) hyN hN_le
        (le_of_lt hcy)
      have hSy_sum_eq : (∑ p ∈ Sy, Bterm p) =
          ∑ k ∈ Finset.Ioc ⌊y⌋₊ N,
            (x / ((k : ℝ) * (Real.log x - Real.log (k : ℝ)))) *
              LeanLab.BHP1997.Decomp132.primeWeight k := by
        change (∑ p ∈ (Finset.Ioc ⌊y⌋₊ N).filter Nat.Prime, Bterm p) = _
        rw [sum_filter_prime_mul_q5t3 (s := Finset.Ioc ⌊y⌋₊ N)
          (g := fun k : ℕ => x / ((k : ℝ) * (Real.log x - Real.log (k : ℝ))))]
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpy, hpN'⟩ := Finset.mem_Ioc.mp hpI
        have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
        have hpc : c < (p : ℝ) := by
          have hlt_y : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
          have hsucc : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
            have h : (⌊y⌋₊ : ℕ) + 1 ≤ p := Nat.succ_le_of_lt hpy
            exact_mod_cast h
          linarith only [hcy, hlt_y, hsucc]
        have hp_sqrt : (p : ℝ) ≤ Real.sqrt x := le_trans (by exact_mod_cast hpN') hN_le
        exact hBterm_mid_formula p hpp hpc hp_sqrt
      have hintC_eq : ∫ t in y..(N : ℝ), bi t =
          ∫ t in y..(N : ℝ), x / (t * (Real.log x - Real.log t) * Real.log t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hyN] at ht
        have ht1 : 1 < t := by linarith [ht.1, hcy, hc_ge43]
        have htpos : 0 < t := by linarith
        have hlogt : 0 < Real.log t := Real.log_pos ht1
        have hc_log : Real.log c = L / 3 := by dsimp [c]; rw [Real.log_exp]
        have hlogt_ge : L / 3 ≤ Real.log t := by
          have hct : c ≤ t := le_trans (le_of_lt hcy) ht.1
          have h2 := Real.log_le_log hcpos hct
          linarith [h2, hc_log]
        have hlogt_le : Real.log t ≤ L / 2 := by
          have h1 : Real.log t ≤ Real.log (N : ℝ) := Real.log_le_log htpos ht.2
          have h2 : Real.log (N : ℝ) ≤ Real.log (Real.sqrt x) :=
            Real.log_le_log (lt_trans zero_lt_one hN_gt1) hN_le
          rw [hsqrt_exp, Real.log_exp] at h2
          linarith only [h1, h2]
        have hr1 : (1 : ℝ) ≤ L / Real.log t - 1 := by
          have h2 : (2 : ℝ) ≤ L / Real.log t := by
            rw [le_div_iff₀ hlogt]; linarith [hlogt_le]
          linarith
        have hr2 : L / Real.log t - 1 ≤ 2 := by
          have h3 : L / Real.log t ≤ 3 := by
            rw [div_le_iff₀ hlogt]; linarith [hlogt_ge]
          linarith
        have hb := Buchstab578.buchstab_initial (L / Real.log t - 1) hr1 hr2
        have hne : L - Real.log t ≠ 0 := by linarith [hLpos, hlogt_le]
        dsimp [bi]
        rw [hb]
        have hne' : Real.log x - Real.log t ≠ 0 := by simpa [L] using hne
        rw [show L = Real.log x from rfl]
        field_simp [htpos.ne', hlogt.ne', hne']
        try ring
      have hCu_app' : |(∑ k ∈ Finset.Ioc ⌊y⌋₊ N,
            (x / ((k : ℝ) * (Real.log x - Real.log (k : ℝ)))) *
              LeanLab.BHP1997.Decomp132.primeWeight k) -
          ∫ t in y..(N : ℝ), x / (t * (Real.log x - Real.log t) * Real.log t)| ≤
          Cu * x / (Real.log y) ^ 2 := by
        have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
        simpa [hfloor] using hCu_app
      have hSy_err : |(∑ p ∈ Sy, Bterm p) - ∫ t in y..(N : ℝ), bi t| ≤
          Cu * x / (Real.log y) ^ 2 := by
        rw [hSy_sum_eq, hintC_eq]
        exact hCu_app'
      have hF_err : |(∑ p ∈ Fset, Bterm p) - ∫ t in y..(N : ℝ), bi t| ≤
          (Cu + 2) * x / (Real.log y) ^ 2 := by
        have htri : |(∑ p ∈ Fset, Bterm p) - ∫ t in y..(N : ℝ), bi t| ≤
            |(∑ p ∈ Fset, Bterm p) - (∑ p ∈ Sy, Bterm p)| +
              |(∑ p ∈ Sy, Bterm p) - ∫ t in y..(N : ℝ), bi t| := by
          have h2 : (∑ p ∈ Fset, Bterm p) - ∫ t in y..(N : ℝ), bi t =
              ((∑ p ∈ Fset, Bterm p) - (∑ p ∈ Sy, Bterm p)) +
                ((∑ p ∈ Sy, Bterm p) - ∫ t in y..(N : ℝ), bi t) := by ring
          rw [h2]
          exact abs_add_le _ _
        have hdfloor : |(∑ p ∈ Fset, Bterm p) - (∑ p ∈ Sy, Bterm p)| ≤
            2 * x / (Real.log y) ^ 2 := le_trans hdiffC htermfloor
        have hsum2 : 2 * x / (Real.log y) ^ 2 + Cu * x / (Real.log y) ^ 2 =
            (Cu + 2) * x / (Real.log y) ^ 2 := by ring
        linarith [htri, hdfloor, hSy_err, hsum2]
      have hJsplit : Jval = (∫ t in y..(N : ℝ), bi t) +
          (∫ t in (N : ℝ)..Real.sqrt x, bi t) := by
        have hA := intervalIntegral.integral_add_adjacent_intervals
          (hbi_int y (N : ℝ) hy1 hyN) (hbi_int (N : ℝ) (Real.sqrt x) hN_gt1 hN_le)
        rw [hJval_int] at hA
        exact hA.symm
      have hSumJ_C : |(∑ p ∈ Fset, Bterm p) - Jval| ≤
          (Cu + 3) * x / (Real.log y) ^ 2 := by
        rw [hJsplit]
        have htri : |(∑ p ∈ Fset, Bterm p) -
              ((∫ t in y..(N : ℝ), bi t) + (∫ t in (N : ℝ)..Real.sqrt x, bi t))| ≤
            |(∑ p ∈ Fset, Bterm p) - ∫ t in y..(N : ℝ), bi t| +
              |∫ t in (N : ℝ)..Real.sqrt x, bi t| := by
          have h1 := abs_sub
            ((∑ p ∈ Fset, Bterm p) - ∫ t in y..(N : ℝ), bi t)
            (∫ t in (N : ℝ)..Real.sqrt x, bi t)
          have h2 : (∑ p ∈ Fset, Bterm p) -
                ((∫ t in y..(N : ℝ), bi t) + (∫ t in (N : ℝ)..Real.sqrt x, bi t)) =
              ((∑ p ∈ Fset, Bterm p) - ∫ t in y..(N : ℝ), bi t) -
                (∫ t in (N : ℝ)..Real.sqrt x, bi t) := by ring
          rw [h2]
          exact h1
        have hsum : (Cu + 2) * x / (Real.log y) ^ 2 + x / (Real.log y) ^ 2 =
            (Cu + 3) * x / (Real.log y) ^ 2 := by ring
        linarith [htri, hF_err, hTail_bound, hsum]
      have hKD : Cu + 3 + 6 ≤ D := by
        dsimp [D]
        nlinarith only [hCu0, hCl0]
      exact hfinish (Cu + 3) hSumJ_C hKD
  · -- Case D: y > N
    have hyNlt : (N : ℝ) < y := lt_of_not_ge hyN
    have hFempty : Fset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨hpI, hpp, hyp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp0, hpN'⟩ := Finset.mem_Ioc.mp hpI
      have hpR : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN'
      linarith
    have hsumB_zero : ∑ p ∈ Fset, Bterm p = 0 := by
      rw [hFempty, Finset.sum_empty]
    have hu_gt2 : (2 : ℝ) < u := by
      dsimp [u]
      rw [lt_div_iff₀ hlogypos]
      linarith [h2logy_lt]
    have hLsub : L - 2 * Real.log y ≤ 2 / y := by
      have hsqrt_lt_y1 : Real.sqrt x < y + 1 := by
        have h1 : (N : ℝ) + 1 ≤ y + 1 := by linarith [hyNlt]
        linarith [hsqrt_lt_N1]
      have hratio_le : Real.sqrt x / y ≤ 1 + 1 / y := by
        rw [div_le_iff₀ hypos]
        have h2 : Real.sqrt x ≤ (1 + 1 / y) * y := by
          have hone : (1 + 1 / y) * y = y + 1 := by
            field_simp [hypos.ne']
            try ring
          linarith
        exact h2
      have hratio_pos : 0 < Real.sqrt x / y := by positivity
      have hlog_le : Real.log (Real.sqrt x / y) ≤ Real.sqrt x / y - 1 :=
        Real.log_le_sub_one_of_pos hratio_pos
      have hratio_le2 : Real.sqrt x / y - 1 ≤ 1 / y := by linarith
      have hlogeq : Real.log (Real.sqrt x / y) = L / 2 - Real.log y := by
        rw [Real.log_div hsqrt_pos.ne' hypos.ne', hsqrt_exp, Real.log_exp]
      have hbound : Real.log (Real.sqrt x / y) ≤ 1 / y := le_trans hlog_le hratio_le2
      rw [hlogeq] at hbound
      have hm := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)
      have hLHS : 2 * (L / 2 - Real.log y) = L - 2 * Real.log y := by ring
      have hRHS : 2 * (1 / y) = 2 / y := by ring
      rw [hLHS, hRHS] at hm
      exact hm
    have hu_le3 : u ≤ 3 := by
      have heq : u - 2 = (L - 2 * Real.log y) / Real.log y := by
        dsimp [u]
        field_simp [hlogypos.ne']
        try ring
      have h2 : (L - 2 * Real.log y) / Real.log y ≤ (2 / y) / Real.log y :=
        div_le_div_of_nonneg_right hLsub hlogypos.le
      have h3 : (2 / y) / Real.log y ≤ 1 := by
        rw [div_div]
        rw [div_le_one (by positivity : 0 < y * Real.log y)]
        have : (2 : ℝ) ≤ y * Real.log y := by nlinarith only [hy2, hlogy64, hypos]
        linarith
      linarith
    have hJval_val : Jval = x * Real.log (u - 1) / L := by
      have hbw := Buchstab578.buchstab_two_three u (le_of_lt hu_gt2) hu_le3
      dsimp [Jval]
      rw [hbw]
      have hu0 : u ≠ 0 := by linarith
      field_simp [hu0, hLpos.ne']
      try ring
    have hlogu_bound : |Real.log (u - 1)| ≤ u - 2 := by
      have hu1_ge : (1 : ℝ) ≤ u - 1 := by linarith
      have hpos : 0 < u - 1 := by linarith
      rw [abs_of_nonneg (Real.log_nonneg hu1_ge)]
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hJval_boundD : |Jval| ≤ 2 * x / (Real.log y) ^ 2 := by
      rw [hJval_val, abs_div, abs_mul, abs_of_pos hxpos, abs_of_pos hLpos]
      have h1 : x * |Real.log (u - 1)| / L ≤ x * (u - 2) / L := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hlogu_bound (le_of_lt hxpos)
        · exact le_of_lt hLpos
      have heq2 : u - 2 = (L - 2 * Real.log y) / Real.log y := by
        dsimp [u]
        field_simp [hlogypos.ne']
        try ring
      have h2 : u - 2 ≤ 2 / (y * Real.log y) := by
        rw [heq2]
        have hprod : 0 < y * Real.log y := mul_pos hypos hlogypos
        rw [div_le_div_iff₀ hlogypos hprod]
        have hm := mul_le_mul_of_nonneg_right hLsub (by positivity : (0 : ℝ) ≤ y * Real.log y)
        have hR : (2 / y) * (y * Real.log y) = 2 * Real.log y := by
          field_simp [hypos.ne', hlogypos.ne']
          try ring
        rw [hR] at hm
        exact hm
      have h3 : x * (u - 2) / L ≤ x * (2 / (y * Real.log y)) / L := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left h2 (le_of_lt hxpos)
        · exact le_of_lt hLpos
      have h4 : x * (2 / (y * Real.log y)) / L = 2 * x / (y * Real.log y * L) := by
        field_simp [hypos.ne', hlogypos.ne', hLpos.ne']
        try ring
      have h5 : 2 * x / (y * Real.log y * L) ≤ 2 * x / (Real.log y) ^ 2 := by
        apply div_le_div_of_nonneg_left (by positivity)
        · positivity
        · have hden : (Real.log y) ^ 2 ≤ y * Real.log y * L := by
            have hlog_le_y : Real.log y ≤ y := by
              have := Real.log_le_sub_one_of_pos hypos
              linarith
            have hL_ge1 : (1 : ℝ) ≤ L := by linarith [hL128]
            have h1 : Real.log y ≤ y * L := by nlinarith only [hlog_le_y, hL_ge1, hypos, hlogypos]
            have h2 : (Real.log y)^2 ≤ (y * L) * Real.log y := by
              have hm := mul_le_mul_of_nonneg_right h1 hlogypos.le
              simpa [pow_two] using hm
            nlinarith only [h2]
          exact hden
      linarith [h1, h3, h4, h5]
    have hSumJ_D : |(∑ p ∈ Fset, Bterm p) - Jval| ≤ 2 * x / (Real.log y) ^ 2 := by
      rw [hsumB_zero]
      simp only [zero_sub, abs_neg]
      exact hJval_boundD
    have hKD : 2 + 6 ≤ D := by
      dsimp [D]
      nlinarith only [hCu0, hCl0]
    exact hfinish 2 hSumJ_D hKD

set_option maxHeartbeats 1600000 in
private lemma rough_E_bound_q5t3 :
    ∃ C Y : ℝ, 0 ≤ C ∧ 2 ≤ Y ∧ ∀ y x : ℝ, Y ≤ y → y ≤ x →
      |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
        (x * Buchstab578.buchstab (Real.log x / Real.log y) - y) / Real.log y|
        ≤ C * x / (Real.log y) ^ 2 := by
  obtain ⟨B, TB, hB0, hTB2, hBase⟩ := base_case_bound_k7q2
  obtain ⟨D, TD, hD0, hTD2, hMain⟩ := main_step_bound_q5t3
  obtain ⟨Yt, hYt2, hYt⟩ := prime_tail_bound_q5t3
  let C : ℝ := 4 * (B + D)
  have hC0 : 0 ≤ C := by dsimp [C]; linarith
  let Y : ℝ := max (max (max TB TD) Yt) 2
  have hY2 : 2 ≤ Y := le_max_right _ _
  refine ⟨C, Y, hC0, hY2, ?_⟩
  have hTB_le_Y : TB ≤ Y :=
    le_trans (le_trans (le_max_left TB TD) (le_max_left (max TB TD) Yt))
      (le_max_left (max (max TB TD) Yt) 2)
  have hTD_le_Y : TD ≤ Y :=
    le_trans (le_trans (le_max_right TB TD) (le_max_left (max TB TD) Yt))
      (le_max_left (max (max TB TD) Yt) 2)
  have hYt_le_Y : Yt ≤ Y :=
    le_trans (le_max_right (max TB TD) Yt) (le_max_left (max (max TB TD) Yt) 2)
  have hind : ∀ k : ℕ, ∀ y x : ℝ, Y ≤ y → y ≤ x → x ≤ y ^ k →
      |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) -
        (x * Buchstab578.buchstab (Real.log x / Real.log y) - y) / Real.log y|
        ≤ C * x / (Real.log y) ^ 2 := by
    intro k
    induction k with
    | zero =>
        intro y x hYy hyx hxpow
        have hy2 : 2 ≤ y := le_trans hY2 hYy
        have hx1 : x ≤ 1 := by simpa using hxpow
        linarith
    | succ k ih =>
        intro y x hYy hyx hxpow
        have hy2 : 2 ≤ y := le_trans hY2 hYy
        have hypos : 0 < y := by linarith
        have hy1 : 1 < y := by linarith
        have hlogy : 0 < Real.log y := Real.log_pos hy1
        have hxpos : 0 < x := by linarith
        have hx1 : 1 < x := by linarith
        have hlogx : 0 < Real.log x := Real.log_pos hx1
        have hTBy : TB ≤ y := le_trans hTB_le_Y hYy
        have hTDy : TD ≤ y := le_trans hTD_le_Y hYy
        have hTyy : Yt ≤ y := le_trans hYt_le_Y hYy
        have hTDx : TD ≤ x := le_trans hTDy hyx
        by_cases hxy : x ≤ y ^ 2
        · have hbase := hBase y x hTBy hyx hxy
          have hu1 : (1 : ℝ) ≤ Real.log x / Real.log y := by
            rw [le_div_iff₀ hlogy]
            simpa using Real.log_le_log hypos hyx
          have hu2 : Real.log x / Real.log y ≤ 2 := by
            rw [div_le_iff₀ hlogy]
            have h := Real.log_le_log hxpos hxy
            rw [Real.log_pow] at h
            push_cast at h ⊢
            linarith
          have hbw := Buchstab578.buchstab_initial (Real.log x / Real.log y) hu1 hu2
          have hxlog : x * Buchstab578.buchstab (Real.log x / Real.log y) / Real.log y =
              x / Real.log x := by
            rw [hbw]
            have hu0 : Real.log x / Real.log y ≠ 0 := by positivity
            field_simp [hlogx.ne', hlogy.ne', hu0]
            try ring
          have hEq : (x * Buchstab578.buchstab (Real.log x / Real.log y) - y) / Real.log y =
              x / Real.log x - y / Real.log y := by
            rw [sub_div, hxlog]
          rw [hEq]
          have hBC : B ≤ C := by dsimp [C]; linarith
          have hstep : B * x / (Real.log y) ^ 2 ≤ C * x / (Real.log y) ^ 2 := by
            apply div_le_div_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_right hBC (le_of_lt hxpos)
          exact le_trans hbase hstep
        · have hy2x : y ^ 2 < x := lt_of_not_ge hxy
          let N : ℕ := ⌊Real.sqrt x⌋₊
          let Z : ℝ := (N : ℝ) + 1
          have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
          have hsq_eq : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
          have hy_lt_sqrt : y < Real.sqrt x := by
            have h1 : Real.sqrt (y ^ 2) = y := Real.sqrt_sq (le_of_lt hypos)
            rw [← h1]
            exact Real.sqrt_lt_sqrt (sq_nonneg y) hy2x
          have hN_le : (N : ℝ) ≤ Real.sqrt x := Nat.floor_le (le_of_lt hsqrt_pos)
          have hsqrt_lt_Z : Real.sqrt x < Z := Nat.lt_floor_add_one (Real.sqrt x)
          have hy_lt_Z : y < Z := lt_trans hy_lt_sqrt hsqrt_lt_Z
          have hZge_y : y ≤ Z := le_of_lt hy_lt_Z
          have hZpos : 0 < Z := by linarith
          have hsqrt_ge2 : 2 ≤ Real.sqrt x := by linarith
          have hsqrt_le_x : Real.sqrt x ≤ x := by
            have hr1 : 1 ≤ Real.sqrt x := by linarith
            have hle : Real.sqrt x ≤ Real.sqrt x ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right hr1 (Real.sqrt_nonneg x)
              rw [pow_two]
              simpa using hm
            linarith only [hle, hsq_eq]
          have hZle_x : Z ≤ x := by
            have h1 : Z ≤ Real.sqrt x + 1 := by linarith
            have h3 : Real.sqrt x + 1 ≤ 2 * Real.sqrt x := by linarith only [hsqrt_ge2]
            have h4 : 2 * Real.sqrt x ≤ Real.sqrt x * Real.sqrt x := by
              have hm := mul_le_mul_of_nonneg_right hsqrt_ge2 (Real.sqrt_nonneg x)
              linarith only [hm]
            have h5 : Real.sqrt x * Real.sqrt x = x := by rw [← pow_two]; exact hsq_eq
            linarith only [h1, h3, h4, h5]
          have hx_le_Zsq : x ≤ Z ^ 2 := by
            have h1 : Real.sqrt x ^ 2 ≤ Z ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hsqrt_pos) (le_of_lt hsqrt_lt_Z) 2
            linarith [hsq_eq]
          have hTB_Z : TB ≤ Z := le_trans hTBy (le_of_lt hy_lt_Z)
          let F : Finset ℕ := (Finset.Ioc 0 ⌊x⌋₊).filter
            (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ) ∧ (p : ℝ) < Z)
          let Fset : Finset ℕ := (Finset.Ioc 0 N).filter
            (fun p : ℕ => p.Prime ∧ y ≤ (p : ℝ))
          have hF_eq : F = Fset := by
            ext p
            simp only [F, Fset, Finset.mem_filter, Finset.mem_Ioc]
            constructor
            · rintro ⟨⟨hp0, hpx⟩, hpp, hyp, hpZ⟩
              refine ⟨⟨hp0, ?_⟩, hpp, hyp⟩
              have hpn : (p : ℝ) < (N : ℝ) + 1 := hpZ
              by_contra hle
              push_neg at hle
              have hcast : (N : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hle
              linarith
            · rintro ⟨⟨hp0, hpN⟩, hpp, hyp⟩
              have hpNr : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
              have hle_sqrt : (p : ℝ) ≤ Real.sqrt x := le_trans hpNr hN_le
              have hle_x : (p : ℝ) ≤ x := le_trans hle_sqrt hsqrt_le_x
              refine ⟨⟨hp0, ?_⟩, hpp, hyp, ?_⟩
              · exact Nat.le_floor hle_x
              · have hN1 : (p : ℝ) ≤ (N : ℝ) := hpNr
                linarith
          let SFun : ℕ → ℝ := fun p =>
            ((Sieve565.sieved (Finset.Ioc 0 ⌊x / (p : ℝ)⌋₊) 1 p).card : ℝ)
          let MFun : ℕ → ℝ := fun p =>
            ((x / (p : ℝ)) * Buchstab578.buchstab (Real.log x / Real.log (p : ℝ) - 1) -
              (p : ℝ)) / Real.log (p : ℝ)
          let SZ : ℝ := ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 Z).card : ℝ)
          let MZ : ℝ := x / Real.log x - Z / Real.log Z
          let Tgt : ℝ := (x * Buchstab578.buchstab (Real.log x / Real.log y) - y) / Real.log y
          have hid : ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) =
              ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 Z).card : ℝ) +
              ∑ p ∈ F,
                ((Sieve565.sieved (Finset.Ioc 0 ⌊x / (p : ℝ)⌋₊) 1 p).card : ℝ) :=
            buchstab_identity_card_k7q2 (le_of_lt hxpos) (by linarith : (1 : ℝ) < y) hZge_y
          rw [hF_eq] at hid
          have hhid : ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) =
              SZ + ∑ p ∈ Fset, SFun p := hid
          have hbaseZ : |SZ - MZ| ≤ B * x / (Real.log y) ^ 2 := by
            have h := hBase Z x hTB_Z hZle_x hx_le_Zsq
            have hlogZ_ge : Real.log y ≤ Real.log Z := Real.log_le_log hypos (le_of_lt hy_lt_Z)
            have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith [hy_lt_Z, hy2])
            have hstep : B * x / (Real.log Z) ^ 2 ≤ B * x / (Real.log y) ^ 2 := by
              apply div_le_div_of_nonneg_left (by positivity)
              · positivity
              · exact pow_le_pow_left₀ (le_of_lt hlogy) hlogZ_ge 2
            exact le_trans (by simpa [SZ, MZ] using h) hstep
          have hterm_bound : ∀ p ∈ Fset, |SFun p - MFun p| ≤
              C * (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 := by
            intro p hp
            obtain ⟨hpI, hpprime, hyp⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp0, hpN⟩ := Finset.mem_Ioc.mp hpI
            have hpp : p.Prime := hpprime
            have hp2 : 2 ≤ p := hpp.two_le
            have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
            have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
            have hYp : Y ≤ (p : ℝ) := le_trans hYy hyp
            have hpNr : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
            have hp_sqrt : (p : ℝ) ≤ Real.sqrt x := le_trans hpNr hN_le
            have hp_sq_le : (p : ℝ) ^ 2 ≤ x := by
              have h1 : (p : ℝ) ^ 2 ≤ Real.sqrt x ^ 2 :=
                pow_le_pow_left₀ (le_of_lt hppos) hp_sqrt 2
              linarith [hsq_eq]
            have hp_le_xdiv : (p : ℝ) ≤ x / (p : ℝ) := by
              rw [le_div_iff₀ hppos]
              nlinarith only [hp_sq_le]
            have hxdiv_pos : 0 < x / (p : ℝ) := by positivity
            have hpow : x / (p : ℝ) ≤ (p : ℝ) ^ k := by
              have hlogpow : Real.log x ≤ ((k : ℝ) + 1) * Real.log y := by
                have h := Real.log_le_log hxpos hxpow
                rw [Real.log_pow] at h
                push_cast at h ⊢
                linarith
              have hlogy_le_p : Real.log y ≤ Real.log (p : ℝ) :=
                Real.log_le_log hypos hyp
              have hlogdiv : Real.log (x / (p : ℝ)) ≤ (k : ℝ) * Real.log (p : ℝ) := by
                rw [Real.log_div hxpos.ne' hppos.ne']
                have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                nlinarith only [hlogpow, hlogy_le_p, hk0]
              calc x / (p : ℝ) = Real.exp (Real.log (x / (p : ℝ))) :=
                    (Real.exp_log hxdiv_pos).symm
                _ ≤ Real.exp ((k : ℝ) * Real.log (p : ℝ)) :=
                    Real.exp_le_exp.mpr hlogdiv
                _ = (Real.exp (Real.log (p : ℝ))) ^ k := by rw [Real.exp_nat_mul]
                _ = (p : ℝ) ^ k := by rw [Real.exp_log hppos]
            have hih := ih (p : ℝ) (x / (p : ℝ)) hYp hp_le_xdiv hpow
            have harg : Real.log (x / (p : ℝ)) / Real.log (p : ℝ) =
                Real.log x / Real.log (p : ℝ) - 1 := by
              rw [Real.log_div hxpos.ne' hppos.ne']
              field_simp [hplog.ne']
              try ring
            rw [harg] at hih
            exact hih
          have hsum_err : |(∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p)| ≤
              ∑ p ∈ Fset, C * (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 := by
            have h1 : (∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p) =
                ∑ p ∈ Fset, (SFun p - MFun p) := by
              rw [Finset.sum_sub_distrib]
            rw [h1]
            have h2 : |∑ p ∈ Fset, (SFun p - MFun p)| ≤
                ∑ p ∈ Fset, |SFun p - MFun p| := Finset.abs_sum_le_sum_abs _ _
            have h3 : ∑ p ∈ Fset, |SFun p - MFun p| ≤
                ∑ p ∈ Fset, C * (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 :=
              Finset.sum_le_sum (fun p hp => hterm_bound p hp)
            exact le_trans h2 h3
          have hsum_rearr : ∑ p ∈ Fset, C * (x / (p : ℝ)) / (Real.log (p : ℝ)) ^ 2 =
              C * x * ∑ p ∈ Fset, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            obtain ⟨_, hpprime, _⟩ := Finset.mem_filter.mp hp
            have hpp : p.Prime := hpprime
            have hp2 : 2 ≤ p := hpp.two_le
            have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
            have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
            have hplog : 0 < Real.log (p : ℝ) := Real.log_pos hp1
            field_simp [hppos.ne', hplog.ne']
            try ring
          have htail : ∑ p ∈ Fset, (1 : ℝ) / ((p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤
              3 / (4 * (Real.log y) ^ 2) := by
            by_cases hyN : y ≤ (N : ℝ)
            · have h := hYt y (N : ℝ) hTyy hyN
              have hfloor : ⌊(N : ℝ)⌋₊ = N := Nat.floor_natCast N
              simpa [Fset, hfloor] using h
            · have hFempty : Fset = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro p hp
                obtain ⟨hpI, hpp, hyp⟩ := Finset.mem_filter.mp hp
                obtain ⟨hp0, hpN⟩ := Finset.mem_Ioc.mp hpI
                have hpNr : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast hpN
                linarith
              rw [hFempty, Finset.sum_empty]
              have hpos : 0 < 3 / (4 * (Real.log y) ^ 2) := by positivity
              linarith
          have hsum_bound : |(∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p)| ≤
              C * x * (3 / (4 * (Real.log y) ^ 2)) := by
            have h1 := hsum_err
            rw [hsum_rearr] at h1
            have hCx : 0 ≤ C * x := by positivity
            exact le_trans h1 (mul_le_mul_of_nonneg_left htail hCx)
          have hmain := hMain x y hTDx hTDy hy2x
          have hmain' : |MZ + (∑ p ∈ Fset, MFun p) - Tgt| ≤ D * x / (Real.log y) ^ 2 := by
            have hN_eq : (⌊Real.sqrt x⌋₊ : ℕ) = N := rfl
            simpa [MZ, Tgt, Fset, MFun, N, Z] using hmain
          have hsplit : ((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) - Tgt =
              (SZ - MZ) + ((∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p)) +
                (MZ + (∑ p ∈ Fset, MFun p) - Tgt) := by
            rw [hhid]
            try ring
          have htri : |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) - Tgt| ≤
              |SZ - MZ| + |(∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p)| +
                |MZ + (∑ p ∈ Fset, MFun p) - Tgt| := by
            rw [hsplit]
            have h1 := abs_add_le ((SZ - MZ) +
                ((∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p)))
                (MZ + (∑ p ∈ Fset, MFun p) - Tgt)
            have h2 := abs_add_le (SZ - MZ)
                ((∑ p ∈ Fset, SFun p) - (∑ p ∈ Fset, MFun p))
            linarith
          have hCeq : B * x / (Real.log y) ^ 2 +
              C * x * (3 / (4 * (Real.log y) ^ 2)) +
              D * x / (Real.log y) ^ 2 = C * x / (Real.log y) ^ 2 := by
            dsimp [C]
            field_simp [hlogy.ne']
            try ring
          have hcomb : |((Sieve565.sieved (Finset.Ioc 0 ⌊x⌋₊) 1 y).card : ℝ) - Tgt| ≤
              B * x / (Real.log y) ^ 2 +
              C * x * (3 / (4 * (Real.log y) ^ 2)) +
              D * x / (Real.log y) ^ 2 := by
            linarith [htri, hbaseZ, hsum_bound, hmain']
          rw [hCeq] at hcomb
          exact hcomb
  intro y x hYy hyx
  have hy2 : 2 ≤ y := le_trans hY2 hYy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hxpos : 0 < x := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log x / Real.log y)
  have hx_le : x ≤ y ^ k := by
    have hlogx_lt : Real.log x < (k : ℝ) * Real.log y := by
      have := mul_lt_mul_of_pos_right hk hlogy
      rwa [div_mul_cancel₀ _ hlogy.ne'] at this
    calc x = Real.exp (Real.log x) := (Real.exp_log hxpos).symm
      _ ≤ Real.exp ((k : ℝ) * Real.log y) := Real.exp_le_exp.mpr (le_of_lt hlogx_lt)
      _ = (Real.exp (Real.log y)) ^ k := by rw [Real.exp_nat_mul]
      _ = y ^ k := by rw [Real.exp_log (by linarith)]
  exact hind k y x hYy hyx hx_le

set_option maxHeartbeats 800000 in
theorem rough_initial_asymptotic_aux_q5t3 :
    ∀ w : ℝ → ℝ, ContinuousOn w (Set.Ici 1) →
      (∀ u : ℝ, 1 ≤ u → u ≤ 2 → w u = 1 / u) →
      (∀ u : ℝ, 2 ≤ u → u * w u = 1 + ∫ s in (1 : ℝ)..(u - 1), w s) →
    ∀ η : ℝ, 0 < η → ∃ X Z : ℝ, 1 < X ∧ 1 < Z ∧
      ∀ x z : ℝ, X ≤ x → Z ≤ z → z ^ 2 ≤ 2 * x →
        |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
            w (log x / log z) * (x / log z)| ≤ η * (x / log z) := by
  intro w hw hi hr η hη
  obtain ⟨C, Y, hC0, hY2, hE⟩ := rough_E_bound_q5t3
  obtain ⟨B, TB, hB0, hTB2, hBase⟩ := base_case_bound_k7q2
  let Z0 : ℝ := max (max Y TB)
    (max (Real.exp (max (2 * (B + C + 2) / η) 64)) (8 / η + 8))
  let X : ℝ := max (max TB (Real.exp 64)) 4
  have hY_le_Z0 : Y ≤ Z0 :=
    le_trans (le_max_left Y TB) (le_max_left (max Y TB) _)
  have hTB_le_Z0 : TB ≤ Z0 :=
    le_trans (le_max_right Y TB) (le_max_left (max Y TB) _)
  have hExp_le_Z0 : Real.exp (max (2 * (B + C + 2) / η) 64) ≤ Z0 :=
    le_trans (le_max_left _ (8 / η + 8)) (le_max_right (max Y TB) _)
  have hBig_le_Z0 : 8 / η + 8 ≤ Z0 :=
    le_trans (le_max_right _ (8 / η + 8)) (le_max_right (max Y TB) _)
  have hZ0_ge2 : 2 ≤ Z0 := le_trans hY2 hY_le_Z0
  have hZ0_gt1 : 1 < Z0 := by linarith
  have hTB_le_X : TB ≤ X :=
    le_trans (le_max_left TB (Real.exp 64)) (le_max_left (max TB (Real.exp 64)) 4)
  have hExp64_le_X : Real.exp 64 ≤ X :=
    le_trans (le_max_right TB (Real.exp 64)) (le_max_left (max TB (Real.exp 64)) 4)
  have hExp64_le_Z0 : Real.exp 64 ≤ Z0 := by
    have h1 : Real.exp 64 ≤ Real.exp (max (2 * (B + C + 2) / η) 64) :=
      Real.exp_le_exp.mpr (le_max_right _ _)
    exact le_trans h1 hExp_le_Z0
  have hX_ge4 : (4 : ℝ) ≤ X := le_max_right _ _
  have hX_gt1 : 1 < X := by linarith
  refine ⟨X, Z0, hX_gt1, hZ0_gt1, ?_⟩
  intro x z hxX hzZ hsq
  have hTB_z : TB ≤ z := le_trans hTB_le_Z0 hzZ
  have hY_z : Y ≤ z := le_trans hY_le_Z0 hzZ
  have hTB_x : TB ≤ x := le_trans hTB_le_X hxX
  have hExp64_z : Real.exp 64 ≤ z := le_trans hExp64_le_Z0 hzZ
  have hz2 : 2 ≤ z := le_trans hZ0_ge2 hzZ
  have hzpos : 0 < z := by linarith
  have hz1 : 1 < z := by linarith
  have hlogzpos : 0 < Real.log z := Real.log_pos hz1
  have hExp64_x : Real.exp 64 ≤ x := le_trans hExp64_le_X hxX
  have hx_ge4 : (4 : ℝ) ≤ x := le_trans hX_ge4 hxX
  have hxpos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos hx1
  have hlogz64 : (64 : ℝ) ≤ Real.log z := by
    have h := Real.log_le_log (Real.exp_pos 64) hExp64_z
    rwa [Real.log_exp] at h
  have hlogz_big : 2 * (B + C + 2) / η ≤ Real.log z := by
    have h1 : Real.exp (max (2 * (B + C + 2) / η) 64) ≤ z :=
      le_trans hExp_le_Z0 hzZ
    have h2 : max (2 * (B + C + 2) / η) 64 ≤ Real.log z := by
      have h := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h
    exact le_trans (le_max_left _ _) h2
  have hu_ge1 : (1 : ℝ) ≤ Real.log x / Real.log z := by
    rw [le_div_iff₀ hlogzpos]
    have h1 : Real.log (z ^ 2) ≤ Real.log (2 * x) :=
      Real.log_le_log (by positivity) hsq
    rw [Real.log_pow, Real.log_mul (by norm_num) hxpos.ne'] at h1
    push_cast at h1
    have hlog2le_z' : Real.log 2 ≤ Real.log z := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith [hlogz64]
    linarith
  have hz_le_halfx : z ≤ (η / 2) * x := by
    have hz_ge : 4 / η ≤ z := by
      have h := hBig_le_Z0
      have h2 : Z0 ≤ z := hzZ
      have h1 : 4 / η ≤ 8 / η := by
        apply div_le_div_of_nonneg_right (by norm_num) hη.le
      linarith
    have hηz : (4 : ℝ) ≤ η * z := by
      have h := mul_le_mul_of_nonneg_left hz_ge hη.le
      have heq : η * (4 / η) = 4 := by field_simp [hη.ne']
      linarith [h, heq]
    have hx_ge : z ^ 2 / 2 ≤ x := by linarith [hsq]
    have hm : (η / 2) * (z ^ 2 / 2) ≤ (η / 2) * x :=
      mul_le_mul_of_nonneg_left hx_ge (by positivity)
    have hz_ge_prod : z ≤ η * z ^ 2 / 4 := by nlinarith only [hηz, hzpos]
    nlinarith only [hm, hz_ge_prod]
  have hzterm : z / Real.log z ≤ (η / 2) * (x / Real.log z) := by
    have h1 : z / Real.log z ≤ ((η / 2) * x) / Real.log z :=
      div_le_div_of_nonneg_right hz_le_halfx hlogzpos.le
    have h2 : ((η / 2) * x) / Real.log z = (η / 2) * (x / Real.log z) := by ring
    linarith [h1, h2]
  by_cases hxz : x ≤ z ^ 2
  · -- base case x <= z^2
    have hz_le_x : z ≤ x := by nlinarith only [hsq, hz2]
    have hbase := hBase z x hTB_z hz_le_x hxz
    have hu_le2 : Real.log x / Real.log z ≤ 2 := by
      rw [div_le_iff₀ hlogzpos]
      have h := Real.log_le_log hxpos hxz
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    have hwterm : w (Real.log x / Real.log z) * (x / Real.log z) = x / Real.log x := by
      rw [hi _ hu_ge1 hu_le2]
      have hu0 : Real.log x / Real.log z ≠ 0 := by positivity
      field_simp [hlogzpos.ne', hlogxpos.ne', hu0]
      try ring
    have hEq : ((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
        w (Real.log x / Real.log z) * (x / Real.log z) =
        (((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x / Real.log x - z / Real.log z)) - z / Real.log z := by
      rw [hwterm]
      try ring
    rw [hEq]
    have htri := abs_sub
      (((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
        (x / Real.log x - z / Real.log z)) (z / Real.log z)
    have hBle : B / Real.log z ≤ η / 2 := by
      rw [div_le_iff₀ hlogzpos]
      have h2 : 2 * (B + C + 2) ≤ η * Real.log z := by
        rw [div_le_iff₀ hη] at hlogz_big
        linarith only [hlogz_big]
      have h3 : 2 * B ≤ 2 * (B + C + 2) := by linarith only [hC0]
      have h4 : 2 * B ≤ η * Real.log z := le_trans h3 h2
      have h5 : B ≤ (η * Real.log z) / 2 := by linarith only [h4]
      calc B ≤ (η * Real.log z) / 2 := h5
        _ = (η / 2) * Real.log z := by try ring
    have hBpart : B * x / (Real.log z) ^ 2 ≤ (η / 2) * (x / Real.log z) := by
      have h1 : B * x / (Real.log z) ^ 2 = (B / Real.log z) * (x / Real.log z) := by
        field_simp [hlogzpos.ne']
        try ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hBle (by positivity)
    have hzabs : |z / Real.log z| = z / Real.log z := by
      apply abs_of_nonneg
      positivity
    have hsum : (η / 2) * (x / Real.log z) + (η / 2) * (x / Real.log z) =
        η * (x / Real.log z) := by ring
    calc |(((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x / Real.log x - z / Real.log z)) - z / Real.log z|
        ≤ |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x / Real.log x - z / Real.log z)| + |z / Real.log z| := htri
      _ = |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x / Real.log x - z / Real.log z)| + z / Real.log z := by rw [hzabs]
      _ ≤ B * x / (Real.log z) ^ 2 + z / Real.log z := by
          linarith [hbase]
      _ ≤ (η / 2) * (x / Real.log z) + (η / 2) * (x / Real.log z) :=
          add_le_add hBpart hzterm
      _ = η * (x / Real.log z) := hsum
  · -- main case z^2 < x
    have hz2x : z ^ 2 < x := lt_of_not_ge hxz
    have hz_le_x : z ≤ x := by nlinarith only [hz2x, hz2]
    have hEapp := hE z x hY_z hz_le_x
    have hbw : w (Real.log x / Real.log z) = Buchstab578.buchstab (Real.log x / Real.log z) :=
      Buchstab578.solution_eq_buchstab w hi hr (Real.log x / Real.log z) hu_ge1
    have hEq : ((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
        w (Real.log x / Real.log z) * (x / Real.log z) =
        (((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x * Buchstab578.buchstab (Real.log x / Real.log z) - z) / Real.log z) -
          z / Real.log z := by
      rw [hbw]
      field_simp [hlogzpos.ne']
      try ring
    rw [hEq]
    have htri := abs_sub
      (((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
        (x * Buchstab578.buchstab (Real.log x / Real.log z) - z) / Real.log z)
      (z / Real.log z)
    have hCle : C / Real.log z ≤ η / 2 := by
      rw [div_le_iff₀ hlogzpos]
      have h2 : 2 * (B + C + 2) ≤ η * Real.log z := by
        rw [div_le_iff₀ hη] at hlogz_big
        linarith only [hlogz_big]
      have h3 : 2 * C ≤ 2 * (B + C + 2) := by linarith only [hB0]
      have h4 : 2 * C ≤ η * Real.log z := le_trans h3 h2
      have h5 : C ≤ (η * Real.log z) / 2 := by linarith only [h4]
      calc C ≤ (η * Real.log z) / 2 := h5
        _ = (η / 2) * Real.log z := by try ring
    have hCpart : C * x / (Real.log z) ^ 2 ≤ (η / 2) * (x / Real.log z) := by
      have h1 : C * x / (Real.log z) ^ 2 = (C / Real.log z) * (x / Real.log z) := by
        field_simp [hlogzpos.ne']
        try ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hCle (by positivity)
    have hzabs : |z / Real.log z| = z / Real.log z := by
      apply abs_of_nonneg
      positivity
    have hsum : (η / 2) * (x / Real.log z) + (η / 2) * (x / Real.log z) =
        η * (x / Real.log z) := by ring
    calc |(((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x * Buchstab578.buchstab (Real.log x / Real.log z) - z) / Real.log z) -
          z / Real.log z|
        ≤ |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x * Buchstab578.buchstab (Real.log x / Real.log z) - z) / Real.log z| +
          |z / Real.log z| := htri
      _ = |((Sieve565.sieved (Ioc 0 ⌊x⌋₊) 1 z).card : ℝ) -
          (x * Buchstab578.buchstab (Real.log x / Real.log z) - z) / Real.log z| +
          z / Real.log z := by rw [hzabs]
      _ ≤ C * x / (Real.log z) ^ 2 + z / Real.log z := by linarith [hEapp]
      _ ≤ (η / 2) * (x / Real.log z) + (η / 2) * (x / Real.log z) :=
          add_le_add hCpart hzterm
      _ = η * (x / Real.log z) := hsum

end
end LeanLab.Languasco2004.Rough588a
