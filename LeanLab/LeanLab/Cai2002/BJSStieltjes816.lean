/-
Bordignon, Johnston and Starichkova, pages 8 to 13.
Source https://arxiv.org/abs/2207.09452
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamC
import LeanLab.Cai2002.Split1122bLemma7
import LeanLab.Cai2002.GridChord781

open Real Set Finset Filter MeasureTheory

namespace LeanLab.Cai2002

/-- BJS page 8 display 22. The shift bound at and above three has the stated factor. -/
theorem bjs_h_shift_three816 (s : ℝ) (hs : 3 ≤ s) :
    LeanLab.ChenExplicit.hSieve (s - 1) ≤
      (4 * exp 1 / 3) * LeanLab.ChenExplicit.hSieve s := by
  have hp : 0 < s := by linarith
  have hs' : LeanLab.ChenExplicit.hSieve s = (3 / s) * exp (-s) := by
    unfold LeanLab.ChenExplicit.hSieve
    rw [ite_eq_right (by linarith)]
    split_ifs with h
    · have he : s = 3 := by linarith
      simp [he]
    · rw [div_eq_mul_inv]
  rw [hs', show (4 * exp 1 / 3) * (3 / s * exp (-s)) = 4 / s * exp (-(s - 1)) by
    have he : exp 1 * exp (-s) = exp (-(s - 1)) := by rw [← exp_add]; congr 1; ring
    rw [← he]
    ring]
  unfold LeanLab.ChenExplicit.hSieve
  split_ifs with h2 h3
  · have he : s = 3 := by linarith
    rw [he]
    norm_num
    have := exp_pos (-2)
    linarith
  · apply le_mul_of_one_le_left (exp_pos _).le
    exact (le_div_iff₀ hp).mpr (by linarith)
  · rw [← div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    rw [div_le_div_iff₀ (by linarith : 0 < s - 1) hp]
    linarith

/-- BJS page 8, display 22. On the interval from two to three the ratio
of the shifted h to h is exactly the exponential of s minus two. -/
theorem bjs_h_shift_exact_small816 (s : ℝ) (hs : 2 ≤ s) (hs3 : s ≤ 3) :
    LeanLab.ChenExplicit.hSieve (s - 1) = exp (s - 2) * LeanLab.ChenExplicit.hSieve s := by
  have hl : s - 1 ≤ 2 := by linarith
  unfold LeanLab.ChenExplicit.hSieve
  rw [ite_eq_left hl]
  rcases eq_or_lt_of_le hs with rfl | hs'
  · norm_num
  · rw [ite_eq_right (not_le.mpr hs'), ite_eq_left hs3, ← exp_add]
    congr 1
    ring

/-- BJS page 8, display 22. The small interval constant as printed fails
at left cutoff two and right endpoint 2.2. -/
theorem bjs_h_shift_printed_counterexample816 :
    exp ((2 : ℝ) - 2) * LeanLab.ChenExplicit.hSieve (2 + 0.2) <
      LeanLab.ChenExplicit.hSieve ((2 + 0.2) - 1) := by
  rw [bjs_h_shift_exact_small816 _ (by norm_num) (by norm_num)]
  apply mul_lt_mul_of_pos_right
  · rw [exp_lt_exp]
    norm_num
  · unfold LeanLab.ChenExplicit.hSieve
    norm_num
    positivity

/-- BJS page 9 Lemma 10, the bound at s at least three with coefficient 0.8349. -/
theorem bjs_H_three816 (s : ℝ) (hs : 3 ≤ s) :
    bjsH306 s ≤ 0.8349 * s * LeanLab.ChenExplicit.hSieve s := by
  let h := LeanLab.ChenExplicit.hSieve
  have hm (x : ℝ) (hx : 2 ≤ x) : h x = min 1 (3 / x) * exp (-x) := by
    unfold h LeanLab.ChenExplicit.hSieve
    by_cases hx2 : x ≤ 2
    · have he : x = 2 := le_antisymm hx2 hx
      rw [he]
      norm_num
    · rw [ite_eq_right hx2]
      by_cases hx3 : x ≤ 3
      · rw [ite_eq_left hx3, min_eq_left ((le_div_iff₀ (by linarith : 0 < x)).mpr (by linarith)), one_mul]
      · rw [ite_eq_right hx3, min_eq_right ((div_le_iff₀ (by linarith : 0 < x)).mpr (by linarith)),
          div_eq_mul_inv]
  have hd : 0 ≤ s - 3 := by linarith
  let shift := fun x : ℝ => x + (s - 3)
  have hpres : MeasurePreserving shift volume volume :=
    measurePreserving_add_right volume (s - 3)
  have hemb : MeasurableEmbedding shift :=
    (Homeomorph.addRight (s - 3)).isClosedEmbedding.measurableEmbedding
  have hpre : shift ⁻¹' Ioi s = Ioi (3 : ℝ) := by
    ext x
    change s < (x + (s - 3)) ↔ 3 < x
    constructor <;> intro hx <;> linarith
  have ht := hpres.setIntegral_preimage_emb hemb (fun t => h (t - 1)) (Ioi s)
  rw [hpre] at ht
  have hleft := (hpres.integrableOn_comp_preimage hemb (s := Ioi s)).2
    (leaf306_hshift_integrable s (by linarith))
  rw [hpre] at hleft
  have hright := (leaf306_hshift_integrable 3 (by norm_num)).const_mul (exp (3 - s))
  have hle : bjsH306 s ≤ exp (3 - s) * bjsH306 3 := by
    unfold bjsH306
    rw [← ht, ← integral_const_mul]
    refine setIntegral_mono_on hleft hright measurableSet_Ioi fun t ht' => ?_
    have ht3 : 3 < t := ht'
    change h (t + (s - 3) - 1) ≤ exp (3 - s) * h (t - 1)
    rw [hm _ (by linarith), hm _ (by linarith)]
    have hx : (3 : ℝ) / (t + (s - 3) - 1) ≤ 3 / (t - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    rw [show -(t + (s - 3) - 1) = (3 - s) + -(t - 1) by ring, exp_add,
      ← mul_assoc, mul_comm (min 1 (3 / (t + (s - 3) - 1))), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_min_left _ hx)
      (exp_pos _).le) (exp_pos _).le
  have h3 : bjsH306 3 ≤ 0.8349 * (3 * exp (-3)) := by
    have hb := H3_h25
    have he : exp (-2) = exp 1 * exp (-3) := by rw [← exp_add]; norm_num
    rw [he] at hb
    have hco : exp 1 - 1 + 3 * (1998 / 7623) ≤ 0.8349 * 3 := by linarith [exp_one_lt_d9]
    have hm := mul_le_mul_of_nonneg_right hco (exp_pos (-3)).le
    linarith
  have hz : 3 / s ≤ 1 := (div_le_one (by linarith)).mpr hs
  change bjsH306 s ≤ 0.8349 * s * h s
  rw [hm s (by linarith), min_eq_right hz]
  calc
    _ ≤ exp (3 - s) * bjsH306 3 := hle
    _ ≤ exp (3 - s) * (0.8349 * (3 * exp (-3))) :=
      mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    _ = _ := by
      have he : exp (3 - s) * exp (-3) = exp (-s) := by rw [← exp_add]; congr 1; ring
      rw [← he]
      field_simp [show s ≠ 0 by linarith]

/-- BJS pages 8 and 9, displays 25 and 27. The four intermediate
constants bound the tail integral throughout their stated ranges. -/
theorem bjs_H_intermediate816 (s₀ κ s : ℝ)
    (hpair : (s₀ = 2.2 ∧ κ = 0.9557) ∨ (s₀ = 2.4 ∧ κ = 0.9457) ∨
      (s₀ = 2.6 ∧ κ = 0.9261) ∨ (s₀ = 2.8 ∧ κ = 0.8914)) (hs : s₀ ≤ s) :
    bjsH306 s ≤ κ * s * LeanLab.ChenExplicit.hSieve s := by
  have h₂ : 2 < s₀ := by rcases hpair with h | h | h | h <;> linarith [h.1]
  have h₃ : s₀ ≤ 3 := by rcases hpair with h | h | h | h <;> linarith [h.1]
  have hκ : 0.8349 ≤ κ := by rcases hpair with h | h | h | h <;> linarith [h.2]
  have hs₂ : 2 < s := h₂.trans_le hs
  by_cases hs₃ : 3 ≤ s
  · exact (bjs_H_three816 s hs₃).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ (by linarith))
        (hSieve_nonneg306 _ (by linarith)))
  have hs₃' : s ≤ 3 := le_of_lt (lt_of_not_ge hs₃)
  let U (t : ℝ) := exp (t - 2) * (3.9214 - t) / t
  have hanti : AntitoneOn U (Icc 2 3) := by
    let U' (t : ℝ) := exp (t - 2) * ((3.9214 - t) * (t - 1) - t) / t ^ 2
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := U') (convex_Icc 2 3) ?_ ?_ ?_
    · apply ContinuousOn.div (by fun_prop) continuousOn_id
      intro t ht
      exact ne_of_gt ((by norm_num : (0 : ℝ) < 2).trans_le ht.1)
    · intro t ht
      have htt := interior_subset ht
      have ht0 : t ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 2).trans_le htt.1)
      apply HasDerivAt.hasDerivWithinAt
      have hex := ((hasDerivAt_id t).sub_const 2).exp
      have hsub := (hasDerivAt_id t).const_sub (3.9214 : ℝ)
      convert (hex.mul hsub).div (hasDerivAt_id t) ht0 using 1
      all_goals dsimp [U, U']
      all_goals try rfl
      all_goals field_simp
      all_goals ring
    · intro t ht
      have htt := interior_subset ht
      have ht1 : 0 ≤ t - 1 := by linarith [htt.1]
      have hquad : (3.9214 - t) * (t - 1) - t ≤ 0 := by
        nlinarith [sq_nonneg (t - 2), mul_nonneg ht1 (show (0 : ℝ) ≤ 4 - 3.9214 by norm_num)]
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hquad) (sq_nonneg _)
  have hU₀ : U s₀ ≤ κ := by
    have h22 := exp_bound' (x := (0.2 : ℝ)) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    have h24 := exp_bound' (x := (0.4 : ℝ)) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    have h26 := exp_bound' (x := (0.6 : ℝ)) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    have h28 := exp_bound' (x := (0.8 : ℝ)) (by norm_num) (by norm_num) (n := 10) (by norm_num)
    norm_num [sum_range_succ, Nat.factorial] at h22 h24 h26 h28
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hx : (2.2 : ℝ) - 2 = 1 / 5 := by norm_num
      dsimp [U]
      rw [hx, div_le_iff₀ (by norm_num : 0 < (2.2 : ℝ))]
      exact (mul_le_mul_of_nonneg_right h22 (by norm_num)).trans (by norm_num)
    · have hx : (2.4 : ℝ) - 2 = 2 / 5 := by norm_num
      dsimp [U]
      rw [hx, div_le_iff₀ (by norm_num : 0 < (2.4 : ℝ))]
      exact (mul_le_mul_of_nonneg_right h24 (by norm_num)).trans (by norm_num)
    · have hx : (2.6 : ℝ) - 2 = 3 / 5 := by norm_num
      dsimp [U]
      rw [hx, div_le_iff₀ (by norm_num : 0 < (2.6 : ℝ))]
      exact (mul_le_mul_of_nonneg_right h26 (by norm_num)).trans (by norm_num)
    · have hx : (2.8 : ℝ) - 2 = 4 / 5 := by norm_num
      dsimp [U]
      rw [hx, div_le_iff₀ (by norm_num : 0 < (2.8 : ℝ))]
      exact (mul_le_mul_of_nonneg_right h28 (by norm_num)).trans (by norm_num)
  have hU := (hanti ⟨h₂.le, h₃⟩ ⟨hs₂.le, hs₃'⟩ hs).trans hU₀
  have hH3 : bjsH306 3 ≤ 0.9214 * exp (-2) := by
    have h := leaf306_lemma10_25 2 (by norm_num)
    rw [small_h25 _ (by norm_num) (by norm_num)] at h
    norm_num [LeanLab.ChenExplicit.hSieve] at h
    linarith only [h]
  have hh : LeanLab.ChenExplicit.hSieve s = exp (-s) := by
    unfold LeanLab.ChenExplicit.hSieve
    rw [ite_eq_right (not_le.mpr hs₂), ite_eq_left hs₃']
  have he : exp (s - 2) * exp (-s) = exp (-2) := by
    rw [← exp_add]
    congr 1
    ring
  have hspos : 0 < s := by linarith
  rw [hh, small_h25 _ hs₂.le hs₃']
  calc
    _ ≤ (3 - s) * exp (-2) + 0.9214 * exp (-2) := add_le_add le_rfl hH3
    _ = U s * (s * exp (-s)) := by
      dsimp [U]
      rw [← he]
      field_simp
      ring
    _ ≤ κ * s * exp (-s) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hU (by positivity)

/-- BJS page 11 display 34. An affine bound on the cumulative weights
gives an integral upper bound against a decreasing nonnegative function. -/
theorem sum_le_affine_tail816 {ι : Type*} (S : Finset ι) (x w : ι → ℝ) (f : ℝ → ℝ)
    (s a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : ∀ i ∈ S, s ≤ x i)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hf : ∀ u : ℝ, s ≤ u → 0 ≤ f u)
    (hanti : AntitoneOn f (Ici s)) (hI : IntegrableOn f (Ioi s))
    (hcap : ∀ u : ℝ, s ≤ u → ∑ i ∈ S.filter (fun i => x i ≤ u), w i ≤ a + b * (u - s)) :
    ∑ i ∈ S, w i * f (x i) ≤ a * f s + b * ∫ u in Ioi s, f u := by
  classical
  induction S using Finset.strongInductionOn generalizing s a with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨j, hj, hmin⟩ := exists_min_image S x hn
      let t := x j
      let A := a + b * (t - s) - w j
      have hst : s ≤ t := hs j hj
      have hjmem (u : ℝ) (hu : t ≤ u) : j ∈ S.filter (fun i => x i ≤ u) :=
        mem_filter.mpr ⟨hj, hu⟩
      have hA : 0 ≤ A := by
        have hcap' := hcap t hst
        have hjle := single_le_sum (f := w) (fun i hi => hw i (mem_filter.mp hi).1)
          (hjmem t le_rfl)
        dsimp [A]
        linarith
      have hrem (u : ℝ) (hu : t ≤ u) :
          ∑ i ∈ (S.erase j).filter (fun i => x i ≤ u), w i ≤ A + b * (u - t) := by
        have hcap' := hcap u (hst.trans hu)
        rw [← sum_erase_add _ _ (hjmem u hu)] at hcap'
        have hfilter : (S.filter (fun i => x i ≤ u)).erase j =
            (S.erase j).filter (fun i => x i ≤ u) := by
          ext i
          simp only [mem_erase, mem_filter]
          tauto
        rw [hfilter] at hcap'
        dsimp [A]
        linarith
      have hIt : IntegrableOn f (Ioi t) := hI.mono_set (Ioi_subset_Ioi hst)
      have hI' := ih (S.erase j) (erase_ssubset hj) t A hA
        (fun i hi => hmin i (mem_of_mem_erase hi))
        (fun i hi => hw i (mem_of_mem_erase hi))
        (fun u hu => hf u (hst.trans hu))
        (hanti.mono (Ici_subset_Ici.mpr hst)) hIt hrem
      have hrect : (t - s) * f t ≤ ∫ u in s..t, f u := by
        have hint : IntervalIntegrable f volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr (hI.mono_set Ioc_subset_Ioi_self)
        have h := intervalIntegral.integral_mono_on hst
          (intervalIntegrable_const (c := f t)) hint
          (fun u hu => hanti hu.1 hst hu.2)
        simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
      have hsplit := intervalIntegral.integral_interval_add_Ioi hI hIt
      have hfs := mul_le_mul_of_nonneg_left (hanti (Set.mem_Ici.mpr (le_refl s)) (show t ∈ Ici s from hst) hst) ha
      have hr := mul_le_mul_of_nonneg_left hrect hb
      rw [← sum_erase_add _ _ hj]
      dsimp [A, t] at *
      have hsplit' := congrArg (fun c : ℝ => b * c) hsplit
      linarith only [hI', hfs, hr, hsplit']
    · simp only [Finset.not_nonempty_iff_eq_empty] at hn
      rw [hn, sum_empty]
      refine add_nonneg (mul_nonneg ha (hf s le_rfl)) (mul_nonneg hb ?_)
      exact setIntegral_nonneg measurableSet_Ioi fun u hu => hf u hu.le


/-- BJS page 11 display 34. The upper endpoint hypothesis bounds the
cumulative weights after changing from primes to logarithmic arguments. -/
theorem leaf306_stieltjes_large_tp816 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1) (K : ℝ) (hK1 : 1 < K)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (n : ℕ) (hn : 2 ≤ n) (B : ℝ) (hB : 0 ≤ B) (D : ℝ) (hD0 : 0 < D)
    (hs : 3 ≤ log D / log z) :
    ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          B * LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        ((K - 1) * (bjsF306 (n - 1) (log D / log z - 1) +
            B * LeanLab.ChenExplicit.hSieve (log D / log z - 1)) +
          K / (log D / log z) * ∫ t in Set.Ioi (log D / log z),
            (bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1))) := by
  classical
  let s := log D / log z
  let S := LeanLab.ChenExplicit.primesBelowIn P z
  let V := ∏ p ∈ S, (1 - g p)
  let x := fun p : ℕ => log D / log (p : ℝ)
  let w := fun p : ℕ => g p * ∏ q ∈ S.filter (fun q => q < p), (1 - g q)
  let f := fun t : ℝ => bjsF306 (n - 1) (t - 1) + B * LeanLab.ChenExplicit.hSieve (t - 1)
  have hSz {p : ℕ} (hp : p ∈ S) : (p : ℝ) < z ∧ p ∈ P := mem_S_tp306.mp hp
  have hp1 {p : ℕ} (hp : p ∈ S) : (1 : ℝ) < p := by
    exact_mod_cast (hP p (hSz hp).2).one_lt
  have hLz : 0 < log z := log_pos (by linarith)
  have hs0 : 0 < s := by linarith
  have hlogD : 0 < log D := by
    change 3 ≤ log D / log z at hs
    have := (le_div_iff₀ hLz).mp hs
    linarith
  have hV : 0 < V := prod_pos fun p hp => by linarith [(hgp p (hSz hp).2).2]
  have hbase (p : ℕ) (hp : p ∈ S) : s < x p := by
    exact div_lt_div_of_pos_left hlogD (log_pos (hp1 hp))
      (log_lt_log (by linarith [hp1 hp]) (hSz hp).1)
  have hw (p : ℕ) (hp : p ∈ S) : 0 ≤ w p := by
    apply mul_nonneg (hgp p (hSz hp).2).1
    exact prod_nonneg fun q hq => by linarith [(hgp q (hSz (mem_filter.mp hq).1).2).2]
  have hpar (t : ℝ) (ht : s ≤ t) :
      (Odd (n - 1) ∧ 1 ≤ t - 1) ∨ (Even (n - 1) ∧ 2 ≤ t - 1) := by
    rcases Nat.even_or_odd (n - 1) with he | ho
    · exact Or.inr ⟨he, by linarith⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hf (t : ℝ) (ht : s ≤ t) : 0 ≤ f t := add_nonneg
    (leaf306_fn_nonneg _ _ (hpar t ht))
    (mul_nonneg hB (hSieve_nonneg306 _ (by linarith)))
  have hanti : AntitoneOn f (Ici s) := by
    intro a ha b hb hab
    exact add_le_add (fn_antitone1122 (n - 1) (by omega) (a - 1) (b - 1)
      (hpar a ha) (sub_le_sub_right hab _))
      (mul_le_mul_of_nonneg_left (hSieve_antitone1122
        (show a - 1 ∈ Ici (1 : ℝ) from by change s ≤ a at ha; change 1 ≤ a - 1; linarith)
        (show b - 1 ∈ Ici (1 : ℝ) from by change s ≤ b at hb; change 1 ≤ b - 1; linarith)
        (sub_le_sub_right hab _)) hB)
  have hintF : IntegrableOn (fun t => bjsF306 (n - 1) (t - 1)) (Ioi s) := by
    exact integrableOn_shift1122 (n - 1) (by omega) s (by linarith)
      (fun t ht => hpar t ht.le) (fn_antitone1122 (n - 1) (by omega))
  have hint : IntegrableOn f (Ioi s) :=
    hintF.add ((leaf306_hshift_integrable s (by linarith)).const_mul B)
  have hcap (u : ℝ) (hu : s ≤ u) :
      ∑ p ∈ S.filter (fun p => x p ≤ u), w p ≤ V * (K - 1) + V * (K / s) * (u - s) := by
    by_cases he : u = s
    · subst u
      have hh : S.filter (fun p => x p ≤ s) = ∅ :=
        filter_eq_empty_iff.mpr fun p hp => not_le.mpr (hbase p hp)
      rw [hh, sum_empty, sub_self, mul_zero, add_zero]
      exact mul_nonneg hV.le (by linarith)
    have hu0 : 0 < u := hs0.trans_le hu
    let v := exp (log D / u)
    have hv1 : 1 < v := by
      change 1 < exp (log D / u)
      rw [← exp_zero, exp_lt_exp]
      exact div_pos hlogD hu0
    have hvz : v < z := by
      change exp (log D / u) < z
      conv_rhs => rw [← exp_log (show 0 < z by linarith)]
      rw [exp_lt_exp, div_lt_iff₀ hu0, mul_comm]
      exact (div_lt_iff₀ hLz).mp (lt_of_le_of_ne hu (Ne.symm he))
    have hwf : S.filter (fun p => x p ≤ u) = S.filter (fun p : ℕ => v ≤ (p : ℝ)) := by
      apply filter_congr
      intro p hp
      change log D / log (p : ℝ) ≤ u ↔ exp (log D / u) ≤ (p : ℝ)
      conv_rhs => rhs; rw [← exp_log (show (0 : ℝ) < p by linarith [hp1 hp])]
      rw [div_le_iff₀ (log_pos (hp1 hp)), exp_le_exp, div_le_iff₀ hu0, mul_comm u]
    rw [hwf]
    change (∑ p ∈ S.filter (fun p : ℕ => v ≤ (p : ℝ)),
      g p * ∏ q ∈ S.filter (fun q : ℕ => q < p), (1 - g q)) ≤ _
    rw [telescope_lb306]
    let W := ∏ p ∈ S.filter (fun p : ℕ => v ≤ (p : ℝ)), (1 - g p)
    have hW : 0 < W := prod_pos fun p hp => by linarith [(hgp p (hSz (mem_filter.mp hp).1).2).2]
    have hprod : W * (∏ p ∈ S.filter (fun p : ℕ => (p : ℝ) < v), (1 - g p)) = V := by
      unfold W V
      rw [← prod_filter_mul_prod_filter_not S (fun p : ℕ => v ≤ (p : ℝ))]
      simp only [not_le]
    have hi := h29 z v hv1 hvz le_rfl
    rw [prod_inv_distrib] at hi
    change W⁻¹ ≤ K * (log z / log v) at hi
    have hr : log z / log v = u / s := by
      dsimp [v, s]
      rw [log_exp]
      field_simp
    rw [hr] at hi
    have hA : (∏ p ∈ S.filter (fun p : ℕ => (p : ℝ) < v), (1 - g p)) = V * W⁻¹ := by
      rw [← hprod]
      field_simp
    rw [hA]
    have hmul := mul_le_mul_of_nonneg_left hi hV.le
    have hEq : V * (K * (u / s)) - V = V * (K - 1) + V * (K / s) * (u - s) := by
      field_simp [hs0.ne']
      ring
    rw [← hEq]
    exact sub_le_sub_right hmul V
  have h := sum_le_affine_tail816 S x w f s (V * (K - 1)) (V * (K / s))
    (mul_nonneg hV.le (by linarith)) (by positivity) (fun p hp => (hbase p hp).le)
    hw hf hanti hint hcap
  have heq (p : ℕ) (hp : p ∈ S) :
      S.filter (fun q => q < p) = LeanLab.ChenExplicit.primesBelowIn P (p : ℝ) := by
    ext q
    rw [mem_filter, mem_S_tp306, mem_S_tp306]
    constructor
    · rintro ⟨⟨_, hqP⟩, hqp⟩
      exact ⟨by exact_mod_cast hqp, hqP⟩
    · rintro ⟨hqp, hqP⟩
      exact ⟨⟨hqp.trans (hSz hp).1, hqP⟩, by exact_mod_cast hqp⟩
  calc
    _ = ∑ p ∈ S, w p * f (x p) := by
      apply sum_congr rfl
      intro p hp
      dsimp only [w, f, x]
      rw [heq p hp, log_div hD0.ne' (by linarith [hp1 hp] : (p : ℝ) ≠ 0),
        sub_div, div_self (log_pos (hp1 hp)).ne']
    _ ≤ _ := h
    _ = _ := by
      change V * (K - 1) * f s + V * (K / s) * (∫ t in Ioi s, f t) =
        V * ((K - 1) * f s + K / s * (∫ t in Ioi s, f t))
      ring

/-- BJS pages 11 to 12, displays 35 to 38. The arithmetic comparison
uses the display 18 majorant and the large s constants of Lemmas 9 and 10. -/
theorem leaf306_stieltjes_large_arith_tp816 (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (s : ℝ) (hs : 3 ≤ s) :
    (K - 1) * (bjsF306 (n - 1) (s - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (s - 1)) +
      K / s * ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1)) ≤
    bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  let h := LeanLab.ChenExplicit.hSieve
  let t := bjsTau306 c ε (m + 1)
  let U := ε * t * exp 2
  let γ := 4 * exp 1 / 3
  let κ : ℝ := 0.8349
  let p := c (m + 1) ^ m
  let q := c (m + 2) ^ (m + 1)
  let ξ := bjsXi306 γ κ ε p q t
  have hT : 0 < t := tau_pos_tp306 c hc ε hε.le m
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hp : 0 ≤ p := pow_nonneg (hc _).le _
  have hq : 0 ≤ q := pow_nonneg (hc _).le _
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hκ : 0 ≤ κ := by norm_num [κ]
  have hK : 0 < K := by linarith
  have hεK : K - 1 ≤ ε := by linarith
  have hs0 : 0 < s := by linarith
  have hh : 0 ≤ h s := hSieve_nonneg306 s hs0.le
  have hh' : 0 ≤ h (s - 1) := hSieve_nonneg306 (s - 1) (by linarith)
  have hpar (k : ℕ) (x : ℝ) (hx : 2 ≤ x) :
      (Odd k ∧ 1 ≤ x) ∨ (Even k ∧ 2 ≤ x) := by
    rcases Nat.even_or_odd k with he | ho
    · exact Or.inr ⟨he, hx⟩
    · exact Or.inl ⟨ho, by linarith⟩
  have hpF : bjsF306 (m + 1) (s - 1) ≤ 2 * exp 2 * p * h (s - 1) := by
    simpa [p, h] using h18 (m + 1) (by omega) (s - 1) (hpar _ _ (by linarith))
  have hqF : bjsF306 (m + 2) s ≤ 2 * exp 2 * q * h s := by
    simpa [q, h] using h18 (m + 2) (by omega) s (hpar _ _ (by linarith))
  have hshift : h (s - 1) ≤ γ * h s := bjs_h_shift_three816 s hs
  have h35 : (K - 1) * bjsF306 (m + 1) (s - 1) ≤ ε * (2 * exp 2 * p) * (γ * h s) := by
    calc
      _ ≤ (K - 1) * (2 * exp 2 * p * h (s - 1)) :=
        mul_le_mul_of_nonneg_left hpF (by linarith)
      _ ≤ ε * (2 * exp 2 * p * h (s - 1)) :=
        mul_le_mul_of_nonneg_right hεK (by positivity)
      _ = ε * (2 * exp 2 * p) * h (s - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift (by positivity)
  have h36 : (K - 1) * (U * h (s - 1)) ≤ ε * U * (γ * h s) := by
    calc
      _ ≤ ε * (U * h (s - 1)) := mul_le_mul_of_nonneg_right hεK (by positivity)
      _ = ε * U * h (s - 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hshift (by positivity)
  have hrec : (∫ x in Ioi s, bjsF306 (m + 1) (x - 1)) / s = bjsF306 (m + 2) s := by
    rw [bjsF306]
    dsimp only
    split_ifs with hcase
    · have he : s = 3 := by linarith [hcase.2]
      simp [he]
    · rfl
  have h37 : (K / s) * (∫ x in Ioi s, bjsF306 (m + 1) (x - 1)) ≤
      bjsF306 (m + 2) s + ε * (2 * exp 2 * q * h s) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, hrec]
    have h0 := mul_le_mul_of_nonneg_left hqF (show 0 ≤ K - 1 by linarith)
    have h1 := mul_le_mul_of_nonneg_right hεK (show 0 ≤ 2 * exp 2 * q * h s by positivity)
    linarith
  have h38 : (K / s) * (U * bjsH306 s) ≤ (1 + ε) * κ * U * h s := by
    calc
      _ ≤ (K / s) * (U * (κ * s * h s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bjs_H_three816 s hs) hU) (by positivity)
      _ = K * (κ * U * h s) := by field_simp
      _ ≤ (1 + ε) * (κ * U * h s) := mul_le_mul_of_nonneg_right hKε.le (by positivity)
      _ = _ := by ring
  have hτ : t * ξ ≤ bjsTau306 c ε (m + 2) := by
    simp only [bjsTau306]
    split_ifs
    · exact mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) hT.le
    · exact mul_le_mul_of_nonneg_left (le_max_left _ _) hT.le
  have hintF : IntegrableOn (fun x => bjsF306 (m + 1) (x - 1)) (Ioi s) := by
    exact integrableOn_shift1122 (m + 1) (by omega) s (by linarith)
      (fun t ht => hpar _ _ (by linarith)) (fn_antitone1122 (m + 1) (by omega))
  have hintH := (leaf306_hshift_integrable s (by linarith)).const_mul U
  change (K - 1) * (bjsF306 (m + 1) (s - 1) + U * h (s - 1)) +
      K / s * (∫ x in Ioi s, (bjsF306 (m + 1) (x - 1) + U * h (x - 1))) ≤
    bjsF306 (m + 2) s + ε * bjsTau306 c ε (m + 2) * exp 2 * h s
  rw [integral_add hintF hintH, integral_const_mul]
  have hsum :
      ε * (2 * exp 2 * p) * (γ * h s) + ε * U * (γ * h s) +
        ε * (2 * exp 2 * q * h s) + (1 + ε) * κ * U * h s =
      ε * (t * ξ) * exp 2 * h s := by
    dsimp only [U, ξ, bjsXi306]
    field_simp
    ring
  have hlast : ε * (t * ξ) * exp 2 * h s ≤ ε * bjsTau306 c ε (m + 2) * exp 2 * h s := by
    gcongr
  have h38' : K / s * (U * ∫ x in Ioi s, h (x - 1)) ≤ (1 + ε) * κ * U * h s := h38
  rw [mul_add, mul_add]
  refine (add_le_add (add_le_add h35 h36) (add_le_add h37 h38')).trans ?_
  calc
    _ = bjsF306 (m + 2) s + (ε * (2 * exp 2 * p) * (γ * h s) +
        ε * U * (γ * h s) + ε * (2 * exp 2 * q * h s) + (1 + ε) * κ * U * h s) := by ring
    _ ≤ _ := add_le_add le_rfl (hsum.le.trans hlast)

example : (type_of% @leaf306_stieltjes_large_tp) = (type_of% @leaf306_stieltjes_large_tp816) := rfl
example : (type_of% @leaf306_stieltjes_large_arith_tp) = (type_of% @leaf306_stieltjes_large_arith_tp816) := rfl


/-- BJS pages 12 and 13, display 39. The arithmetic comparison for odd n
and small s uses the display 18 majorant and the constant from display 26. -/
theorem bjs_stieltjes_odd_arith816 (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (hnodd : Odd n) (s : ℝ) (hs : 1 ≤ s) (hs3 : s ≤ 3) :
    (3 * K / s) * ((K - 1) * (bjsF306 (n - 1) 2 +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve 2) +
      K / 3 * ∫ t in Set.Ioi (3 : ℝ), (bjsF306 (n - 1) (t - 1) +
        (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1))) ≤
    bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [show m + 2 - 1 = m + 1 by omega]
  let h := LeanLab.ChenExplicit.hSieve
  let t := bjsTau306 c ε (m + 1)
  let U := ε * t * exp 2
  let p := c (m + 1) ^ m
  let q := c (m + 2) ^ (m + 1)
  let ξ := (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * p / t + 2 * (2 + ε) * q / t)
  have hT : 0 < t := tau_pos_tp306 c hc ε hε.le m
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hp : 0 ≤ p := pow_nonneg (hc _).le _
  have hq : 0 ≤ q := pow_nonneg (hc _).le _
  have hK : 0 < K := by linarith
  have hK0 : 0 ≤ K - 1 := by linarith
  have hεK : K - 1 ≤ ε := by linarith
  have hs0 : 0 < s := by linarith
  have hh : 0 ≤ h s := hSieve_nonneg306 s hs0.le
  have hh2 : 0 ≤ h 2 := hSieve_nonneg306 2 (by norm_num)
  have hpar : Even (m + 1) := by obtain ⟨k, hk⟩ := hnodd; exact ⟨k, by omega⟩
  have hpF : bjsF306 (m + 1) 2 ≤ 2 * exp 2 * p * h 2 := by
    simpa [p, h] using h18 (m + 1) (by omega) 2 (Or.inr ⟨hpar, le_rfl⟩)
  have hqF : bjsF306 (m + 2) s ≤ 2 * exp 2 * q * h s := by
    simpa [q, h] using h18 (m + 2) (by omega) s (Or.inl ⟨hnodd, hs⟩)
  have hshift : h 2 ≤ s * h s := by
    dsimp only [h]
    unfold LeanLab.ChenExplicit.hSieve
    rw [ite_eq_left le_rfl]
    by_cases h2 : s ≤ 2
    · rw [ite_eq_left h2]
      exact le_mul_of_one_le_left (exp_pos _).le hs
    · rw [ite_eq_right h2, ite_eq_left hs3]
      have he := exp_one_lt_d9
      have hls : exp (s - 2) ≤ s := by
        let θ := s - 2
        have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
        have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
        have hec : exp θ ≤ (1 - θ) * exp 0 + θ * exp 1 := by
          have hh := convexOn_exp.2 (by simp : (0 : ℝ) ∈ Set.univ)
            (by simp : (1 : ℝ) ∈ Set.univ) (by linarith : 0 ≤ 1 - θ) hθ0 (by ring)
          simpa using hh
        rw [exp_zero] at hec
        dsimp [θ] at *
        nlinarith [mul_nonneg hθ0 (show 0 ≤ 3 - exp 1 by linarith)]
      calc
        _ = exp (s - 2) * exp (-s) := by rw [← exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hls (exp_pos _).le
  have hstart : 3 * K * (K - 1) ≤ 3 * (1 + ε) * ε := by
    nlinarith [mul_le_mul hKε.le hεK hK0 (by positivity : 0 ≤ 1 + ε)]
  have hF : (3 * K / s) * (K - 1) * bjsF306 (m + 1) 2 ≤
      6 * (1 + ε) * ε * exp 2 * p * h s := by
    calc
      _ ≤ (3 * K / s) * (K - 1) * (2 * exp 2 * p * h 2) :=
        mul_le_mul_of_nonneg_left hpF (by positivity)
      _ ≤ (3 * K / s) * (K - 1) * (2 * exp 2 * p * (s * h s)) := by gcongr
      _ = (3 * K * (K - 1)) * (2 * exp 2 * p * h s) := by field_simp
      _ ≤ (3 * (1 + ε) * ε) * (2 * exp 2 * p * h s) :=
        mul_le_mul_of_nonneg_right hstart (by positivity)
      _ = _ := by ring
  have hH : (3 * K / s) * (K - 1) * (U * h 2) ≤ 3 * (1 + ε) * ε * (U * h s) := by
    calc
      _ ≤ (3 * K / s) * (K - 1) * (U * (s * h s)) := by gcongr
      _ = (3 * K * (K - 1)) * (U * h s) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hstart (by positivity)
  have hKsq : K ^ 2 ≤ (1 + ε) ^ 2 := pow_le_pow_left₀ hK.le hKε.le 2
  have hrec : (∫ x in Ioi (3 : ℝ), bjsF306 (m + 1) (x - 1)) / s = bjsF306 (m + 2) s := by
    rw [bjsF306]
    dsimp only
    rw [ite_eq_left ⟨hnodd, hs3⟩]
  have hintF : IntegrableOn (fun x => bjsF306 (m + 1) (x - 1)) (Ioi (3 : ℝ)) := by
    exact integrableOn_shift1122 (m + 1) (by omega) 3 (by norm_num)
      (fun x hx => Or.inr ⟨hpar, by linarith [hx]⟩)
      (fn_antitone1122 (m + 1) (by omega))
  have hintH := (leaf306_hshift_integrable 3 (by norm_num)).const_mul U
  have hFI : K ^ 2 / s * (∫ x in Ioi (3 : ℝ), bjsF306 (m + 1) (x - 1)) ≤
      bjsF306 (m + 2) s + 2 * (2 + ε) * ε * exp 2 * q * h s := by
    rw [div_mul_eq_mul_div, mul_div_assoc, hrec]
    have h1 : 0 ≤ K ^ 2 - 1 := by nlinarith
    have h2 : K ^ 2 - 1 ≤ (2 + ε) * ε := by nlinarith only [hKsq]
    have h := (mul_le_mul_of_nonneg_left hqF h1).trans
      (mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 * exp 2 * q * h s by positivity))
    linarith only [h]
  have hHI : K ^ 2 / s * (U * ∫ x in Ioi (3 : ℝ), h (x - 1)) ≤
      ((1 + ε) ^ 2 * 0.9214) * (U * h s) := by
    calc
      _ ≤ K ^ 2 / s * (U * (0.9214 * s * h s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (leaf306_lemma10_26 s hs hs3) hU) (by positivity)
      _ = (K ^ 2 * 0.9214) * (U * h s) := by field_simp
      _ ≤ _ := by gcongr
  have hτ : t * ξ ≤ bjsTau306 c ε (m + 2) := by
    simp only [bjsTau306]
    split_ifs with hE
    · exact (Nat.not_even_iff_odd.mpr hnodd hE).elim
    · exact mul_le_mul_of_nonneg_left (le_max_right _ _) hT.le
  have hκ : 3 * (1 + ε) * ε + (1 + ε) ^ 2 * 0.9214 ≤ 0.9214 + (5 + 4 * ε) * ε := by
    nlinarith [sq_nonneg ε]
  have hbudget : (3 * (1 + ε) * ε + (1 + ε) ^ 2 * 0.9214) * (U * h s) ≤
       (0.9214 + (5 + 4 * ε) * ε) * (U * h s) :=
    mul_le_mul_of_nonneg_right hκ (by positivity)
  have hsum : 6 * (1 + ε) * ε * exp 2 * p * h s +
      2 * (2 + ε) * ε * exp 2 * q * h s + (0.9214 + (5 + 4 * ε) * ε) * (U * h s) =
        ε * (t * ξ) * exp 2 * h s := by
    dsimp only [U, ξ]
    field_simp
    ring
  have hlast : ε * (t * ξ) * exp 2 * h s ≤ ε * bjsTau306 c ε (m + 2) * exp 2 * h s := by
    gcongr
  change (3 * K / s) * ((K - 1) * (bjsF306 (m + 1) 2 + U * h 2) +
    K / 3 * ∫ x in Ioi (3 : ℝ), (bjsF306 (m + 1) (x - 1) + U * h (x - 1))) ≤ _
  rw [integral_add hintF hintH, integral_const_mul]
  calc
    _ = ((3 * K / s) * (K - 1) * bjsF306 (m + 1) 2 +
          (3 * K / s) * (K - 1) * (U * h 2)) +
        (K ^ 2 / s * (∫ x in Ioi (3 : ℝ), bjsF306 (m + 1) (x - 1)) +
          K ^ 2 / s * (U * ∫ x in Ioi (3 : ℝ), h (x - 1))) := by ring
    _ ≤ _ := add_le_add (add_le_add hF hH) (add_le_add hFI hHI)
    _ = bjsF306 (m + 2) s + (6 * (1 + ε) * ε * exp 2 * p * h s +
        2 * (2 + ε) * ε * exp 2 * q * h s +
        (3 * (1 + ε) * ε + (1 + ε) ^ 2 * 0.9214) * (U * h s)) := by ring
    _ ≤ _ := add_le_add le_rfl ((add_le_add le_rfl hbudget).trans (hsum.le.trans hlast))

open Classical in
/-- BJS pages 12 and 13, display 39. For odd n the cube cutoff places
the sum at ratio three. The two endpoint dimension bound returns it
to V at the original cutoff. The display 18 majorant is a hypothesis. -/
theorem leaf306_stieltjes_small_odd_tp816 (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ)
    (hz : 2 ≤ z) (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (hnodd : Odd n) (D : ℝ) (hD0 : 0 < D)
    (hs : 1 ≤ log D / log z) (hs3 : log D / log z < 3) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  let s := log D / log z
  let z' := D ^ (1 / 3 : ℝ)
  let S (u : ℝ) := LeanLab.ChenExplicit.primesBelowIn P u
  let V (u : ℝ) := ∏ q ∈ S u, (1 - g q)
  let B := ε * bjsTau306 c ε (n - 1) * exp 2
  let φ := fun x : ℝ => bjsF306 (n - 1) x + B * LeanLab.ChenExplicit.hSieve x
  have hτ : 0 ≤ bjsTau306 c ε (n - 1) := by
    simpa [show n - 2 + 1 = n - 1 by omega] using (tau_pos_tp306 c hc ε hε.le (n - 2)).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLz : 0 < log z := log_pos (by linarith)
  have hLD : 0 < log D := by
    have h := (one_le_div hLz).mp hs
    exact hLz.trans_le h
  have hlog' : log z' = log D / 3 := by dsimp [z']; rw [log_rpow hD0]; ring
  have hz'0 : 0 < z' := by dsimp [z']; positivity
  have hLz' : 0 < log z' := by rw [hlog']; positivity
  have hz'1 : 1 < z' := (log_pos_iff hz'0.le).mp hLz'
  have hz' : z' < z := by
    apply (log_lt_log_iff hz'0 (by linarith : 0 < z)).mp
    rw [hlog']
    have h := (div_lt_iff₀ hLz).mp hs3
    linarith
  have hratio : log D / log z' = 3 := by
    rw [hlog']
    field_simp
  have hcube : z' ^ 3 = D := by
    dsimp [z']
    rw [← rpow_natCast, ← rpow_mul hD0.le]
    norm_num
  have hfilter : (S z).filter (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D) = S z' := by
    ext p
    simp only [S, mem_filter, mem_S_tp306, hnodd, true_implies]
    have hiff : (p : ℝ) ^ 3 < D ↔ (p : ℝ) < z' := by
      rw [← hcube]
      exact pow_lt_pow_iff_left₀ (Nat.cast_nonneg p) hz'0.le (by norm_num)
    rw [hiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hz', h.2⟩, h.1⟩⟩
  have hV (u : ℝ) : 0 < V u :=
    prod_pos fun p hp => sub_pos.mpr (hgp p (mem_S_tp306.mp hp).2).2
  change (∑ p ∈ (S z).filter (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
    g p * V (p : ℝ) * φ (log (D / (p : ℝ)) / log (p : ℝ))) ≤
    V z * (bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s)
  rw [hfilter]
  by_cases hz'2 : 2 ≤ z'
  · let W := ∏ p ∈ (S z).filter (fun p : ℕ => z' ≤ (p : ℝ)), (1 - g p)
    have hW : 0 < W := prod_pos fun p hp =>
      sub_pos.mpr (hgp p (mem_S_tp306.mp (mem_filter.mp hp).1).2).2
    have hsfilter : (S z).filter (fun p : ℕ => ¬ z' ≤ (p : ℝ)) = S z' := by
      ext p
      simp only [S, mem_filter, mem_S_tp306, not_le]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hz', h.2⟩, h.1⟩⟩
    have hsplit : W * V z' = V z := by
      unfold W V
      rw [← hsfilter, prod_filter_mul_prod_filter_not]
    have hVeq : V z' = V z * W⁻¹ := by rw [← hsplit]; field_simp
    have hdim := h29 z z' hz'1 hz' le_rfl
    rw [prod_inv_distrib] at hdim
    change W⁻¹ ≤ K * (log z / log z') at hdim
    have hquot : K * (log z / log z') = 3 * K / s := by
      rw [hlog']
      dsimp [s]
      field_simp
    have hVle : V z' ≤ V z * (3 * K / s) := by
      rw [hVeq, ← hquot]
      exact mul_le_mul_of_nonneg_left hdim (hV z).le
    have hsum := leaf306_stieltjes_large_tp816 P hP z' hz'2 g hgp K hK1
      (fun w u hu huw hw => h29 w u hu huw (hw.trans hz'.le)) n hn B hB D hD0
      (by rw [hratio])
    rw [hratio, show (3 : ℝ) - 1 = 2 by norm_num] at hsum
    let J := (K - 1) * φ 2 + K / 3 * ∫ x in Ioi (3 : ℝ), φ (x - 1)
    have hEven : Even (n - 1) := by obtain ⟨k, hk⟩ := hnodd; exact ⟨k, by omega⟩
    have hφ (x : ℝ) (hx : 2 ≤ x) : 0 ≤ φ x :=
      add_nonneg (leaf306_fn_nonneg _ _ (Or.inr ⟨hEven, hx⟩))
        (mul_nonneg hB (hSieve_nonneg306 x (by linarith)))
    have hJ : 0 ≤ J := by
      refine add_nonneg (mul_nonneg (by linarith) (hφ 2 le_rfl)) (mul_nonneg (by linarith) ?_)
      exact setIntegral_nonneg measurableSet_Ioi fun x hx => hφ _ (by linarith [show 3 < x from hx])
    have hA := bjs_stieltjes_odd_arith816 ε hε K hK1 hKε c hc h18 n hn hnodd s hs hs3.le
    calc
      _ ≤ V z' * J := hsum
      _ ≤ (V z * (3 * K / s)) * J := mul_le_mul_of_nonneg_right hVle hJ
      _ = V z * ((3 * K / s) * J) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hA (hV z).le
  · have hS : S z' = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpz, hpP⟩ := mem_S_tp306.mp hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hpP).two_le
      linarith
    have hτn : 0 ≤ bjsTau306 c ε n := by
      simpa [show n - 1 + 1 = n by omega] using (tau_pos_tp306 c hc ε hε.le (n - 1)).le
    rw [hS, sum_empty]
    exact mul_nonneg (hV z).le
      (add_nonneg (leaf306_fn_nonneg _ _ (Or.inl ⟨hnodd, hs⟩))
        (mul_nonneg (by positivity) (hSieve_nonneg306 s (show 0 ≤ s by linarith [show 1 ≤ s from hs]))))

open Classical in
/-- BJS pages 11 to 13, displays 34 to 39. Only the even small ratio
comparison is supplied separately. The display 18 majorant is a hypothesis. -/
theorem leaf306_stieltjes_tp_of_even_small816
    (P : Set ℕ) (hP : ∀ p ∈ P, p.Prime) (z : ℝ) (hz : 2 ≤ z)
    (g : ArithmeticFunction ℝ) (hgp : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K) (hKε : K < 1 + ε)
    (h29 : ∀ w u : ℝ, 1 < u → u < w → w ≤ z →
      ∏ p ∈ (LeanLab.ChenExplicit.primesBelowIn P w).filter (fun p : ℕ => u ≤ (p : ℝ)),
        (1 - g p)⁻¹ ≤ K * (log w / log u))
    (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (D : ℝ) (hD0 : 0 < D)
    (hs : (Odd n ∧ 1 ≤ log D / log z) ∨ (Even n ∧ 2 ≤ log D / log z))
    (hSmallEven : Even n → log D / log z < 3 →
      ∑ p ∈ LeanLab.ChenExplicit.primesBelowIn P z,
        g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
          (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
            ε * bjsTau306 c ε (n - 1) * exp 2 *
              LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
        (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
          (bjsF306 n (log D / log z) +
            ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z))) :
    ∑ p ∈ (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D),
      g p * (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P (p : ℝ), (1 - g q)) *
        (bjsF306 (n - 1) (log (D / (p : ℝ)) / log (p : ℝ)) +
          ε * bjsTau306 c ε (n - 1) * exp 2 *
            LeanLab.ChenExplicit.hSieve (log (D / (p : ℝ)) / log (p : ℝ))) ≤
      (∏ q ∈ LeanLab.ChenExplicit.primesBelowIn P z, (1 - g q)) *
        (bjsF306 n (log D / log z) +
          ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve (log D / log z)) := by
  by_cases h3 : 3 ≤ log D / log z
  · have hlogz : 0 < log z := log_pos (by linarith)
    have hD3 : z ^ 3 ≤ D := by
      apply (log_le_log_iff (show 0 < z ^ 3 by positivity) hD0).mp
      rw [log_pow, Nat.cast_ofNat]
      exact (le_div_iff₀ hlogz).mp h3
    have hfilter : (LeanLab.ChenExplicit.primesBelowIn P z).filter
        (fun p : ℕ => Odd n → (p : ℝ) ^ 3 < D) = LeanLab.ChenExplicit.primesBelowIn P z :=
      filter_true_of_mem fun p hp _ =>
        (pow_lt_pow_left₀ (mem_S_tp306.mp hp).1 (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)).trans_le hD3
    rw [hfilter]
    have hτ : 0 ≤ bjsTau306 c ε (n - 1) := by
      simpa [show n - 2 + 1 = n - 1 by omega] using (tau_pos_tp306 c hc ε hε.le (n - 2)).le
    have hB : 0 ≤ ε * bjsTau306 c ε (n - 1) * exp 2 := by positivity
    have h1 := leaf306_stieltjes_large_tp816 P hP z hz g hgp K hK1 h29 n hn _ hB D hD0 h3
    have h2 := leaf306_stieltjes_large_arith_tp816 ε hε K hK1 hKε c hc h18 n hn _ h3
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (V_nonneg306 P z g hgp))
  · obtain ⟨ho, h₁⟩ | ⟨he, _⟩ := hs
    · exact leaf306_stieltjes_small_odd_tp816 P hP z hz g hgp ε hε K hK1 hKε h29 c hc h18
        n hn ho D hD0 h₁ (lt_of_not_ge h3)
    · have ho : ¬ Odd n := by exact Nat.not_odd_iff_even.mpr he
      simp only [ho, false_implies, filter_true]
      exact hSmallEven he (lt_of_not_ge h3)

/-- BJS page 8, displays 16, 17 and 21. The chord bound on a nonnegative
antitone suffix still holds after each suffix is divided by its own node.
The nodes lie in a single branch of the mesh recurrence. -/
theorem antitone_suffix_div_chord816 (f : ℕ → ℝ) (hf : Antitone f) (hf0 : ∀ i, 0 ≤ f i)
    (a b c d : ℕ) (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ((c - a : ℕ) : ℝ) * ((∑ i ∈ Ico b d, f i) / b) ≤
      ((c - b : ℕ) : ℝ) * ((∑ i ∈ Ico a d, f i) / a) +
        ((b - a : ℕ) : ℝ) * ((∑ i ∈ Ico c d, f i) / c) := by
  let X := ∑ i ∈ Ico a d, f i
  let Y := ∑ i ∈ Ico b d, f i
  let Z := ∑ i ∈ Ico c d, f i
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans_le hab)
  have hc0 : (0 : ℝ) < c := Nat.cast_pos.mpr ((ha.trans_le hab).trans_le hbc)
  have hXZ : Z ≤ X := sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico_left (hab.trans hbc))
    (fun i _ _ => hf0 i)
  have hZa : Z / (c : ℝ) ≤ X / a :=
    (div_le_div_of_nonneg_left (sum_nonneg fun i _ => hf0 i) ha0 (by exact_mod_cast hab.trans hbc)).trans
      (div_le_div_of_nonneg_right hXZ ha0.le)
  have hch := antitone_suffix_chord781 f hf a b c d hab hbc hcd
  push_cast [Nat.cast_sub hab, Nat.cast_sub hbc, Nat.cast_sub (hab.trans hbc)] at hch ⊢
  change ((c : ℝ) - a) * (Y / b) ≤ ((c : ℝ) - b) * (X / a) + ((b : ℝ) - a) * (Z / c)
  have hb_a : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  have hc_b : (b : ℝ) ≤ c := Nat.cast_le.mpr hbc
  have hgap :
      ((c : ℝ) - b) * (X / a) + ((b : ℝ) - a) * (Z / c) -
          (((c : ℝ) - b) * X + ((b : ℝ) - a) * Z) / b =
        (((c : ℝ) - b) * ((b : ℝ) - a) / b) * (X / a - Z / c) := by
    field_simp
    ring
  have hn : 0 ≤ (((c : ℝ) - b) * ((b : ℝ) - a) / b) * (X / a - Z / c) :=
    mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hc_b) (sub_nonneg.mpr hb_a)) hb0.le)
      (sub_nonneg.mpr hZa)
  calc
    _ = (((c : ℝ) - a) * Y) / b := by ring
    _ ≤ (((c : ℝ) - b) * X + ((b : ℝ) - a) * Z) / b :=
      div_le_div_of_nonneg_right hch hb0.le
    _ ≤ _ := sub_nonneg.mp (hgap.symm ▸ hn)

/-- BJS pages 6 to 8, displays 18 and 21. At a mesh argument at least
thirteen the next fine rectangle row obeys the shifted weight bound.
The previous row only needs its weight bound at the points used by this sum. -/
theorem bjs_grid_tail_step816 (J k m n : ℕ) (hJ : 1000 ≤ J) (hk : 13 * J ≤ k)
    (hn : 2 ≤ n) (c₀ c : ℝ) (h₀ : 0 ≤ c₀) (hc : 0.33 ≤ c) (hcc : c₀ ≤ c)
    (U : ℕ → ℝ) (hU : ∀ j, k - J ≤ j →
      U j ≤ 2 * exp 2 * c₀ ^ (n - 2) * LeanLab.ChenExplicit.hSieve ((j : ℝ) / J)) :
    (∑ i ∈ range m, U (k - J + i)) / (k : ℝ) ≤
      2 * exp 2 * c ^ (n - 1) * LeanLab.ChenExplicit.hSieve ((k : ℝ) / J + 0.001) := by
  let h := LeanLab.ChenExplicit.hSieve
  let J' : ℝ := J
  let k' : ℝ := k
  let L := k' / J'
  have hJ1 : (1000 : ℝ) ≤ J' := by
    change (1000 : ℝ) ≤ (J : ℝ)
    exact_mod_cast hJ
  have hJ0 : 0 < J' := by linarith
  have h13 : 13 * J' ≤ k' := by
    change 13 * (J : ℝ) ≤ (k : ℝ)
    exact_mod_cast hk
  have hk0 : 0 < k' := by linarith
  have hL : 13 ≤ L := (le_div_iff₀ hJ0).mpr h13
  have hLleft : 0 < L - 1 := by linarith
  have hLright : 0 < L + 0.001 := by linarith
  have hJk : J ≤ k := by omega
  have hh (u : ℝ) (hu : 3 < u) : h u = 3 / u * exp (-u) := by
    unfold h LeanLab.ChenExplicit.hSieve
    rw [ite_eq_right (by linarith : ¬ u ≤ 2), ite_eq_right (not_le.mpr hu), div_eq_mul_inv]
  let q := exp (- (1 / J'))
  have hq : 0 < q := exp_pos _
  have hq1 : q ≤ J' / (J' + 1) := by
    have h : 1 + 1 / J' ≤ exp (1 / J') := by simpa only [add_comm] using add_one_le_exp (1 / J')
    have ht : (1 + 1 / J') * q ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right h hq.le).trans_eq ?_
      dsimp [q]
      rw [← exp_add, add_neg_cancel, exp_zero]
    have he : (1 + 1 / J') * q = q * (J' + 1) / J' := by field_simp
    rw [he, div_le_one hJ0] at ht
    exact (le_div_iff₀ (by linarith : 0 < J' + 1)).mpr ht
  have hq2 : q < 1 := hq1.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have hgeom : ∑ i ∈ range m, q ^ i ≤ J' + 1 := by
    have hi : (1 : ℝ) ≤ (J' + 1) * (1 - q) := by
      have hh := (le_div_iff₀ (by linarith : 0 < J' + 1)).mp hq1
      linarith only [hh]
    apply (le_of_mul_le_mul_right ?_ (sub_pos.mpr hq2))
    rw [geom_sum_mul_of_le_one hq2.le]
    exact (sub_le_self _ (pow_nonneg hq.le _)).trans hi
  have hleft (i : ℕ) : h (((k - J + i : ℕ) : ℝ) / J') ≤ h (L - 1) * q ^ i := by
    have he : (((k - J + i : ℕ) : ℝ) / J') = L - 1 + (i : ℝ) / J' := by
      rw [Nat.cast_add, Nat.cast_sub hJk]
      dsimp [L, k', J']
      field_simp
    rw [he, hh _ (by linarith [show 0 ≤ (i : ℝ) / J' by positivity]), hh _ (by linarith),
      show -(L - 1 + (i : ℝ) / J') = -(L - 1) + -((i : ℝ) / J') by ring, exp_add]
    have hi : exp (-((i : ℝ) / J')) = q ^ i := by
      dsimp [q]
      rw [← exp_nat_mul]
      congr 1
      ring
    rw [hi, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le) (by positivity)
    exact div_le_div_of_nonneg_left (by norm_num) hLleft
      (le_add_of_nonneg_right (by positivity : 0 ≤ (i : ℝ) / J'))
  have hX : (J' + 1) / k' ≤ (1.001 / 13 : ℝ) := by
    apply (div_le_iff₀ hk0).mpr
    have h1 : J' + 1 ≤ 1.001 * J' := by linarith
    have h2 := mul_le_mul_of_nonneg_left h13 (show 0 ≤ (1.001 / 13 : ℝ) by norm_num)
    linarith only [h1, h2]
  have hshift : h (L - 1) ≤ 4 * h (L + 0.001) := by
    have hE : exp (1.001 : ℝ) < 3 := by
      have h := exp_bound' (x := (0.001 : ℝ)) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      norm_num [sum_range_succ, Nat.factorial] at h
      have he : (1.001 : ℝ) = 1 + 1 / 1000 := by norm_num
      rw [he, exp_add]
      have h₁ : exp (1 / 1000 : ℝ) ≤ 1.002 := h.trans (by norm_num)
      have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos 1).le
      exact h₂.trans_lt (by nlinarith only [exp_one_lt_d9])
    have hr : (L + 0.001) / (L - 1) ≤ 1.1 := (div_le_iff₀ hLleft).mpr (by linarith)
    have hcoef := mul_le_mul hr hE.le (exp_pos _).le (by norm_num : (0 : ℝ) ≤ 1.1)
    have hb : (L + 0.001) / (L - 1) * exp 1.001 ≤ 4 := hcoef.trans (by norm_num)
    have hId : -(L - 1) = 1.001 + -(L + 0.001) := by ring
    rw [hh _ (by linarith), hh _ (by linarith), hId, exp_add]
    calc
      _ = ((L + 0.001) / (L - 1) * exp 1.001) * (3 / (L + 0.001) * exp (-(L + 0.001))) := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  have hbound : ((J' + 1) / k') * h (L - 1) ≤ 0.33 * h (L + 0.001) := by
    calc
      _ ≤ (1.001 / 13) * (4 * h (L + 0.001)) :=
        mul_le_mul hX hshift (hSieve_nonneg306 _ hLleft.le) (by norm_num)
      _ = (1.001 / 13 * 4) * h (L + 0.001) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (hSieve_nonneg306 _ hLright.le)
  let F := 2 * exp 2 * c₀ ^ (n - 2)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hsem : ∑ i ∈ range m, U (k - J + i) ≤ F * h (L - 1) * (J' + 1) := by
    calc
      _ ≤ ∑ i ∈ range m, F * h (L - 1) * q ^ i := by
        apply sum_le_sum
        intro i _
        exact (hU _ (by omega)).trans
          ((mul_le_mul_of_nonneg_left (hleft i) hF).trans_eq (by ring))
      _ = F * h (L - 1) * ∑ i ∈ range m, q ^ i := (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hgeom (by positivity [hSieve_nonneg306 _ hLleft.le])
  have hpow : c₀ ^ (n - 2) * 0.33 ≤ c ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ h₀ hcc _) hc (by norm_num) (by positivity)
  change (∑ i ∈ range m, U (k - J + i)) / k' ≤ 2 * exp 2 * c ^ (n - 1) * h (L + 0.001)
  calc
    _ ≤ (F * h (L - 1) * (J' + 1)) / k' := div_le_div_of_nonneg_right hsem hk0.le
    _ = F * (((J' + 1) / k') * h (L - 1)) := by ring
    _ ≤ F * (0.33 * h (L + 0.001)) := mul_le_mul_of_nonneg_left hbound hF
    _ = (2 * exp 2) * (c₀ ^ (n - 2) * 0.33) * h (L + 0.001) := by dsimp [F]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (hSieve_nonneg306 _ hLright.le)

/-- BJS page 7, Table 2. At every row from eleven the coefficient
is at least 0.33 and at least the previous coefficient. -/
theorem bjsC306_adjacent816 (n : ℕ) (hn : 11 ≤ n) :
    0.33 ≤ bjsC306 n ∧ bjsC306 (n - 1) ≤ bjsC306 n := by
  classical
  by_cases hlow : n ≤ 21
  · interval_cases n <;> norm_num [bjsC306]
  have hlarge (m : ℕ) (hm : 21 ≤ m) :
      bjsC306 m = (if m ≤ 26 then 0.68 else if m ≤ 34 then 0.69 else
        if m ≤ 46 then 0.7 else if m ≤ 82 then 0.71 else if m ≤ 345 then 0.72 else
        if m ≤ 500 then 0.73 else 0.9607) := by
    simp only [bjsC306, show ¬ m ≤ 1 by omega, show m ≠ 2 by omega, show m ≠ 3 by omega,
      show m ≠ 4 by omega, show m ≠ 5 by omega, show m ≠ 6 by omega, show m ≠ 7 by omega,
      show m ≠ 8 by omega, show ¬ m ≤ 10 by omega, show ¬ m ≤ 12 by omega, show m ≠ 13 by omega,
      show m ≠ 14 by omega, show ¬ m ≤ 18 by omega, show ¬ m ≤ 20 by omega, ite_false]
  rw [hlarge n (by omega), hlarge (n - 1) (by omega)]
  split_ifs <;> first | omega | norm_num

open Classical in
/-- BJS pages 6 to 8, displays 18 and 21. A table whose recurrence has
been certified below thirteen extends with the shifted weight above thirteen.
The overlap from twelve to thirteen supplies the tail induction. -/
theorem bjs_even_grid_of_truncated816 (U : ℕ → ℕ → ℝ)
    (h0 : ∀ n k, 0 ≤ U n k)
    (hbase : ∀ k : ℕ, 10000 ≤ k → k ≤ 30000 →
      (3 - (k : ℝ) / 10000) / ((k : ℝ) / 10000) ≤ U 1 k)
    (hrec : ∀ n, 2 ≤ n → n ≤ 500 → ∀ k : ℕ, ((Odd n ∧ 10000 ≤ k) ∨ (Even n ∧ 20000 ≤ k)) →
      k < 10000 * (n + 2) → k < 130000 →
      (∑ i ∈ range (10000 * (n + 3)),
        U (n - 1) ((if Odd n then max k 30000 else k) + i - 10000)) / (k : ℝ) ≤ U n k)
    (hsmall : ∀ n, 4 ≤ n → n ≤ 500 → Even n → ∀ j : ℕ, 2000 ≤ j → j < 1000 * (n + 2) →
      j < 13000 → U n (10 * j) ≤ 2 * exp 2 * bjsC306 n ^ (n - 1) *
        LeanLab.ChenExplicit.hSieve (((j : ℝ) + 1) / 1000))
    (hoverlap : ∀ n, 1 ≤ n → n ≤ 500 → ∀ k : ℕ, 120000 ≤ k → k < 130000 →
      U n k ≤ 2 * exp 2 * bjsC306 n ^ (n - 1) * LeanLab.ChenExplicit.hSieve ((k : ℝ) / 10000))
    (htail : ∀ n k : ℕ, 130000 ≤ k →
      U n k = if k < 10000 * (n + 2) then
        2 * exp 2 * bjsC306 n ^ (n - 1) * LeanLab.ChenExplicit.hSieve ((k : ℝ) / 10000 + 0.001) else 0)
    :
    ∃ V : ℕ → ℕ → ℝ,
      (∀ n k, 0 ≤ V n k) ∧
      (∀ k : ℕ, 10000 ≤ k → k ≤ 30000 → (3 - (k : ℝ) / 10000) / ((k : ℝ) / 10000) ≤ V 1 k) ∧
      (∀ n, 2 ≤ n → n ≤ 500 → ∀ k : ℕ, ((Odd n ∧ 10000 ≤ k) ∨ (Even n ∧ 20000 ≤ k)) →
        k < 10000 * (n + 2) →
        (∑ i ∈ range (10000 * (n + 3)),
          V (n - 1) ((if Odd n then max k 30000 else k) + i - 10000)) / (k : ℝ) ≤ V n k) ∧
      (∀ n, 4 ≤ n → n ≤ 500 → Even n → ∀ j : ℕ, 2000 ≤ j → j < 1000 * (n + 2) →
        V n (10 * j) ≤ 2 * exp 2 * bjsC306 n ^ (n - 1) *
          LeanLab.ChenExplicit.hSieve (((j : ℝ) + 1) / 1000)) := by
  refine ⟨U, h0, hbase, ?_, ?_⟩
  · intro n hn hnmax k hdom hk
    by_cases hsmallk : k < 130000
    · exact hrec n hn hnmax k hdom hk hsmallk
    have hlargek : 130000 ≤ k := le_of_not_gt hsmallk
    have hn11 : 11 ≤ n := by omega
    obtain ⟨hc0, hcm⟩ := bjsC306_adjacent816 n hn11
    have hifs : (if Odd n then max k 30000 else k) = k := by
      simp only [max_eq_left (show 30000 ≤ k by omega), ite_self]
    rw [hifs, htail n k hlargek, ite_eq_left hk]
    have hbelow (j : ℕ) (hj : k - 10000 ≤ j) :
        U (n - 1) j ≤ 2 * exp 2 * bjsC306 (n - 1) ^ (n - 2) *
          LeanLab.ChenExplicit.hSieve ((j : ℝ) / 10000) := by
      have he : n - 1 - 1 = n - 2 := by omega
      by_cases hj' : j < 130000
      · simpa only [he] using hoverlap (n - 1) (by omega) (by omega) j (by omega) hj'
      · rw [htail _ _ (le_of_not_gt hj'), he]
        have hal : (1 : ℝ) ≤ (j : ℝ) / 10000 := by
          apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 10000)).mpr
          norm_num
          exact_mod_cast (show 10000 ≤ j by omega)
        split_ifs
        · apply mul_le_mul_of_nonneg_left _ (by positivity [bjsC306_pos (n - 1)])
          have hinc : (j : ℝ) / 10000 ≤ (j : ℝ) / 10000 + 0.001 :=
            le_add_of_nonneg_right (by norm_num)
          exact hSieve_antitone1122 (Set.mem_Ici.mpr hal) (Set.mem_Ici.mpr (hal.trans hinc)) hinc
        · positivity [bjsC306_pos (n - 1), hSieve_nonneg306 ((j : ℝ) / 10000) (by linarith)]
    have h := bjs_grid_tail_step816 10000 k (10000 * (n + 3)) n (by norm_num)
      (by omega) hn (bjsC306 (n - 1)) (bjsC306 n) (bjsC306_pos _).le hc0 hcm (U (n - 1)) hbelow
    have hsum : (∑ i ∈ range (10000 * (n + 3)), U (n - 1) (k + i - 10000)) =
        ∑ i ∈ range (10000 * (n + 3)), U (n - 1) (k - 10000 + i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show k + i - 10000 = k - 10000 + i by omega]
    rw [hsum]
    exact h
  · intro n hn hnmax hnEven j hj hjmax
    by_cases hjs : j < 13000
    · exact hsmall n hn hnmax hnEven j hj hjmax hjs
    rw [htail n (10 * j) (by omega), ite_eq_left (show 10 * j < 10000 * (n + 2) by omega)]
    push_cast
    have harg : 10 * (j : ℝ) / 10000 + 0.001 = ((j : ℝ) + 1) / 1000 := by ring
    rw [harg]

/-- BJS page 8, the grid comparison after display 21. For a linear
upper table on a cell, two tangent tests at its endpoints suffice
to bound the whole cell by the shifted h weight. -/
theorem bjs_grid_tangent_cell816 (K c a b x A B : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (ha : 2 ≤ a) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (hA : A ≤ K * min (exp (-c) * (1 + c - a))
      (3 * exp (-c) / c * (1 + (1 + 1 / c) * (c - a))))
    (hB : B ≤ K * min (exp (-c) * (1 + c - b))
      (3 * exp (-c) / c * (1 + (1 + 1 / c) * (c - b)))) :
    ((b - x) * A + (x - a) * B) / (b - a) ≤ K * LeanLab.ChenExplicit.hSieve x := by
  let F (t : ℝ) := exp (-c) * (1 + c - t)
  let G (t : ℝ) := 3 * exp (-c) / c * (1 + (1 + 1 / c) * (c - t))
  let R := ((b - x) * A + (x - a) * B) / (b - a)
  have hcell (f : ℝ → ℝ) (hfa : A ≤ K * f a) (hfb : B ≤ K * f b)
      (hf : (b - x) * f a + (x - a) * f b = (b - a) * f x) : R ≤ K * f x := by
    apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    calc
      _ ≤ (b - x) * (K * f a) + (x - a) * (K * f b) :=
        add_le_add (mul_le_mul_of_nonneg_left hfa (sub_nonneg.mpr hxb))
          (mul_le_mul_of_nonneg_left hfb (sub_nonneg.mpr hax))
      _ = K * ((b - x) * f a + (x - a) * f b) := by ring
      _ = _ := by rw [hf]; ring
  have hF : R ≤ K * F x := hcell F
    (hA.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hK))
    (hB.trans (mul_le_mul_of_nonneg_left (min_le_left ..) hK)) (by dsimp [F]; ring)
  have hG : R ≤ K * G x := hcell G
    (hA.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hK))
    (hB.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hK)) (by dsimp [G]; ring)
  have hT : min (F x) (G x) ≤ LeanLab.ChenExplicit.hSieve x :=
    hSieve_tangents781 c x hc (ha.trans hax)
  change R ≤ _
  calc
    _ ≤ K * min (F x) (G x) := by rw [mul_min_of_nonneg _ _ hK]; exact le_min hF hG
    _ ≤ _ := mul_le_mul_of_nonneg_left hT hK

end LeanLab.Cai2002
