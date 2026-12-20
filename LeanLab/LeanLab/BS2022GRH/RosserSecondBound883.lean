/- AI wrote this Lean code for CODEX task883. Goldbach is open.
A fixed endpoint comparison for the second stopping term.
BJS v2 pp. 8 and 9, Lemmas 11 and 12 at index two.
https://arxiv.org/abs/2207.09452v2 -/
import LeanLab.BS2022GRH.RosserSecond883
import LeanLab.BS2022GRH.Delay327

namespace LeanLab.BS2022GRH.RosserSecondBound883

open Real Set Filter MeasureTheory intervalIntegral Finset Classical Decomp148f Decomp327a
open RosserSecond883 DecompC169d
noncomputable section

private def secondIntegrand (s K t : ℝ) : ℝ :=
  3 * K / (s * t - min t K) - 1

private theorem secondDenom_pos {s K t : ℝ} (hs : 2 ≤ s) (ht : 1 ≤ t) :
    0 < s * t - min t K := by
  have ht0 : 0 < t := by linarith
  linarith [mul_le_mul_of_nonneg_right hs ht0.le, min_le_left t K]

private theorem continuousOn_secondIntegrand {s K : ℝ} (hs : 2 ≤ s) :
    ContinuousOn (secondIntegrand s K) (Ici 1) := by
  unfold secondIntegrand
  exact ((continuousOn_const.div
    ((continuous_const.mul continuous_id).sub (continuous_id.min continuous_const)).continuousOn
    (fun _ ht => (secondDenom_pos hs ht).ne')).sub continuousOn_const)

private theorem secondIntegrand_antitone {s K : ℝ} (hs : 2 ≤ s) (hK : 1 ≤ K) :
    AntitoneOn (secondIntegrand s K) (Ici 1) := by
  intro a ha b hb hab
  unfold secondIntegrand
  apply sub_le_sub_right
  have hden (t : ℝ) : s * t - min t K = (s - 1) * t + max (t - K) 0 := by
    rcases le_total t K with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
      ring
  apply div_le_div_of_nonneg_left (by linarith) (secondDenom_pos hs ha)
  rw [hden a, hden b]
  exact add_le_add (mul_le_mul_of_nonneg_left hab (by linarith))
    (max_le_max (sub_le_sub_right hab _) le_rfl)

private theorem secondIntegrand_nonneg {s K t : ℝ} (hs : 2 ≤ s) (hs4 : s ≤ 4)
    (hK : 1 ≤ K) (ht : t ∈ Icc 1 (4 * K / s)) : 0 ≤ secondIntegrand s K t := by
  unfold secondIntegrand
  rw [sub_nonneg, one_le_div (secondDenom_pos hs ht.1)]
  rcases le_total t K with h | h
  · rw [min_eq_left h]
    have hle := mul_le_mul_of_nonneg_left h (show 0 ≤ s - 1 by linarith)
    have hle' := mul_le_mul_of_nonneg_right hs4 (show 0 ≤ K by linarith)
    linarith
  · rw [min_eq_right h]
    have hb := (le_div_iff₀ (show 0 < s by linarith)).mp ht.2
    linarith

private theorem secondIntegrand_integral {s K : ℝ} (hs : 2 ≤ s) (hs4 : s ≤ 4) (hK : 1 ≤ K) :
    (∫ t in (1 : ℝ)..(4 * K / s), secondIntegrand s K t) =
      3 * K / (s - 1) * log K - (K - 1) + K * delayTerm 2 s := by
  have hs0 : 0 < s := by linarith
  have hK0 : 0 < K := by linarith
  have hKtop : K ≤ 4 * K / s :=
    (le_div_iff₀ hs0).mpr (by simpa only [mul_comm K] using
      mul_le_mul_of_nonneg_right hs4 hK0.le)
  have hi {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (secondIntegrand s K) volume a b := by
    apply ContinuousOn.intervalIntegrable
    exact (continuousOn_secondIntegrand hs).mono (by
      rw [uIcc_of_le hab]
      exact fun _ ht => ha.trans ht.1)
  have hl : (∫ t in (1 : ℝ)..K, secondIntegrand s K t) =
      3 * K / (s - 1) * log K - (K - 1) := by
    have hd (t : ℝ) (ht : t ∈ uIcc 1 K) :
        HasDerivAt (fun x : ℝ => (3 * K / (s - 1)) * log x - x) (secondIntegrand s K t) t := by
      rw [uIcc_of_le hK] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hder := ((hasDerivAt_log ht0.ne').const_mul (3 * K / (s - 1))).sub (hasDerivAt_id t)
      convert hder using 1
      · rfl
      · unfold secondIntegrand
        rw [min_eq_left ht.2]
        have hne : s * t - t ≠ 0 := by
          simpa only [min_self] using (secondDenom_pos (K := t) hs ht.1).ne'
        field_simp [ht0.ne', show s - 1 ≠ 0 by linarith, hne]
    rw [integral_eq_sub_of_hasDerivAt hd (hi le_rfl hK), log_one]
    ring
  have hr : (∫ t in K..(4 * K / s), secondIntegrand s K t) = K * delayTerm 2 s := by
    have hd (t : ℝ) (ht : t ∈ uIcc K (4 * K / s)) :
        HasDerivAt (fun x : ℝ => (3 * K / s) * log (s * x - K) - x)
          (secondIntegrand s K t) t := by
      rw [uIcc_of_le hKtop] at ht
      have ht1 := hK.trans ht.1
      have ht0 : 0 < s * t - K := by
        simpa only [min_eq_right ht.1] using secondDenom_pos (K := K) hs ht1
      have hder := (((((hasDerivAt_id t).const_mul s).sub_const K).log ht0.ne').const_mul
        (3 * K / s)).sub (hasDerivAt_id t)
      convert hder using 1
      · rfl
      · unfold secondIntegrand
        rw [min_eq_right ht.1, id_eq]
        field_simp [hs0.ne', ht0.ne']
    rw [integral_eq_sub_of_hasDerivAt hd (hi hK hKtop), Delay327.delayTerm_two_formula s hs hs4]
    rw [show s * (4 * K / s) - K = 3 * K by field_simp; ring,
      show s * K - K = K * (s - 1) by ring,
      log_mul (by norm_num : (3 : ℝ) ≠ 0) hK0.ne',
      log_mul hK0.ne' (by linarith : s - 1 ≠ 0)]
    field_simp
    ring
  rw [← integral_add_adjacent_intervals (hi le_rfl hK) (hi hK hKtop), hl, hr]

/-- With a fixed upper endpoint, the second stopping term is controlled by
an explicit integral in the cumulative inverse Euler product. -/
theorem second_stopping_integral_bound (S : Finset ℕ) (g : ℕ → ℝ) (z D K : ℝ)
    (hS2 : ∀ p ∈ S, 2 ≤ p) (hSz : ∀ p ∈ S, (p : ℝ) < z)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p < 1)
    (hz : 2 ≤ z) (hD : z ^ 2 ≤ D) (hK : 1 ≤ K)
    (hs4 : log D / log z ≤ 4)
    (hprod : ∀ u, 1 < u → u < z →
      ∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g p)⁻¹ ≤ K * (log z / log u)) :
    stoppingTerm S D g 2 ≤ (∏ p ∈ S, (1 - g p)) *
      (3 * K / (log D / log z - 1) * log K - (K - 1) + K * delayTerm 2 (log D / log z)) := by
  let V := ∏ p ∈ S, (1 - g p)
  let v (u : ℝ) := ∏ p ∈ S.filter (fun p : ℕ => (p : ℝ) < u), (1 - g p)
  let A (p : ℕ) := v p / V
  let A₀ (p : ℕ) := (∏ q ∈ S.filter (fun q => q ≤ p), (1 - g q)) / V
  let s := log D / log z
  let E := S.filter (fun p : ℕ => D < (p : ℝ) ^ 4)
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < 1 - g p := sub_pos.mpr (hg p hp).2
  have hV : 0 < V := prod_pos hpos
  have hz0 : 0 < z := by linarith
  have hlogz : 0 < log z := log_pos (by linarith)
  have hD0 : 0 < D := by nlinarith
  have hs2 : 2 ≤ s := by
    apply (le_div_iff₀ hlogz).mpr
    have hl := log_le_log (pow_pos hz0 2) hD
    rw [log_pow] at hl
    simpa using hl
  have hs0 : 0 < s := by linarith
  have hK0 : 0 < K := by linarith
  have hE (p : ℕ) (hp : p ∈ S) : v p = ∏ q ∈ S.filter (fun q => q < p), (1 - g q) := by
    unfold v
    congr 1
    ext q
    simp only [mem_filter, Nat.cast_lt]
  have hA₀ (p : ℕ) (hp : p ∈ S) : A₀ p = (1 - g p) * A p := by
    have hfilter : S.filter (fun q => q ≤ p) = insert p (S.filter (fun q => q < p)) := by
      ext q
      simp only [mem_filter, Finset.mem_insert]
      constructor
      · intro h
        rcases h.2.eq_or_lt with hq | hq
        · exact Or.inl hq
        · exact Or.inr ⟨h.1, hq⟩
      · rintro (rfl | ⟨hq, hlt⟩)
        · exact ⟨hp, le_rfl⟩
        · exact ⟨hq, hlt.le⟩
    have hnot : p ∉ S.filter (fun q => q < p) := by simp
    unfold A₀ A
    rw [hfilter, prod_insert hnot, hE p hp, mul_div_assoc]
  have hApos (p : ℕ) : 0 < A p :=
    div_pos (prod_pos fun q hq => hpos q (mem_filter.mp hq).1) hV
  have hA₀_le (p : ℕ) (hp : p ∈ S) : A₀ p ≤ A p := by
    rw [hA₀ p hp]
    exact mul_le_of_le_one_left (hApos p).le (by linarith [(hg p hp).1])
  have hA₀_one (p : ℕ) : 1 ≤ A₀ p := by
    apply (one_le_div hV).2
    exact prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _)
      (fun q hq => (hpos q hq).le) (fun q hq _ => by linarith [(hg q hq).1])
  have hA_order {p q : ℕ} (hpq : p < q) : A q ≤ A₀ p := by
    apply div_le_div_of_nonneg_right _ hV.le
    exact prod_le_prod_of_subset_of_le_one₀
      (fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,
        Nat.cast_lt.mpr ((mem_filter.mp ht).2.trans_lt hpq)⟩)
      (fun t ht => (hpos t (mem_filter.mp ht).1).le)
      (fun t ht _ => by linarith [(hg t (mem_filter.mp ht).1).1])
  have hvbound (u : ℝ) (hu : 1 < u) (huz : u < z) :
      v u / V ≤ K * (log z / log u) := by
    have hpart : v u * (∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g p)) = V := by
      simpa [v, V, not_lt] using
        prod_filter_mul_prod_filter_not S (fun p : ℕ => (p : ℝ) < u) (fun p => 1 - g p)
    have htail : (∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g p)) ≠ 0 :=
      (prod_pos (fun p hp => hpos p (mem_filter.mp hp).1)).ne'
    have hv : v u ≠ 0 := (prod_pos (fun p hp => hpos p (mem_filter.mp hp).1)).ne'
    rw [← hpart, mul_comm, div_mul_cancel_right₀ hv, ← prod_inv_distrib]
    exact hprod u hu huz
  have hAmax (p : ℕ) (hp : p ∈ E) : A p ≤ 4 * K / s := by
    obtain ⟨hpS, hpD⟩ := mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hS2 p hpS
      linarith
    have hlp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (hS2 p hpS))
    have hlog := log_le_log hD0 hpD.le
    rw [log_pow] at hlog
    norm_num at hlog
    have hB : log z / log (p : ℝ) ≤ 4 / s := by
      rw [div_le_div_iff₀ hlp hs0]
      rw [show log z * s = log D by dsimp [s]; field_simp]
      exact hlog
    exact (hvbound p (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (hS2 p hpS))
      (hSz p hpS)).trans ((mul_le_mul_of_nonneg_left hB hK0.le).trans_eq (by ring))
  have hrec :=
    stoppingTerm_two_recursion S D g (fun p hp => lt_of_lt_of_le (by decide) (hS2 p hp))
  change stoppingTerm S D g 2 ≤ V * (3 * K / (s - 1) * log K - (K - 1) +
    K * delayTerm 2 s)
  rw [hrec, mul_comm V, ← div_le_iff₀ hV, sum_div]
  have hzero (p : ℕ) (hp : p ∈ S) (hpE : p ∉ E) :
      g p * stoppingTerm (S.filter (fun q => q < p)) (D / (p : ℝ)) g 1 / V = 0 := by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hS2 p hp)
    have hpD : (p : ℝ) ^ 4 ≤ D := le_of_not_gt (fun h => hpE (mem_filter.mpr ⟨hp, h⟩))
    have hlevel : (p : ℝ) ^ (1 + 2 : ℕ) ≤ D / (p : ℝ) := by
      apply (le_div_iff₀ hp0).mpr
      rw [show (1 + 2 : ℕ) = 3 by decide, ← pow_succ]
      exact hpD
    rw [RosserRecursion883.stoppingTerm_zero_of_level _ _ _ _ 1 hp0
      (fun q hq => by exact_mod_cast (mem_filter.mp hq).2) hlevel, mul_zero, zero_div]
  have hsum :
      (∑ p ∈ S, g p * stoppingTerm (S.filter (fun q => q < p)) (D / (p : ℝ)) g 1 / V) =
      ∑ p ∈ E, g p * stoppingTerm (S.filter (fun q => q < p)) (D / (p : ℝ)) g 1 / V :=
    (sum_subset (filter_subset _ _) (fun p hp hn => hzero p hp hn)).symm
  rw [hsum, ← secondIntegrand_integral hs2 hs4 hK, integral_of_le (by
    apply hK.trans
    exact (le_div_iff₀ hs0).mpr (by nlinarith [mul_le_mul_of_nonneg_right hs4 hK0.le]))]
  calc
    _ ≤ ∑ p ∈ E, ∫ t in Ioc (A₀ p) (A p), secondIntegrand s K t := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpS, hpD⟩ := mem_filter.mp hp
      have hp0 : (0 : ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hS2 p hpS)
      have hp1 : 1 < (p : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) (hS2 p hpS)
      have hpz := hSz p hpS
      let w := exp (log (D / (p : ℝ)) / 3)
      have hDp : 1 < D / (p : ℝ) := by
        apply (lt_div_iff₀ hp0).mpr
        nlinarith [sq_nonneg (z - 1)]
      have hw1 : 1 < w := one_lt_exp_iff.mpr (div_pos (log_pos hDp) (by norm_num))
      have hw3 : w ^ 3 = D / (p : ℝ) := by
        unfold w
        rw [← exp_nat_mul, show (3 : ℕ) * (log (D / (p : ℝ)) / 3) =
          log (D / (p : ℝ)) by push_cast; ring, exp_log (by linarith)]
      have hwp : w < p := by
        have hh : w ^ 3 < (p : ℝ) ^ 3 := by
          rw [hw3, div_lt_iff₀ hp0, ← pow_succ]
          exact hpD
        exact (pow_lt_pow_iff_left₀ (by linarith) hp0.le (by decide : 3 ≠ 0)).mp hh
      let T := S.filter (fun q => q < p)
      have hst : stoppingTerm T (D / (p : ℝ)) g 1 = v w - v p := by
        rw [stoppingTerm_one]
        have hf : T.filter (fun q : ℕ => D / (p : ℝ) ≤ (q : ℝ) ^ 3) =
            T.filter (fun q : ℕ => w ≤ (q : ℝ)) := by
          ext q
          simp only [mem_filter, ← hw3]
          rw [pow_le_pow_iff_left₀ (by linarith) (Nat.cast_nonneg q) (by decide : 3 ≠ 0)]
        rw [hf, cutoff_removal_sum, hE p hpS]
        congr 2
        ext q
        simp only [T, mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
          ⟨⟨h.1, by exact_mod_cast h.2.trans hwp⟩, h.2⟩⟩
      let x := log (p : ℝ) / log z
      have hx : 0 < x := div_pos (log_pos hp1) hlogz
      have hx1 : x ≤ 1 := (div_le_one hlogz).mpr (log_le_log hp0 hpz.le)
      have hsw : s - x = 3 * log w / log z := by
        dsimp [s, x, w]
        rw [log_exp, log_div hD0.ne' hp0.ne']
        ring
      have hden : 0 < s - x := by
        rw [hsw]
        exact div_pos (mul_pos (by norm_num) (log_pos hw1)) hlogz
      have hwrel : v w / V ≤ 3 * K / (s - x) := by
        apply (hvbound w hw1 (hwp.trans hpz)).trans_eq
        rw [hsw]
        field_simp [hlogz.ne', (log_pos hw1).ne']
      have hxp : A p * x ≤ K := by
        have hh : A p ≤ (K * log z) / log (p : ℝ) := by
          rw [mul_div_assoc]
          exact hvbound p hp1 hpz
        dsimp [x]
        rw [← mul_div_assoc, div_le_iff₀ hlogz]
        exact (le_div_iff₀ (log_pos hp1)).mp hh
      have hab : A₀ p ≤ A p := hA₀_le p hpS
      have hmin : A p * x ≤ min (A p) K :=
        le_min (mul_le_of_le_one_right (hApos p).le hx1) hxp
      have hJ : (v w / V) / A p - 1 ≤ secondIntegrand s K (A p) := by
        unfold secondIntegrand
        apply sub_le_sub_right
        calc
          _ ≤ (3 * K / (s - x)) / A p := div_le_div_of_nonneg_right hwrel (hApos p).le
          _ = 3 * K / ((s - x) * A p) := by rw [div_div]
          _ ≤ _ := by
            apply div_le_div_of_nonneg_left (by positivity)
              (secondDenom_pos hs2 ((hA₀_one p).trans hab))
            nlinarith
      have hterm : g p * stoppingTerm T (D / (p : ℝ)) g 1 / V =
          (A p - A₀ p) * ((v w / V) / A p - 1) := by
        rw [hst, hA₀ p hpS]
        have hA := (hApos p).ne'
        dsimp [A] at hA ⊢
        field_simp [div_ne_zero_iff.mp hA |>.1, hV.ne']
        ring
      rw [show (S.filter (fun q => q < p)) = T from rfl, hterm]
      apply (mul_le_mul_of_nonneg_left hJ (sub_nonneg.mpr hab)).trans
      rw [← integral_of_le hab]
      have hInt : IntervalIntegrable (secondIntegrand s K) volume (A₀ p) (A p) :=
        ((continuousOn_secondIntegrand hs2).mono (by
          rw [uIcc_of_le hab]
          exact fun _ ht => (hA₀_one p).trans ht.1)).intervalIntegrable
      rw [← show (∫ _ in A₀ p..A p, secondIntegrand s K (A p)) =
          (A p - A₀ p) * secondIntegrand s K (A p) by simp]
      apply integral_mono_on hab intervalIntegrable_const hInt
      intro t ht
      exact secondIntegrand_antitone hs2 hK ((hA₀_one p).trans ht.1)
        ((hA₀_one p).trans hab) ht.2
    _ ≤ _ := by
      let I (p : ℕ) := Ioc (A₀ p) (A p)
      have hI (p : ℕ) (hp : p ∈ E) : I p ⊆ Ioc 1 (4 * K / s) :=
        Ioc_subset_Ioc (hA₀_one p) (hAmax p hp)
      have hInt : IntegrableOn (secondIntegrand s K) (Ioc 1 (4 * K / s)) :=
        (((continuousOn_secondIntegrand hs2).mono Icc_subset_Ici_self).integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
      have hd : (↑E : Set ℕ).PairwiseDisjoint I := by
        intro p hp q hq hpq
        rcases lt_or_gt_of_ne hpq with h | h
        · exact (Ioc_disjoint_Ioc_of_le (hA_order h)).symm
        · exact Ioc_disjoint_Ioc_of_le (hA_order h)
      rw [← integral_biUnion_finset E (fun _ _ => measurableSet_Ioc) hd
        (fun p hp => hInt.mono_set (hI p hp))]
      apply setIntegral_mono_set hInt
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact secondIntegrand_nonneg hs2 hs4 hK (Ioc_subset_Icc_self ht)
      · exact (iUnion₂_subset hI).eventuallySubset

#print axioms second_stopping_integral_bound

/-- The second stopping term spends at most twelve units of the
selected error budget under the fixed endpoint condition. -/
theorem second_stopping_bound (S : Finset ℕ) (g : ℕ → ℝ) (z D : ℝ)
    (hS2 : ∀ p ∈ S, 2 ≤ p) (hSz : ∀ p ∈ S, (p : ℝ) < z)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p < 1)
    (hz : 2 ≤ z) (hD : z ^ 2 ≤ D) (hs4 : log D / log z ≤ 4)
    (hprod : ∀ u, 1 < u → u < z →
      ∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g p)⁻¹ ≤
        (1 + (1 / 8349 : ℝ)) * (log z / log u)) :
    stoppingTerm S D g 2 ≤ (∏ p ∈ S, (1 - g p)) *
      (delayTerm 2 (log D / log z) + (1 / 8349 : ℝ) * 12 * exp 2 * hS (log D / log z)) := by
  let ε : ℝ := 1 / 8349
  let K := 1 + ε
  let s := log D / log z
  have hε : 0 < ε := by norm_num [ε]
  have hK : 1 ≤ K := by linarith [show K = 1 + ε by rfl]
  have hK0 : 0 < K := by linarith
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs2 : 2 ≤ s := by
    have hl := log_le_log (pow_pos (by linarith : 0 < z) 2) hD
    rw [log_pow] at hl
    exact (le_div_iff₀ hlogz).mpr (by simpa using hl)
  have hs0 : 0 < s := by linarith
  have hspos : 0 < s - 1 := by linarith
  have hV : 0 ≤ ∏ p ∈ S, (1 - g p) :=
    prod_nonneg (fun p hp => sub_nonneg.mpr (hg p hp).2.le)
  refine (second_stopping_integral_bound S g z D K hS2 hSz hg hz hD hK hs4 hprod).trans ?_
  apply mul_le_mul_of_nonneg_left _ hV
  change (3 * K / (s - 1)) * log K - (K - 1) + K * delayTerm 2 s ≤
    delayTerm 2 s + ε * 12 * exp 2 * hS s
  have hd : delayTerm 2 s ≤ 3 / (s - 1) - 1 := by
    have hw := Delay327.delayTerm_window 0 s (by simpa using hs4)
    norm_num only at hw
    simp only [ite_false] at hw
    rw [hw, div_le_iff₀ hs0]
    have hc : ContinuousOn (fun t : ℝ => delayTerm 1 (t - 1)) (uIcc s 4) := by
      simp only [delayTerm]
      have hnum : Continuous (fun t : ℝ => max (3 - (t - 1)) 0) := by fun_prop
      refine hnum.continuousOn.div (continuous_id.sub continuous_const).continuousOn ?_
      intro t ht
      rw [uIcc_of_le hs4] at ht
      change t - 1 ≠ 0
      linarith [ht.1]
    have hi := integral_mono_on (show s ≤ 4 from hs4) (hc.intervalIntegrable (μ := volume))
      (intervalIntegrable_const (c := 3 / (s - 1) - 1)) (fun t ht => by
        have ht0 : 0 < t - 1 := by linarith [ht.1]
        simp only [delayTerm, max_eq_left (by linarith [ht.2] : 0 ≤ 3 - (t - 1))]
        rw [show (3 - (t - 1)) / (t - 1) = 3 / (t - 1) - 1 by field_simp]
        exact sub_le_sub_right (div_le_div_of_nonneg_left (by norm_num) hspos (by linarith [ht.1])) _)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    have hC : 0 ≤ 3 / (s - 1) - 1 := by
      rw [sub_nonneg, one_le_div hspos]
      linarith [show s ≤ 4 from hs4]
    exact hi.trans ((mul_le_mul_of_nonneg_right (by linarith : 4 - s ≤ s) hC).trans_eq (mul_comm _ _))
  have hk : log K ≤ ε := by simpa [K] using (log_le_sub_one_of_pos hK0)
  have he := mul_le_mul_of_nonneg_left hk (show 0 ≤ 3 * K / (s - 1) by positivity)
  have he' := mul_le_mul_of_nonneg_left hd hε.le
  have hsBound : (3 * K / (s - 1)) + (3 / (s - 1) - 1) - 1 ≤ 12 * exp 2 * hS s := by
    have he1 : exp (1 : ℝ) < 2.72 := exp_one_lt_d9.trans (by norm_num)
    have hEnv : 12 * exp 2 * hS s ≥
        if s ≤ 3 then 12 * exp (-1) else 9 * exp (-2) := by
      by_cases h3 : s ≤ 3
      · rw [ite_eq_left h3]
        have hS : hS s = exp (-s) := by
          unfold hS
          rcases eq_or_lt_of_le hs2 with heq | h2
          · rw [← heq]
            norm_num
          · simp [not_le.mpr h2, h3]
        rw [hS, mul_assoc, ← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
      · rw [ite_eq_right h3, hS, ite_eq_right (by linarith), ite_eq_right h3]
        have hfrac : 3 / 4 ≤ (3 : ℝ) / s :=
          div_le_div_of_nonneg_left (by norm_num) hs0 hs4
        have hexp : exp (-2) ≤ exp (2 + -s) := exp_le_exp.mpr (by linarith [show s ≤ 4 from hs4])
        calc
          9 * exp (-2) = 12 * (3 / 4 * exp (-2)) := by ring
          _ ≤ 12 * (3 / s * exp (2 + -s)) := by
            gcongr
          _ = _ := by rw [exp_add]; ring
    by_cases h3 : s ≤ 3
    · have hb : (3 * K / (s - 1)) + (3 / (s - 1) - 1) - 1 ≤ 401 / 100 := by
        have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 3 * K by positivity)
          (show (0 : ℝ) < 1 by norm_num) (show 1 ≤ s - 1 by linarith)
        have h₂ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num)
          (show (0 : ℝ) < 1 by norm_num) (show 1 ≤ s - 1 by linarith)
        norm_num at h₁ h₂
        linarith
      apply hb.trans
      apply le_trans _ (by simpa [h3] using hEnv)
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      linarith
    · have hb : (3 * K / (s - 1)) + (3 / (s - 1) - 1) - 1 ≤ 101 / 100 := by
        have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 3 * K by positivity)
          (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ s - 1 by linarith)
        have h₂ := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 3 by norm_num)
          (show (0 : ℝ) < 2 by norm_num) (show 2 ≤ s - 1 by linarith)
        norm_num at h₂
        linarith
      apply hb.trans
      apply le_trans _ (by simpa [h3] using hEnv)
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      have he2 : exp (2 : ℝ) < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
        nlinarith [mul_nonneg (sub_nonneg.mpr he1.le)
          (show 0 ≤ exp 1 from (exp_pos _).le)]
      linarith
  have hstep := mul_le_mul_of_nonneg_left hsBound hε.le
  have hKe : K = 1 + ε := rfl
  nlinarith only [he, he', hstep, hKe,
    show (3 * K / (s - 1)) * (K - 1) = (3 * K / (s - 1)) * ε by rw [hKe]; ring,
    show K * delayTerm 2 s = delayTerm 2 s + ε * delayTerm 2 s by rw [hKe]; ring]

#print axioms second_stopping_bound

/-- The lower model bound holds when there are at most three ordinary
sifting primes. Only the second stopping term can contribute. -/
theorem rosser_lower_model_of_card_le_three (supp : Finset ℕ) (a : ℕ → ℝ)
    (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hD : z ^ 2 ≤ D) (hs4 : log D / log z ≤ 4)
    (hcard : (siftingPrimes P z \ Q).card ≤ 3) :
    (2 * exp eulerMascheroniConstant * log (log D / log z - 1) / (log D / log z) -
        (1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) * mainMass supp a P g z ≤
        weightedModel supp a P Q g z D (rosserSubsetWeight P Q z D false) := by
  apply rosser_model_lower_of_prime supp a P Q g z D _ ha hP hQ hz
    ((show z ≤ z ^ 2 by nlinarith).trans hD)
  intro m _
  apply lower_transfer _ _ _ _ _ (fun p hp => (hg m p (mem_filter.mp hp).2.1).2.le)
  let S := siftingPrimes P z \ Q
  have hScard : S.card ≤ 3 := hcard
  let s := log D / log z
  let V := ∏ p ∈ S, (1 - g m p)
  have hprime (p : ℕ) (hp : p ∈ S) : p.Prime :=
    hP p (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
  have hg' (p : ℕ) (hp : p ∈ S) : 0 ≤ g m p ∧ g m p < 1 :=
    hg m p (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
  have hz' (p : ℕ) (hp : p ∈ S) : (p : ℝ) < z :=
    (mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.2
  have hprem (u : ℝ) (hu : 1 < u) (huz : u < z) :
      (∏ p ∈ S.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 - g m p)⁻¹) ≤
        (1 + (1 / 8349 : ℝ)) * (log z / log u) := by
    have hf : S.filter (fun p : ℕ => u ≤ (p : ℝ)) =
        (range ⌈z⌉₊).filter (fun p : ℕ => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
      ext p
      simp only [S, siftingPrimes, mem_filter, Finset.mem_sdiff]
      tauto
    calc
      _ = _ := prod_congr hf (fun _ _ => rfl)
      _ ≤ _ := hprod m u hu huz
  have hV : 0 ≤ V := prod_nonneg (fun p hp => sub_nonneg.mpr (hg' p hp).2.le)
  have hlogz : 0 < log z := log_pos (by linarith)
  have hs2 : 2 ≤ s := by
    have hlog := log_le_log (pow_pos (by linarith : 0 < z) 2) hD
    rw [log_pow] at hlog
    exact (le_div_iff₀ hlogz).mpr (by simpa using hlog)
  have hscalar := (delay_partial_sums s 3).2 hs2 hs4
  norm_num [Finset.sum_range_succ] at hscalar
  have hsum :
      (∑ n ∈ range (S.card + 3), if 0 < n ∧ n % 2 = 0 then stoppingTerm S D (g m) n else 0) =
        stoppingTerm S D (g m) 2 := by
    rw [even_sum_split _ (by omega), add_eq_left]
    apply sum_eq_zero
    intro n _
    split_ifs with hn
    · exact stoppingTerm_eq_zero_of_card_lt _ _ _ n (by omega)
    · rfl
  change _ * V ≤ rosserPrimeModel S ∅ D false (g m)
  rw [(stopping_expansion S D (g m) hprime (by nlinarith)).2, hsum]
  have hstop := second_stopping_bound S (g m) z D
    (fun p hp => (hprime p hp).two_le) hz' hg' hz hD hs4 hprem
  change stoppingTerm S D (g m) 2 ≤ V *
    (delayTerm 2 s + (1 / 8349 : ℝ) * 12 * exp 2 * hS s) at hstop
  have hh := mul_le_mul_of_nonneg_right hscalar hV
  have he : (1 / 8349 : ℝ) * 12 * exp 2 * hS s ≤ (1 / 8349 : ℝ) * 114 * exp 2 * hS s := by
    have hhs := (Envelope327.hS_pos (by linarith : 1 ≤ s)).le
    gcongr <;> norm_num
  have herror := mul_le_mul_of_nonneg_right he hV
  change (2 * exp eulerMascheroniConstant * log (s - 1) / s -
      (1 / 8349 : ℝ) * 114 * exp 2 * hS s) * V ≤ V - stoppingTerm S D (g m) 2
  nlinarith only [hstop, hh, herror]

#print axioms rosser_lower_model_of_card_le_three

/-- The lower sifted count bound with at most three ordinary sifting primes. -/
theorem lower_sieve_of_card_le_three (supp : Finset ℕ) (a : ℕ → ℝ)
    (P : Set ℕ) (Q : Finset ℕ) (g : ℕ → ℕ → ℝ) (z D : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hP : ∀ p ∈ P, p.Prime) (hQ : ↑Q ⊆ P)
    (hg : ∀ n, ∀ p ∈ P, 0 ≤ g n p ∧ g n p < 1) (hz : 2 ≤ z)
    (hprod : ∀ n u, 1 < u → u < z →
      ∏ p ∈ (range ⌈z⌉₊).filter (fun p : ℕ => p ∈ P ∧ p ∉ Q ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g n p)⁻¹ ≤ (1 + (1 / 8349 : ℝ)) * (log z / log u))
    (hD : z ^ 2 ≤ D) (hs4 : log D / log z ≤ 4)
    (hcard : (siftingPrimes P z \ Q).card ≤ 3) :
    (2 * exp eulerMascheroniConstant * log (log D / log z - 1) / (log D / log z) -
        (1 / 8349 : ℝ) * 114 * exp 2 * hS (log D / log z)) * mainMass supp a P g z -
      errorSum supp a P Q g z D ≤ sifted supp a P z := by
  let w := rosserSubsetWeight P Q z D false
  have hzD : z ≤ D := (show z ≤ z ^ 2 by nlinarith).trans hD
  have hmodel := rosser_lower_model_of_card_le_three supp a P Q g z D ha hP hQ hg hz hprod hD hs4 hcard
  have hactual := lower_of_weights supp a P Q z D w ha
    (fun m _ => (rosser_pointwise P Q z D hP hQ hz hzD m).1)
  have herr := weighted_error_le supp a P Q g z D w (fun T _ => abs_rosserSubsetWeight P Q z D false T)
  have hsign := neg_abs_le (weightedActual supp a P Q z D w - weightedModel supp a P Q g z D w)
  change _ ≤ weightedModel supp a P Q g z D w at hmodel
  linarith

#print axioms lower_sieve_of_card_le_three

end
end LeanLab.BS2022GRH.RosserSecondBound883
