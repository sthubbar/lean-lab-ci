/-
P0059 arXiv 1407.7902v1, page 10 after Lemma 3.1.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.KadiriLumley2014.EndpointCauchyAudit772

namespace LeanLab.KadiriLumley2014.Task796
open Finset Polynomial Set Task64

/-- Page 10 after Lemma 3.1. The m-th derivative has m distinct
interior roots, and these exhaust all roots with multiplicity. -/
theorem unitWeight_derivative_roots (m : ℕ) :
    let p := Polynomial.derivative^[m] (unitWeightPoly m)
    p.roots.toFinset.card = m ∧ p.roots.card = p.natDegree ∧ p.roots.Nodup ∧
      ∀ t ∈ p.roots.toFinset, t ∈ Set.Ioo (0 : ℝ) 1 := by
  classical
  dsimp only
  let p (k : ℕ) := Polynomial.derivative^[k] (unitWeightPoly m)
  let roots (k : ℕ) := (p k).roots.toFinset.filter (fun t => t ∈ Set.Ioo (0 : ℝ) 1)
  have hm : p m ≠ 0 := by
    intro hp
    have h := unitWeight_rodrigues m 0
    change (p m).eval 0 = _ at h
    have hf : (m.factorial : ℝ) ≠ 0 := by positivity
    exact hf (by simpa [hp, shiftedLegendreValue_zero] using h.symm)
  have hne (k : ℕ) (hk : k ≤ m) : p k ≠ 0 := by
    intro hz
    apply hm
    have he : Polynomial.derivative^[m - k] (p k) = p m := by
      unfold p
      rw [← Function.iterate_add_apply, show m - k + k = m by omega]
    rw [← he, hz, Polynomial.iterate_derivative_zero]
  have hroots : ∀ k ≤ m, k ≤ (roots k).card := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      let s := insert (0 : ℝ) (insert 1 (roots k))
      have hs (x : ℝ) (hx : x ∈ s) : x ∈ Set.Icc (0 : ℝ) 1 ∧ (p k).eval x = 0 := by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact ⟨by norm_num, unitWeightPoly_zero hk'⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact ⟨by norm_num, unitWeightPoly_one hk'⟩
          · obtain ⟨hr, hx⟩ := Finset.mem_filter.mp hx
            exact ⟨⟨hx.1.le, hx.2.le⟩,
              (Polynomial.mem_roots (hne k hk'.le)).mp (Multiset.mem_toFinset.mp hr)⟩
      have hcard : s.card ≤ (roots (k + 1)).card + 1 := by
        apply Finset.card_le_of_interleaved
        intro x hx y hy hxy _
        obtain ⟨z, hz, hderiv⟩ := exists_deriv_eq_zero hxy (p k).continuousOn
          ((hs x hx).2.trans (hs y hy).2.symm)
        have hval : (p (k + 1)).eval z = 0 := by
          rw [(p k).deriv] at hderiv
          simpa only [p, Function.iterate_succ_apply'] using hderiv
        refine ⟨z, Finset.mem_filter.mpr ⟨?_, (hs x hx).1.1.trans_lt hz.1,
          hz.2.trans_le (hs y hy).1.2⟩, hz.1, hz.2⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hne (k + 1) hk)).mpr hval)
      have h0 : (0 : ℝ) ∉ insert 1 (roots k) := by simp [roots]
      have h1 : (1 : ℝ) ∉ roots k := by simp [roots]
      rw [show s = insert (0 : ℝ) (insert 1 (roots k)) from rfl,
        Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1] at hcard
      have h := ih hk'.le
      omega
  have hdeg : (p m).natDegree ≤ m := by
    have hbase : (unitWeightPoly m).natDegree ≤ m + m := by
      unfold unitWeightPoly
      apply Polynomial.natDegree_mul_le.trans
      gcongr
      · simp
      · refine Polynomial.natDegree_pow_le.trans ?_
        have hs : (1 - (Polynomial.X : ℝ[X])).natDegree ≤ 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (by simp)
        simpa using Nat.mul_le_mul_left m hs
    change (Polynomial.derivative^[m] (unitWeightPoly m)).natDegree ≤ m
    exact (Polynomial.natDegree_iterate_derivative _ _).trans (by omega)
  have hsub : roots m ⊆ (p m).roots.toFinset := Finset.filter_subset _ _
  have hcard := hroots m le_rfl
  have hcard' := Finset.card_le_card hsub
  have hcard'' : (p m).roots.toFinset.card ≤ (p m).roots.card := Multiset.toFinset_card_le _
  have hcard''' := Polynomial.card_roots' (p m)
  change (p m).roots.toFinset.card = m ∧ (p m).roots.card = (p m).natDegree ∧ (p m).roots.Nodup ∧ _
  refine ⟨by omega, by omega, Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega), ?_⟩
  have heq : roots m = (p m).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  intro t ht
  rw [← heq] at ht
  exact (Finset.mem_filter.mp ht).2

/-- Page 10 after Lemma 3.1. The shifted Legendre polynomial starts
positive and changes sign at each of its simple roots. -/
theorem shiftedLegendre_abs_sign (m : ℕ) :
    ∃ s : Finset ℝ, s.card = m ∧ (∀ t, t ∈ s ↔ shiftedLegendreValue m t = 0) ∧
      (∀ t ∈ s, t ∈ Set.Ioo (0 : ℝ) 1) ∧
      ∀ t : ℝ, |shiftedLegendreValue m t| =
        (-1 : ℝ) ^ (s.filter (fun r => r < t)).card * shiftedLegendreValue m t := by
  classical
  let p := Polynomial.derivative^[m] (unitWeightPoly m)
  let s := p.roots.toFinset
  obtain ⟨hcard, hroots, hnodup, hinside⟩ := unitWeight_derivative_roots m
  change p.roots.card = p.natDegree at hroots
  change s.card = m at hcard
  change p.roots.Nodup at hnodup
  change ∀ t ∈ s, t ∈ Set.Ioo (0 : ℝ) 1 at hinside
  have hr (t : ℝ) : p.eval t = (m.factorial : ℝ) * shiftedLegendreValue m t :=
    unitWeight_rodrigues m t
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hp : p ≠ 0 := by
    intro hp
    exact hf (by simpa [hp, shiftedLegendreValue_zero] using (hr 0).symm)
  have hmem (t : ℝ) : t ∈ s ↔ shiftedLegendreValue m t = 0 := by
    change t ∈ p.roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def, hr,
      mul_eq_zero, or_iff_right hf]
  have hs' : s.val = p.roots := by
    change p.roots.toFinset.val = p.roots
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
  have heval (t : ℝ) : p.eval t = p.leadingCoeff * ∏ r ∈ s, (t - r) := by
    rw [(Polynomial.splits_iff_card_roots.mpr hroots).eval_eq_prod_roots,
      Finset.prod_eq_multiset_prod, hs']
  have hprod (t : ℝ) : shiftedLegendreValue m t = ∏ r ∈ s, (1 - t / r) := by
    have ht : shiftedLegendreValue m t = p.eval t / p.eval 0 := by
      rw [hr, hr, shiftedLegendreValue_zero, mul_one]
      field_simp
    rw [ht, heval t, heval 0, mul_div_mul_left _ _ (Polynomial.leadingCoeff_ne_zero.mpr hp),
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro r hr
    have hr0 : r ≠ 0 := (hinside r hr).1.ne'
    field_simp
    ring
  refine ⟨s, hcard, hmem, hinside, fun t => ?_⟩
  rw [hprod t, Finset.abs_prod, ← Finset.prod_const, Finset.prod_filter,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro r hr
  have hr0 := (hinside r hr).1
  by_cases h : r < t
  · rw [ite_eq_left h, abs_of_neg (sub_neg.mpr ((lt_div_iff₀ hr0).mpr (by simpa using h)))]
    ring
  · rw [ite_eq_right h, one_mul,
      abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hr0).mpr (by simpa using le_of_not_gt h)))]

/-- Page 10 after Lemma 3.1. The m simple roots give m plus one
subintervals for the alternating weighted integral. -/
theorem shiftedLegendre_integral_eq_alternating_sum (m : ℕ) {w : ℝ → ℝ} (hw : Continuous w) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ a (m + 1) = 1 ∧
      (∀ i ≤ m, a i < a (i + 1)) ∧
      (∀ i, 0 < i → i ≤ m → shiftedLegendreValue m (a i) = 0) ∧
      (∫ t in (0 : ℝ)..1, w t * |shiftedLegendreValue m t|) =
        ∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
          ∫ t in (a i)..(a (i + 1)), w t * shiftedLegendreValue m t := by
  classical
  obtain ⟨s, hcard, hmem, hinside, hsign⟩ := shiftedLegendre_abs_sign m
  let b := insert (0 : ℝ) (insert 1 s)
  have h0 : (0 : ℝ) ∉ s := fun h => (hinside 0 h).1.false
  have h1 : (1 : ℝ) ∉ s := fun h => (hinside 1 h).2.false
  have h0' : (0 : ℝ) ∉ insert 1 s := by simp [h0]
  have hb : b.card = m + 2 := by
    simp [b, Finset.card_insert_of_notMem, h0', h1, hcard, Nat.add_assoc]
  let e := b.orderEmbOfFin hb
  let a (i : ℕ) : ℝ := if hi : i < m + 2 then e ⟨i, hi⟩ else 1
  have ha (i : ℕ) (hi : i < m + 2) : a i = e ⟨i, hi⟩ := dite_eq_left hi
  have hamem (i : ℕ) (hi : i < m + 2) : a i ∈ b :=
    (ha i hi).symm ▸ b.orderEmbOfFin_mem hb ⟨i, hi⟩
  have hacover (t : ℝ) (ht : t ∈ b) : ∃ i < m + 2, a i = t := by
    have hg : t ∈ Set.range e := by
      rw [show Set.range e = (b : Set ℝ) from b.range_orderEmbOfFin hb]
      exact ht
    obtain ⟨i, hi⟩ := hg
    exact ⟨i.val, i.isLt, (ha i.val i.isLt).trans hi⟩
  have halt {i j : ℕ} (hi : i < j) (hj : j < m + 2) : a i < a j := by
    rw [ha i (hi.trans hj), ha j hj]
    exact e.strictMono hi
  have hbounds (t : ℝ) (ht : t ∈ b) : t ∈ Set.Icc (0 : ℝ) 1 := by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · norm_num
    rcases Finset.mem_insert.mp ht with rfl | ht
    · norm_num
    exact ⟨(hinside t ht).1.le, (hinside t ht).2.le⟩
  have ha0 : a 0 = 0 := by
    obtain ⟨i, hi, he⟩ := hacover 0 (by simp [b])
    by_contra hn
    have hp : 0 < i := by
      by_contra! hh
      obtain rfl : i = 0 := by omega
      contradiction
    exact (not_lt_of_ge (hbounds _ (hamem 0 (by omega))).1) (he ▸ halt hp hi)
  have ha1 : a (m + 1) = 1 := by
    obtain ⟨i, hi, he⟩ := hacover 1 (by simp [b])
    by_contra hn
    have hp : i < m + 1 := by
      by_contra! hh
      obtain rfl : i = m + 1 := by omega
      contradiction
    exact (not_lt_of_ge (hbounds _ (hamem (m + 1) (by omega))).2)
      (he ▸ halt hp (by omega))
  have hroot (i : ℕ) (hi : 0 < i) (hm : i ≤ m) : shiftedLegendreValue m (a i) = 0 := by
    have hlo : 0 < a i := ha0 ▸ halt hi (by omega)
    have hhi : a i < 1 := ha1 ▸ halt (show i < m + 1 by omega) (by omega)
    apply (hmem (a i)).mp
    simpa [b, hlo.ne', hhi.ne] using hamem i (by omega)
  have hcount (i : ℕ) (hi : i ≤ m) {t : ℝ} (hlt : a i < t) (hle : t ≤ a (i + 1)) :
      (s.filter (fun r => r < t)).card = i := by
    have hprefix : b.filter (fun r => r < t) = (Finset.range (i + 1)).image a := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxb, hxt⟩ := Finset.mem_filter.mp hx
        obtain ⟨j, hj, rfl⟩ := hacover x hxb
        refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
        by_contra! hj'
        obtain hEq | hLt := eq_or_lt_of_le hj'
        · exact (not_lt_of_ge hle) (hEq ▸ hxt)
        · exact (not_lt_of_ge (hle.trans (halt hLt hj).le)) hxt
      · intro hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
        have hj' := Finset.mem_range.mp hj
        refine Finset.mem_filter.mpr ⟨hamem j (by omega), ?_⟩
        obtain hEq | hLt := eq_or_lt_of_le (show j ≤ i by omega)
        · exact hEq.symm ▸ hlt
        · exact (halt hLt (by omega)).trans hlt
    have hzero : 0 < t := (hbounds _ (hamem i (by omega))).1.trans_lt hlt
    have hone : t ≤ 1 := hle.trans (hbounds _ (hamem (i + 1) (by omega))).2
    have hEq : b.filter (fun r => r < t) = insert 0 (s.filter (fun r => r < t)) := by
      simp [b, Finset.filter_insert, hzero, not_lt_of_ge hone]
    have hiInj : Set.InjOn a (Finset.range (i + 1) : Set ℕ) := by
      intro x hx y hy he
      have hx' := Finset.mem_range.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_range.mp (Finset.mem_coe.mp hy)
      rw [ha x (by omega), ha y (by omega)] at he
      exact congrArg Fin.val (e.injective he)
    have h := congrArg Finset.card (hEq.symm.trans hprefix)
    rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_image_of_injOn hiInj,
      Finset.card_range] at h
    omega
  have hcont : Continuous (shiftedLegendreValue m) := Polynomial.continuous _
  refine ⟨a, ha0, ha1, fun i hi => halt (by omega) (by omega), hroot, ?_⟩
  have hc (x y : ℝ) : IntervalIntegrable
      (fun t => w t * |shiftedLegendreValue m t|) MeasureTheory.volume x y :=
    (hw.mul hcont.abs).intervalIntegrable x y
  calc
    _ = ∫ t in (a 0)..(a (m + 1)), w t * |shiftedLegendreValue m t| := by rw [ha0, ha1]
    _ = _ := by
      rw [← intervalIntegral.sum_integral_adjacent_intervals
        (a := a) (fun k _ => hc (a k) (a (k + 1)))]
      apply Finset.sum_congr rfl
      intro i hi
      have hm : i ≤ m := by have h := Finset.mem_range.mp hi; omega
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr_uIoo
      intro t ht
      rw [uIoo_of_le (halt (show i < i + 1 by omega) (by omega)).le] at ht
      dsimp only
      rw [hsign, hcount i hm ht.1 ht.2.le]
      ring

/-- Page 10 after Lemma 3.1. The alternating integral expression for
the higher derivative bound retains the Rodrigues normalization. -/
theorem higherFactor_eq_alternating_integrals (m : ℕ) (δ : ℝ) :
    ∃ a : ℕ → ℝ, a 0 = 0 ∧ a (m + 1) = 1 ∧
      (∀ i ≤ m, a i < a (i + 1)) ∧
      (∀ i, 0 < i → i ≤ m → shiftedLegendreValue m (a i) = 0) ∧
      higherFactor m δ = (4 : ℝ) ^ m * m.factorial *
        (∑ i ∈ Finset.range (m + 1), (-1 : ℝ) ^ i *
          ∫ t in (a i)..(a (i + 1)), (1 + δ * t) ^ (m + 1) * shiftedLegendreValue m t) /
        (∫ t in (0 : ℝ)..1, weight m t) := by
  have hw : Continuous (fun t : ℝ => (1 + δ * t) ^ (m + 1)) := by fun_prop
  obtain ⟨a, h0, h1, hmono, hroots, hi⟩ := shiftedLegendre_integral_eq_alternating_sum m hw
  exact ⟨a, h0, h1, hmono, hroots, by rw [Task92.higherFactor_eq_shiftedLegendre_integral, hi]⟩

end LeanLab.KadiriLumley2014.Task796
