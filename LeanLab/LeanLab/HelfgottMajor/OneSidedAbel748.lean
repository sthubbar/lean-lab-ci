import LeanLab.HelfgottMajor.BookZeroSplit1122
import LeanLab.HelfgottMajor.StieltjesCount748
import LeanLab.HelfgottMajor.UpperTailCount748
import LeanLab.HelfgottMajor.S16OneSided

/-! Finite Abel comparison in Helfgott Part IV page 431. AI wrote the Lean code. -/
namespace LeanLab.HelfgottMajor
open ZeroCount1623 Decomp526a Real MeasureTheory Set Filter
open scoped Topology
/-- The exact finite Abel comparison in the one sided form of Lemma 16.9. -/
theorem abel_antitone_proved : type_of% @S16OneSided.abel_antitone_le := by
  classical
  intro ι S h w T c f U u hc hh hw hf hn hd hcont hu hfu hcount
  have ui (a b : ℝ) (ha : T ≤ a) (hab : a ≤ b) : IntervalIntegrable u volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hcont.mono (fun _ hx => ha.trans hx.1)
  have count (s : Finset S) (b : ℝ) (hb : T ≤ b) (hs : ∀ i ∈ s, h i.val ≤ b) :
      ∑ i ∈ s,w i.val ≤ (∫ t in T..b,u t)+c := by
    by_cases lt : T < b
    · have prim : (∫ t in T..b,u t) = U b-U T := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (ui T b le_rfl hb)
        intro x hx
        rw [uIcc_of_le hb] at hx
        exact hd x hx.1
      let e : S ↪ ι := ⟨Subtype.val,Subtype.val_injective⟩
      have sub : s.map e ⊆ S.filter (fun i => h i ≤ b) := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_filter.mpr ⟨i.property,hs i hi⟩
      have mass := Finset.sum_le_sum_of_subset_of_nonneg (f := w) sub
        (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)
      rw [Finset.sum_map] at mass
      rw [prim,add_comm]
      exact mass.trans (hcount b lt)
    · have hz : s = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        exact lt (lt_of_lt_of_le (hh i i.property) (hs i hi))
      have heq := le_antisymm hb (le_of_not_gt lt)
      simp [hz,← heq,hc]
  have res := decreasing_weight_of_integral_counts (fun i : S => h i.val) (fun i => w i.val)
    f u T c (fun i => hw i i.property) (fun i => (hh i i.property).le) hc hf hn hu ui hfu count
  have top := res.2
  rw [tsum_fintype,← Finset.attach_eq_univ,Finset.sum_attach S (fun i => w i*f (h i)),add_comm] at top
  exact top

/-- Display 3.95 supplies the one sided finite count increment with both endpoint errors. -/
theorem up_count_of_book_395 (H : type_of% @ZeroCount1623.book_zero_count) :
    type_of% @S16OneSided.up_count_le := by
  intro q _ χ hχ T t hT ht S
  let F := S.filter (fun i => i.val.im ≤ t)
  have e := upper_finite_mass_le_closed_increment χ (by linarith : 0 ≤ T) ht.le F
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have lo := (abs_le.mp (closed_positive_count_bound χ T hT (fun _ hu => H χ hχ hu))).1
  have hi := (abs_le.mp (closed_positive_count_bound χ t (hT.trans ht.le) (fun _ hu => H χ hχ hu))).2
  linarith only [e,lo,hi]

/-- The first count in display 3.63 supplies the principal finite count increment. -/
theorem up_count_of_trudgian (H : type_of% @BookZeroSplit1122.zeta_362_363_first) :
    type_of% @S16OneSided.up_count_le_zeta := by
  intro χ T t hT ht S
  have closed (v : ℝ) (hv : T ≤ v) :
      |closedPositiveCount χ v-(bookMain 1 v+7/8)| ≤ 0.17*log v+2 := by
    have vp : 0 < v := by linarith
    have ev : ∀ᶠ u in 𝓝[>] v, |closedPositiveCount χ v-(bookMain 1 u+7/8)| ≤ 0.17*log u+2 := by
      filter_upwards [book_count_right_eventually χ v vp,self_mem_nhdsWithin] with u he huu
      have hu : T ≤ u := hv.trans huu.le
      have hp : 0<u := by linarith
      rw [← he,← sub_sub]
      have hl : 5/(48*π*u) ≤ 0.001 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt Real.pi_gt_three)) (by linarith : 0 ≤ u-100),Real.pi_gt_three]
      have hs : 1 ≤ u^2 := by nlinarith [sq_nonneg (u-1)]
      have hu3 : 0.068/u^3 ≤ 0.001 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hs hp.le,hT,hu]
      linarith only [H χ (by linarith : 14.13 ≤ u),hl,hu3]
    have m : ContinuousAt (fun u => bookMain 1 u+7/8) v := (bookMain_hasDerivAt 1 v vp).continuousAt.add continuousAt_const
    exact le_of_tendsto_of_tendsto ((continuousAt_const.sub m).abs.tendsto.mono_left nhdsWithin_le_nhds)
      (((continuousAt_const.mul (Real.continuousAt_log vp.ne')).add continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) ev
  let F := S.filter (fun i => i.val.im ≤ t)
  have e := upper_finite_mass_le_closed_increment χ (by linarith : 0 ≤ T) ht.le F
    (fun i hi => (Finset.mem_filter.mp hi).2)
  have lo := (abs_le.mp (closed T le_rfl)).1
  have hi := (abs_le.mp (closed t ht.le)).2
  linarith only [e,lo,hi]

end LeanLab.HelfgottMajor
