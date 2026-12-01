import LeanLab.HelfgottMajor.S16OneSided
import LeanLab.HelfgottMajor.BookZeroSplit1122

/-!
S16 large side unit, step CLOUD-S16-large-upcount, built on S16OneSided, branch large-closed-p9.
Proofs of the two MEDIUM LEAFs `S16OneSided.up_count_le` and `S16OneSided.up_count_le_zeta`:
book Part IV draft of 2020-04-01, proof of Lemma 16.9, page 431, the count step on one half plane.

* PROVED, no input: `filter_sum_le_bookCount_sub`, the zeros with ordinate in (T, t] number at
  most bookCount(t') - bookCount(T) for every t' above t, because bookCount gives full weight
  to every ordinate strictly between 0 and its end height.
* PROVED, no input: `le_of_forall_gt_of_continuousAt`, the right limit t' to t.
* CONDITIONAL ON the cited count `ZeroCount1623.book_zero_count`: `up_count_le_S16`, rfl check.
* CONDITIONAL ON the LEAF `BookZeroSplit1122.zeta_362_363_first`: `up_count_le_zeta_S16`,
  rfl check.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16UpCount
open Real LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailLemma43
open LeanLab.HelfgottMajor.ZeroCount1623

/-- PROVED, no input. Book Part IV, proof of Lemma 16.9, page 431: with N(t) the count with
half weight at the end heights, the zeros with ordinate in (T, t] number at most
N(t') - N(T) for every t' above t, for T >= 0. -/
theorem filter_sum_le_bookCount_sub {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T t t' : ℝ} (hT : 0 ≤ T) (ht : T < t) (ht' : t < t') (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (mult χ ρ.val : ℝ)) ≤
      bookCount χ t' - bookCount χ T := by
  classical
  set A := (stripZeros_finite χ T).toFinset.filter (fun ρ : ℂ => 0 ≤ ρ.im) with hA
  set A' := (stripZeros_finite χ t').toFinset.filter (fun ρ : ℂ => 0 ≤ ρ.im) with hA'
  set I := (S.filter (fun ρ => ρ.val.im ≤ t)).image (fun ρ : UpIdx χ T => ρ.val) with hI
  have hmemA : ∀ ρ ∈ A, ρ.im ≤ T ∧ 0 ≤ ρ.im ∧ ρ ∈ A' := by
    intro ρ hρ
    rw [hA, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hρ
    have h6 : ρ.im ≤ T := (le_abs_self _).trans h4
    refine ⟨h6, h5, ?_⟩
    rw [hA', Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨h1, h2, h3, by rw [abs_of_nonneg h5]; linarith⟩, h5⟩
  have hmemI : ∀ ρ ∈ I, T < ρ.im ∧ ρ.im ≤ t ∧ ρ ∈ A' := by
    intro ρ hρ
    rw [hI, Finset.mem_image] at hρ
    obtain ⟨σ, hσ, rfl⟩ := hρ
    rw [Finset.mem_filter] at hσ
    have h5 : 0 ≤ σ.val.im := by linarith [σ.property.2.2.2]
    refine ⟨σ.property.2.2.2, hσ.2, ?_⟩
    rw [hA', Finset.mem_filter, Set.Finite.mem_toFinset]
    exact ⟨⟨σ.property.1, σ.property.2.1, σ.property.2.2.1,
      by rw [abs_of_nonneg h5]; linarith [hσ.2]⟩, h5⟩
  have hdisj : Disjoint A I := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    linarith [(hmemA ρ h1).1, (hmemI ρ h2).1]
  have hsub : A ∪ I ⊆ A' := by
    intro ρ hρ
    rcases Finset.mem_union.mp hρ with h | h
    · exact (hmemA ρ h).2.2
    · exact (hmemI ρ h).2.2
  have hw0 : ∀ ρ : ℂ, 0 ≤ halfWeight t' ρ.im * (mult χ ρ : ℝ) := by
    intro ρ
    refine mul_nonneg ?_ (Nat.cast_nonneg _)
    unfold halfWeight
    split_ifs <;> norm_num
  have h1 : ∑ ρ ∈ A ∪ I, halfWeight t' ρ.im * (mult χ ρ : ℝ) ≤ bookCount χ t' :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ _ _ => hw0 ρ)
  rw [Finset.sum_union hdisj] at h1
  have h2 : bookCount χ T ≤ ∑ ρ ∈ A, halfWeight t' ρ.im * (mult χ ρ : ℝ) := by
    unfold bookCount
    refine Finset.sum_le_sum (fun ρ hρ => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    obtain ⟨h6, h5, -⟩ := hmemA ρ hρ
    unfold halfWeight
    have hne : ρ.im ≠ t' := by intro h; linarith
    by_cases h0 : ρ.im = 0
    · rw [if_pos (Or.inl h0 : ρ.im = 0 ∨ ρ.im = T),
        if_pos (Or.inl h0 : ρ.im = 0 ∨ ρ.im = t')]
    · rw [if_neg (not_or.mpr ⟨h0, hne⟩ : ¬(ρ.im = 0 ∨ ρ.im = t'))]
      split_ifs <;> norm_num
  have h3 : ∑ ρ ∈ I, halfWeight t' ρ.im * (mult χ ρ : ℝ) =
      ∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (mult χ ρ.val : ℝ) := by
    have e : ∀ ρ ∈ I, halfWeight t' ρ.im * (mult χ ρ : ℝ) = (mult χ ρ : ℝ) := by
      intro ρ hρ
      obtain ⟨h6, h7, -⟩ := hmemI ρ hρ
      have hne0 : ρ.im ≠ 0 := by intro h; linarith
      have hne : ρ.im ≠ t' := by intro h; linarith
      unfold halfWeight
      rw [if_neg (not_or.mpr ⟨hne0, hne⟩ : ¬(ρ.im = 0 ∨ ρ.im = t')), one_mul]
    rw [Finset.sum_congr rfl e, hI,
      Finset.sum_image (fun a _ b _ hab => Subtype.ext hab)]
  linarith

/-- PROVED, no input. The right limit: a bound for every t' above t passes to t when the
bounding function is continuous at t. -/
theorem le_of_forall_gt_of_continuousAt {a t : ℝ} {g : ℝ → ℝ} (hg : ContinuousAt g t)
    (h : ∀ t', t < t' → a ≤ g t') : a ≤ g t := by
  have h1 : Filter.Tendsto g (nhdsWithin t (Set.Ioi t)) (nhds (g t)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun x hx => h x hx))

/-- PROVED. bookMain is continuous at every positive height. -/
theorem continuousAt_bookMain (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun x => bookMain q x) t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold bookMain
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) ?_)
  have := Real.pi_pos
  have := Real.exp_pos 1
  positivity

/-- CONDITIONAL ON the cited count `ZeroCount1623.book_zero_count`, and proved from it with no
other input: the exact statement of the MEDIUM LEAF `S16OneSided.up_count_le`, book Part IV,
proof of Lemma 16.9, page 431, the count step on one half plane with both errors kept. -/
theorem up_count_le_S16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T t : ℝ} (hT : 1 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlow := (abs_le.mp (book_zero_count χ hχ hT)).1
  have hcont : ContinuousAt (fun x => (bookMain q x - bookMain q T) +
      (bookError q x + bookError q T)) t := by
    have hE : ContinuousAt (fun x => bookError q x) t := by
      unfold bookError
      exact ((ContinuousAt.log (by fun_prop) (mul_pos hq ht0).ne').const_mul _).add
        continuousAt_const
    exact ((continuousAt_bookMain q ht0).sub continuousAt_const).add
      (hE.add continuousAt_const)
  refine le_of_forall_gt_of_continuousAt (g := fun x => (bookMain q x - bookMain q T) +
      (bookError q x + bookError q T)) hcont (fun t' ht' => ?_)
  have h1 := filter_sum_le_bookCount_sub χ (by linarith : (0 : ℝ) ≤ T) ht ht' S
  have hup := (abs_le.mp (book_zero_count χ hχ (by linarith : (1 : ℝ) ≤ t'))).2
  linarith

/-- Match check: exactly the type of the MEDIUM LEAF it proves. -/
example : type_of% @S16OneSided.up_count_le = type_of% @up_count_le_S16 := rfl

/-- PROVED. The two small terms of book Part I display 3.62 are below 0.002 from height 100. -/
theorem small_terms_le {x : ℝ} (hx : 100 ≤ x) :
    5 / (48 * π * x) + 0.068 / x ^ 3 ≤ 0.002 := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hpi := Real.pi_gt_three
  have t1 : 5 / (48 * π * x) ≤ 0.001 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have t2 : 0.068 / x ^ 3 ≤ 0.001 := by
    rw [div_le_iff₀ (by positivity)]
    have : (100 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
    nlinarith
  linarith

/-- CONDITIONAL ON the LEAF `BookZeroSplit1122.zeta_362_363_first`, book Part I display 3.62
and the first line of 3.63, Trudgian 2012, and proved from it with no other input: the exact
statement of the MEDIUM LEAF `S16OneSided.up_count_le_zeta`. The shift 7/8 cancels. -/
theorem up_count_le_zeta_S16 (χ : DirichletCharacter ℂ 1)
    {T t : ℝ} (hT : 100 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      (ZeroCount1623.bookMain 1 t - ZeroCount1623.bookMain 1 T) +
        ((0.17 * log t + 2) + (0.17 * log T + 2)) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlow := (abs_le.mp (BookZeroSplit1122.zeta_362_363_first χ
    (by linarith : (14.13 : ℝ) ≤ T))).1
  have hsT := small_terms_le hT
  have hcont : ContinuousAt (fun x => (bookMain 1 x - bookMain 1 T) +
      ((0.17 * log x + 2) + (0.17 * log T + 2))) t := by
    have hE : ContinuousAt (fun x : ℝ => 0.17 * log x + 2) t :=
      ((Real.continuousAt_log ht0.ne').const_mul _).add continuousAt_const
    exact ((continuousAt_bookMain 1 ht0).sub continuousAt_const).add
      (hE.add continuousAt_const)
  refine le_of_forall_gt_of_continuousAt (g := fun x => (bookMain 1 x - bookMain 1 T) +
      ((0.17 * log x + 2) + (0.17 * log T + 2))) hcont (fun t' ht' => ?_)
  have h1 := filter_sum_le_bookCount_sub χ (by linarith : (0 : ℝ) ≤ T) ht ht' S
  have hup := (abs_le.mp (BookZeroSplit1122.zeta_362_363_first χ
    (by linarith : (14.13 : ℝ) ≤ t'))).2
  have hst := small_terms_le (by linarith : (100 : ℝ) ≤ t')
  linarith

/-- Match check: exactly the type of the MEDIUM LEAF it proves. -/
example : type_of% @S16OneSided.up_count_le_zeta = type_of% @up_count_le_zeta_S16 := rfl

end LeanLab.HelfgottMajor.S16UpCount

#print axioms LeanLab.HelfgottMajor.S16UpCount.filter_sum_le_bookCount_sub
#print axioms LeanLab.HelfgottMajor.S16UpCount.le_of_forall_gt_of_continuousAt
#print axioms LeanLab.HelfgottMajor.S16UpCount.continuousAt_bookMain
#print axioms LeanLab.HelfgottMajor.S16UpCount.small_terms_le
#print axioms LeanLab.HelfgottMajor.S16UpCount.up_count_le_S16
#print axioms LeanLab.HelfgottMajor.S16UpCount.up_count_le_zeta_S16
