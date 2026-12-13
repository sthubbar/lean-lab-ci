import LeanLab.HelfgottMajor.S16LargeCount
import LeanLab.HelfgottMajor.BookZeroSplit1122
import LeanLab.HelfgottMajor.SPLIT_S16OneSided_821

/-!
S16 large side unit, fifth pass, built on S16LargeCount, branch large-count-p6. Split of the two
MEDIUM LEAFs `S16LargeCount.lemma_16_9_one_sided` and `S16LargeCount.lemma_16_9_one_sided_zeta`:
book Part IV draft of 2020-04-01, Lemma 16.9, page 431, on one half plane, for any nonnegative
antitone f, boundary term kept. The proof of Lemma 16.9 has two parts, and each becomes a LEAF:

* LEAF `abel_antitone_le`, MEDIUM: the partial summation itself, with no zeros and no
  characters: finitely many points above T with nonnegative weights whose counting function is
  at most c + U(t) - U(T), U' = u nonnegative, against a nonnegative antitone f, sum to at most
  c f(T) plus the integral of f u.
* LEAF `up_count_le`, MEDIUM: the count increment on one half plane, with BOTH errors kept, from
  ZeroCount1623.book_zero_count at t, by a right limit, and at T.
* LEAF `up_count_le_zeta`, MEDIUM: the same for q = 1 from the count of Trudgian 2012.
* PROVED `one_sided_of_count`: Lemma 16.9 on one half plane from `abel_antitone_le` and any
  count increment bound of the shape c + M(t) - M(T) + (log t - log T)/4, with
  U(t) = M(t) + (log t)/4, whose derivative is exactly countDensity.
* PROVED `lemma_16_9_one_sided_S16`, `lemma_16_9_one_sided_zeta_S16`, rfl checks.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.S16OneSided
open Real MeasureTheory LeanLab.HelfgottArcs
open LeanLab.HelfgottMajor.S11TailLemma43

/-! ### Helpers transplanted verbatim from the live work in progress on
`HelfgottMajor/S16LargeCount.lean` (another chat's uncommitted file, whose `private` proofs are
therefore not nameable here). The proofs are that chat's; only the `open` line is new. -/
open LeanLab.HelfgottMajor.ZeroCount1623

/-- PROVED. The partial summation in the proof of book Part IV, Lemma 16.9, page 431, on finite
weighted sums: strong induction on the finite set, removing the least height. -/
private theorem abel_antitone_le_hc {ι : Type*} (S : Finset ι) (h w : ι → ℝ) {T c : ℝ}
    (f U u : ℝ → ℝ)
    (hc : 0 ≤ c) (hh : ∀ i ∈ S, T < h i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hderiv : ∀ x, T ≤ x → HasDerivAt U (u x) x) (hucont : ContinuousOn u (Set.Ici T))
    (hu : ∀ t, T ≤ t → 0 ≤ u t)
    (hfu : IntegrableOn (fun t => f t * u t) (Set.Ioi T))
    (hcount : ∀ t, T < t → (∑ i ∈ S.filter (fun i => h i ≤ t), w i) ≤ c + (U t - U T)) :
    ∑ i ∈ S, w i * f (h i) ≤ c * f T + ∫ t in Set.Ioi T, f t * u t := by
  classical
  induction S using Finset.strongInduction generalizing T c with
  | H S ih =>
  have hint0 : ∀ {a : ℝ}, T ≤ a → 0 ≤ ∫ t in Set.Ioi a, f t * u t := by
    intro a ha
    refine setIntegral_nonneg measurableSet_Ioi (fun t ht => ?_)
    have hTt : T ≤ t := ha.trans (le_of_lt ht)
    exact mul_nonneg (hnn t hTt) (hu t hTt)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]
    have := hint0 (le_refl T)
    have := mul_nonneg hc (hnn T le_rfl)
    linarith
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S h hne
  set m : ℝ := h i0 with hm
  have hTm : T < m := hh i0 hi0
  set W : ℝ := ∑ i ∈ S.filter (fun i => h i ≤ m), w i with hW
  set S' : Finset ι := S.filter (fun i => ¬ h i ≤ m) with hS'
  have hWle : W ≤ c + (U m - U T) := hcount m hTm
  have hss : S' ⊂ S := Finset.filter_ssubset.mpr ⟨i0, hi0, by simp [hm]⟩
  have hsplit : ∑ i ∈ S, w i * f (h i) = W * f m + ∑ i ∈ S', w i * f (h i) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun i => h i ≤ m), hW, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_filter] at hi
    rw [le_antisymm hi.2 (hmin i hi.1)]
  have hIH := ih S' hss (T := m) (c := c + (U m - U T) - W) (by linarith)
    (fun i hi => by
      rw [hS', Finset.mem_filter] at hi
      exact lt_of_not_ge hi.2)
    (fun i hi => hw i (Finset.mem_of_subset hss.1 hi))
    (hanti.mono (Set.Ici_subset_Ici.mpr hTm.le))
    (fun t ht => hnn t (hTm.le.trans ht))
    (fun x hx => hderiv x (hTm.le.trans hx))
    (hucont.mono (Set.Ici_subset_Ici.mpr hTm.le))
    (fun t ht => hu t (hTm.le.trans ht))
    (hfu.mono_set (Set.Ioi_subset_Ioi hTm.le))
    (fun t ht => by
      have h1 := hcount t (hTm.trans ht)
      have h2 : ∑ i ∈ S.filter (fun i => h i ≤ t), w i =
          W + ∑ i ∈ S'.filter (fun i => h i ≤ t), w i := by
        rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun i => h i ≤ t))
          (fun i => h i ≤ m), hW]
        congr 1
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨⟨a, _⟩, b⟩
            exact ⟨a, b⟩
          · rintro ⟨a, b⟩
            exact ⟨⟨a, b.trans ht.le⟩, b⟩
        · refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext i
          simp only [hS', Finset.mem_filter]
          tauto
      linarith)
  have hfuI : IntervalIntegrable (fun t => f t * u t) volume T m :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hTm.le).mpr
      (hfu.mono_set Set.Ioc_subset_Ioi_self)
  have huI : IntervalIntegrable u volume T m :=
    (hucont.mono (by
      rw [Set.uIcc_of_le hTm.le]
      exact Set.Icc_subset_Ici_self)).intervalIntegrable
  have hadd : (∫ t in T..m, f t * u t) + ∫ t in Set.Ioi m, f t * u t =
      ∫ t in Set.Ioi T, f t * u t :=
    intervalIntegral.integral_interval_add_Ioi hfu (hfu.mono_set (Set.Ioi_subset_Ioi hTm.le))
  have hU : ∫ t in T..m, u t = U m - U T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by
        rw [Set.uIcc_of_le hTm.le] at hx
        exact hderiv x hx.1) huI
  have hmono : ∫ t in T..m, f m * u t ≤ ∫ t in T..m, f t * u t :=
    intervalIntegral.integral_mono_on hTm.le (huI.const_mul (f m)) hfuI
      (fun x hx => mul_le_mul_of_nonneg_right
        (hanti (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hTm.le) hx.2) (hu x hx.1))
  rw [intervalIntegral.integral_const_mul, hU] at hmono
  have hfm : f m ≤ f T := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hTm.le) hTm.le
  have hcf : c * f m ≤ c * f T := mul_le_mul_of_nonneg_left hfm hc
  rw [hsplit]
  nlinarith [hIH, hmono, hcf, hadd]

/-- PROVED. With N(t) the book count, half weight at the end heights, the zeros with ordinate in
(T, t] number at most N(t') - N(T) for every t' above t, for T >= 0. -/
private theorem filter_sum_le_bookCount_sub_hc {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {T t t' : ℝ} (hT : 0 ≤ T) (ht : T < t) (ht' : t < t')
    (S : Finset (UpIdx χ T)) :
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

/-- PROVED. The right limit: a bound for every t' above t passes to t when the bounding
function is continuous at t. -/
private theorem le_of_forall_gt_of_continuousAt_hc {a t : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousAt g t) (h : ∀ t', t < t' → a ≤ g t') : a ≤ g t := by
  have h1 : Filter.Tendsto g (nhdsWithin t (Set.Ioi t)) (nhds (g t)) :=
    hg.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h1 (eventually_nhdsWithin_of_forall (fun x hx => h x hx))

/-- PROVED. bookMain is continuous at every positive height. -/
private theorem continuousAt_bookMain_hc (q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun x => bookMain q x) t := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  unfold bookMain
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log (by fun_prop) ?_)
  have := Real.pi_pos
  have := Real.exp_pos 1
  positivity

/-- CONDITIONAL ON the cited count `ZeroCount1623.book_zero_count`, and proved from it with no
other input: the count step on one half plane with both errors kept. -/
private theorem up_count_le_hc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T t : ℝ} (hT : 1 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (mult χ ρ.val : ℝ)) ≤
      (bookMain q t - bookMain q T) + (bookError q t + bookError q T) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlow := (abs_le.mp (book_zero_count χ hχ hT)).1
  have hcont : ContinuousAt (fun x => (bookMain q x - bookMain q T) +
      (bookError q x + bookError q T)) t := by
    have hE : ContinuousAt (fun x => bookError q x) t := by
      unfold bookError
      exact ((ContinuousAt.log (by fun_prop) (mul_pos hq ht0).ne').const_mul _).add
        continuousAt_const
    exact ((continuousAt_bookMain_hc q ht0).sub continuousAt_const).add
      (hE.add continuousAt_const)
  refine le_of_forall_gt_of_continuousAt_hc (g := fun x => (bookMain q x - bookMain q T) +
      (bookError q x + bookError q T)) hcont (fun t' ht' => ?_)
  have h1 := filter_sum_le_bookCount_sub_hc χ (by linarith : (0 : ℝ) ≤ T) ht ht' S
  have hup := (abs_le.mp (book_zero_count χ hχ (by linarith : (1 : ℝ) ≤ t'))).2
  linarith


/-- LEAF: book Part IV, Lemma 16.9, page 431, the integration by parts of its proof, as a
statement on finite sums with no zeros: points h_i above T with weights w_i >= 0 whose counting
function up to t is at most c + U(t) - U(T), where U has the continuous nonnegative derivative
u on [T, oo) and c >= 0, summed against a nonnegative antitone f, give at most
c f(T) + the integral of f u over (T, oo). MEDIUM.
Route: sort the distinct heights t_1 < ... < t_n; Abel summation gives the sum of
C_k (f(t_k) - f(t_(k+1))) with C_k the counting function and f(t_(n+1)) = 0; bound C_k by
c + U(t_k) - U(T), sum back by parts, and use f(t_k) <= f on (t_(k-1), t_k]. -/
theorem abel_antitone_le {ι : Type*} (S : Finset ι) (h w : ι → ℝ) {T c : ℝ} (f U u : ℝ → ℝ)
    (hc : 0 ≤ c) (hh : ∀ i ∈ S, T < h i) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hderiv : ∀ x, T ≤ x → HasDerivAt U (u x) x) (hucont : ContinuousOn u (Set.Ici T))
    (hu : ∀ t, T ≤ t → 0 ≤ u t)
    (hfu : IntegrableOn (fun t => f t * u t) (Set.Ioi T))
    (hcount : ∀ t, T < t → (∑ i ∈ S.filter (fun i => h i ≤ t), w i) ≤ c + (U t - U T)) :
    ∑ i ∈ S, w i * f (h i) ≤ c * f T + ∫ t in Set.Ioi T, f t * u t := by
  exact abel_antitone_le_hc S h w f U u hc hh hw hanti hnn hderiv hucont hu hfu hcount

/-- LEAF: book Part IV, proof of Lemma 16.9, page 431, the count step on one half plane: the
zeros of L(s, chi), chi primitive mod q, with ordinate in (T, t], with multiplicity, number at
most M(t) - M(T) + E(t) + E(T), M = bookMain, E = bookError, for 1 <= T < t. MEDIUM.
Stated for any finite set of such zeros. Route: ZeroCount1623.bookCount counts with half weight
at the end heights, so the zeros in (T, t] number at most bookCount(t') - bookCount(T) for every
t' above t; ZeroCount1623.book_zero_count at t' and T, and t' tends to t by continuity. -/
theorem up_count_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {T t : ℝ} (hT : 1 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      (ZeroCount1623.bookMain q t - ZeroCount1623.bookMain q T) +
        (ZeroCount1623.bookError q t + ZeroCount1623.bookError q T) := by
  exact up_count_le_hc χ hχ hT ht S

/-- LEAF: book Part IV, proof of Lemma 16.9, page 431, the count step on one half plane for
q = 1, zeta, with the count of book Part I display 3.62 and the first line of 3.63, Trudgian
2012, the LEAF `BookZeroSplit1122.zeta_362_363_first`: the zeros with ordinate in (T, t] number
at most M(t) - M(T) + (0.17 log t + 2) + (0.17 log T + 2) for 100 <= T < t. MEDIUM.
Route as for `up_count_le`; the shift 7/8 cancels in the difference, and
5/(48 pi t) + 0.068/t^3 is below 0.002 for t >= 100. -/
theorem up_count_le_zeta (χ : DirichletCharacter ℂ 1)
    {T t : ℝ} (hT : 100 ≤ T) (ht : T < t) (S : Finset (UpIdx χ T)) :
    (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
      (ZeroCount1623.bookMain 1 t - ZeroCount1623.bookMain 1 T) +
        ((0.17 * log t + 2) + (0.17 * log T + 2)) := by
  have hT0 : 0 ≤ T := by linarith
  have ht0 : 0 < t := lt_of_le_of_lt hT0 ht
  refine le_of_forall_gt_of_continuousAt_hc
    (g := fun u => (bookMain 1 u - bookMain 1 T) +
      ((0.17 * log u + 2) + (0.17 * log T + 2))) ?_ ?_
  · exact ((continuousAt_bookMain_hc 1 ht0).sub continuousAt_const).add
      (((continuousAt_const.mul (Real.continuousAt_log ht0.ne')).add
        continuousAt_const).add continuousAt_const)
  · intro u hu
    have hu100 : 100 ≤ u := hT.trans (ht.trans hu).le
    exact (filter_sum_le_bookCount_sub_hc χ hT0 ht hu S).trans
      (zeta_increment_of_endpoint_bounds hT hu100
        (BookZeroSplit1122.zeta_362_363_first χ (by linarith))
        (BookZeroSplit1122.zeta_362_363_first χ (by linarith)))

/-- PROVED. The derivative of M(t) + (log t)/4, M = bookMain, is the density of P0014 display
4.35, page 41, `TailIntegral123.countDensity`, for t above 0. -/
theorem hasDerivAt_main_add_log (q : ℕ) [NeZero q] {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (TailIntegral123.countDensity q x) x := by
  have h1 := Prep1121TailRepair.hasDerivAt_bookMain q hx
  have h2 := (hasDerivAt_log hx.ne').const_mul (0.25 : ℝ)
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  have e : TailIntegral123.countDensity q x =
      Prep1121TailRepair.mainDensity q x + 1 / (4 * x) := rfl
  have e3 : (0.25 : ℝ) * x⁻¹ = 1 / (4 * x) := by
    rw [one_div, mul_inv]
    ring
  rw [e, e3]

/-- PROVED. The density of display 4.35 is nonnegative for q >= 1 and t >= 100. -/
theorem countDensity_nonneg (q : ℕ) [NeZero q] {t : ℝ} (ht : 100 ≤ t) :
    0 ≤ TailIntegral123.countDensity q t := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have ht0 : 0 < t := by linarith
  have hpi := pi_le_four
  have hpi0 := pi_pos
  have hqt : t ≤ q * t := by nlinarith
  have h1 : (1 : ℝ) ≤ q * t / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : 0 ≤ log (q * t / (2 * π)) := log_nonneg h1
  unfold TailIntegral123.countDensity
  have h3 : 0 ≤ 1 / (2 * π) * log (q * t / (2 * π)) := mul_nonneg (by positivity) h2
  have h4 : 0 ≤ 1 / (4 * t) := by positivity
  linarith

/-- PROVED from the LEAF `abel_antitone_le`: book Lemma 16.9, page 431, on one half plane for
any nonnegative antitone f, from any bound of the count increment of the shape
c + M(t) - M(T) + (log t - log T)/4, with the boundary term c f(T) kept. Here
U(t) = M(t) + (log t)/4 has derivative countDensity, so no density comparison is left. -/
theorem one_sided_of_count {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {T c : ℝ}
    (hT : 100 ≤ T) (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T))
    (hcount : ∀ (S : Finset (UpIdx χ T)) (t : ℝ), T < t →
      (∑ ρ ∈ S.filter (fun ρ => ρ.val.im ≤ t), (ZeroCount1623.mult χ ρ.val : ℝ)) ≤
        c + ((ZeroCount1623.bookMain q t + 0.25 * log t) -
          (ZeroCount1623.bookMain q T + 0.25 * log T))) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hfin : ∀ S : Finset (UpIdx χ T),
      ∑ ρ ∈ S, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im ≤
        (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) + c * f T := by
    intro S
    have h := abel_antitone_le S (fun ρ : UpIdx χ T => ρ.val.im)
      (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ))
      (T := T) (c := c) f (fun t => ZeroCount1623.bookMain q t + 0.25 * log t)
      (fun t => TailIntegral123.countDensity q t) hc
      (fun ρ _ => ρ.property.2.2.2) (fun ρ _ => Nat.cast_nonneg _) hanti hnn
      (fun x hx => hasDerivAt_main_add_log q (by linarith))
      (Prep1121TailRepair.continuousOn_countDensity q hT1)
      (fun t ht => countDensity_nonneg q (hT.trans ht)) hint
      (fun t ht => hcount S t ht)
    exact h.trans (le_of_eq (add_comm _ _))
  have hnn' : 0 ≤ fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im := by
    intro ρ
    exact mul_nonneg (Nat.cast_nonneg _) (hnn _ ρ.property.2.2.2.le)
  exact ⟨summable_of_sum_le hnn' hfin, Real.tsum_le_of_sum_le hnn' hfin⟩

/-- PROVED from the LEAFs `abel_antitone_le` and `up_count_le`. The exact statement of the
MEDIUM LEAF `S16LargeCount.lemma_16_9_one_sided`: book Lemma 16.9, page 431, one half plane,
any nonnegative antitone f, boundary term kept. -/
theorem lemma_16_9_one_sided_S16 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T : ℝ} (hT : 100 ≤ T) (f : ℝ → ℝ)
    (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity q t) (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity q t) +
        2 * f T * ZeroCount1623.bookError q T := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hE0 : 0 ≤ ZeroCount1623.bookError q T := by
    unfold ZeroCount1623.bookError
    have : 0 ≤ log ((q : ℝ) * T) := log_nonneg (by nlinarith)
    linarith
  obtain ⟨hs, hb⟩ := one_sided_of_count χ (c := 2 * ZeroCount1623.bookError q T) hT
    (by linarith) f hanti hnn hint (by
      intro S t ht
      have h := up_count_le χ hχ hT1 ht S
      have ht0 : (0 : ℝ) < t := by linarith
      have hq0 : (0 : ℝ) < q := by linarith
      have hlog : log T ≤ log t := log_le_log hT0 ht.le
      have e1 : log ((q : ℝ) * t) = log q + log t := log_mul hq0.ne' ht0.ne'
      have e2 : log ((q : ℝ) * T) = log q + log T := log_mul hq0.ne' hT0.ne'
      unfold ZeroCount1623.bookError at h ⊢
      rw [e1, e2] at h
      rw [e2]
      linarith)
  exact ⟨hs, by linarith⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.lemma_16_9_one_sided =
    type_of% @lemma_16_9_one_sided_S16 := rfl

/-- PROVED from the LEAFs `abel_antitone_le` and `up_count_le_zeta`. The exact statement of
the MEDIUM LEAF `S16LargeCount.lemma_16_9_one_sided_zeta`: book Lemma 16.9 on one half plane
for q = 1 with the count of Trudgian 2012. -/
theorem lemma_16_9_one_sided_zeta_S16 (χ : DirichletCharacter ℂ 1) {T : ℝ} (hT : 100 ≤ T)
    (f : ℝ → ℝ) (hanti : AntitoneOn f (Set.Ici T)) (hnn : ∀ t, T ≤ t → 0 ≤ f t)
    (hint : IntegrableOn (fun t => f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t)
      (Set.Ioi T)) :
    Summable (fun ρ : UpIdx χ T => (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ∧
    (∑' ρ : UpIdx χ T, (ZeroCount1623.mult χ ρ.val : ℝ) * f ρ.val.im) ≤
      (∫ t in Set.Ioi T, f t * TailIntegral123.countDensity ((1 : ℕ) : ℝ) t) +
        2 * f T * (0.17 * log T + 2) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hlT : 0 ≤ log T := log_nonneg (by linarith)
  obtain ⟨hs, hb⟩ := one_sided_of_count χ (c := 2 * (0.17 * log T + 2)) hT
    (by linarith) f hanti hnn hint (by
      intro S t ht
      have h := up_count_le_zeta χ hT ht S
      have hlog : log T ≤ log t := log_le_log hT0 ht.le
      linarith)
  exact ⟨hs, by linarith⟩

/-- Match check: the assembly has exactly the type of the MEDIUM LEAF it splits. -/
example : type_of% @S16LargeCount.lemma_16_9_one_sided_zeta =
    type_of% @lemma_16_9_one_sided_zeta_S16 := rfl

end LeanLab.HelfgottMajor.S16OneSided

#print axioms LeanLab.HelfgottMajor.S16OneSided.hasDerivAt_main_add_log
#print axioms LeanLab.HelfgottMajor.S16OneSided.countDensity_nonneg
#print axioms LeanLab.HelfgottMajor.S16OneSided.one_sided_of_count
#print axioms LeanLab.HelfgottMajor.S16OneSided.lemma_16_9_one_sided_S16
#print axioms LeanLab.HelfgottMajor.S16OneSided.lemma_16_9_one_sided_zeta_S16
