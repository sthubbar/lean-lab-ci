import LeanLab.HelfgottMajor.SPLIT_zeta_em6_six_seven_half
import LeanLab.HelfgottMajor.BacklundApprox755
import LeanLab.HelfgottMajor.BacklundNumerics755
import LeanLab.HelfgottMajor.BacklundPath746
import LeanLab.HelfgottMajor.ZetaFirstBracket748

/-!
# Backlund 1918, no zero right of the critical line up to height 200, burst fable-20261129 S3

A split of the open leaf `SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200` into the
two classical halves of Backlund's verification, cited in Helfgott arXiv 1305.2897v4
Section 4.6 page 56 through Platt.

* LEAF HARD `backlund_strip_count_le_79`: the argument principle count, at most 79 zeros of
  `ζ` in the open strip with `0 < Im < 200`.
* LEAF HARD `gram_backlund_line_zeros_79`: 79 distinct zeros on the critical line with heights
  in `(0, 200)`, from the sign changes of the Hardy function.
* PROVED from the two leaves `backlund_no_zero_right_of_line_seven_half_200_of_count`, exactly
  the statement of the open leaf: a zero off the line would be an 80th zero in the strip.

The count is the plain cardinality of an explicit set, no new definition. The reflection
`ρ ↦ 1 - conj ρ` is not needed for this half: one extra zero already contradicts the count.

AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.BacklundRightHalf1129
open Complex
open scoped ComplexConjugate

/-- The height 200 contour bounds the total order of the strip zeros by 79. -/
private theorem backlund_strip_count_certificate :
    let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
    ∃ hfin : Z.Finite,
      (∑ ρ ∈ hfin.toFinset, analyticOrderNatAt riemannZeta ρ) ≤ 79 ∧
      ∀ ρ ∈ Z, 1 ≤ analyticOrderNatAt riemannZeta ρ := by
  classical
  let χ : DirichletCharacter ℂ 1 := 1
  let Z : Set ℂ := {ρ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  have hsub : Z ⊆ ZeroCount1623.stripZeros χ 200 := by
    intro ρ hρ
    obtain ⟨hz, h0, h1, him0, him⟩ := hρ
    refine ⟨?_, h0, h1, ?_⟩
    · simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
    · rw [abs_of_pos him0]; exact him.le
  have hfinite := (ZeroCount1623.stripZeros_finite χ 200).subset hsub
  have hpositive (σ : ℝ) (ha : 1 / 2 ≤ σ) (hb : σ ≤ 2) :
      0 < (riemannZeta ((σ : ℂ) + (200 : ℂ) * I)).re := by
    have h := (Complex.abs_re_le_norm _).trans
      (Backlund755.zeta_sum64_error σ 200 ha hb (by norm_num))
    simp only [Complex.ofReal_ofNat, Complex.sub_re] at h
    have herror : Backlund755.sumError (200 : ℝ) < 1 / 2 := by norm_num [Backlund755.sumError]
    have hsum := Backlund755.horizontal_sum_gt_half σ ha hb
    linarith [(abs_le.mp h).1]
  have hord (ρ : ℂ) (hz : riemannZeta ρ = 0) (h0 : 0 < ρ.re) (h1 : ρ.re < 1) :
      ρ.im ≠ 200 := by
    intro him
    have hright (z : ℂ) (hz' : riemannZeta z = 0) (ha : 1 / 2 ≤ z.re) (hb : z.re ≤ 2)
        (hi : z.im = 200) : False := by
      have he : (z.re : ℂ) + (200 : ℂ) * I = z := Complex.ext (by simp) (by simp [hi])
      have h := hpositive z.re ha hb
      rw [he, hz', Complex.zero_re] at h
      exact (lt_irrefl 0) h
    rcases le_or_gt (1 / 2 : ℝ) ρ.re with ha | ha
    · exact hright ρ hz ha (by linarith) him
    · exact hright (1 - conj ρ) (ZeroCount1623.riemannZeta_reflect_zero hz h0 h1)
        (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
        (by simp only [Complex.sub_re, Complex.one_re, Complex.conj_re]; linarith)
        (by simp [him])
  have hS := Backlund746.zetaS_abs_lt_half_of_re_pos (T := 200) (by norm_num)
    (fun σ ha hb => by simpa using hpositive σ ha hb)
  have htheta : BookZeroS1127b.rsTheta (200 : ℝ) / Real.pi < 157 / 2 := by
    have hs := (abs_le.mp (BookZeroS1127b.theta_stirling_wired
      (T := 200) (by norm_num))).2
    have hlog := Backlund755.log_height_ratio_lt
    apply (div_lt_iff₀ Real.pi_pos).2
    norm_num at hs ⊢
    linarith [Real.pi_gt_d4]
  have hcount : ZeroCount1623.bookCount χ 200 < 80 := by
    rw [Backlund746.backlund_362_wired χ (by norm_num) hord]
    linarith [lt_of_le_of_lt (le_abs_self _) hS]
  have hmult {ρ : ℂ} (hne : ρ ≠ 1) (hz : riemannZeta ρ = 0) : 1 ≤ ZeroCount1623.mult χ ρ := by
    change 1 ≤ analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
    rw [DirichletCharacter.LFunction_modOne_eq]
    have h₂ : analyticOrderAt riemannZeta (2 : ℂ) ≠ ⊤ := by
      rw [analyticOrderAt_eq_zero.mpr (Or.inr (riemannZeta_ne_zero_of_one_le_re (by norm_num)))]
      simp
    have ho := analyticOn_riemannZeta.analyticOrderAt_ne_top_of_isPreconnected
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
      (by norm_num : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ) (by simpa using hne) h₂
    have hp := (analyticOn_riemannZeta ρ (by simpa using hne)).analyticOrderAt_ne_zero.mpr hz
    exact Nat.succ_le_of_lt (ENat.toNat_pos hp ho)
  have hweight (ρ : ℂ) (hρ : ρ ∈ Z) :
      ZeroCount1623.halfWeight 200 ρ.im * ZeroCount1623.mult χ ρ =
        (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    obtain ⟨_, _, _, hi₀, hi₁⟩ := hρ
    simp only [ZeroCount1623.halfWeight, hi₀.ne', hi₁.ne, or_self, ite_false, one_mul,
      ZeroCount1623.mult, DirichletCharacter.LFunction_modOne_eq]
  let w (ρ : ℂ) : ℝ := ZeroCount1623.halfWeight 200 ρ.im * ZeroCount1623.mult χ ρ
  have hZsub : hfinite.toFinset ⊆
      (ZeroCount1623.stripZeros_finite χ 200).toFinset.filter (fun ρ => 0 ≤ ρ.im) := by
    intro ρ hρ
    have hz := hfinite.mem_toFinset.mp hρ
    exact Finset.mem_filter.mpr
      ⟨(ZeroCount1623.stripZeros_finite χ 200).mem_toFinset.mpr (hsub hz), hz.2.2.2.1.le⟩
  have hsum : ∑ ρ ∈ hfinite.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) ≤
      ZeroCount1623.bookCount χ 200 := by
    calc
      _ = ∑ ρ ∈ hfinite.toFinset, w ρ :=
        Finset.sum_congr rfl (fun ρ hρ => (hweight ρ (hfinite.mem_toFinset.mp hρ)).symm)
      _ ≤ _ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hZsub
        intro ρ _ _
        unfold w ZeroCount1623.halfWeight
        split <;> positivity
  have hnat : (∑ ρ ∈ hfinite.toFinset, analyticOrderNatAt riemannZeta ρ) < 80 := by
    exact_mod_cast hsum.trans_lt hcount
  refine ⟨hfinite, by omega, ?_⟩
  intro ρ hρ
  have hne : ρ ≠ 1 := by
    intro he
    have him := hρ.2.2.2.1
    simp [he] at him
  simpa only [ZeroCount1623.mult, DirichletCharacter.LFunction_modOne_eq] using hmult hne hρ.1

/-- LEAF: Backlund, Über die Nullstellen der Riemannschen Zetafunktion, Acta Math. 41 1918,
the count `N(200) = 79` by the argument principle, upper bound half, cited in Helfgott arXiv
1305.2897v4 Section 4.6 page 56 through Platt [Pla11]. Class HARD: the zeros of `ζ` with
`0 < Re < 1` and `0 < Im < 200` form a finite set of at most 79 points. -/
theorem backlund_strip_count_le_79 :
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.Finite ∧
    {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}.ncard ≤ 79 := by
  classical
  obtain ⟨hfin, hsum, hpos⟩ := backlund_strip_count_certificate
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc
    hfin.toFinset.card = ∑ _ρ ∈ hfin.toFinset, (1 : ℕ) := by simp
    _ ≤ ∑ ρ ∈ hfin.toFinset, analyticOrderNatAt riemannZeta ρ :=
      Finset.sum_le_sum (fun ρ hρ => hpos ρ (hfin.mem_toFinset.mp hρ))
    _ ≤ 79 := hsum

/-- LEAF: Gram, Acta Math. 27 1903, and Backlund, Acta Math. 41 1918, the Hardy function changes
sign at least 79 times on `(0, 200)`, cited in Helfgott arXiv 1305.2897v4 Section 4.6 page 56
through Platt [Pla11]. Class HARD, 80 certified signs of the Hardy function plus the
intermediate value theorem: there are 79 distinct heights `0 < t < 200` with
`ζ(1/2 + it) = 0`. -/
theorem gram_backlund_line_zeros_79 :
    ∃ f : Fin 79 → ℝ, Function.Injective f ∧
      ∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0 := by
  exact Backlund755.critical_ordinates_below_200

/-- Backlund's deduction: 79 zeros on the line and at most 79 in the strip leave no room for a
zero off the line. Exactly the statement of
`SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200`. -/
theorem backlund_no_zero_right_of_line_seven_half_200_of_count {ρ : ℂ} (h0 : 1 / 2 < ρ.re)
    (h1 : ρ.re < 1) (him0 : 15 / 2 < ρ.im) (him : ρ.im < 200) :
    riemannZeta ρ ≠ 0 := by
  intro hz
  obtain ⟨hfin, hcard⟩ := backlund_strip_count_le_79
  obtain ⟨f, hinj, hf⟩ := gram_backlund_line_zeros_79
  set g : Fin 79 → ℂ := fun i => 1 / 2 + f i * I with hg
  have hgre : ∀ i, (g i).re = 1 / 2 := fun i => by simp [hg]
  have hgim : ∀ i, (g i).im = f i := fun i => by simp [hg]
  have hginj : Function.Injective g := by
    intro i j hij
    apply hinj
    have := congrArg Complex.im hij
    rwa [hgim, hgim] at this
  set T : Finset ℂ := insert ρ (Finset.univ.image g) with hT
  have hnot : ρ ∉ Finset.univ.image g := by
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    have := hgre i
    rw [hi] at this
    linarith
  have hTcard : T.card = 80 := by
    rw [hT, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hginj]
    simp
  have hsub : (T : Set ℂ) ⊆
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200} := by
    intro z hzT
    rw [Finset.mem_coe, hT, Finset.mem_insert] at hzT
    rcases hzT with rfl | hzT
    · exact ⟨hz, by linarith, h1, by linarith, him⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzT
      obtain ⟨a, b, c⟩ := hf i
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · rw [hgre]; norm_num
      · rw [hgre]; norm_num
      · rw [hgim]; exact a
      · rw [hgim]; exact b
  have := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset, hTcard] at this
  omega

example : type_of% @backlund_no_zero_right_of_line_seven_half_200_of_count =
    type_of% @LeanLab.HelfgottMajor.SplitZetaEM6.backlund_no_zero_right_of_line_seven_half_200 :=
  rfl

/-- A family of 79 distinct critical line zeros below 200 exhausts the strip. -/
private theorem backlund_count_exhaustion (f : Fin 79 → ℝ) (hf : Function.Injective f)
    (hzero : ∀ i, 0 < f i ∧ f i < 200 ∧ riemannZeta (1 / 2 + f i * I) = 0) :
    let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
    Z.ncard = 79 ∧ Set.range (fun i => (1 / 2 : ℂ) + f i * I) = Z := by
  let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  obtain ⟨hZ, hcard⟩ := backlund_strip_count_le_79
  let g (i : Fin 79) : ℂ := 1 / 2 + f i * I
  have hginj : Function.Injective g := by
    intro i j h
    apply hf
    simpa [g] using congrArg Complex.im h
  have hbelow : Set.range g ⊆ Z := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨hl, hu, hz⟩ := hzero i
    exact ⟨hz, by norm_num [g], by norm_num [g], by simpa [g] using hl, by simpa [g] using hu⟩
  have hrange : (Set.range g).ncard = 79 := by
    rw [Set.ncard_range_of_injective hginj]
    simp
  have hsame : Set.range g = Z :=
    Set.eq_of_subset_of_ncard_le hbelow (by rwa [hrange]) hZ
  change Z.ncard = 79 ∧ Set.range g = Z
  exact ⟨by rwa [← hsame], hsame⟩

/-- Backlund page 375. The 79 critical line zeros exhaust the positive strip below 200. -/
theorem backlund_strip_count_and_line :
    let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
    Z.ncard = 79 ∧ ∀ ρ ∈ Z, ρ.re = 1 / 2 := by
  obtain ⟨f, hf, hzero⟩ := gram_backlund_line_zeros_79
  obtain ⟨hcard, hex⟩ := backlund_count_exhaustion f hf hzero
  refine ⟨hcard, ?_⟩
  rw [← hex]
  rintro _ ⟨i, rfl⟩
  simp

/-- Through height 20 the positive critical strip contains only the first zero. -/
theorem backlund_first_strip_singleton :
    ∃ t : ℝ, 14.134 < t ∧ t < 14.135 ∧
      {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im ≤ 20} =
        {1 / 2 + t * I} := by
  obtain ⟨f, hinj, hzeros, _, hafter⟩ := Backlund755.critical_ordinates_separated_at_twenty
  obtain ⟨t, hlow, hhigh, htzero, _, _⟩ := zeta_first_critical_line_zero_bracket
  let g (i : Fin 79) : ℂ := 1 / 2 + f i * I
  let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  have hcover : Set.range g = Z := (backlund_count_exhaustion f hinj hzeros).2
  have hgim (i : Fin 79) : (g i).im = f i := by simp [g]
  have hthrough (ρ : ℂ) (hρ : ρ ∈ Z) (h20 : ρ.im ≤ 20) : ρ = g 0 := by
    rw [← hcover] at hρ
    obtain ⟨i, rfl⟩ := hρ
    have hi : i = 0 := by
      by_contra hne
      exact (not_lt_of_ge (by simpa only [hgim] using h20)) (hafter i hne)
    rw [hi]
  have hfirstmem : (1 / 2 + (t : ℂ) * I) ∈ Z := by
    refine ⟨htzero, by norm_num, by norm_num, ?_, ?_⟩
    · simpa using (show 0 < t by linarith)
    · simpa using (show t < 200 by linarith)
  have ht_eq : 1 / 2 + (t : ℂ) * I = g 0 :=
    hthrough _ hfirstmem (by simpa using (show t ≤ 20 by linarith))
  refine ⟨t, hlow, hhigh, Set.Subset.antisymm ?_ ?_⟩
  · intro ρ hρ
    obtain ⟨hz, h0, h1, him0, him⟩ := hρ
    have he := hthrough ρ ⟨hz, h0, h1, him0, by linarith⟩ him
    exact Set.mem_singleton_iff.mpr (he.trans ht_eq.symm)
  · rintro ρ rfl
    exact ⟨htzero, by norm_num, by norm_num, by simpa using (show 0 < t by linarith),
      by simpa using (show t ≤ 20 by linarith)⟩

/-- The multiplicity count makes every positive strip zero below height 200 simple. -/
theorem backlund_strip_zeros_simple {ρ : ℂ} (hz : riemannZeta ρ = 0)
    (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hi₀ : 0 < ρ.im) (hi₁ : ρ.im < 200) :
    analyticOrderNatAt riemannZeta ρ = 1 := by
  classical
  let Z := {ρ : ℂ | riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ ρ.im < 200}
  obtain ⟨hfin, hsum, hpos⟩ := backlund_strip_count_certificate
  have hρ : ρ ∈ Z := ⟨hz, h0, h1, hi₀, hi₁⟩
  have hmem : ρ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hρ
  have hcard := backlund_strip_count_and_line.1
  rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
  apply (hpos ρ hρ).antisymm'
  by_contra! hρgt
  have hlt : (∑ _z ∈ hfin.toFinset, (1 : ℕ)) <
      ∑ z ∈ hfin.toFinset, analyticOrderNatAt riemannZeta z :=
    Finset.sum_lt_sum (fun z hz' => hpos z (hfin.mem_toFinset.mp hz')) ⟨ρ, hmem, hρgt⟩
  simp [hcard, not_lt_of_ge hsum] at hlt

/-- The general book count budget at height 200 exceeds 80. -/
theorem coarse_book_count_budget_gt_80 :
    (80 : ℝ) < ZeroCount1623.bookMain 1 200 + ZeroCount1623.bookError 1 200 := by
  have hlog : (3.45 : ℝ) < Real.log (200 / (2 * Real.pi)) := Backlund755.log_height_ratio_gt
  have hmain : (77 : ℝ) < ZeroCount1623.bookMain 1 200 := by
    unfold ZeroCount1623.bookMain
    rw [Nat.cast_one, one_mul,
      show (200 : ℝ) / (2 * Real.pi * Real.exp 1) = 200 / (2 * Real.pi) / Real.exp 1 by
        rw [div_div],
      Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    calc
      _ < 200 / (2 * Real.pi) * (3.45 - 1) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
        linarith [Real.pi_lt_d4]
      _ < _ := mul_lt_mul_of_pos_left (sub_lt_sub_right hlog _) (by positivity)
  have herr : (3.389 : ℝ) ≤ ZeroCount1623.bookError 1 200 := by
    unfold ZeroCount1623.bookError
    rw [Nat.cast_one, one_mul]
    have h := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 200)
    linarith
  linarith

#print axioms backlund_strip_count_certificate
#print axioms backlund_count_exhaustion

end LeanLab.HelfgottMajor.BacklundRightHalf1129

#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_strip_count_le_79
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.gram_backlund_line_zeros_79
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_no_zero_right_of_line_seven_half_200_of_count
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_strip_count_and_line
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.coarse_book_count_budget_gt_80
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_strip_zeros_simple
#print axioms LeanLab.HelfgottMajor.BacklundRightHalf1129.backlund_first_strip_singleton
