import LeanLab.HelfgottMajor.NegHalfPrimS1
import LeanLab.HelfgottMajor.UpperWeightedTail748
import LeanLab.HelfgottMajor.DQTailLayerCakeProved1129

/-!
P0014, arXiv:1305.2897v4, pages 37 to 42, Lemmas 4.3 and 4.5.
The two tails of a complex character can use upper bounds with the same conductor.
The endpoint error of the weighted zero count is retained.
AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.NegHalfCount935

open Real MeasureTheory Set
open ZeroCount1623 S11TailLemma43 Prep1121TailRepair

/-- The upper envelope sum in the ratio used for P0014 page 41. -/
noncomputable def positiveEnvelope {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) : ℝ :=
  ∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
    (mult χ ρ.val : ℝ) * tailEnv δ ρ.val.im

/-- The page 41 density integrals with the one sided endpoint error from page 38. -/
noncomputable def envelopeUpper (q : ℕ) (δ T : ℝ) : ℝ :=
  TailIntegral123.expTailIntegral q T + TailIntegral123.gaussianTailIntegral q δ T +
    2 * tailEnv δ T * bookError q T

/-- LEAF: P0014 page 41, display 4.34. The sum of the two envelope branches
is nonincreasing on nonnegative heights. -/
theorem tailEnv_antitone_nonneg (δ : ℝ) : AntitoneOn (tailEnv δ) (Ici 0) := by
  intro a ha b _ hab
  have he : exp (-0.1598 * b) ≤ exp (-0.1598 * a) := exp_le_exp.mpr (by linarith)
  unfold tailEnv
  split_ifs with hδ
  · simpa only [add_zero] using he
  · refine add_le_add he (exp_le_exp.mpr ?_)
    have hd : 0 < π * |δ| := mul_pos pi_pos (abs_pos.mpr hδ)
    have hdiv := div_le_div_of_nonneg_right hab hd.le
    have ha' := div_nonneg (show 0 ≤ a from ha) hd.le
    nlinarith only [pow_le_pow_left₀ ha' hdiv 2]

/-- Above a nonnegative height, the upper zero index already forces positivity. -/
private theorem positiveEnvelope_eq_upperTsum {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (δ T : ℝ) (hT : 0 ≤ T) :
    positiveEnvelope χ δ T = ∑' ρ : UpIdx χ T, (mult χ ρ.val : ℝ) * tailEnv δ ρ.val.im := by
  let e : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
      0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im} ≃ UpIdx χ T :=
    Equiv.subtypeEquivRight (fun ρ => by
      constructor
      · rintro ⟨hz, h0, h1, _, ht⟩
        exact ⟨hz, h0, h1, ht⟩
      · rintro ⟨hz, h0, h1, ht⟩
        exact ⟨hz, h0, h1, hT.trans_lt ht, ht⟩)
  exact e.tsum_eq (fun i : UpIdx χ T => (mult χ i.val : ℝ) * tailEnv δ i.val.im)

/-- LEAF: P0014 pages 38 and 41, displays 4.28 and 4.35. The upper envelope sum of
a primitive character has a bound depending only on its modulus, shift and height.
CONDITIONAL on the half weighted count of Helfgott Part I, page 86, display 3.95. -/
theorem positiveEnvelope_le_of_book_count (hB : MainHyps123.BookZeroCount)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hT : 100 ≤ T) : positiveEnvelope χ δ T ≤ envelopeUpper q δ T := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  rw [positiveEnvelope_eq_upperTsum χ δ T hT0]
  have ha : AntitoneOn (tailEnv δ) (Ici T) :=
    (tailEnv_antitone_nonneg δ).mono (Ici_subset_Ici.mpr hT0)
  have h := upper_weighted_tail_of_book_count χ hT
    (fun t ht => hB q χ hχ (hT1.trans ht))
    (tailEnv δ) ha (fun t _ => tailEnv_nonneg δ t)
    (DQTailIBPProved1129.env_dens_integrable q δ hT1).2.2
  simpa only [envelopeUpper, tailEnv_integral_split q δ hT1] using h.2

/-- LEAF: P0014 page 41, display 4.33. Apply the same explicit upper bound to the
primitive character and its inverse. The negative ordinates contribute the positive envelope
of the inverse character. CONDITIONAL on the half weighted count of Helfgott Part I, page 86,
display 3.95. -/
theorem mass_le_twice_envelopeUpper_of_book_count (hB : MainHyps123.BookZeroCount)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T, SplitGaussian123.mellinMassTerm χ δ ρ.val) ≤
      2 * envelopeUpper χ.conductor δ T := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hp : ψ.IsPrimitive := DirichletCharacter.primitiveCharacter_isPrimitive χ
  have hpInv : (ψ⁻¹).IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive at hp ⊢
    rwa [DirichletCharacter.conductor_inv]
  have hχ : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ = χ :=
    DirichletCharacter.changeLevel_primitiveCharacter χ
  have hInv : DirichletCharacter.changeLevel χ.conductor_dvd_level ψ⁻¹ = χ⁻¹ := by
    rw [map_inv, hχ]
  have hpos : positiveEnvelope χ δ T = positiveEnvelope ψ δ T :=
    NegHalfPrimS1.pos_half_changeLevel χ.conductor_dvd_level ψ χ hχ δ T
  have hneg : positiveEnvelope χ⁻¹ δ T = positiveEnvelope ψ⁻¹ δ T :=
    NegHalfPrimS1.pos_half_changeLevel χ.conductor_dvd_level ψ⁻¹ χ⁻¹ hInv δ T
  have hT100 : 100 ≤ T := (le_max_right _ _).trans hT
  have hm := NegHalfConjS1.mass_le_character_and_inverse_envelopes q χ δ T hT
  change (∑' ρ : TailIdx χ T, SplitGaussian123.mellinMassTerm χ δ ρ.val) ≤
    positiveEnvelope χ δ T + positiveEnvelope χ⁻¹ δ T at hm
  rw [hpos, hneg] at hm
  linarith only [hm, positiveEnvelope_le_of_book_count hB ψ hp δ T hT100,
    positiveEnvelope_le_of_book_count hB ψ⁻¹ hpInv δ T hT100]

/-- P0014 pages 41 and 42, displays 4.36 and 4.41. Evaluate the two density
integrals of the common bound for the character and its inverse.
CONDITIONAL on the half weighted count of Helfgott Part I, page 86, display 3.95. -/
theorem mass_le_explicit_of_book_count (hB : MainHyps123.BookZeroCount)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : TailIdx χ T, SplitGaussian123.mellinMassTerm χ δ ρ.val) ≤
      2 * (1.0242 * log ((χ.conductor : ℝ) * T / (2 * π)) * exp (-0.1598 * T) +
        (if δ = 0 then 0 else
          0.18787 * |δ| * log ((χ.conductor : ℝ) * T / (2 * π)) *
            exp (-0.1065 * (T / (π * |δ|)) ^ 2)) +
        2 * tailEnv δ T * bookError χ.conductor T) := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have he := TailIntegral123.exp_integral_bound χ.conductor T ((le_max_right _ _).trans hT)
  have hg : TailIntegral123.gaussianTailIntegral χ.conductor δ T ≤
      if δ = 0 then 0 else
        0.18787 * |δ| * log ((χ.conductor : ℝ) * T / (2 * π)) *
          exp (-0.1065 * (T / (π * |δ|)) ^ 2) := by
    by_cases hδ : δ = 0
    · simp [TailIntegral123.gaussianTailIntegral, hδ]
    · rw [ite_eq_right hδ]
      exact TailIntegral123.gaussian_integral_bound χ.conductor δ T hδ hT
  refine (mass_le_twice_envelopeUpper_of_book_count hB χ δ T hT).trans ?_
  unfold envelopeUpper
  linarith only [he, hg]

/-- The lower estimate using the error at both heights in the count increment of page 38. -/
noncomputable def envelopeLower (q : ℕ) (δ T : ℝ) : ℝ :=
  ∫ t in Ioi T, tailEnvDeriv δ t *
    (bookMain q t - bookMain q T - bookError q t - bookError q T)

/-- The prefix count in the Stieltjes integral of P0014 page 38. Positive ordinates
at the upper endpoint are included and those at the lower endpoint are excluded. -/
private theorem positivePrefix_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {T t : ℝ} (hT : 0 ≤ T) (ht : T ≤ t) :
    (∑' i : UpIdx χ T, if i.val.im ≤ t then (mult χ i.val : ℝ) else 0) =
      Decomp526a.closedPositiveCount χ t - Decomp526a.closedPositiveCount χ T := by
  classical
  let A := (stripZeros_finite χ T).toFinset
  let D := (stripZeros_finite χ t).toFinset
  let S := D.filter (fun z => T < z.im)
  let w (z : ℂ) := if z.im = 0 then (mult χ z : ℝ) / 2
    else if 0 < z.im then (mult χ z : ℝ) else 0
  have hAD : A ⊆ D := by
    intro z hz
    have ha := (stripZeros_finite χ T).mem_toFinset.mp hz
    exact (stripZeros_finite χ t).mem_toFinset.mpr
      ⟨ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.trans ht⟩
  have hmem (z : ℂ) : z ∈ S ↔ z ∈ stripZeros χ t ∧ T < z.im := by
    simp [S, D]
  have hdiff : S = (D \ A).filter (fun z => 0 < z.im) := by
    ext z
    rw [hmem, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hpos⟩
      have hp := hT.trans_lt hpos
      refine ⟨⟨(stripZeros_finite χ t).mem_toFinset.mpr hz, ?_⟩, hp⟩
      intro ha
      have hi := ((stripZeros_finite χ T).mem_toFinset.mp ha).2.2.2
      exact hpos.not_ge (by simpa only [abs_of_pos hp] using hi)
    · rintro ⟨⟨hz, hn⟩, hp⟩
      have hd := (stripZeros_finite χ t).mem_toFinset.mp hz
      refine ⟨hd, lt_of_not_ge ?_⟩
      intro h
      apply hn
      exact (stripZeros_finite χ T).mem_toFinset.mpr
        ⟨hd.1, hd.2.1, hd.2.2.1, by simpa [abs_of_pos hp] using h⟩
  have hsum : (∑ z ∈ S, (mult χ z : ℝ)) = ∑ z ∈ D \ A, w z := by
    rw [hdiff, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z hz
    have hne : z.im ≠ 0 := by
      intro h
      obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp hz
      have hj := (stripZeros_finite χ t).mem_toFinset.mp hd
      exact hn ((stripZeros_finite χ T).mem_toFinset.mpr
        ⟨hj.1, hj.2.1, hj.2.2.1, by simpa [h] using hT⟩)
    simp [w, hne]
  have he (i : UpIdx χ T) : i.val ∈ S ↔ i.val.im ≤ t := by
    have hi := i.property
    have hp := hT.trans_lt hi.2.2.2
    rw [hmem]
    constructor
    · rintro ⟨hz, _⟩
      simpa [abs_of_pos hp] using hz.2.2.2
    · intro hb
      exact ⟨⟨hi.1, hi.2.1, hi.2.2.1, by simpa [abs_of_pos hp] using hb⟩, hi.2.2.2⟩
  have hfinite : {i : UpIdx χ T | i.val.im ≤ t}.Finite := by
    let e : UpIdx χ T ↪ ℂ := ⟨Subtype.val, Subtype.val_injective⟩
    exact (Set.Finite.preimage_embedding e S.finite_toSet).subset (fun i hi => (he i).2 hi)
  have hfin (i : UpIdx χ T) : i ∈ hfinite.toFinset ↔ i.val.im ≤ t := by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  rw [tsum_eq_sum (s := hfinite.toFinset) (fun i hi => ite_eq_right (fun h => hi ((hfin i).2 h)))]
  have hbij : (∑ i ∈ hfinite.toFinset, if i.val.im ≤ t then (mult χ i.val : ℝ) else 0) =
      ∑ z ∈ S, (mult χ z : ℝ) := by
    refine Finset.sum_nbij Subtype.val (fun i hi => (he i).2 ((hfin i).1 hi))
      (fun i _ j _ hij => Subtype.ext hij) ?_ (fun i hi => ite_eq_left ((hfin i).1 hi))
    intro z hz
    obtain ⟨h, hzT⟩ := (hmem z).1 hz
    let i : UpIdx χ T := ⟨z, h.1, h.2.1, h.2.2.1, hzT⟩
    exact ⟨i, (hfin i).2 ((he i).1 hz), rfl⟩
  change _ = (∑ z ∈ D, w z) - ∑ z ∈ A, w z
  rw [hbij, hsum]
  linarith only [Finset.sum_sdiff hAD (f := w)]

/-- LEAF: P0014 page 38. Integrating the nonnegative decay rate against the count
increment gives the positive envelope sum. CONDITIONAL on summability. -/
theorem positiveEnvelope_eq_layerCake {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (δ T : ℝ) (hT : 0 ≤ T)
    (hs : Summable (fun i : UpIdx χ T => (mult χ i.val : ℝ) * tailEnv δ i.val.im)) :
    positiveEnvelope χ δ T =
      ∫ t in Ioi T, tailEnvDeriv δ t *
        (Decomp526a.closedPositiveCount χ t - Decomp526a.closedPositiveCount χ T) := by
  classical
  rw [positiveEnvelope_eq_upperTsum χ δ T hT]
  let f : UpIdx χ T → TailIdx χ T := fun i => ⟨i.val, i.property.1, i.property.2.1,
    i.property.2.2.1, i.property.2.2.2.trans_le (le_abs_self _)⟩
  letI : Countable (TailIdx χ T) := DQTailLayerCakeProved1129.tailIdx_countable χ T
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    exact congrArg (fun r : TailIdx χ T => r.val) h
  letI : Countable (UpIdx χ T) := hf.countable
  let F (i : UpIdx χ T) (t : ℝ) : ℝ :=
    (mult χ i.val : ℝ) * (Ici i.val.im).indicator (tailEnvDeriv δ) t
  have hpos (i : UpIdx χ T) : 0 ≤ i.val.im := (hT.trans_lt i.property.2.2.2).le
  have hFint (i : UpIdx χ T) : Integrable (F i) := by
    have hi := (tailEnv_eq_integral δ (hpos i)).1
    exact (((integrableOn_Ici_iff_integrableOn_Ioi).mpr hi).integrable_indicator
      measurableSet_Ici).const_mul _
  have hFval (i : UpIdx χ T) : (∫ t, F i t) = (mult χ i.val : ℝ) * tailEnv δ i.val.im := by
    simp only [F]
    rw [integral_const_mul, integral_indicator measurableSet_Ici,
      integral_Ici_eq_integral_Ioi, ← (tailEnv_eq_integral δ (hpos i)).2]
  have hFnorm : Summable (fun i => ∫ t, ‖F i t‖) := by
    refine hs.congr (fun i => ?_)
    rw [← hFval i]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t => (Real.norm_of_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (Set.indicator_nonneg
        (fun _ ht => tailEnvDeriv_nonneg δ ((hpos i).trans ht)) _))).symm)
  have hpoint (t : ℝ) : (∑' i, F i t) =
      (Ioi T).indicator (fun t => tailEnvDeriv δ t *
        (Decomp526a.closedPositiveCount χ t - Decomp526a.closedPositiveCount χ T)) t := by
    by_cases ht : T < t
    · rw [indicator_of_mem (show t ∈ Ioi T from ht),
        ← positivePrefix_eq χ hT ht.le, ← tsum_mul_left]
      apply tsum_congr
      intro i
      by_cases hi : i.val.im ≤ t <;> simp [F, hi, mul_comm]
    · rw [indicator_of_notMem (show t ∉ Ioi T from ht)]
      have hz (i : UpIdx χ T) : F i t = 0 := by
        have hi : ¬i.val.im ≤ t := not_le_of_gt ((not_lt.mp ht).trans_lt i.property.2.2.2)
        simp [F, hi]
      simp only [hz, tsum_zero]
  calc
    _ = ∑' i, ∫ t, F i t := tsum_congr (fun i => (hFval i).symm)
    _ = ∫ t, ∑' i, F i t := integral_tsum_of_summable_integral_norm hFint hFnorm
    _ = _ := by simp only [hpoint, integral_indicator measurableSet_Ioi]

/-- LEAF: P0014 page 38, displays 4.27 and 4.28. Use the lower count at the
upper height and the upper count at the starting height.
CONDITIONAL on the half weighted count of Helfgott Part I, page 86, display 3.95. -/
theorem envelopeLower_le_of_book_count (hB : MainHyps123.BookZeroCount)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hT : 100 ≤ T) : envelopeLower q δ T ≤ positiveEnvelope χ δ T := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have ha : AntitoneOn (tailEnv δ) (Ici T) :=
    (tailEnv_antitone_nonneg δ).mono (Ici_subset_Ici.mpr hT0)
  have hc : ∀ t : ℝ, 1 ≤ t → |bookCount χ t - bookMain q t| ≤ bookError q t :=
    fun _ ht => hB q χ hχ ht
  have hs := (upper_weighted_tail_of_book_count χ hT
    (fun t ht => hc t (hT1.trans ht)) (tailEnv δ) ha (fun t _ => tailEnv_nonneg δ t)
    (DQTailIBPProved1129.env_dens_integrable q δ hT1).2.2).1
  rw [positiveEnvelope_eq_layerCake χ δ T hT0 hs]
  let L (t : ℝ) := tailEnvDeriv δ t *
    (bookMain q t - bookMain q T - bookError q t - bookError q T)
  let U (t : ℝ) := tailEnvDeriv δ t *
    (bookMain q t - bookMain q T + bookError q t + bookError q T)
  let A (t : ℝ) := tailEnvDeriv δ t *
    (Decomp526a.closedPositiveCount χ t - Decomp526a.closedPositiveCount χ T)
  obtain ⟨hm, he⟩ := ibp_integrable q δ hT1
  have hk := (tailEnv_eq_integral δ hT0).1.mul_const (bookError q T)
  have hLi : IntegrableOn L (Ioi T) :=
    ((hm.sub he).sub hk).congr_fun (fun t _ => by dsimp [L]; ring) measurableSet_Ioi
  have hUi : IntegrableOn U (Ioi T) :=
    ((hm.add he).add hk).congr_fun (fun t _ => by dsimp [U]; ring) measurableSet_Ioi
  have hC : Monotone (Decomp526a.closedPositiveCount χ) := by
    intro a b hab
    unfold Decomp526a.closedPositiveCount
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro z hz
      have ha' := (stripZeros_finite χ a).mem_toFinset.mp hz
      exact (stripZeros_finite χ b).mem_toFinset.mpr
        ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.trans hab⟩
    · intro z _ _
      split_ifs <;> positivity
  have hAm : Measurable A :=
    (continuous_tailEnvDeriv δ).measurable.mul (hC.measurable.sub_const _)
  have hbounds (t : ℝ) (ht : t ∈ Ioi T) : L t ≤ A t ∧ 0 ≤ A t ∧ A t ≤ U t := by
    have ht' : T < t := ht
    have hr := tailEnvDeriv_nonneg δ (hT0.trans ht'.le)
    have hb := abs_le.mp (Decomp526a.closed_positive_count_bound χ t (hT1.trans ht'.le) hc)
    have hcut := abs_le.mp (Decomp526a.closed_positive_count_bound χ T hT1 hc)
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [hb.1, hcut.2]) hr,
      mul_nonneg hr (sub_nonneg.mpr (hC ht'.le)),
      mul_le_mul_of_nonneg_left (by linarith [hb.2, hcut.1]) hr⟩
  have hAi : IntegrableOn A (Ioi T) := by
    apply Integrable.mono_nonneg hUi hAm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hbounds t ht).2.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hbounds t ht).2.2
  exact integral_mono_ae hLi hAi (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (hbounds t ht).1)

/-- LEAF: P0014 pages 38 and 41. The explicit count bounds certify the lab
comparison in the range where the upper estimate is at most 3.226 times the lower one.
CONDITIONAL on the half weighted count of Helfgott Part I, page 86, display 3.95. -/
theorem inverse_le_of_count_budget (hB : MainHyps123.BookZeroCount)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (δ T : ℝ) (hT : 100 ≤ T)
    (hb : envelopeUpper q δ T ≤ 3.226 * envelopeLower q δ T) :
    positiveEnvelope χ⁻¹ δ T ≤ 3.226 * positiveEnvelope χ δ T := by
  have hi : (χ⁻¹).IsPrimitive := by
    unfold DirichletCharacter.IsPrimitive at hχ ⊢
    rwa [DirichletCharacter.conductor_inv]
  exact (positiveEnvelope_le_of_book_count hB χ⁻¹ hi δ T hT).trans
    (hb.trans (mul_le_mul_of_nonneg_left
      (envelopeLower_le_of_book_count hB χ hχ δ T hT) (by norm_num)))

/-- The lower estimate of P0014 page 38 after integration by parts, retaining both
endpoint errors in the count increment. -/
theorem envelopeLower_eq_integrals (q : ℕ) [NeZero q] (δ T : ℝ) (hT : 1 ≤ T) :
    envelopeLower q δ T =
      (∫ t in Ioi T, tailEnv δ t * mainDensity q t) -
        (2 * tailEnv δ T * bookError q T + ∫ t in Ioi T, tailEnv δ t * (0.15 / t)) := by
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨hm, he⟩ := ibp_integrable q δ hT
  have hk := (tailEnv_eq_integral δ hT0).1.mul_const (bookError q T)
  calc
    _ = (∫ t in Ioi T, tailEnvDeriv δ t * (bookMain q t - bookMain q T)) -
          (∫ t in Ioi T, tailEnvDeriv δ t * bookError q t) -
            ∫ t in Ioi T, tailEnvDeriv δ t * bookError q T := by
        have hme : IntegrableOn (fun t => tailEnvDeriv δ t *
            (bookMain q t - bookMain q T) - tailEnvDeriv δ t * bookError q t) (Ioi T) :=
          hm.sub he
        unfold envelopeLower
        rw [← integral_sub hm he, ← integral_sub hme hk]
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t _
        ring
    _ = _ := by
        rw [ibp_main q δ hT, ibp_error q δ hT, integral_mul_const,
          ← (tailEnv_eq_integral δ hT0).2]
        ring

/-- The page 38 estimate with both endpoint errors gives a negative lower bound at
modulus five, zero shift and height one hundred. -/
theorem envelopeLower_at_five_zero_hundred_neg : envelopeLower 5 0 100 < 0 := by
  have hF : tailEnv 0 100 = exp (-0.1598 * (100 : ℝ)) := by simp [tailEnv]
  have hFpos : 0 < tailEnv 0 100 := by rw [hF]; positivity
  have hT : (1 : ℝ) ≤ 100 := by norm_num
  have hJ : 0 ≤ ∫ t in Ioi (100 : ℝ), tailEnv 0 t * (0.15 / t) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have hp : 0 < t := (by norm_num : (0 : ℝ) < 100).trans ht
    exact mul_nonneg (tailEnv_nonneg 0 t) (by positivity)
  have hd := density_integral_le 5 0 hT
  rw [tailEnv_integral_split 5 0 hT] at hd
  rw [TailIntegral123.gaussianTailIntegral, ite_eq_left (rfl : (0 : ℝ) = 0), add_zero] at hd
  have hlog : log ((5 : ℝ) * 100 / (2 * π)) ≤ 6 := by
    have hratio : (5 : ℝ) * 100 / (2 * π) < 100 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [pi_gt_three]
    have hexp6 : (100 : ℝ) < exp 6 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
      exact (show (100 : ℝ) < (5 / 2) ^ 6 by norm_num).trans_le
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) 6)
    exact ((log_lt_iff_lt_exp (by positivity)).2 (hratio.trans hexp6)).le
  have hi := TailIntegral123.exp_integral_bound 5 100 (by norm_num)
  rw [← hF] at hi
  change TailIntegral123.expTailIntegral 5 100 ≤
    1.0242 * log ((5 : ℝ) * 100 / (2 * π)) * tailEnv 0 100 at hi
  have hI := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 1.0242)) hFpos.le
  have hE : (3.389 : ℝ) ≤ bookError 5 100 := by
    change 3.389 ≤ 0.15 * log ((5 : ℝ) * 100) + 3.389
    exact le_add_of_nonneg_left
      (mul_nonneg (by norm_num) (log_nonneg (show (1 : ℝ) ≤ 5 * 100 by norm_num)))
  have hE' := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 2 * tailEnv 0 100)
  have hneg := mul_neg_of_neg_of_pos
    (show (1.0242 : ℝ) * 6 - 2 * 3.389 < 0 by norm_num) hFpos
  rw [envelopeLower_eq_integrals 5 0 100 hT]
  linarith only [hd, hJ, hi, hI, hE', hneg]

/-- The estimates from P0014 pages 38 and 41 do not certify the factor 3.226
at modulus five, zero shift and height one hundred. -/
theorem count_budget_fails_at_five_zero_hundred :
    3.226 * envelopeLower 5 0 100 < envelopeUpper 5 0 100 := by
  have hD : 0 ≤ ∫ t in Ioi (100 : ℝ), tailEnv 0 t * TailIntegral123.countDensity 5 t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have h100 : 100 < t := ht
    have ht0 : 0 < t := by linarith
    have harg : 1 ≤ 5 * t / (2 * π) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [pi_lt_four]
    refine mul_nonneg (tailEnv_nonneg 0 t) ?_
    unfold TailIntegral123.countDensity
    exact add_nonneg (mul_nonneg (by positivity) (log_nonneg harg)) (by positivity)
  have hE : 0 ≤ bookError 5 100 := by
    change 0 ≤ 0.15 * log ((5 : ℝ) * 100) + 3.389
    exact add_nonneg (mul_nonneg (by norm_num)
      (log_nonneg (show (1 : ℝ) ≤ 5 * 100 by norm_num))) (by norm_num)
  unfold envelopeUpper
  rw [← tailEnv_integral_split 5 0 (by norm_num : (1 : ℝ) ≤ 100)]
  exact (mul_neg_of_pos_of_neg (by norm_num) envelopeLower_at_five_zero_hundred_neg).trans_le
    (add_nonneg hD (mul_nonneg (mul_nonneg (by norm_num) (tailEnv_nonneg 0 100)) hE))

/-- LEAF: P0014 page 41. In the reduction to the primitive character,
a character distinct from its inverse must have modulus at least five. -/
theorem five_le_of_inv_ne {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ⁻¹ ≠ χ) : 5 ≤ q := by
  by_contra! hq
  have hcard : Nat.card (DirichletCharacter ℂ q) = q.totient :=
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hpow : χ ^ q.totient = 1 := by
    rw [← hcard, pow_card_eq_one']
  have hdiv : q.totient ∣ 2 := by
    have hq0 := NeZero.pos q
    interval_cases q <;> decide
  obtain ⟨k, hk⟩ := hdiv
  have hsq : χ ^ 2 = 1 := by rw [hk, pow_mul, hpow, one_pow]
  exact hc (inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hsq))

/-- Exact assembly of the sealed lab comparison for P0014 page 41.
CONDITIONAL on the half weighted book zero count and on the residual comparison
for primitive complex characters outside the certified range. -/
theorem inv_pos_half_le_of_complex_split (hB : MainHyps123.BookZeroCount)
    (hResidual : ∀ {r : ℕ} [NeZero r] (ψ : DirichletCharacter ℂ r),
      ψ.IsPrimitive → ψ⁻¹ ≠ ψ → 5 ≤ r → ∀ δ T : ℝ, max (4 * π ^ 2 * |δ|) 100 ≤ T →
      3.226 * envelopeLower r δ T < envelopeUpper r δ T →
      positiveEnvelope ψ⁻¹ δ T ≤ 3.226 * positiveEnvelope ψ δ T)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ⁻¹ ≠ χ) (δ T : ℝ) (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ⁻¹ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ⁻¹ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
      3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
          (ZeroCount1623.mult χ ρ.val : ℝ) *
            (Real.exp (-0.1598 * ρ.val.im) +
              if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  haveI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ : DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ :=
    DirichletCharacter.changeLevel_primitiveCharacter χ
  have hInv : DirichletCharacter.changeLevel χ.conductor_dvd_level χ.primitiveCharacter⁻¹ =
      χ⁻¹ := by rw [map_inv, hχ]
  have hc' : χ.primitiveCharacter⁻¹ ≠ χ.primitiveCharacter := by
    intro h
    apply hc
    rw [← hInv, h, hχ]
  rw [NegHalfPrimS1.pos_half_changeLevel χ.conductor_dvd_level _ χ⁻¹ hInv δ T,
    NegHalfPrimS1.pos_half_changeLevel χ.conductor_dvd_level _ χ hχ δ T]
  change positiveEnvelope χ.primitiveCharacter⁻¹ δ T ≤
    3.226 * positiveEnvelope χ.primitiveCharacter δ T
  have hprim := DirichletCharacter.primitiveCharacter_isPrimitive χ
  by_cases hb : envelopeUpper χ.conductor δ T ≤ 3.226 * envelopeLower χ.conductor δ T
  · exact inverse_le_of_count_budget hB χ.primitiveCharacter hprim δ T
      ((le_max_right _ _).trans hT) hb
  · exact hResidual χ.primitiveCharacter hprim hc'
      (five_le_of_inv_ne χ.primitiveCharacter hc') δ T hT (lt_of_not_ge hb)

example (hB : MainHyps123.BookZeroCount) (hResidual : _) :
    type_of% (@inv_pos_half_le_of_complex_split hB hResidual) =
      type_of% @NegHalfConjS1.inv_pos_half_le_of_complex := rfl

end LeanLab.HelfgottMajor.NegHalfCount935

#print axioms LeanLab.HelfgottMajor.NegHalfCount935.tailEnv_antitone_nonneg
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.positiveEnvelope_eq_upperTsum
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.positiveEnvelope_le_of_book_count
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.mass_le_twice_envelopeUpper_of_book_count
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.mass_le_explicit_of_book_count
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.positivePrefix_eq
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.positiveEnvelope_eq_layerCake
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.envelopeLower_le_of_book_count
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.inverse_le_of_count_budget
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.five_le_of_inv_ne
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.inv_pos_half_le_of_complex_split
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.envelopeLower_eq_integrals
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.envelopeLower_at_five_zero_hundred_neg
#print axioms LeanLab.HelfgottMajor.NegHalfCount935.count_budget_fails_at_five_zero_hundred
