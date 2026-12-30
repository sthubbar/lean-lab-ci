/-
Section 7.2 of P0029, arXiv 2607.27282 v2, pages 26 and 27.
The residual estimates use the varying smoothing at each N.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.SPLIT_off_rational_family432
import LeanLab.BhowmikGrimmelt2026.SPLIT_large_denominator_family461
import LeanLab.BhowmikGrimmelt2026.IntegerArcs461
import LeanLab.BhowmikGrimmelt2026.Lemma72Proof
import LeanLab.BhowmikGrimmelt2026.TailPower432
import LeanLab.BhowmikGrimmelt2026.OptimizedScale673

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

/-- The coefficient restricted to the noninteger major arcs of page 26. -/
noncomputable def otherArcTail405 (ϕ G : ℝ → ℝ) (X N : ℕ) (ϑ η : ℝ) : ℂ :=
  ∫ α in (0 : ℝ)..1,
    ({α : ℝ | MajorArc X ((X : ℝ) ^ ϑ) α} ∩
      {α : ℝ | intDist α ≤ (X : ℝ) ^ ϑ / (X : ℝ)}ᶜ).indicator
      (fun α => Sphi ϕ N α ^ 2 *
        (nearTransform328 G X ((X : ℝ) ^ ϑ) η α -
          continuousModel405 G ((X : ℝ) ^ ϑ)
            (fun q => η * X * q / (X : ℝ) ^ ϑ) α) * ee (-(N * α))) α

/-- LEAF: Page 26, display 7.5. Below denominator two there are no noninteger arcs. -/
theorem leaf_other_arcs_single_den405 (ϕ G : ℝ → ℝ) {X : ℕ} (N : ℕ) {ϑ η : ℝ}
    (hR : (X : ℝ) ^ ϑ < 2) : otherArcTail405 ϕ G X N ϑ η = 0 := by
  have hempty : ({α : ℝ | MajorArc X ((X : ℝ) ^ ϑ) α} ∩
      {α : ℝ | intDist α ≤ (X : ℝ) ^ ϑ / (X : ℝ)}ᶜ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro α ⟨⟨q, hq, hqR, a, _, hclose⟩, hfar⟩
    have hq_lt : (q : ℝ) < 2 := hqR.trans_lt hR
    have hq_nat : q < 2 := by exact_mod_cast hq_lt
    have hq_one : q = 1 := by omega
    subst q
    exact hfar ((intDist_le_abs_sub α a).trans (by simpa using hclose))
  simp [otherArcTail405, hempty]

/-- The noninteger family estimate with the full error from display 7.5 on page 26.
The family mean square squares the sum of the quadratic error and the Farey remainder. -/
theorem other_arc_tail_with_remainder405 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X, ‖otherArcTail405 ϕ G X N ϑ η‖ ^ 2 ≤
        C * (η ^ 2 + ((X : ℝ) ^ ϑ) ^ 2 *
          (η * X / ((X : ℝ) ^ ϑ) ^ 2) ^ (-A)) ^ 2 * (X : ℝ) ^ 3 * Real.log X := by
  classical
  obtain ⟨C, hC, hfamily⟩ := smoothed_family_bound261 hϕ
  obtain ⟨D, hD, hnear⟩ := nearTransform_bound328 hG hϑ
  obtain ⟨E, hE, halias⟩ := alias_multiplier405 hG ϑ hϑ
  obtain ⟨F, hlemma⟩ := lemma72 G hG A hA
  let B : ℝ := D + E + max F 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C * B ^ 2, by positivity, ?_⟩
  intro X hX η hη hη1 hscale
  let R : ℝ := (X : ℝ) ^ ϑ
  let T : ℕ → ℝ := fun q => η * X * q / R
  let K : ℝ := η ^ 2 + R ^ 2 * (η * X / R ^ 2) ^ (-A)
  let s : Set ℝ := {α | MajorArc X R α} ∩ {α | intDist α ≤ R / (X : ℝ)}ᶜ
  let W : ℝ → ℂ := (Set.Icc 0 1 ∩ s).indicator
    (fun α => nearTransform328 G X R η α - continuousModel405 G R T α)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hXone : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hR : 1 ≤ R := Real.one_le_rpow hXone hϑ.le
  have hRpos : 0 < R := by linarith
  have hK : η ^ 2 ≤ K := by
    dsimp [K]
    exact le_add_of_nonneg_right (by positivity)
  have hK0 : 0 ≤ K := (sq_nonneg η).trans hK
  have hs : MeasurableSet s := (measurableSet_majorArc84 X R).inter
    (measurableSet_le measurable_intDist461 measurable_const).compl
  have hW : Measurable W :=
    ((measurable_nearTransform328 hG.supp hXpos hRpos hη).sub
      (measurable_continuousModel405 hG R T)).indicator (measurableSet_Icc.inter hs)
  have hbound (α : ℝ) : ‖W α‖ ≤ B * K := by
    by_cases hm : α ∈ Set.Icc 0 1 ∩ s
    · simp only [W, Set.indicator_of_mem hm]
      have hn := hnear X hX η hη hη1 hscale α hm.1 hm.2.1
      have hl := (hlemma X R η hR hη hη1 hscale α).1 hm.2.1
      have ha := halias X hX η hη hscale α
      let u := nearTransform328 G X R η α
      let v := bRhat G R T α
      let w := continuousModel405 G R T α
      change ‖1 - u‖ ≤ D * η ^ 2 at hn
      change ‖v - 1‖ ≤ F * K at hl
      change ‖v - w‖ ≤ E * η ^ 2 at ha
      calc
        ‖u - w‖ = ‖(u - 1) + ((1 - v) + (v - w))‖ := by
          congr 1
          ring
        _ ≤ ‖1 - u‖ + (‖v - 1‖ + ‖v - w‖) := by
          rw [norm_sub_rev 1 u, norm_sub_rev v 1]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
        _ ≤ D * K + (max F 0 * K + E * K) :=
          add_le_add (hn.trans (mul_le_mul_of_nonneg_left hK hD))
            (add_le_add (hl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0))
              (ha.trans (mul_le_mul_of_nonneg_left hK hE.le)))
        _ = B * K := by dsimp [B]; ring
    · simp only [W, Set.indicator_of_notMem hm]
      simpa using mul_nonneg hB hK0
  have heq (N : ℕ) : otherArcTail405 ϕ G X N ϑ η =
      ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * W α * ee (-(N * α)) := by
    unfold otherArcTail405
    apply intervalIntegral.integral_congr
    intro α hα
    have hα' : α ∈ Set.Icc (0 : ℝ) 1 := by simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hα
    change s.indicator _ α = _
    by_cases hmem : α ∈ s <;> simp [W, R, T, hα', hmem, Set.indicator]
  simp_rw [heq]
  convert hfamily X hX W hW (B * K) (mul_nonneg hB hK0) hbound using 1
  change C * B ^ 2 * K ^ 2 * (X : ℝ) ^ 3 * Real.log X = _
  ring

/-- Pages 26 and 27, displays 7.5 and 7.8.
A fixed power margin in the lower bound for eta absorbs the Farey remainder. -/
theorem other_arc_tail_power_eta405 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (δ : ℝ) (hδ : 0 ≤ δ) (hgap : δ < 1 - 2 * ϑ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (X : ℝ) ^ (-δ) ≤ η →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X, ‖otherArcTail405 ϕ G X N ϑ η‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  let A : ℝ := (2 * ϑ + 2 * δ) / (1 - 2 * ϑ - δ)
  have hA : 0 < A := div_pos (by positivity) (by linarith)
  obtain ⟨C, hC, hb⟩ := other_arc_tail_with_remainder405 hϕ hG ϑ hϑ A hA
  refine ⟨64 * C, by positivity, ?_⟩
  intro X hX η hη hη1 hlarge hscale
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have ha := tail_absorption_power432 hXpos hϑ hδ hgap hlarge
  have hlog := (leaf_off_eta_range_arithmetic432 hϑ hX hη hη1 hscale).2.2.2
  let K : ℝ := η ^ 2 + ((X : ℝ) ^ ϑ) ^ 2 *
    (η * X / ((X : ℝ) ^ ϑ) ^ 2) ^ (-A)
  have hK : K ≤ 2 * η ^ 2 := by dsimp [K, A]; linarith only [ha]
  refine (hb X hX η hη hη1 hscale).trans ?_
  change C * K ^ 2 * (X : ℝ) ^ 3 * Real.log X ≤ _
  calc
    _ ≤ C * (2 * η ^ 2) ^ 2 * (X : ℝ) ^ 3 * (16 * Real.log X ^ 5) := by
      apply mul_le_mul _ hlog (Real.log_natCast_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [K]; positivity) hK 2) hC)
        (by positivity)
    _ = _ := by ring

/-- Page 27, display 7.9. The paper's choice eta equal to R to the power minus one
quarter gives the noninteger remainder the power X to three minus theta. -/
theorem other_arc_tail_paper_eta405 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 4 / 9) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      (X : ℝ) ^ ϑ ≤ ((X : ℝ) / 10) ^ (4 / 9 : ℝ) →
      ∑ N ∈ Finset.Icc 1 X,
        ‖otherArcTail405 ϕ G X N ϑ (((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ))‖ ^ 2 ≤
        C * (X : ℝ) ^ (3 - ϑ) * Real.log X ^ 5 := by
  obtain ⟨C, hC, hb⟩ := other_arc_tail_power_eta405 hϕ hG ϑ hϑ (ϑ / 4)
    (by positivity) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro X hX hscale
  let η : ℝ := ((X : ℝ) ^ ϑ) ^ (-(1 / 4) : ℝ)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXpos : (0 : ℝ) < X := by linarith
  have hη : η = (X : ℝ) ^ (-(ϑ / 4)) := by
    unfold η
    rw [← Real.rpow_mul hXpos.le]
    congr 1
    ring
  have hη1 : η ≤ 1 := by
    rw [hη]
    exact Real.rpow_le_one_of_one_le_of_nonpos hX1 (by linarith)
  have hpow : η ^ 4 * (X : ℝ) ^ 3 = (X : ℝ) ^ (3 - ϑ) := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le, ← Real.rpow_natCast,
      ← Real.rpow_add hXpos]
    congr 1
    push_cast
    ring
  have hRp : 0 < (X : ℝ) ^ ϑ := Real.rpow_pos_of_pos hXpos ϑ
  have hscale' := (optimized_scale_iff673 hXpos.le hRp).2 hscale
  have hf := hb X hX η (by dsimp [η]; positivity) hη1 hη.ge hscale'
  calc
    _ ≤ C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := hf
    _ = _ := by rw [mul_assoc C, hpow]

/-- LEAF: Pages 26 and 27, displays 7.5 and 7.8.
The Farey remainder fits the target when eta is at least X to theta minus one half. -/
theorem leaf_other_arcs_large_eta405 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 →
      (X : ℝ) ^ (ϑ - 1 / 2) ≤ η →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X, ‖otherArcTail405 ϕ G X N ϑ η‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨C, hC, hb⟩ := other_arc_tail_power_eta405 hϕ hG ϑ hϑ (1 / 2 - ϑ)
    (by linarith) (by linarith)
  refine ⟨C, hC, ?_⟩
  intro X hX η hη hη1 hlarge hscale
  exact hb X hX η hη hη1
    (by simpa only [show -(1 / 2 - ϑ) = ϑ - 1 / 2 by ring] using hlarge) hscale

/-- LEAF: Pages 26 and 27, displays 7.5 and 7.8.
CONDITIONAL on leaf461_residual_low_frequency and leaf461_residual_high_frequency.
This is the noninteger family below the large eta range, with at least two denominators. -/
theorem leaf_other_arcs_small_eta405 {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∀ η : ℝ, 0 < η → η ≤ 1 → η < (X : ℝ) ^ (ϑ - 1 / 2) →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X, ‖otherArcTail405 ϕ G X N ϑ η‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨Cr, hCr, hres⟩ := large_denominator_family461_split hϕ hG ϑ hϑ hϑ'
  obtain ⟨Cs, hCs, hsmall⟩ := small_denominator_family461 hϕ hG ϑ hϑ
  obtain ⟨Ca, hCa, halias⟩ := central_alias_family432 hϕ hG ϑ hϑ
  obtain ⟨Ci, hCi, hinteger⟩ := leaf_denominator_one405 hϕ hG ϑ hϑ hϑ'
  refine ⟨4 * (Cr + 16 * Cs + 16 * Ca + Ci), by positivity, ?_⟩
  intro X hX hR η hη hη1 hηsmall hscale
  let off (N : ℕ) := offRational432 ϕ G X N ϑ η
  let central (N : ℕ) := centralAlias432 ϕ G X N ϑ η
  let other (N : ℕ) := otherArcTail405 ϕ G X N ϑ η
  let integer (N : ℕ) :=
    ∫ α in (0 : ℝ)..1,
      ({α : ℝ | MajorArc X ((X : ℝ) ^ ϑ) α} ∩
        {α : ℝ | intDist α ≤ (X : ℝ) ^ ϑ / (X : ℝ)}).indicator
        (fun α => Sphi ϕ N α ^ 2 *
          (nearTransform328 G X ((X : ℝ) ^ ϑ) η α -
            continuousModel405 G ((X : ℝ) ^ ϑ)
              (fun q => η * X * q / (X : ℝ) ^ ϑ) α) * ee (-(N * α))) α
  let J := Finset.Icc 1 X
  have hcoeff (N : ℕ) : (other N - off N) - central N = -integer N := by
    have h := leaf_region_split405 hϕ hG hX N ϑ hϑ hη
    change continuousTail405 ϕ G X N ϑ η = integer N + other N at h
    dsimp only [off, central, offRational432]
    linear_combination -h
  have hoff := coefficient_split328 J off (fun N => smallDenCoefficient461 ϕ G X N ϑ η)
  have hother := coefficient_split328 J other off
  have hdiff := coefficient_split328 J (fun N => other N - off N) central
  simp_rw [hcoeff, norm_neg] at hdiff
  have hr := hres X hX hR η hη hη1 hηsmall hscale
  have hs := hsmall X hX η hη hη1 hscale
  have ha := halias X hX η hη hη1 hscale
  have hi := hinteger X hX η hη hη1 hscale
  change (∑ N ∈ J, ‖off N - smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2) ≤ _ at hr
  change (∑ N ∈ J, ‖smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2) ≤ _ at hs
  change (∑ N ∈ J, ‖central N‖ ^ 2) ≤ _ at ha
  change (∑ N ∈ J, ‖integer N‖ ^ 2) ≤ _ at hi
  change (∑ N ∈ J, ‖other N‖ ^ 2) ≤ _
  have hlog := (leaf_off_eta_range_arithmetic432 hϑ hX hη hη1 hscale).2.2.2
  nlinarith only [hoff, hother, hdiff, hr, hs, ha, hi,
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ Cs * η ^ 4 * (X : ℝ) ^ 3),
    mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ Ca * η ^ 4 * (X : ℝ) ^ 3)]

/-- Pages 26 and 27. Exact assembly of leaf_other_arcs405.
CONDITIONAL on leaf461_residual_low_frequency and leaf461_residual_high_frequency. -/
theorem leaf_other_arcs405_split {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → ∀ η : ℝ, 0 < η → η ≤ 1 →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖∫ α in (0 : ℝ)..1,
          ({α : ℝ | MajorArc X ((X : ℝ) ^ ϑ) α} ∩
            {α : ℝ | |α - ((round α : ℤ) : ℝ)| ≤ (X : ℝ) ^ ϑ / (X : ℝ)}ᶜ).indicator
            (fun α => Sphi ϕ N α ^ 2 *
              (nearTransform328 G X ((X : ℝ) ^ ϑ) η α -
                continuousModel405 G ((X : ℝ) ^ ϑ)
                  (fun q => η * X * q / (X : ℝ) ^ ϑ) α) * ee (-(N * α))) α‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨C₁, hC₁, hlarge⟩ := leaf_other_arcs_large_eta405 hϕ hG ϑ hϑ hϑ'
  obtain ⟨C₂, hC₂, hsmall⟩ := leaf_other_arcs_small_eta405 hϕ hG ϑ hϑ hϑ'
  refine ⟨C₁ + C₂, by positivity, ?_⟩
  intro X hX η hη hη1 hscale
  change (∑ N ∈ Finset.Icc 1 X, ‖otherArcTail405 ϕ G X N ϑ η‖ ^ 2) ≤ _
  have hlog := Real.log_natCast_nonneg X
  have hbudget : 0 ≤ η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by positivity
  by_cases hR : 2 ≤ (X : ℝ) ^ ϑ
  · by_cases hηlarge : (X : ℝ) ^ (ϑ - 1 / 2) ≤ η
    · have h := hlarge X hX η hη hη1 hηlarge hscale
      nlinarith only [h, mul_nonneg hC₂ hbudget]
    · have h := hsmall X hX hR η hη hη1 (lt_of_not_ge hηlarge) hscale
      nlinarith only [h, mul_nonneg hC₁ hbudget]
  · have hzero : (∑ N ∈ Finset.Icc 1 X, ‖otherArcTail405 ϕ G X N ϑ η‖ ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro N _
      rw [leaf_other_arcs_single_den405 ϕ G N (lt_of_not_ge hR)]
      simp
    rw [hzero]
    positivity

#print axioms otherArcTail405
#print axioms leaf_other_arcs_single_den405
#print axioms other_arc_tail_with_remainder405
#print axioms other_arc_tail_power_eta405
#print axioms other_arc_tail_paper_eta405
#print axioms leaf_other_arcs_large_eta405
#print axioms leaf_other_arcs_small_eta405
#print axioms leaf_other_arcs405_split

end LeanLab.BhowmikGrimmelt2026
