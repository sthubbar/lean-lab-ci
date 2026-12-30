/-
A frequency split of the larger denominator family of Decomp461a.
The residual coefficient is first written as the remaining major frequency
integral, with the small denominator multiplier subtracted before any norm or
family sum is taken. The family sum over N is then cut at the square root
cutoff: a short initial range and the long range above it, each carrying the
same fifth logarithm budget.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Decomp461a
import LeanLab.BhowmikGrimmelt2026.UniformMinorWeight451
import LeanLab.task10013.Leaf461ResidualLowFrequency

namespace LeanLab.BhowmikGrimmelt2026

open MeasureTheory

/-- The pure continuous off rational integrand restricted to major arcs is interval integrable.
Obtained from the two established integrands whose difference it is. -/
private theorem residual_integrand461_integrable {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) {X : ℕ} (hX : 2 ≤ X) (N : ℕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : 10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X) :
    IntervalIntegrable
      (fun α => {α | MajorArc X ((X : ℝ) ^ ϑ) α}.indicator
        (fun α => Sphi ϕ N α ^ 2 *
          (nearContinuous432 G X ((X : ℝ) ^ ϑ) η α -
            continuousModel405 G ((X : ℝ) ^ ϑ)
              (fun q => η * X * q / (X : ℝ) ^ ϑ) α) * ee (-(N * α))) α)
      volume 0 1 := by
  have hf := (continuousTail_integrable432 hϕ hG hX N ϑ hϑ hη hscale).sub
    (centralAlias_integrable432 hϕ hG hX N ϑ hϑ hη hη1 hscale)
  apply hf.congr
  intro α hα
  have hα' : α ∈ Set.Icc (0 : ℝ) 1 := by
    exact Set.Ioc_subset_Icc_self
      (by simpa only [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hα)
  by_cases hm : MajorArc X ((X : ℝ) ^ ϑ) α
  · simp [centralAliasMultiplier432, Set.indicator, hm, hα']
    ring
  · simp [centralAliasMultiplier432, Set.indicator, hm]

/-- The removed small denominator integrand is interval integrable, from its uniform eta
square bound and the smoothing square membership. -/
private theorem small_den_integrand461_integrable {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) {X : ℕ} (hX : 2 ≤ X) (N : ℕ)
    (ϑ : ℝ) (hϑ : 0 < ϑ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hscale : 10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X) :
    IntervalIntegrable (fun α => Sphi ϕ N α ^ 2 *
      smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α * ee (-(N * α))) volume 0 1 := by
  obtain ⟨D, hD, hb⟩ := small_denominator_multiplier461 hG ϑ hϑ
  obtain ⟨M, hM⟩ := hϕ.compact.exists_bound_of_continuous hϕ.smooth.continuous
  have hMb : ∀ x, |ϕ x| ≤ max M 0 := by
    intro x
    exact (show |ϕ x| ≤ M by simpa only [Real.norm_eq_abs] using hM x).trans
      (le_max_left M 0)
  have hLp := smoothed_multiplier_memLp261 (le_max_right M 0) hMb
    (measurable_smallDenMultiplier461 hG X _ η) (by positivity : 0 ≤ D * η ^ 2)
    (hb X hX η hη hη1 hscale) N
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (hLp.integrable (by norm_num : (1 : ENNReal) ≤ 2))
  exact hi.mul_continuousOn
    (ee_contDiff.continuous.comp ((continuous_const.mul continuous_id).neg)).continuousOn

/-- LEAF. Step one of the reduction. The residual coefficient is exactly the
remaining major frequency integral: the major arc integrand, minus the removed
small denominator multiplier, both under the same smoothing square, the same
unit interval and the same Fourier sign. This is a pointwise identity in N and
carries no norm and no family sum. -/
theorem leaf461_residual_integral {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (X : ℕ) (hX : 2 ≤ X) (N : ℕ) (η : ℝ) (hη : 0 < η)
    (hη1 : η ≤ 1) (hscale : 10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X) :
    offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η =
      ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
        ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
          (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
            continuousModel405 G ((X : ℝ) ^ ϑ)
              (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
          smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α)) := by
  classical
  have hI1 := residual_integrand461_integrable hϕ hG hX N ϑ hϑ hη hη1 hscale
  have hI2 := small_den_integrand461_integrable hϕ hG hX N ϑ hϑ hη hη1 hscale
  rw [offRational_eq_integral432 hϕ hG hX N ϑ hϑ hη hη1 hscale, smallDenCoefficient461,
    ← intervalIntegral.integral_sub hI1 hI2]
  apply intervalIntegral.integral_congr
  intro α _
  by_cases hm : MajorArc X ((X : ℝ) ^ ϑ) α
  · have hmem : α ∈ {β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β} := hm
    simp only [Set.indicator, hmem, ite_true]
    ring
  · have hmem : α ∉ {β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β} := hm
    simp only [Set.indicator, hmem, ite_false]
    ring

/-- LEAF. Step two, the short initial range. On the frequencies at most the
square root cutoff the remaining major frequency family sum already obeys the
fifth logarithm budget. This is one inequality, on a proper sub-sum of the
family, and the number of retained frequencies is at most the square root of X. -/
theorem leaf461_residual_low_frequency {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∀ η : ℝ, 0 < η → η ≤ 1 → η < (X : ℝ) ^ (ϑ - 1 / 2) →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ (Finset.Icc 1 X).filter (fun N => 2 * N * N ≤ X),
        ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
          ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
            (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
              continuousModel405 G ((X : ℝ) ^ ϑ)
                (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
            smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  exact LeanLab.task10013.leaf461_residual_low_frequency_leaf hϕ hG ϑ hϑ hϑ'

/-- LEAF. Step three, the long range. Above the square root cutoff the
remaining major frequency family sum obeys the same fifth logarithm budget.
Here the frequencies are many, so this is the range where the cancellation of
the retained major frequencies has to be used; it is again one inequality on a
proper sub-sum of the family. -/
theorem leaf461_residual_high_frequency {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ)
    (hG : IsMajorWeight G) (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∀ η : ℝ, 0 < η → η ≤ 1 → η < (X : ℝ) ^ (ϑ - 1 / 2) →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 2 * N * N ≤ X),
        ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
          ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
            (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
              continuousModel405 G ((X : ℝ) ^ ϑ)
                (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
            smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  sorry

/-- The larger denominator family, assembled from the residual integral
identity and the two frequency ranges. The statement is the sealed one. -/
theorem large_denominator_family461_split {ϕ G : ℝ → ℝ} (hϕ : IsPhi ϕ) (hG : IsMajorWeight G)
    (ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ' : ϑ < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X → 2 ≤ (X : ℝ) ^ ϑ →
      ∀ η : ℝ, 0 < η → η ≤ 1 → η < (X : ℝ) ^ (ϑ - 1 / 2) →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ Finset.Icc 1 X,
        ‖offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  obtain ⟨C₀, hC₀, h₀⟩ := leaf461_residual_low_frequency hϕ hG ϑ hϑ hϑ'
  obtain ⟨C₁, hC₁, h₁⟩ := leaf461_residual_high_frequency hϕ hG ϑ hϑ hϑ'
  refine ⟨C₀ + C₁, by linarith, ?_⟩
  intro X hX hR η hη hη1 hsmall hscale
  have hterm : ∀ N ∈ Finset.Icc 1 X,
      ‖offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2 =
        ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
          ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
            (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
              continuousModel405 G ((X : ℝ) ^ ϑ)
                (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
            smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 := by
    intro N _
    rw [leaf461_residual_integral hϕ hG ϑ hϑ X hX N η hη hη1 hscale]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X)
    (fun N : ℕ => 2 * N * N ≤ X)
    (fun N : ℕ => ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
      ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
        (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
          continuousModel405 G ((X : ℝ) ^ ϑ)
            (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
        smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2)
  have hlo := h₀ X hX hR η hη hη1 hsmall hscale
  have hhi := h₁ X hX hR η hη hη1 hsmall hscale
  calc
    ∑ N ∈ Finset.Icc 1 X,
        ‖offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2
        = ∑ N ∈ Finset.Icc 1 X, ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
              (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
                continuousModel405 G ((X : ℝ) ^ ϑ)
                  (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
              smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 :=
        Finset.sum_congr rfl hterm
    _ = ∑ N ∈ (Finset.Icc 1 X).filter (fun N => 2 * N * N ≤ X),
          ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
              (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
                continuousModel405 G ((X : ℝ) ^ ϑ)
                  (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
              smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 +
        ∑ N ∈ (Finset.Icc 1 X).filter (fun N => ¬ 2 * N * N ≤ X),
          ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 *
            ({β : ℝ | MajorArc X ((X : ℝ) ^ ϑ) β}.indicator
              (fun β : ℝ => nearContinuous432 G X ((X : ℝ) ^ ϑ) η β -
                continuousModel405 G ((X : ℝ) ^ ϑ)
                  (fun q => η * X * q / (X : ℝ) ^ ϑ) β) α -
              smallDenMultiplier461 G X ((X : ℝ) ^ ϑ) η α) * ee (-(N * α))‖ ^ 2 :=
        hsplit.symm
    _ ≤ C₀ * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 +
          C₁ * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := add_le_add hlo hhi
    _ = (C₀ + C₁) * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by ring

/-- Pages 26 and 27. The short square-root cutoff fits the fourth-power budget
when theta is at least five sixteenths. -/
private theorem short_cutoff_budget943 {x η ϑ : ℝ} (hx : 1 ≤ x) (hϑ : 5 / 16 ≤ ϑ)
    (hscale : 10 * (x ^ ϑ) ^ 2 ≤ η * x) :
    Real.sqrt x ^ 3 ≤ η ^ 4 * x ^ 3 := by
  have hx0 : 0 < x := by linarith
  have hq : x ^ (5 / 8 : ℝ) ≤ (x ^ ϑ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith)
  have hp : x ^ (-(3 / 8) : ℝ) * x = x ^ (5 / 8 : ℝ) := by
    calc
      _ = x ^ (-(3 / 8) : ℝ) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by
        rw [← Real.rpow_add hx0]
        congr 1
        norm_num
  have hη : x ^ (-(3 / 8) : ℝ) ≤ η := by
    apply (mul_le_mul_iff_right₀ hx0).mp
    rw [mul_comm x (x ^ (-(3 / 8) : ℝ)), hp, mul_comm x η]
    exact hq.trans (by nlinarith only [hscale, sq_nonneg (x ^ ϑ)])
  have hlower : (x ^ (-(3 / 8) : ℝ)) ^ 4 * x ^ 3 ≤ η ^ 4 * x ^ 3 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hη 4) (by positivity)
  convert hlower using 1
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast, ← Real.rpow_add hx0]
  congr 1
  norm_num



/-- Pages 26 and 27, displays 7.5 and 7.8. A bounded residual multiplier already
suffices for the short initial cutoff range when theta is at least five sixteenths. -/
theorem leaf461_residual_low_frequency_large_theta943 {ϕ G : ℝ → ℝ}
    (hϕ : IsPhi ϕ) (hG : IsMajorWeight G) (ϑ : ℝ) (hϑ : 5 / 16 ≤ ϑ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      10 * ((X : ℝ) ^ ϑ) ^ 2 ≤ η * X →
      ∑ N ∈ (Finset.Icc 1 X).filter (fun N => 2 * N * N ≤ X),
        ‖offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2 ≤
        C * η ^ 4 * (X : ℝ) ^ 3 * Real.log X ^ 5 := by
  have hϑpos : 0 < ϑ := by linarith
  obtain ⟨F, hF, hf⟩ := fourier_decay hG.supp hG.smooth 0
  obtain ⟨D, hD, hd⟩ := bRhat_uniform451 hG
  obtain ⟨E, hE, he⟩ := alias_multiplier405 hG ϑ hϑpos
  obtain ⟨S, hS, hs⟩ := small_denominator_multiplier461 hG ϑ hϑpos
  obtain ⟨C, hC, hfamily⟩ := smoothed_family_bound261 hϕ
  let B := F + E + D + S
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨C * B ^ 2, by positivity, ?_⟩
  intro X hX η hη hη1 hscale
  let R : ℝ := (X : ℝ) ^ ϑ
  let T : ℕ → ℝ := fun q => η * X * q / R
  let A : Set ℝ := {α | MajorArc X R α}
  let U : ℝ → ℂ := A.indicator (fun α => nearContinuous432 G X R η α -
    continuousModel405 G R T α)
  let W : ℝ → ℂ := (Set.Icc 0 1).indicator
    (fun α => U α - smallDenMultiplier461 G X R η α)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hXp : (0 : ℝ) < X := by linarith
  have hR1 : 1 ≤ R := Real.one_le_rpow hX1 hϑpos.le
  have hRp : 0 < R := by linarith
  have hlarge : 10 * R ^ 2 ≤ X := hscale.trans
    (by nlinarith [mul_le_mul_of_nonneg_right hη1 hXp.le])
  have hRX : R ≤ X := by nlinarith only [hlarge, hR1, sq_nonneg (R - 1)]
  have hsep : 2 * R ^ 2 < X := by nlinarith only [hlarge, sq_pos_of_pos hRp]
  have hX10 : (10 : ℝ) ≤ X := by nlinarith only [hlarge, hR1, sq_nonneg (R - 1)]
  have hηsq : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
  have hmW : Measurable W :=
    ((((measurable_nearContinuous432 hG X R η).sub
      (measurable_continuousModel405 hG R T)).indicator (measurableSet_majorArc84 X R)).sub
      (measurable_smallDenMultiplier461 hG X R η)).indicator measurableSet_Icc
  have hbound (α : ℝ) : ‖W α‖ ≤ B := by
    by_cases hα : α ∈ Set.Icc (0 : ℝ) 1
    · simp only [W, Set.indicator_of_mem hα]
      have hSα := (hs X hX η hη hη1 hscale α).trans
        (by simpa using mul_le_mul_of_nonneg_left hηsq hS.le)
      have hU : ‖U α‖ ≤ F + E + D := by
        by_cases hm : α ∈ A
        · simp only [U, Set.indicator_of_mem hm]
          obtain ⟨p, _, hp⟩ := nearContinuous_canonical432 (G := G) (η := η)
            hXp hRp.le hRX hsep hα hm
          have hn : ‖nearContinuous432 G X R η α‖ ≤ F := by
            rw [hp]
            simpa only [centeredFourier405, neg_zero, Real.rpow_zero, mul_one] using hf _
          have hEα : ‖continuousModel405 G R T α - bRhat G R T α‖ ≤ E := by
            rw [norm_sub_rev]
            exact (he X hX η hη hscale α).trans
              (by simpa using mul_le_mul_of_nonneg_left hηsq hE.le)
          have hDα := hd X R η hR1 hη hscale α
          have hmodel : ‖continuousModel405 G R T α‖ ≤ E + D := by
            calc
              _ = ‖(continuousModel405 G R T α - bRhat G R T α) + bRhat G R T α‖ := by
                rw [sub_add_cancel]
              _ ≤ _ := (norm_add_le _ _).trans (add_le_add hEα hDα)
          exact (norm_sub_le _ _).trans (by linarith only [hn, hmodel])
        · simp only [U, Set.indicator_of_notMem hm, norm_zero]
          positivity
      exact (norm_sub_le _ _).trans (add_le_add hU hSα)
    · simp only [W, Set.indicator_of_notMem hα, norm_zero]
      exact hB
  let M := Nat.sqrt X
  have hM2 : 2 ≤ M := Nat.le_sqrt.mpr (by exact_mod_cast (by linarith : (4 : ℝ) ≤ X))
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hMcast : (M : ℝ) ≤ Real.sqrt X := by
    apply (Real.le_sqrt hMpos.le hXp.le).mpr
    exact_mod_cast Nat.sqrt_le' X
  let J := (Finset.Icc 1 X).filter (fun N => 2 * N * N ≤ X)
  have hJ : J ⊆ Finset.Icc 1 M := by
    intro N hN
    obtain ⟨hN, hcut⟩ := Finset.mem_filter.mp hN
    have hNlo := (Finset.mem_Icc.mp hN).1
    exact Finset.mem_Icc.mpr ⟨hNlo, Nat.le_sqrt.mpr (by nlinarith only [hcut])⟩
  have heq (N : ℕ) : offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η =
      ∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * W α * ee (-(N * α)) := by
    rw [leaf461_residual_integral hϕ hG ϑ hϑpos X hX N η hη hη1 hscale]
    apply intervalIntegral.integral_congr
    intro α hα
    have hα' : α ∈ Set.Icc (0 : ℝ) 1 := by
      simpa only [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hα
    simp only [W, Set.indicator_of_mem hα']
    rfl
  have hlog : Real.log M ≤ Real.log X := Real.log_le_log hMpos
    (by exact_mod_cast Nat.sqrt_le_self X)
  have hlog1 : 1 ≤ Real.log (X : ℝ) := by
    have hthree : (3 : ℝ) ≤ (X : ℝ) := by linarith only [hX10]
    have h := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hthree)
    simpa using h
  have hlog5 : Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 5 := by
    simpa using pow_le_pow_right₀ hlog1 (by decide : (1 : ℕ) ≤ 5)
  have hMbudget : (M : ℝ) ^ 3 ≤ η ^ 4 * (X : ℝ) ^ 3 :=
    (pow_le_pow_left₀ hMpos.le hMcast 3).trans (short_cutoff_budget943 hX1 hϑ hscale)
  change ∑ N ∈ J, ‖offRational432 ϕ G X N ϑ η - smallDenCoefficient461 ϕ G X N ϑ η‖ ^ 2 ≤ _
  simp_rw [heq]
  calc
    _ ≤ ∑ N ∈ Finset.Icc 1 M,
        ‖∫ α in (0 : ℝ)..1, Sphi ϕ N α ^ 2 * W α * ee (-(N * α))‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => sq_nonneg _)
    _ ≤ C * B ^ 2 * (M : ℝ) ^ 3 * Real.log M := hfamily M hM2 W hmW B hB hbound
    _ ≤ C * B ^ 2 * (η ^ 4 * (X : ℝ) ^ 3) * Real.log X ^ 5 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hMbudget (by positivity))
        (hlog.trans hlog5) (Real.log_natCast_nonneg M) (by positivity)
    _ = _ := by ring



end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf461_residual_integral
#print axioms LeanLab.BhowmikGrimmelt2026.leaf461_residual_low_frequency
#print axioms LeanLab.BhowmikGrimmelt2026.leaf461_residual_high_frequency
#print axioms LeanLab.BhowmikGrimmelt2026.large_denominator_family461_split

#print axioms LeanLab.BhowmikGrimmelt2026.short_cutoff_budget943
#print axioms LeanLab.BhowmikGrimmelt2026.leaf461_residual_low_frequency_large_theta943
