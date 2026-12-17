import LeanLab.KumchevLiu2007.SPLIT_left_half_middle_H_by_range
import LeanLab.KumchevLiu2007.SPLIT_block_inner_model_tail

/-
Split of the large-window tail estimate into its norm-square expansion, its diagonal
contribution and its ordered off-diagonal contribution.
-/

namespace LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a LeanLab.KumchevLiu2007.Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- P0088 page 11 Lemma 3.4, finite integration for the fixed tail.
A finite sum with cutoffs at the squared indices is interval integrable. -/
theorem tail_weight_sum_intervalIntegrable (S : Finset ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable
      (fun t => ∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ) ^ 2), c m) volume a b := by
  apply (intervalIntegrable_const (c := ∑ m ∈ S, ‖c m‖)).mono_fun'
  · simp_rw [Finset.sum_filter]
    exact (Finset.measurable_sum _ fun m _ =>
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun t => (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))

/-- LEAF: Expand the integrated squared norm of the fixed tail into its diagonal sum and
its ordered off-diagonal sum; this is the algebraic step that separates the two estimates. -/
theorem leaf_tail_sum_large_H_expand (Y z α a b : ℝ) :
    (∫ t in a..b,
      ‖∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
        roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
    (∫ t in a..b,
      ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
        ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
    (∫ t in a..b,
      ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
        ∑ n ∈ ((squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2)).erase m,
          ((roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) *
            (starRingEnd ℂ)
              (roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))).re) := by
  let S := squareWindow Y
  let T (t : ℝ) := S.filter (fun m : ℕ => t < (m : ℝ) ^ 2)
  let c (m : ℕ) : ℂ := roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let W (t : ℝ) := ∑ m ∈ T t, c m
  let D (t : ℝ) := ∑ m ∈ T t, ‖c m‖ ^ 2
  let E (t : ℝ) := ∑ m ∈ T t, ∑ n ∈ (T t).erase m, (c m * (starRingEnd ℂ) (c n)).re
  change (∫ t in a..b, ‖W t‖ ^ 2) = (∫ t in a..b, D t) + ∫ t in a..b, E t
  have hpoint (t : ℝ) : ‖W t‖ ^ 2 = D t + E t := by
    have hfull : ‖W t‖ ^ 2 = ∑ m ∈ T t, ∑ n ∈ T t, (c m * (starRingEnd ℂ) (c n)).re := by
      rw [Complex.sq_norm]
      have h := congrArg Complex.re (Complex.mul_conj (W t))
      simp only [Complex.ofReal_re] at h
      rw [← h]
      simp only [W, map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_comm]
    rw [hfull]
    dsimp only [D, E]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← Finset.add_sum_erase (T t) (fun n => (c m * (starRingEnd ℂ) (c n)).re) hm]
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hD : IntervalIntegrable D volume a b := tail_weight_sum_intervalIntegrable S _ a b
  have hWm : Measurable W := by
    simp_rw [W, T, Finset.sum_filter]
    exact Finset.measurable_sum _ fun m _ =>
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        measurable_const measurable_const
  have hWi : IntervalIntegrable (fun t => ‖W t‖ ^ 2) volume a b := by
    apply (intervalIntegrable_const (c := (∑ m ∈ S, ‖c m‖) ^ 2)).mono_fun'
      (hWm.norm.pow_const _).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun t => by
      change ‖(‖W t‖ ^ 2 : ℝ)‖ ≤ (∑ m ∈ S, ‖c m‖) ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _))) 2
  have hE : IntervalIntegrable E volume a b := by
    rw [← show (fun t => ‖W t‖ ^ 2 - D t) = E by
      funext t
      rw [hpoint]
      ring]
    exact hWi.sub hD
  rw [show (fun t => ‖W t‖ ^ 2) = (fun t => D t + E t) from funext hpoint,
    intervalIntegral.integral_add hD hE]

/-- LEAF: Bound the diagonal contribution to the fixed-tail mean square by the square of
the full window with the requested logarithmic saving; this isolates the non-cancellation part. -/
theorem leaf_tail_sum_large_H_diagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * windowY X ε ^ 2 / Real.log X ^ A := by
  refine ⟨1, by norm_num, fun B _ ε hε => ?_⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 7 / 24)).bound one_pos)
  refine ⟨1, max T 3, by norm_num, (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_right _ _), ?_⟩
  intro X H hX _ _ _ _ α q a _ _ _ _ z _ _
  let Y := windowY X ε
  let L := Real.log X
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hY : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith : 0 ≤ 7 / 12 + ε / 2)
  have hR : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (zero_lt_one.trans_le hY)
  have hlog : L ^ A ≤ Real.sqrt Y := by
    have h := hT X ((le_max_left _ _).trans hX)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _), one_mul] at h
    refine h.trans ?_
    rw [Real.sqrt_eq_rpow, show Y = X ^ (7 / 12 + ε / 2) from rfl, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  let c (m : ℕ) : ℂ := roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let D (t : ℝ) := ∑ m ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2), ‖c m‖ ^ 2
  have hInt : IntervalIntegrable D volume (Y / 4) (Y / 2) :=
    tail_weight_sum_intervalIntegrable _ _ _ _
  have hpoint (t : ℝ) : D t ≤ 2 * Real.sqrt Y := calc
    _ ≤ ∑ _ ∈ (squareWindow Y).filter (fun m : ℕ => t < (m : ℝ) ^ 2), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro m _
      apply pow_le_one₀ (norm_nonneg _)
      simp only [c, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      exact roughWeight_norm_le_one _ _
    _ ≤ ((squareWindow Y).card : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_filter_le _ _
    _ ≤ _ := by linarith [BlockSplit628.squareWindow_card_le Y, Real.one_le_sqrt.mpr hY]
  have hmono := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y / 2)
    hInt intervalIntegrable_const (fun t _ => hpoint t)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  change (∫ t in Y / 4..Y / 2, D t) ≤ 1 * Y ^ 2 / L ^ A
  calc
    _ ≤ (Y / 2 - Y / 4) * (2 * Real.sqrt Y) := hmono
    _ ≤ Y * Real.sqrt Y := by nlinarith [mul_nonneg (show 0 ≤ Y by linarith) hR.le]
    _ ≤ _ := by
      rw [one_mul, le_div_iff₀ (Real.rpow_pos_of_pos hL A)]
      calc
        _ = Y * (Real.sqrt Y * L ^ A) := by ring
        _ ≤ Y * (Real.sqrt Y * Real.sqrt Y) := by gcongr
        _ = _ := by rw [Real.mul_self_sqrt (by linarith : 0 ≤ Y), pow_two]

/-- LEAF: Bound the ordered off-diagonal contribution to the fixed-tail mean square by
the square of the full window with the requested logarithmic saving; this isolates the
phase-cancellation estimate between distinct indices. -/
theorem leaf_tail_sum_large_H_off_diagonal (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε →
      ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
        X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) →
        windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B →
        |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ →
        ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) →
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ∑ n ∈ ((squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2)).erase m,
              ((roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) *
                (starRingEnd ℂ)
                  (roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))).re) ≤
            C * windowY X ε ^ 2 / Real.log X ^ A := by
  obtain ⟨B0, hB0, h⟩ := leaf_tail_sum_large_H A hA
  refine ⟨B0, hB0, fun B hB ε hε => ?_⟩
  obtain ⟨C, X0, hC, hX0, k⟩ := h B hB ε hε
  refine ⟨C, X0, hC, hX0, ?_⟩
  intro X H hX hH hHU hYH hHi α q a hcop hqP hq hclose z hz hzY
  have htotal := k X H hX hH hHU hYH hHi α q a hcop hqP hq hclose z hz hzY
  let Y := windowY X ε
  have hY : 0 ≤ Y := Real.rpow_nonneg (by linarith [hX0.trans hX]) _
  rw [leaf_tail_sum_large_H_expand] at htotal
  refine le_trans (le_add_of_nonneg_left ?_) htotal
  exact intervalIntegral.integral_nonneg (by linarith : Y / 4 ≤ Y / 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Assembly of the fixed-tail mean square from its diagonal and off-diagonal bounds. -/
theorem leaf_tail_sum_large_H_split (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ, X0 ≤ X → X ^ (7 / 18 + ε) ≤ H → H ≤ X ^ (1 - ε) → windowY X ε ≤ H → H < windowY X ε * Real.log X ^ (A / 2) → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log X ^ B < (q : ℝ) → (q : ℝ) ≤ H / Real.log X ^ B → |(q : ℝ) * α - a| < (H / Real.log X ^ B)⁻¹ → ∀ z : ℝ, 2 < z → z ≤ windowY X ε ^ (1 / 6 + ε / 2) → (∫ t in (windowY X ε / 4)..(windowY X ε / 2), ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2), roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * windowY X ε ^ 2 / Real.log X ^ A := by
  obtain ⟨Bd, hBd, hd⟩ := leaf_tail_sum_large_H_diagonal A hA
  obtain ⟨Bo, hBo, ho⟩ := leaf_tail_sum_large_H_off_diagonal A hA
  refine ⟨max Bd Bo, lt_max_of_lt_right hBo, fun B hB ε hε => ?_⟩
  have hBdB : Bd ≤ B := (le_max_left _ _).trans hB
  have hBoB : Bo ≤ B := (le_max_right _ _).trans hB
  obtain ⟨Cd, Xd, hCd, hXd, hd'⟩ := hd B hBdB ε hε
  obtain ⟨Co, Xo, hCo, hXo, ho'⟩ := ho B hBoB ε hε
  refine ⟨Cd + Co, max Xd Xo, by positivity, hXd.trans (le_max_left _ _), ?_⟩
  intro X H hX hH hHU hYH hHi α q a hcop hqP hqQ hclose z hz hzY
  have hXdX : Xd ≤ X := (le_max_left _ _).trans hX
  have hXoX : Xo ≤ X := (le_max_right _ _).trans hX
  have ed := hd' X H hXdX hH hHU hYH hHi α q a hcop hqP hqQ hclose z hz hzY
  have eo := ho' X H hXoX hH hHU hYH hHi α q a hcop hqP hqQ hclose z hz hzY
  calc
    (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
        ‖∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
          roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ‖roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) +
        (∫ t in (windowY X ε / 4)..(windowY X ε / 2),
          ∑ m ∈ (squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2),
            ∑ n ∈ ((squareWindow (windowY X ε)).filter (fun m : ℕ => t < (m : ℝ) ^ 2)).erase m,
              ((roughWeight z m * fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) *
                (starRingEnd ℂ)
                  (roughWeight z n * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))).re) :=
      leaf_tail_sum_large_H_expand (windowY X ε) z α (windowY X ε / 4) (windowY X ε / 2)
    _ ≤ Cd * windowY X ε ^ 2 / Real.log X ^ A +
        Co * windowY X ε ^ 2 / Real.log X ^ A := add_le_add ed eo
    _ = (Cd + Co) * windowY X ε ^ 2 / Real.log X ^ A := by ring

end LeanLab.KumchevLiu2007.Eq33RouteD.SixthQuartersByH1122.SixthSplit
