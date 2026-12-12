/-
P0059 arXiv 1407.7902v1, page 7 display 2.47 and page 9 displays 2.59 to 2.64.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget_v2
import LeanLab.KadiriLumley2014.PROVE_endpoint_power_window_low4364
import LeanLab.KadiriLumley2014.SPLIT_table_endpoint_budget_low
import Batteries.Tactic.OpenPrivate

namespace LeanLab.KadiriLumley2014.Task807

open Real Finset MeasureTheory Task64 Task92 Task259 Task399 Task796 Row59Budget

open private StripZero squareRootLowerQ zeroS3UpperQ smoothingCoefficientQ row_certificate_facts
  row_endpoint_bounds row_smoothing_coefficient_le strip_zero_re_half_of_verified_height lowZeroBudgetQ
  smoothing_tail_le_of_band from LeanLab.KadiriLumley2014.SPLIT_Decomp92_table_endpoint_budget

/-- Page 7 display 2.47 at either height for the sixteen lower rows.
The left-closed ordinate window follows from the full reciprocal tail at H minus one.
CONDITIONAL ON Rosser's count. -/
theorem endpoint_power_window_of_rosser {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    {H : ℝ} (hH : H = 30610000000 ∨ H = 3000000000000) {V : ℝ} (hV : H ≤ V)
    (hCount : RosserCountBound) :
    positiveZeroSum (fun z => if H ≤ z.im ∧ z.im < V then 1 / z.im ^ (r.m + 1) else 0) ≤
      1 / H ^ r.m := by
  classical
  have hU : (1132491 : ℝ) ≤ H - 1 := by rcases hH with rfl | rfl <;> norm_num
  obtain ⟨hm5, hm59⟩ := row_m_bounds_low4364_S1k r hr hlow
  rw [positiveZeroSum_eq_finite V _ (fun ρ hρ => ite_eq_right (fun h => hρ.not_gt h.2))]
  simp only [mul_ite, mul_zero, ← Finset.sum_filter, mul_one_div]
  refine (finite_power_tail_le_of_cutoff (by omega) hU hCount _ (fun ρ hρ => ?_)).trans ?_
  · have h := (Finset.mem_filter.mp hρ).2.1
    linarith
  · simpa only [logPowerPrimitive, mul_one_div] using window_numeric_low4364_S1k hm5 hm59 hH

/-- Page 7 display 2.47 for both signs of the ordinate on the four upper rows.
CONDITIONAL ON Rosser's count. -/
theorem endpoint_mid_power_tail_of_rosser {r : PrintedRow} (hr : r ∈ tableTwo) (hhigh : 58 ≤ r.logIndex)
    (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
      (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1) ≤
      1 / (30610000000 : ℝ) ^ r.m := by
  classical
  let f (ρ : StripZero) := (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)
  have hConj (ρ : StripZero) : f (stripZeroConjS1k ρ) = f ρ := by
    have hn : (ρ : ℂ) ≠ 1 := fun he => (ne_of_lt ρ.2.2.2) (by rw [he]; simp)
    simp only [f, stripZeroConjS1k, Complex.conj_im, abs_neg]
    rw [analyticOrderNatAt_zeta_conj_S1k hn]
  have h := sum_abs_ordinate_le (fun y => (30610000000 : ℝ) < y) s f hConj (fun w hw => by
    calc
      _ = ∑ ρ ∈ w, (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / ρ.1.im ^ (r.m + 1) :=
        Finset.sum_congr rfl (fun ρ hρ => by simp [f, abs_of_pos (hw ρ hρ).1])
      _ ≤ zeroS3 r.m := finite_positive_power_le (tableTwo_parameters r hr).1 hCount w (fun ρ hρ => (hw ρ hρ).2))
  have hZ : zeroS3 r.m ≤ (zeroS3UpperQ r.m : ℝ) := by
    unfold zeroS3UpperQ
    push_cast
    exact zeroS3_rational_bound (by have := (tableTwo_parameters r hr).1; omega)
  have hNQ : ∀ t ∈ tableTwo, 58 ≤ t.logIndex → 2 * zeroS3UpperQ t.m ≤ 1 / (30610000000 : ℚ) ^ t.m := by
    decide +kernel
  have hN := (Rat.cast_le (K := ℝ)).mpr (hNQ r hr hhigh)
  push_cast at hN
  simpa only [not_le] using h.trans ((mul_le_mul_of_nonneg_left hZ (by norm_num)).trans hN)

/-- Platt and Trudgian Theorem 1 on arXiv page 2 covers the height 3e12
for both signs of the ordinate. P0059 page 6 Theorem 2.4 part a. -/
theorem verified_height_three_e12_of_platt_trudgian (hPT : PlattTrudgianHeight)
    (ρ : StripZero) (hγ : |ρ.1.im| ≤ 3000000000000) : ρ.1.re = 1 / 2 := by
  have hHeight : VerifiedHeight 3000000000000 :=
    fun z hz h0 h1 hp ht => hPT z hz h0 h1 hp (ht.trans (by norm_num))
  exact strip_zero_re_half_of_verified_height hHeight ρ hγ

/-- The rational tail envelope on the sixteen lower rows at the later height. -/
private def lowTailUpperQ (r : PrintedRow) : ℚ :=
  smoothingCoefficientQ r * (zeroS3UpperQ r.m * (2 / squareRootLowerQ r) +
    zeroS3UpperQ 2 / 3000000000000 ^ (r.m - 2) * (1 + 1 / 10 ^ 18))

/-- P0059 page 9 displays 2.59 to 2.64 and page 13 Table 2.
The sum above the original height is at most one divided by ten million on the sixteen lower rows.
CONDITIONAL ON verification through 3e12 and Rosser's count. -/
theorem endpoint_low_rows_tail_le_1e7 {r : PrintedRow} (hr : r ∈ tableTwo) (hlow : r.logIndex ≤ 57)
    (hHeight : VerifiedHeight 3000000000000) (hCount : RosserCountBound) (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      1 / 10 ^ 7 := by
  let X := rowEndpointX r
  let S : ℝ := squareRootLowerQ r
  let K := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
    ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m)
  let V : ℝ := 3000000000000
  have hSq : S ^ 2 ≤ X := (row_endpoint_bounds hr).2.2.2
  have hS : (10 ^ 9 : ℝ) ≤ S := by
    dsimp [S]
    exact_mod_cast (row_certificate_facts r hr).1
  have hS0 : 0 < S := by linarith
  have hXbig : (10 ^ 18 : ℝ) ≤ X := by
    have h := (pow_le_pow_left₀ (by norm_num) hS 2).trans hSq
    norm_num at h ⊢
    exact h
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hm := (tableTwo_parameters r hr).1
  obtain ⟨hδ, hu, _⟩ := row_reals_S10f hr
  have hK0 : 0 ≤ K := by
    have hF := higherFactor_nonneg_S10 r.m hδ.le
    have hE := sub_nonneg.mpr (Real.one_le_exp hu.le)
    dsimp [K]
    positivity
  have hNear (ρ : StripZero) (_ : (30610000000 : ℝ) < |ρ.1.im|) (hρ : |ρ.1.im| ≤ V) :
      X ^ (ρ.1.re - 1) + X ^ (-ρ.1.re) ≤ 2 / S := by
    rw [strip_zero_re_half_of_verified_height hHeight ρ hρ,
      show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hX0.le, ← Real.sqrt_eq_rpow]
    have h := inv_anti₀ hS0 (Real.le_sqrt_of_sq_le hSq)
    rw [div_eq_mul_inv]
    linarith only [h]
  have hbound := smoothing_tail_le_of_band hm hδ hu hX1 (by norm_num [V])
    (show 0 ≤ 2 / S by positivity) hNear hCount s
  have hZ (k : ℕ) (hk : 0 < k) : zeroS3 k ≤ (zeroS3UpperQ k : ℝ) := by
    unfold zeroS3UpperQ
    push_cast
    exact zeroS3_rational_bound hk
  have hZ0 (k : ℕ) (hk : 2 ≤ k) : 0 ≤ zeroS3 k := by
    simpa using finite_positive_power_le hk hCount ∅ (by simp)
  have hfar : 1 + X⁻¹ ≤ 1 + 1 / 10 ^ 18 := by
    rw [one_div]
    exact add_le_add le_rfl (inv_anti₀ (by norm_num) hXbig)
  have hnum : ∀ t ∈ tableTwo, t.logIndex ≤ 57 → lowTailUpperQ t ≤ 1 / 10 ^ 7 := by
    decide +kernel
  have hQ := (Rat.cast_le (K := ℝ)).mpr (hnum r hr hlow)
  unfold lowTailUpperQ at hQ
  push_cast at hQ
  refine hbound.trans (le_trans ?_ hQ)
  change K * (zeroS3 r.m * (2 / S) + zeroS3 2 / V ^ (r.m - 2) * (1 + X⁻¹)) ≤ _
  apply mul_le_mul (row_smoothing_coefficient_le hr) _ (by positivity [hZ0 r.m hm, hZ0 2 (by omega)])
    (hK0.trans (row_smoothing_coefficient_le hr))
  exact add_le_add (mul_le_mul_of_nonneg_right (hZ r.m (by omega)) (by positivity))
    (mul_le_mul (div_le_div_of_nonneg_right (hZ 2 (by omega)) (by positivity)) hfar
      (by positivity) (by positivity [(hZ0 2 (by omega)).trans (hZ 2 (by omega))]))

/-- The bound above H fits the separate allowance in the old low-row split.
CONDITIONAL ON verification through 3e12 and Rosser's count. P0059 page 9 display 2.64. -/
theorem endpoint_high_height_zero_tail_of_verification {r : PrintedRow} (hr : r ∈ tableTwo)
    (hlow : r.logIndex ≤ 57) (hHeight : VerifiedHeight 3000000000000) (hCount : RosserCountBound)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      highZeroBudget r.logIndex := by
  refine (endpoint_low_rows_tail_le_1e7 hr hlow hHeight hCount s).trans ?_
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hlow <;> try omega
  all_goals norm_num [highZeroBudget]

/-- The middle band on the four upper rows meets its separate allowance.
CONDITIONAL ON verification through 3e12 and Rosser's count. P0059 page 9 display 2.64. -/
theorem endpoint_mid_height_zero_sum_high_of_verification {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) (hHeight : VerifiedHeight 3000000000000) (hCount : RosserCountBound)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000 ∧ |ρ.1.im| ≤ 3000000000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤ 1 / 100000 := by
  have hs := table_small_steps r hr
  have hδ : (0 : ℝ) < r.deltaQ := by exact_mod_cast hs.1
  have hu : (0 : ℝ) < r.uQ := by
    have h := (Rat.cast_le (K := ℝ)).mpr hs.2.2.1
    have h2 : (0 : ℝ) < ((1 / 10 ^ 12 : ℚ) : ℝ) := by norm_num
    linarith
  have hX : 0 < rowEndpointX r := by
    unfold rowEndpointX PrintedRow.threshold
    have hne : r.logIndex ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    positivity
  have he : 0 < Real.exp (r.uQ : ℝ) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu)
  have hC : 0 ≤ higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) :=
    div_nonneg (mul_nonneg (higherFactor_nonneg_S10 r.m hδ.le) (by positivity))
      (mul_pos he (pow_pos hδ _)).le
  have hXh : 0 ≤ rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := Real.rpow_nonneg hX.le _
  have hsub : s.filter (fun ρ => ¬ |ρ.1.im| ≤ 30610000000 ∧ |ρ.1.im| ≤ 3000000000000) =
      (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
        (fun ρ => ¬ |ρ.1.im| ≤ 30610000000) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr (fun ρ _ => and_comm)
  rw [hsub]
  set C := higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) /
      ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) with hCdef
  calc ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
        zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ
      ≤ ∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
          C * ((analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
            rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
        refine Finset.sum_le_sum (fun ρ hρ => ?_)
        have hρ1 := Finset.mem_filter.mp hρ
        have hρ2 := (Finset.mem_filter.mp hρ1.1).2
        have hre := strip_zero_re_half_of_verified_height hHeight ρ hρ2
        have h := zeroSummand_le_rpow_S10 r.m hδ hu hX.le ρ (by linarith [hρ1.2])
        rw [hre] at h
        exact h
    _ = C * (∑ ρ ∈ (s.filter (fun ρ => |ρ.1.im| ≤ 3000000000000)).filter
          (fun ρ => ¬ |ρ.1.im| ≤ 30610000000),
          (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) / |ρ.1.im| ^ (r.m + 1)) *
            rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C * (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) := by
        gcongr
        exact endpoint_mid_power_tail_of_rosser hr hhigh hCount _
    _ ≤ 1 / 100000 := endpoint_mid_numeric_S10 hr hhigh

/-- The phase envelope below the original height gives the separate envelope
allowance for all four upper rows. CONDITIONAL ON the original verified height and Rosser's count.
P0059 page 9 displays 2.56 to 2.58 and page 13 Table 2. -/
theorem endpoint_low_height_envelope_high_of_verification {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) (hHeight : VerifiedHeight 30610000000) (hCount : RosserCountBound)
    (s : Finset StripZero) :
    ∑ ρ ∈ s.filter (fun ρ => |ρ.1.im| ≤ 30610000000), zeroSummand r.m r.deltaQ r.uQ (rowEndpointX r) ρ ≤
      highRowEnvelopeBudgetS10 r.logIndex := by
  simpa only [ite_eq_right (by omega : ¬ r.logIndex ≤ 57)] using
    endpoint_low_height_envelope_of_rosser_height hr hHeight hCount s

/-- The available certified phase envelopes exceed the tighter split allowances
at the first row and row 59. P0059 page 9 display 2.64 and page 13 Table 2. -/
theorem below_height_envelopes_exceed_split_allowances :
    lowZeroBudget 0 < (lowZeroBudgetQ 0 : ℝ) ∧ highRowLowZeroBudgetS10 59 < (lowZeroBudgetQ 59 : ℝ) := by
  norm_num [lowZeroBudget, highRowLowZeroBudgetS10, lowZeroBudgetQ]

end LeanLab.KadiriLumley2014.Task807
