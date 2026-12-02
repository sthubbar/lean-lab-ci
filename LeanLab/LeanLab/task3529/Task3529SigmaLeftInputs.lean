import LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit

/-!
# Inputs for the left half panel of `Burst9Matrix.entry_5_0`, branch repair of
`free-nv-glm/task3529`

The branch `free-nv-glm/task3529` replaced the `by sorry` of
`LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left.leaf_sigma_left`
with an argument that does not type check: its last line is `exact hI`, where `hI` is an
`IntervalIntegrable` proof for the integrand and the goal is the numeric inequality
`0.0021039266 ≤ ∫ t in 1..8/5, sigma0 t / (2 * t)`.

This module holds the two things that scratch work was aiming at, both now proved: the
two-sided rational enclosures of the four logarithms of the first midpoint panel of
`[1, 8/5]`, and the lower bound on `sigma0` at the panel midpoint `403/400`. The second is
what `sigma0_mid_panel` needs as its `hA` input, so the second split can start from here.

AI wrote this Lean code. Binary Goldbach is OPEN; nothing here proves it.
-/
noncomputable section
namespace LeanLab.task3529
open Real Set intervalIntegral Filter MeasureTheory
open scoped Topology
open LeanLab.ChenDoubleSieve.Wu04Integral
open LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_kit

/-- The four logarithms of the first midpoint panel of `[1, 8/5]`, each enclosed to twelve
decimals by the atanh series of `log_enclosure`: `log (803/400)`, `log (1203/1200)`,
`log (201/200)` and `log (203/200)`. The panel weights `log (t + 1) / t` at its midpoint `403/400`
are these four numbers up to the factors `403/400` and `1/2`. -/
theorem panel_log_bounds :
    (0.696890166838779 : ℝ) ≤ log (803/400 : ℝ) ∧ log (803/400 : ℝ) ≤ (0.696890166838780 : ℝ) ∧
    (0.002496880198587 : ℝ) ≤ log (1203/1200 : ℝ) ∧
      log (1203/1200 : ℝ) ≤ (0.002496880198588 : ℝ) ∧
    (0.004987541511039 : ℝ) ≤ log (201/200 : ℝ) ∧
      log (201/200 : ℝ) ≤ (0.004987541511040 : ℝ) ∧
    (0.014888612493750 : ℝ) ≤ log (203/200 : ℝ) ∧
      log (203/200 : ℝ) ≤ (0.014888612493751 : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (log_enclosure (y := (803/400 : ℝ)) (x := (403/1203 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 18).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (803/400 : ℝ)) (x := (403/1203 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 18).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (1203/1200 : ℝ)) (x := (1/801 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 12).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (1203/1200 : ℝ)) (x := (1/801 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 12).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (201/200 : ℝ)) (x := (1/401 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 12).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (201/200 : ℝ)) (x := (1/401 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 12).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (203/200 : ℝ)) (x := (3/403 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 12).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (203/200 : ℝ)) (x := (3/403 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 12).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]

/-- `log 2` to twenty decimals, from the atanh series of `log_enclosure` at `x = 1/3` with
thirty terms; the remainder is `2 * (1/3)^61 / (1 - 1/9)`, below `1e-29`. The panel proofs of
this ladder need `log 2` this tight because the alternating expansion of `sigma` multiplies it by
a coefficient of size one and the budget of `sigma0_at_403_400_lower` is `3e-15`. -/
private theorem log_two_deep :
    (0.69314718055994530941 : ℝ) ≤ log 2 ∧ log 2 ≤ (0.69314718055994530942 : ℝ) := by
  constructor
  · have h := (log_enclosure (y := (2 : ℝ)) (x := (1/3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (2 : ℝ)) (x := (1/3 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]

/-- `log 4` to twenty decimals, twice `log_two_deep`. -/
private theorem log_four_deep :
    (1.38629436111989061882 : ℝ) ≤ log 4 ∧ log 4 ≤ (1.38629436111989061884 : ℝ) := by
  have h2 := log_two_deep
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [h2.1, h2.2]

/-- `log (5/3)` to twenty decimals from the atanh series at `x = 1/4`, thirty terms. -/
private theorem log_five_thirds_deep :
    (0.51082562376599068320 : ℝ) ≤ log (5/3) ∧ log (5/3) ≤ (0.51082562376599068321 : ℝ) := by
  constructor
  · have h := (log_enclosure (y := (5/3 : ℝ)) (x := (1/4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (5/3 : ℝ)) (x := (1/4 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]

/-- `log (803/400)` to twenty decimals from the atanh series at `x = 403/1203`, thirty terms. -/
private theorem log_803_deep :
    (0.69689016683877968628 : ℝ) ≤ log (803/400) ∧
      log (803/400) ≤ (0.69689016683877968629 : ℝ) := by
  constructor
  · have h := (log_enclosure (y := (803/400 : ℝ)) (x := (403/1203 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (803/400 : ℝ)) (x := (403/1203 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]

/-- `log (401/400)` to twenty decimals from the atanh series at `x = 1/801`, sixteen terms. -/
private theorem log_401_deep :
    (0.00249688019858719898 : ℝ) ≤ log (401/400) ∧
      log (401/400) ≤ (0.00249688019858719899 : ℝ) := by
  constructor
  · have h := (log_enclosure (y := (401/400 : ℝ)) (x := (1/801 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 16).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  · have h := (log_enclosure (y := (401/400 : ℝ)) (x := (1/801 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 16).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 4000000 in
/-- `sigma 3 5 4`, the normalising constant of `sigma0`, from below to ten decimals: the lower
bound `sigma_lower_bound` gives at `a = 3`, `b = 5`, `c = 4`, `m = 3` with twenty terms, whose
first term alone is `log 4 * log (5/3) - (log 4 - 1/2 - (log 2)/2)`. The twenty term remainder is
`(1)^20 / (4^20 * 3) * ∫_2^4 log v`, below `1e-13`. -/
private theorem sigma_3_5_4_lower_deep : (0.1716934196 : ℝ) ≤ sigma 3 5 4 := by
  have hlow := sigma_lower_bound (a := 3) (b := (5 : ℝ)) (c := (4 : ℝ))
    (m := (3 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 20
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((5 : ℝ) - 1) = (4 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (4 : ℝ)) (m := (3 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have h4 : (1.38629436111989061882 : ℝ) ≤ log 4 := log_four_deep.1
  have h4u : log 4 ≤ (1.38629436111989061884 : ℝ) := log_four_deep.2
  have h53 : (0.51082562376599068320 : ℝ) ≤ log (5/3) := log_five_thirds_deep.1
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have hP : (0.70815468174 : ℝ) ≤ log 4 * log (5/3) := by
    have hm := mul_le_mul h4 h53 (by norm_num) (by linarith [h4])
    linarith [hm]
  linarith [hlow, hP, h4u, h2]

set_option maxHeartbeats 4000000 in
/-- `sigma 3 (1203/400) (803/400)`, the numerator of `sigma0` at the midpoint `403/400`, from
below: `sigma_lower_bound` at `a = 3`, `b = 1203/400`, `c = 803/400`, `m = 1603/800` with eight
terms. The panel is only `3/400` wide, so the eight term remainder
`(3/800)^8 / ((1603/800)^8 * 3) * ∫_2^(803/400) log v` is below `1e-24` and the bound is the
value of `sigma` to eighteen decimals. -/
private theorem sigma_1203_803_lower_deep :
    (4.6719236735e-6 : ℝ) ≤ sigma 3 (1203/400) (803/400) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1203/400 : ℝ)) (c := (803/400 : ℝ))
    (m := (1603/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1203/400 : ℝ) - 1) = (803/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (803/400 : ℝ)) (m := (1603/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hb : (0.69689016683877968628 : ℝ) ≤ log (803/400) := log_803_deep.1
  have hbu : log (803/400) ≤ (0.69689016683877968629 : ℝ) := log_803_deep.2
  have h401 : (0.00249688019858719898 : ℝ) ≤ log (401/400) := log_401_deep.1
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have hP : (0.00174005125816987845 : ℝ) ≤ log (803/400) * log (401/400) := by
    have hm := mul_le_mul hb h401 (by norm_num) (by linarith [hb])
    linarith [hm]
  linarith [hlow, hP, hbu, h2]

/-- Wu 2004 displays 3.21 and 3.22, the `sigma0` kernel at the midpoint `403/400` of the first of
the forty panels of the left half `[1, 8/5]` of `a_{6,1}`. With
`sigma0 t = sigma 3 (t + 2) (t + 1) / (1 - sigma 3 5 4)` this is
`4.671923674807664e-6 / 0.8283065803041241 = 5.640331473754927e-6`, so the stated bound leaves
`3.8e-15`; a thirty digit quadrature of the two integrals agrees. The numerator comes from
`sigma_1203_803_lower_deep`, the denominator from `sigma_3_5_4_lower_deep`, and the constants are
chosen so that `5.64033147e-6 * 0.8283065804 ≤ 4.6719236735e-6` holds exactly. -/
theorem sigma0_at_403_400_lower :
    (0.00000564033147 : ℝ) ≤ sigma0 (403/400 : ℝ) := by
  have hS := sigma_1203_803_lower_deep
  have hK : sigma 3 5 4 ≥ (0.1716934196 : ℝ) := sigma_3_5_4_lower_deep
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    have h := sigma_3_5_4_bounds_exact.2
    linarith
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by linarith
  have hS' : (4.6719236735e-6 : ℝ) ≤ sigma 3 (403/400 + 2) (403/400 + 1) := by
    simpa only [show (403/400 : ℝ) + 2 = 1203/400 by norm_num,
      show (403/400 : ℝ) + 1 = 803/400 by norm_num] using hS
  unfold sigma0
  rw [le_div_iff₀ hKpos]
  nlinarith [hS', hKhi]

/-- Panel 0 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[1, 203/200]`, the first of
the forty midpoint panels of width `3/200` that `leaf_sigma_left` decomposes into. The midpoint
bound is `sigma0_at_403_400_lower`, the slope bound is `log (401/400) / (803/400) / (1 - sigma 3 5 4)`
capped at `0.0015016`, the curvature bound is `sigma0_second_lower` with `C = 0.0982` from
`2/3 - log (201/200)`, and the panel is narrow enough that `b - a = 3/200 <= m log (b/a)`. -/
private theorem fine_pan_0 :
    (5.5e-8 : ℝ) ≤ ∫ t in (1 : ℝ)..(203/200 : ℝ), sigma0 t / (2 * t) := by
  have hA0 : (0.00000564033147 : ℝ) ≤ sigma0 (403/400 : ℝ) := sigma0_at_403_400_lower
  have hB0 : ((log (((403/400 : ℝ) + 2) / 3) / ((403/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0015016 : ℝ) := by
    have hlog : log (((403/400 : ℝ) + 2) / 3) ≤ (0.00249688019858719899 : ℝ) := by
      have h := log_401_deep.2
      simpa only [show (((403/400 : ℝ) + 2) / 3) = 401/400 by norm_num] using h
    have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have h1 : log (((403/400 : ℝ) + 2) / 3) / ((403/400 : ℝ) + 1) ≤
        (0.00249688019858719899 : ℝ) / ((403/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((403/400 : ℝ) + 2) / 3) / ((403/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.00249688019858719899 : ℝ) / ((403/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.00249688019858719899 : ℝ) / ((403/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.00249688019858719899 : ℝ) / ((403/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.00249688019858719899 : ℝ) / ((403/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0015016 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (1 : ℝ) (203/200 : ℝ),
      2 * (0.0982 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hX : (0.6616 : ℝ) ≤ (1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) - log (((203/200 : ℝ) + 2) / 3)) := by
      have h := panel_log_bounds.2.2.2.2.2.1
      have e : (((203/200 : ℝ) + 2) / 3) = 201/200 := by norm_num
      rw [e]
      linarith
    have hXpos : (0 : ℝ) < (1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) - log (((203/200 : ℝ) + 2) / 3)) := by
      linarith
    have hden : (0 : ℝ) < ((203/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0982 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.6616 : ℝ) / ((203/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0982 : ℝ) ≤ ((1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) -
        log (((203/200 : ℝ) + 2) / 3)) / ((203/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have hKhi : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
        linarith [sigma_3_5_4_bounds_exact.1]
      have g1 : 2 * (0.0982 : ℝ) ≤ (0.6616 : ℝ) / ((203/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.6616 : ℝ) / ((203/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) - log (((203/200 : ℝ) + 2) / 3)) /
            ((203/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) -
          log (((203/200 : ℝ) + 2) / 3)) / ((203/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) - log (((203/200 : ℝ) + 2) / 3)) /
            ((203/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((1 : ℝ) + 2) * ((1 : ℝ) + 1) - log (((203/200 : ℝ) + 2) / 3)) /
            ((203/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (1 : ℝ)) (b := (203/200 : ℝ)) (C := (0.0982 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hl : (0.014888612493750 : ℝ) ≤ log (203/200) := panel_log_bounds.2.2.2.2.2.2.1
  have hL0 : (203/200 : ℝ) - 1 ≤ (403/400 : ℝ) * log ((203/200 : ℝ) / 1) := by
    have hl' : (0.014888612493750 : ℝ) ≤ log ((203/200 : ℝ) / 1) := by
      simpa using hl
    nlinarith [hl']
  have h := sigma0_mid_panel (a := (1 : ℝ)) (b := (203/200 : ℝ)) (m := (403/400 : ℝ))
    (A := (0.00000564033147 : ℝ)) (B := (0.0015016 : ℝ)) (C := (0.0982 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hl]

set_option maxHeartbeats 4000000 in
/-- `sigma 3 (1209/400) (809/400)`, the numerator of `sigma0` at the midpoint `409/400` of panel 1,
from `sigma_lower_bound` at `a = 3`, `b = 1209/400`, `c = 809/400`, `m = 1609/800`, eight terms. -/
private theorem sigma_1209_809_lower_deep :
    (4.17695430584e-5 : ℝ) ≤ sigma 3 (1209/400) (809/400) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1209/400 : ℝ)) (c := (809/400 : ℝ))
    (m := (1609/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1209/400 : ℝ) - 1) = (809/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (809/400 : ℝ)) (m := (1609/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hb1 : (0.70433436995050970256 : ℝ) ≤ log (809/400) := by
    have h := (log_enclosure (y := (809/400 : ℝ)) (x := (409/1209 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hb2 : log (809/400) ≤ (0.70433436995050970257 : ℝ) := by
    have h := (log_enclosure (y := (809/400 : ℝ)) (x := (409/1209 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h403 : (0.00747201483870099511 : ℝ) ≤ log (403/400) := by
    have h := (log_enclosure (y := (403/400 : ℝ)) (x := (3/803 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 16).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have h403u : log (403/400) ≤ (0.00747201483870099512 : ℝ) := by
    have h := (log_enclosure (y := (403/400 : ℝ)) (x := (3/803 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 16).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.70433436995050970256 * 0.00747201483870099511 : ℝ) ≤
      log (809/400) * log (403/400) := by
    have hm := mul_le_mul hb1 h403 (by norm_num) (by linarith [hb1])
    linarith [hm]
  linarith [hlow, hP, hb1, hb2, h403, h403u, h2, h2u]

/-- Panel 1 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[203/200, 103/100]`, the
second of the forty midpoint panels of width `3/200`. Midpoint `409/400`, slope cap `0.00447` from
`log (403/400) / (809/400) / (1 - sigma 3 5 4)`, curvature cap `C = 0.0964` from
`403/603 - log (101/100)`. -/
private theorem fine_pan_1 :
    (3.82e-7 : ℝ) ≤ ∫ t in (203/200 : ℝ)..(103/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_1209_809_lower_deep
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hA0 : (5.04276e-5 : ℝ) ≤ sigma0 (409/400 : ℝ) := by
    have hS' : (4.17695430584e-5 : ℝ) ≤ sigma 3 (409/400 + 2) (409/400 + 1) := by
      simpa only [show (409/400 : ℝ) + 2 = 1209/400 by norm_num,
        show (409/400 : ℝ) + 1 = 809/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((409/400 : ℝ) + 2) / 3) / ((409/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.00447 : ℝ) := by
    have hu : log (403/400) ≤ (0.00747201483870099512 : ℝ) := by
      have h := (log_enclosure (y := (403/400 : ℝ)) (x := (3/803 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) 16).2
      refine le_trans h ?_
      norm_num [Finset.sum_range_succ]
    have hlog : log (((409/400 : ℝ) + 2) / 3) ≤ (0.00747201483870099512 : ℝ) := by
      have e : (((409/400 : ℝ) + 2) / 3) = 403/400 := by norm_num
      rw [e]
      exact hu
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have h1 : log (((409/400 : ℝ) + 2) / 3) / ((409/400 : ℝ) + 1) ≤
        (0.00747201483870099512 : ℝ) / ((409/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((409/400 : ℝ) + 2) / 3) / ((409/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.00747201483870099512 : ℝ) / ((409/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.00747201483870099512 : ℝ) / ((409/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.00747201483870099512 : ℝ) / ((409/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.00747201483870099512 : ℝ) / ((409/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.00447 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (203/200 : ℝ) (103/100 : ℝ),
      2 * (0.0964 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hX : (0.6583 : ℝ) ≤ (1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) -
        log (((103/100 : ℝ) + 2) / 3)) := by
      have h := (log_enclosure (y := (101/100 : ℝ)) (x := (1/201 : ℝ))
        (by norm_num) (by norm_num) (by norm_num) 12).2
      have hu : log (101/100) ≤ (0.00995033085316808285 : ℝ) := by
        refine le_trans h ?_
        norm_num [Finset.sum_range_succ]
      have hu' : log (((103/100 : ℝ) + 2) / 3) ≤ (0.00995033085316808285 : ℝ) := by
        have e : (((103/100 : ℝ) + 2) / 3) = 101/100 := by norm_num
        rw [e]
        exact hu
      linarith [hu']
    have hXpos : (0 : ℝ) < (1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) -
        log (((103/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((103/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0964 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.6583 : ℝ) / ((103/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0964 : ℝ) ≤ ((1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) -
        log (((103/100 : ℝ) + 2) / 3)) / ((103/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
        linarith [sigma_3_5_4_bounds_exact.1]
      have g1 : 2 * (0.0964 : ℝ) ≤ (0.6583 : ℝ) / ((103/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.6583 : ℝ) / ((103/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) - log (((103/100 : ℝ) + 2) / 3)) /
            ((103/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) -
          log (((103/100 : ℝ) + 2) / 3)) / ((103/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) - log (((103/100 : ℝ) + 2) / 3)) /
            ((103/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((203/200 : ℝ) + 2) * ((203/200 : ℝ) + 1) - log (((103/100 : ℝ) + 2) / 3)) /
            ((103/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (203/200 : ℝ)) (b := (103/100 : ℝ)) (C := (0.0964 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL : (0.01467018974779374789 : ℝ) ≤ log (206/203) := by
    have h := (log_enclosure (y := (206/203 : ℝ)) (x := (3/409 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 16).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL' : (0.01467018974779374789 : ℝ) ≤ log ((103/100 : ℝ) / (203/200 : ℝ)) := by
    have e : ((103/100 : ℝ) / (203/200 : ℝ)) = 206/203 := by norm_num
    rw [e]
    exact hL
  have hL0 : (103/100 : ℝ) - (203/200 : ℝ) ≤ (409/400 : ℝ) * log ((103/100 : ℝ) / (203/200 : ℝ)) := by
    nlinarith [hL']
  have h := sigma0_mid_panel (a := (203/200 : ℝ)) (b := (103/100 : ℝ)) (m := (409/400 : ℝ))
    (A := (5.04276e-5 : ℝ)) (B := (0.00447 : ℝ)) (C := (0.0964 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL, hL']


set_option maxHeartbeats 4000000 in
/-- `sigma 3 243/80 163/80`, the numerator of `sigma0` at the midpoint `83/80` of panel 2. -/
private theorem sigma_p2_lower :
    (0.0001152644195 : ℝ) ≤ sigma 3 (243/80 : ℝ) (163/80 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (243/80 : ℝ)) (c := (163/80 : ℝ))
    (m := (323/160 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((243/80 : ℝ) - 1) = (163/80 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (163/80 : ℝ)) (m := (323/160 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.71172356613288072179 : ℝ) ≤ log (163/80 : ℝ) := by
    have h := (log_enclosure (y := (163/80 : ℝ)) (x := (83/243 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (163/80 : ℝ) ≤ (0.7117235661328807218 : ℝ) := by
    have h := (log_enclosure (y := (163/80 : ℝ)) (x := (83/243 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.01242251999855715331 : ℝ) ≤ log (81/80 : ℝ) := by
    have h := (log_enclosure (y := (81/80 : ℝ)) (x := (1/161 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (81/80 : ℝ) ≤ (0.01242251999855715332 : ℝ) := by
    have h := (log_enclosure (y := (81/80 : ℝ)) (x := (1/161 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.71172356613288072179 * 0.01242251999855715331 : ℝ) ≤
      log (163/80 : ℝ) * log (81/80 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 2 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[103/100, 209/200]`. -/
private theorem fine_pan_2 :
    (0.0000010178246 : ℝ) ≤ ∫ t in (103/100 : ℝ)..(209/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p2_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (81/80 : ℝ) ≤ (0.01242251999855715332 : ℝ) := by
    have h := (log_enclosure (y := (81/80 : ℝ)) (x := (1/161 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (203/200 : ℝ) ≤ (0.014888612493750655 : ℝ) := by
    have h := (log_enclosure (y := (203/200 : ℝ)) (x := (3/403 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.014458083175229923 : ℝ) ≤ log (209/206 : ℝ) := by
    have h := (log_enclosure (y := (209/206 : ℝ)) (x := (3/415 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.014458083175229923 : ℝ) ≤ log ((209/200 : ℝ) / (103/100 : ℝ)) := by
    have e : ((209/200 : ℝ) / (103/100 : ℝ)) = 209/206 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.000139156711086 : ℝ) ≤ sigma0 (83/80 : ℝ) := by
    have hS' : (0.0001152644195 : ℝ) ≤ sigma 3 (83/80 + 2) (83/80 + 1) := by
      simpa only [show (83/80 : ℝ) + 2 = 243/80 by norm_num,
        show (83/80 : ℝ) + 1 = 163/80 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((83/80 : ℝ) + 2) / 3) / ((83/80 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.00736073153903 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((83/80 : ℝ) + 2) / 3) ≤ (0.01242251999855715332 : ℝ) := by
      have e : (((83/80 : ℝ) + 2) / 3) = 81/80 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((83/80 : ℝ) + 2) / 3) / ((83/80 : ℝ) + 1) ≤
        (0.01242251999855715332 : ℝ) / ((83/80 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((83/80 : ℝ) + 2) / 3) / ((83/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.01242251999855715332 : ℝ) / ((83/80 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.01242251999855715332 : ℝ) / ((83/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.01242251999855715332 : ℝ) / ((83/80 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.01242251999855715332 : ℝ) / ((83/80 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.00736073153903 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (103/100 : ℝ) (209/200 : ℝ),
      2 * (0.0945552249 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.65507838 : ℝ) ≤ (1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) -
        log (((209/200 : ℝ) + 2) / 3)) := by
      have e : (((209/200 : ℝ) + 2) / 3) = 203/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) -
        log (((209/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((209/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0945552249 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.65507838 : ℝ) / ((209/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0945552249 : ℝ) ≤ ((1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) -
        log (((209/200 : ℝ) + 2) / 3)) / ((209/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0945552249 : ℝ) ≤ (0.65507838 : ℝ) / ((209/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.65507838 : ℝ) / ((209/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) - log (((209/200 : ℝ) + 2) / 3)) /
            ((209/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) -
          log (((209/200 : ℝ) + 2) / 3)) / ((209/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) - log (((209/200 : ℝ) + 2) / 3)) /
            ((209/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((103/100 : ℝ) + 2) * ((103/100 : ℝ) + 1) - log (((209/200 : ℝ) + 2) / 3)) /
            ((209/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (103/100 : ℝ)) (b := (209/200 : ℝ)) (C := (0.0945552249 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (209/200 : ℝ) - (103/100 : ℝ) ≤ (83/80 : ℝ) * log ((209/200 : ℝ) / (103/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (103/100 : ℝ)) (b := (209/200 : ℝ)) (m := (83/80 : ℝ))
    (A := (0.000139156711086 : ℝ)) (B := (0.00736073153903 : ℝ)) (C := (0.0945552249 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1221/400 821/400`, the numerator of `sigma0` at the midpoint `421/400` of panel 3. -/
private theorem sigma_p3_lower :
    (0.00022444283295 : ℝ) ≤ sigma 3 (1221/400 : ℝ) (821/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1221/400 : ℝ)) (c := (821/400 : ℝ))
    (m := (1621/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1221/400 : ℝ) - 1) = (821/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (821/400 : ℝ)) (m := (1621/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.71905856234444623474 : ℝ) ≤ log (821/400 : ℝ) := by
    have h := (log_enclosure (y := (821/400 : ℝ)) (x := (421/1221 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (821/400 : ℝ) ≤ (0.71905856234444623475 : ℝ) := by
    have h := (log_enclosure (y := (821/400 : ℝ)) (x := (421/1221 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.01734863833461300155 : ℝ) ≤ log (407/400 : ℝ) := by
    have h := (log_enclosure (y := (407/400 : ℝ)) (x := (7/807 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (407/400 : ℝ) ≤ (0.01734863833461300156 : ℝ) := by
    have h := (log_enclosure (y := (407/400 : ℝ)) (x := (7/807 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.71905856234444623474 * 0.01734863833461300155 : ℝ) ≤
      log (821/400 : ℝ) * log (407/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 3 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[209/200, 53/50]`. -/
private theorem fine_pan_3 :
    (0.0000019419987 : ℝ) ≤ ∫ t in (209/200 : ℝ)..(53/50 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p3_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (407/400 : ℝ) ≤ (0.01734863833461300156 : ℝ) := by
    have h := (log_enclosure (y := (407/400 : ℝ)) (x := (7/807 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (51/50 : ℝ) ≤ (0.019802627296179714 : ℝ) := by
    have h := (log_enclosure (y := (51/50 : ℝ)) (x := (1/101 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.014252022707201448 : ℝ) ≤ log (212/209 : ℝ) := by
    have h := (log_enclosure (y := (212/209 : ℝ)) (x := (3/421 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.014252022707201448 : ℝ) ≤ log ((53/50 : ℝ) / (209/200 : ℝ)) := by
    have e : ((53/50 : ℝ) / (209/200 : ℝ)) = 212/209 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.000270965893862 : ℝ) ≤ sigma0 (421/400 : ℝ) := by
    have hS' : (0.00022444283295 : ℝ) ≤ sigma 3 (421/400 + 2) (421/400 + 1) := by
      simpa only [show (421/400 : ℝ) + 2 = 1221/400 by norm_num,
        show (421/400 : ℝ) + 1 = 821/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((421/400 : ℝ) + 2) / 3) / ((421/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0102044856404 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((421/400 : ℝ) + 2) / 3) ≤ (0.01734863833461300156 : ℝ) := by
      have e : (((421/400 : ℝ) + 2) / 3) = 407/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((421/400 : ℝ) + 2) / 3) / ((421/400 : ℝ) + 1) ≤
        (0.01734863833461300156 : ℝ) / ((421/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((421/400 : ℝ) + 2) / 3) / ((421/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.01734863833461300156 : ℝ) / ((421/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.01734863833461300156 : ℝ) / ((421/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.01734863833461300156 : ℝ) / ((421/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.01734863833461300156 : ℝ) / ((421/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0102044856404 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (209/200 : ℝ) (53/50 : ℝ),
      2 * (0.0927154767 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.65179014 : ℝ) ≤ (1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) -
        log (((53/50 : ℝ) + 2) / 3)) := by
      have e : (((53/50 : ℝ) + 2) / 3) = 51/50 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) -
        log (((53/50 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((53/50 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0927154767 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.65179014 : ℝ) / ((53/50 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0927154767 : ℝ) ≤ ((1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) -
        log (((53/50 : ℝ) + 2) / 3)) / ((53/50 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0927154767 : ℝ) ≤ (0.65179014 : ℝ) / ((53/50 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.65179014 : ℝ) / ((53/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) - log (((53/50 : ℝ) + 2) / 3)) /
            ((53/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) -
          log (((53/50 : ℝ) + 2) / 3)) / ((53/50 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) - log (((53/50 : ℝ) + 2) / 3)) /
            ((53/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((209/200 : ℝ) + 2) * ((209/200 : ℝ) + 1) - log (((53/50 : ℝ) + 2) / 3)) /
            ((53/50 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (209/200 : ℝ)) (b := (53/50 : ℝ)) (C := (0.0927154767 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (53/50 : ℝ) - (209/200 : ℝ) ≤ (421/400 : ℝ) * log ((53/50 : ℝ) / (209/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (209/200 : ℝ)) (b := (53/50 : ℝ)) (m := (421/400 : ℝ))
    (A := (0.000270965893862 : ℝ)) (B := (0.0102044856404 : ℝ)) (C := (0.0927154767 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1227/400 827/400`, the numerator of `sigma0` at the midpoint `427/400` of panel 4. -/
private theorem sigma_p4_lower :
    (0.00036860840855 : ℝ) ≤ sigma 3 (1227/400 : ℝ) (827/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1227/400 : ℝ)) (c := (827/400 : ℝ))
    (m := (1627/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1227/400 : ℝ) - 1) = (827/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (827/400 : ℝ)) (m := (1627/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.72634014791570932761 : ℝ) ≤ log (827/400 : ℝ) := by
    have h := (log_enclosure (y := (827/400 : ℝ)) (x := (427/1227 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (827/400 : ℝ) ≤ (0.72634014791570932762 : ℝ) := by
    have h := (log_enclosure (y := (827/400 : ℝ)) (x := (427/1227 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 24).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.02225060893481975884 : ℝ) ≤ log (409/400 : ℝ) := by
    have h := (log_enclosure (y := (409/400 : ℝ)) (x := (9/809 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (409/400 : ℝ) ≤ (0.02225060893481975885 : ℝ) := by
    have h := (log_enclosure (y := (409/400 : ℝ)) (x := (9/809 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.72634014791570932761 * 0.02225060893481975884 : ℝ) ≤
      log (827/400 : ℝ) * log (409/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 4 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[53/50, 43/40]`. -/
private theorem fine_pan_4 :
    (0.0000031369908 : ℝ) ≤ ∫ t in (53/50 : ℝ)..(43/40 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p4_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (409/400 : ℝ) ≤ (0.02225060893481975885 : ℝ) := by
    have h := (log_enclosure (y := (409/400 : ℝ)) (x := (9/809 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (41/40 : ℝ) ≤ (0.024692612590371502 : ℝ) := by
    have h := (log_enclosure (y := (41/40 : ℝ)) (x := (1/81 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.014051753455650345 : ℝ) ≤ log (215/212 : ℝ) := by
    have h := (log_enclosure (y := (215/212 : ℝ)) (x := (3/427 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.014051753455650345 : ℝ) ≤ log ((43/40 : ℝ) / (53/50 : ℝ)) := by
    have e : ((43/40 : ℝ) / (53/50 : ℝ)) = 215/212 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.000445014463572 : ℝ) ≤ sigma0 (427/400 : ℝ) := by
    have hS' : (0.00036860840855 : ℝ) ≤ sigma 3 (427/400 + 2) (427/400 + 1) := by
      simpa only [show (427/400 : ℝ) + 2 = 1227/400 by norm_num,
        show (427/400 : ℝ) + 1 = 827/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((427/400 : ℝ) + 2) / 3) / ((427/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0129928754074 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((427/400 : ℝ) + 2) / 3) ≤ (0.02225060893481975885 : ℝ) := by
      have e : (((427/400 : ℝ) + 2) / 3) = 409/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((427/400 : ℝ) + 2) / 3) / ((427/400 : ℝ) + 1) ≤
        (0.02225060893481975885 : ℝ) / ((427/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((427/400 : ℝ) + 2) / 3) / ((427/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.02225060893481975885 : ℝ) / ((427/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.02225060893481975885 : ℝ) / ((427/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.02225060893481975885 : ℝ) / ((427/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.02225060893481975885 : ℝ) / ((427/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0129928754074 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (53/50 : ℝ) (43/40 : ℝ),
      2 * (0.0909199871 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.64851 : ℝ) ≤ (1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) -
        log (((43/40 : ℝ) + 2) / 3)) := by
      have e : (((43/40 : ℝ) + 2) / 3) = 41/40 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) -
        log (((43/40 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((43/40 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0909199871 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.64851 : ℝ) / ((43/40 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0909199871 : ℝ) ≤ ((1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) -
        log (((43/40 : ℝ) + 2) / 3)) / ((43/40 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0909199871 : ℝ) ≤ (0.64851 : ℝ) / ((43/40 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.64851 : ℝ) / ((43/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) - log (((43/40 : ℝ) + 2) / 3)) /
            ((43/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) -
          log (((43/40 : ℝ) + 2) / 3)) / ((43/40 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) - log (((43/40 : ℝ) + 2) / 3)) /
            ((43/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((53/50 : ℝ) + 2) * ((53/50 : ℝ) + 1) - log (((43/40 : ℝ) + 2) / 3)) /
            ((43/40 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (53/50 : ℝ)) (b := (43/40 : ℝ)) (C := (0.0909199871 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (43/40 : ℝ) - (53/50 : ℝ) ≤ (427/400 : ℝ) * log ((43/40 : ℝ) / (53/50 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (53/50 : ℝ)) (b := (43/40 : ℝ)) (m := (427/400 : ℝ))
    (A := (0.000445014463572 : ℝ)) (B := (0.0129928754074 : ℝ)) (C := (0.0909199871 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1233/400 833/400`, the numerator of `sigma0` at the midpoint `433/400` of panel 5. -/
private theorem sigma_p5_lower :
    (0.00054708158948 : ℝ) ≤ sigma 3 (1233/400 : ℝ) (833/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1233/400 : ℝ)) (c := (833/400 : ℝ))
    (m := (1633/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1233/400 : ℝ) - 1) = (833/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (833/400 : ℝ)) (m := (1633/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.73356909505886070358 : ℝ) ≤ log (833/400 : ℝ) := by
    have h := (log_enclosure (y := (833/400 : ℝ)) (x := (433/1233 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (833/400 : ℝ) ≤ (0.73356909505886070359 : ℝ) := by
    have h := (log_enclosure (y := (833/400 : ℝ)) (x := (433/1233 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.02712866738825261983 : ℝ) ≤ log (411/400 : ℝ) := by
    have h := (log_enclosure (y := (411/400 : ℝ)) (x := (11/811 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (411/400 : ℝ) ≤ (0.02712866738825261984 : ℝ) := by
    have h := (log_enclosure (y := (411/400 : ℝ)) (x := (11/811 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.73356909505886070358 * 0.02712866738825261983 : ℝ) ≤
      log (833/400 : ℝ) * log (411/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 5 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[43/40, 109/100]`. -/
private theorem fine_pan_5 :
    (0.0000045858574 : ℝ) ≤ ∫ t in (43/40 : ℝ)..(109/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p5_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (411/400 : ℝ) ≤ (0.02712866738825261984 : ℝ) := by
    have h := (log_enclosure (y := (411/400 : ℝ)) (x := (11/811 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (103/100 : ℝ) ≤ (0.029558802241544403 : ℝ) := by
    have h := (log_enclosure (y := (103/100 : ℝ)) (x := (3/203 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.013857034661426211 : ℝ) ≤ log (218/215 : ℝ) := by
    have h := (log_enclosure (y := (218/215 : ℝ)) (x := (3/433 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.013857034661426211 : ℝ) ≤ log ((109/100 : ℝ) / (43/40 : ℝ)) := by
    have e : ((109/100 : ℝ) / (43/40 : ℝ)) = 218/215 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.000660482003192 : ℝ) ≤ sigma0 (433/400 : ℝ) := by
    have hS' : (0.00054708158948 : ℝ) ≤ sigma 3 (433/400 + 2) (433/400 + 1) := by
      simpa only [show (433/400 : ℝ) + 2 = 1233/400 by norm_num,
        show (433/400 : ℝ) + 1 = 833/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((433/400 : ℝ) + 2) / 3) / ((433/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0157272337659 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((433/400 : ℝ) + 2) / 3) ≤ (0.02712866738825261984 : ℝ) := by
      have e : (((433/400 : ℝ) + 2) / 3) = 411/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((433/400 : ℝ) + 2) / 3) / ((433/400 : ℝ) + 1) ≤
        (0.02712866738825261984 : ℝ) / ((433/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((433/400 : ℝ) + 2) / 3) / ((433/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.02712866738825261984 : ℝ) / ((433/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.02712866738825261984 : ℝ) / ((433/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.02712866738825261984 : ℝ) / ((433/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.02712866738825261984 : ℝ) / ((433/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0157272337659 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (43/40 : ℝ) (109/100 : ℝ),
      2 * (0.0891674227 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.64523794 : ℝ) ≤ (1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) -
        log (((109/100 : ℝ) + 2) / 3)) := by
      have e : (((109/100 : ℝ) + 2) / 3) = 103/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) -
        log (((109/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((109/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0891674227 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.64523794 : ℝ) / ((109/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0891674227 : ℝ) ≤ ((1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) -
        log (((109/100 : ℝ) + 2) / 3)) / ((109/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0891674227 : ℝ) ≤ (0.64523794 : ℝ) / ((109/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.64523794 : ℝ) / ((109/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) - log (((109/100 : ℝ) + 2) / 3)) /
            ((109/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) -
          log (((109/100 : ℝ) + 2) / 3)) / ((109/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) - log (((109/100 : ℝ) + 2) / 3)) /
            ((109/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((43/40 : ℝ) + 2) * ((43/40 : ℝ) + 1) - log (((109/100 : ℝ) + 2) / 3)) /
            ((109/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (43/40 : ℝ)) (b := (109/100 : ℝ)) (C := (0.0891674227 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (109/100 : ℝ) - (43/40 : ℝ) ≤ (433/400 : ℝ) * log ((109/100 : ℝ) / (43/40 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (43/40 : ℝ)) (b := (109/100 : ℝ)) (m := (433/400 : ℝ))
    (A := (0.000660482003192 : ℝ)) (B := (0.0157272337659 : ℝ)) (C := (0.0891674227 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1239/400 839/400`, the numerator of `sigma0` at the midpoint `439/400` of panel 6. -/
private theorem sigma_p6_lower :
    (0.00075919912933 : ℝ) ≤ sigma 3 (1239/400 : ℝ) (839/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1239/400 : ℝ)) (c := (839/400 : ℝ))
    (m := (1639/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1239/400 : ℝ) - 1) = (839/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (839/400 : ℝ)) (m := (1639/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.74074615935922419033 : ℝ) ≤ log (839/400 : ℝ) := by
    have h := (log_enclosure (y := (839/400 : ℝ)) (x := (439/1239 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (839/400 : ℝ) ≤ (0.74074615935922419034 : ℝ) := by
    have h := (log_enclosure (y := (839/400 : ℝ)) (x := (439/1239 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.03198304585305076885 : ℝ) ≤ log (413/400 : ℝ) := by
    have h := (log_enclosure (y := (413/400 : ℝ)) (x := (13/813 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (413/400 : ℝ) ≤ (0.03198304585305076886 : ℝ) := by
    have h := (log_enclosure (y := (413/400 : ℝ)) (x := (13/813 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.74074615935922419033 * 0.03198304585305076885 : ℝ) ≤
      log (839/400 : ℝ) * log (413/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 6 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[109/100, 221/200]`. -/
private theorem fine_pan_6 :
    (0.0000062727157 : ℝ) ≤ ∫ t in (109/100 : ℝ)..(221/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p6_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (413/400 : ℝ) ≤ (0.03198304585305076886 : ℝ) := by
    have h := (log_enclosure (y := (413/400 : ℝ)) (x := (13/813 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (207/200 : ℝ) ≤ (0.034401426717332397 : ℝ) := by
    have h := (log_enclosure (y := (207/200 : ℝ)) (x := (7/407 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.013667638728663806 : ℝ) ≤ log (221/218 : ℝ) := by
    have h := (log_enclosure (y := (221/218 : ℝ)) (x := (3/439 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.013667638728663806 : ℝ) ≤ log ((221/200 : ℝ) / (109/100 : ℝ)) := by
    have e : ((221/200 : ℝ) / (109/100 : ℝ)) = 221/218 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00091656778697 : ℝ) ≤ sigma0 (439/400 : ℝ) := by
    have hS' : (0.00075919912933 : ℝ) ≤ sigma 3 (439/400 + 2) (439/400 + 1) := by
      simpa only [show (439/400 : ℝ) + 2 = 1239/400 by norm_num,
        show (439/400 : ℝ) + 1 = 839/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((439/400 : ℝ) + 2) / 3) / ((439/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0184088535376 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((439/400 : ℝ) + 2) / 3) ≤ (0.03198304585305076886 : ℝ) := by
      have e : (((439/400 : ℝ) + 2) / 3) = 413/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((439/400 : ℝ) + 2) / 3) / ((439/400 : ℝ) + 1) ≤
        (0.03198304585305076886 : ℝ) / ((439/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((439/400 : ℝ) + 2) / 3) / ((439/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.03198304585305076886 : ℝ) / ((439/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.03198304585305076886 : ℝ) / ((439/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.03198304585305076886 : ℝ) / ((439/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.03198304585305076886 : ℝ) / ((439/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0184088535376 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (109/100 : ℝ) (221/200 : ℝ),
      2 * (0.0874565032 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.64197397 : ℝ) ≤ (1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) -
        log (((221/200 : ℝ) + 2) / 3)) := by
      have e : (((221/200 : ℝ) + 2) / 3) = 207/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) -
        log (((221/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((221/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0874565032 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.64197397 : ℝ) / ((221/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0874565032 : ℝ) ≤ ((1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) -
        log (((221/200 : ℝ) + 2) / 3)) / ((221/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0874565032 : ℝ) ≤ (0.64197397 : ℝ) / ((221/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.64197397 : ℝ) / ((221/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) - log (((221/200 : ℝ) + 2) / 3)) /
            ((221/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) -
          log (((221/200 : ℝ) + 2) / 3)) / ((221/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) - log (((221/200 : ℝ) + 2) / 3)) /
            ((221/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((109/100 : ℝ) + 2) * ((109/100 : ℝ) + 1) - log (((221/200 : ℝ) + 2) / 3)) /
            ((221/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (109/100 : ℝ)) (b := (221/200 : ℝ)) (C := (0.0874565032 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (221/200 : ℝ) - (109/100 : ℝ) ≤ (439/400 : ℝ) * log ((221/200 : ℝ) / (109/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (109/100 : ℝ)) (b := (221/200 : ℝ)) (m := (439/400 : ℝ))
    (A := (0.00091656778697 : ℝ)) (B := (0.0184088535376 : ℝ)) (C := (0.0874565032 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 249/80 169/80`, the numerator of `sigma0` at the midpoint `89/80` of panel 7. -/
private theorem sigma_p7_lower :
    (0.0010043136029 : ℝ) ≤ sigma 3 (249/80 : ℝ) (169/80 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (249/80 : ℝ)) (c := (169/80 : ℝ))
    (m := (329/160 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((249/80 : ℝ) - 1) = (169/80 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (169/80 : ℝ)) (m := (329/160 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.74787208024919185983 : ℝ) ≤ log (169/80 : ℝ) := by
    have h := (log_enclosure (y := (169/80 : ℝ)) (x := (89/249 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (169/80 : ℝ) ≤ (0.74787208024919185984 : ℝ) := by
    have h := (log_enclosure (y := (169/80 : ℝ)) (x := (89/249 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.0368139731227163112 : ℝ) ≤ log (83/80 : ℝ) := by
    have h := (log_enclosure (y := (83/80 : ℝ)) (x := (3/163 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (83/80 : ℝ) ≤ (0.03681397312271631121 : ℝ) := by
    have h := (log_enclosure (y := (83/80 : ℝ)) (x := (3/163 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.74787208024919185983 * 0.0368139731227163112 : ℝ) ≤
      log (169/80 : ℝ) * log (83/80 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 7 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[221/200, 28/25]`. -/
private theorem fine_pan_7 :
    (0.0000081826684 : ℝ) ≤ ∫ t in (221/200 : ℝ)..(28/25 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p7_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (83/80 : ℝ) ≤ (0.03681397312271631121 : ℝ) := by
    have h := (log_enclosure (y := (83/80 : ℝ)) (x := (3/163 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (26/25 : ℝ) ≤ (0.039220713153281297 : ℝ) := by
    have h := (log_enclosure (y := (26/25 : ℝ)) (x := (1/51 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.013483350337287035 : ℝ) ≤ log (224/221 : ℝ) := by
    have h := (log_enclosure (y := (224/221 : ℝ)) (x := (3/445 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.013483350337287035 : ℝ) ≤ log ((28/25 : ℝ) / (221/200 : ℝ)) := by
    have e : ((28/25 : ℝ) / (221/200 : ℝ)) = 224/221 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00121249018982 : ℝ) ≤ sigma0 (89/80 : ℝ) := by
    have hS' : (0.0010043136029 : ℝ) ≤ sigma 3 (89/80 + 2) (89/80 + 1) := by
      simpa only [show (89/80 : ℝ) + 2 = 249/80 by norm_num,
        show (89/80 : ℝ) + 1 = 169/80 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((89/80 : ℝ) + 2) / 3) / ((89/80 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0210389889024 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((89/80 : ℝ) + 2) / 3) ≤ (0.03681397312271631121 : ℝ) := by
      have e : (((89/80 : ℝ) + 2) / 3) = 83/80 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((89/80 : ℝ) + 2) / 3) / ((89/80 : ℝ) + 1) ≤
        (0.03681397312271631121 : ℝ) / ((89/80 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((89/80 : ℝ) + 2) / 3) / ((89/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.03681397312271631121 : ℝ) / ((89/80 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.03681397312271631121 : ℝ) / ((89/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.03681397312271631121 : ℝ) / ((89/80 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.03681397312271631121 : ℝ) / ((89/80 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0210389889024 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (221/200 : ℝ) (28/25 : ℝ),
      2 * (0.0857859934 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.63871809 : ℝ) ≤ (1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) -
        log (((28/25 : ℝ) + 2) / 3)) := by
      have e : (((28/25 : ℝ) + 2) / 3) = 26/25 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) -
        log (((28/25 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((28/25 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0857859934 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.63871809 : ℝ) / ((28/25 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0857859934 : ℝ) ≤ ((1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) -
        log (((28/25 : ℝ) + 2) / 3)) / ((28/25 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0857859934 : ℝ) ≤ (0.63871809 : ℝ) / ((28/25 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.63871809 : ℝ) / ((28/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) - log (((28/25 : ℝ) + 2) / 3)) /
            ((28/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) -
          log (((28/25 : ℝ) + 2) / 3)) / ((28/25 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) - log (((28/25 : ℝ) + 2) / 3)) /
            ((28/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((221/200 : ℝ) + 2) * ((221/200 : ℝ) + 1) - log (((28/25 : ℝ) + 2) / 3)) /
            ((28/25 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (221/200 : ℝ)) (b := (28/25 : ℝ)) (C := (0.0857859934 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (28/25 : ℝ) - (221/200 : ℝ) ≤ (89/80 : ℝ) * log ((28/25 : ℝ) / (221/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (221/200 : ℝ)) (b := (28/25 : ℝ)) (m := (89/80 : ℝ))
    (A := (0.00121249018982 : ℝ)) (B := (0.0210389889024 : ℝ)) (C := (0.0857859934 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1251/400 851/400`, the numerator of `sigma0` at the midpoint `451/400` of panel 8. -/
private theorem sigma_p8_lower :
    (0.001281792935 : ℝ) ≤ sigma 3 (1251/400 : ℝ) (851/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1251/400 : ℝ)) (c := (851/400 : ℝ))
    (m := (1651/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1251/400 : ℝ) - 1) = (851/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (851/400 : ℝ)) (m := (1651/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.7549475814653921483 : ℝ) ≤ log (851/400 : ℝ) := by
    have h := (log_enclosure (y := (851/400 : ℝ)) (x := (451/1251 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (851/400 : ℝ) ≤ (0.75494758146539214831 : ℝ) := by
    have h := (log_enclosure (y := (851/400 : ℝ)) (x := (451/1251 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.04162167469081946171 : ℝ) ≤ log (417/400 : ℝ) := by
    have h := (log_enclosure (y := (417/400 : ℝ)) (x := (17/817 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (417/400 : ℝ) ≤ (0.04162167469081946172 : ℝ) := by
    have h := (log_enclosure (y := (417/400 : ℝ)) (x := (17/817 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.7549475814653921483 * 0.04162167469081946171 : ℝ) ≤
      log (851/400 : ℝ) * log (417/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 8 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[28/25, 227/200]`. -/
private theorem fine_pan_8 :
    (0.000010301734 : ℝ) ≤ ∫ t in (28/25 : ℝ)..(227/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p8_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (417/400 : ℝ) ≤ (0.04162167469081946172 : ℝ) := by
    have h := (log_enclosure (y := (417/400 : ℝ)) (x := (17/817 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (209/200 : ℝ) ≤ (0.044016885416774327 : ℝ) := by
    have h := (log_enclosure (y := (209/200 : ℝ)) (x := (9/409 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.013303965626362822 : ℝ) ≤ log (227/224 : ℝ) := by
    have h := (log_enclosure (y := (227/224 : ℝ)) (x := (3/451 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.013303965626362822 : ℝ) ≤ log ((227/200 : ℝ) / (28/25 : ℝ)) := by
    have e : ((227/200 : ℝ) / (28/25 : ℝ)) = 227/224 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00154748611846 : ℝ) ≤ sigma0 (451/400 : ℝ) := by
    have hS' : (0.001281792935 : ℝ) ≤ sigma 3 (451/400 + 2) (451/400 + 1) := by
      simpa only [show (451/400 : ℝ) + 2 = 1251/400 by norm_num,
        show (451/400 : ℝ) + 1 = 851/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((451/400 : ℝ) + 2) / 3) / ((451/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0236188567968 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((451/400 : ℝ) + 2) / 3) ≤ (0.04162167469081946172 : ℝ) := by
      have e : (((451/400 : ℝ) + 2) / 3) = 417/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((451/400 : ℝ) + 2) / 3) / ((451/400 : ℝ) + 1) ≤
        (0.04162167469081946172 : ℝ) / ((451/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((451/400 : ℝ) + 2) / 3) / ((451/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.04162167469081946172 : ℝ) / ((451/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.04162167469081946172 : ℝ) / ((451/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.04162167469081946172 : ℝ) / ((451/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.04162167469081946172 : ℝ) / ((451/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0236188567968 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (28/25 : ℝ) (227/200 : ℝ),
      2 * (0.0841547012 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.63547029 : ℝ) ≤ (1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) -
        log (((227/200 : ℝ) + 2) / 3)) := by
      have e : (((227/200 : ℝ) + 2) / 3) = 209/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) -
        log (((227/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((227/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0841547012 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.63547029 : ℝ) / ((227/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0841547012 : ℝ) ≤ ((1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) -
        log (((227/200 : ℝ) + 2) / 3)) / ((227/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0841547012 : ℝ) ≤ (0.63547029 : ℝ) / ((227/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.63547029 : ℝ) / ((227/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) - log (((227/200 : ℝ) + 2) / 3)) /
            ((227/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) -
          log (((227/200 : ℝ) + 2) / 3)) / ((227/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) - log (((227/200 : ℝ) + 2) / 3)) /
            ((227/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((28/25 : ℝ) + 2) * ((28/25 : ℝ) + 1) - log (((227/200 : ℝ) + 2) / 3)) /
            ((227/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (28/25 : ℝ)) (b := (227/200 : ℝ)) (C := (0.0841547012 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (227/200 : ℝ) - (28/25 : ℝ) ≤ (451/400 : ℝ) * log ((227/200 : ℝ) / (28/25 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (28/25 : ℝ)) (b := (227/200 : ℝ)) (m := (451/400 : ℝ))
    (A := (0.00154748611846 : ℝ)) (B := (0.0236188567968 : ℝ)) (C := (0.0841547012 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1257/400 857/400`, the numerator of `sigma0` at the midpoint `457/400` of panel 9. -/
private theorem sigma_p9_lower :
    (0.001591019946 : ℝ) ≤ sigma 3 (1257/400 : ℝ) (857/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1257/400 : ℝ)) (c := (857/400 : ℝ))
    (m := (1657/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1257/400 : ℝ) - 1) = (857/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (857/400 : ℝ)) (m := (1657/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.76197337148979780253 : ℝ) ≤ log (857/400 : ℝ) := by
    have h := (log_enclosure (y := (857/400 : ℝ)) (x := (457/1257 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (857/400 : ℝ) ≤ (0.76197337148979780254 : ℝ) := by
    have h := (log_enclosure (y := (857/400 : ℝ)) (x := (457/1257 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 25).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.04640637281415574416 : ℝ) ≤ log (419/400 : ℝ) := by
    have h := (log_enclosure (y := (419/400 : ℝ)) (x := (19/819 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (419/400 : ℝ) ≤ (0.04640637281415574417 : ℝ) := by
    have h := (log_enclosure (y := (419/400 : ℝ)) (x := (19/819 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.76197337148979780253 * 0.04640637281415574416 : ℝ) ≤
      log (857/400 : ℝ) * log (419/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 9 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[227/200, 23/20]`. -/
private theorem fine_pan_9 :
    (0.000012616785 : ℝ) ≤ ∫ t in (227/200 : ℝ)..(23/20 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p9_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (419/400 : ℝ) ≤ (0.04640637281415574417 : ℝ) := by
    have h := (log_enclosure (y := (419/400 : ℝ)) (x := (19/819 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (21/20 : ℝ) ≤ (0.048790164169432004 : ℝ) := by
    have h := (log_enclosure (y := (21/20 : ℝ)) (x := (1/41 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.013129291441792699 : ℝ) ≤ log (230/227 : ℝ) := by
    have h := (log_enclosure (y := (230/227 : ℝ)) (x := (3/457 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.013129291441792699 : ℝ) ≤ log ((23/20 : ℝ) / (227/200 : ℝ)) := by
    have e : ((23/20 : ℝ) / (227/200 : ℝ)) = 230/227 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00192081046275 : ℝ) ≤ sigma0 (457/400 : ℝ) := by
    have hS' : (0.001591019946 : ℝ) ≤ sigma 3 (457/400 + 2) (457/400 + 1) := by
      simpa only [show (457/400 : ℝ) + 2 = 1257/400 by norm_num,
        show (457/400 : ℝ) + 1 = 857/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((457/400 : ℝ) + 2) / 3) / ((457/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0261496382538 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((457/400 : ℝ) + 2) / 3) ≤ (0.04640637281415574417 : ℝ) := by
      have e : (((457/400 : ℝ) + 2) / 3) = 419/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((457/400 : ℝ) + 2) / 3) / ((457/400 : ℝ) + 1) ≤
        (0.04640637281415574417 : ℝ) / ((457/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((457/400 : ℝ) + 2) / 3) / ((457/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.04640637281415574417 : ℝ) / ((457/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.04640637281415574417 : ℝ) / ((457/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.04640637281415574417 : ℝ) / ((457/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.04640637281415574417 : ℝ) / ((457/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0261496382538 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (227/200 : ℝ) (23/20 : ℝ),
      2 * (0.0825614772 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.63223056 : ℝ) ≤ (1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) -
        log (((23/20 : ℝ) + 2) / 3)) := by
      have e : (((23/20 : ℝ) + 2) / 3) = 21/20 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) -
        log (((23/20 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((23/20 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0825614772 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.63223056 : ℝ) / ((23/20 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0825614772 : ℝ) ≤ ((1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) -
        log (((23/20 : ℝ) + 2) / 3)) / ((23/20 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0825614772 : ℝ) ≤ (0.63223056 : ℝ) / ((23/20 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.63223056 : ℝ) / ((23/20 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) - log (((23/20 : ℝ) + 2) / 3)) /
            ((23/20 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) -
          log (((23/20 : ℝ) + 2) / 3)) / ((23/20 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) - log (((23/20 : ℝ) + 2) / 3)) /
            ((23/20 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((227/200 : ℝ) + 2) * ((227/200 : ℝ) + 1) - log (((23/20 : ℝ) + 2) / 3)) /
            ((23/20 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (227/200 : ℝ)) (b := (23/20 : ℝ)) (C := (0.0825614772 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (23/20 : ℝ) - (227/200 : ℝ) ≤ (457/400 : ℝ) * log ((23/20 : ℝ) / (227/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (227/200 : ℝ)) (b := (23/20 : ℝ)) (m := (457/400 : ℝ))
    (A := (0.00192081046275 : ℝ)) (B := (0.0261496382538 : ℝ)) (C := (0.0825614772 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1263/400 863/400`, the numerator of `sigma0` at the midpoint `463/400` of panel 10. -/
private theorem sigma_p10_lower :
    (0.0019313919134 : ℝ) ≤ sigma 3 (1263/400 : ℝ) (863/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1263/400 : ℝ)) (c := (863/400 : ℝ))
    (m := (1663/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1263/400 : ℝ) - 1) = (863/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (863/400 : ℝ)) (m := (1663/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.76895014397544595856 : ℝ) ≤ log (863/400 : ℝ) := by
    have h := (log_enclosure (y := (863/400 : ℝ)) (x := (463/1263 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (863/400 : ℝ) ≤ (0.76895014397544595857 : ℝ) := by
    have h := (log_enclosure (y := (863/400 : ℝ)) (x := (463/1263 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.05116828657439943071 : ℝ) ≤ log (421/400 : ℝ) := by
    have h := (log_enclosure (y := (421/400 : ℝ)) (x := (21/821 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (421/400 : ℝ) ≤ (0.05116828657439943072 : ℝ) := by
    have h := (log_enclosure (y := (421/400 : ℝ)) (x := (21/821 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.76895014397544595856 * 0.05116828657439943071 : ℝ) ≤
      log (863/400 : ℝ) * log (421/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 10 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[23/20, 233/200]`. -/
private theorem fine_pan_10 :
    (0.000015115485 : ℝ) ≤ ∫ t in (23/20 : ℝ)..(233/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p10_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (421/400 : ℝ) ≤ (0.05116828657439943072 : ℝ) := by
    have h := (log_enclosure (y := (421/400 : ℝ)) (x := (21/821 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (211/200 : ℝ) ≤ (0.053540766928029819 : ℝ) := by
    have h := (log_enclosure (y := (211/200 : ℝ)) (x := (11/411 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 6).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.01295914464250519 : ℝ) ≤ log (233/230 : ℝ) := by
    have h := (log_enclosure (y := (233/230 : ℝ)) (x := (3/463 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.01295914464250519 : ℝ) ≤ log ((233/200 : ℝ) / (23/20 : ℝ)) := by
    have e : ((233/200 : ℝ) / (23/20 : ℝ)) = 233/230 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00233173556639 : ℝ) ≤ sigma0 (463/400 : ℝ) := by
    have hS' : (0.0019313919134 : ℝ) ≤ sigma 3 (463/400 + 2) (463/400 + 1) := by
      simpa only [show (463/400 : ℝ) + 2 = 1263/400 by norm_num,
        show (463/400 : ℝ) + 1 = 863/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((463/400 : ℝ) + 2) / 3) / ((463/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0286324796851 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((463/400 : ℝ) + 2) / 3) ≤ (0.05116828657439943072 : ℝ) := by
      have e : (((463/400 : ℝ) + 2) / 3) = 421/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((463/400 : ℝ) + 2) / 3) / ((463/400 : ℝ) + 1) ≤
        (0.05116828657439943072 : ℝ) / ((463/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((463/400 : ℝ) + 2) / 3) / ((463/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.05116828657439943072 : ℝ) / ((463/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.05116828657439943072 : ℝ) / ((463/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.05116828657439943072 : ℝ) / ((463/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.05116828657439943072 : ℝ) / ((463/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0286324796851 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (23/20 : ℝ) (233/200 : ℝ),
      2 * (0.0810052155 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.62899891 : ℝ) ≤ (1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) -
        log (((233/200 : ℝ) + 2) / 3)) := by
      have e : (((233/200 : ℝ) + 2) / 3) = 211/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) -
        log (((233/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((233/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0810052155 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.62899891 : ℝ) / ((233/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0810052155 : ℝ) ≤ ((1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) -
        log (((233/200 : ℝ) + 2) / 3)) / ((233/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0810052155 : ℝ) ≤ (0.62899891 : ℝ) / ((233/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.62899891 : ℝ) / ((233/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) - log (((233/200 : ℝ) + 2) / 3)) /
            ((233/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) -
          log (((233/200 : ℝ) + 2) / 3)) / ((233/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) - log (((233/200 : ℝ) + 2) / 3)) /
            ((233/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((23/20 : ℝ) + 2) * ((23/20 : ℝ) + 1) - log (((233/200 : ℝ) + 2) / 3)) /
            ((233/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (23/20 : ℝ)) (b := (233/200 : ℝ)) (C := (0.0810052155 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (233/200 : ℝ) - (23/20 : ℝ) ≤ (463/400 : ℝ) * log ((233/200 : ℝ) / (23/20 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (23/20 : ℝ)) (b := (233/200 : ℝ)) (m := (463/400 : ℝ))
    (A := (0.00233173556639 : ℝ)) (B := (0.0286324796851 : ℝ)) (C := (0.0810052155 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1269/400 869/400`, the numerator of `sigma0` at the midpoint `469/400` of panel 11. -/
private theorem sigma_p11_lower :
    (0.0023023201503 : ℝ) ≤ sigma 3 (1269/400 : ℝ) (869/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1269/400 : ℝ)) (c := (869/400 : ℝ))
    (m := (1669/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1269/400 : ℝ) - 1) = (869/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (869/400 : ℝ)) (m := (1669/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.77587857815741005136 : ℝ) ≤ log (869/400 : ℝ) := by
    have h := (log_enclosure (y := (869/400 : ℝ)) (x := (469/1269 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (869/400 : ℝ) ≤ (0.77587857815741005137 : ℝ) := by
    have h := (log_enclosure (y := (869/400 : ℝ)) (x := (469/1269 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.05590763193829598274 : ℝ) ≤ log (423/400 : ℝ) := by
    have h := (log_enclosure (y := (423/400 : ℝ)) (x := (23/823 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (423/400 : ℝ) ≤ (0.05590763193829598275 : ℝ) := by
    have h := (log_enclosure (y := (423/400 : ℝ)) (x := (23/823 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.77587857815741005136 * 0.05590763193829598274 : ℝ) ≤
      log (869/400 : ℝ) * log (423/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 11 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[233/200, 59/50]`. -/
private theorem fine_pan_11 :
    (0.000017786239 : ℝ) ≤ ∫ t in (233/200 : ℝ)..(59/50 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p11_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (423/400 : ℝ) ≤ (0.05590763193829598275 : ℝ) := by
    have h := (log_enclosure (y := (423/400 : ℝ)) (x := (23/823 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (53/50 : ℝ) ≤ (0.058268908123975776 : ℝ) := by
    have h := (log_enclosure (y := (53/50 : ℝ)) (x := (3/103 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.012793351459909504 : ℝ) ≤ log (236/233 : ℝ) := by
    have h := (log_enclosure (y := (236/233 : ℝ)) (x := (3/469 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.012793351459909504 : ℝ) ≤ log ((59/50 : ℝ) / (233/200 : ℝ)) := by
    have e : ((59/50 : ℝ) / (233/200 : ℝ)) = 236/233 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00277955071803 : ℝ) ≤ sigma0 (469/400 : ℝ) := by
    have hS' : (0.0023023201503 : ℝ) ≤ sigma 3 (469/400 + 2) (469/400 + 1) := by
      simpa only [show (469/400 : ℝ) + 2 = 1269/400 by norm_num,
        show (469/400 : ℝ) + 1 = 869/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((469/400 : ℝ) + 2) / 3) / ((469/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0310684941096 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((469/400 : ℝ) + 2) / 3) ≤ (0.05590763193829598275 : ℝ) := by
      have e : (((469/400 : ℝ) + 2) / 3) = 423/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((469/400 : ℝ) + 2) / 3) / ((469/400 : ℝ) + 1) ≤
        (0.05590763193829598275 : ℝ) / ((469/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((469/400 : ℝ) + 2) / 3) / ((469/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.05590763193829598275 : ℝ) / ((469/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.05590763193829598275 : ℝ) / ((469/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.05590763193829598275 : ℝ) / ((469/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.05590763193829598275 : ℝ) / ((469/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0310684941096 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (233/200 : ℝ) (59/50 : ℝ),
      2 * (0.0794848454 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.62577532 : ℝ) ≤ (1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) -
        log (((59/50 : ℝ) + 2) / 3)) := by
      have e : (((59/50 : ℝ) + 2) / 3) = 53/50 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) -
        log (((59/50 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((59/50 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0794848454 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.62577532 : ℝ) / ((59/50 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0794848454 : ℝ) ≤ ((1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) -
        log (((59/50 : ℝ) + 2) / 3)) / ((59/50 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0794848454 : ℝ) ≤ (0.62577532 : ℝ) / ((59/50 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.62577532 : ℝ) / ((59/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) - log (((59/50 : ℝ) + 2) / 3)) /
            ((59/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) -
          log (((59/50 : ℝ) + 2) / 3)) / ((59/50 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) - log (((59/50 : ℝ) + 2) / 3)) /
            ((59/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((233/200 : ℝ) + 2) * ((233/200 : ℝ) + 1) - log (((59/50 : ℝ) + 2) / 3)) /
            ((59/50 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (233/200 : ℝ)) (b := (59/50 : ℝ)) (C := (0.0794848454 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (59/50 : ℝ) - (233/200 : ℝ) ≤ (469/400 : ℝ) * log ((59/50 : ℝ) / (233/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (233/200 : ℝ)) (b := (59/50 : ℝ)) (m := (469/400 : ℝ))
    (A := (0.00277955071803 : ℝ)) (B := (0.0310684941096 : ℝ)) (C := (0.0794848454 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 51/16 35/16`, the numerator of `sigma0` at the midpoint `19/16` of panel 12. -/
private theorem sigma_p12_lower :
    (0.0027032295967 : ℝ) ≤ sigma 3 (51/16 : ℝ) (35/16 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (51/16 : ℝ)) (c := (35/16 : ℝ))
    (m := (67/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((51/16 : ℝ) - 1) = (35/16 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (35/16 : ℝ)) (m := (67/32 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.78275933924963244203 : ℝ) ≤ log (35/16 : ℝ) := by
    have h := (log_enclosure (y := (35/16 : ℝ)) (x := (19/51 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (35/16 : ℝ) ≤ (0.78275933924963244204 : ℝ) := by
    have h := (log_enclosure (y := (35/16 : ℝ)) (x := (19/51 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.06062462181643484258 : ℝ) ≤ log (17/16 : ℝ) := by
    have h := (log_enclosure (y := (17/16 : ℝ)) (x := (1/33 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (17/16 : ℝ) ≤ (0.06062462181643484259 : ℝ) := by
    have h := (log_enclosure (y := (17/16 : ℝ)) (x := (1/33 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.78275933924963244203 * 0.06062462181643484258 : ℝ) ≤
      log (35/16 : ℝ) * log (17/16 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 12 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[59/50, 239/200]`. -/
private theorem fine_pan_12 :
    (0.000020618142 : ℝ) ≤ ∫ t in (59/50 : ℝ)..(239/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p12_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (17/16 : ℝ) ≤ (0.06062462181643484259 : ℝ) := by
    have h := (log_enclosure (y := (17/16 : ℝ)) (x := (1/33 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (213/200 : ℝ) ≤ (0.062974799161388436 : ℝ) := by
    have h := (log_enclosure (y := (213/200 : ℝ)) (x := (13/413 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.012631746905900597 : ℝ) ≤ log (239/236 : ℝ) := by
    have h := (log_enclosure (y := (239/236 : ℝ)) (x := (3/475 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.012631746905900597 : ℝ) ≤ log ((239/200 : ℝ) / (59/50 : ℝ)) := by
    have e : ((239/200 : ℝ) / (59/50 : ℝ)) = 239/236 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0032635616578 : ℝ) ≤ sigma0 (19/16 : ℝ) := by
    have hS' : (0.0027032295967 : ℝ) ≤ sigma 3 (19/16 + 2) (19/16 + 1) := by
      simpa only [show (19/16 : ℝ) + 2 = 51/16 by norm_num,
        show (19/16 : ℝ) + 1 = 35/16 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((19/16 : ℝ) + 2) / 3) / ((19/16 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0334587623313 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((19/16 : ℝ) + 2) / 3) ≤ (0.06062462181643484259 : ℝ) := by
      have e : (((19/16 : ℝ) + 2) / 3) = 17/16 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((19/16 : ℝ) + 2) / 3) / ((19/16 : ℝ) + 1) ≤
        (0.06062462181643484259 : ℝ) / ((19/16 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((19/16 : ℝ) + 2) / 3) / ((19/16 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.06062462181643484259 : ℝ) / ((19/16 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.06062462181643484259 : ℝ) / ((19/16 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.06062462181643484259 : ℝ) / ((19/16 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.06062462181643484259 : ℝ) / ((19/16 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0334587623313 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (59/50 : ℝ) (239/200 : ℝ),
      2 * (0.0779993364 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.62255979 : ℝ) ≤ (1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) -
        log (((239/200 : ℝ) + 2) / 3)) := by
      have e : (((239/200 : ℝ) + 2) / 3) = 213/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) -
        log (((239/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((239/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0779993364 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.62255979 : ℝ) / ((239/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0779993364 : ℝ) ≤ ((1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) -
        log (((239/200 : ℝ) + 2) / 3)) / ((239/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0779993364 : ℝ) ≤ (0.62255979 : ℝ) / ((239/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.62255979 : ℝ) / ((239/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) - log (((239/200 : ℝ) + 2) / 3)) /
            ((239/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) -
          log (((239/200 : ℝ) + 2) / 3)) / ((239/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) - log (((239/200 : ℝ) + 2) / 3)) /
            ((239/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((59/50 : ℝ) + 2) * ((59/50 : ℝ) + 1) - log (((239/200 : ℝ) + 2) / 3)) /
            ((239/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (59/50 : ℝ)) (b := (239/200 : ℝ)) (C := (0.0779993364 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (239/200 : ℝ) - (59/50 : ℝ) ≤ (19/16 : ℝ) * log ((239/200 : ℝ) / (59/50 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (59/50 : ℝ)) (b := (239/200 : ℝ)) (m := (19/16 : ℝ))
    (A := (0.0032635616578 : ℝ)) (B := (0.0334587623313 : ℝ)) (C := (0.0779993364 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1281/400 881/400`, the numerator of `sigma0` at the midpoint `481/400` of panel 13. -/
private theorem sigma_p13_lower :
    (0.0031335584273 : ℝ) ≤ sigma 3 (1281/400 : ℝ) (881/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1281/400 : ℝ)) (c := (881/400 : ℝ))
    (m := (1681/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1281/400 : ℝ) - 1) = (881/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (881/400 : ℝ)) (m := (1681/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.78959307882819752149 : ℝ) ≤ log (881/400 : ℝ) := by
    have h := (log_enclosure (y := (881/400 : ℝ)) (x := (481/1281 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (881/400 : ℝ) ≤ (0.7895930788281975215 : ℝ) := by
    have h := (log_enclosure (y := (881/400 : ℝ)) (x := (481/1281 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.06531946612064256698 : ℝ) ≤ log (427/400 : ℝ) := by
    have h := (log_enclosure (y := (427/400 : ℝ)) (x := (27/827 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (427/400 : ℝ) ≤ (0.06531946612064256699 : ℝ) := by
    have h := (log_enclosure (y := (427/400 : ℝ)) (x := (27/827 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.78959307882819752149 * 0.06531946612064256698 : ℝ) ≤
      log (881/400 : ℝ) * log (427/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 13 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[239/200, 121/100]`. -/
private theorem fine_pan_13 :
    (0.000023600932 : ℝ) ≤ ∫ t in (239/200 : ℝ)..(121/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p13_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (427/400 : ℝ) ≤ (0.06531946612064256699 : ℝ) := by
    have h := (log_enclosure (y := (427/400 : ℝ)) (x := (27/827 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (107/100 : ℝ) ≤ (0.067658648473814806 : ℝ) := by
    have h := (log_enclosure (y := (107/100 : ℝ)) (x := (7/207 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.01247417422517573 : ℝ) ≤ log (242/239 : ℝ) := by
    have h := (log_enclosure (y := (242/239 : ℝ)) (x := (3/481 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.01247417422517573 : ℝ) ≤ log ((121/100 : ℝ) / (239/200 : ℝ)) := by
    have e : ((121/100 : ℝ) / (239/200 : ℝ)) = 242/239 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00378309010389 : ℝ) ≤ sigma0 (481/400 : ℝ) := by
    have hS' : (0.0031335584273 : ℝ) ≤ sigma 3 (481/400 + 2) (481/400 + 1) := by
      simpa only [show (481/400 : ℝ) + 2 = 1281/400 by norm_num,
        show (481/400 : ℝ) + 1 = 881/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((481/400 : ℝ) + 2) / 3) / ((481/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0358043340674 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((481/400 : ℝ) + 2) / 3) ≤ (0.06531946612064256699 : ℝ) := by
      have e : (((481/400 : ℝ) + 2) / 3) = 427/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((481/400 : ℝ) + 2) / 3) / ((481/400 : ℝ) + 1) ≤
        (0.06531946612064256699 : ℝ) / ((481/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((481/400 : ℝ) + 2) / 3) / ((481/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.06531946612064256699 : ℝ) / ((481/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.06531946612064256699 : ℝ) / ((481/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.06531946612064256699 : ℝ) / ((481/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.06531946612064256699 : ℝ) / ((481/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0358043340674 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (239/200 : ℝ) (121/100 : ℝ),
      2 * (0.0765476914 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.6193523 : ℝ) ≤ (1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) -
        log (((121/100 : ℝ) + 2) / 3)) := by
      have e : (((121/100 : ℝ) + 2) / 3) = 107/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) -
        log (((121/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((121/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0765476914 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.6193523 : ℝ) / ((121/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0765476914 : ℝ) ≤ ((1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) -
        log (((121/100 : ℝ) + 2) / 3)) / ((121/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0765476914 : ℝ) ≤ (0.6193523 : ℝ) / ((121/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.6193523 : ℝ) / ((121/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) - log (((121/100 : ℝ) + 2) / 3)) /
            ((121/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) -
          log (((121/100 : ℝ) + 2) / 3)) / ((121/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) - log (((121/100 : ℝ) + 2) / 3)) /
            ((121/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((239/200 : ℝ) + 2) * ((239/200 : ℝ) + 1) - log (((121/100 : ℝ) + 2) / 3)) /
            ((121/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (239/200 : ℝ)) (b := (121/100 : ℝ)) (C := (0.0765476914 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (121/100 : ℝ) - (239/200 : ℝ) ≤ (481/400 : ℝ) * log ((121/100 : ℝ) / (239/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (239/200 : ℝ)) (b := (121/100 : ℝ)) (m := (481/400 : ℝ))
    (A := (0.00378309010389 : ℝ)) (B := (0.0358043340674 : ℝ)) (C := (0.0765476914 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1287/400 887/400`, the numerator of `sigma0` at the midpoint `487/400` of panel 14. -/
private theorem sigma_p14_lower :
    (0.0035927576715 : ℝ) ≤ sigma 3 (1287/400 : ℝ) (887/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1287/400 : ℝ)) (c := (887/400 : ℝ))
    (m := (1687/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1287/400 : ℝ) - 1) = (887/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (887/400 : ℝ)) (m := (1687/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.79638043520159750353 : ℝ) ≤ log (887/400 : ℝ) := by
    have h := (log_enclosure (y := (887/400 : ℝ)) (x := (487/1287 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (887/400 : ℝ) ≤ (0.79638043520159750354 : ℝ) := by
    have h := (log_enclosure (y := (887/400 : ℝ)) (x := (487/1287 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 26).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.06999237182003498464 : ℝ) ≤ log (429/400 : ℝ) := by
    have h := (log_enclosure (y := (429/400 : ℝ)) (x := (29/829 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (429/400 : ℝ) ≤ (0.06999237182003498465 : ℝ) := by
    have h := (log_enclosure (y := (429/400 : ℝ)) (x := (29/829 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.79638043520159750353 * 0.06999237182003498464 : ℝ) ≤
      log (887/400 : ℝ) * log (429/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 14 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[121/100, 49/40]`. -/
private theorem fine_pan_14 :
    (0.000026724948 : ℝ) ≤ ∫ t in (121/100 : ℝ)..(49/40 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p14_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (429/400 : ℝ) ≤ (0.06999237182003498465 : ℝ) := by
    have h := (log_enclosure (y := (429/400 : ℝ)) (x := (29/829 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (43/40 : ℝ) ≤ (0.072320661579626121 : ℝ) := by
    have h := (log_enclosure (y := (43/40 : ℝ)) (x := (3/83 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.012320484388040587 : ℝ) ≤ log (245/242 : ℝ) := by
    have h := (log_enclosure (y := (245/242 : ℝ)) (x := (3/487 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.012320484388040587 : ℝ) ≤ log ((49/40 : ℝ) / (121/100 : ℝ)) := by
    have e : ((49/40 : ℝ) / (121/100 : ℝ)) = 245/242 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00433747329372 : ℝ) ≤ sigma0 (487/400 : ℝ) := by
    have hS' : (0.0035927576715 : ℝ) ≤ sigma 3 (487/400 + 2) (487/400 + 1) := by
      simpa only [show (487/400 : ℝ) + 2 = 1287/400 by norm_num,
        show (487/400 : ℝ) + 1 = 887/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((487/400 : ℝ) + 2) / 3) / ((487/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0381062290302 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((487/400 : ℝ) + 2) / 3) ≤ (0.06999237182003498465 : ℝ) := by
      have e : (((487/400 : ℝ) + 2) / 3) = 429/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((487/400 : ℝ) + 2) / 3) / ((487/400 : ℝ) + 1) ≤
        (0.06999237182003498465 : ℝ) / ((487/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((487/400 : ℝ) + 2) / 3) / ((487/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.06999237182003498465 : ℝ) / ((487/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.06999237182003498465 : ℝ) / ((487/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.06999237182003498465 : ℝ) / ((487/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.06999237182003498465 : ℝ) / ((487/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0381062290302 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (121/100 : ℝ) (49/40 : ℝ),
      2 * (0.0751289503 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.61615285 : ℝ) ≤ (1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) -
        log (((49/40 : ℝ) + 2) / 3)) := by
      have e : (((49/40 : ℝ) + 2) / 3) = 43/40 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) -
        log (((49/40 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((49/40 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0751289503 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.61615285 : ℝ) / ((49/40 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0751289503 : ℝ) ≤ ((1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) -
        log (((49/40 : ℝ) + 2) / 3)) / ((49/40 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0751289503 : ℝ) ≤ (0.61615285 : ℝ) / ((49/40 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.61615285 : ℝ) / ((49/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) - log (((49/40 : ℝ) + 2) / 3)) /
            ((49/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) -
          log (((49/40 : ℝ) + 2) / 3)) / ((49/40 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) - log (((49/40 : ℝ) + 2) / 3)) /
            ((49/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((121/100 : ℝ) + 2) * ((121/100 : ℝ) + 1) - log (((49/40 : ℝ) + 2) / 3)) /
            ((49/40 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (121/100 : ℝ)) (b := (49/40 : ℝ)) (C := (0.0751289503 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (49/40 : ℝ) - (121/100 : ℝ) ≤ (487/400 : ℝ) * log ((49/40 : ℝ) / (121/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (121/100 : ℝ)) (b := (49/40 : ℝ)) (m := (487/400 : ℝ))
    (A := (0.00433747329372 : ℝ)) (B := (0.0381062290302 : ℝ)) (C := (0.0751289503 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1293/400 893/400`, the numerator of `sigma0` at the midpoint `493/400` of panel 15. -/
private theorem sigma_p15_lower :
    (0.0040802908471 : ℝ) ≤ sigma 3 (1293/400 : ℝ) (893/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1293/400 : ℝ)) (c := (893/400 : ℝ))
    (m := (1693/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1293/400 : ℝ) - 1) = (893/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (893/400 : ℝ)) (m := (1693/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.80312203376851705995 : ℝ) ≤ log (893/400 : ℝ) := by
    have h := (log_enclosure (y := (893/400 : ℝ)) (x := (493/1293 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (893/400 : ℝ) ≤ (0.80312203376851705996 : ℝ) := by
    have h := (log_enclosure (y := (893/400 : ℝ)) (x := (493/1293 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.07464354299576580087 : ℝ) ≤ log (431/400 : ℝ) := by
    have h := (log_enclosure (y := (431/400 : ℝ)) (x := (31/831 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (431/400 : ℝ) ≤ (0.07464354299576580088 : ℝ) := by
    have h := (log_enclosure (y := (431/400 : ℝ)) (x := (31/831 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.80312203376851705995 * 0.07464354299576580087 : ℝ) ≤
      log (893/400 : ℝ) * log (431/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 15 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[49/40, 31/25]`. -/
private theorem fine_pan_15 :
    (0.000029981093 : ℝ) ≤ ∫ t in (49/40 : ℝ)..(31/25 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p15_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (431/400 : ℝ) ≤ (0.07464354299576580088 : ℝ) := by
    have h := (log_enclosure (y := (431/400 : ℝ)) (x := (31/831 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (27/25 : ℝ) ≤ (0.076961041136128325 : ℝ) := by
    have h := (log_enclosure (y := (27/25 : ℝ)) (x := (1/26 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.012170535620255189 : ℝ) ≤ log (248/245 : ℝ) := by
    have h := (log_enclosure (y := (248/245 : ℝ)) (x := (3/493 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.012170535620255189 : ℝ) ≤ log ((31/25 : ℝ) / (49/40 : ℝ)) := by
    have e : ((31/25 : ℝ) / (49/40 : ℝ)) = 248/245 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00492606354174 : ℝ) ≤ sigma0 (493/400 : ℝ) := by
    have hS' : (0.0040802908471 : ℝ) ≤ sigma 3 (493/400 + 2) (493/400 + 1) := by
      simpa only [show (493/400 : ℝ) + 2 = 1293/400 by norm_num,
        show (493/400 : ℝ) + 1 = 893/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((493/400 : ℝ) + 2) / 3) / ((493/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0403654379647 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((493/400 : ℝ) + 2) / 3) ≤ (0.07464354299576580088 : ℝ) := by
      have e : (((493/400 : ℝ) + 2) / 3) = 431/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((493/400 : ℝ) + 2) / 3) / ((493/400 : ℝ) + 1) ≤
        (0.07464354299576580088 : ℝ) / ((493/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((493/400 : ℝ) + 2) / 3) / ((493/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.07464354299576580088 : ℝ) / ((493/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.07464354299576580088 : ℝ) / ((493/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.07464354299576580088 : ℝ) / ((493/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.07464354299576580088 : ℝ) / ((493/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0403654379647 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (49/40 : ℝ) (31/25 : ℝ),
      2 * (0.0737421849 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.61296143 : ℝ) ≤ (1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) -
        log (((31/25 : ℝ) + 2) / 3)) := by
      have e : (((31/25 : ℝ) + 2) / 3) = 27/25 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) -
        log (((31/25 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((31/25 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0737421849 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.61296143 : ℝ) / ((31/25 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0737421849 : ℝ) ≤ ((1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) -
        log (((31/25 : ℝ) + 2) / 3)) / ((31/25 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0737421849 : ℝ) ≤ (0.61296143 : ℝ) / ((31/25 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.61296143 : ℝ) / ((31/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) - log (((31/25 : ℝ) + 2) / 3)) /
            ((31/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) -
          log (((31/25 : ℝ) + 2) / 3)) / ((31/25 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) - log (((31/25 : ℝ) + 2) / 3)) /
            ((31/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((49/40 : ℝ) + 2) * ((49/40 : ℝ) + 1) - log (((31/25 : ℝ) + 2) / 3)) /
            ((31/25 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (49/40 : ℝ)) (b := (31/25 : ℝ)) (C := (0.0737421849 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (31/25 : ℝ) - (49/40 : ℝ) ≤ (493/400 : ℝ) * log ((31/25 : ℝ) / (49/40 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (49/40 : ℝ)) (b := (31/25 : ℝ)) (m := (493/400 : ℝ))
    (A := (0.00492606354174 : ℝ)) (B := (0.0403654379647 : ℝ)) (C := (0.0737421849 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1299/400 899/400`, the numerator of `sigma0` at the midpoint `499/400` of panel 16. -/
private theorem sigma_p16_lower :
    (0.0045956336068 : ℝ) ≤ sigma 3 (1299/400 : ℝ) (899/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1299/400 : ℝ)) (c := (899/400 : ℝ))
    (m := (1699/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1299/400 : ℝ) - 1) = (899/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (899/400 : ℝ)) (m := (1699/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.80981848736363828624 : ℝ) ≤ log (899/400 : ℝ) := by
    have h := (log_enclosure (y := (899/400 : ℝ)) (x := (499/1299 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (899/400 : ℝ) ≤ (0.80981848736363828625 : ℝ) := by
    have h := (log_enclosure (y := (899/400 : ℝ)) (x := (499/1299 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.07927318089450785984 : ℝ) ≤ log (433/400 : ℝ) := by
    have h := (log_enclosure (y := (433/400 : ℝ)) (x := (33/833 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (433/400 : ℝ) ≤ (0.07927318089450785985 : ℝ) := by
    have h := (log_enclosure (y := (433/400 : ℝ)) (x := (33/833 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.80981848736363828624 * 0.07927318089450785984 : ℝ) ≤
      log (899/400 : ℝ) * log (433/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 16 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[31/25, 251/200]`. -/
private theorem fine_pan_16 :
    (0.000033360792 : ℝ) ≤ ∫ t in (31/25 : ℝ)..(251/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p16_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (433/400 : ℝ) ≤ (0.07927318089450785985 : ℝ) := by
    have h := (log_enclosure (y := (433/400 : ℝ)) (x := (33/833 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (217/200 : ℝ) ≤ (0.081579986992422874 : ℝ) := by
    have h := (log_enclosure (y := (217/200 : ℝ)) (x := (17/417 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.012024192966801712 : ℝ) ≤ log (251/248 : ℝ) := by
    have h := (log_enclosure (y := (251/248 : ℝ)) (x := (3/499 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.012024192966801712 : ℝ) ≤ log ((251/200 : ℝ) / (31/25 : ℝ)) := by
    have e : ((251/200 : ℝ) / (31/25 : ℝ)) = 251/248 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00554822781267 : ℝ) ≤ sigma0 (499/400 : ℝ) := by
    have hS' : (0.0045956336068 : ℝ) ≤ sigma 3 (499/400 + 2) (499/400 + 1) := by
      simpa only [show (499/400 : ℝ) + 2 = 1299/400 by norm_num,
        show (499/400 : ℝ) + 1 = 899/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((499/400 : ℝ) + 2) / 3) / ((499/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0425829236442 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((499/400 : ℝ) + 2) / 3) ≤ (0.07927318089450785985 : ℝ) := by
      have e : (((499/400 : ℝ) + 2) / 3) = 433/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((499/400 : ℝ) + 2) / 3) / ((499/400 : ℝ) + 1) ≤
        (0.07927318089450785985 : ℝ) / ((499/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((499/400 : ℝ) + 2) / 3) / ((499/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.07927318089450785985 : ℝ) / ((499/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.07927318089450785985 : ℝ) / ((499/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.07927318089450785985 : ℝ) / ((499/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.07927318089450785985 : ℝ) / ((499/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0425829236442 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (31/25 : ℝ) (251/200 : ℝ),
      2 * (0.0723864987 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.60977803 : ℝ) ≤ (1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) -
        log (((251/200 : ℝ) + 2) / 3)) := by
      have e : (((251/200 : ℝ) + 2) / 3) = 217/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) -
        log (((251/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((251/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0723864987 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.60977803 : ℝ) / ((251/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0723864987 : ℝ) ≤ ((1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) -
        log (((251/200 : ℝ) + 2) / 3)) / ((251/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0723864987 : ℝ) ≤ (0.60977803 : ℝ) / ((251/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.60977803 : ℝ) / ((251/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) - log (((251/200 : ℝ) + 2) / 3)) /
            ((251/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) -
          log (((251/200 : ℝ) + 2) / 3)) / ((251/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) - log (((251/200 : ℝ) + 2) / 3)) /
            ((251/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((31/25 : ℝ) + 2) * ((31/25 : ℝ) + 1) - log (((251/200 : ℝ) + 2) / 3)) /
            ((251/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (31/25 : ℝ)) (b := (251/200 : ℝ)) (C := (0.0723864987 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (251/200 : ℝ) - (31/25 : ℝ) ≤ (499/400 : ℝ) * log ((251/200 : ℝ) / (31/25 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (31/25 : ℝ)) (b := (251/200 : ℝ)) (m := (499/400 : ℝ))
    (A := (0.00554822781267 : ℝ)) (B := (0.0425829236442 : ℝ)) (C := (0.0723864987 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 261/80 181/80`, the numerator of `sigma0` at the midpoint `101/80` of panel 17. -/
private theorem sigma_p17_lower :
    (0.0051382733966 : ℝ) ≤ sigma 3 (261/80 : ℝ) (181/80 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (261/80 : ℝ)) (c := (181/80 : ℝ))
    (m := (341/160 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((261/80 : ℝ) - 1) = (181/80 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (181/80 : ℝ)) (m := (341/160 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.81647039659194413456 : ℝ) ≤ log (181/80 : ℝ) := by
    have h := (log_enclosure (y := (181/80 : ℝ)) (x := (101/261 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (181/80 : ℝ) ≤ (0.81647039659194413457 : ℝ) := by
    have h := (log_enclosure (y := (181/80 : ℝ)) (x := (101/261 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.0838814839807021063 : ℝ) ≤ log (87/80 : ℝ) := by
    have h := (log_enclosure (y := (87/80 : ℝ)) (x := (7/167 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (87/80 : ℝ) ≤ (0.08388148398070210631 : ℝ) := by
    have h := (log_enclosure (y := (87/80 : ℝ)) (x := (7/167 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.81647039659194413456 * 0.0838814839807021063 : ℝ) ≤
      log (181/80 : ℝ) * log (87/80 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 17 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[251/200, 127/100]`. -/
private theorem fine_pan_17 :
    (0.000036855967 : ℝ) ≤ ∫ t in (251/200 : ℝ)..(127/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p17_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (87/80 : ℝ) ≤ (0.08388148398070210631 : ℝ) := by
    have h := (log_enclosure (y := (87/80 : ℝ)) (x := (7/167 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (109/100 : ℝ) ≤ (0.086177696241052333 : ℝ) := by
    have h := (log_enclosure (y := (109/100 : ℝ)) (x := (9/209 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 7).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011881327886752696 : ℝ) ≤ log (254/251 : ℝ) := by
    have h := (log_enclosure (y := (254/251 : ℝ)) (x := (3/505 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011881327886752696 : ℝ) ≤ log ((127/100 : ℝ) / (251/200 : ℝ)) := by
    have e : ((127/100 : ℝ) / (251/200 : ℝ)) = 254/251 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00620334730905 : ℝ) ≤ sigma0 (101/80 : ℝ) := by
    have hS' : (0.0051382733966 : ℝ) ≤ sigma 3 (101/80 + 2) (101/80 + 1) := by
      simpa only [show (101/80 : ℝ) + 2 = 261/80 by norm_num,
        show (101/80 : ℝ) + 1 = 181/80 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((101/80 : ℝ) + 2) / 3) / ((101/80 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0447596218252 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((101/80 : ℝ) + 2) / 3) ≤ (0.08388148398070210631 : ℝ) := by
      have e : (((101/80 : ℝ) + 2) / 3) = 87/80 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((101/80 : ℝ) + 2) / 3) / ((101/80 : ℝ) + 1) ≤
        (0.08388148398070210631 : ℝ) / ((101/80 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((101/80 : ℝ) + 2) / 3) / ((101/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.08388148398070210631 : ℝ) / ((101/80 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.08388148398070210631 : ℝ) / ((101/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.08388148398070210631 : ℝ) / ((101/80 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.08388148398070210631 : ℝ) / ((101/80 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0447596218252 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (251/200 : ℝ) (127/100 : ℝ),
      2 * (0.0710610257 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.60660264 : ℝ) ≤ (1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) -
        log (((127/100 : ℝ) + 2) / 3)) := by
      have e : (((127/100 : ℝ) + 2) / 3) = 109/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) -
        log (((127/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((127/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0710610257 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.60660264 : ℝ) / ((127/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0710610257 : ℝ) ≤ ((1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) -
        log (((127/100 : ℝ) + 2) / 3)) / ((127/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0710610257 : ℝ) ≤ (0.60660264 : ℝ) / ((127/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.60660264 : ℝ) / ((127/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) - log (((127/100 : ℝ) + 2) / 3)) /
            ((127/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) -
          log (((127/100 : ℝ) + 2) / 3)) / ((127/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) - log (((127/100 : ℝ) + 2) / 3)) /
            ((127/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((251/200 : ℝ) + 2) * ((251/200 : ℝ) + 1) - log (((127/100 : ℝ) + 2) / 3)) /
            ((127/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (251/200 : ℝ)) (b := (127/100 : ℝ)) (C := (0.0710610257 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (127/100 : ℝ) - (251/200 : ℝ) ≤ (101/80 : ℝ) * log ((127/100 : ℝ) / (251/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (251/200 : ℝ)) (b := (127/100 : ℝ)) (m := (101/80 : ℝ))
    (A := (0.00620334730905 : ℝ)) (B := (0.0447596218252 : ℝ)) (C := (0.0710610257 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1311/400 911/400`, the numerator of `sigma0` at the midpoint `511/400` of panel 18. -/
private theorem sigma_p18_lower :
    (0.0057077091259 : ℝ) ≤ sigma 3 (1311/400 : ℝ) (911/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1311/400 : ℝ)) (c := (911/400 : ℝ))
    (m := (1711/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1311/400 : ℝ) - 1) = (911/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (911/400 : ℝ)) (m := (1711/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.82307835015197633407 : ℝ) ≤ log (911/400 : ℝ) := by
    have h := (log_enclosure (y := (911/400 : ℝ)) (x := (511/1311 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (911/400 : ℝ) ≤ (0.82307835015197633408 : ℝ) := by
    have h := (log_enclosure (y := (911/400 : ℝ)) (x := (511/1311 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 27).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.08846864798760816394 : ℝ) ≤ log (437/400 : ℝ) := by
    have h := (log_enclosure (y := (437/400 : ℝ)) (x := (37/837 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (437/400 : ℝ) ≤ (0.08846864798760816395 : ℝ) := by
    have h := (log_enclosure (y := (437/400 : ℝ)) (x := (37/837 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.82307835015197633407 * 0.08846864798760816394 : ℝ) ≤
      log (911/400 : ℝ) * log (437/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 18 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[127/100, 257/200]`. -/
private theorem fine_pan_18 :
    (0.000040458998 : ℝ) ≤ ∫ t in (127/100 : ℝ)..(257/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p18_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (437/400 : ℝ) ≤ (0.08846864798760816395 : ℝ) := by
    have h := (log_enclosure (y := (437/400 : ℝ)) (x := (37/837 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (219/200 : ℝ) ≤ (0.090754363268464144 : ℝ) := by
    have h := (log_enclosure (y := (219/200 : ℝ)) (x := (19/419 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011741817876683215 : ℝ) ≤ log (257/254 : ℝ) := by
    have h := (log_enclosure (y := (257/254 : ℝ)) (x := (3/511 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011741817876683215 : ℝ) ≤ log ((257/200 : ℝ) / (127/100 : ℝ)) := by
    have e : ((257/200 : ℝ) / (127/100 : ℝ)) = 257/254 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.006890817073 : ℝ) ≤ sigma0 (511/400 : ℝ) := by
    have hS' : (0.0057077091259 : ℝ) ≤ sigma 3 (511/400 + 2) (511/400 + 1) := by
      simpa only [show (511/400 : ℝ) + 2 = 1311/400 by norm_num,
        show (511/400 : ℝ) + 1 = 911/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((511/400 : ℝ) + 2) / 3) / ((511/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0468964421642 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((511/400 : ℝ) + 2) / 3) ≤ (0.08846864798760816395 : ℝ) := by
      have e : (((511/400 : ℝ) + 2) / 3) = 437/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((511/400 : ℝ) + 2) / 3) / ((511/400 : ℝ) + 1) ≤
        (0.08846864798760816395 : ℝ) / ((511/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((511/400 : ℝ) + 2) / 3) / ((511/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.08846864798760816395 : ℝ) / ((511/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.08846864798760816395 : ℝ) / ((511/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.08846864798760816395 : ℝ) / ((511/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.08846864798760816395 : ℝ) / ((511/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0468964421642 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (127/100 : ℝ) (257/200 : ℝ),
      2 * (0.0697649268 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.60343523 : ℝ) ≤ (1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) -
        log (((257/200 : ℝ) + 2) / 3)) := by
      have e : (((257/200 : ℝ) + 2) / 3) = 219/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) -
        log (((257/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((257/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0697649268 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.60343523 : ℝ) / ((257/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0697649268 : ℝ) ≤ ((1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) -
        log (((257/200 : ℝ) + 2) / 3)) / ((257/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0697649268 : ℝ) ≤ (0.60343523 : ℝ) / ((257/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.60343523 : ℝ) / ((257/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) - log (((257/200 : ℝ) + 2) / 3)) /
            ((257/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) -
          log (((257/200 : ℝ) + 2) / 3)) / ((257/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) - log (((257/200 : ℝ) + 2) / 3)) /
            ((257/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((127/100 : ℝ) + 2) * ((127/100 : ℝ) + 1) - log (((257/200 : ℝ) + 2) / 3)) /
            ((257/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (127/100 : ℝ)) (b := (257/200 : ℝ)) (C := (0.0697649268 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (257/200 : ℝ) - (127/100 : ℝ) ≤ (511/400 : ℝ) * log ((257/200 : ℝ) / (127/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (127/100 : ℝ)) (b := (257/200 : ℝ)) (m := (511/400 : ℝ))
    (A := (0.006890817073 : ℝ)) (B := (0.0468964421642 : ℝ)) (C := (0.0697649268 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1317/400 917/400`, the numerator of `sigma0` at the midpoint `517/400` of panel 19. -/
private theorem sigma_p19_lower :
    (0.0063034508483 : ℝ) ≤ sigma 3 (1317/400 : ℝ) (917/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1317/400 : ℝ)) (c := (917/400 : ℝ))
    (m := (1717/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1317/400 : ℝ) - 1) = (917/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (917/400 : ℝ)) (m := (1717/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.82964292514848286238 : ℝ) ≤ log (917/400 : ℝ) := by
    have h := (log_enclosure (y := (917/400 : ℝ)) (x := (517/1317 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (917/400 : ℝ) ≤ (0.82964292514848286239 : ℝ) := by
    have h := (log_enclosure (y := (917/400 : ℝ)) (x := (517/1317 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.09303486596718936312 : ℝ) ≤ log (439/400 : ℝ) := by
    have h := (log_enclosure (y := (439/400 : ℝ)) (x := (39/839 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (439/400 : ℝ) ≤ (0.09303486596718936313 : ℝ) := by
    have h := (log_enclosure (y := (439/400 : ℝ)) (x := (39/839 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.82964292514848286238 * 0.09303486596718936312 : ℝ) ≤
      log (917/400 : ℝ) * log (439/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 19 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[257/200, 13/10]`. -/
private theorem fine_pan_19 :
    (0.000044162695 : ℝ) ≤ ∫ t in (257/200 : ℝ)..(13/10 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p19_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (439/400 : ℝ) ≤ (0.09303486596718936313 : ℝ) := by
    have h := (log_enclosure (y := (439/400 : ℝ)) (x := (39/839 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (11/10 : ℝ) ≤ (0.095310179804324861 : ℝ) := by
    have h := (log_enclosure (y := (11/10 : ℝ)) (x := (1/21 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011605546120307931 : ℝ) ≤ log (260/257 : ℝ) := by
    have h := (log_enclosure (y := (260/257 : ℝ)) (x := (3/517 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011605546120307931 : ℝ) ≤ log ((13/10 : ℝ) / (257/200 : ℝ)) := by
    have e : ((13/10 : ℝ) / (257/200 : ℝ)) = 260/257 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00761004560081 : ℝ) ≤ sigma0 (517/400 : ℝ) := by
    have hS' : (0.0063034508483 : ℝ) ≤ sigma 3 (517/400 + 2) (517/400 + 1) := by
      simpa only [show (517/400 : ℝ) + 2 = 1317/400 by norm_num,
        show (517/400 : ℝ) + 1 = 917/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((517/400 : ℝ) + 2) / 3) / ((517/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0489942690979 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((517/400 : ℝ) + 2) / 3) ≤ (0.09303486596718936313 : ℝ) := by
      have e : (((517/400 : ℝ) + 2) / 3) = 439/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((517/400 : ℝ) + 2) / 3) / ((517/400 : ℝ) + 1) ≤
        (0.09303486596718936313 : ℝ) / ((517/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((517/400 : ℝ) + 2) / 3) / ((517/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.09303486596718936313 : ℝ) / ((517/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.09303486596718936313 : ℝ) / ((517/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.09303486596718936313 : ℝ) / ((517/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.09303486596718936313 : ℝ) / ((517/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0489942690979 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (257/200 : ℝ) (13/10 : ℝ),
      2 * (0.0684973958 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.60027581 : ℝ) ≤ (1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) -
        log (((13/10 : ℝ) + 2) / 3)) := by
      have e : (((13/10 : ℝ) + 2) / 3) = 11/10 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) -
        log (((13/10 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((13/10 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0684973958 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.60027581 : ℝ) / ((13/10 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0684973958 : ℝ) ≤ ((1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) -
        log (((13/10 : ℝ) + 2) / 3)) / ((13/10 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0684973958 : ℝ) ≤ (0.60027581 : ℝ) / ((13/10 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.60027581 : ℝ) / ((13/10 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) - log (((13/10 : ℝ) + 2) / 3)) /
            ((13/10 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) -
          log (((13/10 : ℝ) + 2) / 3)) / ((13/10 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) - log (((13/10 : ℝ) + 2) / 3)) /
            ((13/10 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((257/200 : ℝ) + 2) * ((257/200 : ℝ) + 1) - log (((13/10 : ℝ) + 2) / 3)) /
            ((13/10 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (257/200 : ℝ)) (b := (13/10 : ℝ)) (C := (0.0684973958 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (13/10 : ℝ) - (257/200 : ℝ) ≤ (517/400 : ℝ) * log ((13/10 : ℝ) / (257/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (257/200 : ℝ)) (b := (13/10 : ℝ)) (m := (517/400 : ℝ))
    (A := (0.00761004560081 : ℝ)) (B := (0.0489942690979 : ℝ)) (C := (0.0684973958 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1323/400 923/400`, the numerator of `sigma0` at the midpoint `523/400` of panel 20. -/
private theorem sigma_p20_lower :
    (0.0069250194542 : ℝ) ≤ sigma 3 (1323/400 : ℝ) (923/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1323/400 : ℝ)) (c := (923/400 : ℝ))
    (m := (1723/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1323/400 : ℝ) - 1) = (923/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (923/400 : ℝ)) (m := (1723/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.83616468739487017051 : ℝ) ≤ log (923/400 : ℝ) := by
    have h := (log_enclosure (y := (923/400 : ℝ)) (x := (523/1323 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (923/400 : ℝ) ≤ (0.83616468739487017052 : ℝ) := by
    have h := (log_enclosure (y := (923/400 : ℝ)) (x := (523/1323 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.09758032833886400613 : ℝ) ≤ log (441/400 : ℝ) := by
    have h := (log_enclosure (y := (441/400 : ℝ)) (x := (41/841 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (441/400 : ℝ) ≤ (0.09758032833886400614 : ℝ) := by
    have h := (log_enclosure (y := (441/400 : ℝ)) (x := (41/841 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.83616468739487017051 * 0.09758032833886400613 : ℝ) ≤
      log (923/400 : ℝ) * log (441/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 20 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[13/10, 263/200]`. -/
private theorem fine_pan_20 :
    (0.000047960277 : ℝ) ≤ ∫ t in (13/10 : ℝ)..(263/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p20_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (441/400 : ℝ) ≤ (0.09758032833886400614 : ℝ) := by
    have h := (log_enclosure (y := (441/400 : ℝ)) (x := (41/841 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (221/200 : ℝ) ≤ (0.099845334969716139 : ℝ) := by
    have h := (log_enclosure (y := (221/200 : ℝ)) (x := (21/421 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011472401162236821 : ℝ) ≤ log (263/260 : ℝ) := by
    have h := (log_enclosure (y := (263/260 : ℝ)) (x := (3/523 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011472401162236821 : ℝ) ≤ log ((263/200 : ℝ) / (13/10 : ℝ)) := by
    have e : ((263/200 : ℝ) / (13/10 : ℝ)) = 263/260 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00836045447188 : ℝ) ≤ sigma0 (523/400 : ℝ) := by
    have hS' : (0.0069250194542 : ℝ) ≤ sigma 3 (523/400 + 2) (523/400 + 1) := by
      simpa only [show (523/400 : ℝ) + 2 = 1323/400 by norm_num,
        show (523/400 : ℝ) + 1 = 923/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((523/400 : ℝ) + 2) / 3) / ((523/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0510539626884 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((523/400 : ℝ) + 2) / 3) ≤ (0.09758032833886400614 : ℝ) := by
      have e : (((523/400 : ℝ) + 2) / 3) = 441/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((523/400 : ℝ) + 2) / 3) / ((523/400 : ℝ) + 1) ≤
        (0.09758032833886400614 : ℝ) / ((523/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((523/400 : ℝ) + 2) / 3) / ((523/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.09758032833886400614 : ℝ) / ((523/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.09758032833886400614 : ℝ) / ((523/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.09758032833886400614 : ℝ) / ((523/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.09758032833886400614 : ℝ) / ((523/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0510539626884 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (13/10 : ℝ) (263/200 : ℝ),
      2 * (0.0672576499 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.59712436 : ℝ) ≤ (1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) -
        log (((263/200 : ℝ) + 2) / 3)) := by
      have e : (((263/200 : ℝ) + 2) / 3) = 221/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) -
        log (((263/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((263/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0672576499 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.59712436 : ℝ) / ((263/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0672576499 : ℝ) ≤ ((1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) -
        log (((263/200 : ℝ) + 2) / 3)) / ((263/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0672576499 : ℝ) ≤ (0.59712436 : ℝ) / ((263/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.59712436 : ℝ) / ((263/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) - log (((263/200 : ℝ) + 2) / 3)) /
            ((263/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) -
          log (((263/200 : ℝ) + 2) / 3)) / ((263/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) - log (((263/200 : ℝ) + 2) / 3)) /
            ((263/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((13/10 : ℝ) + 2) * ((13/10 : ℝ) + 1) - log (((263/200 : ℝ) + 2) / 3)) /
            ((263/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (13/10 : ℝ)) (b := (263/200 : ℝ)) (C := (0.0672576499 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (263/200 : ℝ) - (13/10 : ℝ) ≤ (523/400 : ℝ) * log ((263/200 : ℝ) / (13/10 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (13/10 : ℝ)) (b := (263/200 : ℝ)) (m := (523/400 : ℝ))
    (A := (0.00836045447188 : ℝ)) (B := (0.0510539626884 : ℝ)) (C := (0.0672576499 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1329/400 929/400`, the numerator of `sigma0` at the midpoint `529/400` of panel 21. -/
private theorem sigma_p21_lower :
    (0.0075719463726 : ℝ) ≤ sigma 3 (1329/400 : ℝ) (929/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1329/400 : ℝ)) (c := (929/400 : ℝ))
    (m := (1729/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1329/400 : ℝ) - 1) = (929/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (929/400 : ℝ)) (m := (1729/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.84264419170585653042 : ℝ) ≤ log (929/400 : ℝ) := by
    have h := (log_enclosure (y := (929/400 : ℝ)) (x := (529/1329 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (929/400 : ℝ) ≤ (0.84264419170585653043 : ℝ) := by
    have h := (log_enclosure (y := (929/400 : ℝ)) (x := (529/1329 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.10210522293715365121 : ℝ) ≤ log (443/400 : ℝ) := by
    have h := (log_enclosure (y := (443/400 : ℝ)) (x := (43/843 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (443/400 : ℝ) ≤ (0.10210522293715365122 : ℝ) := by
    have h := (log_enclosure (y := (443/400 : ℝ)) (x := (43/843 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.84264419170585653042 * 0.10210522293715365121 : ℝ) ≤
      log (929/400 : ℝ) * log (443/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 21 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[263/200, 133/100]`. -/
private theorem fine_pan_21 :
    (0.000051845341 : ℝ) ≤ ∫ t in (263/200 : ℝ)..(133/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p21_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (443/400 : ℝ) ≤ (0.10210522293715365122 : ℝ) := by
    have h := (log_enclosure (y := (443/400 : ℝ)) (x := (43/843 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (111/100 : ℝ) ≤ (0.104360015324242768 : ℝ) := by
    have h := (log_enclosure (y := (111/100 : ℝ)) (x := (11/211 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011342276603934523 : ℝ) ≤ log (266/263 : ℝ) := by
    have h := (log_enclosure (y := (266/263 : ℝ)) (x := (3/529 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011342276603934523 : ℝ) ≤ log ((133/100 : ℝ) / (263/200 : ℝ)) := by
    have e : ((133/100 : ℝ) / (263/200 : ℝ)) = 266/263 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00914147798867 : ℝ) ≤ sigma0 (529/400 : ℝ) := by
    have hS' : (0.0075719463726 : ℝ) ≤ sigma 3 (529/400 + 2) (529/400 + 1) := by
      simpa only [show (529/400 : ℝ) + 2 = 1329/400 by norm_num,
        show (529/400 : ℝ) + 1 = 929/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((529/400 : ℝ) + 2) / 3) / ((529/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0530763594352 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((529/400 : ℝ) + 2) / 3) ≤ (0.10210522293715365122 : ℝ) := by
      have e : (((529/400 : ℝ) + 2) / 3) = 443/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((529/400 : ℝ) + 2) / 3) / ((529/400 : ℝ) + 1) ≤
        (0.10210522293715365122 : ℝ) / ((529/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((529/400 : ℝ) + 2) / 3) / ((529/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.10210522293715365122 : ℝ) / ((529/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.10210522293715365122 : ℝ) / ((529/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.10210522293715365122 : ℝ) / ((529/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.10210522293715365122 : ℝ) / ((529/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0530763594352 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (263/200 : ℝ) (133/100 : ℝ),
      2 * (0.0660449311 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.59398085 : ℝ) ≤ (1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) -
        log (((133/100 : ℝ) + 2) / 3)) := by
      have e : (((133/100 : ℝ) + 2) / 3) = 111/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) -
        log (((133/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((133/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0660449311 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.59398085 : ℝ) / ((133/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0660449311 : ℝ) ≤ ((1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) -
        log (((133/100 : ℝ) + 2) / 3)) / ((133/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0660449311 : ℝ) ≤ (0.59398085 : ℝ) / ((133/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.59398085 : ℝ) / ((133/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) - log (((133/100 : ℝ) + 2) / 3)) /
            ((133/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) -
          log (((133/100 : ℝ) + 2) / 3)) / ((133/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) - log (((133/100 : ℝ) + 2) / 3)) /
            ((133/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((263/200 : ℝ) + 2) * ((263/200 : ℝ) + 1) - log (((133/100 : ℝ) + 2) / 3)) /
            ((133/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (263/200 : ℝ)) (b := (133/100 : ℝ)) (C := (0.0660449311 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (133/100 : ℝ) - (263/200 : ℝ) ≤ (529/400 : ℝ) * log ((133/100 : ℝ) / (263/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (263/200 : ℝ)) (b := (133/100 : ℝ)) (m := (529/400 : ℝ))
    (A := (0.00914147798867 : ℝ)) (B := (0.0530763594352 : ℝ)) (C := (0.0660449311 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 267/80 187/80`, the numerator of `sigma0` at the midpoint `107/80` of panel 22. -/
private theorem sigma_p22_lower :
    (0.0082437732833 : ℝ) ≤ sigma 3 (267/80 : ℝ) (187/80 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (267/80 : ℝ)) (c := (187/80 : ℝ))
    (m := (347/160 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((267/80 : ℝ) - 1) = (187/80 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (187/80 : ℝ)) (m := (347/160 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.84908198218070501204 : ℝ) ≤ log (187/80 : ℝ) := by
    have h := (log_enclosure (y := (187/80 : ℝ)) (x := (107/267 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (187/80 : ℝ) ≤ (0.84908198218070501205 : ℝ) := by
    have h := (log_enclosure (y := (187/80 : ℝ)) (x := (107/267 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.10660973505825822604 : ℝ) ≤ log (89/80 : ℝ) := by
    have h := (log_enclosure (y := (89/80 : ℝ)) (x := (9/169 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (89/80 : ℝ) ≤ (0.10660973505825822605 : ℝ) := by
    have h := (log_enclosure (y := (89/80 : ℝ)) (x := (9/169 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.84908198218070501204 * 0.10660973505825822604 : ℝ) ≤
      log (187/80 : ℝ) * log (89/80 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 22 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[133/100, 269/200]`. -/
private theorem fine_pan_22 :
    (0.000055811839 : ℝ) ≤ ∫ t in (133/100 : ℝ)..(269/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p22_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (89/80 : ℝ) ≤ (0.10660973505825822605 : ℝ) := by
    have h := (log_enclosure (y := (89/80 : ℝ)) (x := (9/169 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (223/200 : ℝ) ≤ (0.108854404912082082 : ℝ) := by
    have h := (log_enclosure (y := (223/200 : ℝ)) (x := (23/423 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011215070820140031 : ℝ) ≤ log (269/266 : ℝ) := by
    have h := (log_enclosure (y := (269/266 : ℝ)) (x := (3/535 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 5).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011215070820140031 : ℝ) ≤ log ((269/200 : ℝ) / (133/100 : ℝ)) := by
    have e : ((269/200 : ℝ) / (133/100 : ℝ)) = 269/266 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.00995256282923 : ℝ) ≤ sigma0 (107/80 : ℝ) := by
    have hS' : (0.0082437732833 : ℝ) ≤ sigma 3 (107/80 + 2) (107/80 + 1) := by
      simpa only [show (107/80 : ℝ) + 2 = 267/80 by norm_num,
        show (107/80 : ℝ) + 1 = 187/80 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((107/80 : ℝ) + 2) / 3) / ((107/80 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0550622730548 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((107/80 : ℝ) + 2) / 3) ≤ (0.10660973505825822605 : ℝ) := by
      have e : (((107/80 : ℝ) + 2) / 3) = 89/80 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((107/80 : ℝ) + 2) / 3) / ((107/80 : ℝ) + 1) ≤
        (0.10660973505825822605 : ℝ) / ((107/80 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((107/80 : ℝ) + 2) / 3) / ((107/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.10660973505825822605 : ℝ) / ((107/80 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.10660973505825822605 : ℝ) / ((107/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.10660973505825822605 : ℝ) / ((107/80 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.10660973505825822605 : ℝ) / ((107/80 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0550622730548 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (133/100 : ℝ) (269/200 : ℝ),
      2 * (0.064858511 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.59084529 : ℝ) ≤ (1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) -
        log (((269/200 : ℝ) + 2) / 3)) := by
      have e : (((269/200 : ℝ) + 2) / 3) = 223/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) -
        log (((269/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((269/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.064858511 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.59084529 : ℝ) / ((269/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.064858511 : ℝ) ≤ ((1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) -
        log (((269/200 : ℝ) + 2) / 3)) / ((269/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.064858511 : ℝ) ≤ (0.59084529 : ℝ) / ((269/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.59084529 : ℝ) / ((269/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) - log (((269/200 : ℝ) + 2) / 3)) /
            ((269/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) -
          log (((269/200 : ℝ) + 2) / 3)) / ((269/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) - log (((269/200 : ℝ) + 2) / 3)) /
            ((269/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((133/100 : ℝ) + 2) * ((133/100 : ℝ) + 1) - log (((269/200 : ℝ) + 2) / 3)) /
            ((269/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (133/100 : ℝ)) (b := (269/200 : ℝ)) (C := (0.064858511 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (269/200 : ℝ) - (133/100 : ℝ) ≤ (107/80 : ℝ) * log ((269/200 : ℝ) / (133/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (133/100 : ℝ)) (b := (269/200 : ℝ)) (m := (107/80 : ℝ))
    (A := (0.00995256282923 : ℝ)) (B := (0.0550622730548 : ℝ)) (C := (0.064858511 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1341/400 941/400`, the numerator of `sigma0` at the midpoint `541/400` of panel 23. -/
private theorem sigma_p23_lower :
    (0.0089400518385 : ℝ) ≤ sigma 3 (1341/400 : ℝ) (941/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1341/400 : ℝ)) (c := (941/400 : ℝ))
    (m := (1741/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1341/400 : ℝ) - 1) = (941/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (941/400 : ℝ)) (m := (1741/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.85547859247739764794 : ℝ) ≤ log (941/400 : ℝ) := by
    have h := (log_enclosure (y := (941/400 : ℝ)) (x := (541/1341 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (941/400 : ℝ) ≤ (0.85547859247739764795 : ℝ) := by
    have h := (log_enclosure (y := (941/400 : ℝ)) (x := (541/1341 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 28).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.11109404750558684551 : ℝ) ≤ log (447/400 : ℝ) := by
    have h := (log_enclosure (y := (447/400 : ℝ)) (x := (47/847 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (447/400 : ℝ) ≤ (0.11109404750558684552 : ℝ) := by
    have h := (log_enclosure (y := (447/400 : ℝ)) (x := (47/847 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.85547859247739764794 * 0.11109404750558684551 : ℝ) ≤
      log (941/400 : ℝ) * log (447/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 23 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[269/200, 34/25]`. -/
private theorem fine_pan_23 :
    (0.00005985406 : ℝ) ≤ ∫ t in (269/200 : ℝ)..(34/25 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p23_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (447/400 : ℝ) ≤ (0.11109404750558684552 : ℝ) := by
    have h := (log_enclosure (y := (447/400 : ℝ)) (x := (47/847 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (28/25 : ℝ) ≤ (0.113328685307003175 : ℝ) := by
    have h := (log_enclosure (y := (28/25 : ℝ)) (x := (3/53 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.011090686694158211 : ℝ) ≤ log (272/269 : ℝ) := by
    have h := (log_enclosure (y := (272/269 : ℝ)) (x := (3/541 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.011090686694158211 : ℝ) ≤ log ((34/25 : ℝ) / (269/200 : ℝ)) := by
    have e : ((34/25 : ℝ) / (269/200 : ℝ)) = 272/269 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0107931677111 : ℝ) ≤ sigma0 (541/400 : ℝ) := by
    have hS' : (0.0089400518385 : ℝ) ≤ sigma 3 (541/400 + 2) (541/400 + 1) := by
      simpa only [show (541/400 : ℝ) + 2 = 1341/400 by norm_num,
        show (541/400 : ℝ) + 1 = 941/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((541/400 : ℝ) + 2) / 3) / ((541/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0570124952311 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((541/400 : ℝ) + 2) / 3) ≤ (0.11109404750558684552 : ℝ) := by
      have e : (((541/400 : ℝ) + 2) / 3) = 447/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((541/400 : ℝ) + 2) / 3) / ((541/400 : ℝ) + 1) ≤
        (0.11109404750558684552 : ℝ) / ((541/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((541/400 : ℝ) + 2) / 3) / ((541/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.11109404750558684552 : ℝ) / ((541/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.11109404750558684552 : ℝ) / ((541/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.11109404750558684552 : ℝ) / ((541/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.11109404750558684552 : ℝ) / ((541/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0570124952311 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (269/200 : ℝ) (34/25 : ℝ),
      2 * (0.0636976804 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.58771765 : ℝ) ≤ (1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) -
        log (((34/25 : ℝ) + 2) / 3)) := by
      have e : (((34/25 : ℝ) + 2) / 3) = 28/25 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) -
        log (((34/25 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((34/25 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0636976804 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.58771765 : ℝ) / ((34/25 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0636976804 : ℝ) ≤ ((1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) -
        log (((34/25 : ℝ) + 2) / 3)) / ((34/25 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0636976804 : ℝ) ≤ (0.58771765 : ℝ) / ((34/25 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.58771765 : ℝ) / ((34/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) - log (((34/25 : ℝ) + 2) / 3)) /
            ((34/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) -
          log (((34/25 : ℝ) + 2) / 3)) / ((34/25 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) - log (((34/25 : ℝ) + 2) / 3)) /
            ((34/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((269/200 : ℝ) + 2) * ((269/200 : ℝ) + 1) - log (((34/25 : ℝ) + 2) / 3)) /
            ((34/25 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (269/200 : ℝ)) (b := (34/25 : ℝ)) (C := (0.0636976804 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (34/25 : ℝ) - (269/200 : ℝ) ≤ (541/400 : ℝ) * log ((34/25 : ℝ) / (269/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (269/200 : ℝ)) (b := (34/25 : ℝ)) (m := (541/400 : ℝ))
    (A := (0.0107931677111 : ℝ)) (B := (0.0570124952311 : ℝ)) (C := (0.0636976804 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1347/400 947/400`, the numerator of `sigma0` at the midpoint `547/400` of panel 24. -/
private theorem sigma_p24_lower :
    (0.0096603433936 : ℝ) ≤ sigma 3 (1347/400 : ℝ) (947/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1347/400 : ℝ)) (c := (947/400 : ℝ))
    (m := (1747/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1347/400 : ℝ) - 1) = (947/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (947/400 : ℝ)) (m := (1747/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.86183454607809625709 : ℝ) ≤ log (947/400 : ℝ) := by
    have h := (log_enclosure (y := (947/400 : ℝ)) (x := (547/1347 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (947/400 : ℝ) ≤ (0.8618345460780962571 : ℝ) := by
    have h := (log_enclosure (y := (947/400 : ℝ)) (x := (547/1347 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.11555834063427230638 : ℝ) ≤ log (449/400 : ℝ) := by
    have h := (log_enclosure (y := (449/400 : ℝ)) (x := (49/849 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (449/400 : ℝ) ≤ (0.11555834063427230639 : ℝ) := by
    have h := (log_enclosure (y := (449/400 : ℝ)) (x := (49/849 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.86183454607809625709 * 0.11555834063427230638 : ℝ) ≤
      log (947/400 : ℝ) * log (449/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 24 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[34/25, 11/8]`. -/
private theorem fine_pan_24 :
    (0.000063966609 : ℝ) ≤ ∫ t in (34/25 : ℝ)..(11/8 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p24_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (449/400 : ℝ) ≤ (0.11555834063427230639 : ℝ) := by
    have h := (log_enclosure (y := (449/400 : ℝ)) (x := (49/849 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (9/8 : ℝ) ≤ (0.117783035656383455 : ℝ) := by
    have h := (log_enclosure (y := (9/8 : ℝ)) (x := (1/17 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010969031370573975 : ℝ) ≤ log (275/272 : ℝ) := by
    have h := (log_enclosure (y := (275/272 : ℝ)) (x := (3/547 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010969031370573975 : ℝ) ≤ log ((11/8 : ℝ) / (34/25 : ℝ)) := by
    have e : ((11/8 : ℝ) / (34/25 : ℝ)) = 275/272 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0116627630664 : ℝ) ≤ sigma0 (547/400 : ℝ) := by
    have hS' : (0.0096603433936 : ℝ) ≤ sigma 3 (547/400 + 2) (547/400 + 1) := by
      simpa only [show (547/400 : ℝ) + 2 = 1347/400 by norm_num,
        show (547/400 : ℝ) + 1 = 947/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((547/400 : ℝ) + 2) / 3) / ((547/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0589277963355 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((547/400 : ℝ) + 2) / 3) ≤ (0.11555834063427230639 : ℝ) := by
      have e : (((547/400 : ℝ) + 2) / 3) = 449/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((547/400 : ℝ) + 2) / 3) / ((547/400 : ℝ) + 1) ≤
        (0.11555834063427230639 : ℝ) / ((547/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((547/400 : ℝ) + 2) / 3) / ((547/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.11555834063427230639 : ℝ) / ((547/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.11555834063427230639 : ℝ) / ((547/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.11555834063427230639 : ℝ) / ((547/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.11555834063427230639 : ℝ) / ((547/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0589277963355 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (34/25 : ℝ) (11/8 : ℝ),
      2 * (0.0625617546 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.58459791 : ℝ) ≤ (1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) -
        log (((11/8 : ℝ) + 2) / 3)) := by
      have e : (((11/8 : ℝ) + 2) / 3) = 9/8 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) -
        log (((11/8 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((11/8 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0625617546 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.58459791 : ℝ) / ((11/8 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0625617546 : ℝ) ≤ ((1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) -
        log (((11/8 : ℝ) + 2) / 3)) / ((11/8 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0625617546 : ℝ) ≤ (0.58459791 : ℝ) / ((11/8 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.58459791 : ℝ) / ((11/8 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) - log (((11/8 : ℝ) + 2) / 3)) /
            ((11/8 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) -
          log (((11/8 : ℝ) + 2) / 3)) / ((11/8 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) - log (((11/8 : ℝ) + 2) / 3)) /
            ((11/8 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((34/25 : ℝ) + 2) * ((34/25 : ℝ) + 1) - log (((11/8 : ℝ) + 2) / 3)) /
            ((11/8 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (34/25 : ℝ)) (b := (11/8 : ℝ)) (C := (0.0625617546 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (11/8 : ℝ) - (34/25 : ℝ) ≤ (547/400 : ℝ) * log ((11/8 : ℝ) / (34/25 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (34/25 : ℝ)) (b := (11/8 : ℝ)) (m := (547/400 : ℝ))
    (A := (0.0116627630664 : ℝ)) (B := (0.0589277963355 : ℝ)) (C := (0.0625617546 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1353/400 953/400`, the numerator of `sigma0` at the midpoint `553/400` of panel 25. -/
private theorem sigma_p25_lower :
    (0.010404218746 : ℝ) ≤ sigma 3 (1353/400 : ℝ) (953/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1353/400 : ℝ)) (c := (953/400 : ℝ))
    (m := (1753/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1353/400 : ℝ) - 1) = (953/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (953/400 : ℝ)) (m := (1753/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.86815035654622012541 : ℝ) ≤ log (953/400 : ℝ) := by
    have h := (log_enclosure (y := (953/400 : ℝ)) (x := (553/1353 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (953/400 : ℝ) ≤ (0.86815035654622012542 : ℝ) := by
    have h := (log_enclosure (y := (953/400 : ℝ)) (x := (553/1353 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.12000279239469636105 : ℝ) ≤ log (451/400 : ℝ) := by
    have h := (log_enclosure (y := (451/400 : ℝ)) (x := (51/851 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (451/400 : ℝ) ≤ (0.12000279239469636106 : ℝ) := by
    have h := (log_enclosure (y := (451/400 : ℝ)) (x := (51/851 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.86815035654622012541 * 0.12000279239469636105 : ℝ) ≤
      log (953/400 : ℝ) * log (451/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 25 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[11/8, 139/100]`. -/
private theorem fine_pan_25 :
    (0.000068144383 : ℝ) ≤ ∫ t in (11/8 : ℝ)..(139/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p25_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (451/400 : ℝ) ≤ (0.12000279239469636106 : ℝ) := by
    have h := (log_enclosure (y := (451/400 : ℝ)) (x := (51/851 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (113/100 : ℝ) ≤ (0.122217632724249201 : ℝ) := by
    have h := (log_enclosure (y := (113/100 : ℝ)) (x := (13/213 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010850016024065773 : ℝ) ≤ log (278/275 : ℝ) := by
    have h := (log_enclosure (y := (278/275 : ℝ)) (x := (3/553 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010850016024065773 : ℝ) ≤ log ((139/100 : ℝ) / (11/8 : ℝ)) := by
    have e : ((139/100 : ℝ) / (11/8 : ℝ)) = 278/275 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0125608307264 : ℝ) ≤ sigma0 (553/400 : ℝ) := by
    have hS' : (0.010404218746 : ℝ) ≤ sigma 3 (553/400 + 2) (553/400 + 1) := by
      simpa only [show (553/400 : ℝ) + 2 = 1353/400 by norm_num,
        show (553/400 : ℝ) + 1 = 953/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((553/400 : ℝ) + 2) / 3) / ((553/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0608089261203 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((553/400 : ℝ) + 2) / 3) ≤ (0.12000279239469636106 : ℝ) := by
      have e : (((553/400 : ℝ) + 2) / 3) = 451/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((553/400 : ℝ) + 2) / 3) / ((553/400 : ℝ) + 1) ≤
        (0.12000279239469636106 : ℝ) / ((553/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((553/400 : ℝ) + 2) / 3) / ((553/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.12000279239469636106 : ℝ) / ((553/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.12000279239469636106 : ℝ) / ((553/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.12000279239469636106 : ℝ) / ((553/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.12000279239469636106 : ℝ) / ((553/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0608089261203 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (11/8 : ℝ) (139/100 : ℝ),
      2 * (0.061450073 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.58148607 : ℝ) ≤ (1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) -
        log (((139/100 : ℝ) + 2) / 3)) := by
      have e : (((139/100 : ℝ) + 2) / 3) = 113/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) -
        log (((139/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((139/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.061450073 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.58148607 : ℝ) / ((139/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.061450073 : ℝ) ≤ ((1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) -
        log (((139/100 : ℝ) + 2) / 3)) / ((139/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.061450073 : ℝ) ≤ (0.58148607 : ℝ) / ((139/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.58148607 : ℝ) / ((139/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) - log (((139/100 : ℝ) + 2) / 3)) /
            ((139/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) -
          log (((139/100 : ℝ) + 2) / 3)) / ((139/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) - log (((139/100 : ℝ) + 2) / 3)) /
            ((139/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((11/8 : ℝ) + 2) * ((11/8 : ℝ) + 1) - log (((139/100 : ℝ) + 2) / 3)) /
            ((139/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (11/8 : ℝ)) (b := (139/100 : ℝ)) (C := (0.061450073 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (139/100 : ℝ) - (11/8 : ℝ) ≤ (553/400 : ℝ) * log ((139/100 : ℝ) / (11/8 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (11/8 : ℝ)) (b := (139/100 : ℝ)) (m := (553/400 : ℝ))
    (A := (0.0125608307264 : ℝ)) (B := (0.0608089261203 : ℝ)) (C := (0.061450073 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1359/400 959/400`, the numerator of `sigma0` at the midpoint `559/400` of panel 26. -/
private theorem sigma_p26_lower :
    (0.011171257886 : ℝ) ≤ sigma 3 (1359/400 : ℝ) (959/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1359/400 : ℝ)) (c := (959/400 : ℝ))
    (m := (1759/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1359/400 : ℝ) - 1) = (959/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (959/400 : ℝ)) (m := (1759/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.87442652777545623355 : ℝ) ≤ log (959/400 : ℝ) := by
    have h := (log_enclosure (y := (959/400 : ℝ)) (x := (559/1359 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (959/400 : ℝ) ≤ (0.87442652777545623356 : ℝ) := by
    have h := (log_enclosure (y := (959/400 : ℝ)) (x := (559/1359 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.12442757837505203332 : ℝ) ≤ log (453/400 : ℝ) := by
    have h := (log_enclosure (y := (453/400 : ℝ)) (x := (53/853 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (453/400 : ℝ) ≤ (0.12442757837505203333 : ℝ) := by
    have h := (log_enclosure (y := (453/400 : ℝ)) (x := (53/853 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.87442652777545623355 * 0.12442757837505203332 : ℝ) ≤
      log (959/400 : ℝ) * log (453/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 26 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[139/100, 281/200]`. -/
private theorem fine_pan_26 :
    (0.000072382563 : ℝ) ≤ ∫ t in (139/100 : ℝ)..(281/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p26_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (453/400 : ℝ) ≤ (0.12442757837505203333 : ℝ) := by
    have h := (log_enclosure (y := (453/400 : ℝ)) (x := (53/853 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (227/200 : ℝ) ≤ (0.126632650933365998 : ℝ) := by
    have h := (log_enclosure (y := (227/200 : ℝ)) (x := (27/427 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 8).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010733555643108698 : ℝ) ≤ log (281/278 : ℝ) := by
    have h := (log_enclosure (y := (281/278 : ℝ)) (x := (3/559 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010733555643108698 : ℝ) ≤ log ((281/200 : ℝ) / (139/100 : ℝ)) := by
    have e : ((281/200 : ℝ) / (139/100 : ℝ)) = 281/278 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0134868636207 : ℝ) ≤ sigma0 (559/400 : ℝ) := by
    have hS' : (0.011171257886 : ℝ) ≤ sigma 3 (559/400 + 2) (559/400 + 1) := by
      simpa only [show (559/400 : ℝ) + 2 = 1359/400 by norm_num,
        show (559/400 : ℝ) + 1 = 959/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((559/400 : ℝ) + 2) / 3) / ((559/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0626566143849 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((559/400 : ℝ) + 2) / 3) ≤ (0.12442757837505203333 : ℝ) := by
      have e : (((559/400 : ℝ) + 2) / 3) = 453/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((559/400 : ℝ) + 2) / 3) / ((559/400 : ℝ) + 1) ≤
        (0.12442757837505203333 : ℝ) / ((559/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((559/400 : ℝ) + 2) / 3) / ((559/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.12442757837505203333 : ℝ) / ((559/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.12442757837505203333 : ℝ) / ((559/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.12442757837505203333 : ℝ) / ((559/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.12442757837505203333 : ℝ) / ((559/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0626566143849 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (139/100 : ℝ) (281/200 : ℝ),
      2 * (0.0603619922 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.57838209 : ℝ) ≤ (1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) -
        log (((281/200 : ℝ) + 2) / 3)) := by
      have e : (((281/200 : ℝ) + 2) / 3) = 227/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) -
        log (((281/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((281/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0603619922 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.57838209 : ℝ) / ((281/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0603619922 : ℝ) ≤ ((1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) -
        log (((281/200 : ℝ) + 2) / 3)) / ((281/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0603619922 : ℝ) ≤ (0.57838209 : ℝ) / ((281/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.57838209 : ℝ) / ((281/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) - log (((281/200 : ℝ) + 2) / 3)) /
            ((281/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) -
          log (((281/200 : ℝ) + 2) / 3)) / ((281/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) - log (((281/200 : ℝ) + 2) / 3)) /
            ((281/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((139/100 : ℝ) + 2) * ((139/100 : ℝ) + 1) - log (((281/200 : ℝ) + 2) / 3)) /
            ((281/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (139/100 : ℝ)) (b := (281/200 : ℝ)) (C := (0.0603619922 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (281/200 : ℝ) - (139/100 : ℝ) ≤ (559/400 : ℝ) * log ((281/200 : ℝ) / (139/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (139/100 : ℝ)) (b := (281/200 : ℝ)) (m := (559/400 : ℝ))
    (A := (0.0134868636207 : ℝ)) (B := (0.0626566143849 : ℝ)) (C := (0.0603619922 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 273/80 193/80`, the numerator of `sigma0` at the midpoint `113/80` of panel 27. -/
private theorem sigma_p27_lower :
    (0.011961049748 : ℝ) ≤ sigma 3 (273/80 : ℝ) (193/80 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (273/80 : ℝ)) (c := (193/80 : ℝ))
    (m := (353/160 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((273/80 : ℝ) - 1) = (193/80 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (193/80 : ℝ)) (m := (353/160 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.88066355423100393958 : ℝ) ≤ log (193/80 : ℝ) := by
    have h := (log_enclosure (y := (193/80 : ℝ)) (x := (113/273 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (193/80 : ℝ) ≤ (0.88066355423100393959 : ℝ) := by
    have h := (log_enclosure (y := (193/80 : ℝ)) (x := (113/273 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.12883287184296842888 : ℝ) ≤ log (91/80 : ℝ) := by
    have h := (log_enclosure (y := (91/80 : ℝ)) (x := (11/171 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (91/80 : ℝ) ≤ (0.12883287184296842889 : ℝ) := by
    have h := (log_enclosure (y := (91/80 : ℝ)) (x := (11/171 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.88066355423100393958 * 0.12883287184296842888 : ℝ) ≤
      log (193/80 : ℝ) * log (91/80 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 27 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[281/200, 71/50]`. -/
private theorem fine_pan_27 :
    (0.000076676586 : ℝ) ≤ ∫ t in (281/200 : ℝ)..(71/50 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p27_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (91/80 : ℝ) ≤ (0.12883287184296842889 : ℝ) := by
    have h := (log_enclosure (y := (91/80 : ℝ)) (x := (11/171 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (57/50 : ℝ) ≤ (0.131028262406404093 : ℝ) := by
    have h := (log_enclosure (y := (57/50 : ℝ)) (x := (7/107 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010619568827460275 : ℝ) ≤ log (284/281 : ℝ) := by
    have h := (log_enclosure (y := (284/281 : ℝ)) (x := (3/565 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010619568827460275 : ℝ) ≤ log ((71/50 : ℝ) / (281/200 : ℝ)) := by
    have e : ((71/50 : ℝ) / (281/200 : ℝ)) = 284/281 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.014440365477 : ℝ) ≤ sigma0 (113/80 : ℝ) := by
    have hS' : (0.011961049748 : ℝ) ≤ sigma 3 (113/80 + 2) (113/80 + 1) := by
      simpa only [show (113/80 : ℝ) + 2 = 273/80 by norm_num,
        show (113/80 : ℝ) + 1 = 193/80 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((113/80 : ℝ) + 2) / 3) / ((113/80 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0644715716167 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((113/80 : ℝ) + 2) / 3) ≤ (0.12883287184296842889 : ℝ) := by
      have e : (((113/80 : ℝ) + 2) / 3) = 91/80 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((113/80 : ℝ) + 2) / 3) / ((113/80 : ℝ) + 1) ≤
        (0.12883287184296842889 : ℝ) / ((113/80 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((113/80 : ℝ) + 2) / 3) / ((113/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.12883287184296842889 : ℝ) / ((113/80 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.12883287184296842889 : ℝ) / ((113/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.12883287184296842889 : ℝ) / ((113/80 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.12883287184296842889 : ℝ) / ((113/80 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0644715716167 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (281/200 : ℝ) (71/50 : ℝ),
      2 * (0.0592968944 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.57528598 : ℝ) ≤ (1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) -
        log (((71/50 : ℝ) + 2) / 3)) := by
      have e : (((71/50 : ℝ) + 2) / 3) = 57/50 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) -
        log (((71/50 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((71/50 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0592968944 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.57528598 : ℝ) / ((71/50 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0592968944 : ℝ) ≤ ((1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) -
        log (((71/50 : ℝ) + 2) / 3)) / ((71/50 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0592968944 : ℝ) ≤ (0.57528598 : ℝ) / ((71/50 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.57528598 : ℝ) / ((71/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) - log (((71/50 : ℝ) + 2) / 3)) /
            ((71/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) -
          log (((71/50 : ℝ) + 2) / 3)) / ((71/50 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) - log (((71/50 : ℝ) + 2) / 3)) /
            ((71/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((281/200 : ℝ) + 2) * ((281/200 : ℝ) + 1) - log (((71/50 : ℝ) + 2) / 3)) /
            ((71/50 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (281/200 : ℝ)) (b := (71/50 : ℝ)) (C := (0.0592968944 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (71/50 : ℝ) - (281/200 : ℝ) ≤ (113/80 : ℝ) * log ((71/50 : ℝ) / (281/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (281/200 : ℝ)) (b := (71/50 : ℝ)) (m := (113/80 : ℝ))
    (A := (0.014440365477 : ℝ)) (B := (0.0644715716167 : ℝ)) (C := (0.0592968944 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1371/400 971/400`, the numerator of `sigma0` at the midpoint `571/400` of panel 28. -/
private theorem sigma_p28_lower :
    (0.012773191979 : ℝ) ≤ sigma 3 (1371/400 : ℝ) (971/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1371/400 : ℝ)) (c := (971/400 : ℝ))
    (m := (1771/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1371/400 : ℝ) - 1) = (971/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (971/400 : ℝ)) (m := (1771/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.88686192118334292438 : ℝ) ≤ log (971/400 : ℝ) := by
    have h := (log_enclosure (y := (971/400 : ℝ)) (x := (571/1371 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (971/400 : ℝ) ≤ (0.88686192118334292439 : ℝ) := by
    have h := (log_enclosure (y := (971/400 : ℝ)) (x := (571/1371 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 29).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.13321884378622271232 : ℝ) ≤ log (457/400 : ℝ) := by
    have h := (log_enclosure (y := (457/400 : ℝ)) (x := (57/857 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (457/400 : ℝ) ≤ (0.13321884378622271233 : ℝ) := by
    have h := (log_enclosure (y := (457/400 : ℝ)) (x := (57/857 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.88686192118334292438 * 0.13321884378622271232 : ℝ) ≤
      log (971/400 : ℝ) * log (457/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 28 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[71/50, 287/200]`. -/
private theorem fine_pan_28 :
    (0.000081022142 : ℝ) ≤ ∫ t in (71/50 : ℝ)..(287/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p28_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (457/400 : ℝ) ≤ (0.13321884378622271233 : ℝ) := by
    have h := (log_enclosure (y := (457/400 : ℝ)) (x := (57/857 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (229/200 : ℝ) ≤ (0.135404637006202971 : ℝ) := by
    have h := (log_enclosure (y := (229/200 : ℝ)) (x := (29/429 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010507977598415068 : ℝ) ≤ log (287/284 : ℝ) := by
    have h := (log_enclosure (y := (287/284 : ℝ)) (x := (3/571 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010507977598415068 : ℝ) ≤ log ((287/200 : ℝ) / (71/50 : ℝ)) := by
    have e : ((287/200 : ℝ) / (71/50 : ℝ)) = 287/284 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0154208505416 : ℝ) ≤ sigma0 (571/400 : ℝ) := by
    have hS' : (0.012773191979 : ℝ) ≤ sigma 3 (571/400 + 2) (571/400 + 1) := by
      simpa only [show (571/400 : ℝ) + 2 = 1371/400 by norm_num,
        show (571/400 : ℝ) + 1 = 971/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((571/400 : ℝ) + 2) / 3) / ((571/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0662544896087 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((571/400 : ℝ) + 2) / 3) ≤ (0.13321884378622271233 : ℝ) := by
      have e : (((571/400 : ℝ) + 2) / 3) = 457/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((571/400 : ℝ) + 2) / 3) / ((571/400 : ℝ) + 1) ≤
        (0.13321884378622271233 : ℝ) / ((571/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((571/400 : ℝ) + 2) / 3) / ((571/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.13321884378622271233 : ℝ) / ((571/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.13321884378622271233 : ℝ) / ((571/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.13321884378622271233 : ℝ) / ((571/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.13321884378622271233 : ℝ) / ((571/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0662544896087 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (71/50 : ℝ) (287/200 : ℝ),
      2 * (0.0582541764 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.5721977 : ℝ) ≤ (1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) -
        log (((287/200 : ℝ) + 2) / 3)) := by
      have e : (((287/200 : ℝ) + 2) / 3) = 229/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) -
        log (((287/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((287/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0582541764 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.5721977 : ℝ) / ((287/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0582541764 : ℝ) ≤ ((1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) -
        log (((287/200 : ℝ) + 2) / 3)) / ((287/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0582541764 : ℝ) ≤ (0.5721977 : ℝ) / ((287/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.5721977 : ℝ) / ((287/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) - log (((287/200 : ℝ) + 2) / 3)) /
            ((287/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) -
          log (((287/200 : ℝ) + 2) / 3)) / ((287/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) - log (((287/200 : ℝ) + 2) / 3)) /
            ((287/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((71/50 : ℝ) + 2) * ((71/50 : ℝ) + 1) - log (((287/200 : ℝ) + 2) / 3)) /
            ((287/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (71/50 : ℝ)) (b := (287/200 : ℝ)) (C := (0.0582541764 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (287/200 : ℝ) - (71/50 : ℝ) ≤ (571/400 : ℝ) * log ((287/200 : ℝ) / (71/50 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (71/50 : ℝ)) (b := (287/200 : ℝ)) (m := (571/400 : ℝ))
    (A := (0.0154208505416 : ℝ)) (B := (0.0662544896087 : ℝ)) (C := (0.0582541764 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1377/400 977/400`, the numerator of `sigma0` at the midpoint `577/400` of panel 29. -/
private theorem sigma_p29_lower :
    (0.013607290707 : ℝ) ≤ sigma 3 (1377/400 : ℝ) (977/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1377/400 : ℝ)) (c := (977/400 : ℝ))
    (m := (1777/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1377/400 : ℝ) - 1) = (977/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (977/400 : ℝ)) (m := (1777/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.89302210493480075348 : ℝ) ≤ log (977/400 : ℝ) := by
    have h := (log_enclosure (y := (977/400 : ℝ)) (x := (577/1377 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (977/400 : ℝ) ≤ (0.89302210493480075349 : ℝ) := by
    have h := (log_enclosure (y := (977/400 : ℝ)) (x := (577/1377 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.13758566295256316756 : ℝ) ≤ log (459/400 : ℝ) := by
    have h := (log_enclosure (y := (459/400 : ℝ)) (x := (59/859 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (459/400 : ℝ) ≤ (0.13758566295256316757 : ℝ) := by
    have h := (log_enclosure (y := (459/400 : ℝ)) (x := (59/859 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.89302210493480075348 * 0.13758566295256316756 : ℝ) ≤
      log (977/400 : ℝ) * log (459/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 29 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[287/200, 29/20]`. -/
private theorem fine_pan_29 :
    (0.000085415149 : ℝ) ≤ ∫ t in (287/200 : ℝ)..(29/20 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p29_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (459/400 : ℝ) ≤ (0.13758566295256316757 : ℝ) := by
    have h := (log_enclosure (y := (459/400 : ℝ)) (x := (59/859 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (23/20 : ℝ) ≤ (0.139761942375158698 : ℝ) := by
    have h := (log_enclosure (y := (23/20 : ℝ)) (x := (3/43 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010398707220898602 : ℝ) ≤ log (290/287 : ℝ) := by
    have h := (log_enclosure (y := (290/287 : ℝ)) (x := (3/577 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010398707220898602 : ℝ) ≤ log ((29/20 : ℝ) / (287/200 : ℝ)) := by
    have e : ((29/20 : ℝ) / (287/200 : ℝ)) = 290/287 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0164278432997 : ℝ) ≤ sigma0 (577/400 : ℝ) := by
    have hS' : (0.013607290707 : ℝ) ≤ sigma 3 (577/400 + 2) (577/400 + 1) := by
      simpa only [show (577/400 : ℝ) + 2 = 1377/400 by norm_num,
        show (577/400 : ℝ) + 1 = 977/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((577/400 : ℝ) + 2) / 3) / ((577/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0680060420525 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((577/400 : ℝ) + 2) / 3) ≤ (0.13758566295256316757 : ℝ) := by
      have e : (((577/400 : ℝ) + 2) / 3) = 459/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((577/400 : ℝ) + 2) / 3) / ((577/400 : ℝ) + 1) ≤
        (0.13758566295256316757 : ℝ) / ((577/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((577/400 : ℝ) + 2) / 3) / ((577/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.13758566295256316757 : ℝ) / ((577/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.13758566295256316757 : ℝ) / ((577/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.13758566295256316757 : ℝ) / ((577/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.13758566295256316757 : ℝ) / ((577/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0680060420525 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (287/200 : ℝ) (29/20 : ℝ),
      2 * (0.0572332572 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.56911724 : ℝ) ≤ (1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) -
        log (((29/20 : ℝ) + 2) / 3)) := by
      have e : (((29/20 : ℝ) + 2) / 3) = 23/20 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) -
        log (((29/20 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((29/20 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0572332572 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.56911724 : ℝ) / ((29/20 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0572332572 : ℝ) ≤ ((1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) -
        log (((29/20 : ℝ) + 2) / 3)) / ((29/20 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0572332572 : ℝ) ≤ (0.56911724 : ℝ) / ((29/20 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.56911724 : ℝ) / ((29/20 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) - log (((29/20 : ℝ) + 2) / 3)) /
            ((29/20 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) -
          log (((29/20 : ℝ) + 2) / 3)) / ((29/20 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) - log (((29/20 : ℝ) + 2) / 3)) /
            ((29/20 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((287/200 : ℝ) + 2) * ((287/200 : ℝ) + 1) - log (((29/20 : ℝ) + 2) / 3)) /
            ((29/20 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (287/200 : ℝ)) (b := (29/20 : ℝ)) (C := (0.0572332572 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (29/20 : ℝ) - (287/200 : ℝ) ≤ (577/400 : ℝ) * log ((29/20 : ℝ) / (287/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (287/200 : ℝ)) (b := (29/20 : ℝ)) (m := (577/400 : ℝ))
    (A := (0.0164278432997 : ℝ)) (B := (0.0680060420525 : ℝ)) (C := (0.0572332572 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1383/400 983/400`, the numerator of `sigma0` at the midpoint `583/400` of panel 30. -/
private theorem sigma_p30_lower :
    (0.01446296032 : ℝ) ≤ sigma 3 (1383/400 : ℝ) (983/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1383/400 : ℝ)) (c := (983/400 : ℝ))
    (m := (1783/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1383/400 : ℝ) - 1) = (983/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (983/400 : ℝ)) (m := (1783/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.89914457303918456518 : ℝ) ≤ log (983/400 : ℝ) := by
    have h := (log_enclosure (y := (983/400 : ℝ)) (x := (583/1383 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (983/400 : ℝ) ≤ (0.89914457303918456519 : ℝ) := by
    have h := (log_enclosure (y := (983/400 : ℝ)) (x := (583/1383 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.1419334958886665315 : ℝ) ≤ log (461/400 : ℝ) := by
    have h := (log_enclosure (y := (461/400 : ℝ)) (x := (61/861 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (461/400 : ℝ) ≤ (0.14193349588866653151 : ℝ) := by
    have h := (log_enclosure (y := (461/400 : ℝ)) (x := (61/861 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.89914457303918456518 * 0.1419334958886665315 : ℝ) ≤
      log (983/400 : ℝ) * log (461/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 30 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[29/20, 293/200]`. -/
private theorem fine_pan_30 :
    (0.000089851748 : ℝ) ≤ ∫ t in (29/20 : ℝ)..(293/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p30_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (461/400 : ℝ) ≤ (0.14193349588866653151 : ℝ) := by
    have h := (log_enclosure (y := (461/400 : ℝ)) (x := (61/861 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (231/200 : ℝ) ≤ (0.144100343973756864 : ℝ) := by
    have h := (log_enclosure (y := (231/200 : ℝ)) (x := (31/431 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010291686036547594 : ℝ) ≤ log (293/290 : ℝ) := by
    have h := (log_enclosure (y := (293/290 : ℝ)) (x := (3/583 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010291686036547594 : ℝ) ≤ log ((293/200 : ℝ) / (29/20 : ℝ)) := by
    have e : ((293/200 : ℝ) / (29/20 : ℝ)) = 293/290 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0174608782089 : ℝ) ≤ sigma0 (583/400 : ℝ) := by
    have hS' : (0.01446296032 : ℝ) ≤ sigma 3 (583/400 + 2) (583/400 + 1) := by
      simpa only [show (583/400 : ℝ) + 2 = 1383/400 by norm_num,
        show (583/400 : ℝ) + 1 = 983/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((583/400 : ℝ) + 2) / 3) / ((583/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0697268851103 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((583/400 : ℝ) + 2) / 3) ≤ (0.14193349588866653151 : ℝ) := by
      have e : (((583/400 : ℝ) + 2) / 3) = 461/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((583/400 : ℝ) + 2) / 3) / ((583/400 : ℝ) + 1) ≤
        (0.14193349588866653151 : ℝ) / ((583/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((583/400 : ℝ) + 2) / 3) / ((583/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.14193349588866653151 : ℝ) / ((583/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.14193349588866653151 : ℝ) / ((583/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.14193349588866653151 : ℝ) / ((583/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.14193349588866653151 : ℝ) / ((583/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0697268851103 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (29/20 : ℝ) (293/200 : ℝ),
      2 * (0.056233573 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.56604458 : ℝ) ≤ (1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) -
        log (((293/200 : ℝ) + 2) / 3)) := by
      have e : (((293/200 : ℝ) + 2) / 3) = 231/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) -
        log (((293/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((293/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.056233573 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.56604458 : ℝ) / ((293/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.056233573 : ℝ) ≤ ((1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) -
        log (((293/200 : ℝ) + 2) / 3)) / ((293/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.056233573 : ℝ) ≤ (0.56604458 : ℝ) / ((293/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.56604458 : ℝ) / ((293/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) - log (((293/200 : ℝ) + 2) / 3)) /
            ((293/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) -
          log (((293/200 : ℝ) + 2) / 3)) / ((293/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) - log (((293/200 : ℝ) + 2) / 3)) /
            ((293/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((29/20 : ℝ) + 2) * ((29/20 : ℝ) + 1) - log (((293/200 : ℝ) + 2) / 3)) /
            ((293/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (29/20 : ℝ)) (b := (293/200 : ℝ)) (C := (0.056233573 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (293/200 : ℝ) - (29/20 : ℝ) ≤ (583/400 : ℝ) * log ((293/200 : ℝ) / (29/20 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (29/20 : ℝ)) (b := (293/200 : ℝ)) (m := (583/400 : ℝ))
    (A := (0.0174608782089 : ℝ)) (B := (0.0697268851103 : ℝ)) (C := (0.056233573 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1389/400 989/400`, the numerator of `sigma0` at the midpoint `589/400` of panel 31. -/
private theorem sigma_p31_lower :
    (0.015339823255 : ℝ) ≤ sigma 3 (1389/400 : ℝ) (989/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1389/400 : ℝ)) (c := (989/400 : ℝ))
    (m := (1789/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1389/400 : ℝ) - 1) = (989/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (989/400 : ℝ)) (m := (1789/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.9052297845147301274 : ℝ) ≤ log (989/400 : ℝ) := by
    have h := (log_enclosure (y := (989/400 : ℝ)) (x := (589/1389 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (989/400 : ℝ) ≤ (0.90522978451473012741 : ℝ) := by
    have h := (log_enclosure (y := (989/400 : ℝ)) (x := (589/1389 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.1462625069782520872 : ℝ) ≤ log (463/400 : ℝ) := by
    have h := (log_enclosure (y := (463/400 : ℝ)) (x := (63/863 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (463/400 : ℝ) ≤ (0.14626250697825208721 : ℝ) := by
    have h := (log_enclosure (y := (463/400 : ℝ)) (x := (63/863 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.9052297845147301274 * 0.1462625069782520872 : ℝ) ≤
      log (989/400 : ℝ) * log (463/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 31 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[293/200, 37/25]`. -/
private theorem fine_pan_31 :
    (0.000094328282 : ℝ) ≤ ∫ t in (293/200 : ℝ)..(37/25 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p31_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (463/400 : ℝ) ≤ (0.14626250697825208721 : ℝ) := by
    have h := (log_enclosure (y := (463/400 : ℝ)) (x := (63/863 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (29/25 : ℝ) ≤ (0.148420005118273278 : ℝ) := by
    have h := (log_enclosure (y := (29/25 : ℝ)) (x := (2/27 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010186845306993066 : ℝ) ≤ log (296/293 : ℝ) := by
    have h := (log_enclosure (y := (296/293 : ℝ)) (x := (3/589 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010186845306993066 : ℝ) ≤ log ((37/25 : ℝ) / (293/200 : ℝ)) := by
    have e : ((37/25 : ℝ) / (293/200 : ℝ)) = 296/293 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0185194994437 : ℝ) ≤ sigma0 (589/400 : ℝ) := by
    have hS' : (0.015339823255 : ℝ) ≤ sigma 3 (589/400 + 2) (589/400 + 1) := by
      simpa only [show (589/400 : ℝ) + 2 = 1389/400 by norm_num,
        show (589/400 : ℝ) + 1 = 989/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((589/400 : ℝ) + 2) / 3) / ((589/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0714176579652 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((589/400 : ℝ) + 2) / 3) ≤ (0.14626250697825208721 : ℝ) := by
      have e : (((589/400 : ℝ) + 2) / 3) = 463/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((589/400 : ℝ) + 2) / 3) / ((589/400 : ℝ) + 1) ≤
        (0.14626250697825208721 : ℝ) / ((589/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((589/400 : ℝ) + 2) / 3) / ((589/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.14626250697825208721 : ℝ) / ((589/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.14626250697825208721 : ℝ) / ((589/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.14626250697825208721 : ℝ) / ((589/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.14626250697825208721 : ℝ) / ((589/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0714176579652 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (293/200 : ℝ) (37/25 : ℝ),
      2 * (0.0552545776 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.5629797 : ℝ) ≤ (1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) -
        log (((37/25 : ℝ) + 2) / 3)) := by
      have e : (((37/25 : ℝ) + 2) / 3) = 29/25 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) -
        log (((37/25 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((37/25 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0552545776 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.5629797 : ℝ) / ((37/25 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0552545776 : ℝ) ≤ ((1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) -
        log (((37/25 : ℝ) + 2) / 3)) / ((37/25 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0552545776 : ℝ) ≤ (0.5629797 : ℝ) / ((37/25 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.5629797 : ℝ) / ((37/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) - log (((37/25 : ℝ) + 2) / 3)) /
            ((37/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) -
          log (((37/25 : ℝ) + 2) / 3)) / ((37/25 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) - log (((37/25 : ℝ) + 2) / 3)) /
            ((37/25 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((293/200 : ℝ) + 2) * ((293/200 : ℝ) + 1) - log (((37/25 : ℝ) + 2) / 3)) /
            ((37/25 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (293/200 : ℝ)) (b := (37/25 : ℝ)) (C := (0.0552545776 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (37/25 : ℝ) - (293/200 : ℝ) ≤ (589/400 : ℝ) * log ((37/25 : ℝ) / (293/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (293/200 : ℝ)) (b := (37/25 : ℝ)) (m := (589/400 : ℝ))
    (A := (0.0185194994437 : ℝ)) (B := (0.0714176579652 : ℝ)) (C := (0.0552545776 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 279/80 199/80`, the numerator of `sigma0` at the midpoint `119/80` of panel 32. -/
private theorem sigma_p32_lower :
    (0.016237509784 : ℝ) ≤ sigma 3 (279/80 : ℝ) (199/80 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (279/80 : ℝ)) (c := (199/80 : ℝ))
    (m := (359/160 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((279/80 : ℝ) - 1) = (199/80 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (199/80 : ℝ)) (m := (359/160 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.91127819005061078314 : ℝ) ≤ log (199/80 : ℝ) := by
    have h := (log_enclosure (y := (199/80 : ℝ)) (x := (119/279 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (199/80 : ℝ) ≤ (0.91127819005061078315 : ℝ) := by
    have h := (log_enclosure (y := (199/80 : ℝ)) (x := (119/279 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.15057285847937432505 : ℝ) ≤ log (93/80 : ℝ) := by
    have h := (log_enclosure (y := (93/80 : ℝ)) (x := (13/173 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (93/80 : ℝ) ≤ (0.15057285847937432506 : ℝ) := by
    have h := (log_enclosure (y := (93/80 : ℝ)) (x := (13/173 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.91127819005061078314 * 0.15057285847937432505 : ℝ) ≤
      log (199/80 : ℝ) * log (93/80 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 32 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[37/25, 299/200]`. -/
private theorem fine_pan_32 :
    (0.000098841295 : ℝ) ≤ ∫ t in (37/25 : ℝ)..(299/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p32_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (93/80 : ℝ) ≤ (0.15057285847937432506 : ℝ) := by
    have h := (log_enclosure (y := (93/80 : ℝ)) (x := (13/173 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (233/200 : ℝ) ≤ (0.152721087017663888 : ℝ) := by
    have h := (log_enclosure (y := (233/200 : ℝ)) (x := (33/433 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.010084119066626054 : ℝ) ≤ log (299/296 : ℝ) := by
    have h := (log_enclosure (y := (299/296 : ℝ)) (x := (3/595 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.010084119066626054 : ℝ) ≤ log ((299/200 : ℝ) / (37/25 : ℝ)) := by
    have e : ((299/200 : ℝ) / (37/25 : ℝ)) = 299/296 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0196032606382 : ℝ) ≤ sigma0 (119/80 : ℝ) := by
    have hS' : (0.016237509784 : ℝ) ≤ sigma 3 (119/80 + 2) (119/80 + 1) := by
      simpa only [show (119/80 : ℝ) + 2 = 279/80 by norm_num,
        show (119/80 : ℝ) + 1 = 199/80 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((119/80 : ℝ) + 2) / 3) / ((119/80 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0730789833508 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((119/80 : ℝ) + 2) / 3) ≤ (0.15057285847937432506 : ℝ) := by
      have e : (((119/80 : ℝ) + 2) / 3) = 93/80 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((119/80 : ℝ) + 2) / 3) / ((119/80 : ℝ) + 1) ≤
        (0.15057285847937432506 : ℝ) / ((119/80 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((119/80 : ℝ) + 2) / 3) / ((119/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.15057285847937432506 : ℝ) / ((119/80 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.15057285847937432506 : ℝ) / ((119/80 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.15057285847937432506 : ℝ) / ((119/80 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.15057285847937432506 : ℝ) / ((119/80 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0730789833508 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (37/25 : ℝ) (299/200 : ℝ),
      2 * (0.0542957429 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.55992259 : ℝ) ≤ (1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) -
        log (((299/200 : ℝ) + 2) / 3)) := by
      have e : (((299/200 : ℝ) + 2) / 3) = 233/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) -
        log (((299/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((299/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0542957429 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.55992259 : ℝ) / ((299/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0542957429 : ℝ) ≤ ((1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) -
        log (((299/200 : ℝ) + 2) / 3)) / ((299/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0542957429 : ℝ) ≤ (0.55992259 : ℝ) / ((299/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.55992259 : ℝ) / ((299/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) - log (((299/200 : ℝ) + 2) / 3)) /
            ((299/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) -
          log (((299/200 : ℝ) + 2) / 3)) / ((299/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) - log (((299/200 : ℝ) + 2) / 3)) /
            ((299/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((37/25 : ℝ) + 2) * ((37/25 : ℝ) + 1) - log (((299/200 : ℝ) + 2) / 3)) /
            ((299/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (37/25 : ℝ)) (b := (299/200 : ℝ)) (C := (0.0542957429 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (299/200 : ℝ) - (37/25 : ℝ) ≤ (119/80 : ℝ) * log ((299/200 : ℝ) / (37/25 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (37/25 : ℝ)) (b := (299/200 : ℝ)) (m := (119/80 : ℝ))
    (A := (0.0196032606382 : ℝ)) (B := (0.0730789833508 : ℝ)) (C := (0.0542957429 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1401/400 1001/400`, the numerator of `sigma0` at the midpoint `601/400` of panel 33. -/
private theorem sigma_p33_lower :
    (0.017155657821 : ℝ) ≤ sigma 3 (1401/400 : ℝ) (1001/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1401/400 : ℝ)) (c := (1001/400 : ℝ))
    (m := (1801/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1401/400 : ℝ) - 1) = (1001/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (1001/400 : ℝ)) (m := (1801/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.91729023220723859835 : ℝ) ≤ log (1001/400 : ℝ) := by
    have h := (log_enclosure (y := (1001/400 : ℝ)) (x := (601/1401 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (1001/400 : ℝ) ≤ (0.91729023220723859836 : ℝ) := by
    have h := (log_enclosure (y := (1001/400 : ℝ)) (x := (601/1401 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 30).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.15486471056091532465 : ℝ) ≤ log (467/400 : ℝ) := by
    have h := (log_enclosure (y := (467/400 : ℝ)) (x := (67/867 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (467/400 : ℝ) ≤ (0.15486471056091532466 : ℝ) := by
    have h := (log_enclosure (y := (467/400 : ℝ)) (x := (67/867 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.91729023220723859835 * 0.15486471056091532465 : ℝ) ≤
      log (1001/400 : ℝ) * log (467/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 33 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[299/200, 151/100]`. -/
private theorem fine_pan_33 :
    (0.00010338751 : ℝ) ≤ ∫ t in (299/200 : ℝ)..(151/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p33_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (467/400 : ℝ) ≤ (0.15486471056091532466 : ℝ) := by
    have h := (log_enclosure (y := (467/400 : ℝ)) (x := (67/867 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (117/100 : ℝ) ≤ (0.157003748809664751 : ℝ) := by
    have h := (log_enclosure (y := (117/100 : ℝ)) (x := (17/217 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009983443984183211 : ℝ) ≤ log (302/299 : ℝ) := by
    have h := (log_enclosure (y := (302/299 : ℝ)) (x := (3/601 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009983443984183211 : ℝ) ≤ log ((151/100 : ℝ) / (299/200 : ℝ)) := by
    have e : ((151/100 : ℝ) / (299/200 : ℝ)) = 302/299 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0207117246523 : ℝ) ≤ sigma0 (601/400 : ℝ) := by
    have hS' : (0.017155657821 : ℝ) ≤ sigma 3 (601/400 + 2) (601/400 + 1) := by
      simpa only [show (601/400 : ℝ) + 2 = 1401/400 by norm_num,
        show (601/400 : ℝ) + 1 = 1001/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((601/400 : ℝ) + 2) / 3) / ((601/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0747114680626 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((601/400 : ℝ) + 2) / 3) ≤ (0.15486471056091532466 : ℝ) := by
      have e : (((601/400 : ℝ) + 2) / 3) = 467/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((601/400 : ℝ) + 2) / 3) / ((601/400 : ℝ) + 1) ≤
        (0.15486471056091532466 : ℝ) / ((601/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((601/400 : ℝ) + 2) / 3) / ((601/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.15486471056091532466 : ℝ) / ((601/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.15486471056091532466 : ℝ) / ((601/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.15486471056091532466 : ℝ) / ((601/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.15486471056091532466 : ℝ) / ((601/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0747114680626 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (299/200 : ℝ) (151/100 : ℝ),
      2 * (0.0533565539 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.55687321 : ℝ) ≤ (1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) -
        log (((151/100 : ℝ) + 2) / 3)) := by
      have e : (((151/100 : ℝ) + 2) / 3) = 117/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) -
        log (((151/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((151/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0533565539 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.55687321 : ℝ) / ((151/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0533565539 : ℝ) ≤ ((1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) -
        log (((151/100 : ℝ) + 2) / 3)) / ((151/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0533565539 : ℝ) ≤ (0.55687321 : ℝ) / ((151/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.55687321 : ℝ) / ((151/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) - log (((151/100 : ℝ) + 2) / 3)) /
            ((151/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) -
          log (((151/100 : ℝ) + 2) / 3)) / ((151/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) - log (((151/100 : ℝ) + 2) / 3)) /
            ((151/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((299/200 : ℝ) + 2) * ((299/200 : ℝ) + 1) - log (((151/100 : ℝ) + 2) / 3)) /
            ((151/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (299/200 : ℝ)) (b := (151/100 : ℝ)) (C := (0.0533565539 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (151/100 : ℝ) - (299/200 : ℝ) ≤ (601/400 : ℝ) * log ((151/100 : ℝ) / (299/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (299/200 : ℝ)) (b := (151/100 : ℝ)) (m := (601/400 : ℝ))
    (A := (0.0207117246523 : ℝ)) (B := (0.0747114680626 : ℝ)) (C := (0.0533565539 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1407/400 1007/400`, the numerator of `sigma0` at the midpoint `607/400` of panel 34. -/
private theorem sigma_p34_lower :
    (0.018093912718 : ℝ) ≤ sigma 3 (1407/400 : ℝ) (1007/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1407/400 : ℝ)) (c := (1007/400 : ℝ))
    (m := (1807/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1407/400 : ℝ) - 1) = (1007/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (1007/400 : ℝ)) (m := (1807/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.92326634561058030728 : ℝ) ≤ log (1007/400 : ℝ) := by
    have h := (log_enclosure (y := (1007/400 : ℝ)) (x := (607/1407 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (1007/400 : ℝ) ≤ (0.92326634561058030729 : ℝ) := by
    have h := (log_enclosure (y := (1007/400 : ℝ)) (x := (607/1407 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.1591382213382973779 : ℝ) ≤ log (469/400 : ℝ) := by
    have h := (log_enclosure (y := (469/400 : ℝ)) (x := (69/869 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (469/400 : ℝ) ≤ (0.15913822133829737791 : ℝ) := by
    have h := (log_enclosure (y := (469/400 : ℝ)) (x := (69/869 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.92326634561058030728 * 0.1591382213382973779 : ℝ) ≤
      log (1007/400 : ℝ) * log (469/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 34 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[151/100, 61/40]`. -/
private theorem fine_pan_34 :
    (0.00010796382 : ℝ) ≤ ∫ t in (151/100 : ℝ)..(61/40 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p34_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (469/400 : ℝ) ≤ (0.15913822133829737791 : ℝ) := by
    have h := (log_enclosure (y := (469/400 : ℝ)) (x := (69/869 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (47/40 : ℝ) ≤ (0.161268147596122284 : ℝ) := by
    have h := (log_enclosure (y := (47/40 : ℝ)) (x := (7/87 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009884759232541985 : ℝ) ≤ log (305/302 : ℝ) := by
    have h := (log_enclosure (y := (305/302 : ℝ)) (x := (3/607 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009884759232541985 : ℝ) ≤ log ((61/40 : ℝ) / (151/100 : ℝ)) := by
    have e : ((61/40 : ℝ) / (151/100 : ℝ)) = 305/302 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0218444633257 : ℝ) ≤ sigma0 (607/400 : ℝ) := by
    have hS' : (0.018093912718 : ℝ) ≤ sigma 3 (607/400 + 2) (607/400 + 1) := by
      simpa only [show (607/400 : ℝ) + 2 = 1407/400 by norm_num,
        show (607/400 : ℝ) + 1 = 1007/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((607/400 : ℝ) + 2) / 3) / ((607/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0763157034492 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((607/400 : ℝ) + 2) / 3) ≤ (0.15913822133829737791 : ℝ) := by
      have e : (((607/400 : ℝ) + 2) / 3) = 469/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((607/400 : ℝ) + 2) / 3) / ((607/400 : ℝ) + 1) ≤
        (0.15913822133829737791 : ℝ) / ((607/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((607/400 : ℝ) + 2) / 3) / ((607/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.15913822133829737791 : ℝ) / ((607/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.15913822133829737791 : ℝ) / ((607/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.15913822133829737791 : ℝ) / ((607/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.15913822133829737791 : ℝ) / ((607/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0763157034492 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (151/100 : ℝ) (61/40 : ℝ),
      2 * (0.0524365156 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.55383156 : ℝ) ≤ (1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) -
        log (((61/40 : ℝ) + 2) / 3)) := by
      have e : (((61/40 : ℝ) + 2) / 3) = 47/40 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) -
        log (((61/40 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((61/40 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0524365156 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.55383156 : ℝ) / ((61/40 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0524365156 : ℝ) ≤ ((1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) -
        log (((61/40 : ℝ) + 2) / 3)) / ((61/40 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0524365156 : ℝ) ≤ (0.55383156 : ℝ) / ((61/40 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.55383156 : ℝ) / ((61/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) - log (((61/40 : ℝ) + 2) / 3)) /
            ((61/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) -
          log (((61/40 : ℝ) + 2) / 3)) / ((61/40 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) - log (((61/40 : ℝ) + 2) / 3)) /
            ((61/40 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((151/100 : ℝ) + 2) * ((151/100 : ℝ) + 1) - log (((61/40 : ℝ) + 2) / 3)) /
            ((61/40 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (151/100 : ℝ)) (b := (61/40 : ℝ)) (C := (0.0524365156 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (61/40 : ℝ) - (151/100 : ℝ) ≤ (607/400 : ℝ) * log ((61/40 : ℝ) / (151/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (151/100 : ℝ)) (b := (61/40 : ℝ)) (m := (607/400 : ℝ))
    (A := (0.0218444633257 : ℝ)) (B := (0.0763157034492 : ℝ)) (C := (0.0524365156 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1413/400 1013/400`, the numerator of `sigma0` at the midpoint `613/400` of panel 35. -/
private theorem sigma_p35_lower :
    (0.019051927084 : ℝ) ≤ sigma 3 (1413/400 : ℝ) (1013/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1413/400 : ℝ)) (c := (1013/400 : ℝ))
    (m := (1813/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1413/400 : ℝ) - 1) = (1013/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (1013/400 : ℝ)) (m := (1813/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.92920695714070139362 : ℝ) ≤ log (1013/400 : ℝ) := by
    have h := (log_enclosure (y := (1013/400 : ℝ)) (x := (613/1413 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (1013/400 : ℝ) ≤ (0.92920695714070139363 : ℝ) := by
    have h := (log_enclosure (y := (1013/400 : ℝ)) (x := (613/1413 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.16339354690843576194 : ℝ) ≤ log (471/400 : ℝ) := by
    have h := (log_enclosure (y := (471/400 : ℝ)) (x := (71/871 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (471/400 : ℝ) ≤ (0.16339354690843576195 : ℝ) := by
    have h := (log_enclosure (y := (471/400 : ℝ)) (x := (71/871 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.92920695714070139362 * 0.16339354690843576194 : ℝ) ≤
      log (1013/400 : ℝ) * log (471/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 35 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[61/40, 77/50]`. -/
private theorem fine_pan_35 :
    (0.00011256731 : ℝ) ≤ ∫ t in (61/40 : ℝ)..(77/50 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p35_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (471/400 : ℝ) ≤ (0.16339354690843576195 : ℝ) := by
    have h := (log_enclosure (y := (471/400 : ℝ)) (x := (71/871 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (59/50 : ℝ) ≤ (0.165514438477573393 : ℝ) := by
    have h := (log_enclosure (y := (59/50 : ℝ)) (x := (9/109 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009788006366162844 : ℝ) ≤ log (308/305 : ℝ) := by
    have h := (log_enclosure (y := (308/305 : ℝ)) (x := (3/613 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009788006366162844 : ℝ) ≤ log ((77/50 : ℝ) / (61/40 : ℝ)) := by
    have e : ((77/50 : ℝ) / (61/40 : ℝ)) = 308/305 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0230010572592 : ℝ) ≤ sigma0 (613/400 : ℝ) := by
    have hS' : (0.019051927084 : ℝ) ≤ sigma 3 (613/400 + 2) (613/400 + 1) := by
      simpa only [show (613/400 : ℝ) + 2 = 1413/400 by norm_num,
        show (613/400 : ℝ) + 1 = 1013/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((613/400 : ℝ) + 2) / 3) / ((613/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0778922658869 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((613/400 : ℝ) + 2) / 3) ≤ (0.16339354690843576195 : ℝ) := by
      have e : (((613/400 : ℝ) + 2) / 3) = 471/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((613/400 : ℝ) + 2) / 3) / ((613/400 : ℝ) + 1) ≤
        (0.16339354690843576195 : ℝ) / ((613/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((613/400 : ℝ) + 2) / 3) / ((613/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.16339354690843576195 : ℝ) / ((613/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.16339354690843576195 : ℝ) / ((613/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.16339354690843576195 : ℝ) / ((613/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.16339354690843576195 : ℝ) / ((613/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0778922658869 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (61/40 : ℝ) (77/50 : ℝ),
      2 * (0.0515351452 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.55079761 : ℝ) ≤ (1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) -
        log (((77/50 : ℝ) + 2) / 3)) := by
      have e : (((77/50 : ℝ) + 2) / 3) = 59/50 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) -
        log (((77/50 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((77/50 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0515351452 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.55079761 : ℝ) / ((77/50 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0515351452 : ℝ) ≤ ((1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) -
        log (((77/50 : ℝ) + 2) / 3)) / ((77/50 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0515351452 : ℝ) ≤ (0.55079761 : ℝ) / ((77/50 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.55079761 : ℝ) / ((77/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) - log (((77/50 : ℝ) + 2) / 3)) /
            ((77/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) -
          log (((77/50 : ℝ) + 2) / 3)) / ((77/50 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) - log (((77/50 : ℝ) + 2) / 3)) /
            ((77/50 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((61/40 : ℝ) + 2) * ((61/40 : ℝ) + 1) - log (((77/50 : ℝ) + 2) / 3)) /
            ((77/50 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (61/40 : ℝ)) (b := (77/50 : ℝ)) (C := (0.0515351452 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (77/50 : ℝ) - (61/40 : ℝ) ≤ (613/400 : ℝ) * log ((77/50 : ℝ) / (61/40 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (61/40 : ℝ)) (b := (77/50 : ℝ)) (m := (613/400 : ℝ))
    (A := (0.0230010572592 : ℝ)) (B := (0.0778922658869 : ℝ)) (C := (0.0515351452 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1419/400 1019/400`, the numerator of `sigma0` at the midpoint `619/400` of panel 36. -/
private theorem sigma_p36_lower :
    (0.020029360596 : ℝ) ≤ sigma 3 (1419/400 : ℝ) (1019/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1419/400 : ℝ)) (c := (1019/400 : ℝ))
    (m := (1819/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1419/400 : ℝ) - 1) = (1019/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (1019/400 : ℝ)) (m := (1819/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.93511248611474282661 : ℝ) ≤ log (1019/400 : ℝ) := by
    have h := (log_enclosure (y := (1019/400 : ℝ)) (x := (619/1419 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (1019/400 : ℝ) ≤ (0.93511248611474282662 : ℝ) := by
    have h := (log_enclosure (y := (1019/400 : ℝ)) (x := (619/1419 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.16763084138395098066 : ℝ) ≤ log (473/400 : ℝ) := by
    have h := (log_enclosure (y := (473/400 : ℝ)) (x := (73/873 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (473/400 : ℝ) ≤ (0.16763084138395098067 : ℝ) := by
    have h := (log_enclosure (y := (473/400 : ℝ)) (x := (73/873 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.93511248611474282661 * 0.16763084138395098066 : ℝ) ≤
      log (1019/400 : ℝ) * log (473/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 36 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[77/50, 311/200]`. -/
private theorem fine_pan_36 :
    (0.00011719517 : ℝ) ≤ ∫ t in (77/50 : ℝ)..(311/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p36_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (473/400 : ℝ) ≤ (0.16763084138395098067 : ℝ) := by
    have h := (log_enclosure (y := (473/400 : ℝ)) (x := (73/873 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (237/200 : ℝ) ≤ (0.169742774587094509 : ℝ) := by
    have h := (log_enclosure (y := (237/200 : ℝ)) (x := (37/437 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 9).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009693129205659666 : ℝ) ≤ log (311/308 : ℝ) := by
    have h := (log_enclosure (y := (311/308 : ℝ)) (x := (3/619 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009693129205659666 : ℝ) ≤ log ((311/200 : ℝ) / (77/50 : ℝ)) := by
    have e : ((311/200 : ℝ) / (77/50 : ℝ)) = 311/308 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.024181095587 : ℝ) ≤ sigma0 (619/400 : ℝ) := by
    have hS' : (0.020029360596 : ℝ) ≤ sigma 3 (619/400 + 2) (619/400 + 1) := by
      simpa only [show (619/400 : ℝ) + 2 = 1419/400 by norm_num,
        show (619/400 : ℝ) + 1 = 1019/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((619/400 : ℝ) + 2) / 3) / ((619/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0794417172362 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((619/400 : ℝ) + 2) / 3) ≤ (0.16763084138395098067 : ℝ) := by
      have e : (((619/400 : ℝ) + 2) / 3) = 473/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((619/400 : ℝ) + 2) / 3) / ((619/400 : ℝ) + 1) ≤
        (0.16763084138395098067 : ℝ) / ((619/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((619/400 : ℝ) + 2) / 3) / ((619/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.16763084138395098067 : ℝ) / ((619/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.16763084138395098067 : ℝ) / ((619/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.16763084138395098067 : ℝ) / ((619/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.16763084138395098067 : ℝ) / ((619/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0794417172362 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (77/50 : ℝ) (311/200 : ℝ),
      2 * (0.0506519753 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.54777134 : ℝ) ≤ (1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) -
        log (((311/200 : ℝ) + 2) / 3)) := by
      have e : (((311/200 : ℝ) + 2) / 3) = 237/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) -
        log (((311/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((311/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0506519753 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.54777134 : ℝ) / ((311/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0506519753 : ℝ) ≤ ((1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) -
        log (((311/200 : ℝ) + 2) / 3)) / ((311/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0506519753 : ℝ) ≤ (0.54777134 : ℝ) / ((311/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.54777134 : ℝ) / ((311/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) - log (((311/200 : ℝ) + 2) / 3)) /
            ((311/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) -
          log (((311/200 : ℝ) + 2) / 3)) / ((311/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) - log (((311/200 : ℝ) + 2) / 3)) /
            ((311/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((77/50 : ℝ) + 2) * ((77/50 : ℝ) + 1) - log (((311/200 : ℝ) + 2) / 3)) /
            ((311/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (77/50 : ℝ)) (b := (311/200 : ℝ)) (C := (0.0506519753 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (311/200 : ℝ) - (77/50 : ℝ) ≤ (619/400 : ℝ) * log ((311/200 : ℝ) / (77/50 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (77/50 : ℝ)) (b := (311/200 : ℝ)) (m := (619/400 : ℝ))
    (A := (0.024181095587 : ℝ)) (B := (0.0794417172362 : ℝ)) (C := (0.0506519753 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 57/16 41/16`, the numerator of `sigma0` at the midpoint `25/16` of panel 37. -/
private theorem sigma_p37_lower :
    (0.021025879824 : ℝ) ≤ sigma 3 (57/16 : ℝ) (41/16 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (57/16 : ℝ)) (c := (41/16 : ℝ))
    (m := (73/32 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((57/16 : ℝ) - 1) = (41/16 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (41/16 : ℝ)) (m := (73/32 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.94098334446452656619 : ℝ) ≤ log (41/16 : ℝ) := by
    have h := (log_enclosure (y := (41/16 : ℝ)) (x := (25/57 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (41/16 : ℝ) ≤ (0.9409833444645265662 : ℝ) := by
    have h := (log_enclosure (y := (41/16 : ℝ)) (x := (25/57 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.17185025692665922234 : ℝ) ≤ log (19/16 : ℝ) := by
    have h := (log_enclosure (y := (19/16 : ℝ)) (x := (3/35 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (19/16 : ℝ) ≤ (0.17185025692665922235 : ℝ) := by
    have h := (log_enclosure (y := (19/16 : ℝ)) (x := (3/35 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.94098334446452656619 * 0.17185025692665922234 : ℝ) ≤
      log (41/16 : ℝ) * log (19/16 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 37 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[311/200, 157/100]`. -/
private theorem fine_pan_37 :
    (0.00012184479 : ℝ) ≤ ∫ t in (311/200 : ℝ)..(157/100 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p37_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (19/16 : ℝ) ≤ (0.17185025692665922235 : ℝ) := by
    have h := (log_enclosure (y := (19/16 : ℝ)) (x := (3/35 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (119/100 : ℝ) ≤ (0.173953307123438018 : ℝ) := by
    have h := (log_enclosure (y := (119/100 : ℝ)) (x := (19/219 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009600073729019232 : ℝ) ≤ log (314/311 : ℝ) := by
    have h := (log_enclosure (y := (314/311 : ℝ)) (x := (3/625 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009600073729019232 : ℝ) ≤ log ((157/100 : ℝ) / (311/200 : ℝ)) := by
    have e : ((157/100 : ℝ) / (311/200 : ℝ)) = 314/311 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0253841757647 : ℝ) ≤ sigma0 (25/16 : ℝ) := by
    have hS' : (0.021025879824 : ℝ) ≤ sigma 3 (25/16 + 2) (25/16 + 1) := by
      simpa only [show (25/16 : ℝ) + 2 = 57/16 by norm_num,
        show (25/16 : ℝ) + 1 = 41/16 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((25/16 : ℝ) + 2) / 3) / ((25/16 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0809646052831 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((25/16 : ℝ) + 2) / 3) ≤ (0.17185025692665922235 : ℝ) := by
      have e : (((25/16 : ℝ) + 2) / 3) = 19/16 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((25/16 : ℝ) + 2) / 3) / ((25/16 : ℝ) + 1) ≤
        (0.17185025692665922235 : ℝ) / ((25/16 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((25/16 : ℝ) + 2) / 3) / ((25/16 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.17185025692665922235 : ℝ) / ((25/16 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.17185025692665922235 : ℝ) / ((25/16 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.17185025692665922235 : ℝ) / ((25/16 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.17185025692665922235 : ℝ) / ((25/16 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0809646052831 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (311/200 : ℝ) (157/100 : ℝ),
      2 * (0.0497865539 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.54475274 : ℝ) ≤ (1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) -
        log (((157/100 : ℝ) + 2) / 3)) := by
      have e : (((157/100 : ℝ) + 2) / 3) = 119/100 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) -
        log (((157/100 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((157/100 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0497865539 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.54475274 : ℝ) / ((157/100 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0497865539 : ℝ) ≤ ((1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) -
        log (((157/100 : ℝ) + 2) / 3)) / ((157/100 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0497865539 : ℝ) ≤ (0.54475274 : ℝ) / ((157/100 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.54475274 : ℝ) / ((157/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) - log (((157/100 : ℝ) + 2) / 3)) /
            ((157/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) -
          log (((157/100 : ℝ) + 2) / 3)) / ((157/100 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) - log (((157/100 : ℝ) + 2) / 3)) /
            ((157/100 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((311/200 : ℝ) + 2) * ((311/200 : ℝ) + 1) - log (((157/100 : ℝ) + 2) / 3)) /
            ((157/100 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (311/200 : ℝ)) (b := (157/100 : ℝ)) (C := (0.0497865539 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (157/100 : ℝ) - (311/200 : ℝ) ≤ (25/16 : ℝ) * log ((157/100 : ℝ) / (311/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (311/200 : ℝ)) (b := (157/100 : ℝ)) (m := (25/16 : ℝ))
    (A := (0.0253841757647 : ℝ)) (B := (0.0809646052831 : ℝ)) (C := (0.0497865539 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1431/400 1031/400`, the numerator of `sigma0` at the midpoint `631/400` of panel 38. -/
private theorem sigma_p38_lower :
    (0.02204115806 : ℝ) ≤ sigma 3 (1431/400 : ℝ) (1031/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1431/400 : ℝ)) (c := (1031/400 : ℝ))
    (m := (1831/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1431/400 : ℝ) - 1) = (1031/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (1031/400 : ℝ)) (m := (1831/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.94681993690897793843 : ℝ) ≤ log (1031/400 : ℝ) := by
    have h := (log_enclosure (y := (1031/400 : ℝ)) (x := (631/1431 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (1031/400 : ℝ) ≤ (0.94681993690897793844 : ℝ) := by
    have h := (log_enclosure (y := (1031/400 : ℝ)) (x := (631/1431 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 31).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.17605194378035923006 : ℝ) ≤ log (477/400 : ℝ) := by
    have h := (log_enclosure (y := (477/400 : ℝ)) (x := (77/877 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 11).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (477/400 : ℝ) ≤ (0.17605194378035923007 : ℝ) := by
    have h := (log_enclosure (y := (477/400 : ℝ)) (x := (77/877 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 11).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.94681993690897793843 * 0.17605194378035923006 : ℝ) ≤
      log (1031/400 : ℝ) * log (477/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 38 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[157/100, 317/200]`. -/
private theorem fine_pan_38 :
    (0.00012651366 : ℝ) ≤ ∫ t in (157/100 : ℝ)..(317/200 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p38_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (477/400 : ℝ) ≤ (0.17605194378035923007 : ℝ) := by
    have h := (log_enclosure (y := (477/400 : ℝ)) (x := (77/877 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 11).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (239/200 : ℝ) ≤ (0.17814618538347399 : ℝ) := by
    have h := (log_enclosure (y := (239/200 : ℝ)) (x := (39/439 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009508787969027247 : ℝ) ≤ log (317/314 : ℝ) := by
    have h := (log_enclosure (y := (317/314 : ℝ)) (x := (3/631 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009508787969027247 : ℝ) ≤ log ((317/200 : ℝ) / (157/100 : ℝ)) := by
    have e : ((317/200 : ℝ) / (157/100 : ℝ)) = 317/314 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0266099033637 : ℝ) ≤ sigma0 (631/400 : ℝ) := by
    have hS' : (0.02204115806 : ℝ) ≤ sigma 3 (631/400 + 2) (631/400 + 1) := by
      simpa only [show (631/400 : ℝ) + 2 = 1431/400 by norm_num,
        show (631/400 : ℝ) + 1 = 1031/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((631/400 : ℝ) + 2) / 3) / ((631/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0824614641635 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((631/400 : ℝ) + 2) / 3) ≤ (0.17605194378035923007 : ℝ) := by
      have e : (((631/400 : ℝ) + 2) / 3) = 477/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((631/400 : ℝ) + 2) / 3) / ((631/400 : ℝ) + 1) ≤
        (0.17605194378035923007 : ℝ) / ((631/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((631/400 : ℝ) + 2) / 3) / ((631/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.17605194378035923007 : ℝ) / ((631/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.17605194378035923007 : ℝ) / ((631/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.17605194378035923007 : ℝ) / ((631/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.17605194378035923007 : ℝ) / ((631/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0824614641635 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (157/100 : ℝ) (317/200 : ℝ),
      2 * (0.0489384387 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.54174176 : ℝ) ≤ (1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) -
        log (((317/200 : ℝ) + 2) / 3)) := by
      have e : (((317/200 : ℝ) + 2) / 3) = 239/200 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) -
        log (((317/200 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((317/200 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.0489384387 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.54174176 : ℝ) / ((317/200 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.0489384387 : ℝ) ≤ ((1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) -
        log (((317/200 : ℝ) + 2) / 3)) / ((317/200 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.0489384387 : ℝ) ≤ (0.54174176 : ℝ) / ((317/200 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.54174176 : ℝ) / ((317/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) - log (((317/200 : ℝ) + 2) / 3)) /
            ((317/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) -
          log (((317/200 : ℝ) + 2) / 3)) / ((317/200 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) - log (((317/200 : ℝ) + 2) / 3)) /
            ((317/200 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((157/100 : ℝ) + 2) * ((157/100 : ℝ) + 1) - log (((317/200 : ℝ) + 2) / 3)) /
            ((317/200 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (157/100 : ℝ)) (b := (317/200 : ℝ)) (C := (0.0489384387 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (317/200 : ℝ) - (157/100 : ℝ) ≤ (631/400 : ℝ) * log ((317/200 : ℝ) / (157/100 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (157/100 : ℝ)) (b := (317/200 : ℝ)) (m := (631/400 : ℝ))
    (A := (0.0266099033637 : ℝ)) (B := (0.0824614641635 : ℝ)) (C := (0.0489384387 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

set_option maxHeartbeats 4000000 in
/-- `sigma 3 1437/400 1037/400`, the numerator of `sigma0` at the midpoint `637/400` of panel 39. -/
private theorem sigma_p39_lower :
    (0.023074875148 : ℝ) ≤ sigma 3 (1437/400 : ℝ) (1037/400 : ℝ) := by
  have hlow := sigma_lower_bound (a := 3) (b := (1437/400 : ℝ)) (c := (1037/400 : ℝ))
    (m := (1837/800 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  simp only [show (3 : ℝ) - 1 = 2 by norm_num,
    show ((1437/400 : ℝ) - 1) = (1037/400 : ℝ) by norm_num] at hlow
  simp only [integral_log_mul_sub_pow (a := 2) (b := (1037/400 : ℝ)) (m := (1837/800 : ℝ))
    (by norm_num) (by norm_num)] at hlow
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hlow
  norm_num [Nat.choose] at hlow
  ring_nf at hlow
  have hL1 : (0.95262266112154534213 : ℝ) ≤ log (1037/400 : ℝ) := by
    have h := (log_enclosure (y := (1037/400 : ℝ)) (x := (637/1437 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 32).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL1u : log (1037/400 : ℝ) ≤ (0.95262266112154534214 : ℝ) := by
    have h := (log_enclosure (y := (1037/400 : ℝ)) (x := (637/1437 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 32).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL2 : (0.18023605030293324824 : ℝ) ≤ log (479/400 : ℝ) := by
    have h := (log_enclosure (y := (479/400 : ℝ)) (x := (79/879 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 11).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL2u : log (479/400 : ℝ) ≤ (0.18023605030293324825 : ℝ) := by
    have h := (log_enclosure (y := (479/400 : ℝ)) (x := (79/879 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 11).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have h2 : (0.69314718055994530941 : ℝ) ≤ log 2 := log_two_deep.1
  have h2u : log 2 ≤ (0.69314718055994530942 : ℝ) := log_two_deep.2
  have hP : (0.95262266112154534213 * 0.18023605030293324824 : ℝ) ≤
      log (1037/400 : ℝ) * log (479/400 : ℝ) := by
    have hm := mul_le_mul hL1 hL2 (by norm_num) (by linarith [hL1])
    linarith [hm]
  linarith [hlow, hP, hL1, hL1u, hL2, hL2u, h2, h2u]

set_option maxHeartbeats 4000000 in
/-- Panel 39 of the fine `[1, 8/5]` quadrature: `∫ sigma0 t/(2t)` over `[317/200, 8/5]`. -/
private theorem fine_pan_39 :
    (0.00013119942 : ℝ) ≤ ∫ t in (317/200 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t) := by
  have hS := sigma_p39_lower
  have hKpos : (0 : ℝ) < 1 - sigma 3 5 4 := by
    linarith [sigma_3_5_4_bounds_exact.2]
  have hKhi : 1 - sigma 3 5 4 ≤ (0.8283065804 : ℝ) := by
    linarith [sigma_3_5_4_lower_deep]
  have hL2u : log (479/400 : ℝ) ≤ (0.18023605030293324825 : ℝ) := by
    have h := (log_enclosure (y := (479/400 : ℝ)) (x := (79/879 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 11).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL3u : log (6/5 : ℝ) ≤ (0.182321556793954627 : ℝ) := by
    have h := (log_enclosure (y := (6/5 : ℝ)) (x := (1/11 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 10).2
    refine le_trans h ?_
    norm_num [Finset.sum_range_succ]
  have hL4 : (0.009419221916491616 : ℝ) ≤ log (320/317 : ℝ) := by
    have h := (log_enclosure (y := (320/317 : ℝ)) (x := (3/637 : ℝ))
      (by norm_num) (by norm_num) (by norm_num) 4).1
    refine le_trans ?_ h
    norm_num [Finset.sum_range_succ]
  have hL4' : (0.009419221916491616 : ℝ) ≤ log ((8/5 : ℝ) / (317/200 : ℝ)) := by
    have e : ((8/5 : ℝ) / (317/200 : ℝ)) = 320/317 := by norm_num
    rw [e]
    exact hL4
  have hA0 : (0.0278578918651 : ℝ) ≤ sigma0 (637/400 : ℝ) := by
    have hS' : (0.023074875148 : ℝ) ≤ sigma 3 (637/400 + 2) (637/400 + 1) := by
      simpa only [show (637/400 : ℝ) + 2 = 1437/400 by norm_num,
        show (637/400 : ℝ) + 1 = 1037/400 by norm_num] using hS
    unfold sigma0
    rw [le_div_iff₀ hKpos]
    nlinarith [hS', hKhi]
  have hB0 : ((log (((637/400 : ℝ) + 2) / 3) / ((637/400 : ℝ) + 1)) /
      (1 - sigma 3 5 4)) ≤ (0.0839328147731 : ℝ) := by
    have hKl : (33132263/40000000 : ℝ) ≤ 1 - sigma 3 5 4 := by
      linarith [sigma_3_5_4_bounds_exact.2]
    have hlog : log (((637/400 : ℝ) + 2) / 3) ≤ (0.18023605030293324825 : ℝ) := by
      have e : (((637/400 : ℝ) + 2) / 3) = 479/400 := by norm_num
      rw [e]
      exact hL2u
    have h1 : log (((637/400 : ℝ) + 2) / 3) / ((637/400 : ℝ) + 1) ≤
        (0.18023605030293324825 : ℝ) / ((637/400 : ℝ) + 1) :=
      div_le_div_of_nonneg_right hlog (by norm_num)
    have h1' : log (((637/400 : ℝ) + 2) / 3) / ((637/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.18023605030293324825 : ℝ) / ((637/400 : ℝ) + 1) / (1 - sigma 3 5 4) :=
      div_le_div_of_nonneg_right h1 hKpos.le
    have h2 : (0.18023605030293324825 : ℝ) / ((637/400 : ℝ) + 1) / (1 - sigma 3 5 4) ≤
        (0.18023605030293324825 : ℝ) / ((637/400 : ℝ) + 1) / (33132263/40000000 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hKl
    have h3 : (0.18023605030293324825 : ℝ) / ((637/400 : ℝ) + 1) / (33132263/40000000 : ℝ) ≤
        (0.0839328147731 : ℝ) := by norm_num
    linarith [h1', h2, h3]
  have hC0 : ∀ s ∈ Set.Icc (317/200 : ℝ) (8/5 : ℝ),
      2 * (0.048107206 : ℝ) ≤ ((1 / (s + 2) * (s + 1) - log ((s + 2) / 3)) / (s + 1) ^ 2) /
        (1 - sigma 3 5 4) := by
    have hKhi' : 1 - sigma 3 5 4 ≤ (165661317/200000000 : ℝ) := by
      linarith [sigma_3_5_4_bounds_exact.1]
    have hX : (0.53873841 : ℝ) ≤ (1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) -
        log (((8/5 : ℝ) + 2) / 3)) := by
      have e : (((8/5 : ℝ) + 2) / 3) = 6/5 := by norm_num
      rw [e]
      linarith [hL3u]
    have hXpos : (0 : ℝ) < (1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) -
        log (((8/5 : ℝ) + 2) / 3)) := by linarith
    have hden : (0 : ℝ) < ((8/5 : ℝ) + 1) ^ 2 := by positivity
    have hval1 : 2 * (0.048107206 : ℝ) * (165661317/200000000 : ℝ) ≤
        (0.53873841 : ℝ) / ((8/5 : ℝ) + 1) ^ 2 := by norm_num
    have hmain : 2 * (0.048107206 : ℝ) ≤ ((1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) -
        log (((8/5 : ℝ) + 2) / 3)) / ((8/5 : ℝ) + 1) ^ 2) / (1 - sigma 3 5 4) := by
      have g1 : 2 * (0.048107206 : ℝ) ≤ (0.53873841 : ℝ) / ((8/5 : ℝ) + 1) ^ 2 /
          (165661317/200000000 : ℝ) := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ))]
        linarith [hval1]
      have gX : (0.53873841 : ℝ) / ((8/5 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) - log (((8/5 : ℝ) + 2) / 3)) /
            ((8/5 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hX hden.le) (by norm_num)
      have hXD : (0 : ℝ) ≤ (1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) -
          log (((8/5 : ℝ) + 2) / 3)) / ((8/5 : ℝ) + 1) ^ 2 :=
        div_nonneg hXpos.le hden.le
      have g4 : (1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) - log (((8/5 : ℝ) + 2) / 3)) /
            ((8/5 : ℝ) + 1) ^ 2 / (165661317/200000000 : ℝ) ≤
          (1 / ((317/200 : ℝ) + 2) * ((317/200 : ℝ) + 1) - log (((8/5 : ℝ) + 2) / 3)) /
            ((8/5 : ℝ) + 1) ^ 2 / (1 - sigma 3 5 4) := by
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < (165661317/200000000 : ℝ)) hKpos]
        exact mul_le_mul_of_nonneg_left hKhi' hXD
      linarith [g1, gX, g4]
    exact sigma0_second_lower (a := (317/200 : ℝ)) (b := (8/5 : ℝ)) (C := (0.048107206 : ℝ))
      (by norm_num) (by norm_num) hXpos hmain
  have hL0 : (8/5 : ℝ) - (317/200 : ℝ) ≤ (637/400 : ℝ) * log ((8/5 : ℝ) / (317/200 : ℝ)) := by
    nlinarith [hL4']
  have h := sigma0_mid_panel (a := (317/200 : ℝ)) (b := (8/5 : ℝ)) (m := (637/400 : ℝ))
    (A := (0.0278578918651 : ℝ)) (B := (0.0839328147731 : ℝ)) (C := (0.048107206 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA0 hB0 hC0 hL0
  norm_num at h
  linarith [h, hL4, hL4']

/-- Twin of `LeanLab.ChenDoubleSieve.Feed1122_Burst9Matrix_entry_5_0_p2_left.leaf_sigma_left`, the
statement that leaf carries as `sorry` on main: `∫ sigma0 t/(2t)` over the left half `[1, 8/5]` of
Wu 2004 display 7.2. Proved here by the forty midpoint panels of width `3/200`, each of which is a
theorem of this module, chained with `intervalIntegral.integral_add_adjacent_intervals`. -/
theorem leaf_sigma_left :
    (0.0021039266 : ℝ) ≤ ∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t) := by
  have st39 : (∫ t in (1 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(317/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (317/200 : ℝ)..(8/5 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (317/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (317/200 : ℝ)) (b := (8/5 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st38 : (∫ t in (1 : ℝ)..(317/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(157/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (157/100 : ℝ)..(317/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (157/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (157/100 : ℝ)) (b := (317/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st37 : (∫ t in (1 : ℝ)..(157/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(311/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (311/200 : ℝ)..(157/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (311/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (311/200 : ℝ)) (b := (157/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st36 : (∫ t in (1 : ℝ)..(311/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(77/50 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (77/50 : ℝ)..(311/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (77/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (77/50 : ℝ)) (b := (311/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st35 : (∫ t in (1 : ℝ)..(77/50 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(61/40 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (61/40 : ℝ)..(77/50 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (61/40 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (61/40 : ℝ)) (b := (77/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st34 : (∫ t in (1 : ℝ)..(61/40 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(151/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (151/100 : ℝ)..(61/40 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (151/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (151/100 : ℝ)) (b := (61/40 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st33 : (∫ t in (1 : ℝ)..(151/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(299/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (299/200 : ℝ)..(151/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (299/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (299/200 : ℝ)) (b := (151/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st32 : (∫ t in (1 : ℝ)..(299/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(37/25 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (37/25 : ℝ)..(299/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (37/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (37/25 : ℝ)) (b := (299/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st31 : (∫ t in (1 : ℝ)..(37/25 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(293/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (293/200 : ℝ)..(37/25 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (293/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (293/200 : ℝ)) (b := (37/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st30 : (∫ t in (1 : ℝ)..(293/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(29/20 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (29/20 : ℝ)..(293/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (29/20 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (29/20 : ℝ)) (b := (293/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st29 : (∫ t in (1 : ℝ)..(29/20 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(287/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (287/200 : ℝ)..(29/20 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (287/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (287/200 : ℝ)) (b := (29/20 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st28 : (∫ t in (1 : ℝ)..(287/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(71/50 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (71/50 : ℝ)..(287/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (71/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (71/50 : ℝ)) (b := (287/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st27 : (∫ t in (1 : ℝ)..(71/50 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(281/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (281/200 : ℝ)..(71/50 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (281/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (281/200 : ℝ)) (b := (71/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st26 : (∫ t in (1 : ℝ)..(281/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(139/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (139/100 : ℝ)..(281/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (139/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (139/100 : ℝ)) (b := (281/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st25 : (∫ t in (1 : ℝ)..(139/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(11/8 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (11/8 : ℝ)..(139/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (11/8 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (11/8 : ℝ)) (b := (139/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st24 : (∫ t in (1 : ℝ)..(11/8 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(34/25 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (34/25 : ℝ)..(11/8 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (34/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (34/25 : ℝ)) (b := (11/8 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st23 : (∫ t in (1 : ℝ)..(34/25 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(269/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (269/200 : ℝ)..(34/25 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (269/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (269/200 : ℝ)) (b := (34/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st22 : (∫ t in (1 : ℝ)..(269/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(133/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (133/100 : ℝ)..(269/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (133/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (133/100 : ℝ)) (b := (269/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st21 : (∫ t in (1 : ℝ)..(133/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(263/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (263/200 : ℝ)..(133/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (263/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (263/200 : ℝ)) (b := (133/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st20 : (∫ t in (1 : ℝ)..(263/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(13/10 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (13/10 : ℝ)..(263/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (13/10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (13/10 : ℝ)) (b := (263/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st19 : (∫ t in (1 : ℝ)..(13/10 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(257/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (257/200 : ℝ)..(13/10 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (257/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (257/200 : ℝ)) (b := (13/10 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st18 : (∫ t in (1 : ℝ)..(257/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(127/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (127/100 : ℝ)..(257/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (127/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (127/100 : ℝ)) (b := (257/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st17 : (∫ t in (1 : ℝ)..(127/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(251/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (251/200 : ℝ)..(127/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (251/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (251/200 : ℝ)) (b := (127/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st16 : (∫ t in (1 : ℝ)..(251/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(31/25 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (31/25 : ℝ)..(251/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (31/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (31/25 : ℝ)) (b := (251/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st15 : (∫ t in (1 : ℝ)..(31/25 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(49/40 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (49/40 : ℝ)..(31/25 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (49/40 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (49/40 : ℝ)) (b := (31/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st14 : (∫ t in (1 : ℝ)..(49/40 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(121/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (121/100 : ℝ)..(49/40 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (121/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (121/100 : ℝ)) (b := (49/40 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st13 : (∫ t in (1 : ℝ)..(121/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(239/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (239/200 : ℝ)..(121/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (239/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (239/200 : ℝ)) (b := (121/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st12 : (∫ t in (1 : ℝ)..(239/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(59/50 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (59/50 : ℝ)..(239/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (59/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (59/50 : ℝ)) (b := (239/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st11 : (∫ t in (1 : ℝ)..(59/50 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(233/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (233/200 : ℝ)..(59/50 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (233/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (233/200 : ℝ)) (b := (59/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st10 : (∫ t in (1 : ℝ)..(233/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(23/20 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (23/20 : ℝ)..(233/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (23/20 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (23/20 : ℝ)) (b := (233/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st9 : (∫ t in (1 : ℝ)..(23/20 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(227/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (227/200 : ℝ)..(23/20 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (227/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (227/200 : ℝ)) (b := (23/20 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st8 : (∫ t in (1 : ℝ)..(227/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(28/25 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (28/25 : ℝ)..(227/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (28/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (28/25 : ℝ)) (b := (227/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st7 : (∫ t in (1 : ℝ)..(28/25 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(221/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (221/200 : ℝ)..(28/25 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (221/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (221/200 : ℝ)) (b := (28/25 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st6 : (∫ t in (1 : ℝ)..(221/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(109/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (109/100 : ℝ)..(221/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (109/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (109/100 : ℝ)) (b := (221/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st5 : (∫ t in (1 : ℝ)..(109/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(43/40 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (43/40 : ℝ)..(109/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (43/40 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (43/40 : ℝ)) (b := (109/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st4 : (∫ t in (1 : ℝ)..(43/40 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(53/50 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (53/50 : ℝ)..(43/40 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (53/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (53/50 : ℝ)) (b := (43/40 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st3 : (∫ t in (1 : ℝ)..(53/50 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(209/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (209/200 : ℝ)..(53/50 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (209/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (209/200 : ℝ)) (b := (53/50 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st2 : (∫ t in (1 : ℝ)..(209/200 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(103/100 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (103/100 : ℝ)..(209/200 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (103/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (103/100 : ℝ)) (b := (209/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  have st1 : (∫ t in (1 : ℝ)..(103/100 : ℝ), sigma0 t / (2 * t)) =
      (∫ t in (1 : ℝ)..(203/200 : ℝ), sigma0 t / (2 * t)) +
        (∫ t in (203/200 : ℝ)..(103/100 : ℝ), sigma0 t / (2 * t)) := by
    exact (intervalIntegral.integral_add_adjacent_intervals
      (sigma0_div_two_integrable_Icc (a := (1 : ℝ)) (b := (203/200 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))
      (sigma0_div_two_integrable_Icc (a := (203/200 : ℝ)) (b := (103/100 : ℝ))
        (by norm_num) (by norm_num) (by norm_num))).symm
  simp only [st39, st38, st37, st36, st35, st34, st33, st32, st31, st30, st29, st28, st27, st26, st25, st24, st23, st22, st21, st20, st19, st18, st17, st16, st15, st14, st13, st12, st11, st10, st9, st8, st7, st6, st5, st4, st3, st2, st1]
  linarith [fine_pan_0, fine_pan_1, fine_pan_2, fine_pan_3, fine_pan_4, fine_pan_5, fine_pan_6, fine_pan_7, fine_pan_8, fine_pan_9, fine_pan_10, fine_pan_11, fine_pan_12, fine_pan_13, fine_pan_14, fine_pan_15, fine_pan_16, fine_pan_17, fine_pan_18, fine_pan_19, fine_pan_20, fine_pan_21, fine_pan_22, fine_pan_23, fine_pan_24, fine_pan_25, fine_pan_26, fine_pan_27, fine_pan_28, fine_pan_29, fine_pan_30, fine_pan_31, fine_pan_32, fine_pan_33, fine_pan_34, fine_pan_35, fine_pan_36, fine_pan_37, fine_pan_38, fine_pan_39]

end LeanLab.task3529
