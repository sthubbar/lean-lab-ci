import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_width
import LeanLab.KumchevLiu2007.BlockSquareCoefficient628
import LeanLab.KumchevLiu2007.Gallagher634
import LeanLab.Linnik.HilbertCosecant

/-!
Auxiliary lemmas for the frequency decomposition of Recut893.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut893

open Filter MeasureTheory Set Task556a
open LeanLab.BHP1997.Gallagher605
open LeanLab.Linnik.U1394Fejer
open LeanLab.PNTPort.LargeSieve (e norm_e)
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section
theorem e_add_neg_eq_two_cos_x4f9 (x : ℝ) :
    e x + e (-x) = ((2 * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  have h := LeanLab.PNTPort.LargeSieve.e_neg x
  rw [h]
  have hz : e x + (starRingEnd ℂ) (e x) = ((2 * (e x).re : ℝ) : ℂ) := Complex.add_conj _
  rw [hz]
  congr 1
  have he : e x = Complex.exp ((((2 * Real.pi * x : ℝ) : ℂ)) * Complex.I) := by
    unfold e
    congr 1
    ring
  rw [he, Complex.exp_ofReal_mul_I_re]

theorem tri_cycle_integral_x4f9 (U y : ℝ) (hU : 0 < U) :
    (∫ s in (-U)..U, (((1 - |s| / U : ℝ) : ℂ) * e (s * y))) =
      ((U * fej (U * y) : ℝ) : ℂ) := by
  let f : ℝ → ℂ := fun s => ((1 - |s| / U : ℝ) : ℂ) * e (s * y)
  have hcont : Continuous f := by
    dsimp [f]
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp
        (continuous_const.sub (continuous_abs.div_const U))
    · unfold e
      fun_prop
  have hsym : (∫ s in (-U)..U, f (-s)) = ∫ s in (-U)..U, f s := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have htwice : (2 : ℂ) * (∫ s in (-U)..U, f s) =
      ∫ s in (-U)..U, (f s + f (-s)) := by
    rw [two_mul]
    nth_rewrite 2 [← hsym]
    exact (intervalIntegral.integral_add (hcont.intervalIntegrable _ _)
      ((hcont.comp continuous_neg).intervalIntegrable _ _)).symm
  have hpt : (∫ s in (-U)..U, (f s + f (-s))) =
      ∫ s in (-U)..U,
        ((2 * ((1 - |s| / U) * Real.cos (2 * Real.pi * (s * y))) : ℝ) : ℂ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hsU : |s| ≤ U := by
      have hsI : s ∈ Set.Icc (-U) U := by
        simpa [uIcc_of_le (by linarith : -U ≤ U)] using hs
      exact abs_le.mpr ⟨hsI.1, hsI.2⟩
    dsimp [f]
    have hneg : |(-s)| = |s| := abs_neg s
    rw [hneg]
    have heq : e (s * y) + e ((-s) * y) =
        ((2 * Real.cos (2 * Real.pi * (s * y)) : ℝ) : ℂ) := by
      have hh := e_add_neg_eq_two_cos_x4f9 (s * y)
      have harg : (-s) * y = -(s * y) := by ring
      rw [harg]
      exact hh
    calc
      ((1 - |s| / U : ℝ) : ℂ) * e (s * y) +
          ((1 - |s| / U : ℝ) : ℂ) * e ((-s) * y)
          = ((1 - |s| / U : ℝ) : ℂ) * (e (s * y) + e ((-s) * y)) := by ring
      _ = ((1 - |s| / U : ℝ) : ℂ) *
            ((2 * Real.cos (2 * Real.pi * (s * y)) : ℝ) : ℂ) := by rw [heq]
      _ = ((2 * ((1 - |s| / U) * Real.cos (2 * Real.pi * (s * y))) : ℝ) : ℂ) := by
            push_cast; ring
  have hGdef : (∫ s in (-U)..U, (1 - |s| / U) * Real.cos (2 * Real.pi * y * s)) =
      LeanLab.Linnik.LiLiuDisplay37.G U (2 * Real.pi * y) := by
    unfold LeanLab.Linnik.LiLiuDisplay37.G
    apply intervalIntegral.integral_congr
    intro s _
    ring_nf
  have hcosint :
      (∫ s in (-U)..U, (1 - |s| / U) * Real.cos (2 * Real.pi * (s * y))) =
        LeanLab.Linnik.LiLiuDisplay37.G U (2 * Real.pi * y) := by
    rw [← hGdef]
    apply intervalIntegral.integral_congr
    intro s _
    ring_nf
  have hGval : LeanLab.Linnik.LiLiuDisplay37.G U (2 * Real.pi * y) = U * fej (U * y) := by
    rcases eq_or_ne y 0 with rfl | hy
    · rw [mul_zero, LeanLab.Linnik.LiLiuDisplay37.G_zero hU]
      simp [fej, e]
    · have hc : 2 * Real.pi * y ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hy
      have hUy : U * y ≠ 0 := mul_ne_zero hU.ne' hy
      rw [LeanLab.Linnik.LiLiuDisplay37.G_eq hU hc, fej_ne hUy]
      have hsin : Real.sin (Real.pi * (U * y)) ^ 2 =
          (1 - Real.cos (2 * Real.pi * y * U)) / 2 := by
        have h := Real.sin_sq_eq_half_sub (Real.pi * (U * y))
        have hcos : Real.cos (2 * (Real.pi * (U * y))) =
            Real.cos (2 * Real.pi * y * U) := by
          congr 1; ring
        rw [h, hcos]
        ring
      rw [hsin]
      field_simp [Real.pi_ne_zero, hU.ne', hy]
  let g : ℝ → ℝ := fun s => 2 * ((1 - |s| / U) * Real.cos (2 * Real.pi * (s * y)))
  have hreal : (∫ s in (-U)..U, g s) = 2 * (U * fej (U * y)) := by
    dsimp [g]
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact hcosint.trans hGval
  have hcomplex_real :
      (∫ s in (-U)..U, (g s : ℂ)) = Complex.ofReal (∫ s in (-U)..U, g s) :=
    intervalIntegral.integral_ofReal
  have hfinal : (2 : ℂ) * (∫ s in (-U)..U, f s) = (2 : ℂ) * ((U * fej (U * y) : ℝ) : ℂ) := by
    have hpt' : (∫ s in (-U)..U, (f s + f (-s))) = ∫ s in (-U)..U, (g s : ℂ) := hpt
    rw [htwice, hpt', hcomplex_real, hreal]
    push_cast
    ring
  exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hfinal

theorem scaled_fej_mass_x4f9 (U : ℝ) (hU : 0 < U) :
    (∫ y : ℝ, U * fej (U * y)) = 1 := by
  have h := MeasureTheory.Measure.integral_comp_mul_left (fun y : ℝ => fej y) U
  have hmul : (∫ y : ℝ, U * fej (U * y)) =
      U * ∫ y : ℝ, fej (U * y) := integral_const_mul U _
  rw [hmul, h, abs_of_pos (inv_pos.mpr hU), integral_fej]
  simp only [smul_eq_mul]
  field_simp [hU.ne']

theorem scaled_fej_tail_x4f9 (U T : ℝ) (hU : 0 < U) (hT : 0 < T) :
    (∫ y in Set.Ioi T, U * fej (U * y)) ≤ 1 / (Real.pi ^ 2 * U * T) := by
  have h := MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ => fej y) T hU
  have hleft : (∫ y in Set.Ioi T, U * fej (U * y)) =
      U * ∫ y in Set.Ioi T, fej (U * y) := integral_const_mul U _
  rw [hleft, h]
  simp only [smul_eq_mul] at *
  have hUT : 0 < U * T := mul_pos hU hT
  have ht := LeanLab.Linnik.U1394Fejer.tail_le hUT
  have h1 : U * (U⁻¹ * ∫ u in Set.Ioi (U * T), fej u) =
      ∫ u in Set.Ioi (U * T), fej u := by
    field_simp [hU.ne']
  rw [h1]
  calc
    (∫ u in Set.Ioi (U * T), fej u) ≤ (Real.pi ^ 2)⁻¹ * (U * T)⁻¹ := ht
    _ = 1 / (Real.pi ^ 2 * U * T) := by
      field_simp [Real.pi_ne_zero, hUT.ne']

theorem scaled_fej_le_x4f9 (U y : ℝ) (hU : 0 < U) :
    0 ≤ U * fej (U * y) ∧ U * fej (U * y) ≤ U ∧
      (y ≠ 0 → U * fej (U * y) ≤ 1 / (Real.pi ^ 2 * U * y ^ 2)) := by
  have h1 : 0 ≤ fej (U * y) := LeanLab.Linnik.U1394Fejer.fej_nonneg _
  have h2 : fej (U * y) ≤ 1 := LeanLab.Linnik.U1394Fejer.fej_le_one _
  refine ⟨mul_nonneg hU.le h1, by
    simpa using mul_le_mul_of_nonneg_left h2 hU.le, ?_⟩
  intro hy
  have hUy : U * y ≠ 0 := mul_ne_zero hU.ne' hy
  have h := LeanLab.Linnik.U1394Fejer.fej_le_inv_sq hUy
  have h' : U * fej (U * y) ≤ U * ((Real.pi ^ 2)⁻¹ * ((U * y) ^ 2)⁻¹) :=
    mul_le_mul_of_nonneg_left h hU.le
  have hsimp : U * ((Real.pi ^ 2)⁻¹ * ((U * y) ^ 2)⁻¹) =
      1 / (Real.pi ^ 2 * U * y ^ 2) := by
    field_simp [hU.ne', hy, Real.pi_ne_zero]
  linarith

theorem scaled_fej_integrable_x4f9 (U : ℝ) (hU : 1 ≤ U) :
    Integrable (fun y : ℝ => U * fej (U * y)) := by
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hcont : Continuous (fun y : ℝ => U * fej (U * y)) := by
    exact continuous_const.mul
      (LeanLab.Linnik.U1394Fejer.continuous_fej.comp
        (continuous_const.mul continuous_id))
  have hfejnonneg : ∀ y : ℝ, 0 ≤ fej (U * y) := fun y =>
    LeanLab.Linnik.U1394Fejer.fej_nonneg _
  have hpoint : ∀ y : ℝ, ‖U * fej (U * y)‖ ≤ (2 * U) * (1 + y ^ 2)⁻¹ := by
    intro y
    have hy0 : 0 ≤ fej (U * y) := hfejnonneg y
    have hnonneg : 0 ≤ U * fej (U * y) := mul_nonneg hU0.le hy0
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    have h1 : fej (U * y) ≤ 2 * (1 + (U * y) ^ 2)⁻¹ :=
      LeanLab.Linnik.U1394Fejer.fej_le_two_div (U * y)
    have h2 : (1 + y ^ 2) ≤ 1 + (U * y) ^ 2 := by
      have hU2 : 1 ≤ U ^ 2 := by nlinarith
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      have : y ^ 2 ≤ U ^ 2 * y ^ 2 := by nlinarith
      have hsq : (U * y) ^ 2 = U ^ 2 * y ^ 2 := by ring
      rw [hsq]
      linarith
    have h3 : (1 + (U * y) ^ 2)⁻¹ ≤ (1 + y ^ 2)⁻¹ :=
      by simpa [one_div] using one_div_le_one_div_of_le (by positivity) h2
    calc
      U * fej (U * y) ≤ U * (2 * (1 + (U * y) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hU0.le
      _ = (2 * U) * (1 + (U * y) ^ 2)⁻¹ := by ring
      _ ≤ (2 * U) * (1 + y ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
  exact (integrable_inv_one_add_sq.const_mul (2 * U)).mono'
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall hpoint)

theorem scaled_fej_even_x4f9 (U y : ℝ) :
    U * fej (U * (-y)) = U * fej (U * y) := by
  rw [show U * (-y) = -(U * y) by ring, LeanLab.Linnik.U1394Fejer.fej_neg]

theorem W_approx_x4f9 (U a b y : ℝ) (hU : 1 ≤ U) (hab : a < b)
    (hL : b - a ≤ 1) :
    let W : ℝ → ℝ := fun y => ∫ x in a..b, U * fej (U * (y - x))
    0 ≤ W y ∧ W y ≤ 1 ∧
      |W y - (if a ≤ y ∧ y ≤ b then (1 : ℝ) else 0)| ≤
        4 / (1 + U * min |y - a| |y - b|) := by
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let K : ℝ → ℝ := fun z => U * fej (U * z)
  have hKnonneg : ∀ z, 0 ≤ K z := fun z =>
    mul_nonneg hU0.le (LeanLab.Linnik.U1394Fejer.fej_nonneg _)
  have hKcont : Continuous K := by
    dsimp [K]
    exact continuous_const.mul
      (LeanLab.Linnik.U1394Fejer.continuous_fej.comp
        (continuous_const.mul continuous_id))
  have hKint : Integrable K := scaled_fej_integrable_x4f9 U hU
  have hKmass : (∫ z : ℝ, K z) = 1 := scaled_fej_mass_x4f9 U hU0
  have hKeven : ∀ z, K (-z) = K z := by
    intro z; dsimp [K]; exact scaled_fej_even_x4f9 U z
  have htail_pos : ∀ d : ℝ, 0 < d → (∫ z in Set.Ioi d, K z) ≤
      1 / (Real.pi ^ 2 * U * d) := by
    intro d hd
    simpa [K] using scaled_fej_tail_x4f9 U d hU0 hd
  have htail_neg : ∀ d : ℝ, 0 < d → (∫ z in Set.Iic (-d), K z) ≤
      1 / (Real.pi ^ 2 * U * d) := by
    intro d hd
    have h := integral_comp_neg_Iic (-d) K
    have heq : (∫ z in Set.Iic (-d), K (-z)) = ∫ z in Set.Iic (-d), K z := by
      apply setIntegral_congr_fun measurableSet_Iic
      intro z hz
      exact hKeven z
    rw [heq] at h
    rw [h]
    simpa using htail_pos d hd
  let W : ℝ → ℝ := fun y => ∫ x in a..b, U * fej (U * (y - x))
  have hWsub : ∀ y, W y = ∫ z in (y - b)..(y - a), K z := by
    intro y
    dsimp [W, K]
    rw [intervalIntegral.integral_comp_sub_left (fun z : ℝ => U * fej (U * z)) y]
  have hWnonneg : 0 ≤ W y := by
    rw [hWsub y]
    exact intervalIntegral.integral_nonneg (by linarith) (fun z _ => hKnonneg z)
  have hWle : W y ≤ 1 := by
    rw [hWsub y, intervalIntegral.integral_of_le (by linarith : y - b ≤ y - a)]
    calc
      (∫ z in Set.Ioc (y - b) (y - a), K z) ≤ ∫ z : ℝ, K z := by
        exact setIntegral_le_integral hKint (Filter.Eventually.of_forall fun z => hKnonneg z)
      _ = 1 := hKmass
  have hWfull : (∫ z in Set.Iic (y - b), K z) + W y +
      (∫ z in Set.Ioi (y - a), K z) = 1 := by
    have h1 := intervalIntegral.integral_Iic_add_Ioi (μ := volume) (b := y - a)
      (f := K) hKint.integrableOn hKint.integrableOn
    have h2 := intervalIntegral.integral_Iic_sub_Iic (μ := volume)
      (f := K) (a := y - b) (b := y - a) hKint.integrableOn hKint.integrableOn
    have hmid : (∫ z in Set.Ioc (y - b) (y - a), K z) = W y := by
      rw [hWsub y, intervalIntegral.integral_of_le (by linarith : y - b ≤ y - a)]
    have h2' : (∫ z in Set.Ioc (y - b) (y - a), K z) =
        (∫ z in Set.Iic (y - a), K z) - (∫ z in Set.Iic (y - b), K z) := by
      have h2'' := h2
      rw [intervalIntegral.integral_of_le (by linarith : y - b ≤ y - a)] at h2''
      exact h2''.symm
    have h3 : (∫ z in Set.Iic (y - a), K z) =
        (∫ z in Set.Iic (y - b), K z) + W y := by
      rw [← hmid]
      linarith [h2']
    rw [← h3, h1, hKmass]
  refine ⟨hWnonneg, hWle, ?_⟩
  -- pointwise difference bound
  by_cases hya : y < a
  · have hnot : ¬ (a ≤ y ∧ y ≤ b) := by intro h; linarith [h.1]
    rw [if_neg hnot, sub_zero, abs_of_nonneg hWnonneg]
    let d := a - y
    have hd : 0 < d := by change 0 < a - y; linarith
    have hmin : min |y - a| |y - b| = d := by
      have h1 : |y - a| = d := by
        rw [abs_of_neg (by change y - a < 0; linarith)]
        change -(y - a) = a - y; ring
      have h2 : |y - b| = b - y := by
        rw [abs_of_neg (by linarith)]; ring
      rw [h1, h2]
      apply min_eq_left
      change a - y ≤ b - y
      linarith
    rw [hmin]
    have hsubset : Set.Ioc (y - b) (y - a) ⊆ Set.Iic (-d) := by
      intro z hz
      have hza : z ≤ y - a := hz.2
      change z ≤ -(a - y)
      linarith
    have hseg : W y ≤ ∫ z in Set.Iic (-d), K z := by
      rw [hWsub y, intervalIntegral.integral_of_le (by linarith : y - b ≤ y - a)]
      exact setIntegral_mono_set (hKint.integrableOn (s := Set.Iic (-d)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
          exact hKnonneg z)
        (Filter.Eventually.of_forall hsubset)
    have htaild : W y ≤ 1 / (Real.pi ^ 2 * U * d) := hseg.trans (htail_neg d hd)
    by_cases hUd : U * d ≤ 1
    · have rhspos : 1 ≤ 4 / (1 + U * d) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith
      exact hWle.trans rhspos
    · have hUd1 : 1 ≤ U * d := le_of_not_ge hUd
      have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have htail2 : 1 / (Real.pi ^ 2 * U * d) ≤ 1 / (U * d) := by
        exact one_div_le_one_div_of_le (by positivity)
          (by nlinarith [hpi2, hU0, hd.le])
      have hcmp : 1 / (U * d) ≤ 4 / (1 + U * d) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact htaild.trans (htail2.trans hcmp)
  · by_cases hyb : b < y
    · have hnot : ¬ (a ≤ y ∧ y ≤ b) := by intro h; linarith [h.2]
      rw [if_neg hnot, sub_zero, abs_of_nonneg hWnonneg]
      let d := y - b
      have hd : 0 < d := by change 0 < y - b; linarith
      have hmin : min |y - a| |y - b| = d := by
        have h1 : |y - b| = d := by
          rw [abs_of_pos (by change 0 < y - b; linarith)]
        have h2 : |y - a| = y - a := by
          rw [abs_of_pos (by linarith)]
        rw [h1, h2]
        apply min_eq_right
        change y - b ≤ y - a
        linarith
      rw [hmin]
      have hsubset : Set.Ioc (y - b) (y - a) ⊆ Set.Ioi d := by
        intro z hz
        have hzb : y - b < z := hz.1
        change y - b < z
        linarith
      have hseg : W y ≤ ∫ z in Set.Ioi d, K z := by
        rw [hWsub y, intervalIntegral.integral_of_le (by linarith : y - b ≤ y - a)]
        exact setIntegral_mono_set (hKint.integrableOn (s := Set.Ioi d))
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            exact hKnonneg z)
          (Filter.Eventually.of_forall hsubset)
      have htaild : W y ≤ 1 / (Real.pi ^ 2 * U * d) := hseg.trans (htail_pos d hd)
      by_cases hUd : U * d ≤ 1
      · have rhspos : 1 ≤ 4 / (1 + U * d) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        exact hWle.trans rhspos
      · have hUd1 : 1 ≤ U * d := le_of_not_ge hUd
        have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have htail2 : 1 / (Real.pi ^ 2 * U * d) ≤ 1 / (U * d) := by
          exact one_div_le_one_div_of_le (by positivity)
            (by nlinarith [hpi2, hU0, hd.le])
        have hcmp : 1 / (U * d) ≤ 4 / (1 + U * d) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        exact htaild.trans (htail2.trans hcmp)
    · -- a ≤ y ≤ b
      have hyin : a ≤ y ∧ y ≤ b := ⟨le_of_not_gt hya, le_of_not_gt hyb⟩
      rw [if_pos hyin]
      have hd1 : 0 ≤ y - a := by linarith
      have hd2 : 0 ≤ b - y := by linarith
      have hmin_eq : min |y - a| |y - b| = min (y - a) (b - y) := by
        have h1 : |y - a| = y - a := abs_of_nonneg (by linarith)
        have h2 : |y - b| = b - y := by rw [abs_sub_comm, abs_of_nonneg hd2]
        rw [h1, h2]
      rw [hmin_eq]
      have hdiffeq : 1 - W y =
          (∫ z in Set.Iic (y - b), K z) + (∫ z in Set.Ioi (y - a), K z) := by
        linarith [hWfull]
      have hW1 : W y ≤ 1 := hWle
      rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ 1 - W y)]
      by_cases hmin0 : min (y - a) (b - y) = 0
      · have hle1 : 1 - W y ≤ 1 := by linarith
        rw [hmin0, mul_zero, add_zero]
        norm_num
        linarith
      · have hminpos : 0 < min (y - a) (b - y) :=
          lt_of_le_of_ne (le_min hd1 hd2) (Ne.symm hmin0)
        have hd1pos : 0 < y - a := lt_of_lt_of_le hminpos (min_le_left _ _)
        have hd2pos : 0 < b - y := lt_of_lt_of_le hminpos (min_le_right _ _)
        have hLtail : (∫ z in Set.Iic (y - b), K z) ≤
            1 / (Real.pi ^ 2 * U * (b - y)) := by
          have h := htail_neg (b - y) hd2pos
          have hyb_eq : -(b - y) = y - b := by ring
          rw [hyb_eq] at h
          exact h
        have hRtail : (∫ z in Set.Ioi (y - a), K z) ≤
            1 / (Real.pi ^ 2 * U * (y - a)) := htail_pos (y - a) hd1pos
        have hsum : 1 - W y ≤ 2 / (Real.pi ^ 2 * U * min (y - a) (b - y)) := by
          have hd1ge : min (y - a) (b - y) ≤ y - a := min_le_left _ _
          have hd2ge : min (y - a) (b - y) ≤ b - y := min_le_right _ _
          have hden1 : Real.pi ^ 2 * U * min (y - a) (b - y) ≤
              Real.pi ^ 2 * U * (b - y) := by
            apply mul_le_mul_of_nonneg_left hd2ge
            positivity
          have hden2 : Real.pi ^ 2 * U * min (y - a) (b - y) ≤
              Real.pi ^ 2 * U * (y - a) := by
            apply mul_le_mul_of_nonneg_left hd1ge
            positivity
          have h1' : 1 / (Real.pi ^ 2 * U * (b - y)) ≤
              1 / (Real.pi ^ 2 * U * min (y - a) (b - y)) :=
            one_div_le_one_div_of_le (by positivity) hden1
          have h2' : 1 / (Real.pi ^ 2 * U * (y - a)) ≤
              1 / (Real.pi ^ 2 * U * min (y - a) (b - y)) :=
            one_div_le_one_div_of_le (by positivity) hden2
          have := add_le_add (hLtail.trans h1') (hRtail.trans h2')
          calc
            1 - W y = (∫ z in Set.Iic (y - b), K z) +
                (∫ z in Set.Ioi (y - a), K z) := hdiffeq
            _ ≤ (1 / (Real.pi ^ 2 * U * (b - y))) +
                (1 / (Real.pi ^ 2 * U * (y - a))) :=
              add_le_add hLtail hRtail
            _ ≤ _ := by
              calc
                (1 / (Real.pi ^ 2 * U * (b - y))) +
                    (1 / (Real.pi ^ 2 * U * (y - a)))
                    ≤ (1 / (Real.pi ^ 2 * U * min (y - a) (b - y))) +
                      (1 / (Real.pi ^ 2 * U * min (y - a) (b - y))) :=
                  add_le_add h1' h2'
                _ = _ := by ring
        have hpi2 : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
        have hsum2 : 2 / (Real.pi ^ 2 * U * min (y - a) (b - y)) ≤
            2 / (U * min (y - a) (b - y)) := by
          have hm0 : 0 ≤ U * min (y - a) (b - y) :=
            mul_nonneg hU0.le hminpos.le
          have hord : U * min (y - a) (b - y) ≤
              Real.pi ^ 2 * U * min (y - a) (b - y) := by
            calc
              U * min (y - a) (b - y) = 1 * (U * min (y - a) (b - y)) := by ring
              _ ≤ Real.pi ^ 2 * (U * min (y - a) (b - y)) :=
                mul_le_mul_of_nonneg_right hpi2 hm0
              _ = Real.pi ^ 2 * U * min (y - a) (b - y) := by ring
          have hrec : 1 / (Real.pi ^ 2 * U * min (y - a) (b - y)) ≤
              1 / (U * min (y - a) (b - y)) :=
            one_div_le_one_div_of_le (by positivity) hord
          calc
            2 / (Real.pi ^ 2 * U * min (y - a) (b - y)) =
                2 * (1 / (Real.pi ^ 2 * U * min (y - a) (b - y))) := by ring
            _ ≤ 2 * (1 / (U * min (y - a) (b - y))) :=
              mul_le_mul_of_nonneg_left hrec (by norm_num)
            _ = 2 / (U * min (y - a) (b - y)) := by ring
        by_cases hUd : U * min (y - a) (b - y) ≤ 1
        · have rhspos : 1 ≤ 4 / (1 + U * min (y - a) (b - y)) := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith
          exact (by linarith : 1 - W y ≤ 1).trans rhspos
        · have hUd1 : 1 ≤ U * min (y - a) (b - y) := le_of_not_ge hUd
          have hcmp : 2 / (U * min (y - a) (b - y)) ≤
              4 / (1 + U * min (y - a) (b - y)) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          exact hsum.trans (hsum2.trans hcmp)

theorem sum_inv_Icc_le_x4f9 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  have h := harmonic_le_one_add_log N
  have hcast : ((harmonic N : ℚ) : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro n hn
    norm_num
  rw [← hcast]
  exact h

theorem smooth_pair_x4f9 (U a b y t : ℝ) (hU : 0 < U) (hab : a ≤ b) :
    (∫ s in (-U)..U, (((1 - |s| / U : ℝ) : ℂ) * e (y * t) * e (y * s) *
        (∫ x in a..b, e (-(s * x)))))
      = e (y * t) * Complex.ofReal (∫ x in a..b, U * fej (U * (y - x))) := by
  let G : ℝ → ℝ → ℂ := fun s x => (((1 - |s| / U : ℝ) : ℂ) * e (y * s) * e (-(s * x)))
  have hGcont : Continuous (Function.uncurry G) := by
    dsimp [G]
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hInt : IntegrableOn (Function.uncurry G)
      (Set.uIoc (-U) U ×ˢ Set.uIoc a b) := by
    have hbig : IntegrableOn (Function.uncurry G)
        (Set.Icc (-U) U ×ˢ Set.Icc a b) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        hGcont.continuousOn
    refine hbig.mono_set ?_
    intro z hz
    rw [Set.mem_prod] at hz ⊢
    constructor
    · have h := hz.1
      rw [Set.uIoc_of_le (by linarith : -U ≤ U)] at h
      exact ⟨le_of_lt h.1, h.2⟩
    · have h := hz.2
      rw [Set.uIoc_of_le hab] at h
      exact ⟨le_of_lt h.1, h.2⟩
  have hstep1 : ∀ s : ℝ,
      (((1 - |s| / U : ℝ) : ℂ) * e (y * t) * e (y * s) *
        (∫ x in a..b, e (-(s * x)))) =
      e (y * t) * (∫ x in a..b, G s x) := by
    intro s
    have hGint : (∫ x in a..b, G s x) =
        (((1 - |s| / U : ℝ) : ℂ) * e (y * s)) *
          (∫ x in a..b, e (-(s * x))) := by
      dsimp [G]
      rw [intervalIntegral.integral_const_mul]
    rw [hGint]
    ring
  have hinner : ∀ x : ℝ,
      (∫ s in (-U)..U, G s x) = ((U * fej (U * (y - x)) : ℝ) : ℂ) := by
    intro x
    have hyx : (∫ s in (-U)..U, G s x) =
        ∫ s in (-U)..U, (((1 - |s| / U : ℝ) : ℂ) * e (s * (y - x))) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [G]
      have heq : e (y * s) * e (-(s * x)) = e (s * (y - x)) := by
        rw [← LeanLab.PNTPort.LargeSieve.e_add]
        congr 1
        ring
      rw [show ((1 - |s| / U : ℝ) : ℂ) * e (y * s) * e (-(s * x)) =
          ((1 - |s| / U : ℝ) : ℂ) * (e (y * s) * e (-(s * x))) by ring, heq]
    rw [hyx]
    exact tri_cycle_integral_x4f9 U (y - x) hU
  calc
    (∫ s in (-U)..U, (((1 - |s| / U : ℝ) : ℂ) * e (y * t) * e (y * s) *
        (∫ x in a..b, e (-(s * x)))))
        = ∫ s in (-U)..U, e (y * t) * (∫ x in a..b, G s x) := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hstep1 s
    _ = e (y * t) * (∫ s in (-U)..U, ∫ x in a..b, G s x) := by
      rw [intervalIntegral.integral_const_mul]
    _ = e (y * t) * (∫ x in a..b, ∫ s in (-U)..U, G s x) := by
      rw [MeasureTheory.intervalIntegral_intervalIntegral_swap hInt]
    _ = e (y * t) * Complex.ofReal (∫ x in a..b, U * fej (U * (y - x))) := by
      congr 1
      have hinnerint : (∫ x in a..b, ∫ s in (-U)..U, G s x) =
          Complex.ofReal (∫ x in a..b, U * fej (U * (y - x))) := by
        have h1 : (∫ x in a..b, ∫ s in (-U)..U, G s x) =
            ∫ x in a..b, ((U * fej (U * (y - x)) : ℝ) : ℂ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          exact hinner x
        rw [h1]
        exact intervalIntegral.integral_ofReal
      exact hinnerint

theorem H_norm_le_inv_x4f9 (a b s : ℝ) (hab : a ≤ b) (hs : s ≠ 0) :
    ‖∫ x in a..b, e (-(s * x))‖ ≤ 1 / (Real.pi * |s|) := by
  let c : ℂ := ((-(2 * Real.pi * s) : ℝ) : ℂ) * Complex.I
  have hc : c ≠ 0 := by
    have h1 : (2 * Real.pi * s : ℝ) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hs
    have h2 : ((-(2 * Real.pi * s) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (neg_ne_zero.mpr h1)
    exact mul_ne_zero h2 Complex.I_ne_zero
  have hpt (x : ℝ) : e (-(s * x)) = Complex.exp (c * (x : ℂ)) := by
    unfold LeanLab.PNTPort.LargeSieve.e
    congr 1
    dsimp [c]
    push_cast
    ring
  have hcongr : (∫ x in a..b, e (-(s * x))) =
      ∫ x in a..b, Complex.exp (c * (x : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact hpt x
  rw [hcongr]
  rw [integral_exp_mul_complex hc]
  have hnormexp (x : ℝ) : ‖Complex.exp (c * (x : ℂ))‖ = 1 := by
    rw [← hpt x]
    exact LeanLab.PNTPort.LargeSieve.norm_e _
  have hnum : ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖ ≤ 2 := by
    calc
      ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖
          ≤ ‖Complex.exp (c * (b : ℂ))‖ + ‖Complex.exp (c * (a : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [hnormexp b, hnormexp a]; norm_num
  have hcnorm : ‖c‖ = 2 * Real.pi * |s| := by
    dsimp [c]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
  rw [norm_div, hcnorm]
  calc
    ‖Complex.exp (c * (b : ℂ)) - Complex.exp (c * (a : ℂ))‖ / (2 * Real.pi * |s|)
        ≤ 2 / (2 * Real.pi * |s|) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (Real.pi * |s|) := by
      field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hs]

theorem H_norm_le_width_x4f9 (a b s : ℝ) (hab : a ≤ b) (hwidth : b - a ≤ 1) :
    ‖∫ x in a..b, e (-(s * x))‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_integral_norm
    (f := fun x : ℝ => e (-(s * x))) (μ := volume) hab
  have h2 : (∫ x in a..b, ‖e (-(s * x))‖) = b - a := by
    simp only [LeanLab.PNTPort.LargeSieve.norm_e]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [h2] at h
  linarith

theorem interval_integral_inv_sq_x4f9 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, 1 / x ^ 2) = 1 / a - 1 / b := by
  have hd : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y : ℝ => -(y⁻¹)) (1 / x ^ 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      rw [Set.uIcc_of_le hab] at hx
      exact (lt_of_lt_of_le ha hx.1).ne'
    have h1 := (hasDerivAt_inv hx0).neg
    convert h1 using 1
    field_simp [hx0]
  have hcont : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.uIcc a b) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_pow 2)
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hx.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  simp only [neg_inv]
  ring

theorem H_sq_integral_le_x4f9 (a b U : ℝ) (hab : a ≤ b) (hwidth : b - a ≤ 1)
    (hU : 1 ≤ U) :
    (∫ s in (-U)..U, ‖∫ x in a..b, e (-(s * x))‖ ^ 2) ≤ 4 := by
  let J : ℝ → ℂ := fun s => ∫ x in a..b, e (-(s * x))
  have hJcont : Continuous J := by
    dsimp [J]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hgcont : Continuous (fun s : ℝ => ‖J s‖ ^ 2) := (hJcont.norm).pow 2
  have hJle1 (s : ℝ) : ‖J s‖ ≤ 1 := by
    dsimp [J]
    exact H_norm_le_width_x4f9 a b s hab hwidth
  have hJle_inv (s : ℝ) (hs : s ≠ 0) : ‖J s‖ ≤ 1 / (Real.pi * |s|) := by
    dsimp [J]
    exact H_norm_le_inv_x4f9 a b s hab hs
  have hJsq_le_inv (s : ℝ) (hs : s ≠ 0) :
      ‖J s‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * s ^ 2) := by
    have h := hJle_inv s hs
    have hpow : ‖J s‖ ^ 2 ≤ (1 / (Real.pi * |s|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have heq : (1 / (Real.pi * |s|)) ^ 2 = 1 / (Real.pi ^ 2 * s ^ 2) := by
      have hsabs2 : |s| ^ 2 = s ^ 2 := sq_abs s
      rw [div_pow, one_pow, mul_pow, hsabs2]
    rw [heq] at hpow
    exact hpow
  have hI : IntervalIntegrable (fun s : ℝ => ‖J s‖ ^ 2) volume (-U) U :=
    hgcont.intervalIntegrable _ _
  have hI1 : IntervalIntegrable (fun s : ℝ => ‖J s‖ ^ 2) volume (-U) (-1) :=
    hgcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable (fun s : ℝ => ‖J s‖ ^ 2) volume (-1) 1 :=
    hgcont.intervalIntegrable _ _
  have hI3 : IntervalIntegrable (fun s : ℝ => ‖J s‖ ^ 2) volume 1 U :=
    hgcont.intervalIntegrable _ _
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hI1.trans hI2) hI3
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
  have hcenter : (∫ s in (-1 : ℝ)..1, ‖J s‖ ^ 2) ≤ 2 := by
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      hI2 intervalIntegrable_const (fun s hs => by
        have h := hJle1 s
        calc ‖J s‖ ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
          _ = 1 := by norm_num)
    have h2 : (∫ s in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rwa [h2] at hmono
  have hright : (∫ s in (1 : ℝ)..U, ‖J s‖ ^ 2) ≤ 1 / Real.pi ^ 2 := by
    have hcontinv : ContinuousOn (fun s : ℝ => 1 / (Real.pi ^ 2 * s ^ 2))
        (Set.uIcc (1 : ℝ) U) := by
      apply ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuousOn_pow 2))
      intro s hs
      rw [Set.uIcc_of_le hU] at hs
      have hs0 : (s : ℝ) ≠ 0 := by linarith [hs.1]
      exact mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hs0)
    have hintinv : IntervalIntegrable (fun s : ℝ => 1 / (Real.pi ^ 2 * s ^ 2))
        volume 1 U := hcontinv.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hU hI3 hintinv (fun s hs => by
      exact hJsq_le_inv s (by linarith [hs.1]))
    have heval : (∫ s in (1 : ℝ)..U, 1 / (Real.pi ^ 2 * s ^ 2)) =
        (1 / Real.pi ^ 2) * (1 - 1 / U) := by
      have hrewrite : (fun s : ℝ => 1 / (Real.pi ^ 2 * s ^ 2)) =
          fun s : ℝ => (1 / Real.pi ^ 2) * (1 / s ^ 2) := by
        funext s
        field_simp [Real.pi_ne_zero]
      rw [hrewrite, intervalIntegral.integral_const_mul,
        interval_integral_inv_sq_x4f9 zero_lt_one hU]
      field_simp
    rw [heval] at hmono
    have hpos : 0 ≤ 1 / Real.pi ^ 2 := by positivity
    have hle : 1 - 1 / U ≤ 1 := by
      have : 0 ≤ 1 / U := by positivity
      linarith
    calc
      (∫ s in (1 : ℝ)..U, ‖J s‖ ^ 2)
          ≤ (1 / Real.pi ^ 2) * (1 - 1 / U) := hmono
      _ ≤ (1 / Real.pi ^ 2) * 1 := mul_le_mul_of_nonneg_left hle hpos
      _ = 1 / Real.pi ^ 2 := by ring
  have hleft : (∫ s in (-U)..(-1 : ℝ), ‖J s‖ ^ 2) ≤ 1 / Real.pi ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := U)
      (f := fun s : ℝ => ‖J s‖ ^ 2)
    have hnegint : IntervalIntegrable (fun s : ℝ => ‖J (-s)‖ ^ 2) volume 1 U := by
      have hc : Continuous (fun s : ℝ => ‖J (-s)‖ ^ 2) :=
        (hJcont.comp continuous_neg).norm.pow 2
      exact hc.intervalIntegrable _ _
    have hcontinv : ContinuousOn (fun s : ℝ => 1 / (Real.pi ^ 2 * s ^ 2))
        (Set.uIcc (1 : ℝ) U) := by
      apply ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuousOn_pow 2))
      intro s hs
      rw [Set.uIcc_of_le hU] at hs
      have hs0 : (s : ℝ) ≠ 0 := by linarith [hs.1]
      exact mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (pow_ne_zero 2 hs0)
    have hintinv : IntervalIntegrable (fun s : ℝ => 1 / (Real.pi ^ 2 * s ^ 2))
        volume 1 U := hcontinv.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hU hnegint hintinv (fun s hs => by
      have hs0 : s ≠ 0 := by linarith [hs.1]
      have h := hJsq_le_inv (-s) (neg_ne_zero.mpr hs0)
      simpa using h)
    have heval : (∫ s in (1 : ℝ)..U, 1 / (Real.pi ^ 2 * s ^ 2)) =
        (1 / Real.pi ^ 2) * (1 - 1 / U) := by
      have hrewrite : (fun s : ℝ => 1 / (Real.pi ^ 2 * s ^ 2)) =
          fun s : ℝ => (1 / Real.pi ^ 2) * (1 / s ^ 2) := by
        funext s
        field_simp [Real.pi_ne_zero]
      rw [hrewrite, intervalIntegral.integral_const_mul,
        interval_integral_inv_sq_x4f9 zero_lt_one hU]
      field_simp
    rw [heval] at hmono
    have hUeq : (∫ s in (-U)..(-1 : ℝ), ‖J s‖ ^ 2) =
        ∫ s in (1 : ℝ)..U, ‖J (-s)‖ ^ 2 := by
      rw [← hcomp]
    rw [hUeq]
    calc
      (∫ s in (1 : ℝ)..U, ‖J (-s)‖ ^ 2)
          ≤ (1 / Real.pi ^ 2) * (1 - 1 / U) := hmono
      _ ≤ (1 / Real.pi ^ 2) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : 0 ≤ 1 / U := by positivity
        linarith
      _ = 1 / Real.pi ^ 2 := by ring
  have hsum : (∫ s in (-U)..U, ‖J s‖ ^ 2) =
      (∫ s in (-U)..(-1 : ℝ), ‖J s‖ ^ 2) +
        (∫ s in (-1 : ℝ)..1, ‖J s‖ ^ 2) + (∫ s in (1 : ℝ)..U, ‖J s‖ ^ 2) := by
    rw [← hsplit, ← hsplit2]
  rw [hsum]
  have hpi2 : (3 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hinvpi : 1 / Real.pi ^ 2 ≤ 1 / 3 := by
    exact one_div_le_one_div_of_le (by norm_num) hpi2
  linarith

lemma norm_e_sub_le_x4f9 (x y : ℝ) :
    ‖LeanLab.PNTPort.LargeSieve.e x - LeanLab.PNTPort.LargeSieve.e y‖ ≤ 2 * Real.pi * |x - y| := by
  have h1 : LeanLab.PNTPort.LargeSieve.e x - LeanLab.PNTPort.LargeSieve.e y =
      LeanLab.PNTPort.LargeSieve.e y * (LeanLab.PNTPort.LargeSieve.e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← LeanLab.PNTPort.LargeSieve.e_add]
    congr 1
    ring_nf
  rw [h1, norm_mul, LeanLab.PNTPort.LargeSieve.norm_e, one_mul]
  have h2 : LeanLab.PNTPort.LargeSieve.e (x - y) - 1 =
      Complex.exp (Complex.I * ((2 * Real.pi * (x - y) : ℝ) : ℂ)) - 1 := rfl
  rw [h2, Complex.norm_exp_I_mul_ofReal_sub_one]
  have h3 : 2 * Real.pi * (x - y) / 2 = Real.pi * (x - y) := by ring
  rw [h3, Real.norm_eq_abs, abs_mul]
  have h4 : |(2 : ℝ)| = 2 := by norm_num
  rw [h4]
  have hs := Real.abs_sin_le_abs (x := Real.pi * (x - y))
  have hp : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  calc 2 * |Real.sin (Real.pi * (x - y))| ≤ 2 * |Real.pi * (x - y)| := by linarith
    _ = 2 * Real.pi * |x - y| := by rw [abs_mul, abs_of_nonneg hp]; ring

lemma t2_dist0_ge_x4f9 {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℤ) :
    min x (1 - x) - |y| ≤ LeanLab.PNTPort.LargeSieve.dist0 (x + t + y) := by
  unfold LeanLab.PNTPort.LargeSieve.dist0
  set z : ℤ := round (x + t + y)
  have key : min x (1 - x) ≤ |x - ((z - t : ℤ) : ℝ)| := by
    rcases le_or_gt (z - t) 0 with h | h
    · have : ((z - t : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have h1 : (1 : ℤ) ≤ z - t := h
      have : (1 : ℝ) ≤ ((z - t : ℤ) : ℝ) := by exact_mod_cast h1
      rw [abs_of_nonpos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)
  have e1 : x + t + y - z = (x - ((z - t : ℤ) : ℝ)) + y := by push_cast; ring
  rw [e1]
  have h2 : |x - ((z - t : ℤ) : ℝ)| ≤ |x - ((z - t : ℤ) : ℝ) + y| + |y| := by
    have := abs_add_le (x - ((z - t : ℤ) : ℝ) + y) (-y)
    rw [abs_neg, show x - ((z - t : ℤ) : ℝ) + y + -y = x - ((z - t : ℤ) : ℝ) by ring] at this
    exact this
  linarith

lemma two_mul_le_norm_e_sub_one_x4f9 {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 2 / 3) :
    2 * t ≤ ‖LeanLab.PNTPort.LargeSieve.e t - 1‖ := by
  have hdist : t / 2 ≤ LeanLab.PNTPort.LargeSieve.dist0 t := by
    have hmin := t2_dist0_ge_x4f9 (x := t) (y := 0) (t := 0) h0.le
      (by linarith)
    simp only [abs_zero, sub_zero, add_zero, Int.cast_zero] at hmin
    rcases le_or_gt t (1 - t) with h | h
    · rw [min_eq_left h] at hmin; linarith
    · rw [min_eq_right h.le] at hmin; linarith
  have h4 := LeanLab.PNTPort.LargeSieve.four_dist0_le t
  linarith

lemma inv_sub_inv_eq_x4f9 (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ = (x - y) / (x * y) := by
  field_simp

/-- Kusmin-Landau: a sum `∑_{j<N} e(θ j)` whose first differences are increasing and
lie in `[δ, 4δ] ⊂ (0, 2/3]` is at most `8/δ`. -/

theorem sum_e_le_of_mono_steps_x4f9 {θ : ℕ → ℝ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hpos : ∀ j, j < N → 0 < θ (j + 1) - θ j)
    (hup : ∀ j, j < N → θ (j + 1) - θ j ≤ 2 / 3)
    (hlo : ∀ j, j < N → δ ≤ θ (j + 1) - θ j)
    (hhi : ∀ j, j < N → θ (j + 1) - θ j ≤ 4 * δ)
    (hmono : ∀ j, j + 1 < N → θ (j + 1) - θ j ≤ θ (j + 2) - θ (j + 1)) :
    ‖∑ j ∈ Finset.range N, LeanLab.PNTPort.LargeSieve.e (θ j)‖ ≤ 8 / δ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
    positivity
  set Δ : ℕ → ℝ := fun j => θ (j + 1) - θ j with hΔdef
  set z : ℕ → ℂ := fun j => LeanLab.PNTPort.LargeSieve.e (θ j) with hzdef
  set c : ℕ → ℂ := fun j => (LeanLab.PNTPort.LargeSieve.e (Δ j) - 1)⁻¹ with hcdef
  have hΔpos : ∀ j, j < N → 0 < Δ j := fun j hj => hpos j hj
  have hΔup : ∀ j, j < N → Δ j ≤ 2 / 3 := fun j hj => hup j hj
  have hΔlo : ∀ j, j < N → δ ≤ Δ j := fun j hj => hlo j hj
  have hΔhi : ∀ j, j < N → Δ j ≤ 4 * δ := fun j hj => hhi j hj
  have hΔmono : ∀ j, j + 1 < N → Δ j ≤ Δ (j + 1) := fun j hj => hmono j hj
  have hzn : ∀ j, ‖z j‖ = 1 := fun j => LeanLab.PNTPort.LargeSieve.norm_e (θ j)
  have hxlow : ∀ j, j < N → 2 * δ ≤ ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖ := by
    intro j hj
    have h1 := two_mul_le_norm_e_sub_one_x4f9 (hΔpos j hj) (hΔup j hj)
    have h2 := hΔlo j hj
    linarith
  have hxne : ∀ j, j < N → LeanLab.PNTPort.LargeSieve.e (Δ j) - 1 ≠ 0 := by
    intro j hj h
    have h1 := hxlow j hj
    rw [h, norm_zero] at h1
    linarith
  have hkey : ∀ j, j < N → z j = c j * (z (j + 1) - z j) := by
    intro j hj
    have hstep : z (j + 1) = z j * LeanLab.PNTPort.LargeSieve.e (Δ j) := by
      show LeanLab.PNTPort.LargeSieve.e (θ (j + 1)) =
        LeanLab.PNTPort.LargeSieve.e (θ j) * LeanLab.PNTPort.LargeSieve.e (Δ j)
      rw [← LeanLab.PNTPort.LargeSieve.e_add]
      congr 1
      simp only [hΔdef]
      ring
    rw [hstep]
    show z j = (LeanLab.PNTPort.LargeSieve.e (Δ j) - 1)⁻¹ *
      (z j * LeanLab.PNTPort.LargeSieve.e (Δ j) - z j)
    rw [show z j * LeanLab.PNTPort.LargeSieve.e (Δ j) - z j
      = (LeanLab.PNTPort.LargeSieve.e (Δ j) - 1) * z j by ring,
      ← mul_assoc, inv_mul_cancel₀ (hxne j hj), one_mul]
  have htele : ∀ n : ℕ,
      ∑ j ∈ Finset.range (n + 1), c j * (z (j + 1) - z j) =
        c n * z (n + 1) - c 0 * z 0 -
          ∑ j ∈ Finset.range n, (c (j + 1) - c j) * z (j + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      ring
  have hsum_eq : ∑ j ∈ Finset.range N, z j =
      c (N - 1) * z N - c 0 * z 0 -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1) := by
    have h := htele (N - 1)
    rw [Nat.sub_add_cancel hN] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j hj => hkey j (Finset.mem_range.mp hj)
  have hcbd : ∀ j, j < N → ‖c j‖ ≤ 1 / (2 * δ) := by
    intro j hj
    have h1 := hxlow j hj
    have h2 : ‖c j‖ = (‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖)⁻¹ := by
      simp only [hcdef, norm_inv]
    rw [h2]
    have := inv_anti₀ (by linarith : (0 : ℝ) < 2 * δ) h1
    calc (‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖)⁻¹ ≤ (2 * δ)⁻¹ := this
      _ = 1 / (2 * δ) := by rw [one_div]
  have hcdiff : ∀ j, j + 1 < N →
      ‖(c (j + 1) - c j) * z (j + 1)‖ ≤
        (Real.pi / 2) / δ ^ 2 * (Δ (j + 1) - Δ j) := by
    intro j hj
    rw [norm_mul, hzn, mul_one]
    have hle : Δ j ≤ Δ (j + 1) := hΔmono j hj
    have halg : c (j + 1) - c j =
        (LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))) /
          ((LeanLab.PNTPort.LargeSieve.e (Δ j) - 1) *
            (LeanLab.PNTPort.LargeSieve.e (Δ (j + 1)) - 1)) := by
      simp only [hcdef]
      rw [inv_sub_inv_eq_x4f9 _ _ (hxne j (by omega)) (hxne (j + 1) hj)]
      ring_nf
    rw [halg, norm_div, norm_mul]
    have hn : ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))‖
        ≤ 2 * Real.pi * (Δ (j + 1) - Δ j) := by
      have h := norm_e_sub_le_x4f9 (Δ j) (Δ (j + 1))
      have habs : |Δ j - Δ (j + 1)| = Δ (j + 1) - Δ j := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [habs] at h
      exact h
    have hd1 := hxlow j (by omega)
    have hd2 := hxlow (j + 1) hj
    have hstep : ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))‖ /
        (‖LeanLab.PNTPort.LargeSieve.e (Δ j) - 1‖ *
          ‖LeanLab.PNTPort.LargeSieve.e (Δ (j + 1)) - 1‖) ≤
        (2 * Real.pi * (Δ (j + 1) - Δ j)) / ((2 * δ) * (2 * δ)) := by
      apply div_le_div₀ (by positivity) hn (by positivity)
      exact mul_le_mul hd1 hd2 (by linarith) (by positivity)
    refine hstep.trans (le_of_eq ?_)
    field_simp
  have htelesc : ∑ j ∈ Finset.range (N - 1), (Δ (j + 1) - Δ j) = Δ (N - 1) - Δ 0 :=
    Finset.sum_range_sub Δ (N - 1)
  have htail : ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤
      (3 * Real.pi / 2) / δ := by
    have h1 : ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤
        ∑ j ∈ Finset.range (N - 1), (Real.pi / 2) / δ ^ 2 * (Δ (j + 1) - Δ j) :=
      Finset.sum_le_sum fun i hi => hcdiff i (by have := Finset.mem_range.mp hi; omega)
    have h2 : ∑ j ∈ Finset.range (N - 1), (Real.pi / 2) / δ ^ 2 * (Δ (j + 1) - Δ j) =
        (Real.pi / 2) / δ ^ 2 * (Δ (N - 1) - Δ 0) := by
      rw [← Finset.mul_sum, htelesc]
    have h3 : Δ (N - 1) - Δ 0 ≤ 3 * δ := by
      have h1 := hΔhi (N - 1) (by omega)
      have h2 := hΔlo 0 hN
      linarith
    have h4 : (Real.pi / 2) / δ ^ 2 * (Δ (N - 1) - Δ 0) ≤ (3 * Real.pi / 2) / δ := by
      have h1 : (Real.pi / 2) / δ ^ 2 * (Δ (N - 1) - Δ 0) ≤ (Real.pi / 2) / δ ^ 2 * (3 * δ) := by
        apply mul_le_mul_of_nonneg_left h3 (by positivity)
      have h2 : (Real.pi / 2) / δ ^ 2 * (3 * δ) = (3 * Real.pi / 2) / δ := by
        field_simp
      linarith
    linarith
  have hN1 : ‖c (N - 1)‖ ≤ 1 / (2 * δ) := hcbd (N - 1) (by omega)
  have h0b : ‖c 0‖ ≤ 1 / (2 * δ) := hcbd 0 hN
  have hzN : ‖z N‖ = 1 := hzn N
  have hz0 : ‖z 0‖ = 1 := hzn 0
  rw [hsum_eq]
  have htri : ‖c (N - 1) * z N - c 0 * z 0 -
      ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ ≤
      ‖c (N - 1)‖ + ‖c 0‖ + ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ := by
    have ha : ‖c (N - 1) * z N - c 0 * z 0 -
        ∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ ≤
        ‖c (N - 1) * z N - c 0 * z 0‖ +
          ‖∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ := norm_sub_le _ _
    have hb : ‖c (N - 1) * z N - c 0 * z 0‖ ≤ ‖c (N - 1)‖ + ‖c 0‖ := by
      have := norm_sub_le (c (N - 1) * z N) (c 0 * z 0)
      rwa [norm_mul, norm_mul, hzN, hz0, mul_one, mul_one] at this
    have hc : ‖∑ j ∈ Finset.range (N - 1), (c (j + 1) - c j) * z (j + 1)‖ ≤
        ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ := norm_sum_le _ _
    linarith
  have hfin : ‖c (N - 1)‖ + ‖c 0‖ +
      ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤ 8 / δ := by
    have h1 : 1 / (2 * δ) + 1 / (2 * δ) = 1 / δ := by field_simp; norm_num
    have h2 : 3 * Real.pi / 2 / δ ≤ 6 / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      nlinarith [Real.pi_lt_four]
    have hB : ∑ j ∈ Finset.range (N - 1), ‖(c (j + 1) - c j) * z (j + 1)‖ ≤ 6 / δ :=
      htail.trans h2
    have hC : 1 / δ + 6 / δ ≤ 8 / δ := by
      have h7 : (7 : ℝ) / δ ≤ 8 / δ := div_le_div_of_nonneg_right (by norm_num) hδ.le
      have he : 1 / δ + 6 / δ = (7 : ℝ) / δ := by field_simp; norm_num
      rw [he]
      exact h7
    linarith
  linarith

theorem sum_e_log_Icc_le_x4f9 {a b : ℕ} {t : ℝ}
    (ha : 1 ≤ a) (ha2 : 2 ≤ a) (hab : a ≤ b) (hb : b + 2 ≤ 2 * a)
    (hsmall : t ≤ (2 / 3) * ((a : ℝ) - 1)) (ht0 : 0 < t) :
    ‖∑ m ∈ Finset.Icc a b,
      LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ))‖ ≤ 16 * (b : ℝ) / t := by
  let N := b + 1 - a
  let δ : ℝ := t / (2 * (b : ℝ))
  have hb1 : 1 ≤ b := ha.trans hab
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let θ : ℕ → ℝ := fun j => -t * Real.log ((b - j : ℕ) : ℝ)
  have hdiff : ∀ j, j < N →
      θ (j + 1) - θ j =
        t * Real.log ((((b - j - 1 : ℕ) : ℝ) + 1) / ((b - j - 1 : ℕ) : ℝ)) := by
    intro j hj
    have h1 : b - j = (b - j - 1) + 1 := by dsimp [N] at hj; omega
    have h2 : b - (j + 1) = b - j - 1 := by omega
    have hm1 : 1 ≤ b - j - 1 := by dsimp [N] at hj; omega
    have hposm : (0 : ℝ) < ((b - j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - j - 1)
    have hposm1 : (0 : ℝ) < (((b - j - 1 : ℕ) : ℝ) + 1) := by positivity
    have hcast : ((b - j : ℕ) : ℝ) = ((b - j - 1 : ℕ) : ℝ) + 1 := by
      rw [h1]; push_cast; ring
    dsimp [θ]
    rw [h2, hcast]
    have hlog := Real.log_div hposm1.ne' hposm.ne'
    rw [hlog]
    ring
  have hbase : ∀ j, j < N →
      let m : ℕ := b - j - 1
      δ ≤ t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) ∧
        t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) ≤ 4 * δ ∧
        t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) ≤ 2 / 3 ∧
        0 < t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) := by
    intro j hj
    dsimp only
    set m : ℕ := b - j - 1 with hmdef
    have hm1 : 1 ≤ m := by dsimp [m, N] at hj ⊢; omega
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hmle : m ≤ b := by dsimp [m]; omega
    have hma : a - 1 ≤ m := by dsimp [m, N] at hj ⊢; omega
    have hmaR : ((a : ℝ) - 1) ≤ (m : ℝ) := by
      have hcast : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        rw [Nat.cast_sub ha]
        norm_num
      rw [← hcast]
      exact_mod_cast hma
    have hxpos : 0 < (((m : ℝ) + 1) / (m : ℝ)) := by positivity
    have hge0 := Real.one_sub_inv_le_log_of_pos hxpos
    have hge : 1 / ((m : ℝ) + 1) ≤ Real.log ((((m : ℝ) + 1) / (m : ℝ))) := by
      have hinv : 1 - (((m : ℝ) + 1) / (m : ℝ))⁻¹ = 1 / ((m : ℝ) + 1) := by
        field_simp
        ring
      rwa [hinv] at hge0
    have hup : Real.log ((((m : ℝ) + 1) / (m : ℝ))) ≤ 1 / (m : ℝ) := by
      have h := Real.log_le_sub_one_of_pos hxpos
      have heq : (((m : ℝ) + 1) / (m : ℝ)) - 1 = 1 / (m : ℝ) := by
        field_simp
        ring
      rwa [heq] at h
    have h1 : 1 / (2 * (b : ℝ)) ≤ 1 / ((m : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : m + 1 ≤ b := by dsimp [m]; omega
      have hcast : ((m : ℝ) + 1) ≤ (b : ℝ) := by exact_mod_cast this
      nlinarith [hbpos]
    have ha1pos : (0 : ℝ) < (a : ℝ) - 1 := by
      have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
      linarith
    have h2 : 1 / (m : ℝ) ≤ 1 / ((a : ℝ) - 1) := by
      refine one_div_le_one_div_of_le ha1pos ?_
      exact hmaR
    have h3 : δ ≤ t * (1 / ((m : ℝ) + 1)) := by
      have hbase : t * (1 / (2 * (b : ℝ))) = δ := by dsimp [δ]; field_simp
      rw [← hbase]
      exact mul_le_mul_of_nonneg_left h1 ht0.le
    have h4 : t * (1 / (m : ℝ)) ≤ 4 * δ := by
      have h2' : t * (1 / (m : ℝ)) ≤ t * (1 / ((a : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h2 ht0.le
      have h5 : t * (1 / ((a : ℝ) - 1)) = t / ((a : ℝ) - 1) := by field_simp
      have h6 : t / ((a : ℝ) - 1) ≤ 4 * δ := by
        dsimp [δ]
        have h4δ : 4 * (t / (2 * (b : ℝ))) = 2 * t / (b : ℝ) := by
          field_simp
          norm_num
        rw [h4δ]
        rw [div_le_div_iff₀ ha1pos hbpos]
        have hba : (b : ℝ) ≤ 2 * ((a : ℝ) - 1) := by
          have hb' : (b : ℝ) + 2 ≤ 2 * (a : ℝ) := by exact_mod_cast hb
          linarith
        nlinarith [ht0, hba]
      linarith
    have h5 : t * (1 / (m : ℝ)) ≤ 2 / 3 := by
      have h2' : t * (1 / (m : ℝ)) ≤ t * (1 / ((a : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left h2 ht0.le
      have h5e : t * (1 / ((a : ℝ) - 1)) = t / ((a : ℝ) - 1) := by field_simp
      have ha1ge : (1 : ℝ) ≤ (a : ℝ) - 1 := by
        have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
        linarith
      have h7 : t / ((a : ℝ) - 1) ≤ 2 / 3 := by
        rw [div_le_iff₀ ha1pos]
        exact hsmall
      linarith
    have hmul : t * (1 / ((m : ℝ) + 1)) ≤ t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) :=
      mul_le_mul_of_nonneg_left hge ht0.le
    have hmulu : t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) ≤ t * (1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hup ht0.le
    have hpos : 0 < t * Real.log ((((m : ℝ) + 1) / (m : ℝ))) := by
      have hpos_inv : 0 < t * (1 / ((m : ℝ) + 1)) := mul_pos ht0 (by positivity)
      exact lt_of_lt_of_le hpos_inv hmul
    refine ⟨?_, ?_, ?_, hpos⟩
    · exact h3.trans hmul
    · exact hmulu.trans h4
    · exact hmulu.trans h5
  have hpos : ∀ j, j < N → 0 < θ (j + 1) - θ j := by
    intro j hj
    rw [hdiff j hj]
    exact (hbase j hj).2.2.2
  have hup : ∀ j, j < N → θ (j + 1) - θ j ≤ 2 / 3 := by
    intro j hj
    rw [hdiff j hj]
    exact (hbase j hj).2.2.1
  have hlo : ∀ j, j < N → δ ≤ θ (j + 1) - θ j := by
    intro j hj
    rw [hdiff j hj]
    exact (hbase j hj).1
  have hhi : ∀ j, j < N → θ (j + 1) - θ j ≤ 4 * δ := by
    intro j hj
    rw [hdiff j hj]
    exact (hbase j hj).2.1
  have hmono : ∀ j, j + 1 < N → θ (j + 1) - θ j ≤ θ (j + 2) - θ (j + 1) := by
    intro j hj
    rw [hdiff j (by omega), hdiff (j + 1) hj]
    set m : ℕ := b - j - 1 with hmdef
    have hm2 : 2 ≤ m := by dsimp [m, N] at hj ⊢; omega
    have hmr : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hsub : b - (j + 1) - 1 = (b - j - 1) - 1 := by omega
    have hcast2 : ((((b - (j + 1) - 1 : ℕ) : ℝ) + 1) /
        ((b - (j + 1) - 1 : ℕ) : ℝ)) = (m : ℝ) / ((m : ℝ) - 1) := by
      dsimp [m]
      rw [hsub, Nat.cast_sub (by omega : 1 ≤ b - j - 1)]
      push_cast
      ring
    rw [hcast2]
    have hden : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    have h1 : (((m : ℝ) + 1) / (m : ℝ)) ≤ ((m : ℝ) / ((m : ℝ) - 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1pos : 0 < ((m : ℝ) + 1) / (m : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (Real.log_le_log h1pos h1) ht0.le
  have hsum := sum_e_le_of_mono_steps_x4f9 hδ hpos hup hlo hhi hmono
  have hδinv : 8 / δ = 16 * (b : ℝ) / t := by
    dsimp [δ]
    field_simp [ht0.ne', hbpos.ne']
    norm_num
  rw [hδinv] at hsum
  have hre : ∑ j ∈ Finset.range N, LeanLab.PNTPort.LargeSieve.e (θ j) =
      ∑ m ∈ Finset.Icc a b,
        LeanLab.PNTPort.LargeSieve.e (-(t * Real.log (m : ℝ))) := by
    apply Finset.sum_bij (fun j _ => b - j)
    · intro j hj
      have hj' : j < N := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by dsimp [N] at hj'; omega, by omega⟩
    · intro j1 hj1 j2 hj2 heq
      have h1 := Finset.mem_range.mp hj1
      have h2 := Finset.mem_range.mp hj2
      dsimp [N] at h1 h2
      omega
    · intro m hm
      obtain ⟨hma, hmb⟩ := Finset.mem_Icc.mp hm
      refine ⟨b - m, Finset.mem_range.mpr ?_, ?_⟩
      · dsimp [N]; omega
      · omega
    · intro j hj
      dsimp [θ]
      congr 1
      ring
  rw [hre] at hsum
  have hconj : (∑ m ∈ Finset.Icc a b,
      LeanLab.PNTPort.LargeSieve.e (-(t * Real.log (m : ℝ)))) =
      starRingEnd ℂ (∑ m ∈ Finset.Icc a b,
        LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ))) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [LeanLab.PNTPort.LargeSieve.e_neg]
  rw [hconj, Complex.norm_conj] at hsum
  exact hsum

lemma sqrt_lt_self_x4f9 {u : ℝ} (h1 : 1 < u) : Real.sqrt u < u := by
  have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  nlinarith

lemma hasDerivAt_f2antideriv_x4f9 {z0 u t : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u)
    (ht : t ∈ Set.uIcc z0 (Real.sqrt u)) :
    HasDerivAt (fun s => Real.log (Real.log s / (Real.log u - Real.log s)) / Real.log u)
      (1 / (t * Real.log t * Real.log (u / t))) t := by
  have hz0pos : 0 < z0 := by linarith
  have htsqrt : z0 ≤ Real.sqrt u := by
    calc z0 = Real.sqrt (z0 ^ 2) := (Real.sqrt_sq hz0pos.le).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hz0u
  have hu1 : 1 < u := by nlinarith
  have htI : z0 ≤ t ∧ t ≤ Real.sqrt u := by
    rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨htsqrt.trans h1, h2.trans htsqrt⟩
  obtain ⟨ht1, ht2⟩ := htI
  have htpos : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos (by linarith)
  have hloglt : Real.log t < Real.log u := by
    apply Real.log_lt_log htpos
    exact lt_of_le_of_lt ht2 (sqrt_lt_self_x4f9 hu1)
  have hdiff : 0 < Real.log u - Real.log t := by linarith
  have hldiv : Real.log (u / t) = Real.log u - Real.log t :=
    Real.log_div (by linarith) (ne_of_gt htpos)
  have h1 : HasDerivAt (fun s => Real.log s) (1 / t) t := by
    simpa only [one_div] using Real.hasDerivAt_log (ne_of_gt htpos)
  have h2 : HasDerivAt (fun s => Real.log u - Real.log s) (-(1 / t)) t := by
    have h := (hasDerivAt_const (x := t) (c := Real.log u)).sub h1
    convert h using 1
    ring
  have h3 : HasDerivAt (fun s => Real.log s / (Real.log u - Real.log s))
      ((1 / t * (Real.log u - Real.log t) - Real.log t * (-(1 / t))) /
        (Real.log u - Real.log t) ^ 2) t :=
    h1.div h2 (ne_of_gt hdiff)
  have h4 : HasDerivAt (fun s => Real.log (Real.log s / (Real.log u - Real.log s)))
      (((1 / t * (Real.log u - Real.log t) - Real.log t * (-(1 / t))) /
        (Real.log u - Real.log t) ^ 2) / (Real.log t / (Real.log u - Real.log t))) t :=
    h3.log (by positivity)
  have h5 := h4.const_mul ((Real.log u)⁻¹)
  have hfun : (fun s => Real.log (Real.log s / (Real.log u - Real.log s)) / Real.log u)
      = fun y => (Real.log u)⁻¹ * Real.log (Real.log y / (Real.log u - Real.log y)) := by
    funext s
    ring
  rw [hfun]
  convert h5 using 1
  rw [hldiv]
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  field_simp
  ring

theorem f2_integral_closed_x4f9 {z0 u : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t))
      = Real.log ((Real.log u - Real.log z0) / Real.log z0) / Real.log u := by
  have hz0pos : 0 < z0 := by linarith
  have hu1 : 1 < u := by nlinarith
  have htsqrt : z0 ≤ Real.sqrt u := by
    calc z0 = Real.sqrt (z0 ^ 2) := (Real.sqrt_sq hz0pos.le).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt hz0u
  have hint : IntervalIntegrable (fun t => 1 / (t * Real.log t * Real.log (u / t)))
      volume z0 (Real.sqrt u) := by
    have hlogc : ContinuousOn (fun t : ℝ => Real.log t) (Set.uIcc z0 (Real.sqrt u)) :=
      Real.continuousOn_log.mono (by
        intro t ht
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ne_of_gt (by linarith [htsqrt, hz0pos])
        · exact ne_of_gt (by linarith [htsqrt, hz0pos]))
    have hcont : ContinuousOn (fun t => 1 / (t * Real.log t * (Real.log u - Real.log t)))
        (Set.uIcc z0 (Real.sqrt u)) := by
      apply ContinuousOn.div continuousOn_const ?_ ?_
      · exact (continuousOn_id.mul hlogc).mul (continuousOn_const.sub hlogc)
      · intro t ht
        have htI : z0 ≤ t ∧ t ≤ Real.sqrt u := by
          rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, h2⟩
          · exact ⟨htsqrt.trans h1, h2.trans htsqrt⟩
        have htpos : 0 < t := by linarith [htI.1]
        have hloglt : Real.log t < Real.log u :=
          Real.log_lt_log htpos (lt_of_le_of_lt htI.2 (sqrt_lt_self_x4f9 hu1))
        have hlogt : 0 < Real.log t := Real.log_pos (by linarith [htI.1])
        have h3 : 0 < Real.log u - Real.log t := by linarith
        apply ne_of_gt
        have : 0 < t * Real.log t * (Real.log u - Real.log t) := by positivity
        exact this
    refine (hcont.congr ?_).intervalIntegrable
    intro t ht
    simp only
    rw [Real.log_div (ne_of_gt (by linarith [htsqrt, hz0pos])) (by
      have htI : z0 ≤ t ∧ t ≤ Real.sqrt u := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact ⟨htsqrt.trans h1, h2.trans htsqrt⟩
      have : 0 < t := by linarith [htI.1]
      linarith)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hasDerivAt_f2antideriv_x4f9 hz0 hz0u ht) hint]
  have hlogsqrt : Real.log (Real.sqrt u) = Real.log u / 2 := Real.log_sqrt (by linarith)
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  have ha : Real.log z0 ≠ 0 := ne_of_gt (Real.log_pos hz0)
  have htop : Real.log (Real.log (Real.sqrt u) / (Real.log u - Real.log (Real.sqrt u))) = 0 := by
    rw [hlogsqrt, show Real.log u - Real.log u / 2 = Real.log u / 2 by ring,
      div_self (by positivity)]
    simp
  have hA : Real.log (Real.log (Real.sqrt u) / (Real.log u - Real.log (Real.sqrt u))) /
      Real.log u = 0 := by rw [htop, zero_div]
  have hpos' : 0 < Real.log u - Real.log z0 := by
    have h3 : 0 < Real.log z0 := Real.log_pos hz0
    have hsq : Real.log (z0 ^ 2) ≤ Real.log u := Real.log_le_log (by positivity) hz0u
    rw [Real.log_pow] at hsq
    norm_num at hsq
    linarith
  have hG : Real.log (Real.log z0 / (Real.log u - Real.log z0)) / Real.log u =
      -(Real.log ((Real.log u - Real.log z0) / Real.log z0) / Real.log u) := by
    have hinv : Real.log z0 / (Real.log u - Real.log z0) =
        ((Real.log u - Real.log z0) / Real.log z0)⁻¹ := by
      field_simp
    rw [hinv, Real.log_inv]
    ring
  rw [hA, zero_sub, hG]
  ring

/-- The weight `f2` of P0088 page 15 in closed form. -/

theorem f2Weight_eq_x4f9 {z0 u : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u) :
    f2Weight z0 u =
      (1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) / Real.log u := by
  have hu1 : 1 < u := by nlinarith
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  unfold f2Weight
  rw [f2_integral_closed_x4f9 hz0 hz0u]
  field_simp

/-- `(1 + log r)/(1 + r)` is increasing on `[1, 3/2]`. -/

lemma mono_ratio_log_x4f9 :
    MonotoneOn (fun r : ℝ => (1 + Real.log r) / (1 + r)) (Set.Icc 1 (3 / 2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · -- continuity
    have hlogc : ContinuousOn (fun r : ℝ => Real.log r) (Set.Icc (1:ℝ) (3/2)) :=
      Real.continuousOn_log.mono (by
        intro x hx
        exact ne_of_gt (by linarith [hx.1]))
    exact (continuousOn_const.add hlogc).div (by fun_prop) (by
      intro x hx
      linarith [hx.1])
  · -- differentiability on the interior
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h1, h2⟩ := hx
    have hxpos : 0 < x := by linarith
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.div
    · exact (differentiableAt_const _).add (Real.differentiableAt_log (ne_of_gt hxpos))
    · exact differentiableAt_id.const_add 1
    · linarith
  · -- nonnegative derivative
    intro x hx
    rw [interior_Icc] at hx
    obtain ⟨h1, h2⟩ := hx
    have hxpos : 0 < x := by linarith
    have hdif2 : DifferentiableAt ℝ (fun r : ℝ => (1 + Real.log r)) x := by fun_prop
    have hdif3 : DifferentiableAt ℝ (fun r : ℝ => (1 + r)) x := by fun_prop
    have hden : (1 + x) ≠ 0 := by linarith
    have hderiv : deriv (fun r : ℝ => (1 + Real.log r) / (1 + r)) x
        = ((1 / x) * (1 + x) - (1 + Real.log x)) / (1 + x) ^ 2 := by
      change deriv ((fun r : ℝ => 1 + Real.log r) / (fun r : ℝ => 1 + r)) x = _
      rw [deriv_div hdif2 hdif3 hden]
      simp only [one_div]
      norm_num
    rw [hderiv]
    have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hxpos
    have hxle : x ≤ 3 / 2 := by linarith
    have hxge : 1 ≤ x := by linarith
    have hinv : 1 / x ≥ 2 / 3 := by
      rw [ge_iff_le, le_div_iff₀ hxpos]
      nlinarith
    have hkey : 0 ≤ (1 / x) * (1 + x) - (1 + Real.log x) := by nlinarith
    exact div_nonneg hkey (by positivity)

/-- The weight of `T2` is nondecreasing in the argument on the block window. -/

theorem f2Weight_mono_x4f9 {z0 u v : ℝ} (hz0 : 1 < z0) (hu : z0 ^ 2 ≤ u) (huv : u ≤ v)
    (hv : Real.log v ≤ 5 / 2 * Real.log z0) : f2Weight z0 u ≤ f2Weight z0 v := by
  have hz0pos : 0 < z0 := by linarith
  have ha : 0 < Real.log z0 := Real.log_pos hz0
  have hu1 : 1 < u := by nlinarith
  have hv1 : 1 < v := by linarith
  have hz0v : z0 ^ 2 ≤ v := le_trans hu huv
  have hL1 : 2 * Real.log z0 ≤ Real.log u := by
    have hsq : Real.log (z0 ^ 2) ≤ Real.log u := Real.log_le_log (by positivity) hu
    rw [Real.log_pow] at hsq
    norm_num at hsq
    linarith
  have hL12 : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
  rw [f2Weight_eq_x4f9 hz0 hu, f2Weight_eq_x4f9 hz0 hz0v]
  have e1 : (1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) / Real.log u =
      (1 / Real.log z0) * ((1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) /
        (1 + ((Real.log u - Real.log z0) / Real.log z0))) := by
    have h1 : 1 + (Real.log u - Real.log z0) / Real.log z0 = Real.log u / Real.log z0 := by
      field_simp
      ring
    rw [h1]
    field_simp
  have e2 : (1 + Real.log ((Real.log v - Real.log z0) / Real.log z0)) / Real.log v =
      (1 / Real.log z0) * ((1 + Real.log ((Real.log v - Real.log z0) / Real.log z0)) /
        (1 + ((Real.log v - Real.log z0) / Real.log z0))) := by
    have h1 : 1 + (Real.log v - Real.log z0) / Real.log z0 = Real.log v / Real.log z0 := by
      field_simp
      ring
    rw [h1]
    field_simp
  rw [e1, e2]
  have hr1 : (1:ℝ) ≤ (Real.log u - Real.log z0) / Real.log z0 := by
    rw [le_div_iff₀ ha]
    linarith
  have hr2 : (Real.log v - Real.log z0) / Real.log z0 ≤ 3 / 2 := by
    rw [div_le_iff₀ ha]
    linarith
  have hrr : (Real.log u - Real.log z0) / Real.log z0 ≤ (Real.log v - Real.log z0) / Real.log z0 := by
    rw [div_le_div_iff_of_pos_right ha]
    linarith
  have hmem1 : (Real.log u - Real.log z0) / Real.log z0 ∈ Set.Icc (1:ℝ) (3/2) := ⟨hr1, hrr.trans hr2⟩
  have hmem2 : (Real.log v - Real.log z0) / Real.log z0 ∈ Set.Icc (1:ℝ) (3/2) :=
    ⟨hr1.trans hrr, hr2⟩
  have hmain := mono_ratio_log_x4f9 hmem1 hmem2 hrr
  have hpos : (0:ℝ) < 1 / Real.log z0 := by positivity
  exact mul_le_mul_of_nonneg_left hmain hpos.le

/-! ## T2_bound -/

theorem H_neg_norm_x4f9 (a b s : ℝ) :
    ‖∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-((-s) * x))‖ =
      ‖∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))‖ := by
  have hcongr : (fun x : ℝ => LeanLab.PNTPort.LargeSieve.e (-((-s) * x))) =
      fun x : ℝ => (starRingEnd ℂ) (LeanLab.PNTPort.LargeSieve.e (-(s * x))) := by
    funext x
    have harg : (-s) * x = -(s * x) := by ring
    rw [harg]
    simpa using LeanLab.PNTPort.LargeSieve.e_neg (-(s * x))
  rw [hcongr, intervalIntegral.intervalIntegral_conj, Complex.norm_conj]

theorem kernel_l1_le_x4f9 {U a b : ℝ} (hU : 1 ≤ U) (hab : a ≤ b)
    (hwidth : b - a ≤ 1) :
    (∫ s in (-U)..U,
      ‖((1 - |s| / U : ℝ) : ℂ) * (∫ x in a..b,
        LeanLab.PNTPort.LargeSieve.e (-(s * x)))‖) ≤ 2 + 2 * Real.log U := by
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  let H : ℝ → ℂ := fun s => ∫ x in a..b, LeanLab.PNTPort.LargeSieve.e (-(s * x))
  let K : ℝ → ℝ := fun s => ‖((1 - |s| / U : ℝ) : ℂ) * H s‖
  have hHcont : Continuous H := by
    dsimp [H]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hKcont : Continuous K := by
    dsimp [K]
    exact (Continuous.mul
      (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const U)))
      hHcont).norm
  have hI1 : IntervalIntegrable K volume (-U) (-1) := hKcont.intervalIntegrable _ _
  have hI2 : IntervalIntegrable K volume (-1) 1 := hKcont.intervalIntegrable _ _
  have hI3 : IntervalIntegrable K volume 1 U := hKcont.intervalIntegrable _ _
  have hcenter : (∫ s in (-1 : ℝ)..1, K s) ≤ 2 := by
    have hpt : ∀ s ∈ Set.Icc (-1 : ℝ) 1, K s ≤ 1 := by
      intro s hs
      dsimp [K]
      have hsabs : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2⟩
      have hfac : ‖((1 - |s| / U : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have hdiv0 : 0 ≤ |s| / U := div_nonneg (abs_nonneg _) hU0.le
        have hdiv1 : |s| / U ≤ 1 := (div_le_one hU0).mpr (by linarith [hsabs, hU])
        constructor <;> linarith
      have hH1 : ‖H s‖ ≤ 1 := by dsimp [H]; exact H_norm_le_width_x4f9 a b s hab hwidth
      rw [norm_mul]
      exact (mul_le_mul hfac hH1 (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1)
      hI2 intervalIntegrable_const hpt
    have hconst : (∫ s in (-1 : ℝ)..1, (1 : ℝ)) = 2 := by
      rw [intervalIntegral.integral_const]; norm_num
    rwa [hconst] at hmono
  have hright : (∫ s in (1 : ℝ)..U, K s) ≤ Real.log U := by
    have hpt : ∀ s ∈ Set.Icc (1 : ℝ) U, K s ≤ 1 / s := by
      intro s hs
      dsimp [K]
      have hs1 : (1 : ℝ) ≤ s := hs.1
      have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
      have hsU : s ≤ U := hs.2
      have hsne : s ≠ 0 := hspos.ne'
      have hfac : ‖((1 - |s| / U : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        have habs : |s| = s := abs_of_pos hspos
        have hdiv0 : 0 ≤ s / U := div_nonneg hspos.le hU0.le
        have hdiv1 : s / U ≤ 1 := (div_le_one hU0).mpr hsU
        rw [habs]
        constructor <;> linarith
      have hHinv : ‖H s‖ ≤ 1 / (Real.pi * |s|) := by
        dsimp [H]
        exact H_norm_le_inv_x4f9 a b s hab hsne
      have hpinv : 1 / (Real.pi * |s|) ≤ 1 / s := by
        have habs : |s| = s := abs_of_pos hspos
        rw [habs]
        have hp1 : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hden : s ≤ Real.pi * s := by nlinarith
        exact one_div_le_one_div_of_le hspos hden
      rw [norm_mul]
      calc ‖((1 - |s| / U : ℝ) : ℂ)‖ * ‖H s‖
          ≤ 1 * ‖H s‖ := mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
        _ = ‖H s‖ := one_mul _
        _ ≤ 1 / (Real.pi * |s|) := hHinv
        _ ≤ 1 / s := hpinv
    have hint1 : IntervalIntegrable (fun s : ℝ => 1 / s) volume 1 U := by
      have hc : ContinuousOn (fun s : ℝ => 1 / s) (Set.uIcc 1 U) := by
        apply ContinuousOn.div continuousOn_const continuousOn_id
        intro s hs
        rw [Set.uIcc_of_le hU] at hs
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1)
      exact hc.intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hU hI3 hint1 hpt
    have heval : (∫ s in (1 : ℝ)..U, 1 / s) = Real.log U := by
      have h := integral_one_div_of_pos zero_lt_one hU0
      simpa using h
    rwa [heval] at hmono
  have hleft : (∫ s in (-U)..(-1 : ℝ), K s) ≤ Real.log U := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (1 : ℝ)) (b := U)
      (f := K)
    have hneg : ∀ s : ℝ, K (-s) = K s := by
      intro s
      dsimp [K]
      have hH := H_neg_norm_x4f9 a b s
      have hH' : ‖H (-s)‖ = ‖H s‖ := by simpa [H] using hH
      rw [abs_neg, norm_mul, norm_mul, hH']
    have heq : (∫ s in (-U)..(-1 : ℝ), K s) = ∫ s in (1 : ℝ)..U, K (-s) := by
      rw [← hcomp]
    rw [heq]
    have hcongr : (∫ s in (1 : ℝ)..U, K (-s)) = ∫ s in (1 : ℝ)..U, K s := by
      apply intervalIntegral.integral_congr
      intro s hs
      exact hneg s
    rw [hcongr]
    exact hright
  have hsplit : (∫ s in (-U)..U, K s) =
      (∫ s in (-U)..(-1 : ℝ), K s) + (∫ s in (-1 : ℝ)..1, K s) +
        (∫ s in (1 : ℝ)..U, K s) := by
    have hsplit0 := intervalIntegral.integral_add_adjacent_intervals
      (hI1.trans hI2) hI3
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    rw [← hsplit0, ← hsplit1]
  rw [hsplit]
  linarith [hleft, hcenter, hright]

theorem weighted_cs_interval_x4f9 {a b : ℝ} (hab : a ≤ b) {A Q : ℝ → ℝ}
    (hA : Continuous A) (hQ : Continuous Q) (hA0 : ∀ x, 0 ≤ A x) :
    (∫ x in a..b, A x * Q x) ^ 2 ≤
      (∫ x in a..b, A x) * (∫ x in a..b, A x * Q x ^ 2) := by
  let I0 : ℝ := ∫ x in a..b, A x
  let I1 : ℝ := ∫ x in a..b, A x * Q x
  let I2 : ℝ := ∫ x in a..b, A x * Q x ^ 2
  change I1 ^ 2 ≤ I0 * I2
  have hI0nonneg : 0 ≤ I0 :=
    intervalIntegral.integral_nonneg hab (fun x _ => hA0 x)
  have hF (c : ℝ) : (∫ x in a..b, A x * (Q x - c) ^ 2) =
      I2 - 2 * c * I1 + c ^ 2 * I0 := by
    have hc0 : Continuous (fun x : ℝ => A x) := hA
    have hc1 : Continuous (fun x : ℝ => A x * Q x) := hA.mul hQ
    have hc2 : Continuous (fun x : ℝ => A x * Q x ^ 2) := hA.mul (hQ.pow 2)
    have hc3 : Continuous (fun x : ℝ => (2 * c) * (A x * Q x)) :=
      continuous_const.mul hc1
    have hc4 : Continuous (fun x : ℝ => c ^ 2 * A x) := continuous_const.mul hA
    have hcongr : (fun x : ℝ => A x * (Q x - c) ^ 2) =
        fun x : ℝ => A x * Q x ^ 2 - (2 * c) * (A x * Q x) + c ^ 2 * A x := by
      funext x; ring
    rw [hcongr]
    rw [intervalIntegral.integral_add
      (f := fun x : ℝ => A x * Q x ^ 2 - (2 * c) * (A x * Q x))
      (g := fun x : ℝ => c ^ 2 * A x)
      ((hc2.sub hc3).intervalIntegrable a b) (hc4.intervalIntegrable a b)]
    rw [intervalIntegral.integral_sub
      (f := fun x : ℝ => A x * Q x ^ 2)
      (g := fun x : ℝ => (2 * c) * (A x * Q x))
      (hc2.intervalIntegrable a b) (hc3.intervalIntegrable a b)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hnonneg (c : ℝ) : 0 ≤ I2 - 2 * c * I1 + c ^ 2 * I0 := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hab
      (f := fun x : ℝ => A x * (Q x - c) ^ 2) (fun x _ => mul_nonneg (hA0 x) (sq_nonneg _))
    rwa [hF c] at h
  rcases hI0nonneg.eq_or_lt with hz | hpos
  · have hI0z : I0 = 0 := hz.symm
    have hI1z : I1 = 0 := by
      by_contra hne
      have hq := hnonneg ((I2 + I1 ^ 2 + 1) / (2 * I1))
      have hmul : 2 * ((I2 + I1 ^ 2 + 1) / (2 * I1)) * I1 = I2 + I1 ^ 2 + 1 := by
        field_simp [hne]
      have hsq : ((I2 + I1 ^ 2 + 1) / (2 * I1)) ^ 2 * I0 = 0 := by rw [hI0z]; ring
      nlinarith [sq_nonneg I1]
    rw [hI0z, hI1z]
    simp
  · have hq := hnonneg (I1 / I0)
    have hcalc : I2 - 2 * (I1 / I0) * I1 + (I1 / I0) ^ 2 * I0 =
        I2 - I1 ^ 2 / I0 := by
      field_simp [hpos.ne']
      ring
    rw [hcalc] at hq
    have hle : I1 ^ 2 / I0 ≤ I2 := by linarith
    have := (div_le_iff₀ hpos).mp hle
    nlinarith

theorem convolution_l2_interval_le_x4f9 {A B U : ℝ} (hU : 0 < U) (hAB : A ≤ B)
    {K : ℝ → ℂ} {Q : ℝ → ℂ}
    (hKcont : Continuous K) (hQcont : Continuous Q) :
    (∫ t in A..B, ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2) ≤
      (∫ s in (-U)..U, ‖K s‖) ^ 2 *
        ∫ t in (A - U)..(B + U), ‖Q t‖ ^ 2 := by
  have hnegU : -U ≤ U := by linarith
  let L : ℝ := ∫ s in (-U)..U, ‖K s‖
  have hLnonneg : 0 ≤ L :=
    intervalIntegral.integral_nonneg hnegU (fun _ _ => norm_nonneg _)
  have hpt (t : ℝ) :
      ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2 ≤
        L * ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2 := by
    let As : ℝ → ℝ := fun s => ‖K s‖
    let Bs : ℝ → ℝ := fun s => ‖Q (t + s)‖
    have hAscont : Continuous As := hKcont.norm
    have hBscont : Continuous Bs := (hQcont.comp (continuous_const.add continuous_id)).norm
    have hAs0 : ∀ s, 0 ≤ As s := fun s => norm_nonneg _
    have h1 : ‖∫ s in (-U)..U, K s * Q (t + s)‖ ≤
        ∫ s in (-U)..U, ‖K s * Q (t + s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hnegU
    have h2 : (∫ s in (-U)..U, ‖K s * Q (t + s)‖) =
        ∫ s in (-U)..U, As s * Bs s := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [As, Bs]
      rw [norm_mul]
    have h3 : (∫ s in (-U)..U, As s * Bs s) ^ 2 ≤
        (∫ s in (-U)..U, As s) * (∫ s in (-U)..U, As s * Bs s ^ 2) :=
      weighted_cs_interval_x4f9 hnegU hAscont hBscont hAs0
    have h4 : ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2 ≤
        (∫ s in (-U)..U, As s * Bs s) ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
      rw [h2] at hsq
      exact hsq
    have h5 : (∫ s in (-U)..U, As s) = L := by rfl
    have h6 : (∫ s in (-U)..U, As s * Bs s ^ 2) =
        ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [As, Bs]
    have h3' := h3
    rw [h5, h6] at h3'
    exact h4.trans h3'
  have hinner_cont : Continuous (fun t : ℝ =>
      ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hcc : Continuous (fun p : ℝ × ℝ => ‖K p.2‖ * ‖Q (p.1 + p.2)‖ ^ 2) :=
      (hKcont.comp continuous_snd).norm.mul
        ((hQcont.comp (continuous_fst.add continuous_snd)).norm.pow 2)
    exact hcc
  have hleft_cont : Continuous (fun t : ℝ =>
      ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2) := by
    have hH : Continuous (fun t : ℝ => ∫ s in (-U)..U, K s * Q (t + s)) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hcc : Continuous (fun p : ℝ × ℝ => K p.2 * Q (p.1 + p.2)) :=
        (hKcont.comp continuous_snd).mul
          (hQcont.comp (continuous_fst.add continuous_snd))
      exact hcc
    exact (hH.norm).pow 2
  have hmain :
      (∫ t in A..B, ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2) ≤
        L * ∫ t in A..B, ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hAB
      (hleft_cont.intervalIntegrable (μ := volume) A B)
      ((hinner_cont.const_mul L).intervalIntegrable (μ := volume) A B)
      (fun t ht => hpt t)
    calc
      (∫ t in A..B, ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2)
          ≤ ∫ t in A..B, L * ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2 := hmono
      _ = L * ∫ t in A..B, ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2 :=
        intervalIntegral.integral_const_mul L _
  have hprod : IntegrableOn (Function.uncurry (fun s t : ℝ =>
      ‖K s‖ * ‖Q (t + s)‖ ^ 2))
      (Set.uIoc (-U) U ×ˢ Set.uIoc A B) := by
    have hcc : Continuous (Function.uncurry (fun s t : ℝ =>
        ‖K s‖ * ‖Q (t + s)‖ ^ 2)) := by
      have hfun : (Function.uncurry (fun s t : ℝ =>
          ‖K s‖ * ‖Q (t + s)‖ ^ 2)) =
          fun p : ℝ × ℝ => ‖K p.1‖ * ‖Q (p.2 + p.1)‖ ^ 2 := by
        funext p; rfl
      rw [hfun]
      exact (hKcont.comp continuous_fst).norm.mul
        ((hQcont.comp (continuous_snd.add continuous_fst)).norm.pow 2)
    have hbig : IntegrableOn (Function.uncurry (fun s t : ℝ =>
        ‖K s‖ * ‖Q (t + s)‖ ^ 2))
        (Set.Icc (-U) U ×ˢ Set.Icc A B) :=
      ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        hcc.continuousOn
    refine hbig.mono_set ?_
    intro z hz
    rw [Set.mem_prod] at hz ⊢
    constructor
    · have h := hz.1
      rw [Set.uIoc_of_le hnegU] at h
      exact ⟨le_of_lt h.1, h.2⟩
    · have h := hz.2
      rw [Set.uIoc_of_le hAB] at h
      exact ⟨le_of_lt h.1, h.2⟩
  have hright :
      (∫ t in A..B, ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2) ≤
        L * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2 := by
    have hswap := intervalIntegral_intervalIntegral_swap
      (F := fun s t : ℝ => ‖K s‖ * ‖Q (t + s)‖ ^ 2) hprod
    rw [← hswap]
    have hQint : ∀ s : ℝ, (∫ t in A..B, ‖K s‖ * ‖Q (t + s)‖ ^ 2) =
        ‖K s‖ * ∫ t in A..B, ‖Q (t + s)‖ ^ 2 := by
      intro s
      exact intervalIntegral.integral_const_mul (‖K s‖) _
    have hQs_cont : Continuous (fun s : ℝ => ∫ t in A..B, ‖Q (t + s)‖ ^ 2) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      have hcc : Continuous (fun p : ℝ × ℝ => ‖Q (p.2 + p.1)‖ ^ 2) :=
        ((hQcont.comp (continuous_snd.add continuous_fst)).norm.pow 2)
      exact hcc
    have hright_int_L : IntervalIntegrable
        (fun s : ℝ => ‖K s‖ * ∫ t in A..B, ‖Q (t + s)‖ ^ 2) volume (-U) U :=
      (hKcont.norm.mul hQs_cont).intervalIntegrable _ _
    have hright_int_R : IntervalIntegrable
        (fun s : ℝ => ‖K s‖ * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2) volume (-U) U :=
      (hKcont.norm.mul continuous_const).intervalIntegrable _ _
    calc
      (∫ s in (-U)..U, ∫ t in A..B, ‖K s‖ * ‖Q (t + s)‖ ^ 2)
          = ∫ s in (-U)..U, ‖K s‖ * ∫ t in A..B, ‖Q (t + s)‖ ^ 2 := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact hQint s
      _ ≤ ∫ s in (-U)..U, ‖K s‖ * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2 := by
            apply intervalIntegral.integral_mono_on hnegU hright_int_L hright_int_R
            intro s hs
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            have htrans : (∫ t in A..B, ‖Q (t + s)‖ ^ 2) =
                ∫ u in (A + s)..(B + s), ‖Q u‖ ^ 2 :=
              intervalIntegral.integral_comp_add_right (fun u : ℝ => ‖Q u‖ ^ 2) s
            rw [htrans]
            have h1 : A - U ≤ A + s := by linarith [hs.1]
            have h2 : B + s ≤ B + U := by linarith [hs.2]
            have h3 : A + s ≤ B + s := by linarith
            exact intervalIntegral.integral_mono_interval h1 h3 h2
              (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                positivity)
              ((hQcont.norm.pow 2).intervalIntegrable (A - U) (B + U))
      _ = L * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2 := by
            have hrew : (fun s : ℝ => ‖K s‖ * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2) =
                fun s : ℝ => (∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2) * ‖K s‖ := by
              funext s; ring
            rw [hrew, intervalIntegral.integral_const_mul]
            ring
  calc
    (∫ t in A..B, ‖∫ s in (-U)..U, K s * Q (t + s)‖ ^ 2)
        ≤ L * ∫ t in A..B, ∫ s in (-U)..U, ‖K s‖ * ‖Q (t + s)‖ ^ 2 := hmain
    _ ≤ L * (L * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hright hLnonneg
    _ = L ^ 2 * ∫ u in (A - U)..(B + U), ‖Q u‖ ^ 2 := by ring

theorem dirichlet_nat_mul_x4f9 {q : ℕ} (χ : DirichletCharacter ℂ q) (m n : ℕ) :
    χ (m * n) = χ m * χ n := by
  simpa [Nat.cast_mul] using map_mul χ (m : ZMod q) (n : ZMod q)

theorem prime_mul_eq_prime_mul_x4f9 {p r q s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hq : q.Prime) (hs : s.Prime)
    (heq : p * r = q * s) :
    (p = q ∧ r = s) ∨ (p = s ∧ r = q) := by
  have hd : p ∣ q * s := by
    rw [← heq]
    exact dvd_mul_right p r
  rcases hp.dvd_mul.mp hd with hpq | hps
  · left
    have hpqq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    refine ⟨hpqq, ?_⟩
    have heq1 : p * r = p * s := by
      calc p * r = q * s := heq
        _ = p * s := by rw [hpqq]
    exact Nat.mul_left_cancel hp.pos heq1
  · right
    have hpss : p = s := (Nat.prime_dvd_prime_iff_eq hp hs).mp hps
    refine ⟨hpss, ?_⟩
    have heq1 : p * r = p * q := by
      calc p * r = q * s := heq
        _ = q * p := by rw [hpss]
        _ = p * q := mul_comm q p
    exact Nat.mul_left_cancel hp.pos heq1

theorem prime_mul_isSquare_iff_x4f9 {p r : ℕ} (hp : p.Prime) (hr : r.Prime) :
    IsSquare (p * r) ↔ p = r := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists_sq
    have hpd : p ∣ n ^ 2 := hn ▸ dvd_mul_right p r
    obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hpd
    have hpr : r = p * k ^ 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * r = n ^ 2 := hn
        _ = p * (p * k ^ 2) := by rw [hk]; ring
    exact (Nat.prime_dvd_prime_iff_eq hp hr).mp ⟨k ^ 2, hpr⟩
  · rintro rfl
    exact ⟨p, by ring⟩

theorem pair_prod_injOn_x4f9 {F : Finset ℕ} (hF : ∀ p ∈ F, p.Prime) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2)
      ↑((F.product F).filter (fun x => x.1 < x.2)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product] at hx hy
  obtain ⟨⟨hx1, hx2⟩, hxlt⟩ := hx
  obtain ⟨⟨hy1, hy2⟩, hylt⟩ := hy
  have hpr := prime_mul_eq_prime_mul_x4f9 (hF x.1 hx1) (hF x.2 hx2)
    (hF y.1 hy1) (hF y.2 hy2) hxy
  rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hxlt' := hxlt
    rw [h1, h2] at hxlt'
    omega

theorem sum_Icc_eq_sum_range_add_x4f9 (f : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b) :
    (∑ m ∈ Finset.Icc a b, f m) = ∑ j ∈ Finset.range (b + 1 - a), f (a + j) := by
  symm
  apply Finset.sum_bij (fun j _ => a + j)
  · intro j hj
    have hj' : j < b + 1 - a := Finset.mem_range.mp hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j1 h1 j2 h2 heq
    omega
  · intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    exact ⟨m - a, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    rfl

theorem abel_weighted_sum_le_x4f9 {a b : ℕ} {t : ℝ} {w : ℕ → ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : b + 2 ≤ 2 * a)
    (hsmall : t ≤ (2 / 3) * ((a : ℝ) - 1)) (ht : 0 < t)
    (hw0 : ∀ m ∈ Finset.Icc a b, 0 ≤ w m)
    (hwmono : ∀ m ∈ Finset.Icc a b, ∀ l ∈ Finset.Icc a b, m ≤ l → w m ≤ w l)
    (hwmax : ∀ m ∈ Finset.Icc a b, w m ≤ 2) :
    ‖∑ m ∈ Finset.Icc a b, (w m : ℂ) *
      LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ))‖ ≤ 64 * (b : ℝ) / t := by
  let N : ℕ := b + 1 - a
  have hNpos : 0 < N := by dsimp [N]; omega
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  let f : ℕ → ℂ := fun j =>
    LeanLab.PNTPort.LargeSieve.e (t * Real.log ((a + j : ℕ) : ℝ))
  let g : ℕ → ℂ := fun j => (w (a + j) : ℂ)
  have hrew : (∑ m ∈ Finset.Icc a b, (w m : ℂ) *
      LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ)))
      = ∑ j ∈ Finset.range N, f j * g j := by
    rw [sum_Icc_eq_sum_range_add_x4f9
      (fun m : ℕ => (w m : ℂ) * LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ))) hab]
    rw [show b + 1 - a = N from rfl]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp [f, g]
    ring
  have hpsum : ∀ k ≤ N, ‖∑ j ∈ Finset.range k, f j‖ ≤ 16 * (b : ℝ) / t := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Finset.range_zero, Finset.sum_empty, norm_zero]
      exact div_nonneg (mul_nonneg (by norm_num) hbpos.le) ht.le
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hk_eq : (∑ j ∈ Finset.range k, f j) =
          ∑ m ∈ Finset.Icc a (a + k - 1),
            LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ)) := by
        dsimp [f]
        rw [sum_Icc_eq_sum_range_add_x4f9
          (fun m : ℕ => LeanLab.PNTPort.LargeSieve.e (t * Real.log (m : ℝ)))
          (by omega : a ≤ a + k - 1)]
        rw [show a + k - 1 + 1 - a = k by omega]
      rw [hk_eq]
      have hkb : a + k - 1 ≤ b := by dsimp [N] at hk; omega
      have hab' : a ≤ a + k - 1 := by omega
      have hbnd2 : (a + k - 1) + 2 ≤ 2 * a := by omega
      have hsum := sum_e_log_Icc_le_x4f9 (a := a) (b := a + k - 1) (t := t)
        (by omega) ha hab' hbnd2 hsmall ht
      have hcast : ((a + k - 1 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
      refine hsum.trans ?_
      apply div_le_div_of_nonneg_right ?_ ht.le
      nlinarith
  have hparts := Finset.sum_range_by_parts' (f := f) (g := g) (n := N)
  have hparts_mul : (∑ j ∈ Finset.range N, f j * g j) =
      (∑ j ∈ Finset.range N, f j) * g (N - 1) -
        ∑ i ∈ Finset.range (N - 1),
          (∑ j ∈ Finset.range (i + 1), f j) * (g (i + 1) - g i) := by
    simpa only [smul_eq_mul] using hparts
  have hidxN : a + (N - 1) = b := by dsimp [N]; omega
  have hBnormN : ‖g (N - 1)‖ ≤ 2 := by
    dsimp [g]
    rw [hidxN]
    have hmem : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hab, le_rfl⟩
    have hb0 : 0 ≤ w b := hw0 b hmem
    have hb2 : w b ≤ 2 := hwmax b hmem
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]
    exact hb2
  have hvar : ∑ i ∈ Finset.range (N - 1), ‖g (i + 1) - g i‖ ≤ 2 := by
    have hterm : ∀ i ∈ Finset.range (N - 1),
        ‖g (i + 1) - g i‖ = w (a + i + 1) - w (a + i) := by
      intro i hi
      have hi' : i < N - 1 := Finset.mem_range.mp hi
      have h1 : a + i + 1 ≤ b := by dsimp [N] at hi'; omega
      have hm1 : a + i ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hm2 : a + i + 1 ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨by omega, h1⟩
      have hmono := hwmono (a + i) hm1 (a + i + 1) hm2 (by omega)
      dsimp [g]
      rw [show a + (i + 1) = a + i + 1 by omega, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [Finset.sum_congr rfl hterm]
    have htel := Finset.sum_range_sub (fun i => w (a + i)) (N - 1)
    have htel' : (∑ i ∈ Finset.range (N - 1), (w (a + i + 1) - w (a + i)))
        = w (a + (N - 1)) - w (a + 0) := by
      have hae : ∀ i : ℕ, a + (i + 1) = a + i + 1 := fun i => by omega
      simp_rw [hae] at htel
      simpa only [add_zero] using htel
    rw [htel', hidxN, add_zero]
    have hb0 : 0 ≤ w b := hw0 b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have hb2 : w b ≤ 2 := hwmax b (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
    have ha0 : 0 ≤ w a := hw0 a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    linarith
  rw [hrew, hparts_mul]
  have h2 : ‖(∑ j ∈ Finset.range N, f j) * g (N - 1)‖ ≤
      (16 * (b : ℝ) / t) * 2 := by
    rw [norm_mul]
    exact mul_le_mul (hpsum N le_rfl) hBnormN (norm_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) hbpos.le) ht.le)
  have hsumterm :
      ‖∑ i ∈ Finset.range (N - 1),
          (∑ j ∈ Finset.range (i + 1), f j) * (g (i + 1) - g i)‖ ≤
        (16 * (b : ℝ) / t) * 2 := by
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∀ i ∈ Finset.range (N - 1),
        ‖(∑ j ∈ Finset.range (i + 1), f j) * (g (i + 1) - g i)‖ ≤
          (16 * (b : ℝ) / t) * ‖g (i + 1) - g i‖ := by
      intro i hi
      rw [norm_mul]
      have hi_le : i + 1 ≤ N := by
        have := Finset.mem_range.mp hi
        omega
      exact mul_le_mul_of_nonneg_right (hpsum (i + 1) hi_le) (norm_nonneg _)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hvar
      (div_nonneg (mul_nonneg (by norm_num) hbpos.le) ht.le)
  have htri := norm_sub_le
    ((∑ j ∈ Finset.range N, f j) * g (N - 1))
    (∑ i ∈ Finset.range (N - 1),
      (∑ j ∈ Finset.range (i + 1), f j) * (g (i + 1) - g i))
  calc
    ‖(∑ j ∈ Finset.range N, f j) * g (N - 1) -
        ∑ i ∈ Finset.range (N - 1),
          (∑ j ∈ Finset.range (i + 1), f j) * (g (i + 1) - g i)‖
        ≤ ‖(∑ j ∈ Finset.range N, f j) * g (N - 1)‖ +
          ‖∑ i ∈ Finset.range (N - 1),
            (∑ j ∈ Finset.range (i + 1), f j) * (g (i + 1) - g i)‖ := htri
    _ ≤ (16 * (b : ℝ) / t) * 2 + (16 * (b : ℝ) / t) * 2 := add_le_add h2 hsumterm
    _ = 64 * (b : ℝ) / t := by
      field_simp [ht.ne']
      ring

end
end LeanLab.KumchevLiu2007.BlockSplit628.Recut893
