import LeanLab.HardyLittlewood1923.Decomp415c
import LeanLab.HardyLittlewood1923.GammaMoment
import LeanLab.HardyLittlewood1923.Decomp448dHelpersA
import LeanLab.HardyLittlewood1923.Decomp448dHelpersA2
import LeanLab.HardyLittlewood1923.Decomp448dHelpersC

namespace LeanLab.HardyLittlewood1923.Decomp448d
open Complex Real Set Filter MeasureTheory
open scoped Topology
open LeanLab.HardyLittlewood1923.U1438
open LeanLab.HardyLittlewood1923.Decomp276a
open LeanLab.HardyLittlewood1923.Decomp415c
set_option maxRecDepth 100000

theorem L_twentieth_ne_zero_k7q2 {Θ : ℝ} (hΘ1 : Θ < 47 / 64)
    (hZ : LeanLab.HardyLittlewood1923.U1473.NoZerosRightPrim Θ)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) (t : ℝ) :
    DirichletCharacter.LFunction χ ((1 / 5 : ℂ) + t * I) ≠ 0 := by
  intro hzero
  have hρ : U1479.IsNTZero χ ((1 / 5 : ℂ) + t * I) :=
    ⟨hzero, by simp <;> norm_num, by simp <;> norm_num⟩
  have hb := U1479.zero_re_bounds hZ hχ hρ
  have hre : ((1 / 5 : ℂ) + t * I).re = 1 / 5 := by simp
  rw [hre] at hb
  linarith [hb.2]

theorem vertical_integral_le_k7q2 {Θ : ℝ} (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    (hZ : LeanLab.HardyLittlewood1923.U1473.NoZerosRightPrim Θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ (n : ℕ), 4 ≤ n → ∀ (θ : ℝ), |θ| ≤ 2 * π →
        Integrable (fun t : ℝ => Task52.weightedKernel χ (Decomp276b.localY n θ)
            ((1 / 5 : ℂ) + t * I)) ∧
          (∫ t : ℝ, ‖Task52.weightedKernel χ (Decomp276b.localY n θ)
              ((1 / 5 : ℂ) + t * I)‖) ≤
            C * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by
  obtain ⟨CH, hCHpos, hCH⟩ := logDeriv_good_height_k7q2 hΘ0 hΘ1
  obtain ⟨CG, hCGpos, hCG⟩ := gamma_kernel_twentieth_k7q2
  set CD : ℝ := CH * (320 / 21) with hCDdef
  have hCDpos : 0 < CD := by rw [hCDdef]; positivity
  have hpi := Real.pi_lt_four
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C1 : ℝ := (π / 2) ^ (Θ + 1 / 2) + 2 with hC1def
  have hC1pos : 0 < C1 := by rw [hC1def]; positivity
  set C : ℝ := CD * CG * 40 * 16 * 7 * C1 * C1 with hCdef
  have hCpos : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro q _ χ hχ n hn θ hθ
  have hnpos : 0 < n := by omega
  let z : ℂ := Decomp276b.localY n θ
  have hzre : 0 < z.re := by dsimp [z]; exact localY_pos_re_k7q2 hnpos θ
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hznorm : ‖z‖ ≤ 7 := by
    dsimp [z]
    have h := localY_norm_le_k7q2 hn hθ
    have hp := Real.pi_lt_d2
    linarith
  let δ : ℝ := Decomp276c.angularGap n θ
  have hδarg : δ = π / 2 - |Complex.arg z| := by
    dsimp [δ, z, Decomp276c.angularGap]
  have hδ0 : 0 < δ := Decomp276c.angularGap_pos hnpos θ
  have hδlehalfpi : δ ≤ π / 2 := angularGap_le_pi_div_two_k7q2 n θ
  have hδ2 : δ ≤ 2 := by linarith
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q) : 1 ≤ q)
  have hlogqpos : 0 < Real.log ((q : ℝ) + 1) := Real.log_pos (by linarith)
  have hLlog2 : Real.log 2 ≤ Real.log (1 / δ + 2) := by
    apply Real.log_le_log (by norm_num)
    have : 0 < 1 / δ := one_div_pos.mpr hδ0
    linarith
  have hkernel : ∀ t : ℝ,
      ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖ ≤
        CD * CG * 40 * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-(1 / 5 : ℝ)) *
          Real.exp (-(δ * |t|)) := by
    intro t
    have hcast : ((1 / 5 : ℂ)) = ((1 / 5 : ℝ) : ℂ) := by norm_num
    have hd_vert : ∀ ρ : ℂ, U1479.IsNTZero χ ρ →
        (21 / 320 : ℝ) ≤ ‖((1 / 5 : ℂ) + t * I) - ρ‖ := by
      intro ρ hρ
      have hb := U1479.zero_re_bounds hZ hχ hρ
      have hre : (((1 / 5 : ℂ) + t * I) - ρ).re = 1 / 5 - ρ.re := by simp
      have hnorm := Complex.abs_re_le_norm (((1 / 5 : ℂ) + t * I) - ρ)
      rw [hre] at hnorm
      have habs : |1 / 5 - ρ.re| = ρ.re - 1 / 5 := by
        rw [abs_of_nonpos (by linarith [hb.2, hΘ1])]
        ring
      rw [habs] at hnorm
      linarith [hb.2, hΘ1]
    have hd_vert' : ∀ ρ : ℂ, U1479.IsNTZero χ ρ →
        (21 / 320 : ℝ) ≤ ‖((1 / 5 : ℝ) : ℂ) + (t : ℂ) * I - ρ‖ := by
      intro ρ hρ
      simpa [← hcast] using hd_vert ρ hρ
    have hld0 := hCH q χ hχ t (21 / 320) (1 / 5) (by norm_num) (by norm_num)
      hd_vert' (le_refl _) (by linarith [hΘ0])
    have hld : ‖deriv (DirichletCharacter.LFunction χ) ((1 / 5 : ℂ) + t * I) /
        DirichletCharacter.LFunction χ ((1 / 5 : ℂ) + t * I)‖ ≤
        CD * (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4)) := by
      have he1 : (1 / (21 / 320 : ℝ)) = 320 / 21 := by norm_num
      calc
        _ ≤ CH * (1 / (21 / 320 : ℝ)) *
              (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4)) := by
            simpa [← hcast] using hld0
        _ = CD * (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4)) := by
            rw [he1, hCDdef]
    have hgm := hCG z ((1 / 5 : ℂ) + t * I) hzre
      (by simp) (by simp; norm_num)
    have hkg : ‖Complex.Gamma ((1 / 5 : ℂ) + t * I) * z ^ (-((1 / 5 : ℂ) + t * I))‖ ≤
        CG * ‖z‖ ^ (-(1 / 5 : ℝ)) * (1 + |t|) ^ (-(3 / 10 : ℝ)) *
          Real.exp (-(δ * |t|)) := by
      have hre : ((1 / 5 : ℂ) + t * I).re = 1 / 5 := by simp
      have him : ((1 / 5 : ℂ) + t * I).im = t := by simp
      have hgm2 := hgm
      rw [hre, him, ← hδarg] at hgm2
      have hp : (1 / 5 : ℝ) - 1 / 2 = -(3 / 10 : ℝ) := by norm_num
      rw [hp] at hgm2
      exact hgm2
    have hnorm_ker : ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖ =
        ‖deriv (DirichletCharacter.LFunction χ) ((1 / 5 : ℂ) + t * I) /
          DirichletCharacter.LFunction χ ((1 / 5 : ℂ) + t * I)‖ *
          ‖Complex.Gamma ((1 / 5 : ℂ) + t * I) *
            z ^ (-((1 / 5 : ℂ) + t * I))‖ := by
      simp only [Task52.weightedKernel, norm_mul, norm_neg, mul_assoc]
    rw [hnorm_ker]
    have hRHS0 : 0 ≤ CD * (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4)) := by
      have hlogt0 : 0 ≤ Real.log (|t| + 4) := Real.log_nonneg (by
        have ht0 := abs_nonneg t
        linarith)
      exact mul_nonneg hCDpos.le (by linarith [hlogqpos, hlogt0])
    have hprod := mul_le_mul hld hkg (norm_nonneg _) hRHS0
    refine hprod.trans ?_
    have hbase : 0 < 1 + |t| := by positivity
    have hpow_nonneg : 0 ≤ (1 + |t|) ^ (-(3 / 10 : ℝ)) := Real.rpow_nonneg hbase.le _
    have hle1 : (1 + |t|) ^ (-(3 / 10 : ℝ)) ≤ 1 := by
      calc
        (1 + |t|) ^ (-(3 / 10 : ℝ)) ≤ (1 + |t|) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by
            have ht0 := abs_nonneg t
            linarith) (by norm_num)
        _ = 1 := Real.rpow_zero _
    have hlogt_part : (1 + |t|) ^ (-(3 / 10 : ℝ)) * Real.log (|t| + 4) ≤ 20 := by
      have hlogr := Real.log_le_rpow_div (x := |t| + 4) (by positivity)
        (show (0 : ℝ) < 3 / 10 by norm_num)
      have hpow : (|t| + 4) ^ (3 / 10 : ℝ) ≤ 4 * (1 + |t|) ^ (3 / 10 : ℝ) := by
        have hle : |t| + 4 ≤ 4 * (1 + |t|) := by linarith [abs_nonneg t]
        have h1 := Real.rpow_le_rpow (by positivity) hle (show (0 : ℝ) ≤ 3 / 10 by norm_num)
        have hmul : (4 * (1 + |t|)) ^ (3 / 10 : ℝ) =
            4 ^ (3 / 10 : ℝ) * (1 + |t|) ^ (3 / 10 : ℝ) :=
          Real.mul_rpow (by norm_num) hbase.le
        have h4 : (4 : ℝ) ^ (3 / 10 : ℝ) ≤ 4 := by
          calc
            (4 : ℝ) ^ (3 / 10 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := Real.rpow_one _
        rw [hmul] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hbase.le _))
      have h3 : Real.log (|t| + 4) ≤ (10 / 3) * (|t| + 4) ^ (3 / 10 : ℝ) := by
        have h := hlogr
        rw [div_eq_mul_inv, show ((3 / 10 : ℝ))⁻¹ = 10 / 3 by norm_num, mul_comm] at h
        exact h
      have h4 : (10 / 3) * ((|t| + 4) ^ (3 / 10 : ℝ)) ≤
          20 * (1 + |t|) ^ (3 / 10 : ℝ) := by
        calc
          (10 / 3) * (|t| + 4) ^ (3 / 10 : ℝ)
              ≤ (10 / 3) * (4 * (1 + |t|) ^ (3 / 10 : ℝ)) :=
                mul_le_mul_of_nonneg_left hpow (by norm_num)
          _ ≤ 20 * (1 + |t|) ^ (3 / 10 : ℝ) := by
            have hpos := Real.rpow_nonneg hbase.le (3 / 10 : ℝ)
            linarith [hpos]
      have h5 : Real.log (|t| + 4) ≤ 20 * (1 + |t|) ^ (3 / 10 : ℝ) := h3.trans h4
      have hmul := mul_le_mul_of_nonneg_left h5 hpow_nonneg
      have hcomb : (1 + |t|) ^ (-(3 / 10 : ℝ)) * (1 + |t|) ^ (3 / 10 : ℝ) = 1 := by
        rw [← Real.rpow_add hbase]
        have h0 : (-(3 / 10 : ℝ) + 3 / 10) = 0 := by norm_num
        rw [h0, Real.rpow_zero]
      calc
        (1 + |t|) ^ (-(3 / 10 : ℝ)) * Real.log (|t| + 4)
            ≤ (1 + |t|) ^ (-(3 / 10 : ℝ)) *
                (20 * (1 + |t|) ^ (3 / 10 : ℝ)) := hmul
        _ = 20 * ((1 + |t|) ^ (-(3 / 10 : ℝ)) *
              (1 + |t|) ^ (3 / 10 : ℝ)) := by ring
        _ = 20 := by rw [hcomb]; norm_num
    have hlogfac : (1 + |t|) ^ (-(3 / 10 : ℝ)) *
        (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4)) ≤
        40 * Real.log ((q : ℝ) + 1) := by
      have hlogq_part : (1 + |t|) ^ (-(3 / 10 : ℝ)) * (1 + Real.log ((q : ℝ) + 1)) ≤
          1 + Real.log ((q : ℝ) + 1) := by
        have hpos : 0 ≤ 1 + Real.log ((q : ℝ) + 1) := by linarith
        have hA := mul_le_mul_of_nonneg_right hle1 hpos
        simpa using hA
      have hsum : (1 + |t|) ^ (-(3 / 10 : ℝ)) *
            (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4)) =
          (1 + |t|) ^ (-(3 / 10 : ℝ)) * (1 + Real.log ((q : ℝ) + 1)) +
            (1 + |t|) ^ (-(3 / 10 : ℝ)) * Real.log (|t| + 4) := by ring
      rw [hsum]
      have hlt : 1 + Real.log ((q : ℝ) + 1) + 20 ≤ 40 * Real.log ((q : ℝ) + 1) := by
        have hlogq_ge : (0.6 : ℝ) ≤ Real.log ((q : ℝ) + 1) := by
          have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
            (by linarith : (2 : ℝ) ≤ (q : ℝ) + 1)
          linarith [h, Real.log_two_gt_d9]
        linarith [hlogq_ge]
      linarith [hlogq_part, hlogt_part, hlt]
    calc
      (CD * (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4))) *
          (CG * ‖z‖ ^ (-(1 / 5 : ℝ)) * (1 + |t|) ^ (-(3 / 10 : ℝ)) *
            Real.exp (-(δ * |t|)))
          = CD * CG * ‖z‖ ^ (-(1 / 5 : ℝ)) * Real.exp (-(δ * |t|)) *
              ((1 + |t|) ^ (-(3 / 10 : ℝ)) *
                (1 + Real.log ((q : ℝ) + 1) + Real.log (|t| + 4))) := by ring
      _ ≤ CD * CG * ‖z‖ ^ (-(1 / 5 : ℝ)) * Real.exp (-(δ * |t|)) *
              (40 * Real.log ((q : ℝ) + 1)) := by
          have hstep := mul_le_mul_of_nonneg_left hlogfac
            (by positivity : 0 ≤ CD * CG * ‖z‖ ^ (-(1 / 5 : ℝ)) *
              Real.exp (-(δ * |t|)))
          exact hstep
      _ = CD * CG * 40 * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-(1 / 5 : ℝ)) *
            Real.exp (-(δ * |t|)) := by ring
  have hcont : Continuous (fun t : ℝ =>
      Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hLne := L_twentieth_ne_zero_k7q2 hΘ1 hZ hχ t
    have hs1 : ((1 / 5 : ℂ) + t * I) ≠ 1 := by
      intro h
      have hre : (1 / 5 : ℝ) = 1 := by simpa using congr_arg Complex.re h
      exact absurd hre (by norm_num)
    have hd := Task52.weightedKernel_differentiable_off_one χ hz0
      (by rw [show ((1 / 5 : ℂ) + t * I).re = 1 / 5 by simp]; norm_num) hs1 hLne
    have hpath : ContinuousAt (fun u : ℝ => ((1 / 5 : ℂ) + (u : ℂ) * I)) t := by fun_prop
    exact ContinuousAt.comp' (g := Task52.weightedKernel χ z)
      (f := fun u : ℝ => ((1 / 5 : ℂ) + (u : ℂ) * I)) hd.continuousAt hpath
  have hmajor_int : Integrable (fun t : ℝ =>
      CD * CG * 40 * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-(1 / 5 : ℝ)) *
        Real.exp (-(δ * |t|))) := by
    have hbase_int := Task52.integrable_rpow_envelope (p := (0 : ℝ)) (δ := δ)
      (by norm_num) (by norm_num) hδ0
    have hbase_int' : Integrable (fun t : ℝ => Real.exp (-(δ * |t|))) := by
      simpa using hbase_int
    exact hbase_int'.const_mul _
  have hint : Integrable (fun t : ℝ =>
      Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)) := by
    refine Integrable.mono' hmajor_int hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    exact hkernel t
  have hint_norm : (∫ t : ℝ, ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖) ≤
        CD * CG * 40 * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-(1 / 5 : ℝ)) *
          (∫ t : ℝ, Real.exp (-(δ * |t|))) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hint.norm hmajor_int
    filter_upwards [] with t
    exact hkernel t
  have hint_exp : (∫ t : ℝ, Real.exp (-(δ * |t|))) ≤ 16 / δ := by
    have h0 := Task52.integral_rpow_envelope_le (p := (0 : ℝ)) (δ := δ)
      (by norm_num) (by norm_num) hδ0
    have h0' : (∫ t : ℝ, Real.exp (-(δ * |t|))) ≤
        8 * (1 / δ + (1 / δ) ^ (1 : ℝ) * Real.Gamma 1) := by simpa using h0
    rw [Real.Gamma_one, Real.rpow_one] at h0'
    have h12 : 8 * (1 / δ + (1 / δ) * 1) = 16 / δ := by ring
    linarith
  have hbound_norm_int : (∫ t : ℝ, ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖) ≤
        CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
          ‖z‖ ^ (-(1 / 5 : ℝ)) * (1 / δ) := by
    calc
      (∫ t : ℝ, ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖)
          ≤ CD * CG * 40 * Real.log ((q : ℝ) + 1) * ‖z‖ ^ (-(1 / 5 : ℝ)) *
              (16 / δ) := by
          refine hint_norm.trans ?_
          have hfac : 0 ≤ CD * CG * 40 * Real.log ((q : ℝ) + 1) *
              ‖z‖ ^ (-(1 / 5 : ℝ)) := by positivity
          have := mul_le_mul_of_nonneg_left hint_exp hfac
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
      _ = CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
            ‖z‖ ^ (-(1 / 5 : ℝ)) * (1 / δ) := by ring
  have hzpow := rpow_neg_le_const_rpow_neg_k7q2 hzre hznorm
    (by norm_num : (0 : ℝ) ≤ 1 / 5) (by linarith : (1 / 5 : ℝ) ≤ Θ) (by linarith)
  have hpow_cmp : 1 / δ ≤ C1 * δ ^ (-(Θ + 1 / 2)) := by
    rcases le_total δ 1 with hle1 | hgt1
    · have hexp_ge : δ ^ (-1 : ℝ) ≤ δ ^ (-(Θ + 1 / 2)) :=
        Real.rpow_le_rpow_of_exponent_ge hδ0 hle1 (by linarith : -(Θ + 1 / 2) ≤ -1)
      rw [Real.rpow_neg_one] at hexp_ge
      have hC1ge1 : 1 ≤ C1 := by
        rw [hC1def]
        have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < π / 2) (Θ + 1 / 2)
        linarith
      have hm : δ ^ (-(Θ + 1 / 2)) ≤ C1 * δ ^ (-(Θ + 1 / 2)) := by
        have h := mul_le_mul_of_nonneg_right hC1ge1 (Real.rpow_nonneg hδ0.le (-(Θ + 1 / 2)))
        simpa using h
      simpa [one_div] using hexp_ge.trans hm
    · have hδpow_ge : (π / 2) ^ (-(Θ + 1 / 2)) ≤ δ ^ (-(Θ + 1 / 2)) :=
        Real.rpow_le_rpow_of_nonpos hδ0 hδlehalfpi (by linarith)
      have hbase_pos : 0 < (π / 2) ^ (Θ + 1 / 2) :=
        Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < π / 2) _
      have hprod : 1 ≤ (π / 2) ^ (Θ + 1 / 2) * δ ^ (-(Θ + 1 / 2)) := by
        have hcancel : (π / 2) ^ (Θ + 1 / 2) * (π / 2) ^ (-(Θ + 1 / 2)) = 1 := by
          rw [← Real.rpow_add (by linarith : (0 : ℝ) < π / 2)]
          have h0 : Θ + 1 / 2 + -(Θ + 1 / 2) = 0 := by ring
          rw [h0, Real.rpow_zero]
        calc
          (1 : ℝ) = (π / 2) ^ (Θ + 1 / 2) * (π / 2) ^ (-(Θ + 1 / 2)) := hcancel.symm
          _ ≤ (π / 2) ^ (Θ + 1 / 2) * δ ^ (-(Θ + 1 / 2)) :=
            mul_le_mul_of_nonneg_left hδpow_ge hbase_pos.le
      have hC1ge : (π / 2) ^ (Θ + 1 / 2) ≤ C1 := by rw [hC1def]; linarith
      have hpowpos := Real.rpow_pos_of_pos hδ0 (-(Θ + 1 / 2))
      calc
        1 / δ ≤ 1 := by
          rw [one_div, inv_le_iff_one_le_mul₀ hδ0]
          linarith [hgt1]
        _ ≤ (π / 2) ^ (Θ + 1 / 2) * δ ^ (-(Θ + 1 / 2)) := hprod
        _ ≤ C1 * δ ^ (-(Θ + 1 / 2)) := mul_le_mul_of_nonneg_right hC1ge hpowpos.le
  have hC1ge1 : 1 ≤ C1 := by
    rw [hC1def]
    have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < π / 2) (Θ + 1 / 2)
    linarith
  have hlog_ge : 1 ≤ C1 * Real.log (1 / δ + 2) := by
    have hlogpos0 : 0 < Real.log (1 / δ + 2) := hlog2pos.trans_le hLlog2
    have hC1ge2 : 2 ≤ C1 := by
      rw [hC1def]
      have := Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < π / 2) (Θ + 1 / 2)
      linarith
    have hloghalf : (1 / 2 : ℝ) ≤ Real.log (1 / δ + 2) := by
      linarith [hLlog2, Real.log_two_gt_d9]
    have hm := mul_le_mul hC1ge2 hloghalf (by norm_num) (by linarith [hC1pos])
    linarith
  have hδcmp : 1 / δ ≤ C1 * C1 * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2) := by
    have h2 : C1 * δ ^ (-(Θ + 1 / 2)) ≤
        C1 * δ ^ (-(Θ + 1 / 2)) * (C1 * Real.log (1 / δ + 2)) := by
      have hA0 : 0 ≤ C1 * δ ^ (-(Θ + 1 / 2)) := by positivity
      have hm := mul_le_mul_of_nonneg_left hlog_ge hA0
      simpa using hm
    calc
      1 / δ ≤ C1 * δ ^ (-(Θ + 1 / 2)) := hpow_cmp
      _ ≤ C1 * δ ^ (-(Θ + 1 / 2)) * (C1 * Real.log (1 / δ + 2)) := h2
      _ = C1 * C1 * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2) := by ring
  have henv : characterEnvelope Θ n θ =
      ‖z‖ ^ (-Θ) * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2) := by
    dsimp [characterEnvelope, z, δ, Decomp276c.angularGap]
    have hexp : -Θ - 1 / 2 = -(Θ + 1 / 2) := by ring
    rw [hexp]
  have h1 : (∫ t : ℝ, ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖) ≤
      CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
        (7 * ‖z‖ ^ (-Θ)) *
        (C1 * C1 * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2)) := by
    calc
      (∫ t : ℝ, ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖)
          ≤ CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
              ‖z‖ ^ (-(1 / 5 : ℝ)) * (1 / δ) := hbound_norm_int
      _ ≤ CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
              (7 * ‖z‖ ^ (-Θ)) * (1 / δ) := by
          have hfac : 0 ≤ CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
              (1 / δ) := by positivity
          have := mul_le_mul_of_nonneg_left hzpow hfac
          simpa [mul_assoc, mul_comm, mul_left_comm] using this
      _ ≤ CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
              (7 * ‖z‖ ^ (-Θ)) *
              (C1 * C1 * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2)) := by
          have hfac : 0 ≤ CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
              (7 * ‖z‖ ^ (-Θ)) := by positivity
          have := mul_le_mul_of_nonneg_left hδcmp hfac
          simpa [mul_assoc] using this
  refine ⟨hint, ?_⟩
  calc
    (∫ t : ℝ, ‖Task52.weightedKernel χ z ((1 / 5 : ℂ) + t * I)‖)
        ≤ CD * CG * 40 * 16 * Real.log ((q : ℝ) + 1) *
            (7 * ‖z‖ ^ (-Θ)) * (C1 * C1 * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2)) := h1
    _ = C * Real.log ((q : ℝ) + 1) *
          (‖z‖ ^ (-Θ) * δ ^ (-(Θ + 1 / 2)) * Real.log (1 / δ + 2)) := by
        rw [hCdef]; ring
    _ = C * Real.log ((q : ℝ) + 1) * characterEnvelope Θ n θ := by rw [henv]
theorem horizontal_HIntegral_tendsto_zero_k7q2 {Θ : ℝ}
    (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {z : ℂ} (hzre : 0 < z.re) (hzle : ‖z‖ ≤ 7)
    {T η : ℕ → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hTlow : ∀ j : ℕ, (j : ℝ) + 1 ≤ T j) (hTup : ∀ j : ℕ, T j ≤ (j : ℝ) + 2)
    (hη0 : ∀ j : ℕ, 0 < η j) (hηle : ∀ j : ℕ, η j ≤ 1 / 2)
    (hgood : ∀ j : ℕ, ∀ ρ : ℂ, U1479.IsNTZero χ ρ →
      η j ≤ |T j - (|ρ.im|)|)
    (hηbig : ∀ j : ℕ, 1 / η j ≤ B * ((j : ℝ) + 1)) :
    Tendsto (fun j : ℕ => HIntegral (Task52.weightedKernel χ z)
        (1 / 5) ((1 + Θ) / 2) (T j)) atTop (𝓝 0) ∧
    Tendsto (fun j : ℕ => HIntegral (Task52.weightedKernel χ z)
        (1 / 5) ((1 + Θ) / 2) (-(T j))) atTop (𝓝 0) := by
  obtain ⟨CH, hCHpos, hCH⟩ := logDeriv_good_height_k7q2 hΘ0 hΘ1
  obtain ⟨CG, hCGpos, hCG⟩ := gamma_kernel_twentieth_k7q2
  set δ : ℝ := π / 2 - |Complex.arg z| with hδdef
  have hδ0 : 0 < δ := Task52.kernel_decay_pos hzre
  have hq1 : (1 : ℝ) ≤ q := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q) : 1 ≤ q)
  have hlogq0 : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  set Zfac : ℝ := ‖z‖ ^ (-(1 / 5 : ℝ)) + ‖z‖ ^ (-((1 + Θ) / 2)) with hZfac
  have hZfac0 : 0 < Zfac := by
    rw [hZfac]
    have h1 := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) (-(1 / 5 : ℝ))
    have h2 := Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) (-((1 + Θ) / 2))
    linarith
  set Cj : ℝ := CH * CG * B * Zfac * (9 * (7 + Real.log ((q : ℝ) + 1))) with hCjdef
  have hCj0 : 0 ≤ Cj := by rw [hCjdef]; positivity
  have hpoint : ∀ (j : ℕ) (τ : ℝ), |τ| = T j → ∀ σ : ℝ,
      1 / 5 ≤ σ → σ ≤ (1 + Θ) / 2 →
      ‖Task52.weightedKernel χ z ((σ : ℂ) + τ * I)‖ ≤
        Cj * ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ))) := by
    intro j τ hτ σ hσ1 hσ2
    have hgood' : ∀ ρ : ℂ, U1479.IsNTZero χ ρ →
        η j ≤ ‖((σ : ℂ) + τ * I) - ρ‖ := by
      intro ρ hρ
      have h1 := hgood j ρ hρ
      have h2 : |T j - (|ρ.im|)| = |(|τ|) - (|ρ.im|)| := by rw [hτ]
      have h3 : |(|τ|) - (|ρ.im|)| ≤ |τ - ρ.im| := abs_abs_sub_abs_le_abs_sub τ ρ.im
      have h4 : |τ - ρ.im| ≤ ‖((σ : ℂ) + τ * I) - ρ‖ := by
        have := Complex.abs_im_le_norm (((σ : ℂ) + τ * I) - ρ)
        have him : (((σ : ℂ) + τ * I) - ρ).im = τ - ρ.im := by simp
        simpa [him] using this
      linarith
    have hld := hCH q χ hχ τ (η j) σ (hη0 j) (hηle j) hgood' hσ1 hσ2
    have hsre : ((σ : ℂ) + τ * I).re = σ := by simp
    have hsim : ((σ : ℂ) + τ * I).im = τ := by simp
    have hgm := hCG z ((σ : ℂ) + τ * I) hzre
      (by rw [hsre]; exact hσ1)
      (by rw [hsre]; linarith [hσ2, hΘ1])
    have hnorm_ker : ‖Task52.weightedKernel χ z ((σ : ℂ) + τ * I)‖ =
        ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + τ * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + τ * I)‖ *
        ‖Complex.Gamma ((σ : ℂ) + τ * I) * z ^ (-((σ : ℂ) + τ * I))‖ := by
      simp only [Task52.weightedKernel, norm_mul, norm_neg, mul_assoc]
    rw [hnorm_ker]
    have hgm' : ‖Complex.Gamma ((σ : ℂ) + τ * I) *
          z ^ (-((σ : ℂ) + τ * I))‖ ≤
        CG * Zfac * (1 + |τ|) * Real.exp (-(δ * |τ|)) := by
      have hbase_ge1 : (1 : ℝ) ≤ 1 + |τ| := by
        have h := abs_nonneg τ
        linarith
      have hpow_le : (1 + |τ|) ^ (σ - 1 / 2) ≤ (1 + |τ|) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hbase_ge1 (by linarith)
      have hpow_le' : (1 + |τ|) ^ (σ - 1 / 2) ≤ 1 + |τ| := by
        simpa [Real.rpow_one] using hpow_le
      have hzpow_le : ‖z‖ ^ (-σ) ≤ Zfac := by
        rw [hZfac]
        have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rcases le_total 1 ‖z‖ with hge | hle
        · have h := Real.rpow_le_rpow_of_exponent_le hge (by linarith : -σ ≤ -(1 / 5 : ℝ))
          exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hzn.le _))
        · have h := Real.rpow_le_rpow_of_exponent_ge hzn hle
            (by linarith : -((1 + Θ) / 2) ≤ -σ)
          exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg hzn.le _))
      have hgm2 := hgm
      rw [hsre, hsim, ← hδdef] at hgm2
      calc
        ‖Complex.Gamma ((σ : ℂ) + τ * I) * z ^ (-((σ : ℂ) + τ * I))‖
            ≤ CG * ‖z‖ ^ (-σ) * (1 + |τ|) ^ (σ - 1 / 2) *
                Real.exp (-(δ * |τ|)) := hgm2
        _ ≤ CG * Zfac * (1 + |τ|) * Real.exp (-(δ * |τ|)) := by
            have hCG0 := hCGpos.le
            have hE0 := (Real.exp_pos (-(δ * |τ|))).le
            have hP0 : 0 ≤ (1 + |τ|) ^ (σ - 1 / 2) := by positivity
            have hprod := mul_le_mul hzpow_le hpow_le' hP0 hZfac0.le
            have hL := mul_le_mul_of_nonneg_left hprod hCG0
            have hR := mul_le_mul_of_nonneg_right hL hE0
            calc
              CG * ‖z‖ ^ (-σ) * (1 + |τ|) ^ (σ - 1 / 2) *
                    Real.exp (-(δ * |τ|))
                  = CG * (‖z‖ ^ (-σ) * (1 + |τ|) ^ (σ - 1 / 2)) *
                      Real.exp (-(δ * |τ|)) := by ring
              _ ≤ CG * (Zfac * (1 + |τ|)) * Real.exp (-(δ * |τ|)) := hR
              _ = CG * Zfac * (1 + |τ|) * Real.exp (-(δ * |τ|)) := by ring
    have hld' : ‖deriv (DirichletCharacter.LFunction χ) ((σ : ℂ) + τ * I) /
          DirichletCharacter.LFunction χ ((σ : ℂ) + τ * I)‖ ≤
        CH * (B * ((j : ℝ) + 1)) *
          (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
      have hη := hηbig j
      have hS0 : 0 ≤ 1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) := by
        have hlogt : 0 ≤ Real.log (|τ| + 4) := Real.log_nonneg (by
          have := abs_nonneg τ
          linarith)
        linarith
      calc
        _ ≤ CH * (1 / η j) *
              (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := hld
        _ ≤ CH * (B * ((j : ℝ) + 1)) *
              (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
            apply mul_le_mul_of_nonneg_right _ hS0
            apply mul_le_mul_of_nonneg_left hη hCHpos.le
    have hldR0 : 0 ≤ CH * (B * ((j : ℝ) + 1)) *
        (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
      have hlogt0 : 0 ≤ Real.log (|τ| + 4) := Real.log_nonneg (by
        have := abs_nonneg τ
        linarith)
      have hS0 : 0 ≤ 1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) := by
        linarith [hlogq0, hlogt0]
      exact mul_nonneg (mul_nonneg hCHpos.le (mul_nonneg hB0 (by positivity))) hS0
    have hprod := mul_le_mul hld' hgm' (norm_nonneg _) hldR0
    refine hprod.trans ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith
    have hlogt1 : 1 ≤ Real.log (|τ| + 4) := by
      exact (U1463.one_le_log_of_three (n := 3) (by norm_num)).trans
        (Real.log_le_log (by norm_num) (three_le_abs_add_four_k7q2 τ))
    have hS_le : 1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) ≤
        (1 + |τ|) * (Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
      have hτge1 : (1 : ℝ) ≤ |τ| := by
        rw [hτ]; linarith [hTlow j, hj1]
      have hLpos : (1 : ℝ) ≤ Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) := by
        linarith [hlogq0, hlogt1]
      have hprod : (1 : ℝ) ≤ |τ| * (Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by
        have := mul_le_mul hτge1 hLpos (by norm_num) (by linarith [hτge1])
        simpa using this
      have hdist : (1 + |τ|) * (Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) =
          (Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) +
            |τ| * (Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := by ring
      rw [hdist]
      linarith [hprod]
    have hlogsplit : Real.log (((q : ℝ) + 1) * (|τ| + 4)) =
        Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) :=
      Real.log_mul (by positivity) (by positivity)
    have hlog_le_j : Real.log (((q : ℝ) + 1) * (|τ| + 4)) ≤
        (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) := by
      rw [hlogsplit]
      have hlogt_le : Real.log (|τ| + 4) ≤ |τ| + 4 := Real.log_le_self (by positivity)
      have hτj : |τ| = T j := hτ
      have hTle : T j ≤ (j : ℝ) + 2 := hTup j
      have hT1 : T j ≥ (j : ℝ) + 1 := hTlow j
      have hcomb : Real.log ((q : ℝ) + 1) + (|τ| + 4) ≤
          (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) := by
        rw [hτj]
        have h1 : T j + 4 ≤ (j : ℝ) + 6 := by linarith
        have h2 : (j : ℝ) + 6 ≤ 7 * ((j : ℝ) + 1) := by linarith
        have hlogmul : Real.log ((q : ℝ) + 1) ≤
            Real.log ((q : ℝ) + 1) * ((j : ℝ) + 1) := by
          have := mul_le_mul_of_nonneg_left hj1 hlogq0
          simpa using this
        have hrhs : (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) =
            7 * ((j : ℝ) + 1) + Real.log ((q : ℝ) + 1) * ((j : ℝ) + 1) := by ring
        rw [hrhs]
        linarith [h1, h2, hlogmul]
      linarith
    have hpart : (1 + |τ|) ^ 2 * Real.log (((q : ℝ) + 1) * (|τ| + 4)) ≤
        9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3 := by
      have h1 : 1 + |τ| ≤ 3 * ((j : ℝ) + 1) := by
        rw [hτ]; linarith [hTup j]
      have hsq : (1 + |τ|) ^ 2 ≤ 9 * ((j : ℝ) + 1) ^ 2 := by
        have h1' := mul_le_mul h1 h1 (by positivity) (by positivity)
        calc
          (1 + |τ|) ^ 2 = (1 + |τ|) * (1 + |τ|) := by ring
          _ ≤ (3 * ((j : ℝ) + 1)) * (3 * ((j : ℝ) + 1)) := h1'
          _ = 9 * ((j : ℝ) + 1) ^ 2 := by ring
      have hlogpos : 0 ≤ Real.log (((q : ℝ) + 1) * (|τ| + 4)) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith [hq1]
        have h2 : (1 : ℝ) ≤ |τ| + 4 := by
          have := abs_nonneg τ
          linarith
        have hq0 : 0 ≤ (q : ℝ) + 1 := by linarith [hq1]
        calc (1 : ℝ) ≤ (q : ℝ) + 1 := h1
          _ = ((q : ℝ) + 1) * 1 := by ring
          _ ≤ ((q : ℝ) + 1) * (|τ| + 4) :=
            mul_le_mul_of_nonneg_left h2 hq0
      have hmul := mul_le_mul hsq hlog_le_j hlogpos (by positivity)
      calc
        (1 + |τ|) ^ 2 * Real.log (((q : ℝ) + 1) * (|τ| + 4))
            ≤ (9 * ((j : ℝ) + 1) ^ 2) *
                ((7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1)) := hmul
        _ = 9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3 := by ring
    have hstep1 : (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) *
        (1 + |τ|) ≤ 9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3 := by
      have hS' := hS_le
      rw [hlogsplit] at hlog_le_j
      have hS'' : 1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4) ≤
          (1 + |τ|) * (Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) := hS'
      have := mul_le_mul_of_nonneg_right hS'' (by positivity : 0 ≤ 1 + |τ|)
      exact this.trans (by
        have hpart' := hpart
        rw [hlogsplit] at hpart'
        simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using hpart')
    have hstep2 : CH * (B * ((j : ℝ) + 1)) *
          (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) *
          (CG * Zfac * (1 + |τ|) * Real.exp (-(δ * |τ|))) =
        CH * B * CG * Zfac * ((j : ℝ) + 1) *
          ((1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) * (1 + |τ|)) *
          Real.exp (-(δ * |τ|)) := by ring
    have hexp_j : Real.exp (-(δ * |τ|)) ≤ Real.exp (-(δ * (j : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have hτge : (j : ℝ) ≤ |τ| := by rw [hτ]; linarith [hTlow j]
      have hmul : δ * (j : ℝ) ≤ δ * |τ| := mul_le_mul_of_nonneg_left hτge hδ0.le
      linarith
    calc
      (CH * (B * ((j : ℝ) + 1)) *
          (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4))) *
        (CG * Zfac * (1 + |τ|) * Real.exp (-(δ * |τ|)))
        = CH * B * CG * Zfac * ((j : ℝ) + 1) *
            ((1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) * (1 + |τ|)) *
            Real.exp (-(δ * |τ|)) := hstep2
      _ ≤ CH * B * CG * Zfac * ((j : ℝ) + 1) *
            (9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3) *
            Real.exp (-(δ * (j : ℝ))) := by
          have hA0 : 0 ≤ CH * B * CG * Zfac * ((j : ℝ) + 1) := by
            have h1 : 0 ≤ CH * B := mul_nonneg hCHpos.le hB0
            have h2 : 0 ≤ CG * Zfac := mul_nonneg hCGpos.le hZfac0.le
            have h3 : 0 ≤ (CH * B) * (CG * Zfac) := mul_nonneg h1 h2
            have h4 : 0 ≤ (j : ℝ) + 1 := by positivity
            have := mul_nonneg h3 h4
            simpa [mul_assoc] using this
          have hY0 : 0 ≤ 9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3 :=
            mul_nonneg (mul_nonneg (by norm_num) (by linarith [hlogq0]))
              (pow_nonneg (by positivity) 3)
          have hXE : (1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) * (1 + |τ|) *
                Real.exp (-(δ * |τ|)) ≤
              9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3 *
                Real.exp (-(δ * (j : ℝ))) :=
            mul_le_mul hstep1 hexp_j (Real.exp_pos _).le hY0
          have hAXE := mul_le_mul_of_nonneg_left hXE hA0
          calc
            CH * B * CG * Zfac * ((j : ℝ) + 1) *
                  ((1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) * (1 + |τ|)) *
                  Real.exp (-(δ * |τ|))
                = CH * B * CG * Zfac * ((j : ℝ) + 1) *
                    (((1 + Real.log ((q : ℝ) + 1) + Real.log (|τ| + 4)) * (1 + |τ|)) *
                      Real.exp (-(δ * |τ|))) := by ring
            _ ≤ CH * B * CG * Zfac * ((j : ℝ) + 1) *
                  (9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3 *
                    Real.exp (-(δ * (j : ℝ)))) := hAXE
            _ = CH * B * CG * Zfac * ((j : ℝ) + 1) *
                  (9 * (7 + Real.log ((q : ℝ) + 1)) * ((j : ℝ) + 1) ^ 3) *
                  Real.exp (-(δ * (j : ℝ))) := by ring
      _ = Cj * ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ))) := by
          rw [hCjdef]; ring
  -- HIntegral bounds
  set W : ℝ := (1 + Θ) / 2 - 1 / 5 with hW
  have hW0 : 0 ≤ W := by rw [hW]; linarith
  have hbound_top : ∀ j : ℕ,
      ‖HIntegral (Task52.weightedKernel χ z) (1 / 5) ((1 + Θ) / 2) (T j)‖ ≤
        W * (Cj * ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ)))) := by
    intro j
    have h := U1503.horiz_le
      (g := fun x : ℝ => Task52.weightedKernel χ z ((x : ℂ) + (T j : ℂ) * I))
      (a := (1 / 5 : ℝ)) (b := (1 + Θ) / 2) (H :=
        Cj * ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ)))) (W := W)
      (by linarith [hΘ0]) (by exact le_of_eq hW.symm)
      (by
        exact mul_nonneg (mul_nonneg hCj0 (pow_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) 4))
          (Real.exp_pos _).le)
      (fun x hx1 hx2 =>
        hpoint j (T j) (abs_of_pos (by
          have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith [hTlow j])) x hx1 hx2)
    simpa [HIntegral, mul_comm] using h
  have hbound_bot : ∀ j : ℕ,
      ‖HIntegral (Task52.weightedKernel χ z) (1 / 5) ((1 + Θ) / 2) (-(T j))‖ ≤
        W * (Cj * ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ)))) := by
    intro j
    have habs : |-(T j)| = T j := by
      rw [abs_neg]
      exact abs_of_pos (by
        have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith [hTlow j])
    have h := U1503.horiz_le
      (g := fun x : ℝ => Task52.weightedKernel χ z ((x : ℂ) + ((-(T j) : ℝ) : ℂ) * I))
      (a := (1 / 5 : ℝ)) (b := (1 + Θ) / 2) (H :=
        Cj * ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ)))) (W := W)
      (by linarith [hΘ0]) (by exact le_of_eq hW.symm)
      (by
        exact mul_nonneg (mul_nonneg hCj0 (pow_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1) 4))
          (Real.exp_pos _).le)
      (fun x hx1 hx2 => hpoint j (-(T j)) habs x hx1 hx2)
    simpa [HIntegral, mul_comm] using h
  have htend : Tendsto (fun j : ℕ => W * (Cj * ((j : ℝ) + 1) ^ 4 *
      Real.exp (-(δ * (j : ℝ))))) atTop (𝓝 0) := by
    have hpoly : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ 4 *
        Real.exp (-(δ * (j : ℝ)))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-(δ * x)))
          atTop (𝓝 0) := by
        simpa [neg_mul] using Task52.polynomial_exp_tendsto_zero 4 hδ0
      have hnat : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop
      have hcomp := hreal.comp hnat
      have hfun : ((fun x : ℝ => (1 + x) ^ 4 * Real.exp (-(δ * x))) ∘
          fun j : ℕ => (j : ℝ)) =
          (fun j : ℕ => ((j : ℝ) + 1) ^ 4 * Real.exp (-(δ * (j : ℝ)))) := by
        funext j
        simp [add_comm]
      rw [hfun] at hcomp
      exact hcomp
    simpa [mul_assoc] using (hpoly.const_mul (W * Cj))
  constructor
  · refine squeeze_zero_norm' (Eventually.of_forall fun j => ?_) htend
    simpa [norm_mul] using hbound_top j
  · refine squeeze_zero_norm' (Eventually.of_forall fun j => ?_) htend
    simpa [norm_mul] using hbound_bot j
theorem analyticAt_cpow_neg_k7q2 {z : ℂ} (hzre : 0 < z.re) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => z ^ (-w)) s := by
  have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
  have hzne : z ≠ 0 := Complex.slitPlane_ne_zero hzslit
  have hlin : AnalyticAt ℂ (fun w : ℂ => Complex.log z * (-w)) s :=
    (analyticAt_const (v := Complex.log z) (x := s)).mul analyticAt_id.neg
  refine hlin.cexp'.congr (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [Complex.cpow_def_of_ne_zero hzne]

theorem analyticAt_Gamma_pos_k7q2 {s : ℂ} (hs : 0 < s.re) :
    AnalyticAt ℂ Complex.Gamma s := by
  have hd : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    have hG : DifferentiableAt ℂ Complex.Gamma z := by
      apply Complex.differentiableAt_Gamma
      intro n heq
      have hh := congrArg Complex.re heq
      simp at hh
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      change 0 < z.re at hz
      linarith
    exact hG.differentiableWithinAt
  exact (hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hs

theorem tendsto_mul_logDeriv_k7q2 {f : ℂ → ℂ} {ρ : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f ρ) (hord : analyticOrderAt f ρ = m) :
    Tendsto (fun s => (s - ρ) * (deriv f s / f s)) (𝓝[≠] ρ) (𝓝 (m : ℂ)) := by
  obtain ⟨g, hg, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast).mp hord
  simp only [smul_eq_mul] at hfg
  have hfg' : ∀ᶠ s in 𝓝 ρ, ∀ᶠ u in 𝓝 s, f u = (u - ρ) ^ m * g u := hfg.eventually_nhds
  have hgev : ∀ᶠ s in 𝓝 ρ, AnalyticAt ℂ g s := hg.eventually_analyticAt
  have hg0ev : ∀ᶠ s in 𝓝 ρ, g s ≠ 0 := hg.continuousAt.eventually_ne hg0
  have key : ∀ᶠ s in 𝓝[≠] ρ, (s - ρ) * (deriv f s / f s) =
      m + (s - ρ) * (deriv g s / g s) := by
    filter_upwards [nhdsWithin_le_nhds hfg', nhdsWithin_le_nhds hgev,
      nhdsWithin_le_nhds hg0ev, self_mem_nhdsWithin] with s hs hgs hg0s hsρ
    have hsρ' : s - ρ ≠ 0 := sub_ne_zero.mpr hsρ
    have hd : HasDerivAt (fun u => (u - ρ) ^ m * g u)
        (((m : ℂ) * (s - ρ) ^ (m - 1) * 1 * g s) + (s - ρ) ^ m * deriv g s) s :=
      (((hasDerivAt_id s).sub_const ρ).pow m).mul hgs.differentiableAt.hasDerivAt
    have hderiv : deriv f s =
        (m : ℂ) * (s - ρ) ^ (m - 1) * g s + (s - ρ) ^ m * deriv g s := by
      rw [(hd.congr_of_eventuallyEq hs).deriv]; ring
    have hfs : f s = (s - ρ) ^ m * g s := hs.self_of_nhds
    rw [hderiv, hfs]
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp
    · have hpow : (s - ρ) ^ m = (s - ρ) ^ (m - 1) * (s - ρ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hpow]
      field_simp
  refine Tendsto.congr' (EventuallyEq.symm key) ?_
  have hcont : ContinuousAt (fun s => (s - ρ) * (deriv g s / g s)) ρ := by
    apply ContinuousAt.mul (by fun_prop)
    exact (hg.deriv.continuousAt).div hg.continuousAt hg0
  have h0 : (fun s => (s - ρ) * (deriv g s / g s)) ρ = 0 := by simp
  have ht : Tendsto (fun s => (s - ρ) * (deriv g s / g s)) (𝓝[≠] ρ) (𝓝 0) := by
    have := hcont.tendsto
    simp only [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (tendsto_const_nhds (x := (m : ℂ)) (f := 𝓝[≠] ρ)).add ht
  rw [add_zero] at h2
  exact h2

theorem weightedKernel_meromorphicAt_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z s : ℂ} (hzre : 0 < z.re) (hsre : 0 < s.re)
    (hs1 : s ≠ 1) :
    MeromorphicAt (Task52.weightedKernel χ z) s := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := U1482.L_analyticAt χ hs1
  have hLm : MeromorphicAt (DirichletCharacter.LFunction χ) s := hAn.meromorphicAt
  have hlogm : MeromorphicAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) s := hLm.deriv.div hLm
  have hG : AnalyticAt ℂ Complex.Gamma s := analyticAt_Gamma_pos_k7q2 hsre
  have hcp : AnalyticAt ℂ (fun s : ℂ => z ^ (-s)) s := by
    have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
    exact analyticAt_cpow_neg_k7q2 hzre _
  have hAm : MeromorphicAt (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s :=
    (hG.mul hcp).meromorphicAt
  have h := hlogm.neg.mul hAm
  refine h.congr ?_
  filter_upwards [] with t
  simp only [Task52.weightedKernel, Pi.mul_apply, Pi.neg_apply, div_eq_mul_inv]
  ring

theorem weightedKernel_analyticAt_of_ne_zero_k7q2 {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {z s : ℂ} (hzre : 0 < z.re) (hsre : 0 < s.re)
    (hs1 : s ≠ 1) (hLs : DirichletCharacter.LFunction χ s ≠ 0) :
    AnalyticAt ℂ (Task52.weightedKernel χ z) s := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := U1482.L_analyticAt χ hs1
  have hlog : AnalyticAt ℂ (fun s => deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) s := hAn.deriv.div hAn hLs
  have hG : AnalyticAt ℂ Complex.Gamma s := analyticAt_Gamma_pos_k7q2 hsre
  have hcp : AnalyticAt ℂ (fun s : ℂ => z ^ (-s)) s := by
    have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
    exact analyticAt_cpow_neg_k7q2 hzre _
  have hA : AnalyticAt ℂ (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s := hG.mul hcp
  have h := hlog.neg.mul hA
  refine h.congr ?_
  filter_upwards [] with t
  simp only [Task52.weightedKernel, Pi.mul_apply, Pi.neg_apply, div_eq_mul_inv]
  ring

theorem weightedKernel_order_ge_neg_one_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {z s : ℂ} (hzre : 0 < z.re)
    (hsre : 0 < s.re) (hs1 : s ≠ 1) :
    -1 ≤ meromorphicOrderAt (Task52.weightedKernel χ z) s := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  by_cases hLs : DirichletCharacter.LFunction χ s = 0
  · have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := U1482.L_analyticAt χ hs1
    have hψ : q = 1 ∨ χ ≠ 1 := by
      by_cases hq : q = 1
      · exact Or.inl hq
      · exact Or.inr (U1503.ne_one_of_primitive hχ hq)
    have htop : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ :=
      U1482.L_ord_ne_top χ hψ hs1
    have hord_ne0 : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 :=
      hAn.analyticOrderAt_ne_zero.mpr hLs
    have hLm : MeromorphicAt (DirichletCharacter.LFunction χ) s := hAn.meromorphicAt
    have hordL : meromorphicOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 := by
      rw [hAn.meromorphicOrderAt_eq]
      intro hzero
      apply hord_ne0
      cases h : analyticOrderAt (DirichletCharacter.LFunction χ) s with
      | top => exact absurd h htop
      | coe n =>
          have : (n : ℤ) = 0 := by simpa [h] using hzero
          have hn0 : n = 0 := by exact_mod_cast this
          rw [hn0]; simp
    have hordtop : meromorphicOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ := by
      rw [hAn.meromorphicOrderAt_eq]
      intro hmap
      cases h : analyticOrderAt (DirichletCharacter.LFunction χ) s with
      | top => exact htop h
      | coe n =>
          rw [h] at hmap
          exact absurd hmap (by simp)
    have hlogord : meromorphicOrderAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s) s = -1 :=
      meromorphicOrderAt_logDeriv_eq_neg_one hLm hordL hordtop
    have hG : AnalyticAt ℂ Complex.Gamma s := analyticAt_Gamma_pos_k7q2 hsre
    have hcp : AnalyticAt ℂ (fun s : ℂ => z ^ (-s)) s := by
      have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
      exact analyticAt_cpow_neg_k7q2 hzre _
    have hA : AnalyticAt ℂ (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s := hG.mul hcp
    have hAne : Complex.Gamma s * z ^ (-s) ≠ 0 :=
      mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hsre) (by
        rw [Complex.cpow_ne_zero_iff_of_exponent_ne_zero
          (by intro h; have h' := congr_arg Complex.re h; simp at h'; linarith : (-s : ℂ) ≠ 0)]
        exact hz0)
    have hAord : meromorphicOrderAt (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s = 0 := by
      rw [hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.mpr hAne]
      simp
    have hlogm : MeromorphicAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s) s := hLm.deriv.div hLm
    have hprod_ord : meromorphicOrderAt (Task52.weightedKernel χ z) s =
        meromorphicOrderAt (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s)) s +
        meromorphicOrderAt (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s := by
      have heq : Task52.weightedKernel χ z =
          (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s)) *
          (fun s : ℂ => Complex.Gamma s * z ^ (-s)) := by
        funext u; simp [Task52.weightedKernel, mul_assoc]
      rw [heq]
      exact meromorphicOrderAt_mul hlogm.neg hA.meromorphicAt
    have hnegord : meromorphicOrderAt (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s)) s = -1 := by
      have hf : (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s)) =
          -(fun s => deriv (DirichletCharacter.LFunction χ) s /
            DirichletCharacter.LFunction χ s) := by
        funext u; rfl
      rw [hf, ← meromorphicOrderAt_neg]
      exact hlogord
    rw [hprod_ord, hAord, hnegord]
    simp
  · have hAn := weightedKernel_analyticAt_of_ne_zero_k7q2 χ hzre hsre hs1 hLs
    have hnonneg := hAn.meromorphicOrderAt_nonneg
    exact (by decide : (-1 : WithTop ℤ) ≤ 0).trans hnonneg

theorem weightedKernel_residue_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {z ρ : ℂ} (hzre : 0 < z.re)
    (hρ : U1479.IsNTZero χ ρ) :
    residue (Task52.weightedKernel χ z) ρ =
      -((U1479.mult χ ρ : ℂ) * (Complex.Gamma ρ * z ^ (-ρ))) := by
  have hρ1 : ρ ≠ 1 := by
    intro h
    have := hρ.2.2
    rw [h] at this; norm_num at this
  have hol : 0 < ρ.re := hρ.2.1
  have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) ρ := U1482.L_analyticAt χ hρ1
  have hψ : q = 1 ∨ χ ≠ 1 := by
    by_cases hq : q = 1
    · exact Or.inl hq
    · exact Or.inr (U1503.ne_one_of_primitive hχ hq)
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) ρ ≠ ⊤ :=
    U1482.L_ord_ne_top χ hψ hρ1
  have hord : analyticOrderAt (DirichletCharacter.LFunction χ) ρ =
      analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ :=
    (Nat.cast_analyticOrderNatAt htop).symm
  have ht := tendsto_mul_logDeriv_k7q2 hAn hord
  have hG : AnalyticAt ℂ Complex.Gamma ρ := analyticAt_Gamma_pos_k7q2 hol
  have hcp : AnalyticAt ℂ (fun s : ℂ => z ^ (-s)) ρ := by
    have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
    have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
    exact analyticAt_cpow_neg_k7q2 hzre _
  have hAcont : Tendsto (fun s : ℂ => Complex.Gamma s * z ^ (-s)) (𝓝[≠] ρ)
      (𝓝 (Complex.Gamma ρ * z ^ (-ρ))) :=
    (hG.mul hcp).continuousAt.continuousWithinAt.tendsto
  have hlim := (ht.neg).mul hAcont
  have hlim_eq : (-((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ))) *
        (Complex.Gamma ρ * z ^ (-ρ)) =
      -((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (Complex.Gamma ρ * z ^ (-ρ))) := by ring
  rw [hlim_eq] at hlim
  apply residue_eq_of_tendsto
  have hlim' : Tendsto (fun s : ℂ => (s - ρ) * Task52.weightedKernel χ z s)
      (𝓝[≠] ρ) (𝓝 (-((analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) *
        (Complex.Gamma ρ * z ^ (-ρ))))) := by
    refine hlim.congr' ?_
    filter_upwards with s
    simp only [Task52.weightedKernel, logDeriv_apply, Pi.mul_apply, Pi.neg_apply]
    ring
  convert hlim' using 2
  unfold U1479.mult
  push_cast
  ring

theorem weightedKernel_order_eq_neg_one_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {z s : ℂ} (hzre : 0 < z.re)
    (hsre : 0 < s.re) (hs1 : s ≠ 1)
    (hLs : DirichletCharacter.LFunction χ s = 0) :
    meromorphicOrderAt (Task52.weightedKernel χ z) s = -1 := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hzre; simp at hzre
  have hAn : AnalyticAt ℂ (DirichletCharacter.LFunction χ) s := U1482.L_analyticAt χ hs1
  have hψ : q = 1 ∨ χ ≠ 1 := by
    by_cases hq : q = 1
    · exact Or.inl hq
    · exact Or.inr (U1503.ne_one_of_primitive hχ hq)
  have htop : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ :=
    U1482.L_ord_ne_top χ hψ hs1
  have hord_ne0 : analyticOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 :=
    hAn.analyticOrderAt_ne_zero.mpr hLs
  have hLm : MeromorphicAt (DirichletCharacter.LFunction χ) s := hAn.meromorphicAt
  have hordL : meromorphicOrderAt (DirichletCharacter.LFunction χ) s ≠ 0 := by
    rw [hAn.meromorphicOrderAt_eq]
    intro hzero
    apply hord_ne0
    cases h : analyticOrderAt (DirichletCharacter.LFunction χ) s with
    | top => exact absurd h htop
    | coe n =>
        have : (n : ℤ) = 0 := by simpa [h] using hzero
        have hn0 : n = 0 := by exact_mod_cast this
        rw [hn0]; simp
  have hordtop : meromorphicOrderAt (DirichletCharacter.LFunction χ) s ≠ ⊤ := by
    rw [hAn.meromorphicOrderAt_eq]
    intro hmap
    cases h : analyticOrderAt (DirichletCharacter.LFunction χ) s with
    | top => exact htop h
    | coe n =>
        rw [h] at hmap
        exact absurd hmap (by simp)
  have hlogord : meromorphicOrderAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) s = -1 :=
    meromorphicOrderAt_logDeriv_eq_neg_one hLm hordL hordtop
  have hG : AnalyticAt ℂ Complex.Gamma s := analyticAt_Gamma_pos_k7q2 hsre
  have hcp : AnalyticAt ℂ (fun s : ℂ => z ^ (-s)) s := by
    have hzslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hzre)
    exact analyticAt_cpow_neg_k7q2 hzre _
  have hA : AnalyticAt ℂ (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s := hG.mul hcp
  have hAne : Complex.Gamma s * z ^ (-s) ≠ 0 := by
    apply mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos hsre)
    rw [Complex.cpow_ne_zero_iff]
    exact Or.inl hz0
  have hAord : meromorphicOrderAt (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s = 0 := by
    rw [hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.mpr hAne]; simp
  have hlogm : MeromorphicAt (fun s => deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) s := hLm.deriv.div hLm
  have hprod_ord : meromorphicOrderAt (Task52.weightedKernel χ z) s =
      meromorphicOrderAt (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s)) s +
      meromorphicOrderAt (fun s : ℂ => Complex.Gamma s * z ^ (-s)) s := by
    have heq : Task52.weightedKernel χ z =
        (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s)) *
        (fun s : ℂ => Complex.Gamma s * z ^ (-s)) := by
      funext u; simp [Task52.weightedKernel, mul_assoc]
    rw [heq]
    exact meromorphicOrderAt_mul hlogm.neg hA.meromorphicAt
  have hnegord : meromorphicOrderAt (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s)) s = -1 := by
    have hf : (fun s => -(deriv (DirichletCharacter.LFunction χ) s /
        DirichletCharacter.LFunction χ s)) =
        -(fun s => deriv (DirichletCharacter.LFunction χ) s /
          DirichletCharacter.LFunction χ s) := by
      funext u; rfl
    rw [hf, ← meromorphicOrderAt_neg]
    exact hlogord
  rw [hprod_ord, hAord, hnegord]
  simp

theorem weightedKernel_pole_iff_zero_k7q2 {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) {z s : ℂ} (hzre : 0 < z.re)
    (hsre : 0 < s.re) (hs1 : s ≠ 1) :
    meromorphicOrderAt (Task52.weightedKernel χ z) s < 0 ↔
      DirichletCharacter.LFunction χ s = 0 := by
  constructor
  · intro hneg
    by_contra hne
    have hAn := weightedKernel_analyticAt_of_ne_zero_k7q2 χ hzre hsre hs1 hne
    have hnonneg := hAn.meromorphicOrderAt_nonneg
    exact not_lt.mpr hnonneg hneg
  · intro hzero
    rw [weightedKernel_order_eq_neg_one_k7q2 hχ hzre hsre hs1 hzero]
    exact (by decide : (-1 : WithTop ℤ) < 0)

theorem interval_integral_norm_le_full_k7q2 {f : ℝ → ℂ} (hf : Integrable f)
    {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, f t‖ ≤ ∫ t : ℝ, ‖f t‖ := by
  rw [intervalIntegral.integral_of_le hab]
  have h1 : ‖∫ t in Set.Ioc a b, f t‖ ≤ ∫ t in Set.Ioc a b, ‖f t‖ :=
    MeasureTheory.norm_integral_le_integral_norm f
  refine h1.trans ?_
  have hsplit := MeasureTheory.integral_add_compl (μ := MeasureTheory.volume)
    (s := Set.Ioc a b) measurableSet_Ioc hf.norm
  have hnonneg : 0 ≤ ∫ t in (Set.Ioc a b)ᶜ, ‖f t‖ :=
    MeasureTheory.integral_nonneg (fun t => norm_nonneg (f t))
  linarith

lemma rect_edges_k7q2 (f : ℂ → ℂ) (Θ T : ℝ) :
    RectangleIntegral' f ((1 / 5 : ℂ) - T * I) ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I) =
      (1 / (2 * (π : ℂ))) *
          (∫ t in (-T)..T, f ((((1 + Θ) / 2 : ℝ) : ℂ) + (t : ℂ) * I)) -
        (1 / (2 * (π : ℂ))) *
          (∫ t in (-T)..T, f ((1 / 5 : ℂ) + (t : ℂ) * I)) -
        (1 / (2 * (π : ℂ) * I)) *
          (HIntegral f (1 / 5) ((1 + Θ) / 2) T -
            HIntegral f (1 / 5) ((1 + Θ) / 2) (-T)) := by
  have hlo_re : ((1 / 5 : ℂ) - T * I).re = 1 / 5 := by simp
  have hlo_im : ((1 / 5 : ℂ) - T * I).im = -T := by simp
  have hhi_re : ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I).re = (1 + Θ) / 2 := by simp
  have hhi_im : ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I).im = T := by simp
  have hcI : (1 / (2 * (π : ℂ) * I)) * Complex.I = 1 / (2 * (π : ℂ)) := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [hp]
  simp only [RectangleIntegral', RectangleIntegral, VIntegral, smul_eq_mul]
  rw [hlo_re, hlo_im, hhi_re, hhi_im]
  set A : ℂ := 1 / (2 * (π : ℂ)) with hA
  set B : ℂ := 1 / (2 * (π : ℂ) * I) with hB
  have hBI : B * Complex.I = A := by rw [hB, hA]; exact hcI
  rw [mul_sub, mul_add, mul_sub, ← mul_assoc, ← mul_assoc, hBI]
  have hI1 : (∫ y : ℝ in (-T)..T,
        f ((((1 + Θ) / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ t : ℝ in (-T)..T,
        f ((((1 + Θ) / 2 : ℝ) : ℂ) + I * (t : ℂ)) := by
    apply intervalIntegral.integral_congr
    intro y hy
    congr 1
    ring
  have hI2 : (∫ y : ℝ in (-T)..T, f (((1 / 5 : ℝ) : ℂ) + (y : ℂ) * I)) =
      ∫ t : ℝ in (-T)..T, f ((1 / 5 : ℂ) + (t : ℂ) * I) := by
    apply intervalIntegral.integral_congr
    intro y hy
    congr 1
    have hcast5 : ((1 / 5 : ℝ) : ℂ) = (1 / 5 : ℂ) := by norm_num
    rw [hcast5]
  rw [hI1, hI2]
  ring

theorem weightedKernel_rectangle_residues_k7q2 {Θ : ℝ}
    (hΘ0 : 1 / 2 ≤ Θ) (hΘ1 : Θ < 47 / 64)
    (hZ : NoZerosRight Θ) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) {z : ℂ} (hzre : 0 < z.re)
    {T : ℝ} (hT : 0 < T)
    (hgood : ∀ ρ : ℂ, U1479.IsNTZero χ ρ → 0 < |T - (|ρ.im|)|)
    {S0 : Finset ℂ} (hs0 : ∀ ρ, ρ ∈ S0 ↔ U1479.IsNTZero χ ρ ∧ |ρ.im| ≤ T) :
    RectangleIntegral' (Task52.weightedKernel χ z)
        ((1 / 5 : ℂ) - T * I) ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I) =
      ∑ ρ ∈ S0, -((U1479.mult χ ρ : ℂ) * (Complex.Gamma ρ * z ^ (-ρ))) := by
  have hZprim : U1473.NoZerosRightPrim Θ := U1473.noZerosRightPrim_of hZ
  have hσ0gt : Θ < (1 + Θ) / 2 := by linarith [hΘ1]
  have hσ0lt1 : (1 + Θ) / 2 < 1 := by linarith [hΘ1]
  have hlo_re : ((1 / 5 : ℂ) - T * I).re = 1 / 5 := by simp
  have hlo_im : ((1 / 5 : ℂ) - T * I).im = -T := by simp
  have hhi_re : ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I).re = (1 + Θ) / 2 := by simp
  have hhi_im : ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I).im = T := by simp
  have hre_le : ((1 / 5 : ℂ) - T * I).re ≤
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I).re := by
    rw [hlo_re, hhi_re]; linarith [hΘ0]
  have him_le : ((1 / 5 : ℂ) - T * I).im ≤
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I).im := by
    rw [hlo_im, hhi_im]; linarith [hT.le]
  have hmem_rect : ∀ s ∈ Rectangle ((1 / 5 : ℂ) - T * I)
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I),
      1 / 5 ≤ s.re ∧ s.re ≤ (1 + Θ) / 2 ∧ -T ≤ s.im ∧ s.im ≤ T := by
    intro s hs
    rw [mem_Rect hre_le him_le] at hs
    simpa [hlo_re, hhi_re, hlo_im, hhi_im] using hs
  have hmero : MeromorphicOn (Task52.weightedKernel χ z)
      (Rectangle ((1 / 5 : ℂ) - T * I) ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I)) := by
    intro s hs
    have hb := hmem_rect s hs
    have hsre : 0 < s.re := by linarith [hb.1]
    have hslt : s.re < 1 := by linarith [hb.2.1, hσ0lt1]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
    exact weightedKernel_meromorphicAt_k7q2 χ hzre hsre hs1
  have hborder_ne : ∀ s ∈ RectangleBorder ((1 / 5 : ℂ) - T * I)
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I), DirichletCharacter.LFunction χ s ≠ 0 := by
    intro s hs hL
    have hsub := rectangleBorder_subset_rectangle
      ((1 / 5 : ℂ) - T * I) ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I) hs
    have hb := hmem_rect s hsub
    have hsre : 0 < s.re := by linarith [hb.1]
    have hslt : s.re < 1 := by linarith [hb.2.1, hσ0lt1]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
    have hIs : U1479.IsNTZero χ s := ⟨hL, hsre, hslt⟩
    have hbord : s.re = 1 / 5 ∨ s.re = (1 + Θ) / 2 ∨ s.im = -T ∨ s.im = T := by
      simp only [RectangleBorder, Set.mem_union, Complex.mem_reProdIm,
        Set.mem_singleton_iff, hlo_re, hlo_im, hhi_re, hhi_im] at hs
      rcases hs with ((hA | hB) | hC) | hD
      · exact Or.inr (Or.inr (Or.inl (by simpa [hlo_im] using hA.2)))
      · exact Or.inl (by simpa [hlo_re] using hB.1)
      · exact Or.inr (Or.inr (Or.inr (by simpa [hhi_im] using hC.2)))
      · exact Or.inr (Or.inl (by simpa [hhi_re] using hD.1))
    rcases hbord with hre | hre | him | him
    · have hreq : s = ((1 / 5 : ℂ) + (s.im : ℂ) * I) := by
        apply Complex.ext <;> simp [hre]
      rw [hreq] at hL
      exact L_twentieth_ne_zero_k7q2 hΘ1 hZprim hχ s.im hL
    · exact hZ q χ s (by rw [hre]; linarith [hσ0gt]) hs1 hL
    · have habs : |s.im| = T := by rw [him]; simp [abs_of_pos hT]
      have hpos := hgood s hIs
      rw [habs, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
    · have habs : |s.im| = T := by rw [him]; simp [abs_of_pos hT]
      have hpos := hgood s hIs
      rw [habs, sub_self, abs_zero] at hpos
      exact lt_irrefl 0 hpos
  have hpoles_fin : (Rectangle ((1 / 5 : ℂ) - T * I)
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I) ∩
      {s : ℂ | meromorphicOrderAt (Task52.weightedKernel χ z) s < 0}).Finite := by
    refine S0.finite_toSet.subset ?_
    intro s hs
    rcases hs with ⟨hsrect, hsord⟩
    have hb := hmem_rect s hsrect
    have hsre : 0 < s.re := by linarith [hb.1]
    have hslt : s.re < 1 := by linarith [hb.2.1, hσ0lt1]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
    have hLzero : DirichletCharacter.LFunction χ s = 0 :=
      (weightedKernel_pole_iff_zero_k7q2 hχ hzre hsre hs1).mp hsord
    rw [Finset.mem_coe, hs0 s]
    exact ⟨⟨hLzero, hsre, hslt⟩, abs_le.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩
  have hdisj : Disjoint (RectangleBorder ((1 / 5 : ℂ) - T * I)
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I))
      {s : ℂ | meromorphicOrderAt (Task52.weightedKernel χ z) s < 0} := by
    rw [Set.disjoint_left]
    intro s hsborder hsord
    have hsub := rectangleBorder_subset_rectangle
      ((1 / 5 : ℂ) - T * I) ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I) hsborder
    have hb := hmem_rect s hsub
    have hsre : 0 < s.re := by linarith [hb.1]
    have hslt : s.re < 1 := by linarith [hb.2.1, hσ0lt1]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
    have hLzero : DirichletCharacter.LFunction χ s = 0 :=
      (weightedKernel_pole_iff_zero_k7q2 hχ hzre hsre hs1).mp hsord
    exact hborder_ne s hsborder hLzero
  have hsimple : HasSimplePolesOn (Task52.weightedKernel χ z)
      (Rectangle ((1 / 5 : ℂ) - T * I) ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I)) := by
    intro s hs
    have hb := hmem_rect s hs
    have hsre : 0 < s.re := by linarith [hb.1]
    have hslt : s.re < 1 := by linarith [hb.2.1, hσ0lt1]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
    exact weightedKernel_order_ge_neg_one_k7q2 hχ hzre hsre hs1
  have hres := RectangleIntegral'_eq_sumResiduesIn
    (f := Task52.weightedKernel χ z)
    (z := (1 / 5 : ℂ) - T * I) (w := ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I))
    hre_le him_le hmero hdisj hpoles_fin hsimple
  rw [hres]
  have hseteq : Rectangle ((1 / 5 : ℂ) - T * I)
      ((((1 + Θ) / 2 : ℝ) : ℂ) + T * I) ∩
      {s : ℂ | meromorphicOrderAt (Task52.weightedKernel χ z) s < 0} =
      (S0 : Set ℂ) ∩
      {s : ℂ | meromorphicOrderAt (Task52.weightedKernel χ z) s < 0} := by
    ext s
    constructor
    · intro hs
      rcases hs with ⟨hsrect, hsord⟩
      have hb := hmem_rect s hsrect
      have hsre : 0 < s.re := by linarith [hb.1]
      have hslt : s.re < 1 := by linarith [hb.2.1, hσ0lt1]
      have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
      have hIs : U1479.IsNTZero χ s :=
        ⟨(weightedKernel_pole_iff_zero_k7q2 hχ hzre hsre hs1).mp hsord, hsre, hslt⟩
      refine ⟨?_, hsord⟩
      rw [Finset.mem_coe, hs0 s]
      exact ⟨hIs, abs_le.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩
    · intro hs
      rcases hs with ⟨hsS0, hsord⟩
      rw [Finset.mem_coe, hs0 s] at hsS0
      obtain ⟨hIs, himle⟩ := hsS0
      have hZb := U1479.zero_re_bounds hZprim hχ hIs
      have hre1 : (1 / 5 : ℝ) ≤ s.re := by linarith [hZb.2, hΘ1]
      have hre2 : s.re ≤ (1 + Θ) / 2 := by linarith [hZb.1, hΘ1]
      have him1 : -T ≤ s.im := (abs_le.mp himle).1
      have him2 : s.im ≤ T := (abs_le.mp himle).2
      refine ⟨?_, hsord⟩
      rw [mem_Rect hre_le him_le, hlo_re, hhi_re, hlo_im, hhi_im]
      exact ⟨hre1, hre2, him1, him2⟩
  have hzero_out : ∀ s ∈ (S0 : Set ℂ),
      s ∉ {x : ℂ | meromorphicOrderAt (Task52.weightedKernel χ z) x < 0} →
        residue (Task52.weightedKernel χ z) s = 0 := by
    intro s hsS0 hsnot
    rw [Finset.mem_coe, hs0 s] at hsS0
    obtain ⟨hIs, _⟩ := hsS0
    have hsre : 0 < s.re := hIs.2.1
    have hslt : s.re < 1 := hIs.2.2
    have hs1 : s ≠ 1 := by intro h; rw [h] at hslt; norm_num at hslt
    have hord : meromorphicOrderAt (Task52.weightedKernel χ z) s = -1 :=
      weightedKernel_order_eq_neg_one_k7q2 hχ hzre hsre hs1 hIs.1
    have hord_neg : meromorphicOrderAt (Task52.weightedKernel χ z) s < 0 := by
      rw [hord]
      exact (by decide : (-1 : WithTop ℤ) < 0)
    exact absurd hord_neg hsnot
  rw [sumResiduesIn_inter_eq_of_set_eq hseteq hzero_out]
  rw [sumResiduesIn]
  haveI : Fintype ↥(S0 : Set ℂ) := (S0.finite_toSet).fintype
  rw [tsum_fintype]
  rw [Finset.sum_subtype (p := fun x => x ∈ (S0 : Set ℂ)) S0 (fun _ => Iff.rfl)
    (fun x => -((U1479.mult χ x : ℂ) * (Complex.Gamma x * z ^ (-x))))]
  apply Finset.sum_congr rfl
  intro ρ _
  exact weightedKernel_residue_k7q2 hχ hzre ((hs0 (ρ : ℂ)).mp ρ.2).1

end LeanLab.HardyLittlewood1923.Decomp448d
