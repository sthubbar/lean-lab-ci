import LeanLab.RamareSaouter2003.Decomp419bAuxB_r8m4

namespace LeanLab.RamareSaouter2003.HelpersStage4

open Complex Set Filter Topology MeasureTheory Real
open scoped Topology ComplexConjugate Interval

open LeanLab.RamareSaouter2003.HelpersBacklund_r8m4
open LeanLab.RamareSaouter2003.HelpersArg359g
open LeanLab.RamareSaouter2003.HelpersCount359g
open LeanLab.RamareSaouter2003.HelpersStage2
open LeanLab.RamareSaouter2003.HelpersStage3
open LeanLab.RamareSaouter2003.L1Zeta

private theorem powered_real_eq_re_r8m4 (T : ℝ) (N : ℕ) (z : ℝ) :
    (riemannZeta ((((z + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
      riemannZeta ((((z + 5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 =
      (((riemannZeta ((((z + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N).re : ℝ) : ℂ) := by
  have hc : ((((z + 5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) =
      starRingEnd ℂ ((((z + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp
    ring
  rw [hc, riemannZeta_conj]
  rw [← map_pow]
  rw [Complex.add_conj]
  push_cast
  ring

private theorem powered_analytic_closedBall_r8m4 (T : ℝ) (hT : 1400 ≤ T) (N : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ =>
      (riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
        riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2)
      (Metric.closedBall 0 |(1.32 : ℝ)|) := by
  intro z hz
  have hn : ‖z‖ ≤ (1.32 : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, abs_of_pos (by norm_num : (0 : ℝ) < 1.32)]
      using hz
  have hplus : z + 5 / 4 + (T : ℂ) * I ≠ 1 := by
    intro hh
    have he := congrArg Complex.im hh
    have hab := Complex.abs_im_le_norm z
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat, zero_div,
      add_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_add, Complex.one_im] at he
    have hm : |z.im| = T := by rw [show z.im = -T by linarith, abs_neg, abs_of_nonneg (by linarith)]
    rw [hm] at hab
    linarith
  have hminus : z + 5 / 4 - (T : ℂ) * I ≠ 1 := by
    intro hh
    have he := congrArg Complex.im hh
    have hab := Complex.abs_im_le_norm z
    simp only [Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat,
      zero_div, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_add, Complex.one_im] at he
    have hm : |z.im| = T := by rw [show z.im = T by linarith, abs_of_nonneg (by linarith)]
    rw [hm] at hab
    linarith
  have hp : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + 5 / 4 + (T : ℂ) * I)) z := by
    exact (analyticOn_riemannZeta _ hplus).comp (f := fun w : ℂ => w + 5 / 4 + (T : ℂ) * I)
      (x := z) ((analyticAt_id.add analyticAt_const).add analyticAt_const)
  have hm : AnalyticAt ℂ (fun w : ℂ => riemannZeta (w + 5 / 4 - (T : ℂ) * I)) z := by
    exact (analyticOn_riemannZeta _ hminus).comp (f := fun w : ℂ => w + 5 / 4 - (T : ℂ) * I)
      (x := z) ((analyticAt_id.add analyticAt_const).sub analyticAt_const)
  exact (hp.pow N |>.add (hm.pow N)).div_const

private lemma paired_weight_lower_r8m4 {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b)
    (hab : a * b ≤ (3 / 4 : ℝ) ^ 2) :
    2 * Real.log (4 * 1.32 / 3) ≤ Real.log (1.32 / a) + Real.log (1.32 / b) := by
  have h := Real.log_le_log (mul_pos ha0 hb0) hab
  rw [Real.log_mul ha0.ne' hb0.ne', Real.log_pow] at h
  rw [show (4 * 1.32 / 3 : ℝ) = 1.32 / (3 / 4) by norm_num,
    Real.log_div (by norm_num : (1.32 : ℝ) ≠ 0) (by norm_num : (3 / 4 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (1.32 : ℝ) ≠ 0) ha0.ne',
    Real.log_div (by norm_num : (1.32 : ℝ) ≠ 0) hb0.ne']
  linarith

private lemma single_weight_lower_r8m4 {a : ℝ} (ha0 : 0 < a) (ha : a ≤ 0.18) :
    2 * Real.log (4 * 1.32 / 3) ≤ Real.log (1.32 / a) := by
  have hbase : (0 : ℝ) < 4 * 1.32 / 3 := by norm_num
  have hratio : (4 * 1.32 / 3) ^ 2 ≤ 1.32 / a := by
    have h132 : (4 * 1.32 / 3 : ℝ) = 44 / 25 := by norm_num
    have h1 : (4 * 1.32 / 3 : ℝ) ^ 2 ≤ 22 / 3 := by
      norm_num
    have h2 : (22 / 3 : ℝ) ≤ 1.32 / a := by
      rw [le_div_iff₀ ha0]
      nlinarith
    linarith
  have h := Real.log_le_log (pow_pos hbase 2) hratio
  rwa [Real.log_pow] at h

set_option maxHeartbeats 1000000 in
private theorem pairing_mass_bound_nonneg_r8m4
    (T : ℝ) (hT : 1400 ≤ T) (N : ℕ) (hN : 0 < N)
    (θ : ℝ → ℝ) (hθcont : ContinuousOn θ (Set.Icc (-1 / 4 : ℝ) (5 / 4)))
    (hpow : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      (riemannZeta (((σ : ℂ) + (T : ℂ) * I)) ^ N).re =
        ‖riemannZeta (((σ : ℂ) + (T : ℂ) * I))‖ ^ N *
          Real.cos ((N : ℝ) * θ σ))
    (hrefl : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      |θ (1 / 2 + δ) + θ (1 / 2 - δ) - 2 * θ (1 / 2)| ≤ 1 / T)
    (hG : (riemannZeta ((((5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
      riemannZeta ((((5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 ≠ 0)
    (hA : AnalyticOnNhd ℂ (fun z : ℂ =>
      (riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
        riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2)
      (Metric.closedBall 0 |(1.32 : ℝ)|))
    (hD : 0 ≤ θ (5 / 4) - θ (1 / 2)) :
    (θ (5 / 4) - θ (1 / 2)) / Real.pi ≤
      (Real.circleAverage (fun z : ℂ =>
        Real.log ‖(riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
          riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2‖) 0 1.32 -
        Real.log ‖(riemannZeta (((0 : ℝ) : ℂ) + 5 / 4 + (T : ℂ) * I) ^ N +
          riemannZeta (((0 : ℝ) : ℂ) + 5 / 4 - (T : ℂ) * I) ^ N) / 2‖) /
        (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
        4 / (Real.pi * T) + 3 / (N : ℝ) := by
  classical
  have hT0 : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f : ℂ → ℂ := fun z => (riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
        riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2
  let qlog : ℝ := Real.log (4 * 1.32 / 3)
  have hqlog : 0 < qlog := by
    dsimp only [qlog]
    apply Real.log_pos
    norm_num
  have hR : 0 < (1.32 : ℝ) := by norm_num
  change (θ (5 / 4) - θ (1 / 2)) / Real.pi ≤
      (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 -
        Real.log ‖f 0‖) / (2 * qlog * (N : ℝ)) +
        4 / (Real.pi * T) + 3 / (N : ℝ)
  have hf_analytic : AnalyticOnNhd ℂ f (Metric.closedBall 0 |(1.32 : ℝ)|) := hA
  have hf_analytic' : AnalyticOnNhd ℂ f (Metric.closedBall 0 (1.32 : ℝ)) := by
    simpa only [abs_of_pos hR] using hf_analytic
  have h54c : (5 / 4 : ℂ) = (((5 / 4 : ℝ) : ℂ)) := by norm_num
  have hf0_eq : f 0 = (riemannZeta ((((5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
      riemannZeta ((((5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 := by
    dsimp only [f]
    simp only [zero_add, h54c]
  have hf0_ne : f 0 ≠ 0 := by rw [hf0_eq]; exact hG
  -- nonnegativity of the normalised Jensen mass
  have hJmass_nonneg : 0 ≤ (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 -
      Real.log ‖f 0‖) / (2 * qlog * (N : ℝ)) := by
    have h0 := Backlund585.finite_zero_jensen_analytic f 0 hR hf_analytic' hf0_ne ∅ (by simp)
    have hj0 : 0 ≤ Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 -
        Real.log ‖f 0‖ := by simpa using h0
    exact div_nonneg hj0 (by positivity)
  -- the two integer cutoffs
  let M : ℕ := Nat.floor ((N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi)
  let q : ℕ := Nat.floor (4 * (N : ℝ) / (Real.pi * T)) + 1
  have hq_pos : 0 < q := Nat.succ_pos _
  have hq_gt : 4 * (N : ℝ) / (Real.pi * T) < (q : ℝ) := by
    dsimp only [q]
    simpa using Nat.lt_floor_add_one (4 * (N : ℝ) / (Real.pi * T))
  have hq_pi_ge : 4 * (N : ℝ) / T < (q : ℝ) * Real.pi := by
    have hm := mul_lt_mul_of_pos_right hq_gt Real.pi_pos
    have hleft : (4 * (N : ℝ) / (Real.pi * T)) * Real.pi = 4 * (N : ℝ) / T := by
      field_simp [Real.pi_ne_zero, hT0.ne']
    linarith
  have hNT_lt_qpi : (N : ℝ) / T < (q : ℝ) * Real.pi := by
    have h1 : (N : ℝ) / T < 4 * (N : ℝ) / T := by
      apply div_lt_div_of_pos_right _ hT0
      nlinarith
    linarith
  -- the main input: continuity of the phase
  let gfun : ℝ → ℝ := fun δ => (N : ℝ) * (θ (1 / 2 + δ) - θ (1 / 2))
  let hfun : ℝ → ℝ := fun δ => (N : ℝ) * (θ (1 / 2 - δ) - θ (1 / 2))
  have hgcont : ContinuousOn gfun (Set.Icc (0 : ℝ) (3 / 4)) := by
    have hmap : Set.MapsTo (fun δ : ℝ => (1 / 2 + δ : ℝ))
        (Set.Icc (0 : ℝ) (3 / 4)) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
      intro δ hδ; rw [Set.mem_Icc] at hδ ⊢; constructor <;> linarith [hδ.1, hδ.2]
    have h1 : ContinuousOn (fun δ : ℝ => θ (1 / 2 + δ)) (Set.Icc (0 : ℝ) (3 / 4)) :=
      hθcont.comp (by fun_prop : ContinuousOn (fun δ : ℝ => 1 / 2 + δ) _) hmap
    dsimp only [gfun]
    exact continuousOn_const.mul (h1.sub continuousOn_const)
  have hhcont : ContinuousOn hfun (Set.Icc (0 : ℝ) (3 / 4)) := by
    have hmap : Set.MapsTo (fun δ : ℝ => (1 / 2 - δ : ℝ))
        (Set.Icc (0 : ℝ) (3 / 4)) (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
      intro δ hδ; rw [Set.mem_Icc] at hδ ⊢; constructor <;> linarith [hδ.1, hδ.2]
    have h1 : ContinuousOn (fun δ : ℝ => θ (1 / 2 - δ)) (Set.Icc (0 : ℝ) (3 / 4)) :=
      hθcont.comp (by fun_prop : ContinuousOn (fun δ : ℝ => 1 / 2 - δ) _) hmap
    dsimp only [hfun]
    exact continuousOn_const.mul (h1.sub continuousOn_const)
  have hsum_bound : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4), |gfun δ + hfun δ| ≤ (N : ℝ) / T := by
    intro δ hδ
    have h := hrefl δ hδ
    have heq : gfun δ + hfun δ =
        (N : ℝ) * (θ (1 / 2 + δ) + θ (1 / 2 - δ) - 2 * θ (1 / 2)) := by
      dsimp only [gfun, hfun]; ring
    rw [heq, abs_mul, abs_of_pos hNpos]
    exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using h) hNpos.le
  have hg0 : gfun 0 = 0 := by simp [gfun]
  have hh0 : hfun 0 = 0 := by simp [hfun]
  have hg34 : gfun (3 / 4) = (N : ℝ) * (θ (5 / 4) - θ (1 / 2)) := by
    dsimp only [gfun]
    have harg : (1 / 2 + (3 / 4 : ℝ)) = 5 / 4 := by norm_num
    rw [harg]
  -- Case split on the size of M
  by_cases hMle : M ≤ q + 1
  · have hMpi : (N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi < (M : ℝ) + 1 := by
      dsimp only [M]
      simpa using Nat.lt_floor_add_one ((N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi)
    have hDpi : (θ (5 / 4) - θ (1 / 2)) / Real.pi < ((M : ℝ) + 1) / (N : ℝ) := by
      have heq : (θ (5 / 4) - θ (1 / 2)) / Real.pi =
          ((N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi) / (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [heq]
      exact div_lt_div_of_pos_right hMpi hNpos
    have hMle' : ((M : ℝ) + 1) / (N : ℝ) ≤ ((q : ℝ) + 2) / (N : ℝ) := by
      have : (M : ℝ) + 1 ≤ (q : ℝ) + 2 := by
        have : (M : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hMle
        linarith
      exact div_le_div_of_nonneg_right this hNpos.le
    have hqbound : ((q : ℝ) + 2) / (N : ℝ) ≤ 4 / (Real.pi * T) + 3 / (N : ℝ) := by
      have hqx : (q : ℝ) ≤ 4 * (N : ℝ) / (Real.pi * T) + 1 := by
        dsimp only [q]
        have hfloor := Nat.floor_le (show 0 ≤ 4 * (N : ℝ) / (Real.pi * T) by positivity)
        push_cast
        linarith
      have h1 : ((q : ℝ) + 2) / (N : ℝ) ≤
          (4 * (N : ℝ) / (Real.pi * T) + 3) / (N : ℝ) := by
        apply div_le_div_of_nonneg_right (by linarith) hNpos.le
      refine h1.trans ?_
      field_simp [hNpos.ne', Real.pi_ne_zero, hT0.ne']
      norm_num
    have hmain := hDpi.trans_le (hMle'.trans hqbound)
    linarith [hJmass_nonneg, hmain]
  · have hMge : q + 2 ≤ M := Nat.succ_le_of_lt (lt_of_not_ge hMle)
    let P : ℕ := M - q - 1
    have hPpos : 0 < P := by omega
    -- first passages for the phase on the right
    let r : ℝ := (N : ℝ) * θ (1 / 2)
    let t0 : ℝ := (r - Real.pi / 2) / Real.pi
    let kφ : ℤ := Int.floor t0 + 1
    let φ0 : ℝ := (kφ : ℝ) * Real.pi - (r - Real.pi / 2)
    have hφ0_pos : 0 < φ0 := by
      have hlt : t0 < (kφ : ℝ) := by
        dsimp only [kφ, t0]
        simpa using Int.lt_floor_add_one ((r - Real.pi / 2) / Real.pi)
      have hm := mul_lt_mul_of_pos_right hlt Real.pi_pos
      dsimp only [φ0]
      have hm' : ((r - Real.pi / 2) / Real.pi) * Real.pi < (kφ : ℝ) * Real.pi := hm
      have hdiv : ((r - Real.pi / 2) / Real.pi) * Real.pi = r - Real.pi / 2 := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hφ0_le : φ0 ≤ Real.pi := by
      have hle : (kφ : ℝ) ≤ t0 + 1 := by
        dsimp only [kφ, t0]
        have h := Int.floor_le ((r - Real.pi / 2) / Real.pi)
        push_cast
        linarith
      have hm := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
      dsimp only [φ0]
      have hm' : (kφ : ℝ) * Real.pi ≤ ((r - Real.pi / 2) / Real.pi + 1) * Real.pi := hm
      have hmul : ((r - Real.pi / 2) / Real.pi + 1) * Real.pi =
          (r - Real.pi / 2) + Real.pi := by
        field_simp [Real.pi_ne_zero]
      linarith
    let ψ0 : ℝ := if φ0 = Real.pi then Real.pi else Real.pi - φ0
    have hψ0_pos : 0 < ψ0 := by
      dsimp only [ψ0]
      split_ifs with h
      · exact Real.pi_pos
      · linarith [hφ0_le, hφ0_pos, lt_of_le_of_ne hφ0_le h]
    have hψ0_le : ψ0 ≤ Real.pi := by
      dsimp only [ψ0]
      split_ifs with h
      · exact le_rfl
      · linarith [hφ0_pos]
    have hφ0_level : r + φ0 = Real.pi / 2 + (kφ : ℝ) * Real.pi := by
      dsimp only [φ0]; ring
    have hψ0_level : ∃ kψ : ℤ, r - ψ0 = Real.pi / 2 + (kψ : ℝ) * Real.pi := by
      dsimp only [ψ0]
      split_ifs with h
      · refine ⟨kφ - 2, ?_⟩
        have hh := hφ0_level
        rw [h] at hh
        push_cast
        linarith
      · refine ⟨kφ - 1, ?_⟩
        have hh := hφ0_level
        push_cast
        linarith
    -- first passages on the right
    let levels : Fin M → ℝ := fun j => φ0 + (j : ℝ) * Real.pi
    have hlevels_mono : StrictMono levels := by
      intro i j hij
      have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      dsimp only [levels]
      nlinarith [Real.pi_pos]
    have hlevels_ha : ∀ j, gfun 0 < levels j := by
      intro j
      rw [hg0]
      dsimp only [levels]
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
      nlinarith [Real.pi_pos, hφ0_pos]
    have hlevels_hb : ∀ j, levels j ≤ gfun (3 / 4) := by
      intro j
      rw [hg34]
      dsimp only [levels]
      have hj : (j : ℝ) ≤ (M : ℝ) - 1 := by
        have hlt : (j : ℕ) < M := j.isLt
        have : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      have hMle_ND : (M : ℝ) * Real.pi ≤ (N : ℝ) * (θ (5 / 4) - θ (1 / 2)) := by
        dsimp only [M]
        have hfloor := Nat.floor_le (show 0 ≤ (N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi from
          div_nonneg (mul_nonneg (by positivity) hD) Real.pi_pos.le)
        have := mul_le_mul_of_nonneg_right hfloor Real.pi_pos.le
        have hdiv : ((N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi) * Real.pi =
            (N : ℝ) * (θ (5 / 4) - θ (1 / 2)) := by
          field_simp [Real.pi_ne_zero]
        linarith
      nlinarith [Real.pi_pos, hφ0_le, hj, hMle_ND]
    obtain ⟨δpass, hδmono, hδprop⟩ :=
      Backlund585.first_passages585 (a := (0 : ℝ)) (b := (3 / 4 : ℝ)) (by norm_num)
        hgcont levels hlevels_mono hlevels_ha hlevels_hb
    let jlast : Fin M := ⟨M - 1, by omega⟩
    let jidx : Fin P → Fin M := fun k => ⟨k.val + q + 1, by
      have hk := k.isLt
      dsimp only [P] at hk
      omega⟩
    have hjidx_inj : Function.Injective jidx := by
      intro k1 k2 h
      apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only [jidx] at hv
      omega
    have hjidx_le_last : ∀ k : Fin P, jidx k ≤ jlast := by
      intro k
      apply Fin.le_iff_val_le_val.mpr
      dsimp only [jidx, jlast]
      have hk := k.isLt
      dsimp only [P] at hk
      omega
    have hδ_last_lt : δpass jlast < 3 / 4 := by
      have hle : δpass jlast ≤ 3 / 4 := (hδprop jlast).1.2
      have hge : 0 < δpass jlast := (hδprop jlast).1.1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        apply hG
        have hlevel := (hδprop jlast).2.1
        have hδarg : (1 / 2 + δpass jlast : ℝ) = 5 / 4 := by
          have : δpass jlast = 3 / 4 := heq
          linarith
        have hNtheta : (N : ℝ) * θ (5 / 4) =
            Real.pi / 2 + ((kφ + ((M - 1 : ℕ) : ℤ)) : ℝ) * Real.pi := by
          have h1 : (N : ℝ) * θ (1 / 2 + δpass jlast) - r = gfun (δpass jlast) := by
            dsimp only [gfun]; ring
          have h2 : gfun (δpass jlast) =
              φ0 + (((M - 1 : ℕ) : ℝ)) * Real.pi := by
            rw [hlevel]
          have h3 : r + φ0 = Real.pi / 2 + (kφ : ℝ) * Real.pi := hφ0_level
          rw [← hδarg]
          push_cast
          linarith [h1, h2, h3]
        have hcos : Real.cos ((N : ℝ) * θ (5 / 4)) = 0 := by
          have harg : (N : ℝ) * θ (5 / 4) =
              Real.pi / 2 + (((kφ + ((M - 1 : ℕ) : ℤ)) : ℤ) : ℝ) * Real.pi := by
            rw [hNtheta]
            push_cast
            ring
          rw [harg, Real.cos_add_int_mul_pi (Real.pi / 2) (kφ + ((M - 1 : ℕ) : ℤ)),
            Real.cos_pi_div_two, mul_zero]
        have hσmem : (5 / 4 : ℝ) ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
          rw [Set.mem_Icc]; constructor <;> norm_num
        have hre0 := hpow (5 / 4) hσmem
        rw [hcos, mul_zero] at hre0
        have hf0 : f 0 = 0 := by
          have hpr := powered_real_eq_re_r8m4 T N 0
          have h0 : (0 : ℝ) + 5 / 4 = 5 / 4 := by norm_num
          rw [h0] at hpr
          rw [hre0] at hpr
          have hfeq : f 0 = (riemannZeta ((((5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
              riemannZeta ((((5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 := by
            dsimp only [f]
            have h54c : (((5 / 4 : ℝ)) : ℂ) = (5 / 4 : ℂ) := by norm_num
            simp only [zero_add, h54c]
          rw [hfeq]
          simpa using hpr
        have hfeq2 : (riemannZeta ((((5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
            riemannZeta ((((5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 = f 0 := by
          dsimp only [f]
          have h54c : (((5 / 4 : ℝ)) : ℂ) = (5 / 4 : ℂ) := by norm_num
          simp only [zero_add, h54c]
        rw [hfeq2]
        exact hf0
    -- passage of the left phase below the axis
    obtain ⟨kψ, hkψ_level⟩ := hψ0_level
    have hh_bound_k : ∀ k : Fin P,
        hfun (δpass (jidx k)) < -ψ0 - (k : ℝ) * Real.pi := by
      intro k
      have hδmem : δpass (jidx k) ∈ Set.Icc (0 : ℝ) (3 / 4) := by
        have hp := hδprop (jidx k)
        have hpI := hp.1
        rw [Set.mem_Ioc] at hpI
        rw [Set.mem_Icc]
        constructor
        · exact hpI.1.le
        · have hle := hδmono.monotone (hjidx_le_last k)
          linarith [hpI.1, hpI.2, hδ_last_lt, hle]
      have hsum := hsum_bound (δpass (jidx k)) hδmem
      have hle1 : gfun (δpass (jidx k)) + hfun (δpass (jidx k)) ≤ (N : ℝ) / T :=
        (le_abs_self _).trans hsum
      have hlevel := (hδprop (jidx k)).2.1
      have hgf : gfun (δpass (jidx k)) =
          φ0 + ((k.val + q + 1 : ℕ) : ℝ) * Real.pi := by
        rw [hlevel]
      have hq_lt := hNT_lt_qpi
      have h1 : hfun (δpass (jidx k)) < (q : ℝ) * Real.pi -
          (φ0 + ((k.val + q + 1 : ℕ) : ℝ) * Real.pi) := by
        linarith
      have h2 : (q : ℝ) * Real.pi -
          (φ0 + ((k.val + q + 1 : ℕ) : ℝ) * Real.pi) =
          -φ0 - ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring_nf
      have h3 : -φ0 - ((k.val + 1 : ℕ) : ℝ) * Real.pi <
          -ψ0 - (k : ℝ) * Real.pi := by
        have hkcast : ((k.val : ℕ) : ℝ) = (k : ℝ) := rfl
        have hsum2 : ψ0 ≤ φ0 + Real.pi := by linarith [hψ0_le, hφ0_pos]
        have hcast1 : ((k.val + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
          push_cast [hkcast]
          ring
        rw [hcast1]
        have hsub : -φ0 - ((k : ℝ) + 1) * Real.pi =
            -φ0 - (k : ℝ) * Real.pi - Real.pi := by ring
        rw [hsub]
        linarith [hsum2]
      linarith
    -- first passages for the left phase
    let clev : Fin P → ℝ := fun k => ψ0 + (k : ℝ) * Real.pi
    have hclev_mono : StrictMono clev := by
      intro i j hij
      have hij' : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
      dsimp only [clev]
      have hm := mul_lt_mul_of_pos_right hij' Real.pi_pos
      linarith only [hm]
    have hclev_ha : ∀ k, (fun δ : ℝ => -hfun δ) 0 < clev k := by
      intro k
      have hh0' : -hfun 0 = 0 := by rw [hh0]; norm_num
      change -hfun 0 < clev k
      rw [hh0']
      dsimp only [clev]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
      have hkpi : 0 ≤ (k : ℝ) * Real.pi := mul_nonneg hk0 Real.pi_pos.le
      linarith only [hψ0_pos, hkpi]
    have hlast_ne : (M - 1) < M := by omega
    let klast : Fin P := ⟨P - 1, by omega⟩
    have hjidx_klast : jidx klast = jlast := by
      apply Fin.ext
      dsimp only [jidx, klast, jlast, P]
      omega
    have hclev_hb : ∀ k, clev k ≤ (fun δ : ℝ => -hfun δ) (δpass jlast) := by
      intro k
      have hbk := hh_bound_k klast
      rw [hjidx_klast] at hbk
      have hlt : -hfun (δpass jlast) > clev klast := by
        dsimp only [clev]; linarith
      have hle : k ≤ klast := by
        apply Fin.le_iff_val_le_val.mpr
        dsimp only [klast]
        have hk := k.isLt
        omega
      have hmono := hclev_mono.monotone hle
      linarith
    have hδlast_nonneg : 0 ≤ δpass jlast := le_of_lt (hδprop jlast).1.1
    have hcont_neg_h : ContinuousOn (fun δ : ℝ => -hfun δ)
        (Set.Icc (0 : ℝ) (δpass jlast)) := by
      have hsub : Set.Icc (0 : ℝ) (δpass jlast) ⊆ Set.Icc (0 : ℝ) (3 / 4) := by
        intro x hx; rw [Set.mem_Icc] at hx ⊢; exact ⟨hx.1, hx.2.trans hδ_last_lt.le⟩
      exact (hhcont.mono hsub).neg
    obtain ⟨dprime, hdpm, hdpprop⟩ :=
      Backlund585.first_passages585 (a := (0 : ℝ)) (b := δpass jlast) hδlast_nonneg
        hcont_neg_h clev hclev_mono hclev_ha hclev_hb
    have hdp_gt0 : ∀ k : Fin P, 0 < dprime k := fun k => (hdpprop k).1.1
    have hdp_lt_last : ∀ k : Fin P, dprime k ≤ δpass jlast := fun k => (hdpprop k).1.2
    have hdp_lt_δ : ∀ k : Fin P, dprime k < δpass (jidx k) := by
      intro k
      by_contra hnot
      have hle : δpass (jidx k) ≤ dprime k := le_of_not_gt hnot
      rcases lt_or_eq_of_le hle with hlt | heq
      · have hy : δpass (jidx k) ∈ Set.Ico (0 : ℝ) (dprime k) := by
          refine ⟨((hδprop (jidx k)).1.1).le, hlt⟩
        have h1 := (hdpprop k).2.2 (δpass (jidx k)) hy
        have h2 := hh_bound_k k
        dsimp only [clev] at h1
        linarith only [h1, h2]
      · have h1 := (hdpprop k).2.1
        have h2 := hh_bound_k k
        rw [heq] at h2
        dsimp only [clev] at h1
        linarith only [h1, h2]
    -- define the geometric distances
    let a : Fin P → ℝ := fun k => 3 / 4 - δpass (jidx k)
    let b : Fin P → ℝ := fun k => 3 / 4 + dprime k
    have ha_pos : ∀ k, 0 < a k := by
      intro k
      have hδle : δpass (jidx k) ≤ δpass jlast :=
        hδmono.monotone (hjidx_le_last k)
      dsimp only [a]
      linarith
    have ha_lt : ∀ k, a k < 1.32 := by
      intro k
      have hδle : δpass (jidx k) ≤ δpass jlast :=
        hδmono.monotone (hjidx_le_last k)
      have hδpos : 0 < δpass (jidx k) := (hδprop (jidx k)).1.1
      dsimp only [a]
      linarith only [hδle, hδ_last_lt, hδpos]
    have hb_gt : ∀ k, 0 < b k := by
      intro k; dsimp only [b]; linarith [hdp_gt0 k]
    have ha_lt34 : ∀ k, a k < 3 / 4 := by
      intro k
      dsimp only [a]
      linarith only [(hδprop (jidx k)).1.1]
    have hb_gt34 : ∀ k, (3 / 4 : ℝ) < b k := by
      intro k
      dsimp only [b]
      linarith only [hdp_gt0 k]
    have hb_lt_32 : ∀ k, b k < 3 / 2 := by
      intro k
      have hdp : dprime k < δpass (jidx k) := hdp_lt_δ k
      have hδle : δpass (jidx k) ≤ δpass jlast := hδmono.monotone (hjidx_le_last k)
      have hdp34 : dprime k < 3 / 4 := lt_of_lt_of_le hdp (le_of_lt (lt_of_le_of_lt hδle hδ_last_lt))
      dsimp only [b]
      linarith only [hdp34]
    have hsum_ab : ∀ k, a k + b k ≤ 3 / 2 := by
      intro k
      have hdp : dprime k < δpass (jidx k) := hdp_lt_δ k
      dsimp only [a, b]
      linarith only [hdp]
    have hprod_ab : ∀ k, a k * b k ≤ (3 / 4 : ℝ) ^ 2 := by
      intro k
      have ha := ha_pos k
      have hb := hb_gt k
      have hs := hsum_ab k
      have h1 : 4 * (a k * b k) ≤ (a k + b k) ^ 2 := by
        nlinarith only [sq_nonneg (a k - b k)]
      have hnp : 0 ≤ a k + b k := by linarith only [ha.le, hb.le]
      have h2 : (a k + b k) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        nlinarith only [hs, hnp]
      linarith only [h1, h2]
    -- zeros of the powered zeta at the real points
    have hxp_zero : ∀ k : Fin P, f (((-(a k) : ℝ) : ℂ)) = 0 := by
      intro k
      let σ := 1 / 2 + δpass (jidx k)
      have hσmem : σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
        have hpI := (hδprop (jidx k)).1
        rw [Set.mem_Ioc] at hpI
        rw [Set.mem_Icc]
        dsimp only [σ]
        constructor
        · linarith only [hpI.1]
        · linarith only [hpI.2]
      have hNtheta : (N : ℝ) * θ σ =
          Real.pi / 2 + ((kφ + ((k.val + q + 1 : ℕ) : ℤ)) : ℝ) * Real.pi := by
        have h1 : (N : ℝ) * θ σ - r = gfun (δpass (jidx k)) := by
          dsimp only [gfun, σ]; ring
        have h2 : gfun (δpass (jidx k)) =
            φ0 + ((k.val + q + 1 : ℕ) : ℝ) * Real.pi := by
          have hlevel := (hδprop (jidx k)).2.1
          rw [hlevel]
        have h3 : r + φ0 = Real.pi / 2 + (kφ : ℝ) * Real.pi := hφ0_level
        calc (N : ℝ) * θ σ
            = r + gfun (δpass (jidx k)) := by linarith only [h1]
          _ = r + (φ0 + ((k.val + q + 1 : ℕ) : ℝ) * Real.pi) := by rw [h2]
          _ = (r + φ0) + ((k.val + q + 1 : ℕ) : ℝ) * Real.pi := by ring
          _ = (Real.pi / 2 + (kφ : ℝ) * Real.pi) +
                ((k.val + q + 1 : ℕ) : ℝ) * Real.pi := by rw [h3]
          _ = Real.pi / 2 + ((kφ + ((k.val + q + 1 : ℕ) : ℤ)) : ℝ) * Real.pi := by
                push_cast; ring
      have hcos : Real.cos ((N : ℝ) * θ σ) = 0 := by
        have harg : (N : ℝ) * θ σ =
            Real.pi / 2 + (((kφ + ((k.val + q + 1 : ℕ) : ℤ)) : ℤ) : ℝ) * Real.pi := by
          rw [hNtheta]
          push_cast
          ring
        rw [harg, Real.cos_add_int_mul_pi (Real.pi / 2) (kφ + ((k.val + q + 1 : ℕ) : ℤ)),
          Real.cos_pi_div_two, mul_zero]
      have hre0 := hpow σ hσmem
      rw [hcos, mul_zero] at hre0
      have hzeq : (((-(a k) : ℝ)) : ℂ) =
          (((σ - 5 / 4 : ℝ)) : ℂ) := by
        congr 1; dsimp only [a, σ]; ring
      rw [hzeq]
      have hfeq : f (((σ - 5 / 4 : ℝ) : ℂ)) =
          ((riemannZeta ((((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
            riemannZeta ((((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2) := by
        dsimp only [f]
        have harg1 : ((σ - 5 / 4 : ℝ) : ℂ) + 5 / 4 + (T : ℂ) * I =
            (((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I := by push_cast; ring
        have harg2 : ((σ - 5 / 4 : ℝ) : ℂ) + 5 / 4 - (T : ℂ) * I =
            (((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I := by push_cast; ring
        rw [harg1, harg2]
      rw [hfeq, powered_real_eq_re_r8m4]
      have harg : σ - 5 / 4 + 5 / 4 = σ := by ring
      rw [harg, hre0]
      simp
    have hxm_zero : ∀ k : Fin P, f (((-(b k) : ℝ) : ℂ)) = 0 := by
      intro k
      let σ := 1 / 2 - dprime k
      have hdp0 := hdp_gt0 k
      have hdp_last := hdp_lt_last k
      have hδlast_le := hδ_last_lt
      have hσmem : σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
        have hpI := (hδprop (jidx k)).1
        rw [Set.mem_Ioc] at hpI
        rw [Set.mem_Icc]
        dsimp only [σ]
        constructor
        · linarith only [hdp0, hdp_last, hδ_last_lt]
        · linarith only [hdp0]
      have hfun_eq : hfun (dprime k) = -clev k := by
        have := (hdpprop k).2.1
        dsimp only [clev] at this
        linarith only [this]
      have hNtheta : (N : ℝ) * θ σ =
          Real.pi / 2 + ((kψ - (k : ℤ)) : ℝ) * Real.pi := by
        have h1 : (N : ℝ) * θ σ - r = hfun (dprime k) := by
          dsimp only [hfun, σ]; ring
        have h2 : hfun (dprime k) = -ψ0 - (k : ℝ) * Real.pi := by
          rw [hfun_eq]; dsimp only [clev]; ring
        have h3 : r - ψ0 = Real.pi / 2 + (kψ : ℝ) * Real.pi := hkψ_level
        calc (N : ℝ) * θ σ
            = r + hfun (dprime k) := by linarith only [h1]
          _ = r + (-ψ0 - (k : ℝ) * Real.pi) := by rw [h2]
          _ = (r - ψ0) - (k : ℝ) * Real.pi := by ring
          _ = (Real.pi / 2 + (kψ : ℝ) * Real.pi) - (k : ℝ) * Real.pi := by rw [h3]
          _ = Real.pi / 2 + ((kψ - (k : ℤ)) : ℝ) * Real.pi := by
                push_cast; ring
      have hcos : Real.cos ((N : ℝ) * θ σ) = 0 := by
        have harg : (N : ℝ) * θ σ =
            Real.pi / 2 + (((kψ - (k : ℤ)) : ℤ) : ℝ) * Real.pi := by
          rw [hNtheta]
          push_cast
          ring
        rw [harg, Real.cos_add_int_mul_pi (Real.pi / 2) (kψ - (k : ℤ)),
          Real.cos_pi_div_two, mul_zero]
      have hre0 := hpow σ hσmem
      rw [hcos, mul_zero] at hre0
      have hzeq : (((-(b k) : ℝ)) : ℂ) =
          (((σ - 5 / 4 : ℝ)) : ℂ) := by
        congr 1; dsimp only [b, σ]; ring
      rw [hzeq]
      have hfeq : f (((σ - 5 / 4 : ℝ) : ℂ)) =
          ((riemannZeta ((((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
            riemannZeta ((((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2) := by
        dsimp only [f]
        have harg1 : ((σ - 5 / 4 : ℝ) : ℂ) + 5 / 4 + (T : ℂ) * I =
            (((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I := by push_cast; ring
        have harg2 : ((σ - 5 / 4 : ℝ) : ℂ) + 5 / 4 - (T : ℂ) * I =
            (((σ - 5 / 4 + 5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I := by push_cast; ring
        rw [harg1, harg2]
      rw [hfeq, powered_real_eq_re_r8m4]
      have harg : σ - 5 / 4 + 5 / 4 = σ := by ring
      rw [harg, hre0]
      simp
    -- build the finite zero set and lower-bound its Jensen weight
    let filterP : Finset (Fin P) := Finset.univ.filter (fun k => b k < 1.32)
    let Sxp : Finset ℂ := Finset.univ.image (fun k : Fin P => (((-(a k) : ℝ)) : ℂ))
    let Sxm : Finset ℂ := filterP.image (fun k : Fin P => (((-(b k) : ℝ)) : ℂ))
    let S : Finset ℂ := Sxp ∪ Sxm
    have hinj_xp : Function.Injective (fun k : Fin P => (((-(a k) : ℝ)) : ℂ)) := by
      intro k1 k2 h
      have hreal : -(a k1) = -(a k2) := by
        have := congrArg Complex.re h
        simpa using this
      have haeq : a k1 = a k2 := by linarith
      have hδeq : δpass (jidx k1) = δpass (jidx k2) := by
        dsimp only [a] at haeq
        linarith
      have hj := hδmono.injective hδeq
      exact hjidx_inj hj
    have hinj_xm : Set.InjOn (fun k : Fin P => (((-(b k) : ℝ)) : ℂ)) (filterP : Set (Fin P)) := by
      intro k1 hk1 k2 hk2 h
      have hreal : -(b k1) = -(b k2) := by
        have := congrArg Complex.re h
        simpa using this
      have hbeq : b k1 = b k2 := by linarith
      have hdpeq : dprime k1 = dprime k2 := by
        dsimp only [b] at hbeq
        linarith
      exact hdpm.injective hdpeq
    have hdisjoint : Disjoint Sxp Sxm := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rw [Finset.mem_image] at hz1 hz2
      obtain ⟨k1, _, rfl⟩ := hz1
      obtain ⟨k2, _, h2⟩ := hz2
      have hre : a k1 = b k2 := by
        have := congrArg Complex.re h2
        have h' : b k2 = a k1 := by simpa using this
        exact h'.symm
      have h1 := ha_lt34 k1
      have h2' := hb_gt34 k2
      linarith only [hre, h1, h2']
    have hS_spec : ∀ z ∈ S,
        ‖(0 : ℂ) - z‖ < (1.32 : ℝ) ∧ f z = 0 := by
      intro z hz
      rw [Finset.mem_union] at hz
      rcases hz with hz | hz
      · rw [Finset.mem_image] at hz
        obtain ⟨k, _, rfl⟩ := hz
        refine ⟨?_, hxp_zero k⟩
        rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (ha_pos k)]
        have : a k < 1.32 := ha_lt k
        simpa [abs_of_pos (by norm_num : (0:ℝ) < 1.32)] using this
      · rw [Finset.mem_image] at hz
        obtain ⟨k, hk, rfl⟩ := hz
        have hbk : b k < 1.32 := (Finset.mem_filter.mp hk).2
        refine ⟨?_, hxm_zero k⟩
        rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          abs_of_pos (hb_gt k)]
        have : b k < 1.32 := hbk
        simpa [abs_of_pos (by norm_num : (0:ℝ) < 1.32)] using this
    have hJ := Backlund585.finite_zero_jensen_analytic f 0 hR hf_analytic' hf0_ne S hS_spec
    let w : ℂ → ℝ := fun z => Real.log (1.32 / ‖(0 : ℂ) - z‖)
    have hsum_S : (∑ z ∈ S, w z) =
        (∑ k : Fin P, w (((-(a k) : ℝ) : ℂ))) +
          ∑ k ∈ filterP, w (((-(b k) : ℝ) : ℂ)) := by
      dsimp only [S]
      rw [Finset.sum_union hdisjoint]
      congr 1
      · rw [Finset.sum_image (fun i _ j _ h => hinj_xp h)]
      · rw [Finset.sum_image (fun i hi j hj h => hinj_xm hi hj h)]
    have hfilter_sum : (∑ k ∈ filterP, w (((-(b k) : ℝ) : ℂ))) =
        ∑ k : Fin P, if b k < 1.32 then w (((-(b k) : ℝ) : ℂ)) else 0 := by
      dsimp only [filterP]
      rw [Finset.sum_filter]
    have hterm_ge : ∀ k : Fin P,
        2 * qlog ≤ w (((-(a k) : ℝ) : ℂ)) +
          if b k < 1.32 then w (((-(b k) : ℝ) : ℂ)) else 0 := by
      intro k
      have hwa : w (((-(a k) : ℝ) : ℂ)) = Real.log (1.32 / a k) := by
        dsimp only [w]
        have hnorm : ‖(0 : ℂ) - (((-(a k) : ℝ)) : ℂ)‖ = a k := by
          rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
            abs_of_pos (ha_pos k)]
        rw [hnorm]
      by_cases hb : b k < 1.32
      · rw [if_pos hb, hwa]
        have hwb : w (((-(b k) : ℝ) : ℂ)) = Real.log (1.32 / b k) := by
          dsimp only [w]
          have hnorm : ‖(0 : ℂ) - (((-(b k) : ℝ)) : ℂ)‖ = b k := by
            rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_neg,
              abs_of_pos (hb_gt k)]
          rw [hnorm]
        rw [hwb]
        exact paired_weight_lower_r8m4 (ha_pos k) (hb_gt k) (hprod_ab k)
      · rw [if_neg hb, add_zero, hwa]
        have hbk : 1.32 ≤ b k := le_of_not_gt hb
        have hdple : 57 / 100 ≤ dprime k := by
          dsimp only [b] at hbk; linarith
        have hdplt : dprime k < δpass (jidx k) := hdp_lt_δ k
        have ha_le : a k ≤ 0.18 := by
          dsimp only [a]; linarith
        exact single_weight_lower_r8m4 (ha_pos k) ha_le
    have hsum_ge : (P : ℝ) * (2 * qlog) ≤ ∑ z ∈ S, w z := by
      rw [hsum_S, hfilter_sum, ← Finset.sum_add_distrib]
      have hsum_le : ∑ k : Fin P, (2 * qlog) ≤
          ∑ k : Fin P, (w (((-(a k) : ℝ) : ℂ)) +
            if b k < 1.32 then w (((-(b k) : ℝ) : ℂ)) else 0) :=
        Finset.sum_le_sum (fun k _ => hterm_ge k)
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] using hsum_le
    have hPN_le : (P : ℝ) / (N : ℝ) ≤
        (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 -
          Real.log ‖f 0‖) / (2 * qlog * (N : ℝ)) := by
      have hden : 0 < 2 * qlog * (N : ℝ) := by positivity
      have h := hsum_ge.trans hJ
      have h' : (P : ℝ) * (2 * qlog) ≤
          Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 - Real.log ‖f 0‖ := by
        simpa only [w] using h
      rw [div_le_div_iff₀ hNpos hden]
      nlinarith
    have hMpi : (N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi < (M : ℝ) + 1 := by
      dsimp only [M]
      simpa using Nat.lt_floor_add_one ((N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi)
    have hD_pi : (θ (5 / 4) - θ (1 / 2)) / Real.pi < ((M : ℝ) + 1) / (N : ℝ) := by
      have heq : (θ (5 / 4) - θ (1 / 2)) / Real.pi =
          ((N : ℝ) * (θ (5 / 4) - θ (1 / 2)) / Real.pi) / (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [heq]
      exact div_lt_div_of_pos_right hMpi hNpos
    have hMP : M = P + q + 1 := by
      dsimp only [P]; omega
    have hqdiv : (q : ℝ) / (N : ℝ) ≤ 4 / (Real.pi * T) + 1 / (N : ℝ) := by
      have hqx : (q : ℝ) ≤ 4 * (N : ℝ) / (Real.pi * T) + 1 := by
        dsimp only [q]
        have hfloor := Nat.floor_le (show 0 ≤ 4 * (N : ℝ) / (Real.pi * T) by positivity)
        push_cast
        linarith
      have hdiv := div_le_div_of_nonneg_right hqx hNpos.le
      calc (q : ℝ) / (N : ℝ) ≤ (4 * (N : ℝ) / (Real.pi * T) + 1) / (N : ℝ) := hdiv
        _ = 4 / (Real.pi * T) + 1 / (N : ℝ) := by
          field_simp [hNpos.ne', Real.pi_ne_zero, hT0.ne']
    have hMdiv : ((M : ℝ) + 1) / (N : ℝ) =
        (P : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) + 2 / (N : ℝ) := by
      rw [hMP]
      push_cast
      field_simp [hNpos.ne']
      ring
    have htarget : ((M : ℝ) + 1) / (N : ℝ) ≤
        (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 -
          Real.log ‖f 0‖) / (2 * qlog * (N : ℝ)) +
          4 / (Real.pi * T) + 3 / (N : ℝ) := by
      rw [hMdiv]
      have h2 : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
      have h3 : (3 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
      rw [h2, h3]
      have hsum := add_le_add (add_le_add (add_le_add hPN_le hqdiv)
        (le_refl (1 / (N : ℝ)))) (le_refl (1 / (N : ℝ)))
      simpa only [add_assoc] using hsum
    linarith only [hD_pi, htarget]

private theorem horizontal_phase_eq_r8m4 (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (g : ℝ → ℂ) (hgcont : ContinuousOn g (Set.Icc (-1 / 4 : ℝ) (5 / 4)))
    (hgexp : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      Complex.exp (g σ) = riemannZeta (((σ : ℂ) + (T : ℂ) * I))) :
    (∫ σ in (1 / 2 : ℝ)..(5 / 4),
      logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im =
      (g (5 / 4)).im - (g (1 / 2)).im := by
  classical
  have hT0 : 0 < T := by linarith
  let sFun : ℝ → ℂ := fun σ => (σ : ℂ) + (T : ℂ) * I
  let f : ℝ → ℂ := fun σ => riemannZeta (sFun σ)
  have hne1 : ∀ σ : ℝ, sFun σ ≠ 1 := by
    intro σ h
    have him := congrArg Complex.im h
    have him' : (sFun σ).im = 0 := by simpa using him
    have hre : (sFun σ).im = T := by simp [sFun]
    rw [hre] at him'
    linarith
  have hf_cont : ContinuousOn f (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hline : ContinuousAt sFun σ := by dsimp only [sFun]; fun_prop
    exact (ContinuousAt.comp (g := riemannZeta) (f := sFun) (x := σ)
      ((analyticOn_riemannZeta (sFun σ) (by simpa using hne1 σ)).continuousAt)
      hline).continuousWithinAt
  have hderiv : ∀ σ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 4),
      HasDerivAt f (deriv riemannZeta (sFun σ)) σ := by
    intro σ hσ
    have hline : HasDerivAt sFun 1 σ := by
      have hC : HasDerivAt (fun u : ℂ => u + (T : ℂ) * I) 1 (σ : ℂ) := by
        simpa using (hasDerivAt_id (σ : ℂ)).add_const ((T : ℂ) * I)
      simpa [sFun] using hC.comp_ofReal
    have hcomp := HasDerivAt.comp (h₂ := riemannZeta) (h := sFun) (x := σ)
      (differentiableAt_riemannZeta (hne1 σ)).hasDerivAt hline
    simpa [f, Function.comp_def, mul_one] using hcomp
  have hcont_log : ContinuousOn (fun σ : ℝ => logDeriv riemannZeta (sFun σ))
      (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hσ' : σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
      rw [Set.mem_Icc] at hσ ⊢; constructor <;> linarith [hσ.1, hσ.2]
    have hzn : riemannZeta (sFun σ) ≠ 0 := zeta_ne_zero_horizontal_r8m4 T hT hord σ hσ'
    have ha : AnalyticAt ℂ riemannZeta (sFun σ) :=
      analyticOn_riemannZeta (sFun σ) (by simpa using hne1 σ)
    have hline : ContinuousAt sFun σ := by dsimp only [sFun]; fun_prop
    have hcontLD : ContinuousAt (logDeriv riemannZeta) (sFun σ) := by
      have hfun : logDeriv riemannZeta = deriv riemannZeta / riemannZeta := by
        funext z; rw [logDeriv_apply, Pi.div_apply]
      rw [hfun]
      exact ha.deriv.continuousAt.div ha.continuousAt hzn
    exact (ContinuousAt.comp (g := logDeriv riemannZeta) (f := sFun) (x := σ)
      hcontLD hline).continuousWithinAt
  have hint : IntervalIntegrable (fun σ : ℝ => deriv riemannZeta (sFun σ) / riemannZeta (sFun σ))
      volume (1 / 2) (5 / 4) := by
    have hcont : ContinuousOn (fun σ : ℝ => deriv riemannZeta (sFun σ) /
        riemannZeta (sFun σ)) (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
      have hEq : Set.EqOn (fun σ : ℝ => deriv riemannZeta (sFun σ) / riemannZeta (sFun σ))
          (fun σ : ℝ => logDeriv riemannZeta (sFun σ)) (Set.Icc (1 / 2 : ℝ) (5 / 4)) := by
        intro σ _
        dsimp only
        rw [logDeriv_apply]
      exact hcont_log.congr hEq.symm
    have hcont' : ContinuousOn (fun σ : ℝ => deriv riemannZeta (sFun σ) /
        riemannZeta (sFun σ)) (Set.uIcc (1 / 2 : ℝ) (5 / 4)) := by
      rwa [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 5 / 4)]
    exact hcont'.intervalIntegrable
  have hlift := Backlund585.integral_log_lift585 (a := (1 / 2 : ℝ)) (b := (5 / 4 : ℝ))
    (by norm_num) (hgcont.mono (by
      intro σ hσ; rw [Set.mem_Icc] at hσ ⊢; constructor <;> linarith [hσ.1, hσ.2]))
    (by
      intro σ hσ
      exact hderiv σ hσ)
    (by
      intro σ hσ
      have hσ' : σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4) := by
        rw [Set.mem_Icc] at hσ ⊢; constructor <;> linarith [hσ.1, hσ.2]
      exact hgexp σ hσ')
    hint
  have hcongr : (∫ σ in (1 / 2 : ℝ)..(5 / 4),
      deriv riemannZeta (sFun σ) / riemannZeta (sFun σ)) =
      ∫ σ in (1 / 2 : ℝ)..(5 / 4), logDeriv riemannZeta (sFun σ) := by
    apply intervalIntegral.integral_congr
    intro σ _
    dsimp only
    rw [logDeriv_apply]
  rw [hcongr] at hlift
  have him := congrArg Complex.im hlift
  simpa only [sFun, Complex.sub_im] using him

private lemma gamma_remainder_continuousOn_r8m4 :
    ContinuousOn (fun T : ℝ =>
      (∫ y in (0 : ℝ)..(T / 2), (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8) (Set.Ioi 0) := by
  have hf_cont : Continuous (fun y : ℝ =>
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) := by
    have hc : Continuous (fun y : ℝ => ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) := by fun_prop
    have hmem : ∀ y : ℝ, ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I ∈ {z : ℂ | 0 < z.re} := by
      intro y
      show 0 < (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re
      simp
    have hcontD : Continuous (fun y : ℝ =>
        Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) :=
      continuousOn_digamma_r8m4.comp_continuous hc hmem
    exact Complex.continuous_re.comp hcontD
  have hprim_deriv : ∀ u : ℝ,
      HasDerivAt (fun u : ℝ => ∫ y in (0 : ℝ)..u,
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re)
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (u : ℂ) * I)).re u := by
    intro u
    exact intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 u)
      hf_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hf_cont.continuousAt
  have hprim_cont : Continuous (fun T : ℝ =>
      ∫ y in (0 : ℝ)..(T / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) := by
    have hdiff : ∀ T : ℝ, HasDerivAt (fun T : ℝ =>
        ∫ y in (0 : ℝ)..(T / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re)
        ((Complex.digamma (((1 / 4 : ℝ) : ℂ) + ((T / 2 : ℝ) : ℂ) * I)).re * (1 / 2)) T := by
      intro T
      have h := (hprim_deriv (T / 2)).comp T ((hasDerivAt_id T).div_const 2)
      simpa [Function.comp_def, mul_comm] using h
    exact (show Differentiable ℝ (fun T : ℝ =>
      ∫ y in (0 : ℝ)..(T / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) from
      fun T => (hdiff T).differentiableAt).continuous
  have hlog_cont : ContinuousOn (fun T : ℝ => T / 2 * Real.log (T / 2)) (Set.Ioi 0) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    have hmap : Set.MapsTo (fun T : ℝ => T / 2) (Set.Ioi 0) {x : ℝ | x ≠ 0} := by
      intro T hT
      have hTpos : (0 : ℝ) < T := by simpa using hT
      exact ne_of_gt (by linarith)
    exact Real.continuousOn_log.comp (by fun_prop : ContinuousOn (fun T : ℝ => T / 2) (Set.Ioi 0)) hmap
  have hlin_cont : ContinuousOn (fun T : ℝ => T / 2) (Set.Ioi 0) := by fun_prop
  exact ((hprim_cont.continuousOn.sub hlog_cont).add hlin_cont).add continuousOn_const

private theorem powered_count_bound_off_r8m4
    (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (N : ℕ) (hN : 0 < N)
    (hG : (riemannZeta ((((5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
      riemannZeta ((((5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 ≠ 0) :
    |L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
        T / (2 * Real.pi) + 7 / 8)| ≤
      (Real.circleAverage (fun z : ℂ =>
        Real.log ‖(riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
          riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2‖) 0 1.32 -
        Real.log ‖(riemannZeta (((0 : ℝ) : ℂ) + 5 / 4 + (T : ℂ) * I) ^ N +
          riemannZeta (((0 : ℝ) : ℂ) + 5 / 4 - (T : ℂ) * I) ^ N) / 2‖) /
        (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
        1 / 2 + 4 / (Real.pi * T) +
        |(∫ y in (0 : ℝ)..(T / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| / Real.pi +
        3 / (N : ℝ) := by
  classical
  have hT0 : 0 < T := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let f : ℂ → ℂ := fun z => (riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
        riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2
  let qlog : ℝ := Real.log (4 * 1.32 / 3)
  have hqlog : 0 < qlog := by
    dsimp only [qlog]
    apply Real.log_pos
    norm_num
  have h54c0 : (5 / 4 : ℂ) = (((5 / 4 : ℝ) : ℂ)) := by norm_num
  have hf0_ne : f 0 ≠ 0 := by
    have hfeq : f 0 = (riemannZeta ((((5 / 4 : ℝ)) : ℂ) + (T : ℂ) * I) ^ N +
        riemannZeta ((((5 / 4 : ℝ)) : ℂ) - (T : ℂ) * I) ^ N) / 2 := by
      dsimp only [f]
      simp only [zero_add, h54c0]
    rw [hfeq]; exact hG
  change |L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
        T / (2 * Real.pi) + 7 / 8)| ≤
      (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 - Real.log ‖f 0‖) /
        (2 * qlog * (N : ℝ)) +
        1 / 2 + 4 / (Real.pi * T) +
        |(∫ y in (0 : ℝ)..(T / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| / Real.pi +
        3 / (N : ℝ)
  -- continuous logarithm of zeta along the horizontal line
  have hline_cont : ContinuousOn (fun σ : ℝ => riemannZeta (((σ : ℂ) + (T : ℂ) * I)))
      (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := by
    intro σ hσ
    have hsne : (((σ : ℂ) + (T : ℂ) * I)) ≠ 1 := by
      intro h
      have him := congrArg Complex.im h
      have him' : (((σ : ℂ) + (T : ℂ) * I)).im = 0 := by simpa using him
      have hre : (((σ : ℂ) + (T : ℂ) * I)).im = T := by simp
      rw [hre] at him'
      linarith
    have hline : ContinuousAt (fun u : ℝ => (((u : ℂ) + (T : ℂ) * I))) σ := by fun_prop
    exact (ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (((u : ℂ) + (T : ℂ) * I))) (x := σ)
      ((analyticOn_riemannZeta _ (by simpa using hsne)).continuousAt)
      hline).continuousWithinAt
  have hline_ne : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      riemannZeta (((σ : ℂ) + (T : ℂ) * I)) ≠ 0 := by
    intro σ hσ
    exact zeta_ne_zero_horizontal_r8m4 T hT hord σ hσ
  obtain ⟨g, hgcont, hg0, hgexp⟩ :=
    Backlund585.continuous_log585 (a := (-1 / 4 : ℝ)) (b := (5 / 4 : ℝ)) (by norm_num)
      hline_cont hline_ne 0 (by norm_num)
  let θ : ℝ → ℝ := fun σ => (g σ).im
  have hθcont : ContinuousOn θ (Set.Icc (-1 / 4 : ℝ) (5 / 4)) :=
    Complex.continuous_im.comp_continuousOn hgcont
  have hphase := phase_reflection_bound_r8m4 T hT hord g hgcont hgexp
  have hrefl : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
      |θ (1 / 2 + δ) + θ (1 / 2 - δ) - 2 * θ (1 / 2)| ≤ 1 / T := by
    intro δ hδ
    have h := hphase δ hδ
    have heq : (g (1 / 2 + δ) + g (1 / 2 - δ) - 2 * g (1 / 2)).im =
        θ (1 / 2 + δ) + θ (1 / 2 - δ) - 2 * θ (1 / 2) := by
      dsimp only [θ]
      simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
        add_zero, sub_zero]
      norm_num
    rwa [heq] at h
  have hpow : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
      (riemannZeta (((σ : ℂ) + (T : ℂ) * I)) ^ N).re =
        ‖riemannZeta (((σ : ℂ) + (T : ℂ) * I))‖ ^ N *
          Real.cos ((N : ℝ) * θ σ) := by
    intro σ hσ
    have h := Backlund585.power_re_phase585 (z := riemannZeta (((σ : ℂ) + (T : ℂ) * I)))
      (w := g σ) (hgexp σ hσ) N
    simpa only [θ] using h
  have hA : AnalyticOnNhd ℂ f (Metric.closedBall 0 |(1.32 : ℝ)|) :=
    powered_analytic_closedBall_r8m4 T hT N
  let D : ℝ := θ (5 / 4) - θ (1 / 2)
  have hmass : |D| / Real.pi ≤
      (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 - Real.log ‖f 0‖) /
        (2 * qlog * (N : ℝ)) + 4 / (Real.pi * T) + 3 / (N : ℝ) := by
    by_cases hDnonneg : 0 ≤ D
    · have h := pairing_mass_bound_nonneg_r8m4 T hT N hN θ hθcont hpow hrefl hG hA
        hDnonneg
      rwa [abs_of_nonneg hDnonneg]
    · have hDneg : D < 0 := lt_of_not_ge hDnonneg
      let θ' : ℝ → ℝ := fun σ => -θ σ
      have hcont' : ContinuousOn θ' (Set.Icc (-1 / 4 : ℝ) (5 / 4)) := hθcont.neg
      have hpow' : ∀ σ ∈ Set.Icc (-1 / 4 : ℝ) (5 / 4),
          (riemannZeta (((σ : ℂ) + (T : ℂ) * I)) ^ N).re =
            ‖riemannZeta (((σ : ℂ) + (T : ℂ) * I))‖ ^ N *
              Real.cos ((N : ℝ) * θ' σ) := by
        intro σ hσ
        rw [hpow σ hσ]
        dsimp only [θ']
        rw [mul_neg, Real.cos_neg]
      have hrefl' : ∀ δ ∈ Set.Icc (0 : ℝ) (3 / 4),
          |θ' (1 / 2 + δ) + θ' (1 / 2 - δ) - 2 * θ' (1 / 2)| ≤ 1 / T := by
        intro δ hδ
        have h := hrefl δ hδ
        have heq : θ' (1 / 2 + δ) + θ' (1 / 2 - δ) - 2 * θ' (1 / 2) =
            -(θ (1 / 2 + δ) + θ (1 / 2 - δ) - 2 * θ (1 / 2)) := by
          dsimp only [θ']; ring
        rw [heq, abs_neg]; exact h
      have hD' : 0 ≤ θ' (5 / 4) - θ' (1 / 2) := by
        dsimp only [θ', D] at *; linarith
      have h := pairing_mass_bound_nonneg_r8m4 T hT N hN θ' hcont' hpow' hrefl' hG hA hD'
      have heq : θ' (5 / 4) - θ' (1 / 2) = -D := by dsimp only [θ', D]; ring
      rw [heq] at h
      rwa [abs_of_neg hDneg]
  -- the off-ordinate count identity and the vertical bound
  have hident := off_ordinate_count_identity_r8m4 T hT hord
  have hV := vertical_bound_five_quarters_r8m4 T hT
  have hHphase := horizontal_phase_eq_r8m4 T hT hord g hgcont hgexp
  have hD_eq : (∫ σ in (1 / 2 : ℝ)..(5 / 4),
      logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im = D := by
    simpa only [D, θ] using hHphase
  let GammaTerm : ℝ :=
    (∫ y in (0 : ℝ)..(T / 2),
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
      T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8
  let DV : ℝ := (∫ t in (0 : ℝ)..T,
    logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I).im
  have hDzeta_abs : |DV - D| / Real.pi ≤ 1 / 2 + |D| / Real.pi := by
    have htri : |DV - D| ≤ |DV| + |D| := by
      simpa [sub_eq_add_neg] using abs_add_le DV (-D)
    have hVD : |DV| ≤ Real.pi / 2 := hV
    have h1 : |DV - D| ≤ Real.pi / 2 + |D| := by linarith [htri, hVD, abs_nonneg D]
    have hdiv := div_le_div_of_nonneg_right h1 Real.pi_pos.le
    have heq : (Real.pi / 2 + |D|) / Real.pi = 1 / 2 + |D| / Real.pi := by
      field_simp [Real.pi_ne_zero]
    rwa [heq] at hdiv
  have hcount_abs : |L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
      T / (2 * Real.pi) + 7 / 8)| ≤
      |GammaTerm| / Real.pi + 1 / 2 + |D| / Real.pi := by
    have hEq : L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
        T / (2 * Real.pi) + 7 / 8) =
        GammaTerm / Real.pi +
          ((∫ t in (0 : ℝ)..T,
            logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
            ∫ σ in (1 / 2 : ℝ)..(5 / 4),
              logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im / Real.pi := by
      simpa only [GammaTerm] using hident
    rw [hEq]
    have htri := abs_add_le (GammaTerm / Real.pi)
      (((∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im / Real.pi)
    have habs1 : |GammaTerm / Real.pi| = |GammaTerm| / Real.pi := by
      rw [abs_div, abs_of_pos Real.pi_pos]
    have hsubim : ((∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im = DV - D := by
      simp only [DV, D]
      rw [Complex.sub_im, hD_eq]
    have habs2 : |((∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im / Real.pi| =
        |DV - D| / Real.pi := by
      rw [hsubim, abs_div, abs_of_pos Real.pi_pos]
    calc |GammaTerm / Real.pi + ((∫ t in (0 : ℝ)..T,
        logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
        ∫ σ in (1 / 2 : ℝ)..(5 / 4),
          logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im / Real.pi|
        ≤ |GammaTerm / Real.pi| + |((∫ t in (0 : ℝ)..T,
          logDeriv riemannZeta ((((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) * I) -
          ∫ σ in (1 / 2 : ℝ)..(5 / 4),
            logDeriv riemannZeta (((σ : ℂ) + (T : ℂ) * I))).im / Real.pi| := htri
      _ = |GammaTerm| / Real.pi + |DV - D| / Real.pi := by rw [habs1, habs2]
      _ ≤ |GammaTerm| / Real.pi + (1 / 2 + |D| / Real.pi) := by linarith [hDzeta_abs]
      _ = |GammaTerm| / Real.pi + 1 / 2 + |D| / Real.pi := by ring
  have hmass2 := hmass
  have hGammaTerm : GammaTerm = (∫ y in (0 : ℝ)..(T / 2),
      (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
      T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8 := rfl
  calc |L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
      T / (2 * Real.pi) + 7 / 8)|
      ≤ |GammaTerm| / Real.pi + 1 / 2 + |D| / Real.pi := hcount_abs
    _ ≤ |GammaTerm| / Real.pi + 1 / 2 +
        ((Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 - Real.log ‖f 0‖) /
          (2 * qlog * (N : ℝ)) + 4 / (Real.pi * T) + 3 / (N : ℝ)) := by
        linarith [hmass2]
    _ = (Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 - Real.log ‖f 0‖) /
          (2 * qlog * (N : ℝ)) +
        1 / 2 + 4 / (Real.pi * T) + |GammaTerm| / Real.pi + 3 / (N : ℝ) := by ring


private lemma analytic_zeros_circle_measure_zero_r8m4
    (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 |R|)) (hf0 : f 0 ≠ 0) :
    volume {φ : ℝ | φ ∈ Set.Icc 0 π ∧ f (circleMap 0 R φ) = 0} = 0 := by
  classical
  have hpre : ∀ z ∈ Metric.closedBall 0 |R|,
      ¬ (∀ᶠ w in 𝓝[≠] z, f w = 0) := by
    intro z hz hfw
    have hEq : Set.EqOn f 0 (Metric.closedBall 0 |R|) :=
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero hf
        (convex_closedBall 0 |R|).isPreconnected hz hfw.frequently
    exact hf0 (by
      have h0mem : (0 : ℂ) ∈ Metric.closedBall 0 |R| :=
        Metric.mem_closedBall_self (abs_nonneg R)
      simpa using hEq h0mem)
  have hM : MeromorphicOn f (Metric.sphere 0 |R|) := by
    intro z hz
    exact (hf z (Metric.sphere_subset_closedBall hz)).meromorphicAt
  have hsub : {z : ℂ | z ∈ Metric.sphere 0 |R| ∧ f z = 0} ⊆
      (MeromorphicOn.divisor f (Metric.sphere 0 |R|)).support := by
    intro z hz
    rw [Function.mem_support]
    have hzb : z ∈ Metric.closedBall 0 |R| := Metric.sphere_subset_closedBall hz.1
    have haz : AnalyticAt ℂ f z := hf z hzb
    have htop : meromorphicOrderAt f z ≠ ⊤ := by
      intro h
      exact hpre z hzb ((meromorphicOrderAt_eq_top_iff).mp h)
    have hne0 : meromorphicOrderAt f z ≠ 0 := by
      intro h0
      obtain ⟨c, hc0, ht⟩ :=
        tendsto_ne_zero_of_meromorphicOrderAt_eq_zero haz.meromorphicAt h0
      have hlim : Tendsto f (𝓝[≠] z) (𝓝 (f z)) :=
        haz.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hz.2] at hlim
      exact hc0 (tendsto_nhds_unique ht hlim)
    rw [MeromorphicOn.divisor_apply hM hz.1]
    intro hzero
    rw [WithTop.untop₀_eq_zero] at hzero
    rcases hzero with h | h
    · exact hne0 h
    · exact htop h
  have hfin_sphere : {z : ℂ | z ∈ Metric.sphere 0 |R| ∧ f z = 0}.Finite :=
    (divisor_sphere_support_finite (f := f) (c := 0) (R := |R|)).subset hsub
  let g : ℝ → ℂ := fun φ => circleMap 0 R φ
  have hinj : Set.InjOn g (Set.Icc 0 π) := by
    intro a ha b hb hab
    have hdist : |a - b| < 2 * Real.pi := by
      rw [abs_lt]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, Real.pi_pos]
    exact eq_of_circleMap_eq hR.ne' hdist hab
  let Zset : Set ℂ := {z | z ∈ Metric.sphere 0 |R| ∧ f z = 0}
  let S : Set ℝ := {φ | φ ∈ Set.Icc 0 π ∧ g φ ∈ Zset}
  have hSfin : S.Finite := by
    have himg : (g '' S).Finite := hfin_sphere.subset (by
      rintro z ⟨φ, hφ, rfl⟩
      exact hφ.2)
    exact Set.Finite.of_finite_image himg (hinj.mono (by
      intro φ hφ
      exact hφ.1))
  have hzero_sub : {φ : ℝ | φ ∈ Set.Icc 0 π ∧ f (circleMap 0 R φ) = 0} ⊆ S := by
    intro φ hφ
    refine ⟨hφ.1, ?_, hφ.2⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_circleMap_zero, abs_of_pos hR]
  exact measure_mono_null hzero_sub (hSfin.measure_zero volume)

private lemma abs_log_add_le_abs_log_add_one_r8m4 {x δ : ℝ} (hx : 0 < x)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    |Real.log (x + δ)| ≤ |Real.log x| + 1 := by
  have hxδ : 0 < x + δ := by linarith
  rcases le_or_gt (1 : ℝ) (x + δ) with hge | hlt
  · rw [abs_of_nonneg (Real.log_nonneg hge)]
    rcases le_or_gt (1 : ℝ) x with hx1 | hxlt
    · rw [abs_of_nonneg (Real.log_nonneg hx1)]
      have hratio : Real.log (1 + δ / x) ≤ 1 := by
        have hlog := Real.log_le_sub_one_of_pos (show 0 < 1 + δ / x by positivity)
        have hle : δ / x ≤ 1 := by
          rw [div_le_one hx]
          linarith
        linarith
      have hmul : Real.log (x + δ) = Real.log x + Real.log (1 + δ / x) := by
        have hxeq : x + δ = x * (1 + δ / x) := by
          field_simp [hx.ne']
        rw [hxeq, Real.log_mul hx.ne' (by positivity)]
      linarith
    · have hlt2 : x + δ < 2 := by linarith
      have hlog2 : Real.log (x + δ) ≤ 1 := by
        have h1 := Real.log_le_sub_one_of_pos hxδ
        linarith
      have hnonneg : 0 ≤ |Real.log x| := abs_nonneg _
      linarith
  · have hlogneg : Real.log (x + δ) < 0 := Real.log_neg hxδ hlt
    rw [abs_of_neg hlogneg]
    have hxlt1 : x < 1 := by linarith
    have hlogxneg : Real.log x < 0 := Real.log_neg hx hxlt1
    rw [abs_of_neg hlogxneg]
    have hlogle : Real.log x ≤ Real.log (x + δ) :=
      Real.log_le_log hx (by linarith)
    linarith

private theorem powered_conj_expr_r8m4 (T : ℝ) (N : ℕ) (z : ℂ) :
    (riemannZeta (starRingEnd ℂ z + 5 / 4 + (T : ℂ) * I) ^ N +
      riemannZeta (starRingEnd ℂ z + 5 / 4 - (T : ℂ) * I) ^ N) / 2 =
    starRingEnd ℂ
      ((riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
        riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2) := by
  have hq : (5 / 4 : ℂ) = ((5 / 4 : ℝ) : ℂ) := by norm_num
  have hp : starRingEnd ℂ (z + 5 / 4 + (T : ℂ) * I) =
      starRingEnd ℂ z + 5 / 4 - (T : ℂ) * I := by
    rw [hq]
    simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hm : starRingEnd ℂ (z + 5 / 4 - (T : ℂ) * I) =
      starRingEnd ℂ z + 5 / 4 + (T : ℂ) * I := by
    rw [hq]
    simp only [map_add, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    ring
  simp only [map_div₀, map_add, map_pow, map_ofNat, ← riemannZeta_conj, hp, hm]
  ring

private theorem average_eq_semicircle_expr_r8m4
    (f : ℂ → ℂ) (hconj : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    (hint : IntervalIntegrable
      (fun φ : ℝ => Real.log ‖f (circleMap 0 1.32 φ)‖) volume 0 π) :
    Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 =
      (∫ φ in (0 : ℝ)..π,
        Real.log ‖f ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖) / π := by
  let F : ℝ → ℝ := fun φ => Real.log ‖f (circleMap 0 1.32 φ)‖
  have heven (φ : ℝ) : F (-φ) = F φ := by
    dsimp only [F]
    rw [← conj_circleMap_zero, hconj, Complex.norm_conj]
  have hip : IntervalIntegrable F volume 0 π := hint
  have hin : IntervalIntegrable F volume (-π) 0 := by
    have h := hip.symm.comp_sub_left 0
    simpa only [zero_sub, sub_zero, heven] using h
  have hi : (∫ φ in (-π)..0, F φ) = ∫ φ in (0 : ℝ)..π, F φ := by
    have h := intervalIntegral.integral_comp_sub_left F (a := -π) (b := 0) 0
    simpa only [zero_sub, neg_neg, sub_zero, heven] using h
  have h := circleAverage_eq_integral_add (f := fun z : ℂ => Real.log ‖f z‖)
    (c := 0) (R := 1.32) (-π)
  change _ = (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), F (θ + -π) at h
  rw [intervalIntegral.integral_comp_add_right F] at h
  simp only [zero_add] at h
  have hend : 2 * π + -π = π := by ring
  rw [hend] at h
  change _ = (2 * π)⁻¹ • ∫ φ in (-π)..π, F φ at h
  rw [← intervalIntegral.integral_add_adjacent_intervals hin hip, hi] at h
  rw [h]
  simp only [smul_eq_mul]
  have heq : (∫ φ in (0 : ℝ)..π,
      Real.log ‖f ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖) =
        ∫ φ in (0 : ℝ)..π, F φ := by
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [F, circleMap, zero_add, Complex.ofReal_ofScientific]
  rw [heq]
  ring



private theorem powered_log_integrable_expr_r8m4
    (T : ℝ) (hT : 1400 ≤ T) (N : ℕ) :
    IntervalIntegrable (fun φ : ℝ =>
      Real.log ‖(riemannZeta (circleMap 0 1.32 φ + 5 / 4 + (T : ℂ) * I) ^ N +
        riemannZeta (circleMap 0 1.32 φ + 5 / 4 - (T : ℂ) * I) ^ N) / 2‖)
      volume 0 π := by
  let f : ℂ → ℂ := fun z =>
    (riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
      riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2
  have hanalytic_sphere : AnalyticOnNhd ℂ f (Metric.sphere 0 |(1.32 : ℝ)|) :=
    (powered_analytic_closedBall_r8m4 T hT N).mono (by
      intro z hz
      exact Metric.sphere_subset_closedBall hz)
  have hfull := hanalytic_sphere.meromorphicOn.circleIntegrable_log_norm
  have hhalf := hfull.mono_set (show Set.uIcc (0 : ℝ) π ⊆ Set.uIcc 0 (2 * π) by
    simp only [Set.uIcc_of_le Real.pi_pos.le,
      Set.uIcc_of_le (show (0 : ℝ) ≤ 2 * π by positivity)]
    exact Set.Icc_subset_Icc le_rfl (by linarith [Real.pi_pos]))
  simpa only [f, circleMap, zero_add, add_zero, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofScientific] using hhalf

private theorem semicircle_log_integral_upper_r8m4
    (F : ℝ → ℝ → ℂ) (T D : ℝ) (hD : 0 < D)
    (hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
      (Set.Icc T (T + D) ×ˢ Set.univ))
    (hlogT : IntervalIntegrable (fun φ : ℝ => Real.log ‖F T φ‖) volume 0 π)
    (hlog_all : ∀ t ∈ Set.Icc T (T + D),
      IntervalIntegrable (fun φ : ℝ => Real.log ‖F t φ‖) volume 0 π)
    (hzeros : ∀ t ∈ Set.Icc T (T + D),
      volume {φ : ℝ | φ ∈ Set.Icc 0 π ∧ F t φ = 0} = 0) :
    ∀ η > 0, ∃ δ > 0, ∀ t : ℝ, T < t → t < T + δ →
      (∫ φ in (0 : ℝ)..π, Real.log ‖F t φ‖) ≤
        (∫ φ in (0 : ℝ)..π, Real.log ‖F T φ‖) + η := by
  classical
  let A : ℝ := ∫ φ in (0 : ℝ)..π, Real.log ‖F T φ‖
  let gT : ℝ → ℝ := fun φ => ‖F T φ‖
  let h : ℝ → ℝ → ℝ := fun δ φ =>
    if F T φ = 0 then 0 else Real.log (gT φ + δ)
  have hFT_cont : Continuous (fun φ : ℝ => F T φ) := by
    have h := hFcont.comp_continuous
      (f := fun φ : ℝ => ((T : ℝ), φ))
      (by fun_prop : Continuous (fun φ : ℝ => ((T : ℝ), φ)))
      (by intro φ; exact ⟨⟨le_rfl, by linarith⟩, trivial⟩)
    simpa [Function.comp_def] using h
  have hgT_cont : Continuous gT := hFT_cont.norm
  have hbound_int : IntervalIntegrable (fun φ : ℝ => 1 + |Real.log (gT φ)|) volume 0 π := by
    have h := hlogT.abs
    have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 π := intervalIntegrable_const
    simpa only [gT] using hc.add h
  have hmeas_h : ∀ δ : ℝ, AEStronglyMeasurable (h δ)
      (volume.restrict (Set.Ioc 0 π)) := by
    intro δ
    have hset : MeasurableSet {φ : ℝ | F T φ = 0} :=
      (isClosed_singleton.preimage hFT_cont).measurableSet
    have hlogm : Measurable (fun φ : ℝ => Real.log (gT φ + δ)) :=
      Real.measurable_log.comp ((hgT_cont.measurable).add_const δ)
    have hconst0 : Measurable (fun _ : ℝ => (0 : ℝ)) := measurable_const
    have hpiece : Measurable (fun φ : ℝ =>
        if F T φ = 0 then (0 : ℝ) else Real.log (gT φ + δ)) :=
      Measurable.ite hset hconst0 hlogm
    have hfun : h δ = fun φ : ℝ =>
        if F T φ = 0 then (0 : ℝ) else Real.log (gT φ + δ) := by
      funext φ; rfl
    rw [hfun]
    exact hpiece.aestronglyMeasurable
  have hbound_point : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ φ : ℝ,
      ‖h δ φ‖ ≤ 1 + |Real.log (gT φ)| := by
    intro δ hδ0 hδ1 φ
    rw [Real.norm_eq_abs]
    dsimp only [h]
    by_cases hz : F T φ = 0
    · simp [hz, gT]
    · have hpos : 0 < gT φ := norm_pos_iff.mpr hz
      rw [if_neg hz]
      have hb := abs_log_add_le_abs_log_add_one_r8m4 hpos hδ0 hδ1
      linarith
  have hcontδ : ∀ φ : ℝ, ContinuousWithinAt (fun δ : ℝ => h δ φ) (Set.Ioi 0) 0 := by
    intro φ
    by_cases hz : F T φ = 0
    · have : (fun δ : ℝ => h δ φ) = fun _ => (0 : ℝ) := by
        funext δ; simp [h, hz]
      rw [this]
      exact continuousWithinAt_const
    · have hpos : 0 < gT φ := norm_pos_iff.mpr hz
      have hinner : ContinuousAt (fun δ : ℝ => gT φ + δ) 0 :=
        continuousAt_const.add continuousAt_id
      have hlog : ContinuousAt (fun δ : ℝ => Real.log (gT φ + δ)) 0 :=
        ContinuousAt.comp (g := Real.log) (f := fun δ : ℝ => gT φ + δ) (x := 0)
          (Real.continuousAt_log (by linarith : gT φ + 0 ≠ 0)) hinner
      have hfun : (fun δ : ℝ => h δ φ) = fun δ : ℝ => Real.log (gT φ + δ) := by
        funext δ; simp [h, hz]
      rw [hfun]
      exact hlog.continuousWithinAt
  have h_tend : ContinuousWithinAt (fun δ : ℝ => ∫ φ in (0 : ℝ)..π, h δ φ)
      (Set.Ioi 0) 0 := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := h) (x₀ := 0) (bound := fun φ : ℝ => 1 + |Real.log (gT φ)|)
      (a := 0) (b := π) (s := Set.Ioi 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall (fun δ => by
        simpa only [Set.uIoc_of_le Real.pi_pos.le] using hmeas_h δ)
    · filter_upwards [nhdsWithin_le_nhds
          (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)),
        self_mem_nhdsWithin] with δ hδIoo hδpos
      filter_upwards with φ _
      exact hbound_point δ hδpos (le_of_lt hδIoo.2) φ
    · exact hbound_int
    · exact Filter.Eventually.of_forall (fun φ _ => hcontδ φ)
  have h0eq : (∫ φ in (0 : ℝ)..π, h 0 φ) = A := by
    dsimp only [A]
    apply intervalIntegral.integral_congr
    intro φ _
    dsimp only [h, gT]
    by_cases hz : F T φ = 0
    · simp [hz]
    · simp [hz]
  have h_tend' : Tendsto (fun δ : ℝ => ∫ φ in (0 : ℝ)..π, h δ φ) (𝓝[Set.Ioi 0] 0)
      (𝓝 A) := by simpa [ContinuousWithinAt, h0eq] using h_tend
  intro η hη
  obtain ⟨δ0, hδ0pos, hδ0⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp h_tend') (η / 2) (by linarith)
  let εf : ℝ := min (δ0 / 2) (1 / 2)
  have hεf_pos : 0 < εf := by dsimp [εf]; positivity
  have hεf_lt : εf < δ0 := by
    dsimp [εf]
    have : δ0 / 2 < δ0 := by linarith
    exact lt_of_le_of_lt (min_le_left _ _) this
  have hεf_le1 : εf ≤ 1 := by
    dsimp [εf]
    exact le_trans (min_le_right _ _) (by norm_num)
  have h_int_approx : (∫ φ in (0 : ℝ)..π, h εf φ) < A + η / 2 := by
    have hmem : εf ∈ Set.Ioi (0 : ℝ) := hεf_pos
    have hdist : dist εf (0 : ℝ) < δ0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hεf_pos]
      exact hεf_lt
    have hclose := hδ0 (x := εf) hmem hdist
    have habs : |(∫ φ in (0 : ℝ)..π, h εf φ) - A| < η / 2 := by
      simpa [Real.dist_eq] using hclose
    have hlt := (abs_lt.mp habs).2
    linarith
  let K : Set (ℝ × ℝ) := Set.Icc T (T + D) ×ˢ Set.Icc (0 : ℝ) π
  have hKcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcontK : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) K := by
    refine hFcont.mono ?_
    intro p hp
    exact ⟨hp.1, trivial⟩
  have huc := hKcompact.uniformContinuousOn_of_continuous hcontK
  obtain ⟨δu, hδupos, hδu⟩ :=
    (Metric.uniformContinuousOn_iff.mp huc) εf hεf_pos
  let δ : ℝ := min (min D δu) 1
  have hδpos : 0 < δ := by
    dsimp [δ]
    have : 0 < min D δu := lt_min hD hδupos
    exact lt_min this (by norm_num)
  refine ⟨δ, hδpos, ?_⟩
  intro t htT htδ
  have htIcc : t ∈ Set.Icc T (T + D) := by
    constructor
    · linarith
    · have hle : δ ≤ D := le_trans (min_le_left _ _) (min_le_left _ _)
      linarith
  have hdist_t : dist t T < δu := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hle : δ ≤ δu := le_trans (min_le_left _ _) (min_le_right _ _)
    linarith
  have hdiff_pt : ∀ φ ∈ Set.Icc (0 : ℝ) π, ‖F t φ - F T φ‖ < εf := by
    intro φ hφ
    have hpK : ((t, φ) : ℝ × ℝ) ∈ K := ⟨htIcc, hφ⟩
    have hqK : ((T, φ) : ℝ × ℝ) ∈ K := ⟨⟨le_rfl, by linarith⟩, hφ⟩
    have hdist_pair : dist ((t, φ) : ℝ × ℝ) ((T, φ) : ℝ × ℝ) < δu := by
      simpa [Prod.dist_eq] using hdist_t
    have h := hδu ((t, φ) : ℝ × ℝ) hpK ((T, φ) : ℝ × ℝ) hqK hdist_pair
    simpa [Real.dist_eq, dist_eq_norm] using h
  have hpoint_ae : ∀ᵐ φ ∂(volume.restrict (Set.Icc (0 : ℝ) π)),
      Real.log ‖F t φ‖ ≤ h εf φ := by
    have hnull : volume {φ : ℝ | φ ∈ Set.Icc 0 π ∧ ¬ (Real.log ‖F t φ‖ ≤ h εf φ)} = 0 := by
      apply measure_mono_null ?_ (hzeros t htIcc)
      intro φ hφ
      rcases hφ with ⟨hφIcc, hnot⟩
      refine ⟨hφIcc, ?_⟩
      by_contra hne
      apply hnot
      dsimp only [h]
      by_cases hz : F T φ = 0
      · have hdiff := hdiff_pt φ hφIcc
        have hnormlt : ‖F t φ‖ < 1 := by
          have h1 : ‖F t φ‖ = ‖F t φ - F T φ‖ := by simp [hz]
          rw [h1]
          exact hdiff.trans_le hεf_le1
        have hpos : 0 < ‖F t φ‖ := norm_pos_iff.mpr hne
        simp [hz]
        exact (Real.log_neg hpos hnormlt).le
      · have hdiff := hdiff_pt φ hφIcc
        have hnormle : ‖F t φ‖ ≤ ‖F T φ‖ + εf := by
          calc ‖F t φ‖ = ‖(F t φ - F T φ) + F T φ‖ := by rw [sub_add_cancel]
            _ ≤ ‖F t φ - F T φ‖ + ‖F T φ‖ := norm_add_le _ _
            _ ≤ εf + ‖F T φ‖ := by linarith
            _ = ‖F T φ‖ + εf := add_comm _ _
        have hpos : 0 < ‖F t φ‖ := norm_pos_iff.mpr hne
        have hright : 0 < ‖F T φ‖ + εf := by
          have := norm_pos_iff.mpr hz; positivity
        rw [if_neg hz]
        change Real.log ‖F t φ‖ ≤ Real.log (‖F T φ‖ + εf)
        exact Real.log_le_log hpos hnormle
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with φ hnot hφIcc
    by_contra hnp
    exact hnot ⟨hφIcc, hnp⟩
  have hint_t : IntervalIntegrable (fun φ : ℝ => Real.log ‖F t φ‖) volume 0 π :=
    hlog_all t htIcc
  have hint_h : IntervalIntegrable (h εf) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
    have hbIoc : IntegrableOn (fun φ : ℝ => 1 + |Real.log (gT φ)|) (Set.Ioc 0 π) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mp hbound_int
    refine Integrable.mono' hbIoc (hmeas_h εf) ?_
    exact Filter.Eventually.of_forall (fun φ => hbound_point εf hεf_pos hεf_le1 φ)
  have hmono := intervalIntegral.integral_mono_ae_restrict Real.pi_pos.le
    hint_t hint_h hpoint_ae
  calc (∫ φ in (0 : ℝ)..π, Real.log ‖F t φ‖)
      ≤ ∫ φ in (0 : ℝ)..π, h εf φ := hmono
    _ ≤ A + η := by linarith [h_int_approx]



private theorem powered_count_bound_off_jensen_r8m4
    (T : ℝ) (hT : 1400 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T)
    (N : ℕ) (hN : 0 < N)
    (hG : (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I) ^ N +
      riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I) ^ N) / 2 ≠ 0) :
    |L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
        T / (2 * Real.pi) + 7 / 8)| ≤
      (∫ φ in (0 : ℝ)..π,
        Real.log ‖(riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
          (T : ℂ) * I)) ^ N +
          riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
            (T : ℂ) * I)) ^ N) / 2‖) /
        (2 * Real.pi * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      1 / 2 + 4 / (Real.pi * T) -
      Real.log ‖(riemannZeta ((((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I)) ^ N +
        riemannZeta ((((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I)) ^ N) / 2‖ /
        (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      |(∫ y in (0 : ℝ)..(T / 2),
        (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| / Real.pi +
      3 / (N : ℝ) := by
  let f : ℂ → ℂ := fun z =>
    (riemannZeta (z + 5 / 4 + (T : ℂ) * I) ^ N +
      riemannZeta (z + 5 / 4 - (T : ℂ) * I) ^ N) / 2
  have h0 := powered_count_bound_off_r8m4 T hT hord N hN (by simpa [f] using hG)
  have hq : 0 < Real.log (4 * 1.32 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hint : IntervalIntegrable
      (fun φ : ℝ => Real.log ‖f (circleMap 0 1.32 φ)‖) volume 0 π := by
    have h := powered_log_integrable_expr_r8m4 T hT N
    simpa [f] using h
  have hconj : ∀ z : ℂ, f (starRingEnd ℂ z) = starRingEnd ℂ (f z) := by
    intro z
    dsimp only [f]
    exact powered_conj_expr_r8m4 T N z
  have hcirc := average_eq_semicircle_expr_r8m4 f hconj hint
  have hGammaEq : (∫ y in (0 : ℝ)..(T / 2),
        (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) =
      ∫ y in (0 : ℝ)..(T / 2),
        (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re := by
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [Complex.digamma_def, logDeriv_apply]
  have hexp_eq : (∫ φ in (0 : ℝ)..π,
      Real.log ‖f ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖) =
      ∫ φ in (0 : ℝ)..π, Real.log ‖f (circleMap 0 1.32 φ)‖ := by
    apply intervalIntegral.integral_congr
    intro φ _
    simp only [circleMap, zero_add, Complex.ofReal_ofScientific]
  rw [hGammaEq] at h0
  have hRHS :
      ((Real.circleAverage (fun z : ℂ => Real.log ‖f z‖) 0 1.32 - Real.log ‖f 0‖) /
          (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
        1 / 2 + 4 / (Real.pi * T) +
        |(∫ y in (0 : ℝ)..(T / 2),
          (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
            Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| / Real.pi +
        3 / (N : ℝ)) =
      (∫ φ in (0 : ℝ)..π,
        Real.log ‖(riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
          (T : ℂ) * I)) ^ N +
          riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
            (T : ℂ) * I)) ^ N) / 2‖) /
        (2 * Real.pi * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      1 / 2 + 4 / (Real.pi * T) -
      Real.log ‖(riemannZeta ((((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I)) ^ N +
        riemannZeta ((((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I)) ^ N) / 2‖ /
        (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      |(∫ y in (0 : ℝ)..(T / 2),
        (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| / Real.pi +
      3 / (N : ℝ) := by
    rw [hcirc]
    have hf0 : f 0 = (riemannZeta ((((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I)) ^ N +
        riemannZeta ((((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I)) ^ N) / 2 := by
      dsimp only [f]
      have h54 : (((5 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) := by norm_num
      simp only [zero_add, h54]
    have hfexp : ∀ φ : ℝ,
        f ((1.32 : ℂ) * Complex.exp (φ * Complex.I)) =
        (riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
          (T : ℂ) * I)) ^ N +
          riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
            (T : ℂ) * I)) ^ N) / 2 := by
      intro φ; rfl
    rw [hf0]
    have hInt : (∫ φ in (0 : ℝ)..π,
        Real.log ‖f ((1.32 : ℂ) * Complex.exp (φ * Complex.I))‖) =
        ∫ φ in (0 : ℝ)..π,
          Real.log ‖(riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
            (T : ℂ) * I)) ^ N +
            riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
              (T : ℂ) * I)) ^ N) / 2‖ := by
      apply intervalIntegral.integral_congr
      intro φ _
      exact congrArg (fun z : ℂ => Real.log ‖z‖) (hfexp φ)
    rw [hInt]
    have hT0 : 0 < T := by linarith only [hT]
    have halg : ∀ (A C H : ℝ),
        ((A / Real.pi - C) / (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
          1 / 2 + 4 / (Real.pi * T) + H / Real.pi + 3 / (N : ℝ)) =
        (A / (2 * Real.pi * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
          1 / 2 + 4 / (Real.pi * T) -
          C / (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
          H / Real.pi + 3 / (N : ℝ)) := by
      intro A C H
      field_simp [Real.pi_ne_zero, hq.ne', hNpos.ne', hT0.ne']
      ring
    exact halg _ _ _
  dsimp only [f] at h0 hRHS ⊢
  simp only [Complex.ofReal_zero, zero_add] at h0 hRHS ⊢
  rwa [hRHS] at h0



theorem powered_count_bound_all_r8m4
    (T : ℝ) (hT : 1400 ≤ T) (N : ℕ) (hN : 0 < N)
    (hG : (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I) ^ N +
      riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I) ^ N) / 2 ≠ 0) :
    |L1Zeta.NZr T - (T / (2 * Real.pi) * Real.log (T / (2 * Real.pi)) -
        T / (2 * Real.pi) + 7 / 8)| ≤
      (∫ φ in (0 : ℝ)..π,
        Real.log ‖(riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
          (T : ℂ) * I)) ^ N +
          riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
            (T : ℂ) * I)) ^ N) / 2‖) /
        (2 * Real.pi * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      1 / 2 + 4 / (Real.pi * T) -
      Real.log ‖(riemannZeta ((((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I)) ^ N +
        riemannZeta ((((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I)) ^ N) / 2‖ /
        (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      |(∫ y in (0 : ℝ)..(T / 2),
        (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        T / 2 * Real.log (T / 2) + T / 2 + Real.pi / 8| / Real.pi +
      3 / (N : ℝ) := by
  classical
  by_cases hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T
  · exact powered_count_bound_off_jensen_r8m4 T hT hord N hN hG
  · push_neg at hord
    let f : ℝ → ℂ → ℂ := fun t z =>
      (riemannZeta (z + 5 / 4 + (t : ℂ) * I) ^ N +
        riemannZeta (z + 5 / 4 - (t : ℂ) * I) ^ N) / 2
    have hT0 : 0 < T := by linarith
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hq : 0 < Real.log (4 * 1.32 / 3 : ℝ) := Real.log_pos (by norm_num)
    have hqne : Real.log (4 * 1.32 / 3 : ℝ) ≠ 0 := hq.ne'
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hf0 : f T 0 ≠ 0 := by
      have hfeq : f T 0 = (riemannZeta (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I) ^ N +
          riemannZeta (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I) ^ N) / 2 := by
        dsimp only [f]
        have h54 : (((5 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) := by norm_num
        simp only [zero_add, h54]
      rw [hfeq]
      exact hG
    have mem_A_of_zero : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
        0 < ρ.im → ρ.im ≤ T + 1 →
        ∃ i : LeanLab.RamareSaouter2003.L3Zeta.ZI,
          i ∈ L1Zeta.A (T + 1) ∧ LeanLab.RamareSaouter2003.L3Zeta.gZ i = ρ.im := by
      intro ρ hz h0 h1 him0 himle
      have hρ1 : ρ ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
      have hAan : AnalyticOnNhd ℂ riemannZeta {1}ᶜ := analyticOn_riemannZeta
      have hntop : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
        refine hAan.analyticOrderAt_ne_top_of_isPreconnected
          (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
          (by simp : (2 : ℂ) ∈ ({1} : Set ℂ)ᶜ) (by simpa using hρ1) ?_
        rw [(analyticOn_riemannZeta (2 : ℂ) (by simp)).analyticOrderAt_eq_zero.mpr
          (by rw [riemannZeta_two]; norm_num)]
        exact ENat.zero_ne_top
      have hne0 : analyticOrderAt riemannZeta ρ ≠ 0 :=
        (analyticOn_riemannZeta ρ (by simpa using hρ1)).analyticOrderAt_ne_zero.mpr hz
      have hcast : analyticOrderAt riemannZeta ρ =
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℕ∞) :=
        (Nat.cast_analyticOrderNatAt hntop).symm
      have hm0 : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
        intro h0'
        exact hne0 (by rw [hcast, h0']; simp)
      have hmemZ : ρ ∈ LeanLab.PNTPort.ExplicitPsi1.Zall := by
        rw [LeanLab.PNTPort.ExplicitPsi1.Zall_eq]
        exact ⟨hz, h0, h1⟩
      let i : LeanLab.RamareSaouter2003.L3Zeta.ZI :=
        ⟨⟨ρ, hmemZ⟩, ⟨0, Nat.pos_iff_ne_zero.mpr hm0⟩⟩
      refine ⟨i, ?_, ?_⟩
      · rw [L1Zeta.mem_A]
        exact ⟨him0, himle⟩
      · simp [i, LeanLab.RamareSaouter2003.L3Zeta.gZ]
    let ordSet : Finset ℝ :=
      (L1Zeta.A (T + 1)).image (fun i : LeanLab.RamareSaouter2003.L3Zeta.ZI =>
        LeanLab.RamareSaouter2003.L3Zeta.gZ i)
    let ordAbove : Finset ℝ := ordSet.filter (fun x => T < x)
    let εord : ℝ :=
      if h : ordAbove.Nonempty then min 1 ((ordAbove.min' h - T) / 2) else 1
    have hεord_pos : 0 < εord := by
      dsimp only [εord]
      split_ifs with h
      · have hm : T < ordAbove.min' h := by
          have hmem := Finset.min'_mem ordAbove h
          exact (Finset.mem_filter.mp hmem).2
        exact lt_min (by norm_num) (by linarith)
      · norm_num
    have hεord_le1 : εord ≤ 1 := by
      dsimp only [εord]
      split_ifs with h
      · exact min_le_left _ _
      · exact le_rfl
    have hnozero_ord : ∀ s : ℝ, T < s → s < T + εord →
        ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ s := by
      intro s hTs hsε ρ hz h0 h1 himEq
      have him0 : 0 < ρ.im := by rw [himEq]; linarith
      have himle : ρ.im ≤ T + 1 := by rw [himEq]; linarith
      obtain ⟨i, hiA, hgi⟩ := mem_A_of_zero ρ hz h0 h1 him0 himle
      have hmem_above : ρ.im ∈ ordAbove := by
        rw [Finset.mem_filter]
        constructor
        · exact Finset.mem_image.mpr ⟨i, hiA, hgi⟩
        · rw [himEq]; exact hTs
      by_cases hne : ordAbove.Nonempty
      · have hminle : ordAbove.min' hne ≤ ρ.im := Finset.min'_le ordAbove ρ.im hmem_above
        have hminmem := Finset.min'_mem ordAbove hne
        have hmT : T < ordAbove.min' hne := (Finset.mem_filter.mp hminmem).2
        have hεeq : εord = min 1 ((ordAbove.min' hne - T) / 2) := by
          dsimp only [εord]; rw [dif_pos hne]
        have hεle : εord ≤ (ordAbove.min' hne - T) / 2 := by
          rw [hεeq]; exact min_le_right _ _
        linarith
      · exact hne ⟨ρ.im, hmem_above⟩
    have hcont0 : ContinuousAt (fun t : ℝ => f t 0) T := by
      have hplus : ContinuousAt (fun t : ℝ =>
          riemannZeta (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) T := by
        have hline : ContinuousAt (fun t : ℝ => (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) T := by
          fun_prop
        have hne1 : (((5 / 4 : ℝ) : ℂ) + (T : ℂ) * I) ≠ 1 := by
          intro h; have him := congrArg Complex.im h; simp at him; linarith
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun t : ℝ => (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I)) (x := T)
          ((analyticOn_riemannZeta _ (by simpa using hne1)).continuousAt) hline
      have hminus : ContinuousAt (fun t : ℝ =>
          riemannZeta (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I)) T := by
        have hline : ContinuousAt (fun t : ℝ => (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I)) T := by
          fun_prop
        have hne1 : (((5 / 4 : ℝ) : ℂ) - (T : ℂ) * I) ≠ 1 := by
          intro h; have him := congrArg Complex.im h; simp at him; linarith
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun t : ℝ => (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I)) (x := T)
          ((analyticOn_riemannZeta _ (by simpa using hne1)).continuousAt) hline
      have hp : ContinuousAt (fun t : ℝ =>
          riemannZeta (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) ^ N) T := hplus.pow N
      have hm : ContinuousAt (fun t : ℝ =>
          riemannZeta (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I) ^ N) T := hminus.pow N
      have hfun : (fun t : ℝ => f t 0) =
          fun t : ℝ => (riemannZeta (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) ^ N +
            riemannZeta (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I) ^ N) / 2 := by
        funext t
        dsimp only [f]
        have h54 : (((5 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) := by norm_num
        simp only [zero_add, h54]
      rw [hfun]
      simpa only [Pi.add_apply] using (hp.add hm).div_const 2
    obtain ⟨δc, hδcpos, hδc⟩ :=
      Metric.eventually_nhds_iff.mp (hcont0.eventually_ne hf0)
    let εgood : ℝ := min (εord / 2) (δc / 2)
    have hεgood_pos : 0 < εgood := lt_min (by positivity) (by positivity)
    let D : ℝ := min 1 (εgood / 2)
    have hDpos : 0 < D := by
      dsimp only [D]
      exact lt_min (by norm_num) (by positivity)
    have hDleGood : D ≤ εgood := by
      dsimp only [D]
      have : εgood / 2 ≤ εgood := by linarith
      exact le_trans (min_le_right _ _) this
    have hDleOrd : D ≤ εord / 2 := by
      have h1 : D ≤ εgood := hDleGood
      have h2 : εgood ≤ εord / 2 := min_le_left _ _
      linarith
    let F : ℝ → ℝ → ℂ := fun t φ => f t (circleMap 0 1.32 φ)
    have harg_ne_plus : ∀ (φ s : ℝ), 1400 ≤ s →
        circleMap 0 1.32 φ + 5 / 4 + (s : ℂ) * I ≠ 1 := by
      intro φ s hs h
      have him := congrArg Complex.im h
      have hnormz : ‖circleMap 0 1.32 φ‖ = (1.32 : ℝ) := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1.32)]
          using Complex.norm_circleMap_zero 1.32 φ
      have hb := Complex.abs_im_le_norm (circleMap 0 1.32 φ)
      rw [hnormz] at hb
      have hlow := (abs_le.mp hb).1
      simp only [Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re,
        Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at him
      linarith
    have harg_ne_minus : ∀ (φ s : ℝ), 1400 ≤ s →
        circleMap 0 1.32 φ + 5 / 4 - (s : ℂ) * I ≠ 1 := by
      intro φ s hs h
      have him := congrArg Complex.im h
      have hnormz : ‖circleMap 0 1.32 φ‖ = (1.32 : ℝ) := by
        simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1.32)]
          using Complex.norm_circleMap_zero 1.32 φ
      have hb := Complex.abs_im_le_norm (circleMap 0 1.32 φ)
      rw [hnormz] at hb
      have hup := (abs_le.mp hb).2
      simp only [Complex.sub_im, Complex.add_im, Complex.div_ofNat_im, Complex.im_ofNat,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_im, Complex.I_re, Complex.one_im, mul_zero, mul_one, sub_zero,
        add_zero, zero_add] at him
      linarith
    have hFcont : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2)
        (Set.Icc T (T + D) ×ˢ Set.univ) := by
      intro p hp
      rcases p with ⟨t, φ⟩
      have ht : t ∈ Set.Icc T (T + D) := hp.1
      have htar : 1400 ≤ t := le_trans hT ht.1
      have hg1 : ContinuousAt (fun q : ℝ × ℝ =>
          circleMap 0 1.32 q.2 + 5 / 4 + (q.1 : ℂ) * I) (t, φ) := by
        have hc : Continuous (fun q : ℝ × ℝ =>
            circleMap 0 1.32 q.2 + 5 / 4 + (q.1 : ℂ) * I) := by
          unfold circleMap; fun_prop
        exact hc.continuousAt
      have hg2 : ContinuousAt (fun q : ℝ × ℝ =>
          circleMap 0 1.32 q.2 + 5 / 4 - (q.1 : ℂ) * I) (t, φ) := by
        have hc : Continuous (fun q : ℝ × ℝ =>
            circleMap 0 1.32 q.2 + 5 / 4 - (q.1 : ℂ) * I) := by
          unfold circleMap; fun_prop
        exact hc.continuousAt
      have hz1 : ContinuousAt (fun q : ℝ × ℝ =>
          riemannZeta (circleMap 0 1.32 q.2 + 5 / 4 + (q.1 : ℂ) * I)) (t, φ) :=
        ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ => circleMap 0 1.32 q.2 + 5 / 4 + (q.1 : ℂ) * I)
          (x := (t, φ))
          ((analyticOn_riemannZeta _ (by simpa using harg_ne_plus φ t htar)).continuousAt) hg1
      have hz2 : ContinuousAt (fun q : ℝ × ℝ =>
          riemannZeta (circleMap 0 1.32 q.2 + 5 / 4 - (q.1 : ℂ) * I)) (t, φ) :=
        ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ => circleMap 0 1.32 q.2 + 5 / 4 - (q.1 : ℂ) * I)
          (x := (t, φ))
          ((analyticOn_riemannZeta _ (by simpa using harg_ne_minus φ t htar)).continuousAt) hg2
      have h1 : ContinuousAt (fun q : ℝ × ℝ =>
          riemannZeta (circleMap 0 1.32 q.2 + 5 / 4 + (q.1 : ℂ) * I) ^ N) (t, φ) :=
        hz1.pow N
      have h2 : ContinuousAt (fun q : ℝ × ℝ =>
          riemannZeta (circleMap 0 1.32 q.2 + 5 / 4 - (q.1 : ℂ) * I) ^ N) (t, φ) :=
        hz2.pow N
      have hfinal : ContinuousAt (fun q : ℝ × ℝ =>
          (riemannZeta (circleMap 0 1.32 q.2 + 5 / 4 + (q.1 : ℂ) * I) ^ N +
            riemannZeta (circleMap 0 1.32 q.2 + 5 / 4 - (q.1 : ℂ) * I) ^ N) / 2)
          (t, φ) := (h1.add h2).div_const 2
      exact hfinal.continuousWithinAt
    have hlogT : IntervalIntegrable (fun φ : ℝ => Real.log ‖F T φ‖) volume 0 π := by
      have h := powered_log_integrable_expr_r8m4 T hT N
      simpa [F, f] using h
    have hlog_all : ∀ t ∈ Set.Icc T (T + D),
        IntervalIntegrable (fun φ : ℝ => Real.log ‖F t φ‖) volume 0 π := by
      intro t ht
      have ht1400 : 1400 ≤ t := le_trans hT ht.1
      have h := powered_log_integrable_expr_r8m4 t ht1400 N
      simpa [F, f] using h
    have hft0_good : ∀ t ∈ Set.Icc T (T + D), f t 0 ≠ 0 := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with htEq | htLt
      · rw [← htEq]; exact hf0
      · have hleE : D ≤ δc / 2 := le_trans hDleGood (min_le_right _ _)
        have hdist : dist t T < δc := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith [ht.2]
        exact hδc hdist
    have hzeros : ∀ t ∈ Set.Icc T (T + D),
        volume {φ : ℝ | φ ∈ Set.Icc 0 π ∧ F t φ = 0} = 0 := by
      intro t ht
      have ht1400 : 1400 ≤ t := le_trans hT ht.1
      have hft0' : f t 0 ≠ 0 := hft0_good t ht
      have hf_t_an : AnalyticOnNhd ℂ (f t) (Metric.closedBall 0 |(1.32 : ℝ)|) := by
        have h := powered_analytic_closedBall_r8m4 t ht1400 N
        simpa [f] using h
      have hzero := analytic_zeros_circle_measure_zero_r8m4 (f t)
        (by norm_num : (0 : ℝ) < 1.32) hf_t_an hft0'
      simpa [F] using hzero
    have hUpper := semicircle_log_integral_upper_r8m4 F T D hDpos hFcont hlogT hlog_all hzeros
    let B : ℝ → ℝ := fun s =>
      s / (2 * Real.pi) * Real.log (s / (2 * Real.pi)) - s / (2 * Real.pi) + 7 / 8
    let G : ℝ → ℝ := fun s =>
      |(∫ y in (0 : ℝ)..(s / 2),
        (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
        s / 2 * Real.log (s / 2) + s / 2 + Real.pi / 8|
    let J : ℝ → ℝ := fun s =>
      (∫ φ in (0 : ℝ)..π,
        Real.log ‖(riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
          (s : ℂ) * I)) ^ N +
          riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
            (s : ℂ) * I)) ^ N) / 2‖) /
        (2 * Real.pi * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      1 / 2 + 4 / (Real.pi * s) -
      Real.log ‖(riemannZeta ((((5 / 4 : ℝ) : ℂ) + (s : ℂ) * I)) ^ N +
        riemannZeta ((((5 / 4 : ℝ) : ℂ) - (s : ℂ) * I)) ^ N) / 2‖ /
        (2 * Real.log (4 * 1.32 / 3) * (N : ℝ)) +
      G s / Real.pi + 3 / (N : ℝ)
    change |L1Zeta.NZr T - B T| ≤ J T
    apply le_of_forall_pos_le_add
    intro η hη
    let D0 : ℝ := 2 * Real.pi * Real.log (4 * 1.32 / 3) * (N : ℝ)
    have hD0pos : 0 < D0 := by
      dsimp only [D0]
      positivity
    obtain ⟨δA, hδApos, hδA⟩ := hUpper (η * D0 / 8) (by positivity)
    -- continuity of B
    have hBcont : ContinuousAt B T := by
      have hlin : ContinuousAt (fun t : ℝ => t / (2 * Real.pi)) T := by fun_prop
      have hTdiv : T / (2 * Real.pi) ≠ 0 := by positivity
      have hlogc : ContinuousAt (fun t : ℝ => Real.log (t / (2 * Real.pi))) T :=
        ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => t / (2 * Real.pi)) (x := T)
          (Real.continuousAt_log hTdiv) hlin
      have hcast : ContinuousAt (fun t : ℝ => t / (2 * Real.pi) * Real.log (t / (2 * Real.pi))) T :=
        hlin.mul hlogc
      exact ((hcast.sub hlin).add continuousAt_const)
    obtain ⟨δB, hδBpos, hδB⟩ := (Metric.continuousAt_iff.mp hBcont) (η / 2) (by linarith)
    -- continuity of G
    have hdigamma_eq_deriv : ∀ s : ℝ,
        (∫ y in (0 : ℝ)..(s / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) =
        ∫ y in (0 : ℝ)..(s / 2),
          (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
            Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re := by
      intro s
      apply intervalIntegral.integral_congr
      intro y _
      dsimp only
      rw [Complex.digamma_def, logDeriv_apply]
    have hGcont_eq : ContinuousAt (fun s : ℝ =>
        (∫ y in (0 : ℝ)..(s / 2),
          (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          s / 2 * Real.log (s / 2) + s / 2 + Real.pi / 8) T :=
      gamma_remainder_continuousOn_r8m4.continuousAt (Ioi_mem_nhds hT0)
    have hGraw_cont : ContinuousAt (fun s : ℝ =>
        (∫ y in (0 : ℝ)..(s / 2),
          (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
            Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          s / 2 * Real.log (s / 2) + s / 2 + Real.pi / 8) T := by
      have hEqfun : (fun s : ℝ =>
          (∫ y in (0 : ℝ)..(s / 2),
            (Complex.digamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
            s / 2 * Real.log (s / 2) + s / 2 + Real.pi / 8) =
          fun s : ℝ =>
          (∫ y in (0 : ℝ)..(s / 2),
            (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
              Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
            s / 2 * Real.log (s / 2) + s / 2 + Real.pi / 8 := by
        funext s
        rw [hdigamma_eq_deriv s]
      rwa [hEqfun] at hGcont_eq
    have hGcont : ContinuousAt G T :=
      ContinuousAt.comp (g := abs) (f := fun s : ℝ =>
        (∫ y in (0 : ℝ)..(s / 2),
          (deriv Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
            Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)).re) -
          s / 2 * Real.log (s / 2) + s / 2 + Real.pi / 8)
        (x := T) continuous_abs.continuousAt hGraw_cont
    let Dlog : ℝ := 2 * Real.log (4 * 1.32 / 3) * (N : ℝ)
    have hDlogpos : 0 < Dlog := by
      dsimp only [Dlog]; positivity
    have hlog0_cont : ContinuousAt (fun t : ℝ => Real.log ‖f t 0‖) T := by
      have hnorm : ContinuousAt (fun t : ℝ => ‖f t 0‖) T := hcont0.norm
      have hne : ‖f T 0‖ ≠ 0 := norm_ne_zero_iff.mpr hf0
      exact ContinuousAt.comp (g := Real.log) (f := fun t : ℝ => ‖f t 0‖) (x := T)
        (Real.continuousAt_log hne) hnorm
    obtain ⟨δB, hδBpos, hδB⟩ :=
      (Metric.continuousAt_iff.mp hBcont) (η / 2) (by linarith)
    obtain ⟨δG, hδGpos, hδG⟩ :=
      (Metric.continuousAt_iff.mp hGcont) (η * Real.pi / 8) (by positivity)
    obtain ⟨δL, hδLpos, hδL⟩ :=
      (Metric.continuousAt_iff.mp hlog0_cont) (η * Dlog / 8) (by positivity)
    let δ : ℝ := min (min (min (min D δA) δB) δG) δL
    have hδpos : 0 < δ := by
      dsimp only [δ]
      exact lt_min (lt_min (lt_min (lt_min hDpos hδApos) hδBpos) hδGpos) hδLpos
    have hδD : δ ≤ D := by
      dsimp only [δ]
      exact le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hδAle : δ ≤ δA := by
      dsimp only [δ]
      exact le_trans (min_le_left _ _)
        (le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
    have hδBle : δ ≤ δB := by
      dsimp only [δ]
      exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
    have hδGle : δ ≤ δG := by
      dsimp only [δ]
      exact le_trans (min_le_left _ _) (min_le_right _ _)
    have hδLle : δ ≤ δL := min_le_right _ _
    let t : ℝ := T + δ / 2
    have htT : T < t := by dsimp only [t]; linarith
    have htD : t < T + D := by dsimp only [t]; linarith
    have htIcc : t ∈ Set.Icc T (T + D) := ⟨le_of_lt htT, le_of_lt htD⟩
    have ht1400 : 1400 ≤ t := le_trans hT (le_of_lt htT)
    have htord : t < T + εord := by
      have hDleOrd' : D ≤ εord := by linarith [hDleOrd]
      linarith
    have hord_t : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ t :=
      hnozero_ord t htT htord
    have hft0_t : f t 0 ≠ 0 := hft0_good t htIcc
    have hG_t : (riemannZeta (((5 / 4 : ℝ) : ℂ) + (t : ℂ) * I) ^ N +
        riemannZeta (((5 / 4 : ℝ) : ℂ) - (t : ℂ) * I) ^ N) / 2 ≠ 0 := by
      simpa [f] using hft0_t
    have hbound_t := powered_count_bound_off_jensen_r8m4 t ht1400 hord_t N hN hG_t
    have hNZeq : L1Zeta.NZr t = L1Zeta.NZr T := by
      have hAeq : L1Zeta.A t = L1Zeta.A T := by
        apply Finset.ext
        intro i
        rw [L1Zeta.mem_A, L1Zeta.mem_A]
        constructor
        · rintro ⟨hi0, hit⟩
          refine ⟨hi0, ?_⟩
          by_contra hnot
          have hTlt : T < LeanLab.RamareSaouter2003.L3Zeta.gZ i := lt_of_not_ge hnot
          have hltε : LeanLab.RamareSaouter2003.L3Zeta.gZ i < T + εord := by
            have hDleOrd' : D ≤ εord := by linarith [hDleOrd]
            linarith [hit, htD]
          have hstrip := LeanLab.RamareSaouter2003.L3Zeta.mem_strip i.1
          exact (hnozero_ord (LeanLab.RamareSaouter2003.L3Zeta.gZ i) hTlt hltε
            i.1 hstrip.1 hstrip.2.1 hstrip.2.2) rfl
        · rintro ⟨hi0, hiT⟩
          exact ⟨hi0, le_trans hiT (le_of_lt htT)⟩
      unfold L1Zeta.NZr L1Zeta.NZ
      rw [hAeq]
    let Iexpr : ℝ → ℝ := fun s =>
      ∫ φ in (0 : ℝ)..π,
        Real.log ‖(riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 +
          (s : ℂ) * I)) ^ N +
          riemannZeta ((((1.32 : ℂ) * Complex.exp (φ * Complex.I)) + 5 / 4 -
            (s : ℂ) * I)) ^ N) / 2‖
    let Lcen : ℝ → ℝ := fun s =>
      Real.log ‖(riemannZeta ((((5 / 4 : ℝ) : ℂ) + (s : ℂ) * I)) ^ N +
        riemannZeta ((((5 / 4 : ℝ) : ℂ) - (s : ℂ) * I)) ^ N) / 2‖
    let Jf : ℝ → ℝ := fun s =>
      Iexpr s / D0 + 1 / 2 + 4 / (Real.pi * s) - Lcen s / Dlog + G s / Real.pi + 3 / (N : ℝ)
    change |L1Zeta.NZr T - B T| ≤ Jf T + η
    have hIcongr : ∀ s : ℝ, (∫ φ in (0 : ℝ)..π, Real.log ‖F s φ‖) = Iexpr s := by
      intro s
      apply intervalIntegral.integral_congr
      intro φ hφ
      simp only [F, f, Iexpr, circleMap, zero_add, Complex.ofReal_ofScientific]
    have hδA_use : t < T + δA := by dsimp only [t]; linarith [hδAle]
    have hgen := hδA t (by dsimp only [t]; linarith) hδA_use
    rw [hIcongr t, hIcongr T] at hgen
    have hIdiv : Iexpr t / D0 ≤ Iexpr T / D0 + η / 8 := by
      have hdiv := div_le_div_of_nonneg_right hgen hD0pos.le
      have hrhs : (Iexpr T + η * D0 / 8) / D0 = Iexpr T / D0 + η / 8 := by
        field_simp [hD0pos.ne']
      rwa [hrhs] at hdiv
    have h4le : 4 / (Real.pi * t) ≤ 4 / (Real.pi * T) := by
      apply div_le_div_of_nonneg_left (by norm_num)
      · positivity
      · nlinarith [Real.pi_pos, htT]
    have hdistB : dist t T < δB := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htT)]
      dsimp only [t]; linarith [hδBle]
    have hBdiff : dist (B t) (B T) < η / 2 := hδB (x := t) hdistB
    have hBabs : |B t - B T| < η / 2 := by
      simpa [Real.dist_eq] using hBdiff
    have hdistG : dist t T < δG := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htT)]
      dsimp only [t]; linarith [hδGle]
    have hGdiff : |G t - G T| < η * Real.pi / 8 := by
      have := hδG (x := t) hdistG
      simpa [Real.dist_eq] using this
    have hGdiv : G t / Real.pi ≤ G T / Real.pi + η / 8 := by
      have htri : G t ≤ G T + |G t - G T| := by
        have := le_abs_self (G t - G T); linarith
      have h1 := div_le_div_of_nonneg_right htri Real.pi_pos.le
      rw [add_div] at h1
      have h2 : |G t - G T| / Real.pi ≤ η / 8 := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [hGdiff]
      linarith
    have hdistL : dist t T < δL := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htT)]
      dsimp only [t]; linarith [hδLle]
    have hlogdiff : |Real.log ‖f t 0‖ - Real.log ‖f T 0‖| < η * Dlog / 8 := by
      have := hδL (x := t) hdistL
      simpa [Real.dist_eq] using this
    have hlogdiv : -(Real.log ‖f t 0‖) / Dlog ≤
        -(Real.log ‖f T 0‖) / Dlog + η / 8 := by
      have hquot := div_le_div_of_nonneg_right
        (show Real.log ‖f T 0‖ - Real.log ‖f t 0‖ ≤ η * Dlog / 8 by linarith [abs_lt.mp hlogdiff |>.1]) hDlogpos.le
      have heq : -(Real.log ‖f t 0‖) / Dlog =
          -(Real.log ‖f T 0‖) / Dlog +
            (Real.log ‖f T 0‖ - Real.log ‖f t 0‖) / Dlog := by
        field_simp [hDlogpos.ne']; ring
      have hcancel : (η * Dlog / 8) / Dlog = η / 8 := by
        field_simp [hDlogpos.ne']
      linarith
    have hLcen_eq : ∀ s : ℝ, Lcen s = Real.log ‖f s 0‖ := by
      intro s
      dsimp only [Lcen, f]
      have h54 : (((5 / 4 : ℝ) : ℂ)) = (5 / 4 : ℂ) := by norm_num
      simp only [zero_add, h54]
    have hlogdiv' : -Lcen t / Dlog ≤ -Lcen T / Dlog + η / 8 := by
      simpa [hLcen_eq t, hLcen_eq T] using hlogdiv
    have hJle : Jf t ≤ Jf T + η / 2 := by
      dsimp only [Jf]
      have hsum :
          (Iexpr t / D0 + 4 / (Real.pi * t) + (-(Lcen t / Dlog)) + G t / Real.pi) ≤
          (Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
            3 * η / 8 := by
        have h := add_le_add (add_le_add (add_le_add hIdiv h4le) hlogdiv') hGdiv
        simp only [neg_div] at h
        calc (Iexpr t / D0 + 4 / (Real.pi * t) + (-(Lcen t / Dlog)) + G t / Real.pi)
            ≤ ((Iexpr T / D0 + η / 8) + 4 / (Real.pi * T) +
                (-(Lcen T / Dlog) + η / 8) + (G T / Real.pi + η / 8)) := h
          _ = (Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
                3 * η / 8 := by ring
      have hLHS :
          Iexpr t / D0 + 1 / 2 + 4 / (Real.pi * t) - Lcen t / Dlog +
              G t / Real.pi + 3 / (N : ℝ) =
          (Iexpr t / D0 + 4 / (Real.pi * t) + (-(Lcen t / Dlog)) + G t / Real.pi) +
            (1 / 2 + 3 / (N : ℝ)) := by ring
      have hRHS :
          Iexpr T / D0 + 1 / 2 + 4 / (Real.pi * T) - Lcen T / Dlog +
              G T / Real.pi + 3 / (N : ℝ) + η / 2 =
          ((Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
            (1 / 2 + 3 / (N : ℝ))) + η / 2 := by ring
      rw [hLHS, hRHS]
      have hstep := add_le_add_left hsum (1 / 2 + 3 / (N : ℝ))
      calc (Iexpr t / D0 + 4 / (Real.pi * t) + (-(Lcen t / Dlog)) + G t / Real.pi) +
            (1 / 2 + 3 / (N : ℝ))
          ≤ ((Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
              3 * η / 8) + (1 / 2 + 3 / (N : ℝ)) := hstep
        _ = ((Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
              (1 / 2 + 3 / (N : ℝ))) + 3 * η / 8 := by ring
        _ ≤ ((Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
              (1 / 2 + 3 / (N : ℝ))) + η / 2 := by
            have hηle : 3 * η / 8 ≤ η / 2 := by linarith only [hη]
            exact add_le_add_right hηle
              ((Iexpr T / D0 + 4 / (Real.pi * T) + (-(Lcen T / Dlog)) + G T / Real.pi) +
                (1 / 2 + 3 / (N : ℝ)))
    have hbase_abs : |B t - B T| < η / 2 := hBabs
    have hstep :
        |L1Zeta.NZr T - B T| ≤ |L1Zeta.NZr T - B t| + |B t - B T| := by
      have : (L1Zeta.NZr T - B T) = (L1Zeta.NZr T - B t) + (B t - B T) := by ring
      rw [this]
      exact abs_add_le _ _
    have hstep2 : |L1Zeta.NZr T - B t| = |L1Zeta.NZr t - B t| := by rw [hNZeq]
    have hbound_t' : |L1Zeta.NZr t - B t| ≤ Jf t := by
      simpa only [Jf, Iexpr, Lcen, D0, Dlog, G, B] using hbound_t
    calc |L1Zeta.NZr T - B T|
        ≤ |L1Zeta.NZr T - B t| + |B t - B T| := hstep
      _ = |L1Zeta.NZr t - B t| + |B t - B T| := by rw [hstep2]
      _ ≤ Jf t + η / 2 := by
          linarith only [hbound_t', hbase_abs]
      _ ≤ Jf T + η := by linarith only [hJle, hη]

end LeanLab.RamareSaouter2003.HelpersStage4
