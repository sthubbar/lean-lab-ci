import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_zeta1129
import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryKernel855
import LeanLab.PNTPort.DirichletZF.U1482Jensen

namespace LeanLab.LPZ2007

open Finset Real
open Complex MeasureTheory Topology Filter Set
open scoped Interval

noncomputable section

theorem zeta_bound_half_k3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s ≠ 1 →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im| + ‖s - 1‖⁻¹) := by
  obtain ⟨Z, hZ0, hZ⟩ := zeta_norm_le_of_two_le_re1129
  refine ⟨max Z 8, by positivity, ?_⟩
  intro s hs hs1
  have hs0 : 0 < s.re := by linarith
  by_cases h2 : 2 ≤ s.re
  · have h := hZ s h2
    have hge1 : (1 : ℝ) ≤ 1 + |s.im| + ‖s - 1‖⁻¹ := by
      have h1 := abs_nonneg s.im
      have h2 : (0 : ℝ) ≤ ‖s - 1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
      linarith
    calc ‖riemannZeta s‖ ≤ Z := h
      _ ≤ max Z 8 := le_max_left _ _
      _ = (max Z 8) * 1 := by ring
      _ ≤ (max Z 8) * (1 + |s.im| + ‖s - 1‖⁻¹) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
  · push Not at h2
    have hg := LeanLab.PNTPort.DirichletZF.U1482.norm_gZ_le hs0 hs1
    rw [LeanLab.PNTPort.DirichletZF.U1482.gZ_of_ne hs1, norm_mul] at hg
    rw [mul_comm (‖s - 1‖)] at hg
    have hnorm1 : 0 < ‖s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hs1)
    have hζ : ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := by
      have hdiv : ‖riemannZeta s‖ ≤
          (‖s - 1‖ + 1 + ‖s‖ * ‖s - 1‖ / s.re) / ‖s - 1‖ :=
        (le_div_iff₀ hnorm1).mpr hg
      refine hdiv.trans (le_of_eq ?_)
      field_simp [hnorm1.ne']
    have hsn := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hs0] at hsn
    have hdiv : ‖s‖ / s.re ≤ 2 * (1 + |s.im|) := by
      rw [div_le_iff₀ hs0]
      have hab := abs_nonneg s.im
      nlinarith
    have hinv : (0 : ℝ) ≤ ‖s - 1‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
    have him : (0 : ℝ) ≤ |s.im| := abs_nonneg _
    have hle : 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re ≤ 4 * (1 + |s.im| + ‖s - 1‖⁻¹) := by
      have e : 1 / ‖s - 1‖ = ‖s - 1‖⁻¹ := by rw [one_div]
      rw [e]
      nlinarith
    have hmax : (4 : ℝ) ≤ max Z 8 :=
      le_trans (by norm_num) (le_max_right _ _)
    calc ‖riemannZeta s‖ ≤ 1 + 1 / ‖s - 1‖ + ‖s‖ / s.re := hζ
      _ ≤ 4 * (1 + |s.im| + ‖s - 1‖⁻¹) := hle
      _ ≤ (max Z 8) * (1 + |s.im| + ‖s - 1‖⁻¹) :=
          mul_le_mul_of_nonneg_right hmax (by positivity)

theorem gamma_exp_decay_strip_k3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, -(1 / 2 : ℝ) ≤ w.re → w.re ≤ 3 / 2 →
      1 ≤ |w.im| → ‖Complex.Gamma w‖ ≤
        C * (1 + |w.im|) * Real.exp (-(Real.pi * |w.im| / 2)) := by
  refine ⟨30 * Real.sqrt (2 * Real.pi), by positivity, ?_⟩
  intro w hw1 hw2 hit
  have hw0 : w ≠ 0 := by
    intro h
    rw [h] at hit
    simp at hit
    norm_num at hit
  have hmul : ‖w‖ * ‖Complex.Gamma w‖ = ‖Complex.Gamma (w + 1)‖ := by
    rw [Complex.Gamma_add_one w hw0, norm_mul]
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hbase : ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 5 / 2 → 0 ≤ z.im →
      ‖Complex.Gamma z‖ ≤ Real.sqrt (2 * Real.pi) * ‖z + 1‖ ^ 2 *
        Real.exp (-(Real.pi * z.im / 2)) := fun z h1 h2 h3 =>
    LeanLab.PNTPort.ZetaZeros.norm_Gamma_le_PL2 h1 h2
  have hkey : ‖Complex.Gamma w‖ ≤
      Real.sqrt (2 * Real.pi) * (‖w + 2‖ ^ 2 / ‖w‖) *
        Real.exp (-(Real.pi * |w.im| / 2)) := by
    rcases le_or_gt 0 w.im with him | him
    · have h1 : (1 : ℝ) / 2 ≤ (w + 1).re := by simp; linarith
      have h2 : (w + 1).re ≤ 5 / 2 := by simp; linarith
      have h3 : 0 ≤ (w + 1).im := by simp; linarith
      have hPL := hbase (w + 1) h1 h2 h3
      have him1 : (w + 1).im = w.im := by simp
      rw [him1] at hPL
      have habs : |w.im| = w.im := abs_of_nonneg him
      rw [habs]
      have h1' : ‖Complex.Gamma (w + 1)‖ / ‖w‖ ≤
          Real.sqrt (2 * Real.pi) * ‖w + 2‖ ^ 2 *
            Real.exp (-(Real.pi * w.im / 2)) / ‖w‖ := by
        have hPL' : ‖Complex.Gamma (w + 1)‖ ≤ Real.sqrt (2 * Real.pi) * ‖w + 2‖ ^ 2 *
            Real.exp (-(Real.pi * w.im / 2)) := by
          simpa [show (1 : ℂ) + 1 = 2 by norm_num, add_assoc] using hPL
        exact div_le_div_of_nonneg_right hPL' hwpos.le
      have h2' : ‖Complex.Gamma w‖ = ‖Complex.Gamma (w + 1)‖ / ‖w‖ := by
        rw [eq_div_iff hwpos.ne']
        linarith
      rw [h2']
      calc _ ≤ _ := h1'
        _ = Real.sqrt (2 * Real.pi) * (‖w + 2‖ ^ 2 / ‖w‖) *
              Real.exp (-(Real.pi * w.im / 2)) := by
            field_simp [hwpos.ne']
    · let z : ℂ := starRingEnd ℂ w + 1
      have hzre : z.re = w.re + 1 := by simp [z]
      have hzim : z.im = -w.im := by simp [z]
      have h1 : (1 : ℝ) / 2 ≤ z.re := by rw [hzre]; linarith
      have h2 : z.re ≤ 5 / 2 := by rw [hzre]; linarith
      have h3 : 0 ≤ z.im := by rw [hzim]; linarith
      have hPL := hbase z h1 h2 h3
      have hnormeq : ‖Complex.Gamma (w + 1)‖ = ‖Complex.Gamma z‖ := by
        have hconj : starRingEnd ℂ (w + 1) = z := by
          dsimp [z]
          rw [map_add]
          simp
        calc ‖Complex.Gamma (w + 1)‖ = ‖starRingEnd ℂ (Complex.Gamma (w + 1))‖ := by
              rw [Complex.norm_conj]
          _ = ‖Complex.Gamma (starRingEnd ℂ (w + 1))‖ := by
              rw [Complex.Gamma_conj]
          _ = ‖Complex.Gamma z‖ := by rw [hconj]
      have hPL' : ‖Complex.Gamma (w + 1)‖ ≤ Real.sqrt (2 * Real.pi) * ‖w + 2‖ ^ 2 *
          Real.exp (-(Real.pi * (-w.im) / 2)) := by
        rw [hnormeq]
        have hzeq : ‖z + 1‖ = ‖w + 2‖ := by
          have hc : z + 1 = starRingEnd ℂ (w + 2) := by
            apply Complex.ext <;> simp [z] <;> ring
          rw [hc, Complex.norm_conj]
        rw [← hzeq]
        simpa [hzim] using hPL
      have habs : |w.im| = -w.im := abs_of_neg him
      rw [habs]
      have h1' : ‖Complex.Gamma (w + 1)‖ / ‖w‖ ≤
          Real.sqrt (2 * Real.pi) * ‖w + 2‖ ^ 2 *
            Real.exp (-(Real.pi * (-w.im) / 2)) / ‖w‖ :=
        div_le_div_of_nonneg_right hPL' hwpos.le
      have h2' : ‖Complex.Gamma w‖ = ‖Complex.Gamma (w + 1)‖ / ‖w‖ := by
        rw [eq_div_iff hwpos.ne']
        linarith
      rw [h2']
      calc _ ≤ _ := h1'
        _ = Real.sqrt (2 * Real.pi) * (‖w + 2‖ ^ 2 / ‖w‖) *
              Real.exp (-(Real.pi * (-w.im) / 2)) := by
            field_simp [hwpos.ne']
  have hratio : ‖w + 2‖ ^ 2 / ‖w‖ ≤ 9 * ‖w‖ := by
    have htri : ‖w + 2‖ ≤ ‖w‖ + 2 := by
      simpa using norm_add_le w (2 : ℂ)
    have hle : ‖w‖ + 2 ≤ 3 * ‖w‖ := by
      have hwn : (1 : ℝ) ≤ ‖w‖ := by
        calc (1 : ℝ) ≤ |w.im| := hit
          _ ≤ ‖w‖ := Complex.abs_im_le_norm w
      linarith
    have hsq : ‖w + 2‖ ^ 2 ≤ (3 * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (htri.trans hle) 2
    rw [div_le_iff₀ hwpos]
    nlinarith
  have hwle : ‖w‖ ≤ (5 / 2) * |w.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    have h1 : |w.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg w.im]
  have hlin : ‖w‖ ≤ (5 / 2) * (1 + |w.im|) := by
    nlinarith [abs_nonneg w.im]
  have hstep1 : Real.sqrt (2 * Real.pi) * (‖w + 2‖ ^ 2 / ‖w‖) *
        Real.exp (-(Real.pi * |w.im| / 2)) ≤
      Real.sqrt (2 * Real.pi) * (9 * ((5 / 2) * (1 + |w.im|))) *
        Real.exp (-(Real.pi * |w.im| / 2)) := by
    have hpos : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
    have hexp : 0 ≤ Real.exp (-(Real.pi * |w.im| / 2)) := (Real.exp_pos _).le
    have h1 : ‖w + 2‖ ^ 2 / ‖w‖ ≤ 9 * ((5 / 2) * (1 + |w.im|)) := by
      have := mul_le_mul_of_nonneg_left hwle (show (0 : ℝ) ≤ 9 by norm_num)
      linarith
    gcongr
  have hstep2 : Real.sqrt (2 * Real.pi) * (9 * ((5 / 2) * (1 + |w.im|))) *
        Real.exp (-(Real.pi * |w.im| / 2)) ≤
      (30 * Real.sqrt (2 * Real.pi)) * (1 + |w.im|) *
        Real.exp (-(Real.pi * |w.im| / 2)) := by
    have hpos : 0 ≤ Real.sqrt (2 * Real.pi) * (1 + |w.im|) *
        Real.exp (-(Real.pi * |w.im| / 2)) := by positivity
    have hcoef : Real.sqrt (2 * Real.pi) * (9 * ((5 / 2) * (1 + |w.im|))) *
        Real.exp (-(Real.pi * |w.im| / 2)) =
        (45 / 2) * (Real.sqrt (2 * Real.pi) * (1 + |w.im|) *
          Real.exp (-(Real.pi * |w.im| / 2))) := by ring
    have hcoef2 : (30 * Real.sqrt (2 * Real.pi)) * (1 + |w.im|) *
        Real.exp (-(Real.pi * |w.im| / 2)) =
        30 * (Real.sqrt (2 * Real.pi) * (1 + |w.im|) *
          Real.exp (-(Real.pi * |w.im| / 2))) := by ring
    rw [hcoef, hcoef2]
    exact mul_le_mul_of_nonneg_right (by norm_num) hpos
  calc ‖Complex.Gamma w‖ ≤ _ := hkey
    _ = _ := by ring
    _ ≤ _ := hstep1
    _ ≤ _ := hstep2

theorem zero_count_rw_log_bound_k3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ T : ℝ, 2 ≤ T → |τ| + 4 ≤ 4 * T →
      Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * (|τ| + 4) ^ 2) /
          Real.log (7 / 6) ≤ C * Real.log T := by
  have hZ : 0 < LeanLab.PNTPort.DirichletZF.Z := LeanLab.PNTPort.DirichletZF.Z_pos
  have hl76 : 0 < Real.log (7 / 6) := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := max 0 (Real.log (384 * LeanLab.PNTPort.DirichletZF.Z))
  let C : ℝ := (A / Real.log 2 + 2) / Real.log (7 / 6)
  have hA : 0 ≤ A := le_max_left _ _
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, ?_⟩
  intro τ T hT hτ
  have hL2 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have hLpos : 0 < Real.log T := hl2.trans_le hL2
  have hsq : 24 * LeanLab.PNTPort.DirichletZF.Z * (|τ| + 4) ^ 2 ≤
      384 * LeanLab.PNTPort.DirichletZF.Z * T ^ 2 := by
    have h1 : (|τ| + 4) ^ 2 ≤ (4 * T) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hτ 2
    nlinarith [mul_pos hZ (by norm_num : (0 : ℝ) < 24)]
  have hlog1 : Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * (|τ| + 4) ^ 2) ≤
      Real.log (384 * LeanLab.PNTPort.DirichletZF.Z * T ^ 2) :=
    Real.log_le_log (by positivity) hsq
  have hposprod : 0 < 384 * LeanLab.PNTPort.DirichletZF.Z := by positivity
  have hlog2 : Real.log (384 * LeanLab.PNTPort.DirichletZF.Z * T ^ 2) =
      Real.log (384 * LeanLab.PNTPort.DirichletZF.Z) + 2 * Real.log T := by
    rw [Real.log_mul hposprod.ne' (by positivity), Real.log_pow]
    norm_num
  have hconst : Real.log (384 * LeanLab.PNTPort.DirichletZF.Z) ≤
      (A / Real.log 2) * Real.log T := by
    have hAle : Real.log (384 * LeanLab.PNTPort.DirichletZF.Z) ≤ A := le_max_right _ _
    have hdiv : A ≤ (A / Real.log 2) * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith
    linarith
  calc Real.log (24 * LeanLab.PNTPort.DirichletZF.Z * (|τ| + 4) ^ 2) /
        Real.log (7 / 6)
      ≤ (Real.log (384 * LeanLab.PNTPort.DirichletZF.Z * T ^ 2)) / Real.log (7 / 6) :=
        div_le_div_of_nonneg_right hlog1 hl76.le
    _ ≤ ((A / Real.log 2) * Real.log T + 2 * Real.log T) / Real.log (7 / 6) := by
        apply div_le_div_of_nonneg_right _ hl76.le
        rw [hlog2]
        linarith [hconst]
    _ = C * Real.log T := by
        dsimp [C]
        field_simp [hl76.ne']

lemma sum_le_sum_cover_k3q {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (S : Finset ℂ) (w : ℂ → ℝ) (hw : ∀ x, 0 ≤ w x)
    (P : ι → ℂ → Prop) [∀ i x, Decidable (P i x)]
    (hcover : ∀ x ∈ S, ∃ i ∈ I, P i x) :
    ∑ x ∈ S, w x ≤ ∑ i ∈ I, ∑ x ∈ S.filter (fun x => P i x), w x := by
  classical
  have hstep : ∑ x ∈ S, w x ≤
      ∑ x ∈ S, w x * ((I.filter (fun i => P i x)).card : ℝ) := by
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨i, hi, hPi⟩ := hcover x hx
    have hpos : 0 < (I.filter (fun i => P i x)).card :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hPi⟩⟩
    have hcard : (1 : ℝ) ≤ ((I.filter (fun i => P i x)).card : ℝ) := by
      exact_mod_cast hpos
    have hw0 := hw x
    nlinarith
  have heq : ∑ x ∈ S, w x * ((I.filter (fun i => P i x)).card : ℝ) =
      ∑ i ∈ I, ∑ x ∈ S.filter (fun x => P i x), w x := by
    calc ∑ x ∈ S, w x * ((I.filter (fun i => P i x)).card : ℝ)
        = ∑ x ∈ S, ∑ i ∈ I.filter (fun i => P i x), w x := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ = ∑ x ∈ S, ∑ i ∈ I, if P i x then w x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_filter]
      _ = ∑ i ∈ I, ∑ x ∈ S, if P i x then w x else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ i ∈ I, ∑ x ∈ S.filter (fun x => P i x), w x := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_filter]
  exact hstep.trans (le_of_eq heq)

theorem zero_count_interval_exists_k3q :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (T y δ : ℝ) (S : Finset ℂ), 2 ≤ T → 1 ≤ δ →
      |y| + 3 * δ + 10 ≤ 2 * T →
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - y| ≤ δ) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        (C0 * (2 * δ + 2)) * Real.log T := by
  classical
  obtain ⟨C0, hC0, hC0b⟩ := zero_count_rw_log_bound_k3q
  refine ⟨C0, hC0, ?_⟩
  intro T y δ S hT hδ hyT hS
  let K : ℕ := ⌊2 * δ⌋₊ + 2
  let τ : ℕ → ℝ := fun j => y - δ + 1 / 2 + j
  have hδ0 : 0 ≤ δ := by linarith
  have hKle : (K : ℝ) ≤ 2 * δ + 2 := by
    have hfloor : ((⌊2 * δ⌋₊ : ℕ) : ℝ) ≤ 2 * δ := Nat.floor_le (by positivity)
    dsimp [K]
    push_cast
    linarith
  have hτbound (j : ℕ) (hj : j < K) : |τ j| + 4 ≤ 4 * T := by
    have hjle : (j : ℝ) ≤ 2 * δ + 1 := by
      have : j ≤ ⌊2 * δ⌋₊ + 1 := by omega
      have hfl : ((⌊2 * δ⌋₊ : ℕ) : ℝ) ≤ 2 * δ := Nat.floor_le (by positivity)
      have hcast : (j : ℝ) ≤ ((⌊2 * δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hcast
      linarith
    have htri : |τ j| ≤ |y| + δ + 1 + (j : ℝ) := by
      dsimp [τ]
      calc |y - δ + 1 / 2 + (j : ℝ)|
          = |(y - δ + 1 / 2) + (j : ℝ)| := by ring_nf
        _ ≤ |y - δ + 1 / 2| + |(j : ℝ)| := abs_add_le _ _
        _ ≤ |y| + δ + 1 + (j : ℝ) := by
            have h1 : |y - δ + 1 / 2| ≤ |y| + δ + 1 := by
              calc |y - δ + 1 / 2| = |y + (-δ + 1 / 2)| := by ring_nf
                _ ≤ |y| + |-δ + 1 / 2| := abs_add_le _ _
                _ ≤ |y| + δ + 1 := by
                    have h2 : |-δ + 1 / 2| ≤ δ + 1 := by
                      rw [abs_le]
                      constructor <;> linarith
                    linarith
            have hj0 : |(j : ℝ)| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg j)
            linarith
    have hT0 : 0 < T := by linarith
    linarith
  have hcover : ∀ ρ ∈ S, ∃ j ∈ Finset.range K, |ρ.im - τ j| ≤ 1 / 2 := by
    intro ρ hρ
    obtain ⟨-, -, -, him⟩ := hS ρ hρ
    have hxlo : 0 ≤ ρ.im - (y - δ) := by
      have := abs_le.mp him
      linarith
    have hxhi : ρ.im - (y - δ) ≤ 2 * δ := by
      have := abs_le.mp him
      linarith
    let x : ℝ := ρ.im - (y - δ)
    let j : ℕ := ⌊x⌋₊
    have hxjlo : (j : ℝ) ≤ x := Nat.floor_le hxlo
    have hxjhi : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
    have hjK : j < K := by
      have hfl : ((⌊2 * δ⌋₊ : ℕ) : ℝ) ≤ 2 * δ := Nat.floor_le (by positivity)
      have hjl : (j : ℝ) < 2 * δ + 1 := by linarith
      have hjle : j ≤ ⌊2 * δ⌋₊ := Nat.floor_mono hxhi
      dsimp [K]
      omega
    refine ⟨j, Finset.mem_range.mpr hjK, ?_⟩
    have hτ : τ j = y - δ + 1 / 2 + (j : ℝ) := rfl
    rw [hτ]
    have hdiff : ρ.im - (y - δ + 1 / 2 + (j : ℝ)) = x - (j : ℝ) - 1 / 2 := by
      dsimp [x]; ring
    rw [hdiff, abs_le]
    constructor <;> linarith
  have hcover_sum := sum_le_sum_cover_k3q (Finset.range K) S
    (fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)) (fun _ => Nat.cast_nonneg _)
    (fun j ρ => |ρ.im - τ j| ≤ 1 / 2) hcover
  refine hcover_sum.trans ?_
  have hterm (j : ℕ) (hj : j ∈ Finset.range K) :
      (∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ j| ≤ 1 / 2),
          (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ C0 * Real.log T := by
    have hjlt : j < K := Finset.mem_range.mp hj
    have hSrw : ∀ ρ ∈ S.filter (fun ρ => |ρ.im - τ j| ≤ 1 / 2),
        ρ ∈ LeanLab.PNTPort.DirichletZF.U1482.RW riemannZeta (τ j) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      obtain ⟨hρS, hρd⟩ := hρ
      obtain ⟨hζ, hre1, hre2, -⟩ := hS ρ hρS
      exact ⟨hζ, hre1, hre2, hρd⟩
    have hwin := (LeanLab.PNTPort.DirichletZF.U1482.rw_count_zeta (τ j)).2
      (S.filter (fun ρ => |ρ.im - τ j| ≤ 1 / 2)) hSrw
    have hlog := hC0b (τ j) T hT (hτbound j hjlt)
    exact hwin.trans hlog
  calc ∑ j ∈ Finset.range K, ∑ ρ ∈ S.filter (fun ρ => |ρ.im - τ j| ≤ 1 / 2),
        (analyticOrderNatAt riemannZeta ρ : ℝ)
      ≤ ∑ j ∈ Finset.range K, C0 * Real.log T :=
        Finset.sum_le_sum hterm
    _ = (K : ℝ) * (C0 * Real.log T) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (C0 * (2 * δ + 2)) * Real.log T := by
        have hT0 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
        have h := mul_le_mul_of_nonneg_right hKle (mul_nonneg hC0 hT0)
        nlinarith

theorem mobius_convolution_k3q (X : ℕ) (hX : 1 ≤ X) (s : ℂ) (hs : 1 < s.re) :
    riemannZeta s * (∑ m ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)) =
      1 + ∑' n : ℕ, if X < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-s) else 0 := by
  classical
  let c (n : ℕ) : ℂ := if n ≤ X then (ArithmeticFunction.moebius n : ℂ) else 0
  let f : ℕ → ℂ := LSeries.convolution (fun _ : ℕ => (1 : ℂ)) c
  let g (n : ℕ) : ℂ := if X < n then
    (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
      (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-s) else 0
  let a (n : ℕ) : ℂ := if n = 1 then 1 else 0
  have hsupport (n : ℕ) (hn : n ∉ Finset.Icc 1 X) : LSeries.term c s n = 0 := by
    by_cases hn0 : n = 0
    · simp [hn0]
    have hNX : ¬ n ≤ X := fun h => hn (Finset.mem_Icc.mpr ⟨by omega, h⟩)
    rw [LSeries.term_of_ne_zero hn0]
    simp [c, hNX]
  have hc : LSeriesSummable c s := summable_of_ne_finset_zero hsupport
  have ht : LSeries c s = ∑ m ∈ Finset.Icc 1 X,
      (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s) := by
    unfold LSeries
    rw [tsum_eq_sum hsupport]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨hm₁, hmX⟩ := Finset.mem_Icc.mp hm
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_neg]
    simp [c, hmX, div_eq_mul_inv]
  have hfold (n : ℕ) : f n = ∑ d ∈ n.divisors, c d := by
    simp only [f, LSeries.convolution_def, Pi.one_apply, one_mul]
    rw [Nat.sum_divisorsAntidiagonal' (fun _ d => c d)]
  have hterm (n : ℕ) : LSeries.term f s n = a n + g n := by
    by_cases hn : n = 0
    · simp [a, g, hn]
    rw [LSeries.term_of_ne_zero hn, hfold, div_eq_mul_inv, ← Complex.cpow_neg]
    by_cases hb : X < n
    · have hn1 : n ≠ 1 := by omega
      simp [a, g, hb, hn1, c, Finset.sum_filter]
    · have hnX : n ≤ X := by omega
      have hsum : (∑ d ∈ n.divisors, c d) =
          ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) :=
        Finset.sum_congr rfl fun d hd => by
          simp [c, (Nat.divisor_le hd).trans hnX]
      have hmu : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) = a n := by
        have h := congrArg (fun F : ArithmeticFunction ℤ => F n)
          ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        have hh := congrArg (fun x : ℤ => (x : ℂ)) h
        simpa only [Int.cast_sum, apply_ite, Int.cast_one, Int.cast_zero, a] using hh
      rw [hsum, hmu]
      by_cases hn1 : n = 1
      · subst n
        have hg1 : g 1 = 0 := by dsimp [g]; rw [if_neg (by omega)]
        simp [a, hg1]
      · simp [a, g, hb, hn1]
  have hf : LSeriesSummable f s := (LSeriesSummable_one_iff.mpr hs).convolution hc
  have ha : Summable a := summable_of_ne_finset_zero (s := {1}) (by simp [a])
  have hg : Summable g :=
    (Summable.sub (show Summable (LSeries.term f s) from hf) ha).congr fun n => by
      simp [hterm]
  have ha1 : ∑' n, a n = 1 := by
    rw [tsum_eq_single 1 (by intro n hn; simp [a, hn])]
    simp [a]
  rw [← LSeries_one_eq_riemannZeta hs, ← ht,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hs) hc]
  change (∑' n, LSeries.term f s n) = 1 + ∑' n, g n
  simp_rw [hterm]
  rw [ha.tsum_add hg, ha1]

theorem mobius_coefficient_bound_k3q (X n : ℕ) :
    ‖∑ d ∈ n.divisors.filter (fun d => d ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ ≤
      (n.divisors.card : ℝ) := by
  calc _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ X),
        ‖(ArithmeticFunction.moebius d : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ n.divisors.filter (fun d => d ≤ X), (1 : ℝ) :=
        Finset.sum_le_sum fun d _ => by
          rw [Complex.norm_intCast, ← Int.cast_abs]
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    _ = ((n.divisors.filter (fun d => d ≤ X)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (n.divisors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _

theorem mobius_coefficient_bound_real_k3q (X n : ℕ) :
    ‖∑ d ∈ n.divisors.filter (fun d => d ≤ X), (ArithmeticFunction.moebius d : ℂ)‖ ≤
      (n : ℝ) := by
  refine (mobius_coefficient_bound_k3q X n).trans ?_
  exact_mod_cast Nat.card_divisors_le_self n

theorem mobius_polynomial_bound_k3q (X : ℕ) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)‖ ≤ X := by
  calc _ ≤ ∑ m ∈ Finset.Icc 1 X,
        ‖(ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 X, (1 : ℝ) := Finset.sum_le_sum fun m hm => by
        have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
        have hm₀ : (0 : ℝ) < m := zero_lt_one.trans_le hm₁
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hm₀, Complex.neg_re]
        have hmu : ((|ArithmeticFunction.moebius m| : ℤ) : ℝ) ≤ 1 := by
          exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := m))
        have hp : (m : ℝ) ^ (-s.re) ≤ 1 := by
          exact Real.rpow_le_one_of_one_le_of_nonpos hm₁ (by linarith)
        calc ((|ArithmeticFunction.moebius m| : ℤ) : ℝ) * (m : ℝ) ^ (-s.re)
            ≤ 1 * 1 := mul_le_mul hmu hp (Real.rpow_nonneg hm₀.le _) (by norm_num)
          _ = 1 := by norm_num
    _ = (X : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
        norm_num

theorem right_line_mellin_k3q (X : ℕ) (hX : 1 ≤ X) (Y : ℝ) (hY : 0 < Y)
    (ρ : ℂ) (hρ : 0 < ρ.re) :
    mellinInv 2 (fun w => riemannZeta (ρ + w) *
      (∑ m ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(ρ + w))) *
      Complex.Gamma w) (1 / Y) =
      (Real.exp (-1 / Y) : ℂ) + ∑' n : ℕ,
        if X < n then
          (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
            (ArithmeticFunction.moebius d : ℂ)) *
          (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0 := by
  classical
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X),
    (ArithmeticFunction.moebius d : ℂ)
  let g (n : ℕ) : ℂ := if X < n then b n else 0
  let f : ℕ → ℂ := LSeries.delta + g
  have hg_term (s : ℂ) (n : ℕ) :
      LSeries.term g s n = if X < n then b n * (n : ℂ) ^ (-s) else 0 := by
    by_cases hn : n = 0
    · simp [hn]
    rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
    split_ifs with hb <;> simp [g, hb]
  have hb (n : ℕ) : ‖b n‖ ≤ n := mobius_coefficient_bound_real_k3q X n
  have hg (s : ℂ) (hs : 2 < s.re) : LSeriesSummable g s := by
    apply LSeriesSummable_of_le_const_mul_rpow hs
    refine ⟨1, fun n _ => ?_⟩
    by_cases hn : X < n
    · simp only [g, if_pos hn, one_mul]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
      exact hb n
    · simp only [g, hn, if_false, norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hδ (s : ℂ) : LSeriesSummable (LSeries.delta : ℕ → ℂ) s := by
    refine summable_of_ne_finset_zero (s := {1}) ?_
    intro n hn
    rw [LSeries.term_delta]
    simp [show n ≠ 1 by simpa using hn]
  have heq (s : ℂ) (hs : 2 < s.re) :
      LSeries f s = riemannZeta s *
        (∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)) := by
    rw [LSeries_add (hδ s) (hg s hs)]
    simp only [LSeries_delta, Pi.one_apply]
    rw [mobius_convolution_k3q X hX s (by linarith)]
    exact congrArg (1 + ·) (tsum_congr (hg_term s))
  have hdelta :
      Summable (fun n : ℕ => LSeries.term (LSeries.delta : ℕ → ℂ) ρ n *
        (Real.exp (-((n : ℝ) * (1 / Y))) : ℂ)) := by
    refine summable_of_ne_finset_zero (s := {1}) ?_
    intro n hn
    rw [LSeries.term_delta]
    simp [show n ≠ 1 by simpa using hn]
  have hf : LSeriesSummable f (ρ + 2) :=
    (hδ _).add (hg _ (by norm_num [Complex.add_re]; linarith))
  have hys : 0 < 1 / Y := one_div_pos.mpr hY
  have hsmoothed : Summable (fun n : ℕ =>
      LSeries.term g ρ n * (Real.exp (-((n : ℝ) * (1 / Y))) : ℂ)) := by
    apply Summable.of_norm_bounded
      (by simpa only [pow_one, mul_comm (-(1 / Y)), mul_neg] using
        (Real.summable_pow_mul_exp_neg_nat_mul 1 hys))
    intro n
    rw [hg_term]
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _), ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
      have hpow := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hρ.le)
      exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (norm_nonneg _) hpow).trans (hb n)) (Real.exp_nonneg _)
    · simpa only [zero_mul, norm_zero] using
        mul_nonneg (Nat.cast_nonneg n) (Real.exp_nonneg _)
  calc
    _ = mellinInv 2 (fun w => LSeries f (ρ + w) * Complex.Gamma w) (1 / Y) := by
      unfold mellinInv
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      simp only [Complex.ofReal_ofNat]
      rw [heq _ (by norm_num [Complex.add_re]; linarith)]
    _ = ∑' n : ℕ, LSeries.term f ρ n * (Real.exp (-((n : ℝ) * (1 / Y))) : ℂ) :=
      jutila_mellin_right_task855 f ρ hys hf
    _ = _ := by
      simp only [f, LSeries.term_add_apply, add_mul]
      rw [hdelta.tsum_add hsmoothed,
        tsum_eq_single 1 (fun n hn => by
          rw [LSeries.term_delta]
          simp [hn])]
      congr 1
      · simp [LSeries.delta, div_eq_mul_inv]
      · apply tsum_congr
        intro n
        rw [hg_term]
        split_ifs with hn <;> simp [b, div_eq_mul_inv]


theorem mellin_rectangle_k3q (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (Y : ℝ) (hY : 0 < Y) (M : ℂ → ℂ) (hM : Differentiable ℂ M)
    (a b H : ℝ) (ha : -1 < a) (ha₀ : a < 0) (hb : (1 - ρ).re < b) (hH : |ρ.im| < H) :
    RectangleIntegral' (fun w => riemannZeta (ρ + w) * M (ρ + w) *
      (Y : ℂ) ^ w * Complex.Gamma w) ((a : ℂ) - I * H) ((b : ℂ) + I * H) =
        M 1 * (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) := by
  let p := 1 - ρ
  let z := (a : ℂ) - I * H
  let w := (b : ℂ) + I * H
  let F (v : ℂ) := riemannZeta (ρ + v) * M (ρ + v) * (Y : ℂ) ^ v * Complex.Gamma v
  have hρ₁ : ρ.re < 1 :=
    lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hρ
  have hp : 0 < p.re := by simpa [p] using sub_pos.mpr hρ₁
  have hp₀ : p ≠ 0 := fun h => by simp [h] at hp
  have hp₁ : ρ + p = 1 := by dsimp [p]; ring
  have hb₀ : 0 < b := hp.trans hb
  have hH₀ : 0 < H := (abs_nonneg _).trans_lt hH
  have hab : a ≤ b := by linarith
  have hHH : -H ≤ H := by linarith
  have hzr : z.re = a := by simp [z]
  have hwr : w.re = b := by simp [w]
  have hzi : z.im = -H := by simp [z]
  have hwi : w.im = H := by simp [w]
  have hr : z.re ≤ w.re := by rwa [hzr, hwr]
  have hi : z.im ≤ w.im := by rwa [hzi, hwi]
  have hpin : Rectangle z w ∈ 𝓝 p := by
    simp only [rectangle_mem_nhds_iff, hzr, hwr, hzi, hwi, Set.uIoo_of_le hab,
      Set.uIoo_of_le hHH, Complex.mem_reProdIm, Set.mem_Ioo]
    have hpi : p.im = -ρ.im := by simp [p]
    have him := abs_lt.mp hH
    exact ⟨⟨ha₀.trans hp, hb⟩, ⟨by linarith, by linarith⟩⟩
  have h0in : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    simp only [rectangle_mem_nhds_iff, hzr, hwr, hzi, hwi, Set.uIoo_of_le hab,
      Set.uIoo_of_le hHH, Complex.mem_reProdIm, Set.mem_Ioo, zero_re, zero_im]
    exact ⟨⟨ha₀, hb₀⟩, ⟨by linarith, hH₀⟩⟩
  have hU : IsOpen {v : ℂ | -1 < v.re} := isOpen_lt continuous_const Complex.continuous_re
  let N (v : ℂ) := riemannZeta₁ (ρ + v) * M (ρ + v) * (Y : ℂ) ^ v
  let _ : NeZero (Y : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hY.ne'⟩
  have hshift : Differentiable ℂ (fun v : ℂ => ρ + v) := by fun_prop
  have hN : Differentiable ℂ N :=
    ((differentiable_riemannZeta₁.comp hshift).mul (hM.comp hshift)).mul
      (differentiable_const_cpow_of_neZero _)
  have hζ (v : ℂ) (hv : v ≠ p) :
      riemannZeta₁ (ρ + v) = (v - p) * riemannZeta (ρ + v) := by
    have hne : ρ + v ≠ 1 := fun he => hv (by linear_combination he - hp₁)
    rw [riemannZeta_eq_inv_sub_mul hne, show ρ + v - 1 = v - p by dsimp [p]; ring]
    exact (mul_inv_cancel_left₀ (sub_ne_zero.mpr hv) _).symm
  have hN₀ : N 0 = 0 := by
    dsimp only [N]
    rw [hζ 0 (Ne.symm hp₀), add_zero, hρ]
    simp
  let G (v : ℂ) := dslope N 0 v * Complex.Gamma (v + 1)
  have hG : DifferentiableOn ℂ G {v : ℂ | -1 < v.re} := by
    apply ((Complex.differentiableOn_dslope (hU.mem_nhds (by norm_num))).2
      hN.differentiableOn).mul
    intro v hv
    have hpos : 0 < (v + 1).re := by
      change -1 < v.re at hv
      simp only [add_re, one_re]
      linarith
    exact ((Complex.hasDerivAt_Gamma_of_re_pos hpos).differentiableAt.comp v
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have hG_eq (v : ℂ) (hv : v ≠ p) (hv₀ : v ≠ 0) : G v = (v - p) * F v := by
    dsimp [G, F]
    rw [Complex.Gamma_add_one v hv₀, ← mul_assoc, mul_comm (dslope N 0 v) v]
    have h := sub_smul_dslope N (0 : ℂ) v
    simp only [sub_zero, smul_eq_mul, hN₀] at h
    rw [h]
    dsimp only [N]
    rw [hζ v hv]
    ring
  have hGp : G p = M 1 * (Y : ℂ) ^ p * Complex.Gamma p := by
    dsimp only [G]
    rw [Complex.Gamma_add_one p hp₀, ← mul_assoc, mul_comm (dslope N 0 p) p]
    have h := sub_smul_dslope N (0 : ℂ) p
    simp only [sub_zero, smul_eq_mul, hN₀] at h
    rw [h]
    simp [N, hp₁]
  have hrect : Rectangle z w ⊆ {v : ℂ | -1 < v.re} := by
    intro v hv
    have h := (Complex.mem_reProdIm.mp hv).1
    rw [Set.uIcc_of_le hr, hzr, hwr] at h
    exact ha.trans_le h.1
  let Fhat (v : ℂ) := G v / (v - p)
  have hbdr : Set.EqOn F Fhat (RectangleBorder z w) := by
    intro v hv
    have hvp : v ≠ p := fun he =>
      not_mem_rectangleBorder_of_rectangle_mem_nhds hpin (he ▸ hv)
    have hv₀ : v ≠ 0 := fun he =>
      not_mem_rectangleBorder_of_rectangle_mem_nhds h0in (he ▸ hv)
    change F v = G v / (v - p)
    rw [hG_eq v hvp hv₀, mul_comm (v - p), mul_div_cancel_right₀ _ (sub_ne_zero.mpr hvp)]
  change RectangleIntegral' F z w = _
  rw [RectangleIntegral'_congr hbdr, ← hGp]
  apply ResidueTheoremOnRectangleWithSimplePole hr hi hpin
    ((Complex.differentiableOn_dslope hpin).mpr (hG.mono hrect))
  intro v hv
  have hvp : v ≠ p := hv.2
  change G v / (v - p) - G p / (v - p) = dslope G p v
  rw [dslope_of_ne G hvp, slope_def_field, sub_div]


theorem detector_shift_k3q (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (α : ℝ) (hα : 1 / 2 ≤ α) (hα1 : α < 1) (hβ1 : α < ρ.re) (hβ2 : ρ.re < 1)
    (Y : ℝ) (hY : 0 < Y) (M : ℂ → ℂ) (hM : Differentiable ℂ M)
    (B : ℝ) (hB : 0 ≤ B) (hMbound : ∀ s : ℂ, α ≤ s.re → ‖M s‖ ≤ B) :
    let F (w : ℂ) := riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Complex.Gamma w
    VerticalIntegral' F 2 = VerticalIntegral' F (α - ρ.re) +
      M 1 * (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) := by
  intro F
  let a : ℝ := α - ρ.re
  let w (x t : ℝ) := (x : ℂ) + (t : ℂ) * I
  let z (x t : ℝ) := ρ + w x t
  have ha0 : a < 0 := by dsimp [a]; linarith
  have ha1 : -1 < a := by dsimp [a]; linarith
  have hab : a ≤ 2 := by linarith
  have hgap : 0 < 1 - α := by linarith
  have hwre (x t : ℝ) : (w x t).re = x := by simp [w]
  have hwim (x t : ℝ) : (w x t).im = t := by simp [w]
  have hzre (x t : ℝ) : (z x t).re = ρ.re + x := by simp [z, hwre]
  have hzim (x t : ℝ) : (z x t).im = ρ.im + t := by simp [z, hwim]
  obtain ⟨Cz, hCz, hz⟩ := zeta_bound_half_k3q
  obtain ⟨G, hG, hγ⟩ := LeanLab.BHP1997.Decomp560a.Gamma_bounded_on_positive_strip
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 6)
  let P : ℝ := Y ^ a + Y ^ (2 : ℝ)
  have hP0 : 0 ≤ P := by dsimp [P]; exact add_nonneg (Real.rpow_nonneg hY.le _) (Real.rpow_nonneg hY.le _)
  have hpow (x : ℝ) (hx : x ∈ Set.Icc a 2) : Y ^ x ≤ P := by
    by_cases hy : 1 ≤ Y
    · exact (Real.rpow_le_rpow_of_exponent_le hy hx.2).trans
        (le_add_of_nonneg_left (by positivity))
    · exact (Real.rpow_le_rpow_of_exponent_ge hY (le_of_not_ge hy) hx.1).trans
        (le_add_of_nonneg_right (by positivity))
  let Lz : ℝ := Cz * (1 + |ρ.im| + 1 / (1 - α))
  have hLz0 : 0 ≤ Lz := by dsimp [Lz]; positivity
  let K : ℝ := G / (1 / 4 : ℝ) ^ 4
  have hK0 : 0 ≤ K := by dsimp [K]; exact div_nonneg hG.le (by positivity)
  let C : ℝ := 2 * Lz * B * P * K
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hzr (x t : ℝ) (hx : x ∈ Set.Icc a 2) : 1 / 2 ≤ (z x t).re := by
    rw [hzre]
    have h := hx.1
    dsimp [a] at h
    linarith
  have hdist (x t : ℝ) (hx : x ∈ Set.Icc a 2) (hzd : 1 - α ≤ ‖z x t - 1‖) :
      ‖riemannZeta (z x t)‖ ≤ Lz * (1 + |t|) := by
    have hzd0 : 0 < ‖z x t - 1‖ := lt_of_lt_of_le hgap hzd
    have hne : z x t ≠ 1 := by
      intro he
      rw [he] at hzd0
      simp at hzd0
    have h1 := hz (z x t) (hzr x t hx) hne
    have hinv : ‖(z x t - 1)⁻¹‖ ≤ 1 / (1 - α) := by
      rw [norm_inv, one_div]
      rw [inv_le_inv₀ hzd0 hgap]
      exact hzd
    have hinvle : ‖z x t - 1‖⁻¹ ≤ 1 / (1 - α) := by simpa using hinv
    have himang : |(z x t).im| ≤ |ρ.im| + |t| := by
      rw [hzim]
      exact abs_add_le ρ.im t
    have hbound : ‖riemannZeta (z x t)‖ ≤
        Cz * (1 + |ρ.im| + |t| + 1 / (1 - α)) := by
      refine h1.trans ?_
      have hle : 1 + |(z x t).im| + ‖z x t - 1‖⁻¹ ≤
          1 + |ρ.im| + |t| + 1 / (1 - α) := by
        linarith [himang, hinvle]
      exact mul_le_mul_of_nonneg_left hle hCz
    have hLzdef : Lz = Cz * (1 + |ρ.im| + 1 / (1 - α)) := rfl
    calc ‖riemannZeta (z x t)‖
        ≤ Cz * (1 + |ρ.im| + |t| + 1 / (1 - α)) := hbound
      _ = Cz * ((1 + |ρ.im| + 1 / (1 - α)) + |t|) := by ring
      _ ≤ Cz * ((1 + |ρ.im| + 1 / (1 - α)) * (1 + |t|)) := by
          apply mul_le_mul_of_nonneg_left _ hCz
          have hA1 : 1 ≤ 1 + |ρ.im| + 1 / (1 - α) := by
            have h1 : 0 ≤ 1 / (1 - α) := div_nonneg zero_le_one hgap.le
            linarith [abs_nonneg ρ.im]
          have hAt : |t| ≤ (1 + |ρ.im| + 1 / (1 - α)) * |t| := by
            have := mul_le_mul_of_nonneg_right hA1 (abs_nonneg t)
            simpa using this
          linarith
      _ = Lz * (1 + |t|) := by rw [hLzdef]; ring
  have hΓdecay (x t : ℝ) (hx : x ∈ Set.Icc a 2) (ht : 1 / 4 ≤ |x| ∨ 1 ≤ |t|) :
      ‖Complex.Gamma (w x t)‖ ≤ K * (1 + t ^ 2)⁻¹ ^ 2 := by
    have h := jutila_gamma_decay_task855 (ε := 1 / 4) (G := G)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hγ
      (w x t) (by rw [hwre]; linarith [hx.1]) (by rw [hwre]; exact hx.2)
      (by rw [hwre, hwim]; exact ht)
    rw [hwim] at h
    simpa [K] using h
  have hF (x t : ℝ) (hx : x ∈ Set.Icc a 2) (hzd : 1 - α ≤ ‖z x t - 1‖)
      (ht : 1 / 4 ≤ |x| ∨ 1 ≤ |t|) : ‖F (w x t)‖ ≤ C * (1 + t ^ 2)⁻¹ := by
    have hgamma := hΓdecay x t hx ht
    change ‖riemannZeta (z x t) * M (z x t) * (Y : ℂ) ^ w x t *
      Complex.Gamma (w x t)‖ ≤ C * (1 + t ^ 2)⁻¹
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hwre]
    have hM' : ‖M (z x t)‖ ≤ B := hMbound (z x t) (by rw [hzre]; linarith [hx.1])
    have hP' := hpow x hx
    have hLz' := hdist x t hx hzd
    have hlin : 1 + |t| ≤ 2 * (1 + t ^ 2) := by
      by_cases h1 : 1 ≤ |t|
      · nlinarith [sq_abs t]
      · push Not at h1
        nlinarith [abs_nonneg t, sq_nonneg t]
    have hbase : ‖riemannZeta (z x t)‖ * ‖M (z x t)‖ * Y ^ x ≤
        (2 * Lz * (1 + t ^ 2)) * B * P := by
      have h1 : ‖riemannZeta (z x t)‖ * ‖M (z x t)‖ ≤ (2 * Lz * (1 + t ^ 2)) * B := by
        have hLa : Lz * (1 + |t|) ≤ (2 * Lz) * (1 + t ^ 2) := by
          calc Lz * (1 + |t|) ≤ Lz * (2 * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left hlin hLz0
            _ = (2 * Lz) * (1 + t ^ 2) := by ring
        calc ‖riemannZeta (z x t)‖ * ‖M (z x t)‖
            ≤ (Lz * (1 + |t|)) * B := mul_le_mul hLz' hM' (norm_nonneg _) (by positivity)
          _ ≤ ((2 * Lz) * (1 + t ^ 2)) * B := mul_le_mul_of_nonneg_right hLa hB
      exact mul_le_mul h1 hP' (by positivity) (by positivity)
    have hgamma' : ‖Complex.Gamma (w x t)‖ ≤ K * (1 + t ^ 2)⁻¹ ^ 2 := hgamma
    calc ‖riemannZeta (z x t)‖ * ‖M (z x t)‖ * Y ^ x * ‖Complex.Gamma (w x t)‖
        ≤ ((2 * Lz * (1 + t ^ 2)) * B * P) * (K * (1 + t ^ 2)⁻¹ ^ 2) :=
          mul_le_mul hbase hgamma' (norm_nonneg _) (by positivity)
      _ = (2 * Lz * B * P * K) * ((1 + t ^ 2) * (1 + t ^ 2)⁻¹ ^ 2) := by ring
      _ = C * (1 + t ^ 2)⁻¹ := by
          dsimp [C]
          have hpos : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
          field_simp [hpos]
  have hcont (x : ℝ) (hx : -1 < x) (hx₀ : x ≠ 0)
      (hzd : ∀ t : ℝ, 1 - α ≤ ‖z x t - 1‖) : Continuous (fun t : ℝ => F (w x t)) := by
    have hw : Continuous (w x) := by dsimp [w]; fun_prop
    have hz' : Continuous (z x) := by dsimp [z]; fun_prop
    let _ : NeZero (Y : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hY.ne'⟩
    have hYc : Continuous (fun v : ℂ => (Y : ℂ) ^ v) :=
      (differentiable_const_cpow_of_neZero (Y : ℂ)).continuous
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : z x t ≠ 1 := by
      intro he
      have h := hzd t
      rw [he] at h
      have hn : (0 : ℝ) ≤ ‖(1 : ℂ) - 1‖ := norm_nonneg _
      rw [sub_self, norm_zero] at h
      linarith [hgap]
    have hzcont := (analyticAt_riemannZeta hne).continuousAt.comp hz'.continuousAt
    have hΓcont : DifferentiableAt ℂ Complex.Gamma (w x t) := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have hre := congrArg Complex.re hn
      rw [hwre, Complex.neg_re, Complex.natCast_re] at hre
      rcases n with _ | n
      · exact hx₀ (by simpa using hre)
      · have hn₁ : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        linarith
    exact ((hzcont.mul (hM.continuous.continuousAt.comp hz'.continuousAt)).mul
      (hYc.continuousAt.comp hw.continuousAt)).mul (hΓcont.continuousAt.comp hw.continuousAt)
  have hLeftDist (t : ℝ) : 1 - α ≤ ‖z a t - 1‖ := by
    have h := Complex.abs_re_le_norm (z a t - 1)
    rw [sub_re, one_re, hzre] at h
    have he : ρ.re + a - 1 = -(1 - α) := by dsimp [a]; ring
    rw [he, abs_neg, abs_of_pos hgap] at h
    exact h
  have hRightDist (t : ℝ) : 1 - α ≤ ‖z 2 t - 1‖ := by
    have h := Complex.abs_re_le_norm (z 2 t - 1)
    rw [sub_re, one_re, hzre] at h
    have hpos : 0 ≤ ρ.re + 2 - 1 := by linarith
    rw [abs_of_nonneg hpos] at h
    linarith
  have hLeftCont := hcont a ha1 (by linarith) hLeftDist
  have hRightCont := hcont 2 (by norm_num) (by norm_num) hRightDist
  have hLeft : Integrable (fun t : ℝ => F (w a t)) := by
    apply LeanLab.BHP1997.SplitDecomp488a830.leaf_vertical_integrable_of_decay
      hLeftCont (B := C) hC0 (H := 1) (by norm_num)
    intro t ht
    exact hF a t ⟨le_rfl, hab⟩ (hLeftDist t) (Or.inr ht)
  have hRight : Integrable (fun t : ℝ => F (w 2 t)) := by
    apply LeanLab.BHP1997.SplitDecomp488a830.leaf_vertical_integrable_of_decay
      hRightCont (B := C) hC0 (H := 1) (by norm_num)
    intro t ht
    exact hF 2 t ⟨hab, le_rfl⟩ (hRightDist t) (Or.inr ht)
  have hHoriz (sign : ℝ) (hsign : |sign| = 1) :
      Filter.Tendsto (fun H : ℝ => HIntegral F a 2 (sign * H)) Filter.atTop (𝓝 0) := by
    apply LeanLab.BHP1997.SplitDecomp488a830.leaf_horizontal_decay hab (B := C)
    filter_upwards [Filter.eventually_ge_atTop (1 + |ρ.im|)] with H hH x hx
    have hHp : 0 ≤ H := by linarith [abs_nonneg ρ.im]
    have hH1 : 1 ≤ H := by linarith [abs_nonneg ρ.im]
    have ht : |sign * H| = H := by
      rw [abs_mul, hsign, abs_of_nonneg hHp, one_mul]
    have hzd : 1 - α ≤ ‖z x (sign * H) - 1‖ := by
      have him : (z x (sign * H) - 1).im = ρ.im + sign * H := by simp [z, w]
      have hle := Complex.abs_im_le_norm (z x (sign * H) - 1)
      rw [him] at hle
      have hlow : H - |ρ.im| ≤ |ρ.im + sign * H| := by
        have h1 : |sign * H| = |(ρ.im + sign * H) + (-ρ.im)| := by ring_nf
        have h2 : |sign * H| ≤ |ρ.im + sign * H| + |-ρ.im| :=
          h1 ▸ abs_add_le (ρ.im + sign * H) (-ρ.im)
        rw [abs_neg, ht] at h2
        linarith
      linarith
    have hbound := hF x (sign * H) hx hzd (Or.inr (by rw [ht]; linarith))
    have hsign2 : sign ^ 2 = 1 := by
      rw [← sq_abs sign, hsign]
      norm_num
    have hsq : (sign * H) ^ 2 = H ^ 2 := by
      rw [mul_pow, hsign2, one_mul]
    have hw_eq : w x (sign * H) = (x : ℂ) + (sign : ℂ) * (H : ℂ) * I := by
      dsimp [w]; push_cast; ring
    simpa [hw_eq, hsq] using hbound
  let R := M 1 * (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)
  have hrect : ∀ᶠ H : ℝ in Filter.atTop,
      RectangleIntegral F ((a : ℂ) - I * H) ((2 : ℂ) + I * H) =
        (2 * Real.pi * I) * R := by
    filter_upwards [Filter.eventually_ge_atTop (1 + |ρ.im|)] with H hH
    have hm := mellin_rectangle_k3q ρ hρ Y hY M hM a 2 H ha1 ha0
      (by simp; linarith) (by linarith)
    change (1 / (2 * (Real.pi : ℂ) * I)) *
      RectangleIntegral F ((a : ℂ) - I * H) ((2 : ℂ) + I * H) = R at hm
    have hn : 2 * (Real.pi : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        I_ne_zero
    rw [one_div] at hm
    exact (inv_mul_eq_iff_eq_mul₀ hn).mp hm
  have hd := LeanLab.BHP1997.SplitDecomp488a830.leaf_vertical_difference_of_rectangles
    hLeft hRight
    (by simpa only [neg_one_mul] using hHoriz (-1) (by norm_num))
    (by simpa only [one_mul] using hHoriz 1 (by norm_num)) hrect
  have hsub : VerticalIntegral' F 2 - VerticalIntegral' F a = R := by
    change (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F 2 -
      (1 / (2 * (Real.pi : ℂ) * I)) * VerticalIntegral F a = R
    rw [← mul_sub, hd, ← mul_assoc, one_div_mul_cancel, one_mul]
    exact mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp hsub


theorem mobius_polynomial_differentiable_k3q (X : ℕ) :
    Differentiable ℂ (fun s : ℂ => ∑ m ∈ Finset.Icc 1 X,
      (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)) := by
  apply Differentiable.fun_sum
  intro m hm
  obtain ⟨hm1, -⟩ := Finset.mem_Icc.mp hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  exact (differentiable_const (ArithmeticFunction.moebius m : ℂ)).mul
    (differentiable_neg.const_cpow (Or.inl hm0))

theorem detector_identity_k3q (X : ℕ) (hX : 1 ≤ X) (Y : ℝ) (hY : 0 < Y)
    (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (α : ℝ) (hα : 1 / 2 ≤ α) (hα1 : α < 1) (hβ1 : α < ρ.re) (hβ2 : ρ.re < 1) :
    let M (s : ℂ) := ∑ m ∈ Finset.Icc 1 X,
      (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)
    (Real.exp (-1 / Y) : ℂ) + (∑' n : ℕ, if X < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) =
      VerticalIntegral' (fun w => riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w *
        Complex.Gamma w) (α - ρ.re) +
      M 1 * (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) := by
  intro M
  have hρ0 : 0 < ρ.re := by linarith
  have hMdiff : Differentiable ℂ M := mobius_polynomial_differentiable_k3q X
  have hMbound : ∀ s : ℂ, α ≤ s.re → ‖M s‖ ≤ (X : ℝ) := by
    intro s hs
    have hs0 : 0 ≤ s.re := le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (le_trans hα hs)
    exact mobius_polynomial_bound_k3q X s hs0
  have hshift := detector_shift_k3q ρ hρ α hα hα1 hβ1 hβ2 Y hY M hMdiff (X : ℝ)
    (Nat.cast_nonneg X) hMbound
  have hright := right_line_mellin_k3q X hX Y hY ρ hρ0
  have hV : VerticalIntegral' (fun w => riemannZeta (ρ + w) * M (ρ + w) *
        (Y : ℂ) ^ w * Complex.Gamma w) 2 =
      mellinInv 2 (fun w => riemannZeta (ρ + w) * M (ρ + w) * Complex.Gamma w) (1 / Y) := by
    unfold VerticalIntegral' VerticalIntegral mellinInv
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [← mul_assoc]
    have hnorm : (1 / (2 * (Real.pi : ℂ) * I)) * I = 1 / (2 * (Real.pi : ℂ)) := by
      have hn : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hn, I_ne_zero]
    rw [hnorm]
    congr 1
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    let w : ℂ := 2 + (t : ℂ) * I
    change riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w * Complex.Gamma w =
      ((1 / (Y : ℂ)) ^ (-w)) * (riemannZeta (ρ + w) * M (ρ + w) * Complex.Gamma w)
    rw [one_div, Complex.inv_cpow_ofReal_nonneg hY.le, Complex.cpow_neg, inv_inv]
    ring
  have hright' : mellinInv 2 (fun w => riemannZeta (ρ + w) * M (ρ + w) *
        Complex.Gamma w) (1 / Y) =
      (Real.exp (-1 / Y) : ℂ) + (∑' n : ℕ, if X < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) := by
    simpa [M] using hright
  calc (Real.exp (-1 / Y) : ℂ) + (∑' n : ℕ, if X < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0)
      = mellinInv 2 (fun w => riemannZeta (ρ + w) * M (ρ + w) * Complex.Gamma w) (1 / Y) :=
        hright'.symm
    _ = VerticalIntegral' (fun w => riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w *
        Complex.Gamma w) 2 := hV.symm
    _ = VerticalIntegral' (fun w => riemannZeta (ρ + w) * M (ρ + w) * (Y : ℂ) ^ w *
        Complex.Gamma w) (α - ρ.re) +
        M 1 * (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) := hshift

theorem detector_residue_small_k3q :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : ℕ) (Y : ℝ) (ρ : ℂ) (N : ℝ),
      1 ≤ Y → 1 ≤ N → (X : ℝ) ≤ Y → Y ≤ Real.exp N →
      3 / 4 ≤ ρ.re → ρ.re < 1 → K * N ≤ |ρ.im| →
      ‖(∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))) *
          (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)‖ ≤ 1 / 6 := by
  obtain ⟨Cγ, hCγ0, hCγ⟩ := gamma_exp_decay_strip_k3q
  let K : ℝ := (2 * (2 + Real.log (12 * (Cγ + 1)))) / (Real.pi - 1) + 1
  have hpi1 : 0 < Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hK1 : 1 ≤ K := by
    have hlog0 : 0 ≤ Real.log (12 * (Cγ + 1)) := Real.log_nonneg (by nlinarith [hCγ0])
    have hnum : 0 ≤ 2 * (2 + Real.log (12 * (Cγ + 1))) := by linarith
    have hfrac : 0 ≤ (2 * (2 + Real.log (12 * (Cγ + 1)))) / (Real.pi - 1) :=
      div_nonneg hnum hpi1.le
    dsimp [K]; linarith
  refine ⟨K, hK1, ?_⟩
  intro X Y ρ N hY1 hN1 hXY hYN hβ0 hβ1 hγ
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hM1 : ‖∑ m ∈ Finset.Icc 1 X,
      (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))‖ ≤ X := by
    have h := mobius_polynomial_bound_k3q X (1 : ℂ) (by norm_num)
    simpa using h
  have hYp : ‖(Y : ℂ) ^ (1 - ρ)‖ ≤ Y := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0]
    have hre : (1 - ρ).re = 1 - ρ.re := by simp
    rw [hre]
    exact Real.rpow_le_self_of_one_le hY1 (by linarith)
  have hγ1 : 1 ≤ |ρ.im| := by
    have hN0 : (0 : ℝ) ≤ N := by linarith
    nlinarith [hK1, hN1, hγ, mul_nonneg (sub_nonneg.mpr hK1) hN0]
  have hGam := hCγ (1 - ρ) (by simp; linarith) (by simp; linarith)
    (by simpa using hγ1)
  have him1 : (1 - ρ).im = -ρ.im := by simp
  have hγabs : |(1 - ρ).im| = |ρ.im| := by rw [him1, abs_neg]
  rw [hγabs] at hGam
  have hlin : 1 + |ρ.im| ≤ 2 * Real.exp (|ρ.im| / 2) := by
    have h := Real.add_one_le_exp (|ρ.im| / 2)
    have h1 := abs_nonneg ρ.im
    nlinarith
  have hexp_combine : Real.exp (-(Real.pi * |ρ.im| / 2)) *
        Real.exp (|ρ.im| / 2) = Real.exp (-((Real.pi - 1) * |ρ.im| / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hGam2 : ‖Complex.Gamma (1 - ρ)‖ ≤
      2 * Cγ * Real.exp (-((Real.pi - 1) * |ρ.im| / 2)) := by
    have h := hGam
    -- h : ‖Γ‖ ≤ Cγ * (1+|γ|) * exp(-π|γ|/2)
    have h1 : Cγ * (1 + |ρ.im|) * Real.exp (-(Real.pi * |ρ.im| / 2)) ≤
        Cγ * (2 * Real.exp (|ρ.im| / 2)) * Real.exp (-(Real.pi * |ρ.im| / 2)) := by
      gcongr
    have h2 : Cγ * (2 * Real.exp (|ρ.im| / 2)) * Real.exp (-(Real.pi * |ρ.im| / 2)) =
        2 * Cγ * (Real.exp (-(Real.pi * |ρ.im| / 2)) * Real.exp (|ρ.im| / 2)) := by
      ring
    rw [h2, hexp_combine] at h1
    exact h.trans h1
  have hXexp : ((X : ℕ) : ℝ) ≤ Real.exp N := hXY.trans hYN
  have hprod : ‖(∑ m ∈ Finset.Icc 1 X,
        (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))) *
        (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)‖ ≤
      X * Y * (2 * Cγ * Real.exp (-((Real.pi - 1) * |ρ.im| / 2))) := by
    rw [norm_mul, norm_mul]
    gcongr
  have hXYexp : (X : ℝ) * Y ≤ Real.exp N * Real.exp N :=
    mul_le_mul hXexp hYN (by positivity) (by positivity)
  have hstep : X * Y * (2 * Cγ * Real.exp (-((Real.pi - 1) * |ρ.im| / 2))) ≤
      2 * Cγ * Real.exp (2 * N - ((Real.pi - 1) * |ρ.im| / 2)) := by
    have h1 := mul_le_mul_of_nonneg_right hXYexp
      (show 0 ≤ 2 * Cγ * Real.exp (-((Real.pi - 1) * |ρ.im| / 2)) by positivity)
    have he : Real.exp N * Real.exp N = Real.exp (2 * N) := by
      rw [← Real.exp_add]; ring_nf
    have he2 : Real.exp (2 * N) * Real.exp (-((Real.pi - 1) * |ρ.im| / 2)) =
        Real.exp (2 * N - ((Real.pi - 1) * |ρ.im| / 2)) := by
      rw [← Real.exp_add]; congr 1
    calc X * Y * (2 * Cγ * Real.exp (-((Real.pi - 1) * |ρ.im| / 2)))
        ≤ (Real.exp N * Real.exp N) * (2 * Cγ * Real.exp (-((Real.pi - 1) * |ρ.im| / 2))) := h1
      _ = 2 * Cγ * (Real.exp N * Real.exp N *
            Real.exp (-((Real.pi - 1) * |ρ.im| / 2))) := by ring
      _ = 2 * Cγ * Real.exp (2 * N - ((Real.pi - 1) * |ρ.im| / 2)) := by
          rw [he, he2]
  have hlogpos : 0 ≤ Real.log (12 * (Cγ + 1)) :=
    Real.log_nonneg (by nlinarith)
  have hKN2 : (2 + Real.log (12 * (Cγ + 1))) * N ≤
      (Real.pi - 1) / 2 * |ρ.im| := by
    have hKexpr : (Real.pi - 1) / 2 * K =
        (2 + Real.log (12 * (Cγ + 1))) + (Real.pi - 1) / 2 := by
      dsimp [K]
      field_simp [hpi1.ne']
    have hNpos : (0 : ℝ) ≤ N := by linarith
    calc (2 + Real.log (12 * (Cγ + 1))) * N
        ≤ ((2 + Real.log (12 * (Cγ + 1))) + (Real.pi - 1) / 2) * N := by
          apply mul_le_mul_of_nonneg_right _ hNpos
          linarith [hpi1]
      _ = ((Real.pi - 1) / 2 * K) * N := by rw [hKexpr]
      _ = (Real.pi - 1) / 2 * (K * N) := by ring
      _ ≤ (Real.pi - 1) / 2 * |ρ.im| :=
          mul_le_mul_of_nonneg_left hγ (by positivity)
  have hexple : 2 * N - ((Real.pi - 1) * |ρ.im| / 2) ≤ -Real.log (12 * (Cγ + 1)) := by
    have hlogN : Real.log (12 * (Cγ + 1)) ≤ Real.log (12 * (Cγ + 1)) * N := by
      have := mul_le_mul_of_nonneg_left hN1 hlogpos
      simpa using this
    linarith
  have hexp_bound : Real.exp (2 * N - ((Real.pi - 1) * |ρ.im| / 2)) ≤
      1 / (12 * (Cγ + 1)) := by
    have h1 : Real.exp (2 * N - ((Real.pi - 1) * |ρ.im| / 2)) ≤
        Real.exp (-Real.log (12 * (Cγ + 1))) := Real.exp_le_exp.mpr hexple
    have hpos : 0 < 12 * (Cγ + 1) := by nlinarith
    have h2 : Real.exp (-Real.log (12 * (Cγ + 1))) = 1 / (12 * (Cγ + 1)) := by
      rw [Real.exp_neg, Real.exp_log hpos, one_div]
    linarith
  have hfinal : 2 * Cγ * Real.exp (2 * N - ((Real.pi - 1) * |ρ.im| / 2)) ≤ 1 / 6 := by
    have h1 := mul_le_mul_of_nonneg_left hexp_bound (show 0 ≤ 2 * Cγ by positivity)
    have hpos : 0 < 12 * (Cγ + 1) := by nlinarith
    have h2 : 2 * Cγ * (1 / (12 * (Cγ + 1))) ≤ 1 / 6 := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 6)).mpr
      nlinarith
    linarith
  exact hprod.trans (hstep.trans hfinal)

theorem detector_series_tail_small_k3q :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : ℕ) (Y : ℝ) (ρ : ℂ),
      3 / 4 ≤ ρ.re → ρ.re < 1 → K ≤ Y →
      ‖∑' n : ℕ, if Y ^ 2 < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0‖ ≤ 1 / 6 := by
  refine ⟨1000, by norm_num, ?_⟩
  intro X Y ρ hβ0 hβ1 hY
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have hYsq0 : 0 ≤ Y ^ 2 := by positivity
  let N : ℕ := ⌊Y ^ 2⌋₊
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X),
    (ArithmeticFunction.moebius d : ℂ)
  let f (n : ℕ) : ℂ := if Y ^ 2 < n then
    b n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hiff (n : ℕ) : Y ^ 2 < (n : ℝ) ↔ N < n := by
    dsimp [N]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have h2 : (n : ℝ) ≤ Y ^ 2 := (Nat.le_floor_iff hYsq0).mp hle
      linarith
    · intro h
      by_contra hle
      push Not at hle
      have h2 : (n : ℝ) ≤ Y ^ 2 := hle
      have h3 : n ≤ ⌊Y ^ 2⌋₊ := (Nat.le_floor_iff hYsq0).mpr h2
      omega
  have hf_eq (n : ℕ) : f n = if N < n then
      b n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ) else 0 := by
    dsimp [f]
    simp only [hiff n]
  let q : ℝ := Real.exp (-(3 / (4 * Y)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hpos : (0 : ℝ) < 3 / (4 * Y) := by positivity
    linarith)
  let g (n : ℕ) : ℝ := if N < n then 4 * Y * q ^ n else 0
  have hg_nonneg (n : ℕ) : 0 ≤ g n := by dsimp [g]; split_ifs <;> positivity
  have hf_bound (n : ℕ) : ‖f n‖ ≤ g n := by
    rw [hf_eq n]
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by
        have : (1 : ℕ) ≤ n := by
          have hN0 : 0 ≤ N := Nat.zero_le N
          omega
        exact_mod_cast this
      have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
      have hb : ‖b n‖ ≤ n := mobius_coefficient_bound_real_k3q X n
      have hpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [hβ0])
      have hexp_le : ‖(Real.exp (-(n : ℝ) / Y) : ℂ)‖ = Real.exp (-(n : ℝ) / Y) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hn_le : n ≤ 4 * Y * Real.exp ((n : ℝ) / (4 * Y)) := by
        have h := Real.add_one_le_exp ((n : ℝ) / (4 * Y))
        have hpos : (0 : ℝ) < 4 * Y := by positivity
        have h2 : 1 + (n : ℝ) / (4 * Y) ≤ Real.exp ((n : ℝ) / (4 * Y)) := by linarith [h]
        have h3 : (n : ℝ) / (4 * Y) ≤ Real.exp ((n : ℝ) / (4 * Y)) := by linarith
        have := mul_le_mul_of_nonneg_left h3 hpos.le
        have e : 4 * Y * ((n : ℝ) / (4 * Y)) = n := by field_simp
        linarith
      have hn_exp : (n : ℝ) * Real.exp (-(n : ℝ) / Y) ≤ 4 * Y * q ^ n := by
        have h1 := mul_le_mul_of_nonneg_right hn_le (Real.exp_pos (-(n : ℝ) / Y)).le
        have hcomb : Real.exp ((n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / Y) =
            q ^ n := by
          rw [← Real.exp_add]
          dsimp [q]
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
          ring
        calc (n : ℝ) * Real.exp (-(n : ℝ) / Y)
            ≤ (4 * Y * Real.exp ((n : ℝ) / (4 * Y))) * Real.exp (-(n : ℝ) / Y) := h1
          _ = 4 * Y * (Real.exp ((n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / Y)) := by ring
          _ = 4 * Y * q ^ n := by rw [hcomb]
      calc ‖b n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖
          = ‖b n‖ * ‖(n : ℂ) ^ (-ρ)‖ * ‖(Real.exp (-(n : ℝ) / Y) : ℂ)‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ (n : ℝ) * 1 * Real.exp (-(n : ℝ) / Y) := by
              rw [hexp_le]
              gcongr
        _ = (n : ℝ) * Real.exp (-(n : ℝ) / Y) := by ring
        _ ≤ g n := by dsimp [g]; rw [if_pos hn]; exact hn_exp
    · simp only [g, hn, if_false, norm_zero, le_refl]
  have hsum_geom : Summable (fun n : ℕ => (4 * Y) * q ^ n) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left (4 * Y)
  have hg_summ : Summable g := by
    apply Summable.of_norm_bounded hsum_geom
    intro n
    rw [Real.norm_of_nonneg (hg_nonneg n)]
    dsimp [g]
    split_ifs with hn
    · exact le_rfl
    · positivity
  have hf_summ_norm : Summable (fun n : ℕ => ‖f n‖) := by
    exact hg_summ.of_nonneg_of_le (fun _ => norm_nonneg _) hf_bound
  have htsum_le : ∑' n : ℕ, ‖f n‖ ≤ ∑' n : ℕ, g n :=
    hf_summ_norm.tsum_le_tsum hf_bound hg_summ
  -- compute ∑' g
  have hg_eq_tail : ∑' n : ℕ, g n =
      ∑' i : ℕ, (4 * Y) * q ^ (i + (N + 1)) := by
    let h : ℕ → ℝ := fun n => if N < n then (4 * Y) * q ^ n else 0
    have hgfun : g = h := rfl
    have hhsum : Summable h := by simpa [h, g] using hg_summ
    have hform := hhsum.sum_add_tsum_nat_add (N + 1)
    have hzero : ∑ i ∈ Finset.range (N + 1), h i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hiN : i ≤ N := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      dsimp [h]
      rw [if_neg (not_lt.mpr hiN)]
    have htailterm (i : ℕ) : h (i + (N + 1)) = (4 * Y) * q ^ (i + (N + 1)) := by
      dsimp [h]
      rw [if_pos (by omega)]
    have h1 : ∑ i ∈ Finset.range (N + 1), h i + ∑' i : ℕ, h (i + (N + 1)) = ∑' n, h n := hform
    rw [hzero, zero_add] at h1
    calc ∑' n, g n = ∑' n, h n := by rw [hgfun]
      _ = ∑' i : ℕ, h (i + (N + 1)) := h1.symm
      _ = ∑' i : ℕ, (4 * Y) * q ^ (i + (N + 1)) := tsum_congr htailterm
  have hgeom_shift : ∑' i : ℕ, (4 * Y) * q ^ (i + (N + 1)) =
      (4 * Y) * q ^ (N + 1) / (1 - q) := by
    have hsum_q : Summable (fun i : ℕ => q ^ i) :=
      summable_geometric_of_lt_one hq0.le hq1
    have hterm (i : ℕ) : (4 * Y) * q ^ (i + (N + 1)) =
        (4 * Y * q ^ (N + 1)) * q ^ i := by
      rw [pow_add]
      ring
    rw [tsum_congr hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    field_simp [sub_ne_zero.mpr hq1.ne']
  have hden_lower : (3 / (8 * Y)) ≤ 1 - q := by
    dsimp [q]
    let u : ℝ := 3 / (4 * Y)
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 := by
      dsimp [u]
      rw [div_le_one (by positivity)]
      linarith
    have hconv : Real.exp (-u) ≤ 1 - (1 - Real.exp (-1)) * u := by
      have h := convexOn_exp.2 (x := (0 : ℝ)) (y := (-1 : ℝ))
        (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
        (show (0 : ℝ) ≤ 1 - u by linarith) hu0 (by ring)
      have hL : (1 - u) • (0 : ℝ) + u • (-1 : ℝ) = -u := by
        simp
      have hR : (1 - u) • Real.exp 0 + u • Real.exp (-1 : ℝ) =
          1 - (1 - Real.exp (-1)) * u := by
        simp; ring
      rw [hL, hR] at h
      exact h
    have hhalf : Real.exp (-1) ≤ 1 / 2 := Real.exp_neg_one_lt_half.le
    have hstep : Real.exp (-u) ≤ 1 - u / 2 := by
      have hcoef : u / 2 ≤ (1 - Real.exp (-1)) * u := by
        have := mul_le_mul_of_nonneg_right hhalf hu0
        nlinarith
      linarith
    have heq : -u = -(3 / (4 * Y)) := rfl
    have hstep' : Real.exp (-(3 / (4 * Y))) ≤ 1 - 3 / (8 * Y) := by
      have h := hstep
      dsimp [u] at h
      have he : 3 / (4 * Y) / 2 = 3 / (8 * Y) := by
        field_simp [hY0.ne']
        ring
      linarith
    linarith
  have hden_pos : 0 < 1 - q := lt_of_lt_of_le (by positivity) hden_lower
  have hinv_le : (1 - q)⁻¹ ≤ 8 * Y / 3 := by
    rw [inv_le_iff_one_le_mul₀ hden_pos]
    have h := mul_le_mul_of_nonneg_right hden_lower
      (show 0 ≤ 8 * Y / 3 by positivity)
    have e : 3 / (8 * Y) * (8 * Y / 3) = 1 := by field_simp
    linarith
  have hN1 : Y ^ 2 ≤ (N : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (Y ^ 2)
    dsimp [N]
    exact h.le
  have hqpow : q ^ (N + 1) ≤ Real.exp (-(3 * Y / 4)) := by
    have hqe : q ^ (N + 1) = Real.exp (-(3 / (4 * Y)) * (((N + 1 : ℕ) : ℝ))) := by
      dsimp [q]
      rw [← Real.exp_nat_mul]
      congr 1; ring
    rw [hqe]
    apply Real.exp_le_exp.mpr
    have hcast : (((N + 1 : ℕ) : ℝ)) = (N : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hpos : 0 < 3 / (4 * Y) := by positivity
    have hmul : 3 / (4 * Y) * ((N : ℝ) + 1) ≥ 3 / (4 * Y) * Y ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hpos.le
      linarith
    have heq : 3 / (4 * Y) * Y ^ 2 = 3 * Y / 4 := by
      field_simp [hY0.ne']
    linarith
  have htsum_bound : ∑' n : ℕ, g n ≤
      (32 / 3) * Y ^ 2 * Real.exp (-(3 * Y / 4)) := by
    rw [hg_eq_tail, hgeom_shift]
    have hnum : 4 * Y * q ^ (N + 1) ≤ 4 * Y * Real.exp (-(3 * Y / 4)) :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    calc (4 * Y * q ^ (N + 1)) / (1 - q)
        = (4 * Y * q ^ (N + 1)) * (1 - q)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ (4 * Y * Real.exp (-(3 * Y / 4))) * (8 * Y / 3) := by
          apply mul_le_mul hnum hinv_le (inv_nonneg.mpr hden_pos.le) (by positivity)
      _ = (32 / 3) * Y ^ 2 * Real.exp (-(3 * Y / 4)) := by
          field_simp [hY0.ne']
          ring
  have hexp_gt : 9 * Y ^ 3 / 128 ≤ Real.exp (3 * Y / 4) := by
    have h := Real.pow_div_factorial_le_exp (3 * Y / 4) (by positivity) 3
    norm_num [Nat.factorial] at h
    have heq : (3 * Y / 4) ^ 3 / 6 = 9 * Y ^ 3 / 128 := by ring
    rw [heq] at h
    exact h
  have hexp_bound : Real.exp (-(3 * Y / 4)) ≤ 128 / (9 * Y ^ 3) := by
    rw [Real.exp_neg]
    have hpos : 0 < 9 * Y ^ 3 / 128 := by positivity
    have h := inv_anti₀ hpos hexp_gt
    have heq : (9 * Y ^ 3 / 128)⁻¹ = 128 / (9 * Y ^ 3) := by
      field_simp [hY0.ne']
    simpa [heq] using h
  have hfinal : (32 / 3) * Y ^ 2 * Real.exp (-(3 * Y / 4)) ≤ 1 / 6 := by
    have h1 := mul_le_mul_of_nonneg_left hexp_bound
      (show 0 ≤ (32 / 3 : ℝ) * Y ^ 2 by positivity)
    have h2 : (32 / 3 : ℝ) * Y ^ 2 * (128 / (9 * Y ^ 3)) = 4096 / (27 * Y) := by
      field_simp [hY0.ne']
      ring
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hY]
  have hnorm_bound : ‖∑' n : ℕ, f n‖ ≤ ∑' n : ℕ, ‖f n‖ :=
    norm_tsum_le_tsum_norm hf_summ_norm
  have hgoal : ‖∑' n : ℕ, f n‖ ≤ 1 / 6 :=
    hnorm_bound.trans (htsum_le.trans (htsum_bound.trans hfinal))
  simpa [f] using hgoal


theorem exists_separated_cover_k3q (S : Finset ℂ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ R : Finset ℂ, R ⊆ S ∧
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y → δ ≤ |x.im - y.im|) ∧
      (∀ ρ ∈ S, ∃ r ∈ R, |ρ.im - r.im| ≤ δ) := by
  classical
  let P := S.powerset.filter (fun T =>
    ∀ x ∈ T, ∀ y ∈ T, x ≠ y → δ ≤ |x.im - y.im|)
  have hPne : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨R, hRP, hmax⟩ := Finset.exists_max_image P (fun T => T.card) hPne
  rw [Finset.mem_filter] at hRP
  obtain ⟨hRsub, hRsep⟩ := hRP
  have hRsubS : R ⊆ S := Finset.mem_powerset.mp hRsub
  refine ⟨R, hRsubS, hRsep, ?_⟩
  intro ρ hρ
  by_contra hcon
  push Not at hcon
  have hins : ρ ∉ R := fun h => by
    have hlt := hcon ρ h
    rw [sub_self, abs_zero] at hlt
    linarith
  let R' := insert ρ R
  have hR'sub : R' ∈ S.powerset := by
    rw [Finset.mem_powerset]
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact hρ
    · exact hRsubS hx
  have hR'sep : ∀ x ∈ R', ∀ y ∈ R', x ≠ y → δ ≤ |x.im - y.im| := by
    intro x hx y hy hxy
    rw [Finset.mem_insert] at hx hy
    rcases hx with hxρ | hxR
    · subst x
      rcases hy with hyρ | hyR
      · subst y; exact (hxy rfl).elim
      · exact (hcon y hyR).le
    · rcases hy with hyρ | hyR
      · subst y
        have hlt := hcon x hxR
        simpa [abs_sub_comm] using hlt.le
      · exact hRsep x hxR y hyR hxy
  have hR'mem : R' ∈ P := by
    rw [Finset.mem_filter]
    exact ⟨hR'sub, hR'sep⟩
  have hcard : R.card < R'.card := by
    rw [Finset.card_insert_of_notMem hins]
    omega
  have hle := hmax R' hR'mem
  omega

lemma verticalIntegral'_eq_real_smul_integral_k3q (f : ℂ → ℂ) (σ : ℝ) :
    VerticalIntegral' f σ =
      (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, f ((σ : ℂ) + (t : ℂ) * I) := by
  unfold VerticalIntegral' VerticalIntegral
  rw [smul_smul]
  have hc : (1 / (2 * (Real.pi : ℂ) * I)) * I = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hR : ((1 / (2 * Real.pi) : ℝ) : ℂ) = 1 / (2 * (Real.pi : ℂ)) := by
      push_cast
      rfl
    rw [hR]
    field_simp [hpi, Complex.I_ne_zero]
  rw [hc]
  simp only [smul_eq_mul]
  rw [Complex.real_smul]

lemma exp_tail_integral_le_k3q (c Z : ℝ) (hc : 0 < c) :
    ∫ t in Set.Ioi Z, Real.exp (-c * t) ≤ Real.exp (-c * Z) / c := by
  let f : ℝ → ℝ := fun t => -Real.exp (-c * t) / c
  have hcne : c ≠ 0 := hc.ne'
  have hderiv : ∀ t ∈ Set.Ioi Z, HasDerivAt f (Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun y : ℝ => -c * y) (-c) t := by
      simpa using (hasDerivAt_id t).const_mul (-c)
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-c * y))
        (Real.exp (-c * t) * (-c)) t := (Real.hasDerivAt_exp (-c * t)).comp t h1
    have h3 : HasDerivAt (fun y : ℝ => -Real.exp (-c * y) / c)
        (-(Real.exp (-c * t) * (-c)) / c) t := h2.neg.div_const c
    convert h3 using 1
    field_simp [hcne]
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-c * t)) (Set.Ioi Z) :=
    exp_neg_integrableOn_Ioi Z hc
  have hlim : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ => c * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
    have he : Filter.Tendsto (fun t : ℝ => Real.exp (-c * t)) Filter.atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa [Function.comp_def, mul_comm] using h
    have := he.neg.div_const c
    simpa [f] using this
  have hcont : ContinuousWithinAt f (Set.Ici Z) Z := by
    have hc' : Continuous f := by
      have h1 : Continuous (fun t : ℝ => Real.exp (-c * t)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact h1.neg.div_const c
    exact hc'.continuousAt.continuousWithinAt
  have heq := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint hlim
  have hfZ : f Z = -Real.exp (-c * Z) / c := rfl
  rw [heq, hfZ]
  apply le_of_eq
  ring

theorem gamma_integral_interval_bound_k3q :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a Z L : ℝ), -(1 / 2 : ℝ) ≤ a → a < 0 →
      1 ≤ L → 1 / L ≤ -a → 0 ≤ Z →
      ∫ t in Set.Icc (-Z) Z, ‖Complex.Gamma (a + (t : ℂ) * I)‖ ≤ C * L := by
  obtain ⟨G, hG, hGpos⟩ := LeanLab.BHP1997.Decomp560a.Gamma_bounded_on_positive_strip
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (3 : ℝ) ≤ 6)
  let G0 : ℝ := Real.Gamma (1 / 2) + Real.Gamma (5 / 2)
  have hG0pos : 0 ≤ G0 := by dsimp [G0]; positivity
  let K : ℝ := G / (1 / 4 : ℝ) ^ 4
  have hKpos : 0 ≤ K := by dsimp [K]; positivity
  let C : ℝ := 2 * G0 + 2 * K * Real.pi + 1
  have hCpos : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro a Z L ha1 ha2 hL1 haL hZ
  let g : ℝ → ℝ := fun t => ‖Complex.Gamma (a + (t : ℂ) * I)‖
  have hLpos : 0 < L := by linarith
  have hg_cont : Continuous g := by
    apply Continuous.norm
    have harg : Continuous (fun t : ℝ => a + (t : ℂ) * I) := by fun_prop
    apply continuous_iff_continuousAt.mpr
    intro t
    have hne : a + (t : ℂ) * I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      norm_num at hre
      linarith
    have hGdiff : DifferentiableAt ℂ Complex.Gamma (a + (t : ℂ) * I) := by
      apply Complex.differentiableAt_Gamma
      intro n hn
      have hre := congrArg Complex.re hn
      simp at hre
      rcases n with _ | n
      · norm_num at hre; linarith
      · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        linarith
    exact hGdiff.continuousAt.comp (f := fun t : ℝ => a + (t : ℂ) * I) (x := t) harg.continuousAt
  have hsmall : ∀ t : ℝ, |t| ≤ 1 → g t ≤ G0 * L := by
    intro t ht
    have ht1 : t ^ 2 ≤ 1 := by
      rw [← sq_abs t]
      simpa using pow_le_pow_left₀ (abs_nonneg t) ht 2
    have haabs : |a| = -a := abs_of_neg ha2
    have hne : a + (t : ℂ) * I ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      norm_num at hre
      linarith
    have hshift : Complex.Gamma (a + (t : ℂ) * I) =
        Complex.Gamma (a + (t : ℂ) * I + 1) / (a + (t : ℂ) * I) := by
      rw [Complex.Gamma_add_one (a + (t : ℂ) * I) hne]
      field_simp [hne]
    have hre1 : (1 : ℝ) / 2 ≤ (a + (t : ℂ) * I + 1).re := by simp; linarith
    have hre2 : (a + (t : ℂ) * I + 1).re ≤ 5 / 2 := by simp; linarith
    have hGstrip := LeanLab.PNTPort.ZetaZeros.norm_Gamma_strip_le' hre1 hre2
    have hnorm_ge : |a| ≤ ‖a + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm (a + (t : ℂ) * I)
      simpa using this
    have hdenpos : 0 < ‖a + (t : ℂ) * I‖ := norm_pos_iff.mpr hne
    have hle : g t ≤ G0 / (-a) := by
      dsimp [g]
      rw [hshift, norm_div]
      have h1 : ‖Complex.Gamma (a + (t : ℂ) * I + 1)‖ / ‖a + (t : ℂ) * I‖ ≤
          G0 / ‖a + (t : ℂ) * I‖ := div_le_div_of_nonneg_right hGstrip hdenpos.le
      have h2 : G0 / ‖a + (t : ℂ) * I‖ ≤ G0 / (-a) := by
        apply div_le_div_of_nonneg_left hG0pos (by linarith)
        rw [← haabs]
        exact hnorm_ge
      exact h1.trans h2
    have hinv : 1 / (-a) ≤ L := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hLpos] at haL
      nlinarith
    have hstep : G0 / (-a) ≤ G0 * L := by
      calc G0 / (-a) = G0 * (1 / (-a)) := by rw [mul_one_div]
        _ ≤ G0 * L := mul_le_mul_of_nonneg_left hinv hG0pos
    exact hle.trans hstep
  have hlarge : ∀ t : ℝ, 1 ≤ |t| → g t ≤ K * (1 + t ^ 2)⁻¹ ^ 2 := by
    intro t ht
    have h := jutila_gamma_decay_task855 (ε := 1 / 4) (G := G)
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) hGpos
      (a + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
      (Or.inr (by simpa using ht))
    simpa [g, K] using h
  have hint_g : ∀ x y : ℝ, IntervalIntegrable g MeasureTheory.volume x y :=
    fun x y => hg_cont.intervalIntegrable x y
  have hint_inv : ∀ x y : ℝ,
      IntervalIntegrable (fun t : ℝ => (1 + t ^ 2)⁻¹) MeasureTheory.volume x y := by
    intro x y
    have hpoly : Continuous (fun t : ℝ => 1 + t ^ 2) := by fun_prop
    have hc : Continuous (fun t : ℝ => (1 + t ^ 2)⁻¹) :=
      hpoly.inv₀ (fun t => by positivity)
    exact hc.intervalIntegrable x y
  have harctan_le : ∀ x y : ℝ, ∫ t in x..y, (1 + t ^ 2)⁻¹ ≤ Real.pi := by
    intro x y
    rw [integral_inv_one_add_sq]
    have hy := Real.arctan_lt_pi_div_two y
    have hx : -Real.pi / 2 < Real.arctan x := by
      have h := Real.arctan_lt_pi_div_two (-x)
      rw [Real.arctan_neg] at h
      linarith
    linarith
  have hIcc_eq : ∫ t in Set.Icc (-Z) Z, g t = ∫ t in (-Z)..Z, g t := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
  change ∫ t in Set.Icc (-Z) Z, g t ≤ C * L
  rw [hIcc_eq]
  by_cases hZ1 : Z ≤ 1
  · have hmono : ∫ t in (-Z)..Z, g t ≤ ∫ t in (-Z)..Z, (G0 * L) := by
      apply intervalIntegral.integral_mono_on (show -Z ≤ Z by linarith)
      · exact hint_g (-Z) Z
      · exact intervalIntegrable_const
      · intro t ht
        rw [Set.mem_Icc] at ht
        have habs : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact hsmall t habs
    have heval : ∫ t in (-Z)..Z, (G0 * L) = (Z - (-Z)) * (G0 * L) := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hbound : ∫ t in (-Z)..Z, g t ≤ 2 * (G0 * L) := by
      rw [heval] at hmono
      have hZ2 : Z - -Z = 2 * Z := by ring
      rw [hZ2, mul_assoc] at hmono
      have hZle : 2 * Z ≤ 2 := by linarith
      have hnon : 0 ≤ G0 * L := mul_nonneg hG0pos hLpos.le
      nlinarith
    have hC : 2 * G0 * L ≤ C * L := by
      apply mul_le_mul_of_nonneg_right _ hLpos.le
      dsimp [C]
      nlinarith [mul_nonneg hKpos Real.pi_pos.le]
    calc ∫ t in (-Z)..Z, g t ≤ 2 * (G0 * L) := hbound
      _ = 2 * G0 * L := by ring
      _ ≤ C * L := hC
  · push Not at hZ1
    have hsplit1 : ∫ t in (-Z)..Z, g t =
        (∫ t in (-Z)..(-1), g t) + (∫ t in (-1)..1, g t) + (∫ t in 1..Z, g t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hint_g (-Z) (-1)) (hint_g (-1) 1)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_g (-Z) 1) (hint_g 1 Z)
      calc ∫ t in (-Z)..Z, g t =
          (∫ t in (-Z)..1, g t) + (∫ t in 1..Z, g t) := h2.symm
        _ = ((∫ t in (-Z)..(-1), g t) + (∫ t in (-1)..1, g t)) + (∫ t in 1..Z, g t) := by rw [h1]
        _ = (∫ t in (-Z)..(-1), g t) + (∫ t in (-1)..1, g t) + (∫ t in 1..Z, g t) := by ring
    have hLeftBound : ∫ t in (-Z)..(-1), g t ≤ K * Real.pi := by
      have hmono : ∫ t in (-Z)..(-1), g t ≤
          ∫ t in (-Z)..(-1), K * (1 + t ^ 2)⁻¹ := by
        apply intervalIntegral.integral_mono_on (show -Z ≤ -1 by linarith)
        · exact hint_g (-Z) (-1)
        · exact (hint_inv (-Z) (-1)).const_mul K
        · intro t ht
          rw [Set.mem_Icc] at ht
          have htabs : 1 ≤ |t| := by
            rw [abs_of_nonpos (by linarith [ht.2])]
            linarith [ht.1]
          have h := hlarge t htabs
          have hsq : (1 + t ^ 2)⁻¹ ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
            rw [inv_pow]
            have hpos : 0 < 1 + t ^ 2 := by positivity
            have hge1 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
            exact inv_anti₀ hpos hge1
          have hK0 := hKpos
          nlinarith
      have hconst : ∫ t in (-Z)..(-1), K * (1 + t ^ 2)⁻¹ =
          K * ∫ t in (-Z)..(-1), (1 + t ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
      rw [hconst] at hmono
      have har := harctan_le (-Z) (-1)
      have hK0 := hKpos
      nlinarith
    have hRightBound : ∫ t in 1..Z, g t ≤ K * Real.pi := by
      have hmono : ∫ t in 1..Z, g t ≤
          ∫ t in 1..Z, K * (1 + t ^ 2)⁻¹ := by
        apply intervalIntegral.integral_mono_on (show (1 : ℝ) ≤ Z by linarith)
        · exact hint_g 1 Z
        · exact (hint_inv 1 Z).const_mul K
        · intro t ht
          rw [Set.mem_Icc] at ht
          have htabs : 1 ≤ |t| := by
            rw [abs_of_nonneg (by linarith [ht.1])]
            linarith [ht.1]
          have h := hlarge t htabs
          have hsq : (1 + t ^ 2)⁻¹ ^ 2 ≤ (1 + t ^ 2)⁻¹ := by
            rw [inv_pow]
            have hpos : 0 < 1 + t ^ 2 := by positivity
            have hge1 : 1 + t ^ 2 ≤ (1 + t ^ 2) ^ 2 := by nlinarith [sq_nonneg t]
            exact inv_anti₀ hpos hge1
          have hK0 := hKpos
          nlinarith
      have hconst : ∫ t in 1..Z, K * (1 + t ^ 2)⁻¹ =
          K * ∫ t in 1..Z, (1 + t ^ 2)⁻¹ := by
        rw [intervalIntegral.integral_const_mul]
      rw [hconst] at hmono
      have har := harctan_le 1 Z
      have hK0 := hKpos
      nlinarith
    have hMidBound : ∫ t in (-1)..1, g t ≤ 2 * G0 * L := by
      have hmono : ∫ t in (-1)..1, g t ≤ ∫ t in (-1)..1, (G0 * L) := by
        apply intervalIntegral.integral_mono_on (show (-1 : ℝ) ≤ 1 by norm_num)
        · exact hint_g (-1) 1
        · exact intervalIntegrable_const
        · intro t ht
          rw [Set.mem_Icc] at ht
          have habs : |t| ≤ 1 := abs_le.mpr ht
          exact hsmall t habs
      have heval : ∫ t in (-1)..1, (G0 * L) = 2 * (G0 * L) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [heval] at hmono
      nlinarith
    have htotal : ∫ t in (-Z)..Z, g t ≤ 2 * G0 * L + 2 * K * Real.pi := by
      rw [hsplit1]
      calc (∫ t in (-Z)..(-1), g t) + (∫ t in (-1)..1, g t) + (∫ t in 1..Z, g t)
          ≤ K * Real.pi + 2 * G0 * L + K * Real.pi := by
            linarith [hLeftBound, hMidBound, hRightBound]
        _ = 2 * G0 * L + 2 * K * Real.pi := by ring
    have hCge : 2 * G0 * L + 2 * K * Real.pi ≤ C * L := by
      have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
      have hK0 := hKpos
      have hG0 := hG0pos
      have hKL : K * Real.pi ≤ K * Real.pi * L := by
        have hnon : 0 ≤ K * Real.pi := mul_nonneg hKpos Real.pi_pos.le
        have := mul_le_mul_of_nonneg_left hL1 hnon
        simpa [mul_assoc] using this
      dsimp [C]
      nlinarith [hKL, hLpos]
    exact htotal.trans hCge


set_option maxHeartbeats 1000000 in
theorem vertical_tail_small_k3q :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (X : ℕ) (α a ρim Y N Z : ℝ),
      1 ≤ X → 1 / 2 ≤ α → α < 1 → -(1 / 2) < a → a < 0 → 1 ≤ Y →
      1 ≤ N → 1 / (1 - α) ≤ N → 1 + |ρim| ≤ Real.exp N →
      (X : ℝ) ≤ Real.exp N → K * N ≤ Z →
      ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Ioi Z,
          riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
            (∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) *
                (m : ℂ) ^ (-(((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)))) *
            (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)‖ ≤ 1 / 12 ∧
      ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Iio (-Z),
          riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
            (∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) *
                (m : ℂ) ^ (-(((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)))) *
            (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)‖ ≤ 1 / 12 ∧
      Integrable (fun t : ℝ =>
          riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
            (∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) *
                (m : ℂ) ^ (-(((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)))) *
            (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)) := by
  obtain ⟨Cz, hCz0, hCz⟩ := zeta_bound_half_k3q
  obtain ⟨Cγ, hCγ0, hCγ⟩ := gamma_exp_decay_strip_k3q
  have hpi2 : 0 < Real.pi - 1 := by linarith [Real.pi_gt_three]
  let c : ℝ := (Real.pi - 1) / 2
  have hcpos : 0 < c := by dsimp [c]; linarith [Real.pi_gt_three]
  let K : ℝ := 2 / c + (2 * (2 + Real.log (160 * (Cz * Cγ + 1)))) / c + 2
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have h1 : 0 ≤ (2 * (2 + Real.log (160 * (Cz * Cγ + 1)))) / c := by
      apply div_nonneg _ hcpos.le
      have : 0 ≤ Real.log (160 * (Cz * Cγ + 1)) :=
        Real.log_nonneg (by nlinarith [mul_nonneg hCz0 hCγ0])
      linarith
    have h2 : 0 ≤ 2 / c := by positivity
    linarith
  refine ⟨K, hK1, ?_⟩
  intro X α a ρim Y N Z hX hα0 hα1 ha1 ha2 hY1 hN1 hNp hρN hXN hZ
  classical
  let M (s : ℂ) := ∑ m ∈ Finset.Icc 1 X,
    (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)
  let F (t : ℝ) : ℂ := riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
    M ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
    (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)
  have hY0 : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hYsq0 : 0 < Y := hY0
  let A : ℝ := 32 * (2 * Cz * Cγ) * Real.exp (2 * N)
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hFbound (t : ℝ) (ht : 1 ≤ |t|) : ‖F t‖ ≤ A * Real.exp (-c * |t|) := by
    let z : ℂ := (α : ℂ) + ((ρim + t : ℝ) : ℂ) * I
    have hzre : z.re = α := by simp [z]
    have hzim : z.im = ρim + t := by simp [z]
    have hzne : z ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp [hzre] at this
      linarith
    have hζ := hCz z (by rw [hzre]; exact hα0) hzne
    have hdist : ‖z - 1‖⁻¹ ≤ N := by
      have hre := Complex.abs_re_le_norm (z - 1)
      rw [sub_re, one_re, hzre] at hre
      have hre2 : 1 - α ≤ ‖z - 1‖ := by
        have h1 : |α - 1| = 1 - α := by
          rw [abs_of_nonpos (by linarith)]
          ring
        rw [h1] at hre
        exact hre
      have hpos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by linarith) hre2
      have h1 : ‖z - 1‖⁻¹ ≤ (1 - α)⁻¹ := inv_anti₀ (by linarith) hre2
      have h2 : (1 - α)⁻¹ ≤ N := by
        simpa [one_div] using hNp
      exact h1.trans h2
    have hXb : ‖M z‖ ≤ X := by
      have hre0 : 0 ≤ z.re := by rw [hzre]; linarith
      exact mobius_polynomial_bound_k3q X z hre0
    have hXe : (X : ℝ) ≤ Real.exp N := hXN
    have hYexp : ‖(Y : ℂ) ^ (a + (t : ℂ) * I)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY0]
      have hre : (a + (t : ℂ) * I).re = a := by simp
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos hY1 ha2.le
    have hGam := hCγ (a + (t : ℂ) * I) (by simp; linarith) (by simp; linarith)
      (by simpa using ht)
    have hGam' : ‖Complex.Gamma (a + (t : ℂ) * I)‖ ≤
        Cγ * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) := by
      convert hGam using 2 <;> simp
    have hzt : ‖z‖ ≤ |α| + |ρim + t| := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rwa [hzre, hzim] at h
    have hrimt : |ρim + t| ≤ |ρim| + |t| := abs_add_le _ _
    have h1e : 1 + |ρim| ≤ Real.exp N := hρN
    have hNe : N ≤ Real.exp N := by
      have := Real.add_one_le_exp N
      linarith
    have hsum1 : 1 + |z.im| + ‖z - 1‖⁻¹ ≤
        2 * Real.exp N + |t| + N := by
      rw [hzim]
      have habs : |ρim + t| ≤ |ρim| + |t| := hrimt
      have h1 : 1 + |ρim| ≤ Real.exp N := h1e
      have h2 : N ≤ Real.exp N := hNe
      have h3 : |ρim + t| ≤ Real.exp N + |t| := by linarith
      linarith
    have hsum2 : 2 * Real.exp N + |t| + N ≤ 2 * Real.exp N * (1 + |t|) := by
      have hN' : N ≤ Real.exp N := hNe
      have h1 : 0 ≤ Real.exp N := (Real.exp_pos N).le
      have h2 : 0 ≤ |t| := abs_nonneg t
      nlinarith
    have hζb : ‖riemannZeta z‖ ≤ 2 * Cz * Real.exp N * (1 + |t|) := by
      have h := hζ
      have hle : 1 + |z.im| + ‖z - 1‖⁻¹ ≤ 2 * Real.exp N * (1 + |t|) :=
        hsum1.trans hsum2
      calc ‖riemannZeta z‖ ≤ Cz * (1 + |z.im| + ‖z - 1‖⁻¹) := h
        _ ≤ Cz * (2 * Real.exp N * (1 + |t|)) := mul_le_mul_of_nonneg_left hle hCz0
        _ = 2 * Cz * Real.exp N * (1 + |t|) := by ring
    have hbig : ∀ u : ℝ, 1 ≤ u → (1 + u) ^ 2 ≤ 32 * Real.exp (u / 2) := by
      intro u hu
      have hpos : 0 ≤ u / 2 := by linarith
      have hpow := Real.pow_div_factorial_le_exp (u / 2) hpos 2
      norm_num [Nat.factorial] at hpow
      have hpow2 : u ^ 2 / 8 ≤ Real.exp (u / 2) := by
        have e : (u / 2) ^ 2 / 2 = u ^ 2 / 8 := by ring
        rwa [e] at hpow
      have hsq : (1 + u) ^ 2 ≤ 4 * u ^ 2 := by nlinarith [hu]
      have h2 : 4 * u ^ 2 ≤ 32 * Real.exp (u / 2) := by
        have := mul_le_mul_of_nonneg_left hpow2 (show (0 : ℝ) ≤ 32 by norm_num)
        linarith
      exact hsq.trans h2
    have hbig' := hbig |t| ht
    have hexpcombine : Real.exp (-(Real.pi * |t| / 2)) * Real.exp (|t| / 2) =
        Real.exp (-c * |t|) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [c]
      ring
    have hprod : ‖F t‖ ≤ (2 * Cz * Real.exp N * (1 + |t|)) * X *
        (Cγ * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) := by
      dsimp only [F, z]
      simp only [norm_mul]
      have hCzN : 0 ≤ 2 * Cz * Real.exp N * (1 + |t|) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCz0) (Real.exp_pos N).le)
          (by linarith [abs_nonneg t])
      have hCg : 0 ≤ Cγ * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2)) :=
        mul_nonneg (mul_nonneg hCγ0 (by linarith [abs_nonneg t])) (Real.exp_pos _).le
      have hX0' : 0 ≤ (X : ℝ) := Nat.cast_nonneg X
      have h1 : ‖riemannZeta z‖ * ‖M z‖ * ‖(Y : ℂ) ^ (a + (t : ℂ) * I)‖ ≤
          (2 * Cz * Real.exp N * (1 + |t|)) * X * 1 := by
        have h2 : ‖riemannZeta z‖ * ‖M z‖ ≤ (2 * Cz * Real.exp N * (1 + |t|)) * X :=
          mul_le_mul hζb hXb (norm_nonneg _) hCzN
        calc ‖riemannZeta z‖ * ‖M z‖ * ‖(Y : ℂ) ^ (a + (t : ℂ) * I)‖
            ≤ ((2 * Cz * Real.exp N * (1 + |t|)) * X) * 1 :=
              mul_le_mul h2 hYexp (norm_nonneg _) (mul_nonneg hCzN hX0')
          _ = _ := by ring
      have hRHSblock : 0 ≤ (2 * Cz * Real.exp N * (1 + |t|)) * (X : ℝ) * 1 :=
        mul_nonneg (mul_nonneg hCzN hX0') zero_le_one
      calc ‖riemannZeta z‖ * ‖M z‖ * ‖(Y : ℂ) ^ (a + (t : ℂ) * I)‖ *
            ‖Complex.Gamma (a + (t : ℂ) * I)‖
          ≤ ((2 * Cz * Real.exp N * (1 + |t|)) * X * 1) *
              (Cγ * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) :=
            mul_le_mul h1 hGam' (norm_nonneg _) hRHSblock
        _ = (2 * Cz * Real.exp N * (1 + |t|)) * X *
              (Cγ * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) := by ring
    have hstep : ‖F t‖ ≤ 2 * Cz * Real.exp N * X * Cγ * ((1 + |t|) ^ 2) *
        Real.exp (-(Real.pi * |t| / 2)) := by
      have h := hprod
      calc ‖F t‖ ≤ (2 * Cz * Real.exp N * (1 + |t|)) * X *
            (Cγ * (1 + |t|) * Real.exp (-(Real.pi * |t| / 2))) := h
        _ = 2 * Cz * Real.exp N * X * Cγ * ((1 + |t|) ^ 2) *
              Real.exp (-(Real.pi * |t| / 2)) := by ring
    have hXb2 : (X : ℝ) ≤ Real.exp N := hXN
    have hcombine2 : 2 * Cz * Real.exp N * X * Cγ * ((1 + |t|) ^ 2) *
        Real.exp (-(Real.pi * |t| / 2)) ≤
        32 * (2 * Cz * Cγ) * Real.exp (2 * N) * Real.exp (-c * |t|) := by
      let A0 : ℝ := 2 * Cz * Real.exp N * Cγ * Real.exp (-(Real.pi * |t| / 2))
      have hA0 : 0 ≤ A0 := by
        dsimp [A0]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCz0)
          (Real.exp_pos N).le) hCγ0) (Real.exp_pos _).le
      have hXp : (X : ℝ) * (1 + |t|) ^ 2 ≤
          Real.exp N * (32 * Real.exp (|t| / 2)) :=
        mul_le_mul hXb2 hbig' (by positivity) (Real.exp_pos N).le
      have hmul := mul_le_mul_of_nonneg_left hXp hA0
      have he : Real.exp N * Real.exp N = Real.exp (2 * N) := by
        rw [← Real.exp_add]; ring_nf
      calc 2 * Cz * Real.exp N * X * Cγ * ((1 + |t|) ^ 2) *
            Real.exp (-(Real.pi * |t| / 2))
          = A0 * ((X : ℝ) * (1 + |t|) ^ 2) := by dsimp [A0]; ring
        _ ≤ A0 * (Real.exp N * (32 * Real.exp (|t| / 2))) := hmul
        _ = 32 * (2 * Cz * Cγ) * (Real.exp N * Real.exp N) *
              (Real.exp (-(Real.pi * |t| / 2)) * Real.exp (|t| / 2)) := by
            dsimp [A0]; ring
        _ = 32 * (2 * Cz * Cγ) * Real.exp (2 * N) * Real.exp (-c * |t|) := by
            rw [he, hexpcombine]
    calc ‖F t‖ ≤ _ := hstep
      _ ≤ _ := hcombine2
      _ = A * Real.exp (-c * |t|) := by dsimp [A]
  have hcontF : Continuous F := by
    have hg : Continuous (fun t : ℝ => (α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) := by fun_prop
    have hMcont : Continuous (fun s : ℂ => M s) := (mobius_polynomial_differentiable_k3q X).continuous
    have hne1 : ∀ t : ℝ, (α : ℂ) + ((ρim + t : ℝ) : ℂ) * I ≠ 1 := by
      intro t h
      have := congrArg Complex.re h
      simp at this
      linarith
    have hζcont : Continuous (fun t : ℝ =>
        riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (analyticAt_riemannZeta (hne1 t)).continuousAt.comp (f := fun t : ℝ => (α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) (x := t) hg.continuousAt
    let _ : NeZero (Y : ℂ) := ⟨Complex.ofReal_ne_zero.mpr hY0.ne'⟩
    have hYcont : Continuous (fun t : ℝ => (Y : ℂ) ^ (a + (t : ℂ) * I)) := by
      have h1 : Continuous (fun t : ℝ => a + (t : ℂ) * I) := by fun_prop
      exact (differentiable_const_cpow_of_neZero (Y : ℂ)).continuous.comp h1
    have hΓcont : Continuous (fun t : ℝ => Complex.Gamma (a + (t : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have harg : ContinuousAt (fun t : ℝ => a + (t : ℂ) * I) t := by fun_prop
      have hGdiff : DifferentiableAt ℂ Complex.Gamma (a + (t : ℂ) * I) := by
        apply Complex.differentiableAt_Gamma
        intro n hn
        have hre := congrArg Complex.re hn
        simp at hre
        rcases n with _ | n
        · norm_num at hre; linarith
        · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          linarith
      exact hGdiff.continuousAt.comp (f := fun t : ℝ => a + (t : ℂ) * I) (x := t) harg
    exact (hζcont.mul (hMcont.comp hg)).mul hYcont |>.mul hΓcont
  -- majorant decay implies integrability
  have hintF : Integrable F := by
    have hbound1 : ∀ t : ℝ, 1 ≤ |t| →
        ‖F t‖ ≤ (A * (1 + 4 / c ^ 2)) * (1 + t ^ 2)⁻¹ := by
      intro t ht
      have h := hFbound t ht
      have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hcpos
      have hcu : 0 ≤ c * |t| := by positivity
      have hpow := Real.pow_div_factorial_le_exp (c * |t|) hcu 2
      norm_num [Nat.factorial] at hpow
      have hexp_pos : 0 < Real.exp (c * |t|) := Real.exp_pos _
      have h1 : Real.exp (-(c * |t|)) = (Real.exp (c * |t|))⁻¹ := Real.exp_neg _
      have hinv_le : (Real.exp (c * |t|))⁻¹ ≤ 2 / (c ^ 2 * |t| ^ 2) := by
        have hpos2 : 0 < (c * |t|) ^ 2 / 2 := by positivity
        have hh := inv_anti₀ hpos2 hpow
        have heq : ((c * |t|) ^ 2 / 2)⁻¹ = 2 / (c ^ 2 * |t| ^ 2) := by
          have hcne : c ≠ 0 := hcpos.ne'
          have htne : |t| ≠ 0 := by linarith
          have htne2 : (|t| ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 htne
          field_simp [hcne, htne2]
        rwa [heq] at hh
      have ht2 : 1 ≤ |t| ^ 2 := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) ht 2
      have hfrac : 1 / |t| ^ 2 ≤ 2 / (1 + t ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_abs t]
      have hstep1 : (Real.exp (c * |t|))⁻¹ ≤ (4 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
        calc (Real.exp (c * |t|))⁻¹ ≤ 2 / (c ^ 2 * |t| ^ 2) := hinv_le
          _ = (2 / c ^ 2) * (1 / |t| ^ 2) := by field_simp [hcpos.ne']
          _ ≤ (2 / c ^ 2) * (2 / (1 + t ^ 2)) := by
              apply mul_le_mul_of_nonneg_left hfrac
              exact div_nonneg (by norm_num) hc2pos.le
          _ = (4 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
              field_simp [hcpos.ne', show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
              ring
      have hstep2 : (4 / c ^ 2) * (1 + t ^ 2)⁻¹ ≤
          (1 + 4 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hc2pos.le]
      have hexp_le : Real.exp (-c * |t|) ≤ (1 + 4 / c ^ 2) * (1 + t ^ 2)⁻¹ := by
        rw [show -c * |t| = -(c * |t|) by ring, h1]
        exact hstep1.trans hstep2
      calc ‖F t‖ ≤ A * Real.exp (-c * |t|) := h
        _ ≤ A * ((1 + 4 / c ^ 2) * (1 + t ^ 2)⁻¹) :=
            mul_le_mul_of_nonneg_left hexp_le hA0
        _ = (A * (1 + 4 / c ^ 2)) * (1 + t ^ 2)⁻¹ := by ring
    have hB0 : 0 ≤ A * (1 + 4 / c ^ 2) := by
      have hc2pos : 0 < c ^ 2 := sq_pos_of_pos hcpos
      exact mul_nonneg hA0 (by
        exact add_nonneg zero_le_one (div_nonneg (by norm_num) hc2pos.le))
    exact LeanLab.BHP1997.SplitDecomp488a830.leaf_vertical_integrable_of_decay hcontF
      (B := A * (1 + 4 / c ^ 2)) hB0 (H := 1) (by norm_num)
      fun t ht => hbound1 t ht
  have hintF_on : ∀ s : Set ℝ, IntegrableOn F s := fun s => hintF.integrableOn
  have htail_set_inter : ∀ (s : Set ℝ), s = Set.Ioi Z ∨ s = Set.Iio (-Z) → True := by
    intro _ _; trivial
  -- auxiliary bound for ∫ over Ioi Z
  have hdecay_int_Ioi : ∫ t in Set.Ioi Z, Real.exp (-c * t) ≤
      Real.exp (-c * Z) / c := exp_tail_integral_le_k3q c Z hcpos
  have hZpos : 0 < Z := by
    have hKp : 0 < K := lt_of_lt_of_le zero_lt_one hK1
    have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN1
    have hKNp : 0 < K * N := mul_pos hKp hNp
    linarith [hZ]
  have hdecay_int_Iio : ∫ t in Set.Iio (-Z), Real.exp (-c * |t|) ≤
      Real.exp (-c * Z) / c := by
    have h1 : ∫ t in Set.Iio (-Z), Real.exp (-c * |t|) =
        ∫ t in Set.Ioi Z, Real.exp (-c * t) := by
      have hcongr : ∫ t in Set.Iio (-Z), Real.exp (-c * |t|) =
          ∫ t in Set.Iio (-Z), Real.exp (c * t) := by
        apply setIntegral_congr_fun measurableSet_Iio
        intro t ht
        rw [Set.mem_Iio] at ht
        have htneg : t ≤ 0 := by linarith [ht, hZpos]
        dsimp only
        rw [abs_of_nonpos htneg]
        congr 1; ring
      rw [hcongr]
      have hIio_eq : ∫ t in Set.Iio (-Z), Real.exp (c * t) =
          ∫ t in Set.Iic (-Z), Real.exp (c * t) := by
        rw [MeasureTheory.integral_Iic_eq_integral_Iio]
      rw [hIio_eq]
      have hmap := integral_comp_neg_Iic (-Z) (fun u : ℝ => Real.exp (-c * u))
      have hleft : (fun x : ℝ => Real.exp (-c * (-x))) = fun x : ℝ => Real.exp (c * x) := by
        ext x; congr 1; ring
      rw [hleft] at hmap
      simpa using hmap
    rw [h1]
    exact hdecay_int_Ioi
  have hnorm_Ioi : ∫ t in Set.Ioi Z, ‖F t‖ ≤ ∫ t in Set.Ioi Z, A * Real.exp (-c * t) := by
    have hmaj : IntegrableOn (fun t : ℝ => A * Real.exp (-c * t)) (Set.Ioi Z) := by
      have hbase := (exp_neg_integrableOn_Ioi Z hcpos).const_mul A
      exact hbase
    have hnorm_int : IntegrableOn (fun t : ℝ => ‖F t‖) (Set.Ioi Z) :=
      (hintF_on (Set.Ioi Z)).norm
    apply MeasureTheory.setIntegral_mono_on hnorm_int hmaj measurableSet_Ioi
    intro t ht
    rw [Set.mem_Ioi] at ht
    have hZ1 : 1 ≤ t := by
      have h1Z : 1 ≤ Z := by nlinarith [hK1, hN1, hZ]
      linarith
    have htabs : |t| = t := abs_of_nonneg (by linarith)
    have h := hFbound t (by rw [htabs]; exact hZ1)
    rw [htabs] at h
    exact h
  have hIio_majorant_int : IntegrableOn (fun t : ℝ => A * Real.exp (-c * |t|)) (Set.Iio (-Z)) := by
    have hbase : IntegrableOn (fun t : ℝ => Real.exp (-c * (-t))) (Set.Iio (-Z)) :=
      MeasureTheory.IntegrableOn.comp_neg_Iio (c := -Z)
        (f := fun u : ℝ => Real.exp (-c * u))
        (by simpa using exp_neg_integrableOn_Ioi Z hcpos)
    have hmul : IntegrableOn (fun t : ℝ => A * Real.exp (-c * (-t))) (Set.Iio (-Z)) :=
      hbase.const_mul A
    have hae : (fun t : ℝ => A * Real.exp (-c * (-t))) =ᵐ[MeasureTheory.volume.restrict (Set.Iio (-Z))]
        (fun t : ℝ => A * Real.exp (-c * |t|)) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Iio] with t ht
      rw [Set.mem_Iio] at ht
      have htneg : t ≤ 0 := by linarith [ht, hZpos]
      rw [abs_of_nonpos htneg]
    exact hmul.congr hae
  have hnorm_Iio : ∫ t in Set.Iio (-Z), ‖F t‖ ≤
      ∫ t in Set.Iio (-Z), A * Real.exp (-c * |t|) := by
    have hnorm_int : IntegrableOn (fun t : ℝ => ‖F t‖) (Set.Iio (-Z)) :=
      (hintF_on (Set.Iio (-Z))).norm
    apply MeasureTheory.setIntegral_mono_on hnorm_int hIio_majorant_int measurableSet_Iio
    intro t ht
    rw [Set.mem_Iio] at ht
    have hZ1 : 1 ≤ Z := by nlinarith [hK1, hN1, hZ]
    have htabs : 1 ≤ |t| := by
      rw [abs_of_neg (by linarith [ht])]
      linarith [ht]
    exact hFbound t htabs
  have hmajor_Ioi : ∫ t in Set.Ioi Z, A * Real.exp (-c * t) =
      A * ∫ t in Set.Ioi Z, Real.exp (-c * t) := by
    rw [MeasureTheory.integral_const_mul]
  have hmajor_Iio : ∫ t in Set.Iio (-Z), A * Real.exp (-c * |t|) =
      A * ∫ t in Set.Ioi Z, Real.exp (-c * t) := by
    have hcongr : ∫ t in Set.Iio (-Z), A * Real.exp (-c * |t|) =
        ∫ t in Set.Iio (-Z), A * Real.exp (c * t) := by
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Iio
      intro t ht
      rw [Set.mem_Iio] at ht
      have htneg : t ≤ 0 := by linarith [ht, hZpos]
      dsimp only
      rw [abs_of_nonpos htneg]
      congr 1; ring
    rw [hcongr]
    have hIioeq : ∫ t in Set.Iio (-Z), A * Real.exp (c * t) =
        ∫ t in Set.Iic (-Z), A * Real.exp (c * t) := by
      rw [MeasureTheory.integral_Iic_eq_integral_Iio]
    rw [hIioeq]
    have hmap := integral_comp_neg_Iic (-Z) (fun u : ℝ => A * Real.exp (-c * u))
    have hleft : (fun x : ℝ => A * Real.exp (-c * (-x))) = fun x : ℝ => A * Real.exp (c * x) := by
      ext x; rw [show -c * -x = c * x by ring]
    rw [hleft] at hmap
    have hmap' : ∫ x in Set.Iic (-Z), A * Real.exp (c * x) =
        ∫ x in Set.Ioi Z, A * Real.exp (-c * x) := by simpa using hmap
    rw [hmap', MeasureTheory.integral_const_mul]
  have hAexp : A * Real.exp (-c * Z) ≤ (2 / 5 : ℝ) := by
    have hlogpos : 0 ≤ Real.log (160 * (Cz * Cγ + 1)) := by
      have hprod : 0 ≤ Cz * Cγ := mul_nonneg hCz0 hCγ0
      apply Real.log_nonneg
      nlinarith
    have hKexpr : c * K = (2 * c) / c + 2 * (2 + Real.log (160 * (Cz * Cγ + 1))) + 2 * c := by
      dsimp [K]; field_simp [hcpos.ne']
    have hcK : 2 + Real.log (160 * (Cz * Cγ + 1)) ≤ c * K := by
      have hcpos' : 0 < c := hcpos
      rw [hKexpr]
      have hdivc : (2 * c) / c = 2 := by field_simp [hcpos.ne']
      rw [hdivc]
      have h2 : 0 ≤ 2 * (2 + Real.log (160 * (Cz * Cγ + 1))) := by linarith
      have hc2 : 0 ≤ 2 * c := by linarith
      linarith
    have hZge : K * N ≤ Z := hZ
    have hcZ : (2 + Real.log (160 * (Cz * Cγ + 1))) * N ≤ c * Z := by
      calc (2 + Real.log (160 * (Cz * Cγ + 1))) * N
          ≤ (c * K) * N := mul_le_mul_of_nonneg_right hcK (by linarith [hN1] : (0 : ℝ) ≤ N)
          _ = c * (K * N) := by ring
          _ ≤ c * Z := mul_le_mul_of_nonneg_left hZge hcpos.le
    have hexple : Real.exp (2 * N - c * Z) ≤
        Real.exp (-Real.log (160 * (Cz * Cγ + 1))) := by
      apply Real.exp_le_exp.mpr
      have hlogN : Real.log (160 * (Cz * Cγ + 1)) ≤
          Real.log (160 * (Cz * Cγ + 1)) * N := by
        have := mul_le_mul_of_nonneg_left hN1 hlogpos
        simpa using this
      linarith
    have hpos : 0 < 160 * (Cz * Cγ + 1) := by nlinarith [mul_nonneg hCz0 hCγ0]
    have hexpbound : Real.exp (-Real.log (160 * (Cz * Cγ + 1))) =
        1 / (160 * (Cz * Cγ + 1)) := by
      rw [Real.exp_neg, Real.exp_log hpos, one_div]
    have hAdef : A = 64 * Cz * Cγ * Real.exp (2 * N) := by
      dsimp [A]; ring
    have hApos : 0 ≤ A := hA0
    have hexpcombine : Real.exp (2 * N) * Real.exp (-c * Z) =
        Real.exp (2 * N - c * Z) := by
      rw [← Real.exp_add]; congr 1; ring
    calc A * Real.exp (-c * Z)
        = 64 * Cz * Cγ * (Real.exp (2 * N) * Real.exp (-c * Z)) := by
            rw [hAdef]; ring
      _ = 64 * Cz * Cγ * Real.exp (2 * N - c * Z) := by rw [hexpcombine]
      _ ≤ 64 * Cz * Cγ * (1 / (160 * (Cz * Cγ + 1))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [← hexpbound]
            exact hexple
      _ ≤ (2 / 5 : ℝ) := by
            rw [mul_one_div]
            have hpos : 0 < 160 * (Cz * Cγ + 1) := by nlinarith [mul_nonneg hCz0 hCγ0]
            rw [div_le_iff₀ hpos] -- goal (2/5)*(160*(...)) ≥ 64CzCγ?
            have h1 : (0 : ℝ) ≤ Cz * Cγ := mul_nonneg hCz0 hCγ0
            nlinarith
  have htail12 : (1 / (2 * Real.pi) : ℝ) * (A * (Real.exp (-c * Z) / c)) ≤ 1 / 12 := by
    have hpi := Real.pi_pos
    have hc := hcpos
    have hAexp' := hAexp
    -- multiply by 1/(2π c)
    have hnon : 0 ≤ (1 / (2 * Real.pi) : ℝ) * (1 / c) := by positivity
    calc (1 / (2 * Real.pi) : ℝ) * (A * (Real.exp (-c * Z) / c))
        = ((1 / (2 * Real.pi) : ℝ) * (1 / c)) * (A * Real.exp (-c * Z)) := by field_simp [Real.pi_ne_zero, hc.ne']
      _ ≤ ((1 / (2 * Real.pi) : ℝ) * (1 / c)) * (2 / 5) := by
          apply mul_le_mul_of_nonneg_left hAexp' hnon
      _ ≤ 1 / 12 := by
          have h2pi : 0 < 2 * Real.pi := by positivity
          have hcpi : 1 / (2 * Real.pi) * (1 / c) * (2 / 5) ≤ 1 / 12 := by
            dsimp [c]
            rw [show (2 : ℝ) / 5 = 2 / 5 by rfl]
            have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
            field_simp [Real.pi_ne_zero]
            nlinarith [hpi3]
          simpa [mul_assoc] using hcpi
  have hbound_Ioi : ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Ioi Z, F t‖ ≤ 1 / 12 := by
    have h1 : ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Ioi Z, F t‖ ≤
        (1 / (2 * Real.pi) : ℝ) * ∫ t in Set.Ioi Z, ‖F t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_integral_le_integral_norm _
    refine h1.trans ?_
    have h2 : ∫ t in Set.Ioi Z, ‖F t‖ ≤ A * ∫ t in Set.Ioi Z, Real.exp (-c * t) := by
      calc ∫ t in Set.Ioi Z, ‖F t‖
          ≤ ∫ t in Set.Ioi Z, A * Real.exp (-c * t) := hnorm_Ioi
        _ = A * ∫ t in Set.Ioi Z, Real.exp (-c * t) := hmajor_Ioi
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h3 : ∫ t in Set.Ioi Z, Real.exp (-c * t) ≤ Real.exp (-c * Z) / c :=
      exp_tail_integral_le_k3q c Z hcpos
    calc (1 / (2 * Real.pi) : ℝ) * (A * ∫ t in Set.Ioi Z, Real.exp (-c * t))
        ≤ (1 / (2 * Real.pi) : ℝ) * (A * (Real.exp (-c * Z) / c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          gcongr
      _ ≤ 1 / 12 := htail12
  have hbound_Iio : ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Iio (-Z), F t‖ ≤ 1 / 12 := by
    have h1 : ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Iio (-Z), F t‖ ≤
        (1 / (2 * Real.pi) : ℝ) * ∫ t in Set.Iio (-Z), ‖F t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact norm_integral_le_integral_norm _
    refine h1.trans ?_
    have h2 : ∫ t in Set.Iio (-Z), ‖F t‖ ≤
        A * ∫ t in Set.Ioi Z, Real.exp (-c * t) := by
      calc ∫ t in Set.Iio (-Z), ‖F t‖
          ≤ ∫ t in Set.Iio (-Z), A * Real.exp (-c * |t|) := hnorm_Iio
        _ = A * ∫ t in Set.Ioi Z, Real.exp (-c * t) := hmajor_Iio
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
    have h3 : ∫ t in Set.Ioi Z, Real.exp (-c * t) ≤ Real.exp (-c * Z) / c :=
      exp_tail_integral_le_k3q c Z hcpos
    calc (1 / (2 * Real.pi) : ℝ) * (A * ∫ t in Set.Ioi Z, Real.exp (-c * t))
        ≤ (1 / (2 * Real.pi) : ℝ) * (A * (Real.exp (-c * Z) / c)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          gcongr
      _ ≤ 1 / 12 := htail12
  exact ⟨hbound_Ioi, hbound_Iio, hintF⟩

end

end LeanLab.LPZ2007
