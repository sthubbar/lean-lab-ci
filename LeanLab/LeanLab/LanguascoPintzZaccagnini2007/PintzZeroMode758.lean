import LeanLab.LanguascoPintzZaccagnini2007.Fourier131
import LeanLab.BhowmikGrimmelt2026.RoutePhase508
import LeanLab.BhowmikGrimmelt2026.RouteAbel508
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, page 34, display 10.14.
The first derivative test and partial summation give the bound for one zero mode.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset MeasureTheory
open scoped ComplexConjugate
open LeanLab.BhowmikGrimmelt2026

/-- Pintz page 34, display 10.14. If the frequency dominates the zero height divided by
the lower summation endpoint, the weighted zero mode has the stated inverse-frequency
bound. The proof also applies to the pole. -/
theorem pintz_zero_mode_tail758 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (ρ : ℂ) (hρ : ρ.re ≤ 1) {η : ℝ} (hη : η ≠ 0) (hηmax : |η| ≤ 1 / 2)
    (hγ : |ρ.im| ≤ (a : ℝ) * |η|) :
    ‖∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η)‖ ≤
      4 * (a : ℝ) ^ (ρ.re - 1) / |η| := by
  let w (n : ℕ) : ℝ := (n : ℝ) ^ (ρ.re - 1)
  let u (n : ℕ) : ℂ := ee (ρ.im / (2 * Real.pi) * Real.log n + (n : ℝ) * η)
  let V : ℝ := 2 / |η|
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  have hsplit : ∀ n ∈ Icc a b,
      (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η) = (w n : ℂ) * u n := by
    intro n hn
    change (n : ℂ) ^ (ρ - 1) * ee ((n : ℝ) * η) = (w n : ℂ) * u n
    simpa only [w, u, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
      using cpow_twist_phase508 (ha.trans (mem_Icc.mp hn).1) (ρ - 1) η
  have htail (m : ℕ) (hm : m ∈ Icc a b) :
      ‖∑ n ∈ Icc m b, u n‖ ≤ V := by
    have ham : a ≤ m := (mem_Icc.mp hm).1
    have hm' : (a : ℝ) ≤ m := by exact_mod_cast ham
    have hη0 : 0 ≤ |η| := abs_nonneg η
    have hγ' : |ρ.im| ≤ Real.pi * |η| * m := calc
      |ρ.im| ≤ (a : ℝ) * |η| := hγ
      _ = 1 * |η| * a := by ring
      _ ≤ Real.pi * |η| * m := by
        gcongr
        linarith [Real.pi_gt_three]
    exact log_phase_tail_kl508 hη hηmax (ha.trans ham) (mem_Icc.mp hm).2 hγ'
  have hIcc (m : ℕ) : Icc m b = Ico m (b + 1) := by
    ext n
    simp
  have htail' (m : ℕ) (hm : m ∈ Icc a b) :
      ‖∑ n ∈ Ico m (b + 1), u n‖ ≤ V := by
    rw [← hIcc m]
    exact htail m hm
  have hw (m : ℕ) : 0 ≤ w m := Real.rpow_nonneg (Nat.cast_nonneg m) _
  have hstep (m : ℕ) (hm : m ∈ Ico a b) : w (m + 1) ≤ w m := by
    have hm₁ : (0 : ℝ) < m := by exact_mod_cast ha.trans (mem_Ico.mp hm).1
    exact Real.rpow_le_rpow_of_nonpos hm₁ (by exact_mod_cast Nat.le_succ m) (sub_nonpos.mpr hρ)
  have hmain : ‖(w a : ℂ) * ∑ n ∈ Ico a (b + 1), u n‖ ≤ w a * V := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw a)]
    exact mul_le_mul_of_nonneg_left (htail' a (mem_Icc.mpr ⟨le_rfl, hab⟩)) (hw a)
  have herr : ‖∑ m ∈ Ico a b, ((w (m + 1) : ℂ) - (w m : ℂ)) *
        ∑ n ∈ Ico (m + 1) (b + 1), u n‖ ≤ (w a - w b) * V := by
    calc
      _ ≤ ∑ m ∈ Ico a b, (w m - w (m + 1)) * V := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
        have hm' := mem_Ico.mp hm
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr (hstep m hm)), neg_sub]
        exact mul_le_mul_of_nonneg_left (htail' (m + 1) (mem_Icc.mpr ⟨by omega, by omega⟩))
          (sub_nonneg.mpr (hstep m hm))
      _ = (w a - w b) * V := by
        rw [← sum_mul]
        congr 1
        calc
          (∑ m ∈ Ico a b, (w m - w (m + 1))) =
              -(∑ m ∈ Ico a b, (w (m + 1) - w m)) := by
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun m _ => (neg_sub _ _).symm
          _ = w a - w b := by rw [telescope_aux508 w a b hab, neg_sub]
  rw [sum_congr rfl hsplit, hIcc a, abel_identity_aux508 w u (b + 1) (b - a) a (by omega),
    Nat.add_sub_cancel]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ w a * V + (w a - w b) * V := add_le_add hmain herr
    _ ≤ w a * V + w a * V := by
      gcongr
      exact sub_le_self _ (hw b)
    _ = _ := by dsimp [w, V]; ring

/-- The product of two modes in Pintz page 35 display 10.19 has an inverse
cutoff bound when the tail starts above both height thresholds. -/
theorem pintz_mixed_mode_tail758 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (ρ σ : ℂ) (hρ : ρ.re ≤ 1) (hσ : σ.re ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2)
    (hγρ : |ρ.im| ≤ (a : ℝ) * δ) (hγσ : |σ.im| ≤ (a : ℝ) * δ) :
    (∫ η in δ..(1 / 2 : ℝ),
      ‖(∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η)) *
        (∑ n ∈ Icc a b, (n : ℂ) ^ (σ - 1) * phase131 ((n : ℝ) * η))‖) ≤ 16 / δ := by
  let mode (z : ℂ) (η : ℝ) := ∑ n ∈ Icc a b, (n : ℂ) ^ (z - 1) * phase131 ((n : ℝ) * η)
  have hcont (z : ℂ) : Continuous (mode z) := by
    apply continuous_finsetSum
    intro n _
    exact continuous_const.mul (phase_continuous131.comp (continuous_const.mul continuous_id))
  have hzero : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := by
    rw [Set.uIcc_of_le hδmax]
    intro h
    exact (not_le_of_gt hδ) h.1
  have hpoint (z : ℂ) (hz : z.re ≤ 1) (hg : |z.im| ≤ (a : ℝ) * δ)
      {η : ℝ} (hη : η ∈ Set.Icc δ (1 / 2)) : ‖mode z η‖ ≤ 4 / η := by
    have hη₀ := hδ.trans_le hη.1
    have hγ : |z.im| ≤ (a : ℝ) * |η| := by
      rw [abs_of_pos hη₀]
      exact hg.trans (mul_le_mul_of_nonneg_left hη.1 (by positivity))
    have htail := pintz_zero_mode_tail758 ha hab z hz hη₀.ne'
      (by simpa only [abs_of_pos hη₀] using hη.2) hγ
    rw [abs_of_pos hη₀] at htail
    apply htail.trans
    apply div_le_div_of_nonneg_right _ hη₀.le
    have hpow : (a : ℝ) ^ (z.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast ha) (sub_nonpos.mpr hz)
    linarith
  change (∫ η in δ..(1 / 2 : ℝ), ‖mode ρ η * mode σ η‖) ≤ _
  calc
    _ ≤ ∫ η in δ..(1 / 2 : ℝ), 16 * η ^ (-2 : ℤ) := by
      apply intervalIntegral.integral_mono_on hδmax
        (((hcont ρ).mul (hcont σ)).norm.intervalIntegrable _ _)
        ((intervalIntegral.intervalIntegrable_zpow (n := -2) (Or.inr hzero)).const_mul 16)
      intro η hη
      change ‖mode ρ η * mode σ η‖ ≤ 16 * η ^ (-2 : ℤ)
      have hη₀ := hδ.trans_le hη.1
      rw [norm_mul]
      calc
        _ ≤ (4 / η) * (4 / η) :=
          mul_le_mul (hpoint ρ hρ hγρ hη) (hpoint σ hσ hγσ hη) (norm_nonneg _) (by positivity)
        _ = _ := by rw [zpow_neg]; field_simp; norm_num
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, integral_zpow (n := -2) (Or.inr ⟨by decide, hzero⟩)]
      norm_num [div_eq_mul_inv]

/-- The negative frequency tail in Pintz page 35 display 10.19 follows by
conjugating both zero modes and reflecting the integration variable. -/
theorem pintz_mixed_mode_negative_tail758 {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (ρ σ : ℂ) (hρ : ρ.re ≤ 1) (hσ : σ.re ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (hδmax : δ ≤ 1 / 2)
    (hγρ : |ρ.im| ≤ (a : ℝ) * δ) (hγσ : |σ.im| ≤ (a : ℝ) * δ) :
    (∫ η in -(1 / 2 : ℝ)..-δ,
      ‖(∑ n ∈ Icc a b, (n : ℂ) ^ (ρ - 1) * phase131 ((n : ℝ) * η)) *
        (∑ n ∈ Icc a b, (n : ℂ) ^ (σ - 1) * phase131 ((n : ℝ) * η))‖) ≤ 16 / δ := by
  let mode (z : ℂ) (η : ℝ) := ∑ n ∈ Icc a b, (n : ℂ) ^ (z - 1) * phase131 ((n : ℝ) * η)
  have hphase (η : ℝ) : conj (phase131 η) = phase131 (-η) := by
    unfold phase131
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hconj (z : ℂ) (η : ℝ) : conj (mode (conj z) η) = mode z (-η) := by
    unfold mode
    rw [map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [map_mul, hphase, mul_neg]
    congr 1
    have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; positivity
    simpa only [map_sub, map_one, Complex.conj_natCast] using
      (Complex.conj_cpow (n : ℂ) (z - 1) harg).symm
  change (∫ η in -(1 / 2 : ℝ)..-δ, ‖mode ρ η * mode σ η‖) ≤ _
  rw [← intervalIntegral.integral_comp_neg (a := δ) (b := (1 / 2 : ℝ))]
  simp only [← hconj, ← map_mul, Complex.norm_conj]
  exact pintz_mixed_mode_tail758 ha hab (conj ρ) (conj σ) (by simpa using hρ) (by simpa using hσ)
    hδ hδmax (by simpa using hγρ) (by simpa using hγσ)

end LeanLab.LPZ2007
