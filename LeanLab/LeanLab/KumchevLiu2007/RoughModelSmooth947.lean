import LeanLab.KumchevLiu2007.Recut893Aux_k7q2
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15.
The displayed prime and semiprime model has the smoothness required by A2.2.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open Real Filter
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893 (f2Weight_eq_x4f9)

/-- On the half-line strictly above the squared cutoff, the Section 4 model
for A2.2 is smooth whenever the cutoff is greater than one. -/
theorem f2Weight_smooth_above_cutoff {z : ℝ} (hz : 1 < z) :
    ContDiffOn ℝ ⊤ (f2Weight z) (Set.Ioi (z ^ 2)) := by
  have hz0 : 0 < z := zero_lt_one.trans hz
  have hzsq : z < z ^ 2 := by
    simpa only [pow_two, mul_one] using mul_lt_mul_of_pos_left hz hz0
  have hzu (u : ℝ) (hu : u ∈ Set.Ioi (z ^ 2)) : z < u :=
    hzsq.trans hu
  have hlog : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (z ^ 2)) :=
    Real.contDiffOn_log.mono fun u hu =>
      Set.mem_compl_singleton_iff.mpr (hz0.trans (hzu u hu)).ne'
  have hratio : ContDiffOn ℝ ⊤ (fun u => (Real.log u - Real.log z) / Real.log z)
      (Set.Ioi (z ^ 2)) :=
    (hlog.sub contDiffOn_const).div_const _
  have hlogratio := hratio.log fun u hu =>
    div_ne_zero (sub_ne_zero.mpr (Real.log_lt_log hz0 (hzu u hu)).ne')
      (Real.log_pos hz).ne'
  refine (((contDiffOn_const (c := (1 : ℝ))).add hlogratio).div hlog
    (fun u hu => (Real.log_pos (hz.trans (hzu u hu))).ne')).congr ?_
  intro u hu
  exact f2Weight_eq_x4f9 hz (le_of_lt hu)

/-- For large X the smooth model is valid throughout the square window
of P0088 pages 2 and 15. -/
theorem f2Weight_smooth_on_square_window (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      ContDiffOn ℝ ⊤ (f2Weight (Task506b.z0 X B ε))
        (Set.Icc (Real.sqrt (windowY X ε) / 2) (Real.sqrt (windowY X ε))) := by
  let a : ℝ := (7 / 12 + ε / 2) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  have eP : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop _
  have eZ := (isLittleO_log_rpow_rpow_atTop (2 * B) ha).bound
    (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), eP, eZ] with X hX hP hZ
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX0 : 0 < X := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hL : 0 < Real.log X := Real.log_pos hX
  have hP0 : 0 < P := by dsimp [P]; linarith
  have hPpow : P ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num [mul_comm]
  have hYpow : Y ^ (1 / 4 : ℝ) = X ^ a := by
    dsimp [Y, windowY, a]
    rw [← Real.rpow_mul hX0.le]
    ring_nf
  have hzform : Task506b.z0 X B ε = Y ^ (1 / 4 : ℝ) / P ^ 2 := by
    change Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) = _
    rw [zpow_neg, zpow_ofNat]
    exact (div_eq_mul_inv _ _).symm
  have hz : 1 < Task506b.z0 X B ε := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hZ
    rw [hzform, lt_div_iff₀ (sq_pos_of_pos hP0), one_mul, hPpow, hYpow]
    linarith [Real.rpow_pos_of_pos hL (2 * B)]
  have hYsqrt : (Y ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = Real.sqrt Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hY.le, Real.sqrt_eq_rpow]
    norm_num
  have hP4 : (2 : ℝ) < P ^ (4 : ℕ) :=
    (by norm_num : (2 : ℝ) < (2 : ℝ) ^ (4 : ℕ)).trans_le
      (pow_le_pow_left₀ (by norm_num) hP _)
  have hzsq : Task506b.z0 X B ε ^ 2 < Real.sqrt Y / 2 := by
    rw [hzform, div_pow, hYsqrt, ← pow_mul]
    exact div_lt_div_of_pos_left (Real.sqrt_pos.mpr hY) (by norm_num) hP4
  exact (f2Weight_smooth_above_cutoff hz).mono fun u hu => hzsq.trans_le hu.1

end LeanLab.KumchevLiu2007.Task556a
