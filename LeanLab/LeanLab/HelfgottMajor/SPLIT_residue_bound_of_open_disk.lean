import LeanLab.HelfgottMajor.SPLIT_residue_open_disk_nonvanishing_of_critical_line
import LeanLab.HelfgottMajor.SPLIT_landau_residue_open_disk
import LeanLab.HelfgottMajor.SPLIT_residue_log_derivative_bound
import LeanLab.HelfgottMajor.Residue123

/-!
The residue bound from the local nonvanishing used on page 36.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor
open Real SplitGaussian123

/-- LEAF. Class MEDIUM. P0014 pages 36 and 37, displays 4.17 to 4.23.
The residue bound follows from nonvanishing on the open Landau disk.
The finite critical line check in Lemma 4.2 supplies this local hypothesis. -/
theorem residue_bound_of_open_disk {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hzero : ∀ z ∈ Metric.ball (9 / 8 : ℂ) (5 / 8), DirichletCharacter.LFunction χ z ≠ 0) :
    ‖((log (2 * π / q) + eulerMascheroniConstant : ℝ) : ℂ) -
      deriv (DirichletCharacter.LFunction χ) 1 / DirichletCharacter.LFunction χ 1‖ ≤
      3 * log q + 15.289 := by
  let L := DirichletCharacter.LFunction χ
  let M := ⨆ n : ℕ, ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖
  let B := 2 * √3 * √M
  let Z := ‖riemannZeta (9 / 4)‖ / ‖riemannZeta (9 / 8)‖
  have hχ₁ := Residue123.ne_one_of_isPrimitive χ hχ hq
  have hM : 0 < M := zero_lt_one.trans_le (Residue123.one_le_charSumMax χ hχ₁)
  have hB : 0 < B := by dsimp [B]; positivity
  have hZ1 : 0 < ‖riemannZeta (9 / 4)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hZ2 : 0 < ‖riemannZeta (9 / 8)‖ :=
    norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by norm_num))
  have hlow : Z ≤ ‖L (9 / 8)‖ := Residue123.euler_lower_bound χ
  have hZ : 0 < Z := div_pos hZ1 hZ2
  have hlandau := landau_residue_open_disk L (DirichletCharacter.differentiable_LFunction hχ₁)
    B hzero (fun z hz => Residue123.strip_bound_4_19 χ hχ hq z (Metric.ball_subset_closedBall hz))
  have hlog : log (B / ‖L (9 / 8)‖) ≤ log (B / Z) :=
    log_le_log (div_pos hB (hZ.trans_le hlow)) (div_le_div_of_nonneg_left hB.le hZ hlow)
  have hsplit : log (B / Z) =
      log (2 * √3 * (‖riemannZeta (9 / 8)‖ / ‖riemannZeta (9 / 4)‖)) +
        (1 / 2 : ℝ) * log M := by
    have heq : B / Z = (2 * √3 * (‖riemannZeta (9 / 8)‖ / ‖riemannZeta (9 / 4)‖)) * √M := by
      dsimp [B, Z]
      field_simp
    rw [heq, log_mul (by positivity) (by positivity), log_sqrt hM.le]
    ring
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hMlog : log M ≤ (4 / 5 : ℝ) * log q := by
    calc
      log M ≤ log ((q : ℝ) ^ (4 / 5 : ℝ)) :=
        log_le_log hM (Residue123.charSumMax_le χ hχ hq)
      _ = _ := log_rpow hq0 _
  have hquot : ‖deriv L 1 / L 1‖ ≤ 2 * log q + 15.07017 := by
    rw [hsplit] at hlog
    linarith only [hlandau, hlog, hMlog, Residue123.constant_c_le]
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast three_le_conductor χ hχ hq
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  change |log (2 * π / q) + eulerMascheroniConstant| + ‖deriv L 1 / L 1‖ ≤ _
  linarith only [hquot, log_two_pi_div_add_gamma_abs_le (q : ℝ) hq3, page37_constant_budget]

/-- The finite critical line premise gives the exact sealed residue conclusion. -/
example {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : q ≠ 1)
    (hzeros : ∀ s : ℂ, DirichletCharacter.LFunction χ s = 0 → 0 < s.re → s.re < 1 →
      |s.im| ≤ 5 / 8 → s.re = 1 / 2) :
    type_of% (SplitGaussian123.residue_log_derivative_bound χ hχ hq) :=
  residue_bound_of_open_disk χ hχ hq
    (residue_open_disk_nonvanishing_of_critical_line χ hχ hq hzeros)

end LeanLab.HelfgottMajor
