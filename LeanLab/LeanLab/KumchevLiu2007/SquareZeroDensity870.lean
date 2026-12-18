import LeanLab.KumchevLiu2007.ThetaZeroDensity749

/-!
The logarithmic saving from the zero-density and zero-free bounds when
estimating the square energy in Liu and Zhan 1997, Lemma 5.1.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter
open scoped Classical

theorem square_zero_weighted_density_log_saving (A d η c : ℝ) (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, ∀ (Z : Finset ℂ) (m : ℂ → ℕ),
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ (3 / 4 : ℝ)) →
      (∀ v : ℝ, 0 ≤ v →
        (∑ ρ ∈ Z.filter (fun ρ => (1 - ρ.re) * Real.log y ≤ v), (m ρ : ℝ)) ≤
          Real.log y ^ d * Real.exp ((1 - η) * v)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  have hsmall := (isLittleO_exp_neg_mul_rpow_atTop (mul_pos hη hc) (-4 * (A + d + 1))).bound
    (show 0 < 1 / (2 * Real.exp 1) by positivity)
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually hsmall, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    Filter.eventually_gt_atTop (1 : ℝ)] with y hs h1 hy
  intro Z m hstrip hcount
  let L := Real.log y
  let x (ρ : ℂ) := (1 - ρ.re) * L
  let t := L ^ (1 / 4 : ℝ)
  have hL : 0 < L := Real.log_pos hy
  have ht : 0 < t := Real.rpow_pos_of_pos hL _
  have hg : 0 ≤ c / L ^ (3 / 4 : ℝ) * L := by positivity
  have hspan (ρ : ℂ) (hρ : ρ ∈ Z) : c / L ^ (3 / 4 : ℝ) * L ≤ x ρ ∧ x ρ ≤ L := by
    obtain ⟨hlo, hhi⟩ := hstrip ρ hρ
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hL.le,
      mul_le_of_le_one_left hL.le (by linarith)⟩
  have hraw := Split1122A12Corr.weighted_zero_density_sum Z x (fun ρ => (m ρ : ℝ))
    hg hL.le (Real.rpow_nonneg hL.le d) hη.le (fun _ _ => Nat.cast_nonneg _) hspan hcount
  have hpow (ρ : ℂ) : y ^ (ρ.re - 1) = Real.exp (-x ρ) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < y)]
    congr 1
    dsimp only [x, L]
    ring
  simp only [hpow]
  apply hraw.trans
  change ‖Real.exp (-(η * c) * t)‖ ≤ 1 / (2 * Real.exp 1) * ‖t ^ (-4 * (A + d + 1))‖ at hs
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)] at hs
  have htPow : t ^ (-4 * (A + d + 1)) = L ^ (-(A + d + 1)) := by
    dsimp only [t]
    rw [← Real.rpow_mul hL.le]
    congr 1
    ring
  rw [htPow] at hs
  have hprod : L ^ (3 / 4 : ℝ) * t = L := by
    dsimp only [t]
    rw [← Real.rpow_add hL, show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Real.rpow_one]
  have he : 1 - η * (c / L ^ (3 / 4 : ℝ) * L) = 1 + (-(η * c) * t) := by
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hL (3 / 4 : ℝ))]
    nlinarith only [congrArg (fun y : ℝ => η * c * y) hprod]
  rw [he, Real.exp_add]
  change 1 ≤ L at h1
  calc
    _ ≤ (2 * L) * L ^ d * (Real.exp 1 * (1 / (2 * Real.exp 1) * L ^ (-(A + d + 1)))) := by
      refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hL.le _)
    _ = L * L ^ d * L ^ (-(A + d + 1)) := by field_simp
    _ = _ := by
      conv_lhs => lhs; lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring

end LeanLab.KumchevLiu2007.BlockSplit628
