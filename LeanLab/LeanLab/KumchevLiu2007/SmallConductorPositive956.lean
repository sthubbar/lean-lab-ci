import LeanLab.KumchevLiu2007.P10Density916
import LeanLab.KumchevLiu2007.SPLIT_P10_vonMangoldt_energy
import LeanLab.KumchevLiu2007.P15ZeroCount947
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916

open Filter
open scoped Classical

/-- LEAF: EASY. Davenport chapter 16 pages 101 and 102 and Ramachandra
page 170 Remark 1. The total count supplies the density bound through
threshold seven twelfths, even without a conductor restriction. -/
theorem leaf_positive_total_count956 :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z →
        ∀ σ : ℝ, σ ≤ 7 / 12 →
          (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter
              (fun ρ => 0 ≤ ρ.im), (mult χ ρ : ℝ)) ≤
            D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
              ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨C, hC, hCount⟩ := LeanLab.KumchevLiu2007.Task556a.p15_L_zero_count
  refine ⟨C * Real.log 2 ^ (1 - 22 : ℝ), by positivity, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hTqT : T ≤ (q : ℝ) * T := le_mul_of_one_le_left (by linarith) hq
  have hqT : 2 ≤ (q : ℝ) * T := hT.trans hTqT
  let L := Real.log ((q : ℝ) * T)
  let R := ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hqT
  have hL0 : 0 ≤ L := (Real.log_nonneg (by norm_num)).trans hL
  have hTR : T ≤ R := hTqT.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ (q : ℝ) * T)
      (by linarith : (1 : ℝ) ≤ (12 / 5) * (1 - σ)))
  have hLog : L ≤ Real.log 2 ^ (1 - 22 : ℝ) * L ^ (22 : ℝ) := by
    simpa only [Real.rpow_one] using log_power_le_with_constant hL (by norm_num : (1 : ℝ) ≤ 22)
  have hLogUpper : 0 ≤ Real.log 2 ^ (1 - 22 : ℝ) * L ^ (22 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _) (Real.rpow_nonneg hL0 _)
  let S := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => 0 ≤ ρ.im)
  have hS : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  calc
    (∑ ρ ∈ S, (mult χ ρ : ℝ)) ≤ C * T * L :=
      hCount q χ hχ T hT S (fun ρ hρ => (hZ ρ).mp (hS hρ))
    _ = C * (L * T) := by ring
    _ ≤ C * ((Real.log 2 ^ (1 - 22 : ℝ) * L ^ (22 : ℝ)) * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hLog hTR (by linarith) hLogUpper) hC.le
    _ = (C * Real.log 2 ^ (1 - 22 : ℝ)) * (L ^ (22 : ℝ) * R) := by ring

/-- LEAF: EASY. The total count from Davenport chapter 16 page 101 is too
large to give the bound of Ramachandra page 170 at conductor one and
threshold three quarters by comparison of the two majorants alone. -/
theorem leaf_positive_total_count_insufficient956 (D : ℝ) :
    ∀ᶠ T : ℝ in atTop,
      D * (Real.log T ^ (22 : ℝ) * T ^ (3 / 5 : ℝ)) < T * Real.log T := by
  have hLittle := ((isLittleO_log_rpow_rpow_atTop (21 : ℝ)
    (show 0 < (2 / 5 : ℝ) by norm_num)).const_mul_left D).bound
      (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [hLittle, eventually_gt_atTop (1 : ℝ)] with T hSmall hT
  have hT0 : 0 < T := by linarith
  have hPower : 0 < T ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hT0 _
  have hLoss : D * Real.log T ^ (21 : ℝ) < T ^ (2 / 5 : ℝ) := by
    rw [Real.norm_of_nonneg hPower.le] at hSmall
    calc
      D * Real.log T ^ (21 : ℝ) ≤ ‖D * Real.log T ^ (21 : ℝ)‖ := Real.le_norm_self _
      _ ≤ (1 / 2) * T ^ (2 / 5 : ℝ) := hSmall
      _ < _ := by linarith
  have hLog : 0 < Real.log T := Real.log_pos hT
  have hmul := mul_lt_mul_of_pos_right hLoss
    (mul_pos hLog (Real.rpow_pos_of_pos hT0 (3 / 5 : ℝ)))
  calc
    D * (Real.log T ^ (22 : ℝ) * T ^ (3 / 5 : ℝ)) =
        (D * Real.log T ^ (21 : ℝ)) * (Real.log T * T ^ (3 / 5 : ℝ)) := by
      rw [show (22 : ℝ) = 21 + 1 by norm_num, Real.rpow_add hLog, Real.rpow_one]
      ring
    _ < T ^ (2 / 5 : ℝ) * (Real.log T * T ^ (3 / 5 : ℝ)) := hmul
    _ = T * Real.log T := by
      rw [mul_left_comm, ← Real.rpow_add hT0,
        show (2 / 5 : ℝ) + 3 / 5 = 1 by norm_num, Real.rpow_one, mul_comm]

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Task916
