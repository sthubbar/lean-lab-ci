/-
Refutation of `leaf_sing_sum_log` in
`Perelli1996/SPLIT_theorem2_logarithmic_window.lean`, exact sealed type.
The leaf allows every height `0 < H`: with `F = X`, an even natural `N` and
`0 < H <= min 1/2 (1/(2 C log N))`, the window is the singleton `{N}`, the
left side is `|Sing N| >= 1`, while the right side is at most `1/2`.
-/
import LeanLab.Perelli1996.SPLIT_theorem2_logarithmic_window
import LeanLab.Perelli1996.Sing

namespace LeanLab.Perelli1996.FALSEleaf_sing_sum_log_k7q2

open Finset Real Polynomial
open LeanLab.Perelli1996

theorem not_leaf_sing_sum_log :
    ¬ (type_of% @LeanLab.Perelli1996.LogarithmicWindows.leaf_sing_sum_log) := by
  intro h
  have hadm : Admissible (X : ℤ[X]) := by
    refine ⟨by simp, by simp⟩
  obtain ⟨C, N₀, hC, hN₀, hb⟩ := h X hadm
  set n : ℕ := 2 * (⌈N₀⌉₊ + 1) with hn
  have hnN₀ : N₀ ≤ (n : ℝ) := by
    have h1 : N₀ ≤ (⌈N₀⌉₊ : ℝ) := Nat.le_ceil N₀
    have h2 : (⌈N₀⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by
      rw [hn]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) ⌈N₀⌉₊]
    linarith
  have hn3 : (3 : ℝ) ≤ n := le_trans hN₀ hnN₀
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  set H : ℝ := min (1 / 2) (1 / (2 * C * Real.log n)) with hH
  have hHpos : 0 < H := lt_min (by norm_num) (by positivity)
  have hHhalf : H ≤ 1 / 2 := min_le_left _ _
  have hdeg : ((X : ℤ[X]).natDegree : ℝ) = 1 := by simp
  have hpow : (n : ℝ) ^ (1 / ((X : ℤ[X]).natDegree : ℝ)) = n := by
    rw [hdeg]; simp
  have hHle : H ≤ (n : ℝ) ^ (1 / ((X : ℤ[X]).natDegree : ℝ)) := by
    rw [hpow]; linarith
  have key := hb n H hnN₀ hHpos hHle
  have hwin : win X (n : ℝ) H = {n} := by
    unfold win
    rw [hpow, Nat.ceil_natCast]
    have hfl : ⌊(n : ℝ) + H⌋₊ = n := by
      rw [Nat.floor_eq_iff (by positivity)]
      constructor <;> linarith
    rw [hfl, Finset.Icc_self]
  rw [hwin, Finset.sum_singleton] at key
  have hFv : (Fv X n).toNat = n := by simp [Fv]
  rw [hFv] at key
  have heven : Even n := ⟨⌈N₀⌉₊ + 1, by rw [hn]; ring⟩
  have hn0 : n ≠ 0 := by rw [hn]; omega
  have hsing : 1 ≤ |Sing n| := le_trans (one_le_sing heven hn0) (le_abs_self _)
  have hrhs : C * H * Real.log n ≤ 1 / 2 := by
    have h1 : H ≤ 1 / (2 * C * Real.log n) := min_le_right _ _
    have h2 : C * H * Real.log n ≤ C * (1 / (2 * C * Real.log n)) * Real.log n := by
      have := mul_le_mul_of_nonneg_left h1 hC.le
      exact mul_le_mul_of_nonneg_right this hlog.le
    have h3 : C * (1 / (2 * C * Real.log n)) * Real.log n = 1 / 2 := by
      field_simp
    linarith
  linarith

end LeanLab.Perelli1996.FALSEleaf_sing_sum_log_k7q2
