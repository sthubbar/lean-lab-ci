import LeanLab.LPZ2007.GrahamSharpMoebius
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
The ordinary Möbius estimate in Graham 1978, page 85.
AI wrote this Lean code. Goldbach is open.
-/

open Finset Filter
open scoped ArithmeticFunction.Moebius

namespace LeanLab.LPZ2007.SplitDensity837

/-- Finite partial summation expresses the ordinary Möbius sum via
its reciprocal partial sums. Graham 1978, page 85, displays 6 and 7. -/
theorem graham_moebius_sum_partial_summation (m : ℕ) :
    (∑ n ∈ Icc 1 m, (μ n : ℝ)) =
      (m : ℝ) * (∑ n ∈ Icc 1 m, (μ n : ℝ) / n) -
        ∑ j ∈ range m, ∑ n ∈ Icc 1 j, (μ n : ℝ) / n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0 : ℝ) < (m + 1 : ℕ) := by exact_mod_cast m.succ_pos
    rw [sum_range_succ, sum_Icc_succ_top (by omega), ih]
    rw [sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    field_simp
    ring

/-- Graham 1978, page 85, display 6 for natural logarithmic powers.
Partial summation transfers the estimate from the reciprocal weights. -/
theorem graham_moebius_sum_power_bound (k : ℕ) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |∑ n ∈ Icc 1 ⌊X⌋₊, (μ n : ℝ)| ≤ C * X / Real.log (2 * X) ^ k := by
  obtain ⟨A, Z₀, hA, hZ₀, hbase⟩ := graham_moebius_reciprocal_power_bound k
  have hlittle := (isLittleO_log_rpow_rpow_atTop (s := 1 / 2) (k + 1 : ℕ) (by norm_num)).def
    (show (0 : ℝ) < ((2 : ℝ) ^ (k + 1))⁻¹ by positivity)
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp hlittle
  let X₀ := max (max 3 (Z₀ ^ 2)) Z
  let C := A + (2 : ℝ) ^ k * A + 2
  have hX₀ : 3 ≤ X₀ := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨C, X₀, by dsimp [C]; positivity, (by norm_num : (2 : ℝ) ≤ 3).trans hX₀, ?_⟩
  intro X hX
  have hX3 := hX₀.trans hX
  have hX2 : 2 ≤ X := by linarith
  have hXP : 0 < X := by linarith
  have hXsq : Z₀ ^ 2 ≤ X := (le_max_right 3 (Z₀ ^ 2)).trans ((le_max_left _ _).trans hX)
  have hZP : 0 < Z₀ := by linarith
  have hZX : Z₀ ≤ Real.sqrt X := (Real.le_sqrt hZP.le hXP.le).mpr hXsq
  have hZX' : Z₀ ≤ X := hZX.trans (by
    calc
      Real.sqrt X = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = X := Real.rpow_one X)
  let m := ⌊X⌋₊
  let U (j : ℕ) := ∑ n ∈ Icc 1 j, (μ n : ℝ) / n
  let L := Real.log (2 * X)
  have hL : 0 < L := Real.log_pos (by linarith)
  have hmX : (m : ℝ) ≤ X := Nat.floor_le hXP.le
  have hLmono : L ≤ 2 * Real.log X := by
    dsimp [L]
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXP.ne']
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2]
  have hlogX : 1 ≤ Real.log X :=
    (Real.le_log_iff_exp_le hXP).mpr (Real.exp_one_lt_three.le.trans hX3)
  have hsmallpow : (1 + Real.log X) * L ^ k ≤ Real.sqrt X := by
    have hh := hZ X ((le_max_right _ _).trans hX)
    change ‖Real.log X ^ ((k + 1 : ℕ) : ℝ)‖ ≤ ((2 : ℝ) ^ (k + 1))⁻¹ * ‖X ^ (1 / 2 : ℝ)‖ at hh
    rw [Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ Real.log X) _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
    calc
      _ ≤ (2 * Real.log X) * (2 * Real.log X) ^ k := by gcongr; linarith
      _ = (2 : ℝ) ^ (k + 1) * Real.log X ^ (k + 1) := by rw [← pow_succ', mul_pow]
      _ ≤ (2 : ℝ) ^ (k + 1) * (((2 : ℝ) ^ (k + 1))⁻¹ * Real.sqrt X) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by field_simp
  have hU (j : ℕ) (hj : (j : ℝ) ≤ X) : |U j| ≤ 1 + Real.log X := by
    by_cases hj₀ : j = 0
    · simp [U, hj₀]
      linarith
    have hjP : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero hj₀
    have heq : (∑ n ∈ Icc 1 j, (n : ℝ)⁻¹) = (harmonic j : ℝ) := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rfl
    calc
      |U j| ≤ ∑ n ∈ Icc 1 j, |(μ n : ℝ) / n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc 1 j, (n : ℝ)⁻¹ := by
        refine sum_le_sum fun n _ => ?_
        rw [div_eq_mul_inv, abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ)⁻¹ by positivity)]
        apply mul_le_of_le_one_left (by positivity)
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
      _ = (harmonic j : ℝ) := heq
      _ ≤ 1 + Real.log j := harmonic_le_one_add_log j
      _ ≤ _ := add_le_add_right (Real.log_le_log hjP hj) 1
  let S := (range m).filter (fun j : ℕ => (j : ℝ) < Real.sqrt X)
  let T := (range m).filter (fun j : ℕ => ¬ (j : ℝ) < Real.sqrt X)
  have hS : (∑ j ∈ S, |U j|) ≤ 2 * X / L ^ k := by
    have hcard : (S.card : ℝ) ≤ Real.sqrt X + 1 := by
      have hin : S ⊆ Icc 0 ⌊Real.sqrt X⌋₊ := by
        intro j hj
        exact mem_Icc.mpr ⟨Nat.zero_le j, Nat.le_floor (mem_filter.mp hj).2.le⟩
      have hh := card_le_card hin
      rw [Nat.card_Icc, Nat.sub_zero] at hh
      have hhr : (S.card : ℝ) ≤ ⌊Real.sqrt X⌋₊ + 1 := by exact_mod_cast hh
      exact hhr.trans (add_le_add_left (Nat.floor_le (Real.sqrt_nonneg X)) 1)
    have hcard' : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
      have hsqrt : 1 ≤ Real.sqrt X := (Real.le_sqrt (by norm_num) hXP.le).mpr (by linarith)
      linarith
    have hsum : (∑ j ∈ S, |U j|) ≤ 2 * X / L ^ k := by
      calc
        _ ≤ ∑ _ ∈ S, (1 + Real.log X) := by
          refine sum_le_sum fun j hj => hU j ?_
          exact (show (j : ℝ) ≤ m by exact_mod_cast (mem_range.mp (mem_filter.mp hj).1).le).trans hmX
        _ = (S.card : ℝ) * (1 + Real.log X) := by
          simp [nsmul_eq_mul, mul_add]
        _ ≤ (2 * Real.sqrt X) * (1 + Real.log X) :=
          mul_le_mul_of_nonneg_right hcard' (by linarith)
        _ ≤ _ := by
          apply (le_div_iff₀ (pow_pos hL k)).mpr
          rw [mul_assoc]
          exact (mul_le_mul_of_nonneg_left hsmallpow (by positivity)).trans_eq (by
            rw [mul_assoc, ← sq, Real.sq_sqrt hXP.le])
    exact hsum
  have hT : (∑ j ∈ T, |U j|) ≤ ((2 : ℝ) ^ k * A) * X / L ^ k := by
    have hrow (j : ℕ) (hj : j ∈ T) : |U j| ≤ ((2 : ℝ) ^ k * A) / L ^ k := by
      have hsj : Real.sqrt X ≤ (j : ℝ) := le_of_not_gt (mem_filter.mp hj).2
      have hjP : (0 : ℝ) < j := hZP.trans_le (hZX.trans hsj)
      have hLj : 0 < Real.log (2 * (j : ℝ)) := Real.log_pos (by linarith [hZX.trans hsj])
      have hlog₂ : L ≤ 2 * Real.log (2 * (j : ℝ)) := by
        have hh := Real.log_le_log (Real.sqrt_pos.2 hXP) hsj
        rw [Real.sqrt_eq_rpow, Real.log_rpow hXP] at hh
        dsimp [L]
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXP.ne',
          Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hjP.ne']
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have he : |U j| ≤ A / Real.log (2 * (j : ℝ)) ^ k := by
        simpa [U] using hbase j (hZX.trans hsj)
      refine he.trans ((div_le_div_iff₀ (pow_pos hLj k) (pow_pos hL k)).mpr ?_)
      have hp := pow_le_pow_left₀ hL.le hlog₂ k
      rw [mul_pow] at hp
      exact (mul_le_mul_of_nonneg_left hp hA.le).trans_eq (by ring)
    have hcard : (T.card : ℝ) ≤ X := by
      have hn : T.card ≤ m := (card_filter_le _ _).trans_eq (card_range m)
      exact (show (T.card : ℝ) ≤ m by exact_mod_cast hn).trans hmX
    calc
      _ ≤ ∑ _ ∈ T, ((2 : ℝ) ^ k * A) / L ^ k := sum_le_sum hrow
      _ = (T.card : ℝ) * (((2 : ℝ) ^ k * A) / L ^ k) := by simp [nsmul_eq_mul]
      _ ≤ X * (((2 : ℝ) ^ k * A) / L ^ k) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  rw [graham_moebius_sum_partial_summation]
  change |(m : ℝ) * U m - ∑ j ∈ range m, U j| ≤ _
  have hbase_m : |U m| ≤ A / L ^ k := hbase X hZX'
  calc
    _ ≤ |(m : ℝ) * U m| + |∑ j ∈ range m, U j| := abs_sub _ _
    _ ≤ X * (A / L ^ k) + ∑ j ∈ range m, |U j| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
      exact add_le_add (mul_le_mul hmX hbase_m (abs_nonneg _) hXP.le) (abs_sum_le_sum_abs _ _)
    _ = X * (A / L ^ k) + ((∑ j ∈ S, |U j|) + ∑ j ∈ T, |U j|) := by
      rw [sum_filter_add_sum_filter_not]
    _ ≤ _ := by
      calc
        _ ≤ X * (A / L ^ k) + (2 * X / L ^ k + ((2 : ℝ) ^ k * A) * X / L ^ k) := by
          gcongr
        _ = _ := by dsimp [C, L]; ring

end LeanLab.LPZ2007.SplitDensity837
