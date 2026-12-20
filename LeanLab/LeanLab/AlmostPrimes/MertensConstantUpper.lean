import LeanLab.AlmostPrimes.MertensRS320Link
import LeanLab.BS2022GRH.PortedMertens
import LeanLab.Helfgott2013.GammaFine
import LeanLab.Verifications.Top50.BitSieve

/-!
An upper bound for the constant in Rosser and Schoenfeld 1962, p. 65, displays 2.10 and 2.11.
The finite sum uses rounded positive terms of the log series. AI wrote the Lean code.
Binary Goldbach is open.
-/

namespace LeanLab.AlmostPrimes.MertensConstantUpper

open Finset Real Filter Topology
open LeanLab.AlmostPrimes.MertensRS320
open LeanLab.BS2022GRH.PortedMertens
open LeanLab.Verifications.Top50.Bits (pm prime_of_pm)

/-- Lower integer units for the magnitude of the prime log correction. -/
def primeCorrectionUnits (p : ℕ) : ℕ :=
  if (pm 20000).testBit p then
    ∑ j ∈ range (if p < 32 then 19 else 3), 10 ^ 13 / ((j + 2) * p ^ (j + 2))
  else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Kernel check of the scaled sum below 20000. -/
theorem correction_units_check :
    3157160000000 ≤ ∑ p ∈ range 20000, primeCorrectionUnits p := by
  decide +kernel

/-- Each log correction has nonpositive sign. -/
theorem primeCorrection_nonpos (p : ℕ) :
    (if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ≤ 0 := by
  by_cases hp : p.Prime
  · simp only [hp, ↓reduceIte]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hu : (1 : ℝ) / p ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 1 - 1 / p by linarith)]
  · simp [hp]

/-- A truncated log series bounds each prime correction from above. -/
theorem primeCorrection_le_units (p : ℕ) :
    (if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) ≤
      -(primeCorrectionUnits p : ℝ) / 10 ^ 13 := by
  unfold primeCorrectionUnits
  by_cases hb : (pm 20000).testBit p = true
  · have hp : p.Prime := prime_of_pm (by norm_num) hb
    simp only [hb, hp, ↓reduceIte]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    let m : ℕ := if p < 32 then 19 else 3
    have hTaylor := Mertens.HasSum_log_one_sub_one_div_prime hp
    have hNeg := hTaylor.summable.neg.sum_le_tsum (range (m + 1)) (fun j _ => by
      rw [← neg_div]
      norm_num
      positivity)
    rw [sum_neg_distrib, tsum_neg, hTaylor.tsum_eq] at hNeg
    have hPart := neg_le_neg_iff.mp hNeg
    rw [sum_range_succ'] at hPart
    have hSum :
        (∑ j ∈ range m, (-1 : ℝ) / ((↑(j + 1) + 1) * (p : ℝ) ^ (j + 1 + 1))) =
          -(∑ j ∈ range m, (1 : ℝ) / ((↑j + 2) * (p : ℝ) ^ (j + 2))) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl (fun j _ => ?_)
      have he : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
      rw [he, neg_div]
    rw [hSum] at hPart
    norm_num only [Nat.cast_zero, zero_add, pow_one, one_mul, neg_div] at hPart
    have hUnits :
        ((∑ j ∈ range m, 10 ^ 13 / ((j + 2) * p ^ (j + 2)) : ℕ) : ℝ) / 10 ^ 13 ≤
          ∑ j ∈ range m, (1 : ℝ) / ((↑j + 2) * (p : ℝ) ^ (j + 2)) := by
      rw [Nat.cast_sum, sum_div]
      refine sum_le_sum (fun j _ => ?_)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have hj := Nat.div_mul_le_self (10 ^ 13) ((j + 2) * p ^ (j + 2))
      have hcast :
          ((10 ^ 13 / ((j + 2) * p ^ (j + 2)) : ℕ) : ℝ) *
            (((j + 2) * p ^ (j + 2) : ℕ) : ℝ) ≤ ((10 ^ 13 : ℕ) : ℝ) := by exact_mod_cast hj
      norm_num at hcast ⊢
      exact hcast
    change log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) ≤
      -((∑ j ∈ range m, 10 ^ 13 / ((j + 2) * p ^ (j + 2)) : ℕ) : ℝ) / 10 ^ 13
    rw [neg_div]
    linarith
  · simpa [hb] using primeCorrection_nonpos p

/-- Absolute convergence of the prime log correction. -/
theorem primeCorrection_summable :
    Summable (fun p : ℕ => if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0) := by
  refine Summable.of_norm_bounded (((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left 2)
    (fun p => ?_)
  by_cases hp : p.Prime
  · simp only [hp, ↓reduceIte, Real.norm_eq_abs]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    set u : ℝ := 1 / p with hu
    have hu0 : 0 ≤ u := by positivity
    have huhalf : u ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
    have hden : 0 < 1 - u := by linarith
    have hn : log (1 - u) + u ≤ 0 := by linarith [log_le_sub_one_of_pos hden]
    have heq : 1 - (1 - u)⁻¹ + u = -(u ^ 2 / (1 - u)) := by
      field_simp
      ring
    have hlog := one_sub_inv_le_log_of_pos hden
    have hq : u ^ 2 / (1 - u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ hden]
      nlinarith [mul_nonneg (sq_nonneg u) (show 0 ≤ 1 - 2 * u by linarith)]
    have hmag : |log (1 - u) + u| ≤ 2 * u ^ 2 := by
      rw [abs_of_nonpos hn]
      linarith
    simpa only [hu, div_pow, one_pow] using hmag
  · simp only [hp, ↓reduceIte, norm_zero]
    positivity

/-- The lab's limit definition is the usual Euler sum for the Meissel-Mertens constant. -/
theorem B_eq_prime_correction :
    B = eulerMascheroniConstant +
      ∑' p : ℕ, if p.Prime then log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ) else 0 := by
  have h := LeanLab.BS2022GRH.PortedMertens.solution
  rw [Mertens.tsum_primes_eq_tsum_ite
    (fun p : ℕ => log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))] at h
  have heq (x : ℝ) : Nat.primesLE ⌊x⌋₊ = (range (⌊x⌋₊ + 1)).filter Nat.Prime := by
    ext p
    simp [Nat.primesLE, Nat.mem_primesBelow, and_comm]
  have hFun : MertensRS320.F = (fun x : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - log (log x)) := by
    funext x
    rw [MertensRS320.F, MertensRS320.S, heq]
  rw [← hFun] at h
  exact h.limUnder_eq

/-- The upper bound needed in the explicit Rosser and Schoenfeld comparison. -/
theorem mertensConstant_le : BLe := by
  unfold BLe
  rw [B_eq_prime_correction]
  have hneg := primeCorrection_summable.neg.sum_le_tsum (range 20000)
    (fun p _ => neg_nonneg.mpr (primeCorrection_nonpos p))
  rw [sum_neg_distrib, tsum_neg] at hneg
  have hsum := neg_le_neg_iff.mp hneg
  have hnum := sum_le_sum (fun p (_ : p ∈ range 20000) => primeCorrection_le_units p)
  rw [← sum_div, sum_neg_distrib, ← Nat.cast_sum] at hnum
  have hcert : (3157160000000 : ℝ) ≤
      ((∑ p ∈ range 20000, primeCorrectionUnits p : ℕ) : ℝ) := by exact_mod_cast correction_units_check
  have hγ := LeanLab.Helfgott2013.GammaFine.gamma_lt_fine
  linarith

/-- The prime reciprocal bound used by Dudek and Dunn, CONDITIONAL ON Dusart's theta bound. -/
theorem rsRecip_of_dusart_theta (hD : LeanLab.Common.ThetaWindow.DusartThm52k2) :
    LeanLab.AlmostPrimes.DDMain.RSRecip :=
  MertensRS320.RSRecip_of_dusart hD mertensConstant_le

end LeanLab.AlmostPrimes.MertensConstantUpper
