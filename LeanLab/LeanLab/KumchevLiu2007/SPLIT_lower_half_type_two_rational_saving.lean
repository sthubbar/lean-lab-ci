/-
Kumchev and Liu 2007, arXiv 0801.0130.
Liu and Zhan 1997, On a theorem of Hua, Archiv der Mathematik 69.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_weighted_rational_count

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.Vinogradov
open scoped BigOperators

/-- Liu and Zhan 1997 page 383 after display 12. In the parameters of
P0088 page 10 Lemma 3.2 the weighted reciprocal phase count saves the
square root of the prescribed logarithmic factor, up to log to eight. -/
theorem type_two_rational_saving (x y M B : ℝ) (hx : 3 ≤ x)
    (hxy : Real.sqrt x ≤ y) (hyx : y ≤ x) (hB : 0 ≤ B)
    (hM : Real.log x ^ B ≤ M) (hMV : M ≤ y / Real.sqrt x / Real.log x ^ B)
    {q : ℕ} (hqL : Real.log x ^ B ≤ q) (hqU : (q : ℝ) ≤ y / Real.log x ^ B)
    {a : ℤ} (hcop : IsCoprime a (q : ℤ)) {α : ℝ} (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    let N := ⌊100 * y * M / Real.sqrt x⌋₊
    let K := 10 * Real.sqrt x / M
    (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G K (α * n)) ≤
      (2 : ℝ) ^ (87 : ℕ) * y * Real.log x ^ (8 - B / 2) := by
  dsimp only
  let R := Real.sqrt x
  let L := Real.log x
  let P := L ^ B
  let N := ⌊100 * y * M / R⌋₊
  let K := 10 * R / M
  let W := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G K (α * n)
  change W ≤ (2 : ℝ) ^ (87 : ℕ) * y * L ^ (8 - B / 2)
  have hx0 : 0 < x := by linarith
  have hR : 0 < R := Real.sqrt_pos.2 hx0
  have hR2 : R ^ 2 = x := Real.sq_sqrt hx0.le
  have hy : 0 < y := hR.trans_le hxy
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL0 : 0 < L := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hL hB
  have hP0 : 0 < P := by linarith
  have hM0 : 0 < M := hP0.trans_le hM
  have hq0 : 0 < (q : ℝ) := hP0.trans_le hqL
  have hq1 : 1 ≤ q := by exact_mod_cast (show (1 : ℝ) ≤ q from hP.trans hqL)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hN₀ : (N : ℝ) ≤ 100 * y * M / R :=
    Nat.floor_le (by positivity)
  have hN1 : 3 ≤ N := by
    apply Nat.le_floor
    rw [Nat.cast_ofNat, le_div_iff₀ hR]
    have hh : R ≤ y * M := hxy.trans (by simpa using mul_le_mul_of_nonneg_left (hP.trans hM) hy.le)
    linarith
  have hlogN : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < N by omega))).mpr
      (Real.exp_one_lt_three.le.trans (by exact_mod_cast hN1))
  have hMP : M * P ≤ y / R := (le_div_iff₀ hP0).mp hMV
  have hMR : M * P ≤ R := hMP.trans ((div_le_iff₀ hR).2 (by nlinarith [hyx]))
  have hN : (N : ℝ) ≤ 100 * y / P := by
    apply hN₀.trans
    apply (div_le_div_iff₀ hR hP0).2
    calc
      100 * y * M * P = 100 * y * (M * P) := by ring
      _ ≤ 100 * y * R := by gcongr
  have hNwide : (N : ℝ) ≤ 100 * x :=
    hN.trans ((div_le_self (by positivity) hP).trans (by gcongr))
  have hNlog : Real.log (N : ℝ) ≤ 100 * L := by
    have hh := Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) hNwide
    rw [Real.log_mul (by norm_num : (100 : ℝ) ≠ 0) hx0.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 100)]
  have hKwide : K ≤ 10 * y / P := by
    dsimp only [K]
    apply (div_le_div_iff₀ hM0 hP0).2
    gcongr
  have hNK : (N : ℝ) * K ≤ 1000 * y := by
    apply (mul_le_mul_of_nonneg_right hN₀ hK).trans_eq
    dsimp only [K]
    field_simp
    ring
  have hNKq : (N : ℝ) * K / q ≤ 1000 * y / P :=
    (div_le_div_of_nonneg_right hNK hq0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hP0 hqL)
  have hqX : (q : ℝ) ≤ x := hqU.trans ((div_le_self hy.le hP).trans hyx)
  have hqlog : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  have hqlog2 : 1 + Real.log (q : ℝ) ≤ 2 * L := by
    linarith [Real.log_le_log hq0 hqX]
  have hZ : ((N : ℝ) / q + 1) * (4 * K + q * (1 + Real.log q)) ≤ 4300 * (y / P) * L := by
    have hEq :
        ((N : ℝ) / q + 1) * (4 * K + q * (1 + Real.log q)) =
          4 * ((N : ℝ) * K / q) + 4 * K + N * (1 + Real.log q) + q * (1 + Real.log q) := by
      field_simp
      ring
    rw [hEq]
    have hNL : (N : ℝ) * (1 + Real.log q) ≤ (100 * y / P) * (2 * L) := by gcongr
    have hqL' : (q : ℝ) * (1 + Real.log q) ≤ (y / P) * (2 * L) := by gcongr
    have hYL : y / P ≤ (y / P) * L := by
      simpa using mul_le_mul_of_nonneg_left hL (div_nonneg hy.le hP0.le)
    calc
      _ ≤ 4 * (1000 * y / P) + 4 * (10 * y / P) + (100 * y / P) * (2 * L) +
          (y / P) * (2 * L) := by gcongr
      _ = 4040 * (y / P) + 202 * ((y / P) * L) := by ring
      _ ≤ _ := by linarith
  have hZ0 : 0 ≤ ((N : ℝ) / q + 1) * (4 * K + q * (1 + Real.log q)) := by positivity
  have hNlog0 : 0 ≤ Real.log (N : ℝ) := by linarith
  have hmain := weighted_rational_count_sq N hlogN K hK hq1 hcop hα
  have hW : W ^ 2 ≤ (2 : ℝ) ^ (174 : ℕ) * y ^ 2 * L ^ (16 : ℕ) / P := calc
    _ ≤ (2 : ℝ) ^ (15 : ℕ) * Real.log (N : ℝ) ^ (15 : ℕ) * ((N : ℝ) * K) *
        (((N : ℝ) / q + 1) * (4 * K + q * (1 + Real.log q))) := by
      refine hmain.trans_eq ?_
      ring
    _ ≤ (2 : ℝ) ^ (15 : ℕ) * (100 * L) ^ (15 : ℕ) * (1000 * y) * (4300 * (y / P) * L) := by
      gcongr
    _ = ((2 : ℝ) ^ (15 : ℕ) * 100 ^ (15 : ℕ) * 1000 * 4300) *
          (y ^ 2 * L ^ (16 : ℕ) / P) := by ring
    _ ≤ (2 : ℝ) ^ (174 : ℕ) * (y ^ 2 * L ^ (16 : ℕ) / P) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = _ := by ring
  have hE :
      ((2 : ℝ) ^ (87 : ℕ) * y * L ^ (8 - B / 2)) ^ 2 =
        (2 : ℝ) ^ (174 : ℕ) * y ^ 2 * L ^ (16 : ℕ) / P := by
    rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hL0.le]
    norm_num only [Nat.cast_ofNat]
    rw [show (8 - B / 2) * 2 = 16 - B by ring, Real.rpow_sub hL0, Real.rpow_ofNat]
    dsimp only [P]
    ring
  exact le_of_sq_le_sq (hW.trans_eq hE.symm) (by positivity)

end LeanLab.KumchevLiu2007.BlockSplit628
