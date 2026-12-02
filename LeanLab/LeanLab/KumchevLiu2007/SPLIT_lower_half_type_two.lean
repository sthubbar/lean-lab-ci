/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_differencing
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_pair_energy
import LeanLab.KumchevLiu2007.SPLIT_lower_half_type_two_rational_saving

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD LeanLab.PNTPort.Vinogradov
open scoped BigOperators Topology Classical

/-- P0088 page 10 Lemma 3.2 in the form used in
Cases 2 and 3 on pages 11 and 12. Regroup the dyadic bilinear sum by its
product n. The first coefficient has modulus at most one and the second
is bounded by the divisor count. -/
theorem lower_half_type_two (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 3 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am bk : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ 1) →
        (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ)) →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
              am m * bk (n / m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨C, hC, hDiff⟩ := lower_half_type_two_differencing
  let D : ℝ := C * ((2 : ℝ) ^ (87 : ℕ) + 2) + 1
  refine ⟨4 * A + 84, by linarith, fun B hB => ⟨D, 3, by dsimp [D]; positivity, le_rfl, ?_⟩⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am bk ha hb M hM hMV
  let L := Real.log x
  let P := L ^ B
  let R := Real.sqrt x
  let Q := L ^ (-(2 * A + 32))
  let N := ⌊100 * y * M / R⌋₊
  let K := 10 * R / M
  let W := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2 * G K (α * n)
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx)
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := Real.sqrt_pos.2 hx0
  have hR2 : R ^ 2 = x := Real.sq_sqrt hx0.le
  have hy : 0 < y := hR0.trans_le hxy
  have hB0 : 0 ≤ B := by linarith
  have hP : 1 ≤ P := Real.one_le_rpow hL1 hB0
  have hP0 : 0 < P := by linarith
  have hM1 : 1 ≤ M := hP.trans hM
  have hM0 : 0 < M := by linarith
  have hMwide : M ≤ y / R := hMV.trans (div_le_self (by positivity) hP)
  have hPsmall : 1 / P ≤ Q := by
    dsimp only [P, Q]
    rw [one_div, ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hMp : M * R ≤ y * (1 / P) := by
    have h := (le_div_iff₀ hP0).mp hMV
    have hh := (le_div_iff₀ hR0).mp h
    calc
      M * R = (M * P * R) / P := by field_simp
      _ ≤ y * (1 / P) := by rw [mul_one_div]; gcongr
  have hMp' : (M * R) ^ 2 ≤ y ^ 2 * Q := calc
    _ ≤ (y * (1 / P)) ^ 2 := pow_le_pow_left₀ (by positivity) hMp 2
    _ = y ^ 2 * ((1 / P) * (1 / P)) := by ring
    _ ≤ y ^ 2 * (1 * Q) := by
      have hPinv : 1 / P ≤ 1 := (div_le_iff₀ hP0).mpr (by simpa using hP)
      gcongr
    _ = _ := by ring
  have hDiag₁ : M ^ 2 * y ^ 2 * x ≤ y ^ 4 * Q := by
    rw [← hR2]
    calc
      _ = y ^ 2 * (M * R) ^ 2 := by ring
      _ ≤ y ^ 2 * (y ^ 2 * Q) := by gcongr
      _ = _ := by ring
  have hDiag₂ : y ^ 4 / M ≤ y ^ 4 * Q := by
    rw [div_eq_mul_one_div]
    have hPM : 1 / M ≤ 1 / P := div_le_div_of_nonneg_left (by norm_num) hP0 hM
    exact mul_le_mul_of_nonneg_left (hPM.trans hPsmall) (by positivity)
  have hW : W ≤ (2 : ℝ) ^ (87 : ℕ) * y * Q := by
    apply (type_two_rational_saving x y M B hx hxy hyx hB0 hM hMV hqL hqU hcop hα.le).trans
    have hh : L ^ (8 - B / 2) ≤ Q :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    gcongr
  have hPair := type_two_pair_energy x y M α hx hy.le am bk ha
  dsimp only at hPair
  have hPairSq := pow_le_pow_left₀
    (by exact intervalIntegral.integral_nonneg (by linarith : x ≤ 2 * x) (fun _ _ => sq_nonneg _))
    hPair 2
  have hMain := hPairSq.trans (hDiff x y M α hx hxy hyx hM1 hMwide bk hb)
  have hMax : M ^ 2 * y ^ 2 * x + y ^ 4 / M + y ^ 3 * W ≤
      ((2 : ℝ) ^ (87 : ℕ) + 2) * (y ^ 4 * Q) := by
    calc
      _ ≤ y ^ 4 * Q + y ^ 4 * Q + y ^ 3 * ((2 : ℝ) ^ (87 : ℕ) * y * Q) :=
        add_le_add (add_le_add hDiag₁ hDiag₂) (mul_le_mul_of_nonneg_left hW (by positivity))
      _ = _ := by ring
  apply le_of_sq_le_sq _ (by positivity)
  refine hMain.trans ?_
  change C * L ^ (32 : ℕ) * (M ^ 2 * y ^ 2 * x + y ^ 4 / M + y ^ 3 * W) ≤ _
  calc
    _ ≤ C * L ^ (32 : ℕ) * (((2 : ℝ) ^ (87 : ℕ) + 2) * (y ^ 4 * Q)) :=
      mul_le_mul_of_nonneg_left hMax (by positivity)
    _ = C * ((2 : ℝ) ^ (87 : ℕ) + 2) * (y ^ 4 / L ^ (2 * A)) := by
      have hLQ : L ^ (32 : ℕ) * Q = 1 / L ^ (2 * A) := by
        dsimp only [Q]
        rw [← Real.rpow_natCast, ← Real.rpow_add hL0]
        norm_num only [Nat.cast_ofNat]
        rw [show (32 : ℝ) + -(2 * A + 32) = -(2 * A) by ring,
          Real.rpow_neg hL0.le, one_div]
      rw [show C * L ^ (32 : ℕ) * (((2 : ℝ) ^ (87 : ℕ) + 2) * (y ^ 4 * Q)) =
        C * ((2 : ℝ) ^ (87 : ℕ) + 2) * (y ^ 4 * (L ^ (32 : ℕ) * Q)) by ring, hLQ]
      ring
    _ ≤ D ^ 2 * (y ^ 4 / L ^ (2 * A)) :=
      mul_le_mul_of_nonneg_right (by dsimp [D]; nlinarith [sq_nonneg (C * ((2 : ℝ) ^ (87 : ℕ) + 2))])
        (by positivity)
    _ = _ := by
      change D ^ 2 * (y ^ 4 / L ^ (2 * A)) = (D * y ^ 2 / L ^ A) ^ 2
      rw [div_pow, mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hL0.le]
      norm_num only [Nat.cast_ofNat]
      rw [show A * 2 = 2 * A by ring]
      ring

end LeanLab.KumchevLiu2007.BlockSplit628
