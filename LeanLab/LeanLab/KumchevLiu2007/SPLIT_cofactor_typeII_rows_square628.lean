/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIIFiniteBound628
import LeanLab.KumchevLiu2007.CofactorWeightedResidues628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators

open LeanLab.PNTPort.Vinogradov

/-- P0088 page 10 Lemma 3.2 and display 41. Square the phase rows,
difference the first factor and bound the grouped geometric sum.
Liu and Zhan 1997 pages 382 and 383. -/
theorem cofactor_typeII_rows_square628 (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        (∑ r ∈ Finset.Icc 1 ⌊H / (2 * Real.sqrt x * R)⌋₊,
          ∑ n ∈ Finset.Icc 1 ⌊Real.sqrt (3 * x) / R⌋₊,
            ‖cofactorTypeIIRow (⌊Real.sqrt (3 * x)⌋₊ + 1) x H α R r n‖ ^ 2) ≤
          C * H ^ 3 / Real.log x ^ A := by
  let K : ℝ := 240 * (2 : ℝ) ^ (16 : ℕ)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨2 * (2 * A + 17), by positivity, ?_⟩
  intro B hB
  have hB0 : 0 ≤ B / 2 := by linarith
  have hBA : A ≤ B := by linarith
  refine ⟨3 + 56 * Real.sqrt K, Real.exp 2, by positivity, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (2 : ℝ)]
  intro x H hx hsH hHx α q a hcop hqlo hqhi hα R hRlo hRhi
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hs := Real.sqrt_pos.2 hx0
  have hH : 0 ≤ H := hs.le.trans hsH
  let L := Real.log x
  let L' := Real.log (4 * x)
  have hL : 2 ≤ L := (Real.le_log_iff_exp_le hx0).2 hx
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hlogs : L ≤ L' ∧ L' ≤ L ^ 2 := by
    have h4 : (0 : ℝ) ≤ Real.log 4 ∧ Real.log 4 ≤ 2 := by
      refine ⟨Real.log_nonneg (by norm_num), ?_⟩
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    dsimp [L']
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hx0.ne']
    change L ≤ Real.log 4 + L ∧ Real.log 4 + L ≤ L ^ 2
    constructor
    · linarith [h4.1]
    · nlinarith [h4.2, mul_nonneg (show 0 ≤ L - 2 by linarith) hL0.le]
  have hL'1 : 1 ≤ L' := hL1.trans hlogs.1
  have hL'0 : 0 < L' := hL0.trans_le hlogs.1
  have hLpow : L' ^ (B / 2) ≤ L ^ B := by
    refine (Real.rpow_le_rpow hL'0.le hlogs.2 hB0).trans_eq ?_
    rw [← Real.rpow_natCast_mul hL0.le]
    congr 1
    push_cast
    ring
  have hLp : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hL'p : 0 < L' ^ (B / 2) := Real.rpow_pos_of_pos hL'0 _
  have hR : 1 ≤ R := (Real.one_le_rpow hL1 (by linarith)).trans hRlo
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hsmall : R * L ^ B ≤ Real.sqrt x := by
    refine ((le_div_iff₀ hLp).1 hRhi).trans ?_
    rw [div_le_iff₀ hs, ← pow_two, Real.sq_sqrt hx0.le]
    exact hHx
  let N := ⌊2 * H * R / Real.sqrt x⌋₊
  have hN' : (N : ℝ) ≤ 2 * H / L ^ B := by
    refine (Nat.floor_le (by positivity : 0 ≤ 2 * H * R / Real.sqrt x)).trans ?_
    apply (le_div_iff₀ hLp).2
    calc
      _ = 2 * H * ((R * L ^ B) / Real.sqrt x) := by ring
      _ ≤ 2 * H * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs).2 hsmall) (by positivity)
      _ = _ := mul_one _
  have hN : (N : ℝ) ≤ 4 * H / L' ^ (B / 2) := by
    refine hN'.trans ?_
    exact (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * H) hL'p hLpow).trans
      (div_le_div_of_nonneg_right (by linarith) hL'p.le)
  have hqhi' : (q : ℝ) ≤ 4 * H / L' ^ (B / 2) := by
    refine hqhi.trans ?_
    exact (div_le_div_of_nonneg_left hH hL'p hLpow).trans
      (div_le_div_of_nonneg_right (by linarith) hL'p.le)
  let S := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (2 : ℕ) * G (4 * H / n) (α * (2 * n))
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (G_nonneg (by positivity) _))
  have hS2 : S ^ 2 ≤ K * (4 * H) ^ 2 / (L' ^ A) ^ 2 :=
    cofactor_weighted_reciprocal_residue_saving 2 N q a A (B / 2) (4 * x) (4 * H) α hA.le
      (by norm_num; linarith) hL'1 (by positivity) (by linarith) hN (hLpow.trans hqlo) hqhi' hcop hα.le
  have hS : S ≤ Real.sqrt K * (4 * H / L ^ A) := by
    have hh : S ≤ Real.sqrt K * (4 * H / L' ^ A) := by
      apply (sq_le_sq₀ hS0 (by positivity)).1
      rw [mul_pow, Real.sq_sqrt hK.le, div_pow, ← mul_div_assoc]
      exact hS2
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 _)
      (Real.rpow_le_rpow hL0.le hlogs.1 hA.le)
  have hdiagonal : 3 * H ^ 3 / R ≤ 3 * H ^ 3 / L ^ A :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 _)
      ((Real.rpow_le_rpow_of_exponent_le hL1 hBA).trans hRlo)
  calc
    _ ≤ 3 * H ^ 3 / R + 14 * H ^ 2 * S :=
      cofactor_typeII_rows_finite_bound _ x H α R hx0 hH hR
    _ ≤ 3 * H ^ 3 / L ^ A + 14 * H ^ 2 * (Real.sqrt K * (4 * H / L ^ A)) :=
      add_le_add hdiagonal (mul_le_mul_of_nonneg_left hS (by positivity))
    _ = _ := by ring

end LeanLab.KumchevLiu2007.BlockSplit628
