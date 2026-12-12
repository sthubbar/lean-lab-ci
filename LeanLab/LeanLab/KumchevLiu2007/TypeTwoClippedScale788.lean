/-
Liu and Zhan 1997 pages 382 and 383 with the clipped support of P0088
page 2 display 5 and the rational range of page 10 display 41.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeTwoClippedRows788
import LeanLab.KumchevLiu2007.TypeTwoClippedMasses788

namespace LeanLab.KumchevLiu2007.BlockSplit628

open LeanLab.PNTPort.Vinogradov
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 pages 382 and 383 after display 16. Bound the
unweighted rows at the global scale X. The square root support caps the
frequency even when the window length exceeds the local integration base. -/
theorem cofactor_typeII_clipped_rows_saving (A B X x H α R : ℝ) (Q q : ℕ) (a : ℤ)
    (hA : 0 < A) (hB : 2 * (2 * A + 17) ≤ B) (hLX : 3 ≤ Real.log X)
    (hx : 0 < x) (hH : 0 ≤ H) (hHX : H ≤ X)
    (hcop : IsCoprime a (q : ℤ)) (hqlo : Real.log X ^ B ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ H / Real.log X ^ B)
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hRlo : Real.log X ^ B ≤ R) (hRhi : R ≤ H / Real.sqrt x / Real.log X ^ B) :
    (∑ r ∈ Finset.Icc 1 ⌊min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊,
      ∑ n ∈ Finset.Icc 1 ⌊2 * Real.sqrt x / R⌋₊,
        ‖cofactorTypeIIRow Q x H α R r n‖ ^ 2) ≤
      (3 + 112 * Real.sqrt (240 * (2 : ℝ) ^ (16 : ℕ))) * H ^ 3 / Real.log X ^ A := by
  let K : ℝ := 240 * (2 : ℝ) ^ (16 : ℕ)
  let L := Real.log X
  let L' := Real.log (8 * X)
  have hK : 0 < K := by dsimp [K]; positivity
  have hX : 0 < X := by
    by_contra! h
    have hz := le_antisymm h (hH.trans hHX)
    norm_num [hz] at hLX
  have hs := Real.sqrt_pos.2 hx
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hB0 : 0 ≤ B / 2 := by linarith
  have hBA : A ≤ B := by linarith
  have hlogs : L ≤ L' ∧ L' ≤ L ^ 2 := by
    have h8 : (0 : ℝ) ≤ Real.log 8 ∧ Real.log 8 ≤ 3 := by
      refine ⟨Real.log_nonneg (by norm_num), ?_⟩
      rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    dsimp [L']
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hX.ne']
    change L ≤ Real.log 8 + L ∧ Real.log 8 + L ≤ L ^ 2
    refine ⟨by linarith [h8.1], ?_⟩
    have hL3 : 3 ≤ L := hLX
    nlinarith [h8.2, mul_nonneg (show 0 ≤ L - 3 by linarith) hL0.le]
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
  let N := ⌊4 * R ^ 2 * min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R)⌋₊
  have hN' : (N : ℝ) ≤ 8 * H / L ^ B := by
    have hmin : 0 ≤ min (H / (2 * Real.sqrt x * R)) (2 * Real.sqrt x / R) :=
      le_min (by positivity) (by positivity)
    refine (Nat.floor_le (mul_nonneg (by positivity) hmin)).trans ?_
    calc
      _ ≤ 4 * R ^ 2 * (2 * Real.sqrt x / R) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 8 * (R * Real.sqrt x) := by field_simp; ring
      _ ≤ 8 * H / L ^ B := by
        have hg := mul_le_mul_of_nonneg_right hRhi hs.le
        have he : H / Real.sqrt x / L ^ B * Real.sqrt x = H / L ^ B := by field_simp
        rw [he] at hg
        exact (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring)
  have hN : (N : ℝ) ≤ 8 * H / L' ^ (B / 2) :=
    hN'.trans (div_le_div_of_nonneg_left (by positivity) hL'p hLpow)
  have hqhi' : (q : ℝ) ≤ 8 * H / L' ^ (B / 2) := by
    refine hqhi.trans ?_
    exact (div_le_div_of_nonneg_left hH hL'p hLpow).trans
      (div_le_div_of_nonneg_right (by linarith) hL'p.le)
  let S := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (2 : ℕ) * G (8 * H / n) (α * (2 * n))
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (G_nonneg (by positivity) _))
  have hS2 : S ^ 2 ≤ K * (8 * H) ^ 2 / (L' ^ A) ^ 2 :=
    cofactor_weighted_reciprocal_residue_saving 2 N q a A (B / 2) (8 * X) (8 * H) α
      hA.le (by linarith) hL'1 (by positivity) (by linarith) hN (hLpow.trans hqlo) hqhi' hcop hα
  have hS : S ≤ Real.sqrt K * (8 * H / L ^ A) := by
    have hh : S ≤ Real.sqrt K * (8 * H / L' ^ A) := by
      apply (sq_le_sq₀ hS0 (by positivity)).1
      rw [mul_pow, Real.sq_sqrt hK.le, div_pow, ← mul_div_assoc]
      exact hS2
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 _)
      (Real.rpow_le_rpow hL0.le hlogs.1 hA.le)
  have hdiag : 3 * H ^ 3 / R ≤ 3 * H ^ 3 / L ^ A :=
    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hL0 _)
      ((Real.rpow_le_rpow_of_exponent_le hL1 hBA).trans hRlo)
  have hcap : (∑ n ∈ Finset.Icc 1 N,
      (n.divisors.card : ℝ) ^ (2 : ℕ) * G (4 * H / n) (α * (2 * n))) ≤ S := by
    apply Finset.sum_le_sum
    intro n _
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact G_mono (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) _
  calc
    _ ≤ 3 * H ^ 3 / R + 14 * H ^ 2 * S :=
      (cofactor_typeII_clipped_rows_finite_bound Q x H α R hx hH hR).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcap
          (show 0 ≤ 14 * H ^ 2 by positivity)))
    _ ≤ 3 * H ^ 3 / L ^ A + 14 * H ^ 2 * (Real.sqrt K * (8 * H / L ^ A)) :=
      add_le_add hdiag (mul_le_mul_of_nonneg_left hS (by positivity))
    _ = _ := by dsimp [K, L]; ring

end LeanLab.KumchevLiu2007.BlockSplit628
