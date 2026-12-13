import LeanLab.Halupczok2012.SingularSeries831
import LeanLab.Halupczok2012.SPLIT_Decomp598Theorem6LeavesKawada_831

/-!
The Ramanujan tail mean square in Perelli and Pintz 1993 page 45 display 8.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.RamanujanTail831

open Finset Filter Split398aMajor
open scoped Classical ArithmeticFunction.Moebius

/-- LEAF. Perelli and Pintz 1993 page 45 display 8. Class MEDIUM.
The square of the Rankin weight of an even argument sums over the window with a
power error at the upper scale. -/
theorem rankin_even_window_square (X Y σ : ℝ) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) :
    (∑ k ∈ kRange X Y, Hs σ (2 * k) ^ 2) ≤
      Hs σ 2 ^ 2 * Kc σ * (Y + 1 + (X + Y + 1) ^ (2 * σ)) := by
  let N : ℕ := ⌊X + Y⌋₊ + 1
  let W := kRange X Y
  let V := W.image (fun k => N - k)
  have hK (k : ℕ) (hk : k ∈ W) : 0 < k ∧ k < N := by
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hk
    exact ⟨by exact_mod_cast hX.trans_lt hlo, Nat.lt_succ_of_le (Nat.le_floor hhi)⟩
  have hV (v : ℕ) (hv : v ∈ V) : (N : ℝ) - X - Y - 1 < (v : ℝ) ∧
      (v : ℝ) ≤ (N : ℝ) - X - Y - 1 + (Y + 1) ∧ v < N := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
    have ⟨hk0, hkN⟩ := hK k hk
    obtain ⟨hlo, hhi⟩ := (Fourier398.window_mem _ _ _).mp hk
    rw [Nat.cast_sub hkN.le]
    exact ⟨by linarith, by linarith, by omega⟩
  have hab := sum_Hs_sq_le hσ hσ2 (show 0 ≤ Y + 1 by linarith) hV
  have hsum : (∑ k ∈ W, Hs σ k ^ 2) = ∑ v ∈ V, Hs σ (N - v) ^ 2 := by
    unfold V
    rw [sum_image]
    · exact sum_congr rfl fun k hk => by rw [Nat.sub_sub_self (hK k hk).2.le]
    · intro k hk j hj he
      have := (hK k hk).2
      have := (hK j hj).2
      change N - k = N - j at he
      omega
  have hN : (N : ℝ) ≤ X + Y + 1 := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ X + Y by linarith)]
  calc
    _ ≤ ∑ k ∈ W, Hs σ 2 ^ 2 * Hs σ k ^ 2 := by
      apply sum_le_sum
      intro k hk
      rw [← mul_pow]
      exact pow_le_pow_left₀ (Hs_nonneg _ _)
        (Kawada831.leaf_rankin_weight_mul σ (m := 2) (by decide) (Nat.ne_of_gt (hK k hk).1)) 2
    _ = Hs σ 2 ^ 2 * ∑ v ∈ V, Hs σ (N - v) ^ 2 := by rw [← mul_sum, hsum]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine hab.trans ?_
      have := (Kc_pos σ).le
      gcongr

/-- LEAF. Perelli and Pintz 1993 page 45 display 8. Class MEDIUM.
The tail is the difference of the full binary singular series and its finite
Ramanujan sum. -/
theorem ramanujan_tail_eq_difference {m : ℕ} (hm : 0 < m) {z : ℝ} (hz : 0 < z) :
    ramanujanTail m z = (S m : ℂ) -
      ∑ q ∈ Icc 1 ⌊z⌋₊, ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(m : ℤ)) := by
  let f := fun q : ℕ => ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(m : ℤ))
  let P := Icc 1 ⌊z⌋₊
  have hs : Summable f := (SingularSeries831.singular_series_ramanujan_summable m hm).of_norm_bounded (fun _ => le_rfl)
  suffices (∑ q ∈ P, f q) + ramanujanTail m z = (S m : ℂ) by
    rw [← this, add_sub_cancel_left]
  rw [← SingularSeries831.singular_series_ramanujan m hm]
  change (∑ q ∈ P, f q) + _ = ∑' q, f q
  rw [← hs.sum_add_tsum_compl (s := P), _root_.tsum_subtype]
  congr 1
  apply tsum_congr
  intro q
  by_cases hq : q = 0
  · simp [hq, hz.not_gt, f, Set.indicator]
  · have hq1 : 1 ≤ q := by omega
    have he : q ∉ P ↔ z < (q : ℝ) := by
      simp only [P, mem_Icc, hq1, true_and, Nat.le_floor_iff hz.le, not_le]
    simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, he, f]

/-- LEAF. Perelli and Pintz 1993 page 45 display 8. Class MEDIUM.
The exact Ramanujan tail mean square follows from the Rankin bound and the
short interval second moment of its divisor weight. -/
theorem a5_tail_mean_square : A5Stmt := by
  intro ε A hε hA
  let σ : ℝ := 1 / 12
  let K := Hs σ 2 ^ 2 * Kc σ ^ 3
  refine ⟨4 * K, Real.exp 1, ?_⟩
  intro N Y hN hlow hYN
  have hN1 : 1 < N := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hN
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1.le (by linarith)).trans hlow
  have hL1 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by linarith)).mpr hN
  have hL0 : 0 < Real.log N := by linarith
  have hε5 : ε ≤ 5 / 12 := by
    by_contra hh
    have h := Real.rpow_lt_rpow_of_exponent_lt hN1 (show (1 : ℝ) < 7 / 12 + ε by linarith)
    rw [Real.rpow_one] at h
    linarith
  let H := Y ^ (1 / 3 + ε)
  let B := bigB ε A
  let z := Real.log N ^ B
  let W := kRange (N / 2) (H / 2)
  have hH : 1 ≤ H := Real.one_le_rpow hY1 (by linarith)
  have hHY : H ≤ Y := (Real.rpow_le_rpow_of_exponent_le hY1 (show 1 / 3 + ε ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have hz : 0 < z := Real.rpow_pos_of_pos hL0 _
  have hB : 0 < B := by dsimp [B, bigB]; positivity
  have hBA : A ≤ B / 6 := by
    dsimp [B, bigB]
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6), div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith [mul_nonneg hA.le (show 0 ≤ 1 - ε by linarith)]
  have hEX : (N / 2 + H / 2 + 1) ^ (2 * σ) ≤ 2 * H := by
    have hbase : N / 2 + H / 2 + 1 ≤ 2 * N := by linarith
    have hHN : N ^ (1 / 6 : ℝ) ≤ H := by
      calc
        _ ≤ N ^ ((7 / 12 + ε) * (1 / 3 + ε)) :=
          Real.rpow_le_rpow_of_exponent_le hN1.le (by nlinarith [sq_nonneg ε])
        _ = (N ^ (7 / 12 + ε)) ^ (1 / 3 + ε) := by rw [Real.rpow_mul (by linarith : 0 ≤ N)]
        _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hlow (by linarith)
    dsimp [σ]
    rw [show (2 * (1 / 12) : ℝ) = 1 / 6 by norm_num]
    calc
      _ ≤ (2 * N) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (by linarith) hbase (by norm_num)
      _ = (2 : ℝ) ^ (1 / 6 : ℝ) * N ^ (1 / 6 : ℝ) := by rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ _ := by
        have hc := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 6 : ℝ) ≤ 1)
        rw [Real.rpow_one] at hc
        exact mul_le_mul hc hHN (Real.rpow_nonneg (by linarith) _) (by norm_num)
  have hpt (k : ℕ) (hk : k ∈ W) :
      ‖ramanujanTail (2 * k) z‖ ≤ z ^ (-σ) * (Kc σ * Hs σ (2 * k)) := by
    have hk0 : (0 : ℝ) < k := by
      have := (Fourier398.window_mem _ _ _).mp hk |>.1
      linarith
    have hk1 : 0 < k := by exact_mod_cast hk0
    rw [ramanujan_tail_eq_difference (by omega) hz, norm_sub_rev]
    exact Kawada831.leaf_ramanujan_rankin_tail (σ := σ) (by norm_num [σ]) (by norm_num [σ]) hz (by omega)
  have hex : (z ^ (-σ)) ^ 2 ≤ Real.log N ^ (-A) := by
    dsimp [z, σ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.rpow_nonneg hL0.le B), ← Real.rpow_mul hL0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    linarith
  have hsum := rankin_even_window_square (N / 2) (H / 2) σ (by linarith) (by linarith)
    (by norm_num [σ]) (by norm_num [σ])
  change (∑ k ∈ W, ‖ramanujanTail (2 * k) z‖ ^ 2) ≤ 4 * K * H * Real.log N ^ (-A)
  calc
    _ ≤ ∑ k ∈ W, ((z ^ (-σ)) ^ 2 * Kc σ ^ 2) * Hs σ (2 * k) ^ 2 := by
      apply sum_le_sum
      intro k hk
      rw [← mul_pow, ← mul_pow, mul_assoc]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt k hk) 2
    _ = ((z ^ (-σ)) ^ 2 * Kc σ ^ 2) * ∑ k ∈ W, Hs σ (2 * k) ^ 2 := by rw [mul_sum]
    _ ≤ _ * (Hs σ 2 ^ 2 * Kc σ * (H / 2 + 1 + (N / 2 + H / 2 + 1) ^ (2 * σ))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (Real.log N ^ (-A) * Kc σ ^ 2) * (Hs σ 2 ^ 2 * Kc σ * (4 * H)) := by
      have hb : H / 2 + 1 + (N / 2 + H / 2 + 1) ^ (2 * σ) ≤ 4 * H := by linarith
      have hc := (Kc_pos σ).le
      have hz' := Real.rpow_nonneg hz.le (-σ)
      gcongr
    _ = _ := by dsimp [K]; ring

end LeanLab.Halupczok2012.RamanujanTail831
