import LeanLab.BhowmikGrimmelt2026.MinorCount405

namespace LeanLab.BhowmikGrimmelt2026

/-- The second moment of Lemma 4.2, pages 16 and 17, gives a minor arc count
uniformly for the cutoffs between the two powers used in Section 8.
For each epsilon the threshold uses one quarter of that epsilon. -/
theorem minor_count_uniform897 (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ X : ℝ, 2 ≤ X → ∀ R : ℝ, X ^ (2 / 5 : ℝ) ≤ R →
      R ≤ X ^ (4 / 9 : ℝ) →
      (((Finset.Icc 1 ⌊X⌋₊).filter (fun N : ℕ => Even N ∧
        X ^ (1 - ε / 4) < ‖rMinor ⌊X⌋₊ R N‖)).card : ℝ) ≤
        C * X ^ (3 / 5 + ε) := by
  classical
  let D : ℝ := 12 * (48600 : ℝ) ^ 2
  let K : ℝ := (18 / ε) ^ 9
  refine ⟨4 + 2 * D * K, ?_⟩
  intro X hX R hRlo hRhi
  have hXpos : 0 < X := by linarith
  have hXone : 1 ≤ X := by linarith
  set n := ⌊X⌋₊
  have hnX : (n : ℝ) ≤ X := Nat.floor_le hXpos.le
  have hn₂ : 2 ≤ n := Nat.le_floor (by simpa using hX)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpow : 1 ≤ X ^ (3 / 5 + ε) := Real.one_le_rpow hXone (by linarith)
  by_cases hX₄ : 4 ≤ X
  · have hRone : 1 ≤ R :=
      (Real.one_le_rpow hXone (by norm_num : (0 : ℝ) ≤ 2 / 5)).trans hRlo
    have hfloor : X - 1 ≤ (n : ℝ) := by linarith [Nat.lt_floor_add_one X]
    have hs₂ : 2 ≤ Real.sqrt X := by
      have h := Real.sqrt_le_sqrt hX₄
      norm_num at h
      exact h
    have hRn : R ≤ n := by
      calc
        R ≤ X ^ (4 / 9 : ℝ) := hRhi
        _ ≤ Real.sqrt X := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le hXone (by norm_num)
        _ ≤ X - 1 := by nlinarith [Real.sq_sqrt hXpos.le]
        _ ≤ n := hfloor
    have hmoment := minor_second_moment84 hn₂ hRone hRn
    have hdiv : (n : ℝ) ^ 2 / R ≤ X ^ (8 / 5 : ℝ) := by
      calc
        (n : ℝ) ^ 2 / R ≤ X ^ 2 / X ^ (2 / 5 : ℝ) := by
          have hR0 : 0 < X ^ (2 / 5 : ℝ) := by positivity
          gcongr
        _ = X ^ (8 / 5 : ℝ) := by
          rw [← Real.rpow_two, ← Real.rpow_sub hXpos]
          norm_num
    have hnlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : Real.log n ^ 9 ≤ K * X ^ (ε / 2) :=
      (pow_le_pow_left₀ hnlog (Real.log_le_log hnpos hnX) 9).trans
        (log_nine_power405 hXone hε)
    let B : ℝ := 2 * D * K * X ^ (13 / 5 + ε / 2)
    have hB : ∑ N ∈ Finset.Icc 1 n, ‖rMinor n R N‖ ^ 2 ≤ B := by
      refine hmoment.trans ?_
      change D * ((n : ℝ) ^ 2 / R + (n : ℝ) ^ (8 / 5 : ℝ)) *
        n * Real.log n ^ 9 ≤ B
      calc
        _ ≤ D * (X ^ (8 / 5 : ℝ) + X ^ (8 / 5 : ℝ)) * X * (K * X ^ (ε / 2)) := by
          gcongr
        _ = B := by
          dsimp [B]
          rw [show (13 / 5 + ε / 2 : ℝ) = 8 / 5 + 1 + ε / 2 by ring,
            Real.rpow_add hXpos, Real.rpow_add hXpos, Real.rpow_one]
          ring
    have ht : 0 < X ^ (1 - ε / 4) := by positivity
    have hcheb := card_le_of_sum_sq (s := Finset.Icc 1 n)
      (f := fun N => ‖rMinor n R N‖) ht hB
    have hsub : (Finset.Icc 1 n).filter (fun N : ℕ => Even N ∧
          X ^ (1 - ε / 4) < ‖rMinor n R N‖) ⊆
        (Finset.Icc 1 n).filter (fun N => X ^ (1 - ε / 4) ≤ |‖rMinor n R N‖|) := by
      intro N hN
      rw [Finset.mem_filter] at hN ⊢
      exact ⟨hN.1, hN.2.2.le.trans (le_abs_self _)⟩
    have hcheb' := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    have hratio : B / (X ^ (1 - ε / 4)) ^ 2 = 2 * D * K * X ^ (3 / 5 + ε) := by
      have he : (X ^ (1 - ε / 4)) ^ 2 = X ^ (2 - ε / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
        push_cast
        congr 1
        ring
      rw [he, div_eq_iff (by positivity : 0 < X ^ (2 - ε / 2)).ne']
      dsimp [B]
      rw [mul_assoc (2 * D * K), ← Real.rpow_add hXpos]
      congr 1
      ring
    calc
      _ ≤ B / (X ^ (1 - ε / 4)) ^ 2 := hcheb'.trans hcheb
      _ = 2 * D * K * X ^ (3 / 5 + ε) := hratio
      _ ≤ (4 + 2 * D * K) * X ^ (3 / 5 + ε) := by gcongr; linarith
  · have hcard : (((Finset.Icc 1 n).filter (fun N : ℕ => Even N ∧
          X ^ (1 - ε / 4) < ‖rMinor n R N‖)).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp)
    calc
      _ ≤ (n : ℝ) := hcard
      _ ≤ (4 : ℝ) := hnX.trans (le_of_not_ge hX₄)
      _ ≤ 4 * X ^ (3 / 5 + ε) := by linarith
      _ ≤ (4 + 2 * D * K) * X ^ (3 / 5 + ε) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

end LeanLab.BhowmikGrimmelt2026
