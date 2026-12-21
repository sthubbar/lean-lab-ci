/-
Teräväinen, Section 7, page 30, display 7.3.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Prop51Split1122b

namespace LeanLab.Teravainen2016

/-- The Fourier frequency of a dyadic residue class has the rational
approximation required in display 7.3 up to fixed scale constants.
The major arc case has a direct bound for the nearest-integer distance. -/
theorem display71_adapted_frequency {F A B : ℕ} (W : ℤ) (hW : 0 < W) :
    ∃ N₀ : ℕ, ∀ N Q : ℕ, N₀ ≤ N → 1 ≤ Q → (Q : ℝ) ≤ Real.log N ^ B →
    ∀ α : Fin F → ℝ, Lemma71Adapted α W N A B Q →
      let x := (N : ℝ) / (3 * Q)
      1 < x ∧ (Q : ℝ) ≤ (2 * Real.log x) ^ B ∧ ∀ k : Fin F,
        ∃ a : ℤ, ∃ q : ℕ, IsCoprime a (q : ℤ) ∧ 1 ≤ q ∧
          (q : ℝ) ≤ 3 * x / Real.log x ^ (99 * B) ∧
          |-(Q : ℝ) * α k - (Q : ℝ) * W * a / q| ≤
            ((W : ℝ) / 3) * (2 * Real.log x) ^ (100 * B) / (q * x) ∧
          ((q ∣ Q ∧ distInt (-(Q : ℝ) * α k) * x ≤
            ((W : ℝ) / 3) * (2 * Real.log x) ^ (100 * B)) ∨
            Real.log x ^ A ≤ (q : ℝ) / (Nat.gcd q (Q ^ 2) : ℝ)) := by
  obtain ⟨N₁, hN₁⟩ := eventually_log_rpow_le_sqrt 3 (B : ℝ)
  refine ⟨max N₁ 4, fun N Q hN hQ hQcut α hα => ?_⟩
  let x := (N : ℝ) / (3 * Q)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast (le_trans (le_max_right N₁ 4) hN)
  have hNpos : (0 : ℝ) < N := by linarith
  have hQone : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hKpos : 0 < 3 * (Q : ℝ) := by linarith
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have hCut := hN₁ N (le_trans (le_max_left N₁ 4) hN)
  rw [Real.rpow_natCast] at hCut
  have hQs : 3 * (Q : ℝ) ≤ Real.sqrt N := by linarith
  have hs : Real.sqrt N ≤ x := by
    apply (le_div_iff₀ hKpos).mpr
    calc
      _ ≤ Real.sqrt N * Real.sqrt N := mul_le_mul_of_nonneg_left hQs (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt hNpos.le
  have hsTwo : 2 ≤ Real.sqrt (N : ℝ) := by
    calc
      (2 : ℝ) = Real.sqrt 4 := by norm_num
      _ ≤ _ := Real.sqrt_le_sqrt hN4
  have hx : 1 < x := by linarith [hs]
  have hxpos : 0 < x := by linarith
  have hxN : x ≤ N := div_le_self hNpos.le (by linarith)
  have hlogX : 0 < Real.log x := Real.log_pos hx
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogUp : Real.log N ≤ 2 * Real.log x := by
    have h := Real.log_le_log (Real.sqrt_pos.2 hNpos) hs
    rw [Real.log_sqrt hNpos.le] at h
    linarith
  have hlogDown := Real.log_le_log hxpos hxN
  have hScale : (N : ℝ) = 3 * (Q : ℝ) * x := by dsimp [x]; field_simp
  refine ⟨hx, hQcut.trans (pow_le_pow_left₀ hlogN.le hlogUp _), fun k => ?_⟩
  obtain ⟨a, q, η, hre, ha, hq, hqN, hη, hcases⟩ := hα k
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by linarith
  have hDen : (q : ℝ) ≤ 3 * x / Real.log x ^ (99 * B) := by
    have h := (le_div_iff₀ (pow_pos hlogN _)).mp hqN
    rw [show 100 * B = 99 * B + B by omega, pow_add] at h
    have h' : (q : ℝ) * Real.log N ^ (99 * B) ≤ 3 * x := by
      apply (mul_le_mul_iff_left₀ (pow_pos hlogN B)).mp
      calc
        _ ≤ (N : ℝ) := by simpa only [mul_assoc] using h
        _ = 3 * x * (Q : ℝ) := by rw [hScale]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hQcut (by positivity)
    apply (le_div_iff₀ (pow_pos hlogX _)).mpr
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogX.le hlogDown _) hqPos.le).trans h'
  have hError :
      |-(Q : ℝ) * α k - (Q : ℝ) * W * ((-a : ℤ) : ℝ) / q| ≤
        ((W : ℝ) / 3) * (2 * Real.log x) ^ (100 * B) / (q * x) := by
    calc
      _ = (Q : ℝ) * |η| := by
        rw [hre, Int.cast_neg, show -(Q : ℝ) * ((W : ℝ) * a / q + η) -
          (Q : ℝ) * W * -(a : ℝ) / q = -((Q : ℝ) * η) by ring,
          abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg Q)]
      _ ≤ (Q : ℝ) * (Real.log N ^ (100 * B) * W / (q * N)) :=
        mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg Q)
      _ = ((W : ℝ) / 3) * Real.log N ^ (100 * B) / (q * x) := by
        rw [hScale]
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogN.le hlogUp _) (by positivity)) (by positivity)
  refine ⟨-a, q, ha.neg_left, hq, hDen, hError, ?_⟩
  rcases hcases with hDiv | hMinor
  · refine Or.inl ⟨hDiv, ?_⟩
    obtain ⟨j, hj⟩ := hDiv
    have hPhase : (Q : ℝ) * W * ((-a : ℤ) : ℝ) / q = (((j : ℤ) * W * (-a)) : ℤ) := by
      rw [hj]
      push_cast
      field_simp
    have hd : distInt (-(Q : ℝ) * α k) ≤
        |-(Q : ℝ) * α k - (Q : ℝ) * W * ((-a : ℤ) : ℝ) / q| := by
      rw [hPhase]
      exact round_le _ _
    calc
      _ ≤ (((W : ℝ) / 3) * (2 * Real.log x) ^ (100 * B) / (q * x)) * x :=
        mul_le_mul_of_nonneg_right (hd.trans hError) hxpos.le
      _ = ((W : ℝ) / 3) * (2 * Real.log x) ^ (100 * B) / q := by field_simp
      _ ≤ _ := div_le_self (by positivity) hqR
  · exact Or.inr ((pow_le_pow_left₀ hlogX.le hlogDown _).trans hMinor)

#print axioms display71_adapted_frequency

end LeanLab.Teravainen2016
