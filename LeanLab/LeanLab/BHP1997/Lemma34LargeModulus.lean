/-
Pages 11 to 12 and 43. A power estimate for the prime-polynomial part of display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34PoweredCharacterCount

namespace LeanLab.BHP1997

/-- Above the exponential square-root logarithm threshold for q, any fixed
power of the logarithm is bounded by a constant times any positive power of q. -/
theorem lemma34_log_power_le_modulus_power {d : ℝ} (hd : 0 < d) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃x q : ℝ⦄, Real.exp 1 ≤ x →
      Real.exp (Real.sqrt (Real.log x)) ≤ q →
      Real.log x ^ A ≤ K * q ^ d := by
  let k : ℕ := ⌈2 * A⌉₊
  let K : ℝ := (k.factorial : ℝ) / d ^ k
  have hK : 0 < K := div_pos (by exact_mod_cast k.factorial_pos) (pow_pos hd k)
  refine ⟨K, hK, ?_⟩
  intro x q hx hq
  let L := Real.sqrt (Real.log x)
  have hx0 : 0 < x := (Real.exp_pos 1).trans_le hx
  have hlog : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL : 1 ≤ L := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hlog)
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hlog2 : Real.log x = L ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.sq_sqrt (by linarith : 0 ≤ Real.log x)]
  have hq' : Real.exp (d * L) ≤ q ^ d := by
    have hp : Real.exp (d * L) = (Real.exp L) ^ d := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm d]
    rw [hp]
    exact Real.rpow_le_rpow (Real.exp_pos L).le hq hd.le
  calc
    _ = L ^ (2 * A) := by rw [hlog2, ← Real.rpow_mul hL0]
    _ ≤ L ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL (Nat.le_ceil _)
    _ = K * ((d * L) ^ k / (k.factorial : ℝ)) := by
      dsimp [K]
      rw [mul_pow]
      have hfact : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_pos.ne'
      field_simp [hfact, hd.ne']
    _ ≤ K * Real.exp (d * L) := mul_le_mul_of_nonneg_left
      (Real.pow_div_factorial_le_exp (d * L) (mul_nonneg hd.le hL0) k) hK.le
    _ ≤ K * q ^ d := mul_le_mul_of_nonneg_left hq' hK.le

/-- For large moduli in the BHP range, the eighteenth power of the prime
polynomial suffices to discard a fixed exceptional family. Its cardinality
and the pointwise estimates have arbitrary logarithmic savings. -/
theorem lemma34_prime_saving_for_large_moduli (B c₁ c₂ : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ Kcard Kprime : ℝ → ℝ,
      ∀ (q : ℕ) [NeZero q] (a : ℕ → ℂ), Thm4.CoeffBound a B →
      ∀ ⦃x Y P : ℝ⦄, Real.exp 1 ≤ x → (2 : ℝ) ^ (16 : ℕ) ≤ Y → Y ≤ x →
        Y ^ (1 / 16 : ℝ) ≤ P → P ≤ Y →
        Real.exp (Real.sqrt (Real.log x)) ≤ (q : ℝ) → (q : ℝ) ≤ Y ^ (1 / 16 : ℝ) →
      ∃ D : Finset (DirichletCharacter ℂ q),
        (∀ A : ℝ, 0 < A →
          (D.card : ℝ) ≤ Kcard A * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) ∧
        ∀ A' : ℝ, 0 < A' → ∀ χ, χ ∉ D → ∀ t : ℝ, |t| ≤ Y →
          ‖Thm4.dirPoly a c₁ c₂ P χ (Thm4.half t)‖ ≤
            Kprime A' * Real.sqrt P * Real.log x ^ (-A') := by
  obtain ⟨K, C, hC, hbound⟩ := lemma34_prime_polynomial_large_modulus B c₁ c₂ hc₁ hc₂
    18 (by decide)
  let k : ℝ := max K 0
  choose U hU using fun A : ℝ => lemma34_log_power_le_modulus_power
    (d := 3 / 8) (by norm_num) (k + 2 * A)
  choose V hV using fun A' : ℝ => lemma34_log_power_le_modulus_power
    (d := 1 / (16 * 18)) (by norm_num) A'
  refine ⟨fun A => C * 2 ^ k * U A, V, ?_⟩
  intro q _ a ha x Y P hx hY hYx hYP hPY hqLow hqHi
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hL : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hx
  have hL0 : 0 < Real.log x := zero_lt_one.trans_le hL
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hYroot : 2 ≤ Y ^ (1 / 16 : ℝ) := by
    have he : ((2 : ℝ) ^ (16 : ℕ)) ^ (1 / 16 : ℝ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) hY (by norm_num)
  have hP2 : 2 ≤ P := hYroot.trans hYP
  have hsize : (q : ℝ) * (Y + 1) ≤ P ^ (18 : ℕ) := by
    calc
      _ ≤ Y ^ (1 / 16 : ℝ) * (2 * Y) :=
        mul_le_mul hqHi (by linarith) (by positivity) (by positivity)
      _ ≤ Y ^ (1 / 16 : ℝ) * (Y ^ (1 / 16 : ℝ) * Y) := by gcongr
      _ = (Y ^ (1 / 16 : ℝ)) ^ (18 : ℕ) := by
        rw [← mul_assoc, ← Real.rpow_add hY0, ← Real.rpow_add_one hY0.ne',
          ← Real.rpow_mul_natCast hY0.le]
        congr 1
        norm_num
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hY0.le _) hYP _
  obtain ⟨D, hcard, hsmall⟩ := hbound q a ha hP2 hY0.le hsize
  have hPlog : 0 ≤ Real.log P := Real.log_nonneg (by linarith)
  have hlogReg : (1 + Real.log P) ^ K ≤ (2 : ℝ) ^ k * Real.log x ^ k := by
    have hPlogx := Real.log_le_log (by linarith : 0 < P) (hPY.trans hYx)
    calc
      _ ≤ (1 + Real.log P) ^ k :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      _ ≤ (2 * Real.log x) ^ k :=
        Real.rpow_le_rpow (by linarith) (by linarith) (le_max_right _ _)
      _ = _ := Real.mul_rpow (by norm_num) hL0.le
  refine ⟨D, ?_, ?_⟩
  · intro A _
    have hpower : Real.log x ^ k ≤
        U A * (q : ℝ) ^ (3 / 8 : ℝ) * Real.log x ^ (-2 * A) := by
      have hu := (hU A).2 hx hqLow
      have hpos : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hL0.le _
      have h := mul_le_mul_of_nonneg_right hu hpos
      rw [← Real.rpow_add hL0, show k + 2 * A + -2 * A = k by ring] at h
      exact h
    calc
      _ ≤ C * (q : ℝ) ^ (1 / 8 : ℝ) * (1 + Real.log P) ^ K := hcard
      _ ≤ C * (q : ℝ) ^ (1 / 8 : ℝ) * (2 ^ k * Real.log x ^ k) :=
        mul_le_mul_of_nonneg_left hlogReg (by positivity)
      _ ≤ C * (q : ℝ) ^ (1 / 8 : ℝ) *
          (2 ^ k * (U A * (q : ℝ) ^ (3 / 8 : ℝ) * Real.log x ^ (-2 * A))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpower (by positivity)) (by positivity)
      _ = _ := by
        have hqPow : (q : ℝ) ^ (1 / 8 : ℝ) * (q : ℝ) ^ (3 / 8 : ℝ) =
            (q : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hq0]; norm_num
        rw [← hqPow]
        ring
  · intro A' _ χ hχ t ht
    refine (hsmall χ hχ t ht).le.trans ?_
    have hv := (hV A').2 hx hqLow
    change Real.sqrt P * (q : ℝ) ^ (-(1 / (16 * (18 : ℝ)))) ≤
      V A' * Real.sqrt P * Real.log x ^ (-A')
    have hcomp : (q : ℝ) ^ (-(1 / (16 * (18 : ℝ)))) ≤ V A' * Real.log x ^ (-A') := by
      have hα : 0 < (q : ℝ) ^ (1 / (16 * (18 : ℝ))) := Real.rpow_pos_of_pos hq0 _
      have hβ : 0 < Real.log x ^ A' := Real.rpow_pos_of_pos hL0 _
      rw [Real.rpow_neg hq0.le, Real.rpow_neg hL0.le, ← div_eq_mul_inv,
        ← one_div, div_le_div_iff₀ hα hβ, one_mul]
      simpa [mul_comm] using hv
    exact (mul_le_mul_of_nonneg_left hcomp (Real.sqrt_nonneg P)).trans_eq (by ring)

end LeanLab.BHP1997
