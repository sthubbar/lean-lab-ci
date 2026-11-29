import LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-!
Pintz and Althöfer page 9 section 4.4, derived tail for the finite model.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026
open Finset Filter Real AddCircle ArithmeticFunction
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel

/-- Past the truncation point the square has at most twice the truncation point
many nonzero coefficients. Exponential decay makes each at most one eventually. -/
theorem damped_square_tail_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  classical
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨X0, hdec⟩ := eventually_atTop.mp
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  refine ⟨3, by norm_num, max X0 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hxpos : (0 : ℝ) < X := by linarith
  have hsmall : (X : ℝ) ^ 8 * exp (-(X : ℝ)) < 1 / 4 := hdec X ((le_max_left _ _).trans hX)
  let M := X ^ 2
  let S := range (M + 1) ×ˢ range (M + 1)
  let T := Finset.Icc (0 : ℤ) (2 * (M : ℤ))
  let a := aF X
  have hform (n : ℤ) : fourierCoeff (fun t => FX X M t ^ 2) n =
      ∑ p ∈ S, if n = (p.1 : ℤ) + p.2 then a p.1 * a p.2 else 0 := by
    simp only [FX, trig_sq, fourierCoeff_sum_monomial, S, a]
  have hzero (n : ℤ) (hn : n ∉ T) : fourierCoeff (fun t => FX X M t ^ 2) n = 0 := by
    rw [hform]
    apply sum_eq_zero
    intro p hp
    have hp' : p.1 ≤ M ∧ p.2 ≤ M := by simpa [S, Nat.lt_succ_iff] using hp
    apply ite_eq_right
    intro heq
    apply hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have ha (u : ℕ) (hu : u ≤ M) : vonMangoldt u ≤ (X : ℝ) ^ 2 :=
    vonMangoldt_le_log.trans ((Real.log_le_self (by positivity : 0 ≤ (u : ℝ))).trans
      (by exact_mod_cast hu : (u : ℝ) ≤ X ^ 2))
  have htail (n : ℤ) (hn : (M : ℤ) < n) : ‖fourierCoeff (fun t => FX X M t ^ 2) n‖ ≤ 1 := by
    rw [hform]
    let B : ℝ := (X : ℝ) ^ 4 * exp (-(X : ℝ))
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hterm (p : ℕ × ℕ) (hp : p ∈ S) :
        ‖if n = (p.1 : ℤ) + p.2 then a p.1 * a p.2 else 0‖ ≤ B := by
      split_ifs with heq
      · have hp' : p.1 ≤ M ∧ p.2 ≤ M := by simpa [S, Nat.lt_succ_iff] using hp
        have hsum : M ≤ p.1 + p.2 := by omega
        have hsum' : (X : ℝ) ^ 2 ≤ p.1 + (p.2 : ℝ) := by exact_mod_cast hsum
        have he : exp (-(p.1 : ℝ) / X) * exp (-(p.2 : ℝ) / X) ≤ exp (-(X : ℝ)) := by
          rw [← Real.exp_add, Real.exp_le_exp, ← add_div, div_le_iff₀ hxpos]
          nlinarith
        have hΛ := mul_le_mul (ha p.1 hp'.1) (ha p.2 hp'.2) vonMangoldt_nonneg (by positivity)
        simp only [a, aF, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg vonMangoldt_nonneg, abs_of_pos (Real.exp_pos _)]
        dsimp [B]
        calc _ = (vonMangoldt p.1 * vonMangoldt p.2) *
              (exp (-(p.1 : ℝ) / X) * exp (-(p.2 : ℝ) / X)) := by ring
          _ ≤ _ := by
            convert mul_le_mul hΛ he (by positivity) (by positivity) using 1; ring
      · simpa using hB
    have hM : (M : ℝ) = (X : ℝ) ^ 2 := by simp [M]
    have hcard : (S.card : ℝ) ≤ 4 * (X : ℝ) ^ 4 := by
      simp only [S, card_product, card_range, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hM]
      nlinarith [sq_nonneg ((X : ℝ) ^ 2 - 1), show 1 ≤ (X : ℝ) ^ 2 by nlinarith]
    calc
      _ ≤ ∑ p ∈ S, ‖if n = (p.1 : ℤ) + p.2 then a p.1 * a p.2 else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ S, B := sum_le_sum hterm
      _ = (S.card : ℝ) * B := by simp
      _ ≤ (4 * (X : ℝ) ^ 4) * B := mul_le_mul_of_nonneg_right hcard hB
      _ ≤ 1 := by dsimp [B]; nlinarith only [hsmall]
  rw [tsum_eq_sum (s := T) (fun n hn => by split_ifs <;> simp_all [M])]
  have htcard : (T.card : ℝ) ≤ 3 * (X : ℝ) ^ 2 := by
    simp only [T, Int.card_Icc, sub_zero]
    have he : (2 * (M : ℤ) + 1).toNat = 2 * M + 1 := by omega
    rw [he]
    push_cast
    dsimp [M]
    push_cast
    nlinarith
  calc
    _ ≤ ∑ _n ∈ T, (1 : ℝ) := by
      apply sum_le_sum
      intro n _
      split_ifs with h
      · exact pow_le_one₀ (norm_nonneg _) (htail n h)
      · norm_num
    _ = (T.card : ℝ) := by simp
    _ ≤ 3 * (X : ℝ) ^ 2 := htcard
    _ ≤ _ := by
      rw [← Real.rpow_natCast (X : ℝ) 2]
      gcongr
      norm_num

end LeanLab.ExceptionalSet.BG2026
