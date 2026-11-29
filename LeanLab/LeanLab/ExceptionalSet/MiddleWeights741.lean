/-
Pintz and Althöfer page 8, displays 4.15 and 4.16. Arithmetic weights in the middle frequencies.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.OddSeries741

namespace LeanLab.ExceptionalSet.MiddleWeights741

open Finset Real BG2026 BG2026.Decomp522a PintzAlthofer2026Coef LeanLab.Routes.R5060

/-- The three arithmetic factors in the coefficient estimates cost an arbitrary positive power
of X, uniformly for positive frequencies through X squared. -/
theorem weights (η : ℝ) (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ X n P : ℕ, 1 ≤ X → 1 ≤ n → n ≤ X ^ 2 → 1 ≤ P → P ≤ X →
      (n.divisors.card : ℝ) ^ 2 + |∑' q : ℕ, bS n q| + ∑ q ∈ Icc 1 P, (q : ℝ) * |bS n q| ≤
        A * (X : ℝ) ^ η := by
  obtain ⟨D, hD, hd⟩ := divisor_square_power (η / 4) (by positivity)
  obtain ⟨C, hC, h415⟩ := PintzAlthofer2026Sum415.sum415
  let L := 1 + 1 / Real.log 2
  let G := (1 + 2 / (η / 2)) ^ 2
  let J := C * Real.exp 1 * L
  have hL : 0 < L := by dsimp [L]; positivity
  have hJ : 0 < J := by dsimp [J]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hc := C0_pos
  refine ⟨(1 + 2 * C0 + J) * (D * G), by positivity, ?_⟩
  intro X n P hX hn hnX hP hPX
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hlogX := Real.log_nonneg hX1
  have hlogP := Real.log_nonneg hP1
  have hlPX := Real.log_le_log (by exact_mod_cast hP : (0 : ℝ) < P) (by exact_mod_cast hPX : (P : ℝ) ≤ X)
  let T := (n.divisors.card : ℝ) ^ 2
  let M := (1 + Real.log X) ^ 2
  have hT : 0 ≤ T := sq_nonneg _
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg (Real.log X)]
  have hlogs : (1 + Real.log P / Real.log 2) * (1 + Real.log P) ≤ L * M := by
    have hh : 1 + Real.log P / Real.log 2 ≤ L * (1 + Real.log X) := by
      have hm := mul_le_mul_of_nonneg_right hlPX (inv_nonneg.mpr (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)
      dsimp [L]; simp only [div_eq_mul_inv, one_mul]; nlinarith [inv_nonneg.mpr (by positivity : 0 ≤ Real.log 2)]
    calc _ ≤ (L * (1 + Real.log X)) * (1 + Real.log X) := mul_le_mul hh (by linarith) (by linarith) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hsum : ∑ q ∈ Icc 1 P, (q : ℝ) * |bS n q| ≤ J * (T * M) := by
    calc _ ≤ ∑ q ∈ Icc 1 P, (q : ℝ) * |LeanLab.HeathBrown1985.ramanujan q n| / (q.totient : ℝ) ^ 2 := by
            exact sum_le_sum fun q hq => (mul_le_mul_of_nonneg_left (abs_bS_le n q (mem_Icc.mp hq).1)
              (Nat.cast_nonneg _)).trans_eq (by ring)
      _ ≤ _ := h415 n P hn
      _ = (C * Real.exp 1 * T) * ((1 + Real.log P / Real.log 2) * (1 + Real.log P)) := by dsimp [T]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hlogs (by positivity)).trans_eq (by dsimp [J]; ring)
  have hsing : |∑' q : ℕ, bS n q| ≤ 2 * C0 * T := by
    by_cases he : Even n
    · rw [singular_series_eq n hn he, abs_of_pos (Sing_pos n)]
      have hh : (n.divisors.card : ℝ) ≤ T := by
        dsimp [T]; exact_mod_cast Nat.le_self_pow two_ne_zero n.divisors.card
      exact (Supply480.singular_le_divisor_count hn).trans (mul_le_mul_of_nonneg_left hh (by positivity))
    · rw [OddSeries741.odd_singular_series_zero n (Nat.not_even_iff_odd.mp he), abs_zero]
      positivity
  have hTM : T * M ≤ (D * G) * (X : ℝ) ^ η := by
    have hdX := hd n (X ^ 2) hn hnX
    push_cast at hdX
    rw [← Real.rpow_natCast_mul hx.le] at hdX
    push_cast at hdX
    have he : (2 : ℝ) * (η / 4) = η / 2 := by ring
    rw [he] at hdX
    have hlX := log_square_power (η / 2) (by positivity) hX1
    calc _ ≤ (D * (X : ℝ) ^ (η / 2)) * (G * (X : ℝ) ^ (η / 2)) :=
            mul_le_mul hdX hlX (by positivity) (by positivity)
      _ = (D * G) * ((X : ℝ) ^ (η / 2) * (X : ℝ) ^ (η / 2)) := by ring
      _ = _ := by rw [← Real.rpow_add hx]; congr 2; ring
  have htM := le_mul_of_one_le_right hT hM
  calc _ ≤ (1 + 2 * C0 + J) * (T * M) := by nlinarith [mul_le_mul_of_nonneg_left htM (by positivity : 0 ≤ 2 * C0)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hTM (by positivity)).trans_eq (by ring)

#print axioms weights

end LeanLab.ExceptionalSet.MiddleWeights741
