/-
P0069 page 3, display 1.9. At every fixed logarithmic range of
moduli the exceptional set is eventually empty.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.ShortConditions308

namespace LeanLab.BHP1997.Task308
open Classical Complex DecompC165b

/-- P0069 page 3, display 1.9. For every positive saving exponent A
and every nonnegative modulus exponent B, the short mean square
bound holds with all characters included for q at most log x to B. -/
theorem short_mean_square_all_characters_of_log_moduli {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (h : ShortMeanSquare ε v b) {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (q : ℝ) ≤ Real.log x ^ B →
      ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
        z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
        ∑ χ : DirichletCharacter ℂ q,
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((b x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * v / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E, hE⟩ := h
  let A' := A + B + 1
  obtain ⟨C, hC⟩ := hE A' (by dsimp [A']; linarith)
  let M := max C 1
  let C' := max M (Real.exp (M + 1))
  refine ⟨C', fun x hx q hq hqQ hqlog z hzlo hzhi => ?_⟩
  have hxM : M ≤ x := (le_max_left _ _).trans hx
  have hM : 1 ≤ M := le_max_right _ _
  have hxpos : 0 < x := zero_lt_one.trans_le (hM.trans hxM)
  let L := Real.log x
  have hL : M + 1 ≤ L := (Real.le_log_iff_exp_le hxpos).mpr ((le_max_right _ _).trans hx)
  have hL1 : 1 ≤ L := by linarith
  have hLpos : 0 < L := zero_lt_one.trans_le hL1
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpow : (q : ℝ) ^ (1 / 2 : ℝ) ≤ L ^ B := by
    calc
      _ ≤ (q : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
      _ ≤ _ := by simpa only [Real.rpow_one] using hqlog
  obtain ⟨hcard, hmoment⟩ := hC x ((le_max_left _ _).trans hxM) q hq hqQ
  have hsmall : ((E A' x q).card : ℝ) < 1 := by
    refine lt_of_le_of_lt hcard ?_
    calc
      _ ≤ M * (L ^ B) * L ^ (-2 * A') :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left _ _) hqpow (by positivity) (by linarith))
          (Real.rpow_nonneg hLpos.le _)
      _ = M * L ^ (B - 2 * A') := by
        rw [mul_assoc, ← Real.rpow_add hLpos, show B + -2 * A' = B - 2 * A' by ring]
      _ ≤ M * L ^ (-1 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A']; linarith)) (by linarith)
      _ < 1 := by
        rw [Real.rpow_neg hLpos.le, Real.rpow_one, ← div_eq_mul_inv, div_lt_one hLpos]
        linarith
  have hcardNat : (E A' x q).card < 1 := by exact_mod_cast hsmall
  have hEmpty : E A' x q = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hcardNat)
  have hm := hmoment z hzlo hzhi
  simp only [hEmpty, Finset.sdiff_empty] at hm
  refine hm.trans ?_
  have hsave : L ^ (-A') ≤ L ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [A']; linarith)
  have hK : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) := by positivity
  have hC'M : M ≤ C' := le_max_left _ _
  calc
    _ = C * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) * L ^ (-A') := by
      dsimp only [L]
      ring
    _ ≤ C' * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) * L ^ (-A) :=
      mul_le_mul (mul_le_mul_of_nonneg_right ((le_max_left C 1).trans hC'M) hK) hsave
        (Real.rpow_nonneg hLpos.le _) (by positivity)
    _ = C' * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      dsimp only [L]
      ring

end LeanLab.BHP1997.Task308
