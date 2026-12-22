import LeanLab.BHP1997.ShortConditions308

/-!
P0069 page 3 display 1.9. Constant scaling of the density and coefficient
scales the squared error by the square of that constant.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Task308

open Complex DecompC165b

/-- Display 1.9 is preserved by a fixed real scaling of the weight and density.
The same exceptional character sets serve before and after the scaling. -/
theorem short_mean_square_smul {ε v : ℝ} {b : ℝ → ℕ → ℝ}
    (h : ShortMeanSquare ε v b) (r : ℝ) :
    ShortMeanSquare ε (r * v) (fun x m => r * b x m) := by
  classical
  obtain ⟨E, hE⟩ := h
  refine ⟨E, fun A hA => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA
  let M : ℝ := max C 1 * max 1 (‖(r : ℂ)‖ ^ 2)
  have hM : max C 1 ≤ M := le_mul_of_one_le_right (by positivity) (le_max_left _ _)
  have hCM : C ≤ M := (le_max_left _ _).trans hM
  have h1M : 1 ≤ M := (le_max_right _ _).trans hM
  have hscale : ‖(r : ℂ)‖ ^ 2 * C ≤ M := by
    calc
      _ ≤ ‖(r : ℂ)‖ ^ 2 * max C 1 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
      _ ≤ max 1 (‖(r : ℂ)‖ ^ 2) * max C 1 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = M := mul_comm _ _
  refine ⟨M, fun x hx q hq hqQ => ?_⟩
  have hx1 : 1 ≤ x := h1M.trans hx
  have hY : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨hcard, hms⟩ := hC x (hCM.trans hx) q hq hqQ
  constructor
  · exact hcard.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCM (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hlog _))
  · intro z hz1 hz2
    let Y := x ^ (11 / 20 + ε)
    have hnorm (χ : DirichletCharacter ℂ q) (y : ℝ) :
        ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            (((r * b x m : ℝ) : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * ((r * v : ℝ) : ℂ) / Real.log Y)‖ ^ 2 =
          ‖(r : ℂ)‖ ^ 2 *
            ‖∑ m ∈ (rightInterval ε x).filter
                (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
              ((b x m : ℂ) * χ (m : ZMod q) -
                Thm2.delta χ * (v : ℂ) / Real.log Y)‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul, Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro m hm
      simp only [Complex.ofReal_mul]
      ring
    change (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
      ∫ y in (Y / 2)..(3 * Y),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          (((r * b x m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((r * v : ℝ) : ℂ) / Real.log Y)‖ ^ 2) ≤ _
    simp_rw [hnorm, intervalIntegral.integral_const_mul, ← Finset.mul_sum]
    have hmoment := mul_le_mul_of_nonneg_left (hms z hz1 hz2) (sq_nonneg ‖(r : ℂ)‖)
    refine hmoment.trans ?_
    calc
      _ = ((‖(r : ℂ)‖ ^ 2 * C) * ((q : ℝ) * sieveQ ε x) ^ 2) *
          Y * Real.log x ^ (-A) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hscale (sq_nonneg _)) hY)
        (Real.rpow_nonneg hlog _)

end LeanLab.BHP1997.Task308
