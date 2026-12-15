/-
Pintz 2018 page 33, displays 10.7 to 10.11.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.TallWindow839
import LeanLab.LPZ2007.TruncationCoefficients839

namespace LeanLab.LPZ2007

open Real

/-- A pair with one tall mode saves a power on the original reduced cells.
The second mode is controlled by its full-period energy. -/
theorem eq25_tall_pair_power_error839 :
    ∃ C : ℝ, 0 < C ∧ ∀ {r s n : ℕ} (χ : DirichletCharacter ℂ r)
      (ψ : DirichletCharacter ℂ s), 0 < r → 0 < s → χ.IsPrimitive → ψ.IsPrimitive →
      0 < n → Even n → ∀ (X L : ℕ), 0 < L → L ≤ X → ∀ P ε κ : ℝ, 0 ≤ P →
      ∀ ρ ω : ℂ, ρ.re ≤ 1 → ω.re ≤ 1 → ρ.im ≠ 0 →
      |ρ.im| ≤ (⌊(X : ℝ) ^ (1 - ε)⌋₊ : ℝ) + 1 →
      (X : ℝ) ^ (1 + κ) ≤ (L : ℝ) * |ρ.im| →
      P / ((X : ℝ) * r) ≤ 1 / (2 * (L : ℝ)) →
      P / ((X : ℝ) * s) ≤ 1 / 2 →
      ‖eq25ShortPair836 χ ψ X P n (eq25ZeroMode836 X ε ρ) (eq25ZeroMode836 X ε ω)‖ ≤
        C * sing n * (X : ℝ) ^ (1 - κ) := by
  obtain ⟨C, hC, hpair⟩ := eq25_short_pair_l2_bound839
  let A := √(48 * π ^ 4)
  have hA : 0 < A := Real.sqrt_pos_of_pos (by positivity [Real.pi_pos])
  refine ⟨C * A, mul_pos hC hA, ?_⟩
  intro r s n χ ψ hr hs hχ hψ hn heven X L hL hLX P ε κ hP ρ ω hρ hω hγ hheight hprod hwidth hwidth'
  have hX : 0 < (X : ℝ) := by exact_mod_cast hL.trans_le hLX
  have hδ : 0 ≤ P / ((X : ℝ) * r) := by positivity
  have hδ' : 0 ≤ P / ((X : ℝ) * s) := by positivity
  have hcont (z : ℂ) : Continuous (eq25ZeroMode836 X ε z) := by
    unfold eq25ZeroMode836 e
    fun_prop
  let width (j : ℕ) := P / ((X : ℝ) * j)
  let E (j : ℕ) (z : ℂ) := ∫ η in -width j..width j, ‖eq25ZeroMode836 X ε z η‖ ^ 2
  have hE1 : E r ρ ≤ 48 * π ^ 4 * (X : ℝ) ^ (1 - 2 * κ) :=
    eq25_tall_zero_mode_energy839 X L hL hLX ε κ ρ hρ hγ hheight hprod hδ hwidth
  have hE2 : E s ω ≤ X := by
    have hδw : 0 ≤ width s := hδ'
    have hwidthw : width s ≤ 1 / 2 := hwidth'
    have hb := eq25_mixed_mode_energy836 X ε ω ω hω hω (s := -(1 / 2 : ℝ))
      (lo := -width s) (hi := width s) (neg_le_neg hwidthw)
      (by linarith only [hδw]) (by linarith only [hwidthw])
    simpa only [E, norm_mul, pow_two] using hb
  have hsave : √(E r ρ) * √(E s ω) ≤ A * (X : ℝ) ^ (1 - κ) := by
    calc
      _ ≤ √(48 * π ^ 4 * (X : ℝ) ^ (1 - 2 * κ)) * √(X : ℝ) :=
        mul_le_mul (Real.sqrt_le_sqrt hE1) (Real.sqrt_le_sqrt hE2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ (48 : ℝ) * π ^ 4), mul_assoc,
          Real.sqrt_eq_rpow (X : ℝ), Real.sqrt_eq_rpow ((X : ℝ) ^ (1 - 2 * κ)),
          ← Real.rpow_mul hX.le, ← Real.rpow_add hX]
        congr 2
        ring
  calc
    _ ≤ C * sing n * (√(E r ρ) * √(E s ω)) :=
      hpair χ ψ hr hs hχ hψ hn heven hX hP _ _ (hcont ρ) (hcont ω)
    _ ≤ C * sing n * (A * (X : ℝ) ^ (1 - κ)) :=
      mul_le_mul_of_nonneg_left hsave (mul_nonneg hC.le (Lemma62Port.sing_nonneg' n))
    _ = _ := by ring

end LeanLab.LPZ2007
