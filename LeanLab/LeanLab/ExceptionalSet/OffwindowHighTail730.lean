import LeanLab.ExceptionalSet.BhowmikGrimmelt2026
import LeanLab.ExceptionalSet.MangoldtTailEnergy730
import LeanLab.ExceptionalSet.ModelTailEnergy730

/-!
The high frequency part of the off window energy estimate.
The model and its coefficients are from Pintz and Althöfer pages 5 and 8.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a

open MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel (FX memLp_FX_sq)
open LeanLab.ExceptionalSet.PintzAlthofer2026Model (Vfun memLp_Vfun)
open OfwHighTail (mangoldt_tail_energy model_tail_energy)

private theorem summable_high_tail_sq (f : AddCircle (1 : ℝ) → ℂ) (hf : MemLp f 2 haarAddCircle) (X : ℕ) :
    Summable (fun n : ℤ => if ((X ^ 2 : ℕ) : ℤ) < n then ‖fourierCoeff f n‖ ^ 2 else 0) := by
  have hs := (hasSum_sq_fourierCoeff (hf.toLp f)).summable
  rw [fourierCoeff_congr_ae (MemLp.coeFn_toLp hf)] at hs
  exact Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs <;> first | exact le_rfl | positivity) hs

/-- The combined high frequency tail of the finite generating function and the cut model.
This supplies the exact admitted high tail input. -/
theorem offwindow_high_tail_energy (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (_hΘ2 : Θ < 3 / 4)
    (_hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (_hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  obtain ⟨C₁, hC₁, X₁, h₁⟩ := mangoldt_tail_energy
  obtain ⟨C₂, hC₂, X₂, h₂⟩ := model_tail_energy
  refine ⟨2 * (C₁ + C₂), by positivity, max 1 (max X₁ X₂), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := (le_max_left _ _).trans hX
  have hX1R : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0 : ℝ) < X := by linarith
  let f : AddCircle (1 : ℝ) → ℂ := fun t => FX X (X ^ 2) t ^ 2
  let g : AddCircle (1 : ℝ) → ℂ := Vfun X (Nat.sqrt X) (Nat.sqrt X)
  have hf : MemLp f 2 haarAddCircle := memLp_FX_sq (X : ℝ) (X ^ 2)
  have hg : MemLp g 2 haarAddCircle := memLp_Vfun hX0 _ _
  have hlinear : ∀ n, fourierCoeff (f - g) n = fourierCoeff f n - fourierCoeff g n := by
    intro n
    unfold fourierCoeff
    simp_rw [Pi.sub_apply, smul_sub]
    exact integral_sub ((hf.integrable one_le_two).fourier_smul _) ((hg.integrable one_le_two).fourier_smul _)
  let energy : (AddCircle (1 : ℝ) → ℂ) → ℤ → ℝ :=
    fun u n => if ((X ^ 2 : ℕ) : ℤ) < n then ‖fourierCoeff u n‖ ^ 2 else 0
  have hpoint : ∀ n, energy (f - g) n ≤ 2 * energy f n + 2 * energy g n := by
    intro n
    dsimp only [energy]
    split_ifs
    · rw [hlinear]
      have hp := norm_sub_le (fourierCoeff f n) (fourierCoeff g n)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hp 2, sq_nonneg (‖fourierCoeff f n‖ - ‖fourierCoeff g n‖)]
    · norm_num
  have hsf : Summable (energy f) := summable_high_tail_sq f hf X
  have hsg : Summable (energy g) := summable_high_tail_sq g hg X
  have hsfg : Summable (energy (f - g)) := summable_high_tail_sq (f - g) (hf.sub hg) X
  have hsum := hsfg.tsum_le_tsum hpoint ((hsf.mul_left 2).add (hsg.mul_left 2))
  rw [(hsf.mul_left 2).tsum_add (hsg.mul_left 2), tsum_mul_left, tsum_mul_left] at hsum
  have hb₁ : ∑' n, energy f n ≤ C₁ * (X : ℝ) ^ (5 / 2 : ℝ) := h₁ X (by omega)
  have hb₂ : ∑' n, energy g n ≤ C₂ * (X : ℝ) ^ (5 / 2 : ℝ) := h₂ X (by omega)
  have hpow := Real.rpow_le_rpow_of_exponent_le hX1R
    (show (5 / 2 : ℝ) ≤ 3 / 2 + 2 * Θ + ε by linarith)
  change (∑' n, energy (f - g) n) ≤ _
  calc
    _ ≤ 2 * (∑' n, energy f n) + 2 * (∑' n, energy g n) := hsum
    _ ≤ 2 * (C₁ + C₂) * (X : ℝ) ^ (5 / 2 : ℝ) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)

end LeanLab.ExceptionalSet.BG2026.Decomp522a

#print axioms LeanLab.ExceptionalSet.BG2026.Decomp522a.offwindow_high_tail_energy
