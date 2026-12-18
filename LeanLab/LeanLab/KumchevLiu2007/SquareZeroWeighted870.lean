import LeanLab.KumchevLiu2007.SquareZeroIncrements870
import LeanLab.PerelliPintz1992.Decomp97a

/-!
Liu and Zhan 1997, Lemma 5.1, pages 388 and 389.
Apply the unit-height count to the increment kernel.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open LeanLab.PerelliPintz1992.Section6
open scoped Classical

theorem square_zero_increment_energy_of_unit_count {Y u T B : ℝ} (hY : 0 < Y)
    (hu : 0 ≤ u) (huY : u ≤ Y) (hB : 0 ≤ B) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ, ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ B) :
    (∫ t in Y / 4..Y,
      ‖∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ^ 2) ≤
      128 * u ^ 2 * B * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * Y ^ (ρ.re - 1) := by
  let K := ⌈2 * T⌉₊
  let C := 4 * B * (1 + Real.log ((K : ℝ) + 1))
  let w (ρ : ℂ) := Y ^ ((ρ.re - 1) / 2)
  have hrow (ρ : ℂ) (hρ : ρ ∈ Z) : (∑ z ∈ Z, (m z : ℝ) / max 1 |ρ.im - z.im|) ≤ C := by
    simp_rw [abs_sub_comm ρ.im]
    refine zero_kernel_row_bound Z (fun z => (m z : ℝ)) Complex.im ρ.im B K
      (fun _ _ => Nat.cast_nonneg _) hB ?_ hunit
    intro z hz
    exact (abs_sub _ _).trans ((add_le_add (hZ z hz).2.2 (hZ ρ hρ).2.2).trans
      (by rw [← two_mul]; exact Nat.le_ceil _))
  have hSchur := weighted_zero_pair_schur Z (fun z => (m z : ℝ)) w Complex.im C
    (fun _ _ => Nat.cast_nonneg _) hrow
  have hpower (ρ z : ℂ) : Y ^ ((ρ.re + z.re) / 2 - 1) = w ρ * w z := by
    dsimp only [w]
    rw [← Real.rpow_add hY]
    congr 1
    ring
  have hweight (ρ : ℂ) : w ρ ^ 2 = Y ^ (ρ.re - 1) := by
    dsimp only [w]
    rw [← Real.rpow_two, ← Real.rpow_mul hY.le]
    congr 1
    ring
  have hE := square_zero_increment_sum_energy_le hY hu huY Z id (fun ρ => (m ρ : ℂ))
    (fun ρ hρ => ⟨(hZ ρ hρ).1.le, (hZ ρ hρ).2.1⟩) (fun ρ hρ h => by
      change ρ = 0 at h
      simpa [h] using (hZ ρ hρ).1)
  simp only [id_eq, Complex.norm_natCast, hpower] at hE
  refine hE.trans ?_
  have hPair (ρ z : ℂ) : (m ρ : ℝ) * (m z : ℝ) *
      (128 * (w ρ * w z) / (1 + |ρ.im - z.im|)) ≤
        128 * ((m ρ : ℝ) * (m z : ℝ) * w ρ * w z / max 1 |ρ.im - z.im|) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    have hden : max 1 |ρ.im - z.im| ≤ 1 + |ρ.im - z.im| :=
      max_le (by linarith [abs_nonneg (ρ.im - z.im)]) (by linarith)
    have hnum : (m ρ : ℝ) * (m z : ℝ) * (128 * (w ρ * w z)) =
        128 * ((m ρ : ℝ) * (m z : ℝ) * w ρ * w z) := by ring
    rw [hnum]
    apply div_le_div_of_nonneg_left _ (lt_of_lt_of_le one_pos (le_max_left _ _)) hden
    dsimp only [w]
    positivity
  calc
    _ ≤ u ^ 2 / 4 * ∑ ρ ∈ Z, ∑ z ∈ Z,
        128 * ((m ρ : ℝ) * (m z : ℝ) * w ρ * w z / max 1 |ρ.im - z.im|) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ =>
        Finset.sum_le_sum fun z _ => hPair ρ z) (by positivity)
    _ ≤ u ^ 2 / 4 * (128 * (C * ∑ ρ ∈ Z, (m ρ : ℝ) * w ρ ^ 2)) := by
      simp_rw [← Finset.mul_sum]
      gcongr
    _ = _ := by simp only [hweight, C, K]; ring

end LeanLab.KumchevLiu2007.BlockSplit628
