/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.RestrictedDivisorMoments
import LeanLab.Teravainen2016.LevelSetLarge1122b
import LeanLab.Teravainen2016.EnvelopingFourierSplit
import LeanLab.Teravainen2016.BohrFourier

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The restricted divisor weighted Fourier energy in Green and Tao, display
4.6, over one period with positive representatives. -/
theorem restricted_divisor_fourier_energy {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 1 ≤ M → ∀ B : Finset ℕ, B ⊆ range M →
      ∑ n ∈ range M, ‖∑ b ∈ B, eC (-((b : ℝ) * (n + 1) / M))‖^2 *
        (((Icc 1 B.card).filter (fun d => d ∣ n + 1)).card : ℝ) ≤
          C * M * (B.card : ℝ)^(1 + ε) := by
  obtain ⟨C, hC, H⟩ := restricted_divisor_energy hε
  refine ⟨C, hC, ?_⟩
  intro M hM B hB
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (show 1 + ε ≠ 0 by linarith)]
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  let E := fun n : ℕ => ‖∑ b ∈ B, eC (-((b : ℝ) * n / M))‖^2
  have hper : E M = E 0 := by
    have ht (b : ℕ) : eC (-(b : ℝ)) = 1 := by
      simpa using efs_eC_int (-(b : ℤ))
    have h0 : eC 0 = 1 := by simp [eC]
    simp only [E, Nat.cast_zero, mul_zero, zero_div, neg_zero, h0, mul_div_cancel_right₀ _ hM0, ht]
  have htotal : ∑ n ∈ range M, E (n+1) ≤ (M : ℝ) * B.card := by
    have h := sum_range_succ' E M
    rw [sum_range_succ, hper] at h
    have hp := LevelSet1122b.dual_parseval M hM B hB (fun _ => 1)
    have hp' : ∑ n ∈ range M, E n = (M : ℝ) * B.card := by simpa [E] using hp
    linarith
  have hmax (n : ℕ) : E n ≤ (B.card : ℝ)^2 := by
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (norm_sum_le _ _).trans
    simp [eC_norm]
  simpa only [E, Nat.cast_add, Nat.cast_one] using H M B.card hne.card_pos
    (fun n => E (n+1)) (fun _ _ => sq_nonneg _) (fun n _ => hmax _) htotal

end LeanLab.Teravainen2016
