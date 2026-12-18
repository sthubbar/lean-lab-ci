import LeanLab.LanguascoPintzZaccagnini2007.JutilaBilinearAverage864
import LeanLab.Perelli1996.TotientRatio320

namespace LeanLab.LPZ2007

open Finset

noncomputable section

/-- The contour errors in Jutila pages 53 and 54 are summable over the pair
index set with the character weights of display 3.7.
AI wrote the Lean code. Goldbach is open. -/
theorem jutila_weighted_remainder_total864 (ε : ℝ) (hε : 0 < ε) (hsmall : ε ≤ 1 / 100) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} (S : Finset ι) (q : ι → ℕ) (η : ι → ℂ)
      (E : ι → ι → ℂ) (D α M K : ℝ), Real.exp 1 ≤ D → 1 - ε ≤ α → α ≤ 1 →
      jutZ1_1129 ε D ^ (1 - ε) ≤ M → 0 ≤ K →
      (∀ j ∈ S, 1 ≤ q j ∧ (q j : ℝ) ≤ D ∧ ‖η j‖ = (q j : ℝ) / Nat.totient (q j)) →
      (∀ j ∈ S, ∀ k ∈ S, ‖E j k‖ ≤ K * D ^ (1 / 2 : ℝ) * M ^ (ε - 1) * (jutR1129 ε D) ^ 2) →
      (∑ j ∈ S, ∑ k ∈ S, ‖η j‖ * ‖η k‖ * ‖E j k‖) ≤
        C * K * (S.card : ℝ) ^ 2 * (jutx1129 ε D) ^ (2 * α - 2) := by
  obtain ⟨C, hC, hscale⟩ := jutila_contour_scale_upper864 ε hε hsmall
  refine ⟨16 * C, by positivity, ?_⟩
  intro ι S q η E D α M K hD hα hα₁ hM hK hq hE
  have hD₀ := (Real.exp_pos 1).trans_le hD
  have hlog : 1 ≤ Real.log D := by simpa using Real.log_le_log (Real.exp_pos 1) hD
  have hw (j : ι) (hj : j ∈ S) : ‖η j‖ ≤ 4 * Real.log D := by
    obtain ⟨hq₁, hqD, rflη⟩ := hq j hj
    have hq₀ : 0 < q j := by omega
    have hqR : 0 < (q j : ℝ) := by exact_mod_cast hq₀
    rw [rflη]
    exact (LeanLab.Perelli1996.TotientRatio320.ratio_le_log _ hq₀).trans
      (by linarith [Real.log_le_log hqR hqD])
  have hPair (j : ι) (hj : j ∈ S) (k : ι) (hk : k ∈ S) :
      ‖η j‖ * ‖η k‖ * ‖E j k‖ ≤ 16 * C * K * (jutx1129 ε D) ^ (2 * α - 2) := by
    calc
      _ ≤ (4 * Real.log D * (4 * Real.log D)) *
          (K * D ^ (1 / 2 : ℝ) * M ^ (ε - 1) * (jutR1129 ε D) ^ 2) := by
        apply mul_le_mul _ (hE j hj k hk) (norm_nonneg _) (by positivity)
        exact mul_le_mul (hw j hj) (hw k hk) (norm_nonneg _) (by positivity)
      _ = (16 * K) * (D ^ (1 / 2 : ℝ) * M ^ (ε - 1) *
          (jutR1129 ε D) ^ 2 * Real.log D ^ 2) := by ring
      _ ≤ (16 * K) * (C * (jutx1129 ε D) ^ (2 * α - 2)) :=
        mul_le_mul_of_nonneg_left (hscale D α M hD hα hα₁ hM) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _j ∈ S, ∑ _k ∈ S, 16 * C * K * (jutx1129 ε D) ^ (2 * α - 2) :=
      sum_le_sum fun j hj => sum_le_sum (hPair j hj)
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutila_weighted_remainder_total864
