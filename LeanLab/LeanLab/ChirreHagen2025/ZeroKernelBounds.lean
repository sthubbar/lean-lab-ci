import LeanLab.ChirreHagen2025.Decomp536a
import LeanLab.ChirreHagen2025.Decomp536aSplitMassP2
import LeanLab.ChirreHagen2025.ZeroBounds122

/-!
Chirre and Hagen, arXiv 2512.23534, page 3, equations 2.2 and 2.3.
The critical-line kernels are absolutely summable by comparison with the reciprocal mass.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ChirreHagen2025.ZeroKernelBounds

open ZeroBounds122

/-- Page 3, convergence of the sums in equations 2.2 and 2.3.
The comparison applies to every positive kernel parameter and every real ordinate. -/
theorem zeroKernel_summable (a t : ℝ) (ha : 0 < a) : Summable (zeroKernel a t) := by
  let Z := {z : ℂ // riemannZeta z = 0 ∧ z.re = 1 / 2}
  let mass : Z → ℝ := fun ρ => (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
    ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖
  have hm : Summable mass := by
    refine summable_of_sum_le (c := 0.047) (fun ρ => div_nonneg (Nat.cast_nonneg _)
      (norm_nonneg _)) (fun u => ?_)
    have h := Decomp536a.verified_reciprocal_mass (u.map ⟨Subtype.val, Subtype.val_injective⟩)
      (fun z hz => by
        obtain ⟨ρ, _, rfl⟩ := Finset.mem_map.mp hz
        change riemannZeta (ρ : ℂ) = 0 ∧ 0 < (ρ : ℂ).re ∧ (ρ : ℂ).re < 1
        rw [ρ.2.2]
        exact ⟨ρ.2.1, by norm_num, by norm_num⟩)
    rwa [Finset.sum_map] at h
  let C := 2 + (1 / 4 + 2 * t ^ 2) / a
  apply (hm.mul_left C).of_nonneg_of_le
  · intro ρ
    unfold zeroKernel
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  intro ρ
  change (analyticOrderNatAt riemannZeta (ρ : ℂ) : ℝ) /
      (a + (t - (ρ : ℂ).im) ^ 2) ≤ C * mass ρ
  have hn : ‖(ρ : ℂ) * ((ρ : ℂ) - 1)‖ = 1 / 4 + (ρ : ℂ).im ^ 2 :=
    Decomp536aSplitMassP2.norm_mul_sub_one_of_re_half _ ρ.2.2
  have hfactor : 1 / 4 + (ρ : ℂ).im ^ 2 ≤ C * (a + (t - (ρ : ℂ).im) ^ 2) := by
    have he : C * a = 2 * a + (1 / 4 + 2 * t ^ 2) := by
      dsimp [C]
      field_simp
    have hc : 2 ≤ C := by
      dsimp [C]
      linarith [div_nonneg (show 0 ≤ (1 / 4 : ℝ) + 2 * t ^ 2 by positivity) ha.le]
    have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (t - (ρ : ℂ).im))
    rw [mul_add, he]
    nlinarith [sq_nonneg (2 * t - (ρ : ℂ).im)]
  dsimp only [mass]
  rw [hn, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannZeta ρ))

end LeanLab.ChirreHagen2025.ZeroKernelBounds
