import LeanLab.HelfgottMajor.DecompF6518

/-!
SPLIT of `DecompF6518.leaf_F6518_lower_le_3226` for FREE-nv-15 task7118. No existing Lean file
is edited. The target separates the zero offset into zero and nonzero cases. The two leaves are
the lower-half to upper-half envelope comparisons in these two cases. The assembly has no
admission of its own. AI wrote this Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor.DecompF7118

open Real

/-- LEAF. Zero offset case of the lower-half comparison. For a primitive complex character, the
lower-half envelope sum is at most 3.226 times the positive-half envelope sum when the offset is
zero, so the Gaussian branch is absent and only the exponential branch remains. -/
theorem leaf_F7118_lower_le_3226_delta_zero
    (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (T : ℝ)
    (hT : max (4 * π ^ 2 * |0|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if 0 = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |0|)) ^ 2))) ≤
    3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if 0 = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |0|)) ^ 2))) := by
  sorry

/-- LEAF. Nonzero offset case of the lower-half comparison. For a primitive complex character,
the lower-half envelope sum is at most 3.226 times the positive-half envelope sum when the
offset is nonzero, with both the exponential and Gaussian branches present. -/
theorem leaf_F7118_lower_le_3226_delta_nonzero
    (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (δ T : ℝ)
    (hδ : δ ≠ 0)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
    3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  sorry

/-- Assembly of the zero and nonzero offset leaves. The statement is the target statement of
`DecompF6518.leaf_F6518_lower_le_3226`, and the proof has no admission. -/
theorem leaf_F6518_lower_le_3226_F7118 (r : ℕ) [NeZero r] (ψ : DirichletCharacter ℂ r)
    (hψ : ψ.IsPrimitive) (hc : ψ⁻¹ ≠ ψ) (δ T : ℝ)
    (hT : max (4 * π ^ 2 * |δ|) 100 ≤ T) :
    (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ ρ.im < -T},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) ≤
    3.226 * (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction ψ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ 0 < ρ.im ∧ T < ρ.im},
      (ZeroCount1623.mult ψ ρ.val : ℝ) *
        (Real.exp (-0.1598 * ρ.val.im) +
          if δ = 0 then 0 else Real.exp (-0.1065 * (ρ.val.im / (π * |δ|)) ^ 2))) := by
  by_cases hδ : δ = 0
  · simpa [hδ] using leaf_F7118_lower_le_3226_delta_zero r ψ hψ hc T hT
  · exact leaf_F7118_lower_le_3226_delta_nonzero r ψ hψ hc δ T hδ hT

end LeanLab.HelfgottMajor.DecompF7118
