/-
Split of `LeanLab.BHP1997.LowerShortC165.leaf_mean_square_high_z_principal`, the principal
character part of the mean square of the short window sum on the longest windows, as one NEW file.

The longest-window band of the shift `z` for the principal character is cut into a lower
sub-band and an upper sub-band, and each leaf keeps the same hypotheses and the same bound, only
on its own sub-band, with its own constant. The assembly case splits on which sub-band `z` lies in
and absorbs the difference of constants into one. This mirrors the cut used for the non-principal
part in the sibling split file; here there is no family to carry through, since the principal
character is a single term.

The leaves are open; the assembly is complete and uses no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_mean_square_high_z

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Leaves -/

/-- LEAF: the lower half of the longest-window band for the principal character part of the
short-window mean square: for `z` between twice and three times `q * sieveQ ε x` over
`x ^ (11 / 20 + ε)`, the `y` integral of the squared norm of the principal character window sum
minus the constant centre over the log of `x ^ (11 / 20 + ε)` is at most `C` times the square of
`q * sieveQ ε x`, times `x ^ (11 / 20 + ε)`, times the minus `A` power of the log of `x`, with its
own constant. This is the bottom sub-band of the principal character mean square on the longest
windows, where the contour main term is replaced by the constant centre and the resulting bound is
assembled on this sub-band only. -/
theorem leaf_mean_square_high_z_principal_lower_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 3 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the upper half of the longest-window band for the principal character part of the
short-window mean square: for `z` between three and six times `q * sieveQ ε x` over
`x ^ (11 / 20 + ε)`, the `y` integral of the squared norm of the principal character window sum
minus the constant centre over the log of `x ^ (11 / 20 + ε)` is at most `C` times the square of
`q * sieveQ ε x`, times `x ^ (11 / 20 + ε)`, times the minus `A` power of the log of `x`, with its
own constant. This is the top sub-band of the principal character mean square on the longest
windows, where the contour main term is replaced by the constant centre and the resulting bound is
assembled on this sub-band only. -/
theorem leaf_mean_square_high_z_principal_upper_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, 3 * q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Assembly -/

theorem leaf_mean_square_high_z_principal_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 6 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    leaf_mean_square_high_z_principal_lower_band h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, hC2⟩ :=
    leaf_mean_square_high_z_principal_upper_band h4 h9 ω hω hz hε hε8 A hA
  refine ⟨|C1| + |C2| + 2, fun x hx q hq hqQ hq4A z hzlo hzhi => ?_⟩
  have hx1 : C1 ≤ x := by linarith [le_abs_self C1, abs_nonneg C2]
  have hx2 : C2 ≤ x := by linarith [le_abs_self C2, abs_nonneg C1]
  have hxg : 1 < x := by linarith [abs_nonneg C1, abs_nonneg C2]
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hxg.le
  have hY : (0:ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hq2 : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hLA : (0:ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hR : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg hq2 hY) hLA
  have hle1 : C1 ≤ |C1| + |C2| + 2 := by linarith [le_abs_self C1, abs_nonneg C2]
  have hle2 : C2 ≤ |C1| + |C2| + 2 := by linarith [le_abs_self C2, abs_nonneg C1]
  by_cases hz3 : z ≤ 3 * q * sieveQ ε x / x ^ (11 / 20 + ε)
  · have hp := hC1 x hx1 q hq hqQ hq4A z hzlo hz3
    refine hp.trans ?_
    have h2 : C1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
        (|C1| + |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right hle1 hR
    linarith [h2,
      show C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring,
      show (|C1| + |C2| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = (|C1| + |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring]
  · have hz3' : 3 * q * sieveQ ε x / x ^ (11 / 20 + ε) < z := lt_of_not_ge hz3
    have hp := hC2 x hx2 q hq hqQ hq4A z hz3'.le hzhi
    refine hp.trans ?_
    have h2 : C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
        (|C1| + |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right hle2 hR
    linarith [h2,
      show C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring,
      show (|C1| + |C2| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = (|C1| + |C2| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring]

end LeanLab.BHP1997.LowerShortC165
