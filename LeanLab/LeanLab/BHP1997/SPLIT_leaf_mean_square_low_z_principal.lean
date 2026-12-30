/-
Split of `LeanLab.BHP1997.LowerShortC165.leaf_mean_square_low_z_principal`, the principal
character part of the short-window mean square on the shortest windows, into three sub-bands of
the shift `z`. Each leaf keeps the hypotheses of the sealed statement and the same bound, but
only on its own sub-band of `z`, with its own constant. The assembly splits on which sub-band `z`
lies in and absorbs the three constants into one.

The leaves are open; the assembly is complete and uses no `sorry`.
-/
import LeanLab.BHP1997.SPLIT_leaf_mean_square_low_z

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Leaves -/

/-- LEAF: the lowest third of the short-window band for the principal character part of the
short-window mean square, for `z` between `q * sieveQ ε x` over `6 * x ^ (11 / 20 + ε)` and
`q * sieveQ ε x` over `3 * x ^ (11 / 20 + ε)`. The integral of the squared norm of the principal
character window sum minus the constant centre over the log of `x ^ (11 / 20 + ε)` is bounded by
a constant times the square of `q * sieveQ ε x`, times `x ^ (11 / 20 + ε)`, times the minus `A`
power of the log of `x`. This is the shortest sub-band of the principal character mean square,
where the contour main term is replaced by the constant centre. -/
theorem leaf_mean_square_low_z_principal_low_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the middle third of the short-window band for the principal character part of the
short-window mean square, for `z` between `q * sieveQ ε x` over `3 * x ^ (11 / 20 + ε)` and
`2 * q * sieveQ ε x` over `3 * x ^ (11 / 20 + ε)`. The same squared-norm integral is bounded by
a constant times the square of `q * sieveQ ε x`, times `x ^ (11 / 20 + ε)`, times the minus `A`
power of the log of `x`. This is the middle sub-band of the principal character mean square,
where the contour main term is replaced by the constant centre. -/
theorem leaf_mean_square_low_z_principal_mid_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ 2 * (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the highest third of the short-window band for the principal character part of the
short-window mean square, for `z` between `2 * q * sieveQ ε x` over `3 * x ^ (11 / 20 + ε)` and
`q * sieveQ ε x` over `x ^ (11 / 20 + ε)`. The same squared-norm integral is bounded by a
constant times the square of `q * sieveQ ε x`, times `x ^ (11 / 20 + ε)`, times the minus `A`
power of the log of `x`. This is the largest-shift sub-band of the principal character mean
square, where the contour main term is replaced by the constant centre. -/
theorem leaf_mean_square_low_z_principal_high_band (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, 2 * (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Assembly -/

theorem leaf_mean_square_low_z_principal_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C1, hC1⟩ :=
    leaf_mean_square_low_z_principal_low_band h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C2, hC2⟩ :=
    leaf_mean_square_low_z_principal_mid_band h4 h9 ω hω hz hε hε8 A hA
  obtain ⟨C3, hC3⟩ :=
    leaf_mean_square_low_z_principal_high_band h4 h9 ω hω hz hε hε8 A hA
  refine ⟨|C1| + |C2| + |C3| + 2, fun x hx q hq hqQ hq4A z hzlo hzhi => ?_⟩
  have hx1 : C1 ≤ x := by linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg C3]
  have hx2 : C2 ≤ x := by linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C3]
  have hx3 : C3 ≤ x := by linarith [le_abs_self C3, abs_nonneg C1, abs_nonneg C2]
  have hxg : 1 < x := by linarith [abs_nonneg C1, abs_nonneg C2, abs_nonneg C3]
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hxg.le
  have hY : (0:ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hq2 : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hLA : (0:ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hR : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
    mul_nonneg (mul_nonneg hq2 hY) hLA
  have hK1 : C1 ≤ |C1| + |C2| + |C3| + 2 := by
    linarith [le_abs_self C1, abs_nonneg C2, abs_nonneg C3]
  have hK2 : C2 ≤ |C1| + |C2| + |C3| + 2 := by
    linarith [le_abs_self C2, abs_nonneg C1, abs_nonneg C3]
  have hK3 : C3 ≤ |C1| + |C2| + |C3| + 2 := by
    linarith [le_abs_self C3, abs_nonneg C1, abs_nonneg C2]
  have absorb : ∀ Cm : ℝ, Cm ≤ |C1| + |C2| + |C3| + 2 →
      Cm * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        (|C1| + |C2| + |C3| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro Cm hCm
    have h2 : Cm * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) ≤
        (|C1| + |C2| + |C3| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
      mul_le_mul_of_nonneg_right hCm hR
    linarith [h2,
      show Cm * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = Cm * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring,
      show (|C1| + |C2| + |C3| + 2) * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A)
        = (|C1| + |C2| + |C3| + 2) *
          (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring]
  by_cases hlow : z ≤ (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε))
  · exact (hC1 x hx1 q hq hqQ hq4A z hzlo hlow).trans (absorb C1 hK1)
  · have hlow' : (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) < z := lt_of_not_ge hlow
    by_cases hmid : z ≤ 2 * (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε))
    · exact (hC2 x hx2 q hq hqQ hq4A z hlow'.le hmid).trans (absorb C2 hK2)
    · have hmid' : 2 * (q * sieveQ ε x : ℝ) / (3 * x ^ (11 / 20 + ε)) < z := lt_of_not_ge hmid
      exact (hC3 x hx3 q hq hqQ hq4A z hmid'.le hzhi).trans (absorb C3 hK3)

end LeanLab.BHP1997.LowerShortC165
