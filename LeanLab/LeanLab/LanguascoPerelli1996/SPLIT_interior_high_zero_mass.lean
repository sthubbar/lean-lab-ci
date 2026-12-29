import LeanLab.LanguascoPerelli1996.Decomp545a

/-!
Split of the high interior zero mass estimate of Decomp545a.
The first step is the elementary clipped cell reduction. The second step
is the analytic zero primitive mean square estimate against the correlation
bracket. The assembly adds the two constants and exponents.
-/

namespace LeanLab.LanguascoPerelli1996.Decomp545a
open Real Filter MeasureTheory intervalIntegral
open scoped Classical

/-- LEAF. Elementary cell reduction for the high interior zero band.
For every unit cell of the interior region both clipped endpoints of the
window lie in the rounded support interval. Bounding the difference of the
two endpoint primitives by the sum of squared norms and summing the
contiguous unit cells gives the integral over the support plus the single
boundary value at the right endpoint. -/
theorem interior_high_zero_mass_cell_reduction (X Y : ℝ)
    (q : ℕ) [NeZero q] (a L : ℕ) (W K : ℝ)
    (hX : 16 ≤ X) (hY : X / 4 ≤ Y) (hY2 : Y ≤ 2 * X)
    (hL : 0 < L) (hWK : W ≤ K) :
    zeroMass X Y q a L 1 W K ≤
      4 * ((∫ x in (lowerEndpoint X)..(⌊Y⌋₊ : ℝ),
          ‖zeroPrimitive x W K q a‖ ^ 2) +
        ‖zeroPrimitive (⌊Y⌋₊ : ℝ) W K q a‖ ^ 2) := by
  sorry

/-- LEAF. High zero primitive mean square estimate against the correlation
bracket. On GRH the squared norm of the actual high band zero primitive,
integrated over the rounded support interval, together with its right
endpoint value, is bounded by a constant times X to the power two plus delta
times the display 15 correlation bracket. -/
theorem interior_high_zero_primitive_l2_correlation :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q →
        ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ W : ℝ, 1 ≤ W → W ≤ X ^ 2 →
          (∫ x in (lowerEndpoint X)..(⌊Y⌋₊ : ℝ),
              ‖zeroPrimitive x W (X ^ 2) q a‖ ^ 2) +
            ‖zeroPrimitive (⌊Y⌋₊ : ℝ) W (X ^ 2) q a‖ ^ 2 ≤
              A * X ^ (2 + δ) * correlationBracket X W (X ^ 2) q a := by
  sorry

/-- Assembly of the split high interior zero mass estimate from the cell
reduction and the zero primitive mean square bound. -/
theorem interior_high_zero_mass_split :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q →
        ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ L : ℕ, 0 < L →
          ∀ W : ℝ, 1 ≤ W → W ≤ X ^ 2 →
            zeroMass X Y q a L 1 W (X ^ 2) ≤
              A * X ^ (2 + δ) * correlationBracket X W (X ^ 2) q a := by
  intro hG δ hδ
  obtain ⟨A0, X0, hA0, hX0, hBound⟩ :=
    interior_high_zero_primitive_l2_correlation hG δ hδ
  refine ⟨4 * A0, X0, by positivity, hX0, ?_⟩
  intro X hX q inst a ha Y hY hY2 L hL W hW hWK
  have hX16 : 16 ≤ X := hX0.trans hX
  have hred := interior_high_zero_mass_cell_reduction X Y q a L W (X ^ 2)
    hX16 hY hY2 hL hWK
  have hmain := hBound X hX q a ha Y hY hY2 W hW hWK
  have hmul := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 4)
  calc
    zeroMass X Y q a L 1 W (X ^ 2) ≤
        4 * ((∫ x in (lowerEndpoint X)..(⌊Y⌋₊ : ℝ),
            ‖zeroPrimitive x W (X ^ 2) q a‖ ^ 2) +
          ‖zeroPrimitive (⌊Y⌋₊ : ℝ) W (X ^ 2) q a‖ ^ 2) := hred
    _ ≤ 4 * (A0 * X ^ (2 + δ) * correlationBracket X W (X ^ 2) q a) := hmul
    _ = (4 * A0) * X ^ (2 + δ) * correlationBracket X W (X ^ 2) q a := by ring

end LeanLab.LanguascoPerelli1996.Decomp545a
