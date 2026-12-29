import LeanLab.LanguascoPerelli1996.Decomp545a

/-!
Split of the sharp window comparison of Decomp545a.
Each of the three stopped real regions receives its own transfer estimate.
The assembly combines the three region constants and thresholds, using the
three sealed region identifications already present in the imported module.
-/

namespace LeanLab.LanguascoPerelli1996.Decomp545a
open Real Filter MeasureTheory intervalIntegral
open scoped Classical

/-- LEAF. Leading region transfer from the sharp character explicit formula
to the stopped leading Gallagher window against the clipped zero mass. -/
theorem sharp_window_comparison_leading
    (hExplicit : GRH → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        ∀ x T : ℝ, 2 ≤ x → 2 ≤ T →
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
            (if χ = 1 then (x : ℂ) else 0) +
            ∑ᶠ ρ ∈ ntZeros χ T,
              (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
            C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2) :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ X ^ (1 / 2 : ℝ) → ∀ a : ℕ, Nat.Coprime a q →
          ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ L : ℕ, 0 < L →
            Window422.leadingMass X Y q a L ≤
              A * X ^ δ *
                (zeroMass X Y q a L 0 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                  L * X ^ (1 + δ)) := by
  sorry

/-- LEAF. Interior region transfer from the sharp character explicit formula
to the stopped interior Gallagher window against the clipped zero mass. -/
theorem sharp_window_comparison_interior
    (hExplicit : GRH → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        ∀ x T : ℝ, 2 ≤ x → 2 ≤ T →
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
            (if χ = 1 then (x : ℂ) else 0) +
            ∑ᶠ ρ ∈ ntZeros χ T,
              (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
            C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2) :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ X ^ (1 / 2 : ℝ) → ∀ a : ℕ, Nat.Coprime a q →
          ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ L : ℕ, 0 < L →
            Window422.interiorMass X Y q a L ≤
              A * X ^ δ *
                (zeroMass X Y q a L 1 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                  L * X ^ (1 + δ)) := by
  sorry

/-- LEAF. Trailing region transfer from the sharp character explicit formula
to the stopped trailing Gallagher window against the clipped zero mass. -/
theorem sharp_window_comparison_trailing
    (hExplicit : GRH → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
        ∀ x T : ℝ, 2 ≤ x → 2 ≤ T →
          ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
            (if χ = 1 then (x : ℂ) else 0) +
            ∑ᶠ ρ ∈ ntZeros χ T,
              (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤
            C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2) :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q],
        (q : ℝ) ≤ X ^ (1 / 2 : ℝ) → ∀ a : ℕ, Nat.Coprime a q →
          ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ L : ℕ, 0 < L →
            Window422.trailingMass X Y q a L ≤
              A * X ^ δ *
                (zeroMass X Y q a L 2 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                  L * X ^ (1 + δ)) := by
  sorry

/-- The real zero mass is nonnegative, being a finite sum of cell integrals
of squared norms. -/
private theorem zeroMass_nonnegative (X Y : ℝ) (q : ℕ) [NeZero q]
    (a L : ℕ) (r : Fin 3) (U T : ℝ) :
    0 ≤ zeroMass X Y q a L r U T := by
  unfold zeroMass
  apply Finset.sum_nonneg
  intro m hm
  have hmn : (m : ℝ) ≤ (m : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  apply intervalIntegral.integral_nonneg hmn
  intro t ht
  exact sq_nonneg _

/-- Assembly of the sharp window comparison from the three regional
transfer estimates. -/
theorem sharp_window_comparison_split (hExplicit : GRH → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) - (if χ = 1 then (x : ℂ) else 0) + ∑ᶠ ρ ∈ ntZeros χ T, (mult χ ρ : ℂ) * Complex.exp (ρ * (Real.log x : ℂ)) / ρ‖ ≤ C * (1 + x / T) * Real.log ((q : ℝ) * x * T) ^ 2) : GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧ ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ X ^ (1 / 2 : ℝ) → ∀ a : ℕ, Nat.Coprime a q → ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ L : ℕ, 0 < L → ∀ r : Fin 3, regionMass X Y q a L r ≤ A * X ^ δ * (zeroMass X Y q a L r (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 + L * X ^ (1 + δ)) := by
  intro hG δ hδ
  obtain ⟨A0, X0, hA0, hX0, h0⟩ :=
    sharp_window_comparison_leading hExplicit hG δ hδ
  obtain ⟨A1, X1, hA1, hX1, h1⟩ :=
    sharp_window_comparison_interior hExplicit hG δ hδ
  obtain ⟨A2, X2, hA2, hX2, h2⟩ :=
    sharp_window_comparison_trailing hExplicit hG δ hδ
  let Abig := max A0 (max A1 A2)
  let Xbig := max X0 (max X1 X2)
  have hAbig : A0 ≤ Abig ∧ A1 ≤ Abig ∧ A2 ≤ Abig :=
    ⟨le_max_left A0 (max A1 A2),
      (le_max_left A1 A2).trans (le_max_right A0 (max A1 A2)),
      (le_max_right A1 A2).trans (le_max_right A0 (max A1 A2))⟩
  have hAbig0 : 0 ≤ Abig := hA0.trans hAbig.1
  have hXbig0 : 16 ≤ Xbig := hX0.trans (le_max_left X0 (max X1 X2))
  refine ⟨Abig, Xbig, hAbig0, hXbig0, ?_⟩
  · intro X hX q inst hq a ha Y hY hY2 L hL r
    have hX0' : X0 ≤ X :=
      (le_max_left X0 (max X1 X2)).trans hX
    have hX1' : X1 ≤ X :=
      ((le_max_left X1 X2).trans (le_max_right X0 (max X1 X2))).trans hX
    have hX2' : X2 ≤ X :=
      ((le_max_right X1 X2).trans (le_max_right X0 (max X1 X2))).trans hX
    have hphi : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    have hXpos : 0 < X := by linarith
    have hXδ : 0 ≤ X ^ δ := Real.rpow_nonneg hXpos.le _
    have hLpow : 0 ≤ (L : ℝ) * X ^ (1 + δ) :=
      mul_nonneg (Nat.cast_nonneg L) (Real.rpow_nonneg hXpos.le _)
    fin_cases r
    · change regionMass X Y q a L 0 ≤
          Abig * X ^ δ *
            (zeroMass X Y q a L 0 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
              L * X ^ (1 + δ))
      rw [regionMass_leading]
      have hb := h0 X hX0' q hq a ha Y hY hY2 L hL
      have hbr : 0 ≤ zeroMass X Y q a L 0 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
          (L : ℝ) * X ^ (1 + δ) :=
        add_nonneg (div_nonneg (zeroMass_nonnegative X Y q a L 0 (-1) (X ^ 2))
          (sq_nonneg _)) hLpow
      calc
        Window422.leadingMass X Y q a L ≤
            A0 * X ^ δ *
              (zeroMass X Y q a L 0 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                L * X ^ (1 + δ)) := hb
        _ ≤ Abig * X ^ δ *
              (zeroMass X Y q a L 0 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                L * X ^ (1 + δ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAbig.1 hXδ) hbr
    · change regionMass X Y q a L 1 ≤
          Abig * X ^ δ *
            (zeroMass X Y q a L 1 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
              L * X ^ (1 + δ))
      rw [regionMass_interior]
      have hb := h1 X hX1' q hq a ha Y hY hY2 L hL
      have hbr : 0 ≤ zeroMass X Y q a L 1 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
          (L : ℝ) * X ^ (1 + δ) :=
        add_nonneg (div_nonneg (zeroMass_nonnegative X Y q a L 1 (-1) (X ^ 2))
          (sq_nonneg _)) hLpow
      calc
        Window422.interiorMass X Y q a L ≤
            A1 * X ^ δ *
              (zeroMass X Y q a L 1 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                L * X ^ (1 + δ)) := hb
        _ ≤ Abig * X ^ δ *
              (zeroMass X Y q a L 1 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                L * X ^ (1 + δ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAbig.2.1 hXδ) hbr
    · change regionMass X Y q a L 2 ≤
          Abig * X ^ δ *
            (zeroMass X Y q a L 2 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
              L * X ^ (1 + δ))
      rw [regionMass_trailing]
      have hb := h2 X hX2' q hq a ha Y hY hY2 L hL
      have hbr : 0 ≤ zeroMass X Y q a L 2 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
          (L : ℝ) * X ^ (1 + δ) :=
        add_nonneg (div_nonneg (zeroMass_nonnegative X Y q a L 2 (-1) (X ^ 2))
          (sq_nonneg _)) hLpow
      calc
        Window422.trailingMass X Y q a L ≤
            A2 * X ^ δ *
              (zeroMass X Y q a L 2 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                L * X ^ (1 + δ)) := hb
        _ ≤ Abig * X ^ δ *
              (zeroMass X Y q a L 2 (-1) (X ^ 2) / (q.totient : ℝ) ^ 2 +
                L * X ^ (1 + δ)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hAbig.2.2 hXδ) hbr

end LeanLab.LanguascoPerelli1996.Decomp545a
