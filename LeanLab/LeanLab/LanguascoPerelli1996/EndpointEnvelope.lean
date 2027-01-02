import LeanLab.LanguascoPerelli1996.Decomp545a

/-!
P0071 page 357, displays 17 through 19.
The envelope ranges over the centers used in the endpoint estimates.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.LanguascoPerelli1996.EndpointEnvelope
open Decomp545a MeasureTheory intervalIntegral

/-- P0071 page 357 display 19. The envelope at X extends to the stated
range of centers with the absolute factor 16 from the translated weight. -/
theorem endpoint_correlation_envelope {X W K c : ℝ} (hX : 0 < X)
    (q : ℕ) [NeZero q] (a : ℕ)
    (hF : ∀ u : ℝ, W ≤ u → u ≤ K → ‖F X u q a‖ ≤ c * u) :
    ∀ y ∈ Set.Icc (X / 4) (2 * X), ∀ u : ℝ, W ≤ u → u ≤ K →
      ‖F y u q a‖ ≤ (16 * c) * u := by
  intro y hy u hWu huK
  have hy0 : 0 < y := by linarith [hy.1]
  have hlo : (4 : ℝ)⁻¹ ≤ y / X := (le_div_iff₀ hX).2 (by linarith [hy.1])
  have hhi : y / X ≤ 4 := (div_le_iff₀ hX).2 (by linarith [hy.2])
  have h := correlation_change_center_le_sq hX hy0 (by norm_num : (0 : ℝ) < 4) hlo hhi u q a
  norm_num at h
  calc
    ‖F y u q a‖ ≤ 16 * ‖F X u q a‖ := h
    _ ≤ (16 * c) * u := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF u hWu huK) (by norm_num)

/-- P0071 page 357 displays 17 through 19. The same scalar bracket bound
holds for the supremum over all endpoint centers. -/
theorem endpoint_correlation_sup_le {X W K c : ℝ} (hX : 0 ≤ X)
    (hW : 0 < W) (hWK : W ≤ K) (hc : 0 ≤ c) (q : ℕ) [NeZero q] (a : ℕ)
    (hF : ∀ y ∈ Set.Icc (X / 4) (2 * X), ∀ u : ℝ, W ≤ u → u ≤ K →
      ‖F y u q a‖ ≤ c * u) :
    sSup ((fun y => correlationBracket y W K q a) '' Set.Icc (X / 4) (2 * X)) ≤ 4 * c / W := by
  have hcenter : X ∈ Set.Icc (X / 4) (2 * X) := ⟨by linarith, by linarith⟩
  apply csSup_le
  · exact ⟨correlationBracket X W K q a, ⟨X, hcenter, rfl⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact correlationBracket_le hW hWK hc q a (hF y hy)

example :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ y ∈ Set.Icc ((16 : ℝ) / 4) (2 * 16), ∀ u : ℝ, 256 ≤ u → u ≤ 256 →
        ‖F y u 1 1‖ ≤ c * u) ∧
      zeroMass 16 16 1 1 1 0 256 256 = 0 ∧ zeroMass 16 16 1 1 1 2 256 256 = 0 := by
  let c : ℝ := ‖F 16 256 1 1‖ / 256
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨16 * c, by positivity, ?_, zeroMass_same _ _ _ _ _ _ _, zeroMass_same _ _ _ _ _ _ _⟩
  apply endpoint_correlation_envelope (by norm_num)
  intro u hu h'u
  have he : u = 256 := le_antisymm h'u hu
  subst u
  dsimp [c]
  simp

/-- P0071 page 357 displays 17 through 19. CONDITIONAL ON GRH.
The moving term uses the supremum of the actual correlation bracket.
The fixed term uses the linear envelope at every center in the same range. -/
theorem endpoint_high_zero_mass_envelope :
    GRH → ∀ δ : ℝ, 0 < δ → ∃ A X0 : ℝ, 0 ≤ A ∧ 16 ≤ X0 ∧
      ∀ X : ℝ, X0 ≤ X → ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q →
        ∀ Y : ℝ, X / 4 ≤ Y → Y ≤ 2 * X → ∀ L : ℕ, 0 < L →
          ∀ r : Fin 3, r = 0 ∨ r = 2 → ∀ W c : ℝ, 1 ≤ W → W ≤ X ^ 2 → 0 ≤ c →
            (∀ y ∈ Set.Icc (X / 4) (2 * X), ∀ u : ℝ, W ≤ u → u ≤ X ^ 2 →
              ‖F y u q a‖ ≤ c * u) →
              zeroMass X Y q a L r W (X ^ 2) ≤
                A * (X ^ (2 + δ) *
                    sSup ((fun y => correlationBracket y W (X ^ 2) q a) '' Set.Icc (X / 4) (2 * X)) +
                  L * X ^ (1 + δ) *
                    (c + (∫ u in W..(X ^ 2),
                      u ^ (-(3 : ℝ) / 2) * (c * u) ^ (1 / 2 : ℝ)) ^ 2)) := by
  intro hG δ hδ
  obtain ⟨A, X0, hA, hX0, h⟩ := endpoint_zero_mass_of_center hG δ hδ
  refine ⟨A, X0, hA, hX0, ?_⟩
  intro X hX q inst a ha Y hY hY' L hL r hr W c hW hWK hc hF
  have hX0' : 0 ≤ X := by linarith [hX0.trans hX]
  have hcenter : X ∈ Set.Icc (X / 4) (2 * X) := ⟨by linarith, by linarith⟩
  refine (h X hX q a ha Y hY hY' L hL r hr W c hW hWK hc (hF X hcenter)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hA
  have hpos : 0 ≤ sSup ((fun y => correlationBracket y W (X ^ 2) q a) '' Set.Icc (X / 4) (2 * X)) := by
    have hbound : BddAbove ((fun y => correlationBracket y W (X ^ 2) q a) ''
        Set.Icc (X / 4) (2 * X)) := by
      refine ⟨4 * c / W, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact correlationBracket_le (by linarith) hWK hc q a (hF y hy)
    have hmem : correlationBracket X W (X ^ 2) q a ∈
        (fun y => correlationBracket y W (X ^ 2) q a) '' Set.Icc (X / 4) (2 * X) :=
      ⟨X, hcenter, rfl⟩
    exact (correlationBracket_nonneg (by linarith) hWK q a).trans (le_csSup hbound hmem)
  have hmain : 0 ≤ X ^ (2 + δ) *
      sSup ((fun y => correlationBracket y W (X ^ 2) q a) '' Set.Icc (X / 4) (2 * X)) :=
    mul_nonneg (Real.rpow_nonneg hX0' _) hpos
  have hterm := mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (a := c) (sq_nonneg (∫ u in W..(X ^ 2),
      u ^ (-(3 : ℝ) / 2) * (c * u) ^ (1 / 2 : ℝ))))
    (show 0 ≤ (L : ℝ) * X ^ (1 + δ) by positivity)
  linarith

end LeanLab.LanguascoPerelli1996.EndpointEnvelope

#print axioms LeanLab.LanguascoPerelli1996.EndpointEnvelope.endpoint_correlation_envelope
#print axioms LeanLab.LanguascoPerelli1996.EndpointEnvelope.endpoint_correlation_sup_le
#print axioms LeanLab.LanguascoPerelli1996.EndpointEnvelope.endpoint_high_zero_mass_envelope
