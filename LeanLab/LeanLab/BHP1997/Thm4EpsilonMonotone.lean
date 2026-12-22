import LeanLab.BHP1997.Thm4Statement

/-!
P0069 pages 3 and 12. Theorem 4 at a smaller positive epsilon supplies
the estimate at a larger epsilon by using X as the base scale.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.BHP1997.Thm4

open Complex

/-- Theorem 4 is monotone in epsilon. The admissible exponent region
shrinks, and using X as the base scale costs only fixed logarithmic factors. -/
theorem theorem4_mono_epsilon {ε₁ ε₂ B : ℝ} (hε₂ : 0 ≤ ε₂) (hε : ε₁ ≤ ε₂)
    (h : Theorem4 ε₁ B) : Theorem4 ε₂ B := by
  intro c₁ c₂ hc₁ hc₂ K A hA
  let R : ℝ := 2 * (11 / 20 + ε₂)
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨C, hC⟩ := h c₁ c₂ hc₁ hc₂ (fun A' => |K A'| * R ^ A') A hA
  refine ⟨max C 0, ?_⟩
  intro θ α₁ α₂ x X T q S a b e hθ₁ hθ₂ hdiff hgam hx hX hq hqx hT hTx hqT
    hMlo hMhi hNlo hNhi hLlo hLhi hsp htimes ha hb he hsmall
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨r, hr, hrR, hrX⟩ : ∃ r : ℝ, 1 ≤ r ∧ r ≤ R ∧ X = x ^ r := by
    rcases hX with hX | hX
    · exact ⟨1, le_rfl, hR, hX.trans (Real.rpow_one x).symm⟩
    · refine ⟨R, hR, le_rfl, ?_⟩
      rw [hX, ← Real.rpow_mul_natCast hx0.le]
      congr 1
      dsimp [R]
      ring
  have hxX : x ≤ X := by
    rw [hrX, ← Real.rpow_one x]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 hr
  have hX0 := hx0.trans_le hxX
  have hloglo : Real.log x ≤ Real.log X := Real.log_le_log hx0 hxX
  have hloghi : Real.log X ≤ R * Real.log x := by
    rw [hrX, Real.log_rpow hx0]
    exact mul_le_mul_of_nonneg_right hrR hlogx.le
  have htest (A' : ℝ) (hA' : 0 < A') (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) :
      ‖dirPoly e c₁ c₂ (X ^ (1 - α₁ - α₂)) p.2 (half p.1)‖ ≤
        (|K A'| * R ^ A') * (X ^ (1 - α₁ - α₂)) ^ (1 / 2 : ℝ) * Real.log X ^ (-A') := by
    let W := (X ^ (1 - α₁ - α₂)) ^ (1 / 2 : ℝ)
    have hW : 0 ≤ W := by dsimp [W]; positivity
    have hpow : Real.log x ^ (-A') ≤ R ^ A' * Real.log X ^ (-A') := by
      calc
        _ = R ^ A' * (R * Real.log x) ^ (-A') := by
          rw [Real.mul_rpow hR0.le hlogx.le, ← mul_assoc, ← Real.rpow_add hR0,
            add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (hlogx.trans_le hloglo) hloghi (neg_nonpos.mpr hA'.le))
          (Real.rpow_nonneg hR0.le _)
    calc
      _ ≤ K A' * W * Real.log x ^ (-A') := hsmall A' hA' p hp
      _ ≤ |K A'| * W * Real.log x ^ (-A') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hW)
          (Real.rpow_nonneg hlogx.le _)
      _ ≤ (|K A'| * W) * (R ^ A' * Real.log X ^ (-A')) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) hW)
      _ = _ := by dsimp [W]; ring
  have h4 := hC θ α₁ α₂ X X T q S a b e
    (by linarith only [hθ₁, hε]) hθ₂ (by linarith only [hdiff, hε])
    (by linarith only [hgam, hε]) (hx.trans hxX) (Or.inl rfl) hq (hqx.trans hxX) hT
    (hTx.trans (div_le_div_of_nonneg_right hxX (by norm_num))) hqT
    hMlo (hMhi.trans hxX) hNlo (hNhi.trans hxX) hLlo (hLhi.trans hxX) hsp htimes ha hb he htest
  refine h4.trans ?_
  calc
    _ ≤ max C 0 * X ^ (1 / 2 : ℝ) * Real.log X ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hX0.le _))
        (Real.rpow_nonneg (hlogx.le.trans hloglo) _)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hlogx hloglo (neg_nonpos.mpr hA.le)) (by positivity)

/-- The cited small-epsilon formulation supplies Theorem 4 at each
fixed positive epsilon with its own admissible exponent region. -/
theorem theorem4_of_paper_pos (h : Theorem4Paper) {ε B : ℝ} (hε : 0 < ε) :
    Theorem4 ε B := by
  obtain ⟨η, hη, hη₁⟩ := h B
  let δ := min (η / 2) ε
  have hδ : 0 < δ := lt_min (half_pos hη) hε
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  exact theorem4_mono_epsilon hε.le (min_le_right _ _) (hη₁ δ hδ hδη)

end LeanLab.BHP1997.Thm4
