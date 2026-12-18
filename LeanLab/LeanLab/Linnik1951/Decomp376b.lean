/-
P0093 pages 158 and 159. The central Mellin interval from its pointwise bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp357a

namespace LeanLab.Linnik1951

/-- LEAF. P0093 page 158 pointwise estimate immediately before equation
4.8, transferred to the nonprincipal character sum by page 159 equation
5.1. This is the squared bound on the central interval only. It has no
integration or outer interval conclusion. -/
theorem central_pointwise376 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ α : ℝ,
          |α| ≤ 4 / (N : ℝ) →
            ‖characterPrime280 χ N α‖ ^ 2 ≤
              B * (N : ℝ) ^ 2 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 6 := by
  obtain ⟨B0, hB0, D, hD, Nt, ht⟩ := mellin_transfer1622 hG
  obtain ⟨C, hC, Nc, hc⟩ := lemma2_central1622 B0 hB0
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨2 * C ^ 2 + 2 * D ^ 2, by positivity, max 8 (max L (max Nt Nc)), ?_⟩
  intro N hN q hq hqt χ hχ α hα
  have h8 : 8 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hLN : L < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNt : Nt < N := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNc : Nc < N := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqp : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hl : 1 ≤ Real.log N := by
    have hLR : (L : ℝ) < N := by exact_mod_cast hLN
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hL.trans hLR).le
  set R := (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) with hR
  obtain ⟨hR1, hR2⟩ := qtau_range1622 N q (by omega) hq hqt
  have hRp : 0 < R := by dsimp [R]; positivity
  have hRN : R ≤ N := by
    have := four_rpow1622 N (by omega)
    change R ≤ (N : ℝ) ^ (2 / 7 : ℝ) at hR2
    have : 0 ≤ (N : ℝ) ^ (2 / 7 : ℝ) := by positivity
    linarith
  obtain ⟨M, hM, hm⟩ := ht N hNt q hq hqt χ hχ
  have hU := hc N hNc R hR1 hR2 M hM α hα
  have hsq : ‖mellinU1622 N M α‖ ^ 2 ≤ C ^ 2 * ((N : ℝ) ^ 2 / R * Real.log N ^ 6) := by
    calc
      _ ≤ (C * (N : ℝ) / Real.sqrt R * Real.log N ^ 3) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hU 2
      _ = _ := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hRp.le]
        ring
  have herror : (D * Real.sqrt N) ^ 2 ≤ D ^ 2 * ((N : ℝ) ^ 2 / R * Real.log N ^ 6) := by
    rw [mul_pow, Real.sq_sqrt hNr.le]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg D)
    have hn : (N : ℝ) ≤ (N : ℝ) ^ 2 / R := by
      rw [le_div_iff₀ hRp]
      nlinarith
    exact hn.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl))
  have hh := norm_sq_le_of_near1622 (hm α)
  change _ ≤ (2 * C ^ 2 + 2 * D ^ 2) * (N : ℝ) ^ 2 / R * Real.log N ^ 6
  calc
    _ ≤ 2 * ‖mellinU1622 N M α‖ ^ 2 + 2 * (D * Real.sqrt N) ^ 2 := hh
    _ ≤ 2 * (C ^ 2 * ((N : ℝ) ^ 2 / R * Real.log N ^ 6)) +
        2 * (D ^ 2 * ((N : ℝ) ^ 2 / R * Real.log N ^ 6)) :=
      add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num))
        (mul_le_mul_of_nonneg_left herror (by norm_num))
    _ = _ := by ring

/-- P0093 page 158 equation 4.8. Exact mellin_near357 statement from the
central pointwise estimate. The interval has length eight over N.
CONDITIONAL only on central_pointwise376. -/
theorem mellin_near_decomposed376 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
        ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
          (∫ α in -(4 / (N : ℝ))..(4 / (N : ℝ)),
            ‖characterPrime280 χ N α‖ ^ 2) ≤
              B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 6 := by
  obtain ⟨B, hB, N0, hb⟩ := central_pointwise376 hG
  refine ⟨8 * B, by positivity, max 1 N0, ?_⟩
  intro N hN q hq hqt χ hχ
  have hN0 : N0 < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcont : Continuous (fun α : ℝ => ‖characterPrime280 χ N α‖ ^ 2) :=
    (continuous_character_prime357 χ N (by omega)).norm.pow 2
  have hab : -(4 / (N : ℝ)) ≤ 4 / (N : ℝ) := by
    have : 0 ≤ 4 / (N : ℝ) := by positivity
    linarith
  calc
    _ ≤ ∫ _α in -(4 / (N : ℝ))..(4 / (N : ℝ)),
        B * (N : ℝ) ^ 2 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 6 := by
      apply intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
        intervalIntegrable_const
      intro α hα
      exact hb N hN0 q hq hqt χ hχ α (abs_le.mpr hα)
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hd : (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) ≠ 0 := by positivity
      field_simp [hNp.ne', hd]
      <;> ring

end LeanLab.Linnik1951
