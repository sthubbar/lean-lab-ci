/-
Unit sweepB1129, burst fable-20261129, session S17. Proved twins of the exceptional set
leaves of the 357, 376 and 435 families of P0093, pages 159 and 166.

doubled_system_mass487 and exceptional_prime_mass487 of Decomp487c carry the exact
statements of doubled_system_mass376 and exceptional_prime_mass357, and
nonprincipal_sum435_assembly_S629 carries that of nonprincipal_sum435, but each calls the
open leaf mellin_transfer1622 through the general radius Mellin estimate. Here their
proofs are repeated over mellin_radius1622_twin_sweepB1129, so the results depend on GRH
alone. No existing statement or file is changed.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp487c
import LeanLab.Linnik1951.SPLIT_nonprincipal_sum435
import LeanLab.Linnik1951.Twin_outer_mellin357_sweepB1129

namespace LeanLab.Linnik1951

open MeasureTheory Filter Asymptotics Finset

/-- P0093 page 159 equation 5.2 for one nonprincipal character at radius 2 over R. Proof text of the existing conditional supply of the same statement, over the proved twins of this unit. Depends on GRH only. -/
theorem nonprincipal_single_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ X : ℝ, 0 < X ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ (q : ℕ), 1 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ R : ℝ, 1 ≤ R → R ≤ (N : ℝ) ^ (2 / 7 : ℝ) →
          (∫ z in -(2 / R)..(2 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
            X * ((N : ℝ) / R * Real.log N ^ 13) := by
  obtain ⟨B, hB, N0, hmel⟩ := mellin_radius1622_twin_sweepB1129 hG
  refine ⟨4 * B, by positivity, N0, ?_⟩
  intro N hN q hq hqt χ hχ R hR1 hR
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : 0 ≤ Real.log N ^ 13 := pow_nonneg (Real.log_nonneg hNr) 13
  have hRpos : 0 < R := by linarith
  have hNR : 0 ≤ (N : ℝ) / R * Real.log N ^ 13 := by positivity
  have hRne : R ≠ 0 := hRpos.ne'
  rcases le_or_gt 2 R with h2 | h2
  · have hR' : 1 ≤ R / 2 := by linarith
    have hR'' : R / 2 ≤ (N : ℝ) ^ (2 / 7 : ℝ) := by linarith
    have h := hmel N hN q hq hqt χ hχ (R / 2) hR' hR''
    rw [show 1 / (R / 2) = 2 / R by field_simp] at h
    refine h.trans ?_
    have he : B * (N : ℝ) / (R / 2) * Real.log N ^ 13 =
        2 * B * ((N : ℝ) / R * Real.log N ^ 13) := by
      field_simp
    rw [he]
    nlinarith
  · have hc : Continuous fun z : ℝ => ‖characterPrime280 χ N z‖ ^ 2 :=
      (continuous_character_prime357 χ N hN1).norm.pow 2
    have hper : Function.Periodic (fun z : ℝ => ‖characterPrime280 χ N z‖ ^ 2) 1 :=
      (character_periodic442 χ N).comp (fun z => ‖z‖ ^ 2)
    have h2R : 2 / R ≤ 2 := by
      rw [div_le_iff₀ hRpos]; linarith
    have h2R0 : 0 ≤ 2 / R := by positivity
    have hi := intervalIntegral.integral_mono_interval (μ := MeasureTheory.volume)
      (show (-2 : ℝ) ≤ -(2 / R) by linarith) (show -(2 / R) ≤ 2 / R by linarith) h2R
      (Filter.Eventually.of_forall (fun z => sq_nonneg ‖characterPrime280 χ N z‖))
      (hc.intervalIntegrable (-2 : ℝ) 2)
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 / 7 : ℝ) := Real.one_le_rpow hNr (by norm_num)
    have hm := hmel N hN q hq hqt χ hχ 1 le_rfl h1
    rw [show (1 : ℝ) / 1 = 1 by norm_num, div_one] at hm
    have hi2 := hi.trans_eq (radius_two_le_S629 _ hc hper)
    beta_reduce at hi2
    have hNR2 : (N : ℝ) / 2 ≤ (N : ℝ) / R := div_le_div_of_nonneg_left hNpos.le hRpos h2.le
    have hkey : 2 * (B * (N : ℝ) * Real.log N ^ 13) ≤
        4 * B * ((N : ℝ) / R * Real.log N ^ 13) := by
      have : (N : ℝ) * Real.log N ^ 13 ≤ 2 * ((N : ℝ) / R * Real.log N ^ 13) := by
        nlinarith
      nlinarith
    linarith

/-- P0093 page 159 equation 5.2 summed over the nonprincipal characters. Twin of the leaf nonprincipal_sum435 of SPLIT_doubled_system_expansion435, statement character for character. Proof text of the existing conditional supply of the same statement, over the proved twins of this unit. Depends on GRH only. -/
theorem nonprincipal_sum435_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ X : ℝ, 0 < X ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N → ∀ (q : ℕ) [NeZero q], 2 ≤ q →
      (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) → ∀ R : ℝ, 1 ≤ R → R ≤ (N : ℝ) ^ (2 / 7 : ℝ) →
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ∫ z in -(2 / R)..(2 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
          X * (q.totient : ℝ) * ((N : ℝ) / R * Real.log N ^ 13) := by
  classical
  obtain ⟨X, hX, N0, hone⟩ := nonprincipal_single_twin_sweepB1129 hG
  refine ⟨X, hX, N0, ?_⟩
  intro N hN q _ hq2 hqt R hR1 hR
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hlog : 0 ≤ Real.log N ^ 13 := pow_nonneg (Real.log_nonneg hNr) 13
  have hRpos : 0 < R := by linarith
  have hNR : 0 ≤ X * ((N : ℝ) / R * Real.log N ^ 13) := by positivity
  have hcard : ((Finset.univ.filter
      (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) ≤ q.totient := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q))
      (fun χ => χ ≠ 1)
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    exact_mod_cast h2 ▸ h1
  calc _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        X * ((N : ℝ) / R * Real.log N ^ 13) := by
        refine Finset.sum_le_sum fun χ hχ => ?_
        exact hone N hN q (by omega) hqt χ (Finset.mem_filter.mp hχ).2 R hR1 hR
    _ = ((Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) *
          (X * ((N : ℝ) / R * Real.log N ^ 13)) := by simp
    _ ≤ (q.totient : ℝ) * (X * ((N : ℝ) / R * Real.log N ^ 13)) :=
        mul_le_mul_of_nonneg_right hcard hNR
    _ = X * (q.totient : ℝ) * ((N : ℝ) / R * Real.log N ^ 13) := by ring

set_option maxHeartbeats 1600000 in
/-- P0093 page 166 equation 9.1 as used in equation 9.3. Twin of the leaf doubled_system_mass376 of Decomp376c, statement character for character. Proof text of the existing conditional supply of the same statement, over the proved twins of this unit. Depends on GRH only. -/
theorem doubled_system_mass376_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      ∀ q : ℕ, (N : ℝ) ^ (1 / 10 : ℝ) ≤ (q : ℝ) →
        (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) →
          (∫ α in arcSystem111 q ((N : ℝ) ^ (1 / 7 : ℝ)) ∩ Set.Icc 0 1,
            ‖primeFourier111 N α‖ ^ 2) ≤ C * (N : ℝ) ^ (98 / 100 : ℝ) := by
  classical
  obtain ⟨B, hB, hchar⟩ := doubled_system_characters487
  obtain ⟨P, hP, hprin⟩ := principal_mass_proved442
  obtain ⟨X, hX, Nx, hmel⟩ := mellin_radius1622_twin_sweepB1129 hG
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp doubled_eventual1622
  refine ⟨4 * B * P + 8 * B * X + 4 * B, by positivity, max 1 (max Nx (max N1 (2 ^ 21))), ?_⟩
  intro N hN q hqQ hqτ
  have h1N : 1 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hxN : Nx < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have h1N1 : N1 < N := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hbig : 2 ^ 21 < N := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  obtain ⟨hl13, hl2, hl1, hQ2⟩ := hN1 N h1N1.le
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast h1N.le
  set τ : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hτ
  set Q : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hQ
  have hτpos : 0 < τ := by positivity
  have hQτ : Q ≤ τ := Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have hτ4 : 4 ≤ τ := by
    have hbigr : ((2 : ℝ) ^ 21) ≤ N := by exact_mod_cast hbig.le
    have h7 : ((2 : ℝ) ^ 21) ^ (1 / 7 : ℝ) ≤ τ :=
      Real.rpow_le_rpow (by positivity) hbigr (by norm_num)
    have he : ((2 : ℝ) ^ 21) ^ (1 / 7 : ℝ) = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hq2R : (2 : ℝ) ≤ q := hQ2.trans hqQ
  have hq2 : 2 ≤ q := by exact_mod_cast hq2R
  have hqpos : (0 : ℝ) < q := by linarith
  haveI : NeZero q := ⟨by omega⟩
  have htot : 0 < q.totient := Nat.totient_pos.mpr (by omega)
  have htotR : (0 : ℝ) < q.totient := by exact_mod_cast htot
  have hsqrt := totient_sqrt_lower_proved442 q (by omega)
  set R : ℝ := (q : ℝ) * τ / 2 with hRdef
  have hRpos : 0 < R := by positivity
  have hR1 : 1 ≤ R := by
    rw [hRdef]
    nlinarith
  have hR2 : R ≤ (N : ℝ) ^ (2 / 7 : ℝ) := by
    have hh := (qtau_range1622 N q h1N.le (by omega) hqτ).2
    have hpos : 0 ≤ (q : ℝ) * τ := by positivity
    rw [hRdef]
    linarith
  have hr : 2 / ((q : ℝ) * τ) = 1 / R := by
    rw [hRdef]
    field_simp
  have hr12 : 1 / R ≤ 1 / 2 := by
    rw [← hr]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hprinN := hprin N q (1 / R) h1N.le (by positivity) hr12
  have hnon : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
      (∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
        X * (N : ℝ) / R * Real.log N ^ 13 := by
    intro χ hχ
    exact hmel N hxN q (by omega) hqτ χ (Finset.mem_filter.mp hχ).2 R hR1 hR2
  have hsum : (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
      ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤
      (q.totient : ℝ) * (X * (N : ℝ) / R * Real.log N ^ 13) := by
    have hcard : ((Finset.univ.filter
        (fun χ : DirichletCharacter ℂ q => χ ≠ 1)).card : ℝ) ≤ q.totient := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ q))
        (fun χ => χ ≠ 1)
      have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
      exact_mod_cast h2 ▸ h1
    calc _ ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          (X * (N : ℝ) / R * Real.log N ^ 13) := Finset.sum_le_sum hnon
      _ = _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hmain := hchar N q τ h1N.le hq2 hτ4
  rw [hr] at hmain
  have hlogq : Real.log q ≤ Real.log N := by
    apply Real.log_le_log hqpos
    have : τ ≤ N := by
      have h := Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num : (1 / 7 : ℝ) ≤ 1)
      rw [Real.rpow_one] at h
      exact h
    linarith
  have hlogq0 : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  -- first term
  have hN98 : (N : ℝ) * (N : ℝ) ^ (-(1 / 20 : ℝ)) = (N : ℝ) ^ (19 / 20 : ℝ) := by
    nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hNr]
    norm_num
  have hsqrtQ : (N : ℝ) ^ (1 / 20 : ℝ) ≤ Real.sqrt q := by
    rw [show (1 / 20 : ℝ) = (1 / 10) * (1 / 2) by norm_num, Real.rpow_mul hNr.le, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (by positivity) hqQ (by norm_num)
  have h20pos : 0 < (N : ℝ) ^ (1 / 20 : ℝ) := by positivity
  have htotinv : 1 / (q.totient : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
    rw [Real.rpow_neg hNr.le, ← one_div, ← mul_div_assoc, mul_one,
      div_le_div_iff₀ htotR h20pos]
    linarith
  have hp1 : (N : ℝ) ^ (19 / 20 : ℝ) ≤ (N : ℝ) ^ (98 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have hp2 : τ⁻¹ * (N : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (98 / 100 : ℝ) := by
    have h : τ⁻¹ * (N : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) = (N : ℝ) ^ (1 - 1 / 7 + 1 / 10 : ℝ) := by
      rw [hτ, ← Real.rpow_neg hNr.le]
      nth_rewrite 2 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNr, ← Real.rpow_add hNr]
      norm_num
    rw [h]
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have hp3 : (N : ℝ) ^ (1 / 10 : ℝ) ≤ (N : ℝ) ^ (98 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  set W : ℝ := (N : ℝ) ^ (98 / 100 : ℝ) with hW
  have hWpos : 0 < W := by positivity
  -- bound the three pieces
  have term1 : B / (q.totient : ℝ) *
      (∫ z in -(1 / R)..(1 / R), ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) ≤
      2 * B * P * W := by
    have h0 : B / (q.totient : ℝ) ≤ 2 * B * (N : ℝ) ^ (-(1 / 20 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left htotinv hB.le
      calc _ = B * (1 / (q.totient : ℝ)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    calc _ ≤ (2 * B * (N : ℝ) ^ (-(1 / 20 : ℝ))) * (P * (N : ℝ)) :=
          mul_le_mul h0 hprinN (intervalIntegral.integral_nonneg_of_forall
            (by have : 0 < 1 / R := by positivity
                linarith) (fun z => by positivity)) (by positivity)
      _ = 2 * B * P * ((N : ℝ) * (N : ℝ) ^ (-(1 / 20 : ℝ))) := by ring
      _ = 2 * B * P * (N : ℝ) ^ (19 / 20 : ℝ) := by rw [hN98]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp1 (by positivity)
  have term2 : B / (q.totient : ℝ) * ((q : ℝ) *
      ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
        ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) ≤ 2 * B * X * W := by
    have h0 : 0 ≤ B / (q.totient : ℝ) * (q : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hsum h0
    have h2 : B / (q.totient : ℝ) * (q : ℝ) * ((q.totient : ℝ) * (X * (N : ℝ) / R *
        Real.log N ^ 13)) = 2 * B * X * (τ⁻¹ * (N : ℝ) * Real.log N ^ 13) := by
      rw [hRdef]
      field_simp
    calc _ = B / (q.totient : ℝ) * (q : ℝ) * (∑ χ ∈ Finset.univ.filter
          (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
          ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) := by ring
      _ ≤ _ := h1
      _ = _ := h2
      _ ≤ 2 * B * X * (τ⁻¹ * (N : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left hp2 (by positivity)
  have term3 : B * (q.totient : ℝ) * (1 / R) * Real.log q ^ 2 ≤ 4 * B * W := by
    have htle : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have h1 : (q.totient : ℝ) * (1 / R) ≤ 1 := by
      rw [hRdef]
      have : (q.totient : ℝ) * (1 / ((q : ℝ) * τ / 2)) = (q.totient : ℝ) * 2 / ((q : ℝ) * τ) := by
        field_simp
      rw [this, div_le_one (by positivity)]
      nlinarith
    have h2 : Real.log q ^ 2 ≤ Real.log N ^ 2 := pow_le_pow_left₀ hlogq0 hlogq 2
    have h3 : Real.log q ^ 2 ≤ W := (h2.trans hl2).trans hp3
    have h4 : 0 ≤ Real.log q ^ 2 := by positivity
    calc _ = B * ((q.totient : ℝ) * (1 / R)) * Real.log q ^ 2 := by ring
      _ ≤ B * 1 * W := by gcongr
      _ ≤ _ := by nlinarith
  calc _ ≤ _ := hmain
    _ = B / (q.totient : ℝ) * (∫ z in -(1 / R)..(1 / R),
          ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2) +
        B / (q.totient : ℝ) * ((q : ℝ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1),
            ∫ z in -(1 / R)..(1 / R), ‖characterPrime280 χ N z‖ ^ 2) +
        B * (q.totient : ℝ) * (1 / R) * Real.log q ^ 2 := by ring
    _ ≤ 2 * B * P * W + 2 * B * X * W + 4 * B * W := add_le_add (add_le_add term1 term2) term3
    _ ≤ _ := by nlinarith [mul_pos (mul_pos hB hP) hWpos, mul_pos (mul_pos hB hX) hWpos]

/-- P0093 page 166 Lemmas 6 and 7, equations 9.1 and 9.3. Twin of the leaf exceptional_prime_mass357 of Decomp357c, statement character for character. Proof text of the existing conditional supply of the same statement, over the proved twins of this unit. Depends on GRH only. -/
theorem exceptional_prime_mass357_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 < N →
        (∫ α in exceptionalArcs280 N η, ‖primeFourier111 N α‖ ^ 2) ≤
          C * (N : ℝ) ^ (1 - (1 / 100 : ℝ)) := by
  obtain ⟨η, hη, hη1, A, hA, Na, ha⟩ := exceptional_system_cover435
  obtain ⟨C, hC, Nc, hc⟩ := doubled_system_mass376_twin_sweepB1129 hG
  refine ⟨η, hη, hη1, A * C, mul_pos hA hC, max 1 (max Na Nc), ?_⟩
  intro N hN
  have hNa : Na < N := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNc : Nc < N := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨S, hS, hq, hcover⟩ := ha N hNa
  have hInt : IntegrableOn (fun α : ℝ => ‖primeFourier111 N α‖ ^ 2)
      (Set.Icc (0 : ℝ) 1) :=
    ((continuous_prime_fourier111 N (by omega)).norm.pow 2).integrableOn_Icc
  have hb := finite_cover_integral376 (fun α => ‖primeFourier111 N α‖ ^ 2)
    (fun α => sq_nonneg _) (exceptionalArcs280 N η) S
    (fun q => arcSystem111 q ((N : ℝ) ^ (1 / 7 : ℝ)) ∩ Set.Icc 0 1)
    (fun q _ => hInt.mono_set Set.inter_subset_right) hcover
  calc
    _ ≤ ∑ q ∈ S, ∫ α in arcSystem111 q ((N : ℝ) ^ (1 / 7 : ℝ)) ∩ Set.Icc 0 1,
        ‖primeFourier111 N α‖ ^ 2 := hb
    _ ≤ ∑ _q ∈ S, C * (N : ℝ) ^ (98 / 100 : ℝ) :=
      Finset.sum_le_sum (fun q hmem => hc N hNc q (hq q hmem).1 (hq q hmem).2)
    _ = (S.card : ℝ) * (C * (N : ℝ) ^ (98 / 100 : ℝ)) := by simp
    _ ≤ (A * (N : ℝ) ^ (1 / 100 : ℝ)) * (C * (N : ℝ) ^ (98 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hS (by positivity)
    _ = A * C * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (98 / 100 : ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add hNp]; congr 2; norm_num

/-- The twins carry the exact types of the leaves, read by type_of%. -/
example : type_of% @nonprincipal_sum435 := @nonprincipal_sum435_twin_sweepB1129
example : type_of% @doubled_system_mass376 := @doubled_system_mass376_twin_sweepB1129
example : type_of% @exceptional_prime_mass357 := @exceptional_prime_mass357_twin_sweepB1129

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.nonprincipal_single_twin_sweepB1129
#print axioms LeanLab.Linnik1951.nonprincipal_sum435_twin_sweepB1129
#print axioms LeanLab.Linnik1951.doubled_system_mass376_twin_sweepB1129
#print axioms LeanLab.Linnik1951.exceptional_prime_mass357_twin_sweepB1129
