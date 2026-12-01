/-
Route 5.5 closed. P0093, Linnik 1951, page 160 equation 5.5, the mixed term. Burst
fable-20261129, session S17, step route55-1129-p3.

This file holds no new mathematics. It wires four results of today's burst, each proved on
its own branch, into the two statements they were made for. Both statements are read by
type_of%, so they cannot drift from the originals.

1. mixed_bound520_proved1129 is the exact statement of mixed_bound520 of Decomp520a, P0093
   page 160 display 5.5 with the sixth power of ln N, from mixed_bound520_of_arc_mass1129 of
   Fable1129MixedLn6 and principal_arc_mass491_proved of PROVED_fejer_arc_majorant1129.
2. mixed_pair_bound491_proved1129 is the exact statement of the LEAF mixed_pair_bound491 of
   SPLIT_mixed_bound491. Its proof is the assembly mixed_pair_bound491_repair of
   SPLIT_mixed_pair_repair491, copied word for word, with the three open leaves of that
   file replaced by their proved twins: principal_arc_mass491_proved,
   modulus_over_totient491_proved of Fable1129ModulusOverTotient and
   gauss_phase_product_le491_twin1129 of Twin_gauss_phase_product_noncoprime1129.

No definition and no open step in this file. No declaration on main consumes
mixed_pair_bound491, so there is no parent one level up to restate; see the notes file
notes/fable-20261129/Linnik1951-route55-1129-p3.md.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Fable1129MixedLn6
import LeanLab.Linnik1951.PROVED_fejer_arc_majorant1129
import LeanLab.Linnik1951.Fable1129ModulusOverTotient
import LeanLab.Linnik1951.Twin_gauss_phase_product_noncoprime1129
import LeanLab.Linnik1951.Decomp520a

namespace LeanLab.Linnik1951

open Finset MeasureTheory

/-- P0093 page 160 display 5.5 with ln^6 N: the exact statement of mixed_bound520 of
Decomp520a, read by type_of%. Proof: mixed_bound520_of_arc_mass1129 applied to the proved
twin principal_arc_mass491_proved of the short arc mass leaf. The only hypothesis is the
GRH hypothesis that mixed_bound520 itself carries. -/
theorem mixed_bound520_proved1129 : type_of% @mixed_bound520 :=
  mixed_bound520_of_arc_mass1129 principal_arc_mass491_proved

set_option maxHeartbeats 1000000 in
/-- P0093 page 160 equation 5.5, the pair step: the exact statement of the LEAF
mixed_pair_bound491 of SPLIT_mixed_bound491, read by type_of%. Proof: the assembly
mixed_pair_bound491_repair of SPLIT_mixed_pair_repair491 word for word, with its three
open leaves replaced by the proved twins principal_arc_mass491_proved,
modulus_over_totient491_proved and gauss_phase_product_le491_twin1129. CONDITIONAL ON
MellinBound280 exactly as the leaf is. -/
theorem mixed_pair_bound491_proved1129 : type_of% @mixed_pair_bound491 := by
  intro hM
  obtain ⟨B, hB, NB, hMB⟩ := hM
  obtain ⟨C1, hC1, N1, hP⟩ := principal_arc_mass491_proved
  obtain ⟨D, hD, N2, hQ⟩ := modulus_over_totient491_proved
  refine ⟨2 * D * Real.sqrt (C1 * B), by positivity, max (max NB N1) (max N2 3), ?_⟩
  intro N hN q hq hqQ n χ hχ
  have hNB : NB < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N1 < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : N2 < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : 3 < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNr : (3 : ℝ) < (N : ℝ) := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog : (1 : ℝ) < Real.log N := by
    rw [Real.lt_log_iff_exp_lt hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hqr : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hτ : (0 : ℝ) < (N : ℝ) ^ (1 / 7 : ℝ) := by positivity
  have hR : (0 : ℝ) < (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) := by positivity
  have hq7 : (q : ℝ) ≤ (N : ℝ) ^ (1 / 7 : ℝ) :=
    le_trans hqQ (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  set I : ℝ := ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
      (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
      ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ *
        ‖characterPrime280 χ N z‖ with hIdef
  set P : ℝ := ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
      (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
      ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2 with hPdef
  set X : ℝ := ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
      (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
      ‖characterPrime280 χ N z‖ ^ 2 with hXdef
  have hle : -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))) ≤ 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by
    have : 0 < 1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) := by positivity
    linarith
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hle (fun z _ => by positivity)
  have hP0 : 0 ≤ P := intervalIntegral.integral_nonneg hle (fun z _ => by positivity)
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg hle (fun z _ => by positivity)
  have hred := mixed_pair_reduction491 N q n χ hq (by omega)
  rw [← hIdef] at hred
  have hGP := gauss_phase_product_le491_twin1129 q hq n χ
  have hCS : I ^ 2 ≤ P * X := mixed_mass_cauchy_schwarz491 N q (by omega) hq χ
  have hPb : P ≤ C1 * (N : ℝ) / Real.log N ^ 2 := hP N hN1 q hq hqQ
  have hXb : X ≤ B * (N : ℝ) / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)) * Real.log N ^ 13 :=
    hMB N hNB q hq hq7 χ hχ
  have hqD : (q : ℝ) ≤ D * (q.totient : ℝ) * Real.sqrt (Real.log N) := hQ N hN2 q hq hqQ
  -- notation for the scale
  set L : ℝ := Real.log N with hL
  set R : ℝ := (q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ) with hRdef
  set φ : ℝ := (q.totient : ℝ) with hφdef
  have hL0 : 0 < L := by linarith
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL0.le
  have hsR2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR.le
  have hsCB : Real.sqrt (C1 * B) ^ 2 = C1 * B := Real.sq_sqrt (by positivity)
  -- bound I squared
  have hPX : P * X ≤ (C1 * (N : ℝ) / L ^ 2) * (B * (N : ℝ) / R * L ^ 13) :=
    mul_le_mul hPb hXb hX0 (by positivity)
  have hI2 : I ^ 2 ≤ C1 * B * (N : ℝ) ^ 2 * L ^ 11 / R := by
    have e : (C1 * (N : ℝ) / L ^ 2) * (B * (N : ℝ) / R * L ^ 13) =
        C1 * B * (N : ℝ) ^ 2 * L ^ 11 / R := by
      field_simp
    linarith [hCS, hPX, e.le, e.ge]
  -- the target scale
  set T : ℝ := 2 * D * Real.sqrt (C1 * B) * (N : ℝ) * L ^ 6 / (φ * Real.sqrt R) with hT
  have hT0 : 0 ≤ T := by positivity
  have hcoef0 : 0 ≤ ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / φ ^ 2 := by positivity
  have hstep1 : 2 * (‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / φ ^ 2) * I ≤
      2 * ((q : ℝ) / φ ^ 2) * I := by
    have : ‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / φ ^ 2 ≤ (q : ℝ) / φ ^ 2 :=
      div_le_div_of_nonneg_right hGP (by positivity)
    nlinarith
  have hstep2 : 2 * ((q : ℝ) / φ ^ 2) * I ≤ T := by
    have hlhs0 : 0 ≤ 2 * ((q : ℝ) / φ ^ 2) * I := by positivity
    rw [← abs_of_nonneg hlhs0, ← abs_of_nonneg hT0]
    apply sq_le_sq.mp
    have hq2 : (q : ℝ) ^ 2 ≤ D ^ 2 * φ ^ 2 * L := by
      have h0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
      have := mul_self_le_mul_self h0 hqD
      nlinarith [hsL]
    have eT : T ^ 2 = 4 * D ^ 2 * (C1 * B) * (N : ℝ) ^ 2 * L ^ 12 / (φ ^ 2 * R) := by
      rw [hT, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsCB, hsR2]
      ring
    have eL : (2 * ((q : ℝ) / φ ^ 2) * I) ^ 2 = 4 * (q : ℝ) ^ 2 * I ^ 2 / φ ^ 4 := by
      rw [mul_pow, mul_pow, div_pow]; ring
    rw [eL, eT]
    have hφ4 : 0 < φ ^ 4 := by positivity
    rw [div_le_div_iff₀ hφ4 (by positivity)]
    have hA : 4 * (q : ℝ) ^ 2 * I ^ 2 ≤ 4 * (D ^ 2 * φ ^ 2 * L) * (C1 * B * (N : ℝ) ^ 2 * L ^ 11 / R) :=
      mul_le_mul (by linarith [hq2]) hI2 (sq_nonneg _) (by positivity)
    have e2 : 4 * (D ^ 2 * φ ^ 2 * L) * (C1 * B * (N : ℝ) ^ 2 * L ^ 11 / R) * (φ ^ 2 * R) =
        4 * D ^ 2 * (C1 * B) * (N : ℝ) ^ 2 * L ^ 12 * φ ^ 4 := by
      field_simp
    have hB2 : 0 ≤ φ ^ 2 * R := by positivity
    have hA' := mul_le_mul_of_nonneg_right hA hB2
    rw [e2] at hA'
    linarith
  calc ‖characterPair491 N q n 1 χ + characterPair491 N q n χ 1‖
      ≤ 2 * (‖conjugateGauss491 q χ‖ * ‖residuePhase555 q n χ‖ / φ ^ 2) * I := hred
    _ ≤ 2 * ((q : ℝ) / φ ^ 2) * I := hstep1
    _ ≤ T := hstep2

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.mixed_bound520_proved1129
#print axioms LeanLab.Linnik1951.mixed_pair_bound491_proved1129
