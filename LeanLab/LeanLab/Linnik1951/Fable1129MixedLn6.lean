/-
Fable reset burst 2026-11-29, session S12. P0093 page 160, display 5.5.
mixed_bound520 of Decomp520a, the ln^6 form of 5.5, is the last sorry carrier in the
closure of linnik1951_decomposed111 without a proved twin; the lab proves only the ln^7
form, mixed_bound520_repaired_b1122. That proof bounds the mass of the principal series on
the arc by the full period Parseval mass, C N over ln N, and loses the square root of
q over phi of q against ln N. With the short arc mass C N over ln squared N, which is the
existing LEAF principal_arc_mass491 of SPLIT_mixed_pair_repair491, the same Cauchy Schwarz
chain gives ln^6. This file proves the exact statement of mixed_bound520 from that leaf,
read by type_of%, with GRH and the proved Task519.grh_mellin_transfer519_b1122. So
mixed_bound520 is reduced to principal_arc_mass491; no new sorry, no definition, no
existing file edited.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Burst1122RouteWiring
import LeanLab.Linnik1951.SPLIT_mixed_pair_repair491
import LeanLab.Linnik1951.MixedSupply696

namespace LeanLab.Linnik1951

open Finset MeasureTheory

/-- The Cauchy Schwarz chain of mixed_chain_prep1121 with the short arc mass C1 N over
L squared in place of C1 N over L. The power of L in the result drops from 7 to 6. -/
theorem mixed_chain_ln6_1129 (m c S M R φ q τ Nr L C1 C2 : ℝ)
    (hφ : 0 < φ) (hq : 0 < q) (hτ : 0 < τ) (hNr : 0 ≤ Nr) (hL : 1 ≤ L)
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hc0 : 0 ≤ c) (hM0 : 0 ≤ M) (hR0 : 0 ≤ R)
    (hm : m ≤ 2 * c * S) (hc : c ≤ 1 / φ)
    (hS : S ≤ Real.sqrt (φ * M) * Real.sqrt R)
    (hM : M ≤ C1 * Nr / L ^ 2) (hR : R ≤ C2 * Nr / τ * L ^ 13)
    (hqφ : q / φ ≤ L) :
    m ≤ 2 * Real.sqrt (C1 * C2) * Nr * L ^ 6 / Real.sqrt (q * τ) := by
  have hL0 : 0 ≤ L := by linarith
  have hqτ : 0 < q * τ := mul_pos hq hτ
  set T : ℝ := Real.sqrt (C1 * C2) * Nr * L ^ 6 / Real.sqrt (q * τ) with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have key : c * S ≤ T := by
    by_cases hS0 : S ≤ 0
    · have : c * S ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0 hS0
      linarith
    rw [not_le] at hS0
    have h1 : c * S ≤ (1 / φ) * (Real.sqrt (φ * M) * Real.sqrt R) :=
      mul_le_mul hc hS hS0.le (by positivity)
    refine h1.trans ?_
    have hA0 : 0 ≤ (1 / φ) * (Real.sqrt (φ * M) * Real.sqrt R) := by positivity
    rw [← pow_le_pow_iff_left₀ hA0 hT0 (two_ne_zero)]
    have hlhs : ((1 / φ) * (Real.sqrt (φ * M) * Real.sqrt R)) ^ 2 = M * R / φ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hR0]
      field_simp
    have hrhs : T ^ 2 = C1 * C2 * Nr ^ 2 * L ^ 12 / (q * τ) := by
      rw [hT, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt hqτ.le]
      ring
    rw [hlhs, hrhs]
    have hMR : M * R ≤ (C1 * Nr / L ^ 2) * (C2 * Nr / τ * L ^ 13) :=
      mul_le_mul hM hR hR0 (by positivity)
    have hinv : 1 / φ ≤ L / q := by
      rw [div_le_div_iff₀ hφ hq]
      rw [div_le_iff₀ hφ] at hqφ
      linarith
    have hLpos : 0 < L := by linarith
    calc M * R / φ = (M * R) * (1 / φ) := by ring
      _ ≤ ((C1 * Nr / L ^ 2) * (C2 * Nr / τ * L ^ 13)) * (L / q) :=
          mul_le_mul hMR hinv (by positivity) (by positivity)
      _ = C1 * C2 * Nr ^ 2 * L ^ 12 / (q * τ) := by
          field_simp
  have : 2 * c * S = 2 * (c * S) := by ring
  rw [this] at hm
  have hfin : 2 * Real.sqrt (C1 * C2) * Nr * L ^ 6 / Real.sqrt (q * τ) = 2 * T := by
    rw [hT]; ring
  rw [hfin]
  linarith

/-- P0093 page 160 display 5.5, the exact statement of mixed_bound520, CONDITIONAL ON the
existing LEAF principal_arc_mass491, the short arc mass of the principal series, whose
statement is read by type_of%. GRH enters through residue_square_mean520_b1122 with the
proved transfer Task519.grh_mellin_transfer519_b1122. -/
theorem mixed_bound520_of_arc_mass1129 (hA : type_of% @principal_arc_mass491) :
    type_of% @mixed_bound520 := by
  intro hG
  obtain ⟨C2, hC2, N2, hR⟩ :=
    residue_square_mean520_b1122 hG (Task519.grh_mellin_transfer519_b1122 hG)
  obtain ⟨C1, hC1, N1, hArc⟩ := hA
  obtain ⟨N3, hTot⟩ := q_div_totient_le_log_prep1121
  refine ⟨2 * Real.sqrt (C1 * C2), by positivity, max 200 (max N1 (max N2 N3)), ?_⟩
  intro N hN q hq hqQ n hn
  have h200 : 200 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNs : max N1 (max N2 N3) < N := lt_of_le_of_lt (le_max_right _ _) hN
  have hN1 : N1 < N := lt_of_le_of_lt (le_max_left _ _) hNs
  have hN2 : N2 < N := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hNs
  have hN3 : N3 < N := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hNs
  have hNone : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  haveI : NeZero q := ⟨by omega⟩
  set τ : ℝ := (N : ℝ) ^ (1 / 7 : ℝ) with hτdef
  have hτ : 0 < τ := Real.rpow_pos_of_pos hNpos _
  set r : ℝ := 1 / ((q : ℝ) * τ) with hrdef
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  have hL : 1 ≤ Real.log N := by
    have h3 : Real.exp 1 ≤ (N : ℝ) := by
      have he := Real.exp_one_lt_d9
      have : (200 : ℝ) < (N : ℝ) := by exact_mod_cast h200
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    simpa using this
  set s := (range q).filter (fun a => Nat.Coprime a q) with hs
  have hcard : (s.card : ℝ) = (q.totient : ℝ) := by
    rw [hs, Nat.totient_eq_card_coprime]
    congr 2
    apply Finset.filter_congr
    intro a _
    exact Nat.coprime_comm
  set M : ℝ := ∫ z in -r..r, ‖principalPrime520 N q z‖ ^ 2 with hMdef
  set R : ℝ := ∑ a ∈ s, ∫ z in -r..r, ‖residueError520 N q a z‖ ^ 2 with hRdef
  set S : ℝ := ∑ a ∈ s, ∫ z in -r..r, ‖principalPrime520 N q z‖ * ‖residueError520 N q a z‖
    with hSdef
  have hm := mixed_norm_le_prep1121 N q hNone n
  have hc := coefficient_le_inv_totient_prep1121 q hq
  have hS : S ≤ Real.sqrt ((q.totient : ℝ) * M) * Real.sqrt R := by
    have h := arc_cauchy_schwarz_prep1121 s r hr0 (fun z => ‖principalPrime520 N q z‖)
      (fun a z => ‖residueError520 N q a z‖)
      (continuous_principal520 N q hNone).norm
      (fun a => (continuous_residue520 N q a hNone).norm)
    rw [hcard] at h
    exact h
  have hM : M ≤ C1 * (N : ℝ) / Real.log N ^ 2 := by
    have hmass := hArc N hN1 q hq hqQ
    have heq : M = ∫ z in -(1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ)))..
        (1 / ((q : ℝ) * (N : ℝ) ^ (1 / 7 : ℝ))),
        ‖characterPrime280 (1 : DirichletCharacter ℂ q) N z‖ ^ 2 := by
      rw [hMdef, hrdef, hτdef]
      congr 1
      funext z
      rw [principal_character696 N q hNone z]
    rw [heq]
    exact hmass
  have hR' : R ≤ C2 * (N : ℝ) / τ * Real.log N ^ 13 := hR N hN2 q hq hqQ
  have hqφ := hTot N hN3 q hq hqQ
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact intervalIntegral.integral_nonneg (by linarith) (fun z _ => by positivity)
  have hR0 : 0 ≤ R := by
    rw [hRdef]
    exact Finset.sum_nonneg (fun a _ =>
      intervalIntegral.integral_nonneg (by linarith) (fun z _ => by positivity))
  exact mixed_chain_ln6_1129 _ _ S M R _ _ τ _ _ C1 C2 hφ hqpos hτ hNpos.le hL hC1 hC2
    (norm_nonneg _) hM0 hR0 hm hc hS hM hR' hqφ

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.mixed_chain_ln6_1129
#print axioms LeanLab.Linnik1951.mixed_bound520_of_arc_mass1129
