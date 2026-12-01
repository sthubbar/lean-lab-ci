/-
Unit sweepB1129, burst fable-20261129, session S17. Proved twins of the major arc leaves
of the 357 and 376 families of P0093, pages 161, 165, 166 and 168.

major_expansion487 and major_to_truncated487 of Decomp487c carry the exact statements of
major_expansion_remainder376 and major_to_truncated357, but they call
arc_local_expansion1622, whose proof still rests on open leaves. The live route proves
the same local expansion as local_expansion520_b1122, over copies of the definitions and
with the signed Ramanujan phase. Here that result is restated as LocalExpansion1622 and
the two 487 proofs are repeated over it, so the twins depend on GRH alone.
No existing statement or file is changed. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp487c
import LeanLab.Linnik1951.Burst1122RouteWiring

namespace LeanLab.Linnik1951

open MeasureTheory Filter Asymptotics Finset

/-- P0093 page 161 equation 6.4. Twin of arc_local_expansion1622 of SPLIT1622_major
without the Mellin hypothesis, from the proved local_expansion520_b1122. For a residual
at most 3 both main terms vanish with the convolution; for a nonnegative residual the
signed Ramanujan phase is the natural Ramanujan sum. -/
theorem arc_local_expansion1622_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) :
    ∃ B : ℝ, 0 < B ∧ ∃ N0 : ℕ, LocalExpansion1622 B N0 := by
  obtain ⟨c, hc, N0, h⟩ :=
    local_expansion520_b1122 hG (Task519.grh_mellin_transfer519_b1122 hG)
  refine ⟨c, hc, N0, ?_⟩
  intro N hN q hq hqQ n hnN
  have hb := h N hN q hq hqQ n hnN
  have hmain : localMain520 N q n =
      (((ArithmeticFunction.moebius q : ℝ) ^ 2 / (q.totient : ℝ) ^ 2 : ℝ) : ℂ) *
        LeanLab.Perelli1996.Ramanujan103.ramanujanSum q n.toNat *
        ((Real.exp (-(n.toNat : ℝ) / N) * logConvolution1622 n.toNat : ℝ) : ℂ) := by
    rcases le_or_gt n 3 with h3 | h3
    · have hz : logConvolution520 n.toNat = 0 :=
        logConvolution_vanish520 n.toNat (by omega)
      have hz' : logConvolution1622 n.toNat = 0 := hz
      simp [localMain520, hz, hz']
    · have hn0 : 0 ≤ n := by omega
      have hc' : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
      have hlc : logConvolution1622 n.toNat = logConvolution520 n.toNat := rfl
      unfold localMain520 principalCoefficient520
      rw [signedRamanujan_toNat520 q n hn0, hc', hlc]
      push_cast
      ring
  rw [hmain] at hb
  exact hb

/-- P0093 page 165 equation 8.1 and page 166 equation 8.2. Twin of the leaf major_expansion_remainder376 of Decomp376d, statement character for character. Proof text of the 487 supply of the same statement over the proved local expansion twin. The hypothesis MellinBound280 is kept in the statement and not used. Depends on GRH only. -/
theorem major_expansion_remainder376_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ A : ℝ, 0 < A ∧ ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 < N →
      |arcContribution280 k N (majorArcs280 N) - truncatedMain357 k N| ≤
        A * majorRelative376 k N +
          A * (N : ℝ) ^ (1 - (1 / 1000 : ℝ)) * Real.log N ^ (k + 13) := by
  obtain ⟨B, hB, N0, hL⟩ := arc_local_expansion1622_twin_sweepB1129 hG
  obtain ⟨B', hB', hC⟩ := log_convolution_estimate487
  exact major_bookkeeping1622 k hk B hB N0 hL B' hB' hC

/-- P0093 page 165 equation 8.1, page 166 equation 8.2 and page 168 equation 10.7. Twin of the leaf major_to_truncated357 of Decomp357b, statement character for character. Proof text of the 487 supply of the same statement over the proved local expansion twin. The hypothesis MellinBound280 is kept in the statement and not used. Depends on GRH only. -/
theorem major_to_truncated357_twin_sweepB1129 (hG : LeanLab.DERZ1997.GRH) (hM : MellinBound280)
    (k : ℕ) (hk : 3 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 < N →
      |arcContribution280 k N (majorArcs280 N) - truncatedMain357 k N| ≤
        ε * scale111 k N := by
  obtain ⟨A, hA, Na, ha⟩ := major_expansion_remainder376_twin_sweepB1129 hG hM k hk
  obtain ⟨Nr, hr⟩ := major_relative_negligible_proved442 k hk (ε / (2 * A)) (by positivity)
  obtain ⟨Np, hp⟩ := power_saving_negligible357 A (1 / 1000) hA
    (by norm_num) (k + 13) (ε / 2) (by positivity)
  refine ⟨max 2 (max Na (max Nr Np)), ?_⟩
  intro N hev hN
  have h2 : 2 < N := lt_of_le_of_lt (le_max_left _ _) hN
  have hNa : Na < N := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNr : Nr < N := lt_of_le_of_lt
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hNp : Np < N := lt_of_le_of_lt
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
  have hscale : (N : ℝ) ≤ scale111 k N := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl : Real.log 2 ≤ Real.log N :=
      Real.log_le_log (by norm_num) (by exact_mod_cast h2.le)
    have hr : 1 ≤ Real.log N / Real.log 2 := (le_div_iff₀ hl2).mpr (by simpa using hl)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hr)
  have hrel : A * majorRelative376 k N ≤ (ε / 2) * scale111 k N := by
    calc
      _ ≤ A * (ε / (2 * A) * scale111 k N) :=
        mul_le_mul_of_nonneg_left (hr N hev hNr) hA.le
      _ = _ := by field_simp [hA.ne']
  have hpower : A * (N : ℝ) ^ (1 - (1 / 1000 : ℝ)) * Real.log N ^ (k + 13) ≤
      (ε / 2) * scale111 k N :=
    (hp N hNp).trans (mul_le_mul_of_nonneg_left hscale (by positivity))
  calc
    _ ≤ A * majorRelative376 k N +
        A * (N : ℝ) ^ (1 - (1 / 1000 : ℝ)) * Real.log N ^ (k + 13) := ha N hev hNa
    _ ≤ (ε / 2) * scale111 k N + (ε / 2) * scale111 k N := add_le_add hrel hpower
    _ = _ := by ring

/-- The twins carry the exact types of the leaves, read by type_of%. -/
example : type_of% @major_expansion_remainder376 :=
  @major_expansion_remainder376_twin_sweepB1129
example : type_of% @major_to_truncated357 := @major_to_truncated357_twin_sweepB1129

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.arc_local_expansion1622_twin_sweepB1129
#print axioms LeanLab.Linnik1951.major_expansion_remainder376_twin_sweepB1129
#print axioms LeanLab.Linnik1951.major_to_truncated357_twin_sweepB1129
