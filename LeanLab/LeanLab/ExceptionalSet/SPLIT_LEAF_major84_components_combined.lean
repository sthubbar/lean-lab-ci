/-
Split of the leaf LEAF_major84_components_combined of ExceptionalSet/DecompF10158
into the three major-arc component estimates: the main term lower bound on majorD3,
the remainder upper bound on majorD5, and the double-zero estimate on majorD4 with
its intermediate parameter l. The assembly combines the three leaves with the single
constant C = C1 + C2 + C4 and the maximum of the thresholds.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.DecompF10158

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral
open LeanLab.ExceptionalSet.Lu2010Arcs
open LeanLab.ExceptionalSet.Lu2010Eq63
open Filter MeasureTheory Topology Finset Real

attribute [local instance] Classical.propDecidable

/-- LEAF: the main term lower bound step. For large N and even k in Win N, the real
part of majorD3 N k is at least majorScale N k minus C times the power saving
N^(1 - 0.00005). This is the first conjunct of the combined component statement. -/
theorem LEAF_major84_split_d3_lower :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re := by
  obtain ⟨C, hC, N0, h⟩ := LEAF_major84_d3_lower_bound
  exact ⟨C, hC, N0, fun N hN _hexc k hk hke => h N hN k hk hke⟩

/-- LEAF: the remainder upper bound step. For large N and even k in Win N, the norm of
majorD5 N k is at most C times the totient ratio, N, and (log N)^(-1/2).
This is the second conjunct of the combined component statement. -/
theorem LEAF_major84_split_d5_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
  obtain ⟨C, hC, N0, h⟩ := LEAF_major84_d5_upper_bound
  exact ⟨C, hC, N0, fun N hN _hexc k hk hke => h N hN k hk hke⟩

/-- LEAF: the double-zero bound step. For every cutoff M above a threshold, there are
a constant C and a threshold N0 such that for large N, under not SmallExc N, every
even k in Win N admits l with (log log log N)^(-1) < l ≤ 0.001 and majorD4 N k bounded
in norm by majorScale N k times (1 - l + C (log log N)^(-1/2)) plus the printed
remainder. This is the third conjunct of the combined component statement. -/
theorem LEAF_major84_split_d4_bound :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖
        ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
          ‖majorD4 N k‖ < S * (1 - l + E) + R := by sorry

/-- ASSEMBLY: the combined component statement from the three component leaves. The
constants add as C = C1 + C2 + C4 and the threshold is the maximum of the three
thresholds and 3. Monotonicity in C of the three bounds, positivity of majorScale,
and nonnegativity of (log log N)^(-1/2) for N ≥ 3 absorb the separate constants. -/
theorem LEAF_major84_components_combined_split :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        let S := majorScale N k
        let E := C * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)
        let R := ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖
        S - C * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤ (majorD3 N k).re ∧
          ‖majorD5 N k‖ ≤ C * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) ∧
          (‖majorD4 N k‖ < S * (0.998 + E) + R ∨ ‖majorD4 N k‖ < S * (0.99 + E) + R ∨
            ∃ l : ℝ, (Real.log (Real.log (Real.log N)))⁻¹ < l ∧ l ≤ 0.001 ∧
              ‖majorD4 N k‖ < S * (1 - l + E) + R) := by
  obtain ⟨C1, hC1, N1, h1⟩ := LEAF_major84_split_d3_lower
  obtain ⟨C2, hC2, N2, h2⟩ := LEAF_major84_split_d5_upper
  obtain ⟨M4, hM4⟩ := LEAF_major84_split_d4_bound
  refine ⟨M4, fun M hM => ?_⟩
  obtain ⟨C4, hC4, N4, h4⟩ := hM4 M hM
  refine ⟨C1 + C2 + C4, by linarith, max (max (max N1 N2) N4) 3, ?_⟩
  intro N hN hexc k hk hke
  have hN1 : N1 ≤ N := by omega
  have hN2 : N2 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hD3 := h1 N hN1 hexc k hk hke
  have hD5 := h2 N hN2 hexc k hk hke
  have hD4 := h4 N hN4 hexc k hk hke
  dsimp only at hD3 hD5 hD4
  obtain ⟨l, hlτ, hl001, hD4l⟩ := hD4
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hS : 0 ≤ majorScale N k := by
    unfold majorScale
    rw [mul_assoc, bad_mul N (by omega)]
    exact mul_nonneg (BG2026.Sing_pos k).le (by positivity)
  have hlog1 : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans hN3)
  have hL : 0 ≤ (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) :=
    Real.rpow_nonneg (Real.log_nonneg hlog1) _
  have hC1le : C1 ≤ C1 + C2 + C4 := by linarith
  have hC2le : C2 ≤ C1 + C2 + C4 := by linarith
  have hC4le : C4 ≤ C1 + C2 + C4 := by linarith
  have hpow : 0 ≤ (N : ℝ) ^ (1 - 0.00005 : ℝ) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hD3' : majorScale N k - (C1 + C2 + C4) * (N : ℝ) ^ (1 - 0.00005 : ℝ) ≤
      (majorD3 N k).re := by
    have hmul := mul_le_mul_of_nonneg_right hC1le hpow
    linarith
  have hK : 0 ≤ ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by
    have hratio : 0 ≤ (k : ℝ) / (k.totient : ℝ) :=
      div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg _)
    have hlogN : 0 ≤ Real.log (N : ℝ) := by linarith
    exact mul_nonneg (mul_nonneg hratio (Nat.cast_nonneg N)) (Real.rpow_nonneg hlogN _)
  have hD5' : ‖majorD5 N k‖ ≤ (C1 + C2 + C4) * ((k : ℝ) / (k.totient : ℝ)) * N *
      (Real.log N) ^ (-(1 / 2) : ℝ) := by
    refine hD5.trans ?_
    calc C2 * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)
        = C2 * (((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)) := by ring
      _ ≤ (C1 + C2 + C4) * (((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ)) :=
          mul_le_mul_of_nonneg_right hC2le hK
      _ = (C1 + C2 + C4) * ((k : ℝ) / (k.totient : ℝ)) * N * (Real.log N) ^ (-(1 / 2) : ℝ) := by ring
  have hD4' : ‖majorD4 N k‖ <
      majorScale N k * (1 - l + (C1 + C2 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) +
        ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ := by
    refine lt_of_lt_of_le hD4l ?_
    have hmul : C4 * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) ≤
        (C1 + C2 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ) :=
      mul_le_mul_of_nonneg_right hC4le hL
    have hSterm : majorScale N k * (1 - l + C4 * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) ≤
        majorScale N k * (1 - l + (C1 + C2 + C4) * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hS
    linarith
  refine ⟨hD3', hD5', Or.inr (Or.inr ⟨l, hlτ, hl001, ?_⟩)⟩
  exact hD4'

end LeanLab.ExceptionalSet.SplitS5LuZeros
