/-
P0044, Cai 2002, page 604, display 4.14: the exact statement of `leaf118_sieve_two` of Decomp118.lean,
assembled as in `leaf118_sieve_two_split118Two` of Split118SieveTwo.lean, with the remainder LEAF
replaced by the closed `leaf118Two_remainder_closed118S3`, which is CONDITIONAL ON the Wu LEAF only
since the 1/φ sum is proved, and the Huxley LEAF replaced by `leaf118Two_huxley_closed118S4`,
CONDITIONAL ON the two prime number theorem LEAFs only. The remaining inputs of display 4.14 are
therefore the linear sieve LEAF `leaf118Two_linear_sieve`, the Wu LEAF, and two PNT LEAFs.
AI wrote the Lean code, Claude, burst-20261210, session S4. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwo
import LeanLab.Cai2002.Split118SieveTwoRemainderAll
import LeanLab.Cai2002.Split118SieveTwoHuxleyClosed

open Filter Finset Real intervalIntegral Set
open scoped Topology

noncomputable section
namespace LeanLab.Cai2002

set_option maxHeartbeats 1000000 in
/-- Page 604 display 4.14, the exact statement of leaf118_sieve_two in Decomp118.lean, from
leaf118Two_switch, the LEAF leaf118Two_linear_sieve, the closed remainder
leaf118Two_remainder_closed118S3, the closed Huxley bound leaf118Two_huxley_closed118S4 and the
proved constant eq414_margin118Two. CONDITIONAL ON leaf118Two_linear_sieve, the Wu LEAF
leaf_split118_wu_theorem2_bdd, and the two prime number theorem LEAFs leaf118TwoH_pnt_inner and
leaf118TwoH_pnt_outer. -/
theorem leaf118_sieve_two_closed118S4 :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (S2 N 0.95 : ℝ) ≤
        6.8086 * (C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2) := by
  have hI : 8 / (2 * (0.95 : ℝ) - 1) *
      (∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s) ≤ 6.8085 :=
    eq414_margin118Two
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ s in (2.29 : ℝ)..10, Real.log (2.29 - 3.29 / (s + 1)) / s :=
    ⟨_, rfl⟩
  rw [← hIdef] at hI
  have hI' : 80 / 9 * I ≤ 6.8085 := by norm_num at hI; linarith
  have hIle : I ≤ 0.77 := by linarith
  have hδ : (0 : ℝ) < 1 / 1000000 := by norm_num
  obtain ⟨K1, N1, h1⟩ := leaf118Two_switch
  obtain ⟨B, hB, K3, N3, h3⟩ := leaf118Two_remainder_closed118S3
  obtain ⟨N2, h2⟩ := leaf118Two_linear_sieve B hB (1 / 1000000) hδ
  obtain ⟨N4, h4⟩ := leaf118Two_huxley_closed118S4 (1 / 1000000) hδ
  rw [← hIdef] at h4
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K1 0 + max K3 0 + 1 := ⟨_, rfl⟩
  have hm1 : 0 ≤ max K1 0 := le_max_right _ _
  have hm3 : 0 ≤ max K3 0 := le_max_right _ _
  have hK1 : K1 ≤ max K1 0 := le_max_left _ _
  have hK3 : K3 ≤ max K3 0 := le_max_left _ _
  have hK : 1 ≤ K := by linarith
  have hKpos : 0 < K := by linarith
  have hη : (0 : ℝ) < 1 / 100000 / K := by positivity
  obtain ⟨N5, h5⟩ := remainder_log_cube_small118Two (1 / 100000 / K) hη
  obtain ⟨N6, h6⟩ := log_five_small118Two (1 / 100000 / K) hη
  refine ⟨max (max (max N1 N2) (max N3 N4)) (max (max N5 N6) 3), fun N he hN => ?_⟩
  have hN1 : N1 ≤ N := by omega
  have hN2 : N2 ≤ N := by omega
  have hN3 : N3 ≤ N := by omega
  have hN4 : N4 ≤ N := by omega
  have hN5 : N5 ≤ N := by omega
  have hN6 : N6 ≤ N := by omega
  have hN7 : 3 ≤ N := by omega
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN7
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    have h3e : exp 1 ≤ (N : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    simpa using log_le_log (exp_pos 1) h3e
  have hlp : 0 < Real.log N := by linarith
  have hC0 : 0 < C N := lt_of_lt_of_le LeanLab.ChenExplicit.twinC_pos (twinC_le_C118Two N)
  have hP : 0 < (N : ℝ) ^ (0.95 : ℝ) := rpow_pos_of_pos hNpos _
  have hz := sqrt_level_le118Two N B hB hlog1
  have hS := h1 N he hN1 _ hz
  have hSL := h2 N he hN2
  have hX := h4 N hN4
  have hR := h3 N he hN3
  have hA := h5 N hN5
  have hB5 := h6 N hN6
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = C N * (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; positivity
  rw [← hsdef] at hA hB5 ⊢
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (N : ℝ) ^ (10 / 11 : ℝ) * (1 + Real.log N) ^ 3 := ⟨_, rfl⟩
  rw [← hAdef] at hA
  obtain ⟨Bv, hBvdef⟩ : ∃ Bv : ℝ, Bv = (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 := ⟨_, rfl⟩
  rw [← hBvdef] at hB5 hR
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = caiX118Two N 0.95 := ⟨_, rfl⟩
  rw [← hXdef] at hX hSL
  -- the main term, displays 4.10 and 4.13
  have hc : C N * X / Real.log N ≤ (1 / 1000000 + I) * s := by
    rw [div_le_iff₀ hlp]
    have := mul_le_mul_of_nonneg_left hX hC0.le
    calc C N * X ≤ C N * ((I + 1 / 1000000) * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N)) := this
      _ = (1 / 1000000 + I) * s * Real.log N := by
          rw [hsdef]; field_simp; ring
  have h89 : (8 / (2 * 0.95 - 1) + 1 / 1000000 : ℝ) = 80 / 9 + 1 / 1000000 := by norm_num
  rw [h89] at hSL
  have hmain : (80 / 9 + 1 / 1000000 : ℝ) * (C N * X / Real.log N) ≤
      (80 / 9 + 1 / 1000000) * ((1 / 1000000 + I) * s) :=
    mul_le_mul_of_nonneg_left hc (by norm_num)
  have hcoef : (80 / 9 + 1 / 1000000 : ℝ) * ((1 / 1000000 + I) * s) ≤
      (6.8085 + 10 / 1000000) * s := by
    have e : (80 / 9 + 1 / 1000000 : ℝ) * ((1 / 1000000 + I) * s) =
        (80 / 9 * I + 1 / 1000000 * I + 1 / 1000000 * (80 / 9 + 1 / 1000000)) * s := by ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ hs.le
    linarith
  -- the error terms, displays 4.9, 4.11 and 4.12
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hpow23 : (N : ℝ) ^ (2 / 3 : ℝ) ≤ A := by
    have h1' : (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (10 / 11 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h2' : 1 ≤ (1 + Real.log N) ^ 3 := one_le_pow₀ (by linarith)
    have h3' : 0 ≤ (N : ℝ) ^ (10 / 11 : ℝ) := (rpow_pos_of_pos hNpos _).le
    rw [hAdef]
    calc (N : ℝ) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (10 / 11 : ℝ) := h1'
      _ = (N : ℝ) ^ (10 / 11 : ℝ) * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2' h3'
  have hlog2 : (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 ≤ A := by
    have : Real.log N ^ 2 ≤ (1 + Real.log N) ^ 3 := by nlinarith
    rw [hAdef]
    exact mul_le_mul_of_nonneg_left this (rpow_pos_of_pos hNpos _).le
  have hKA : K * A ≤ 1 / 100000 * s := by
    have := mul_le_mul_of_nonneg_left hA hKpos.le
    calc K * A ≤ K * (1 / 100000 / K * s) := this
      _ = 1 / 100000 * s := by field_simp
  have hKB : K * Bv ≤ 1 / 100000 * s := by
    have := mul_le_mul_of_nonneg_left hB5 hKpos.le
    calc K * Bv ≤ K * (1 / 100000 / K * s) := this
      _ = 1 / 100000 * s := by field_simp
  have hBv0 : 0 ≤ Bv := by rw [hBvdef]; positivity
  have hp0 : 0 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := (rpow_pos_of_pos hNpos _).le
  have hE1 : K1 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ 1 / 100000 * s := by
    have a1 : K1 * (N : ℝ) ^ (2 / 3 : ℝ) ≤ K * (N : ℝ) ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hp0
    have a2 : K * (N : ℝ) ^ (2 / 3 : ℝ) ≤ K * A := mul_le_mul_of_nonneg_left hpow23 hKpos.le
    linarith
  have hE3 : caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤ 2 / 100000 * s := by
    have hsum0 : 0 ≤ Bv + (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 := by positivity
    have a1 : K3 * (Bv + (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) ≤
        K * (Bv + (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hsum0
    have a2 : K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) ≤ K * A :=
      mul_le_mul_of_nonneg_left hlog2 hKpos.le
    rw [mul_add] at a1
    linarith
  -- combine
  calc (S2 N 0.95 : ℝ)
      ≤ (caiSiftL118Two N 0.95 (Real.sqrt (caiD118Two N 0.95 B)) : ℝ) +
          K1 * (N : ℝ) ^ (2 / 3 : ℝ) := hS
    _ ≤ (6.8085 + 10 / 1000000) * s + 2 / 100000 * s + 1 / 100000 * s := by linarith
    _ ≤ 6.8086 * s := by nlinarith

end LeanLab.Cai2002
