/-
P0044, Cai 2002, page 603, displays 4.10 to 4.12: the exact statement of leaf118Two_remainder of
Split118SieveTwo.lean, assembled from the proved pieces of this burst. R1 by Lemma 4 through
split118_three_wu_uniform, with the p dividing N gap closed by the PROVED leaf118TwoR_R3_split118S3;
R2 by leaf118TwoR_R2_split118S3; R3 PROVED. So leaf118Two_remainder holds CONDITIONAL ON only one
LEAF: leaf_split118_wu_theorem2_bdd, Wu 1993 Theoreme 2, already in the lab; the second LEAF,
leaf118TwoR_R2_totient_recip_S3R2, is PROVED in burst-20261210 S4.
AI wrote the Lean code, Claude, burst-20261209, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRemainderWu
import LeanLab.Cai2002.Split118SieveTwoR2
import LeanLab.Cai2002.Split118SieveTwoR3

open Finset Real Filter

noncomputable section
namespace LeanLab.Cai2002

/-- Page 603 display 4.12, the statement of leaf118TwoR_R1, as leaf118TwoR_R1_split118TwoW but with
the PROVED leaf118TwoR_R3_split118S3 in place of the LEAF leaf118TwoR_R3. CONDITIONAL ON
leaf_split118_wu_theorem2_bdd. -/
theorem leaf118TwoR_R1_closed118S3 :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d),
          ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))|) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) := by
  classical
  obtain ⟨B, hB, K, hK, N0, h⟩ := split118_three_wu_uniform 5 (by norm_num)
  obtain ⟨K3, N3, h3⟩ := leaf118TwoR_R3_split118S3 B hB
  obtain ⟨N4, h4⟩ := pow_log_compare118TwoW
  refine ⟨B, hB, K + max K3 0, max (max N0 N3) (max N4 1), fun N he hN => ?_⟩
  have hN0 : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : N4 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hlev : caiD118Two N 0.95 B = sw2Level337 N B := by
    unfold caiD118Two sw2Level337; norm_num
  set ds := (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
    (fun d => Squarefree d ∧ Nat.Coprime d N) with hds
  have hstep := Finset.sum_le_sum (s := ds) fun d _ => R1_term_le118TwoW N d hN1
  rw [Finset.sum_add_distrib] at hstep
  have hwu : ∑ d ∈ ds, swWu337 N d (caiE118Two N) ≤
      ∑ d ∈ (Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d), swWu337 N d (caiE118Two N) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [hds, Finset.mem_filter, hlev] at hd
      exact Finset.mem_filter.mpr ⟨hd.1, hd.2.2.symm⟩
    · intro d _ _
      unfold swWu337
      exact abs_nonneg _
  have hwuK := h N hN0 (caiE118Two N) fun e he => caiE_pos_lt_two_thirds118TwoW N e hN1 he
  have hR3 := h3 N he hN3
  have hc := h4 N hN4
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have ha : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hlog 5)
  have hb : 0 ≤ (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hlog 2)
  have m3 : K3 * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) ≤
      max K3 0 * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hb).trans
      (mul_le_mul_of_nonneg_left hc (le_max_right _ _))
  rw [show Real.log (N : ℝ) ^ (5 : ℝ) = Real.log (N : ℝ) ^ (5 : ℕ) by
    exact_mod_cast Real.rpow_natCast (Real.log (N : ℝ)) 5, mul_div_assoc] at hwuK
  refine le_trans hstep (le_trans (add_le_add (hwu.trans hwuK) hR3) ?_)
  rw [add_mul]
  linarith

/-- Page 603 displays 4.10 to 4.12, the exact statement of leaf118Two_remainder, from
leaf118TwoR_decomp and the closed R1, R2 and R3 above. CONDITIONAL ON
leaf_split118_wu_theorem2_bdd only, since the 1/φ sum LEAF is PROVED in Split118SieveTwoR2Phi. -/
theorem leaf118Two_remainder_closed118S3 :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 +
          (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  obtain ⟨B, hB, K1, N1, h1⟩ := leaf118TwoR_R1_closed118S3
  obtain ⟨K2, N2, h2⟩ := leaf118TwoR_R2_split118S3 B hB
  obtain ⟨K3, N3, h3⟩ := leaf118TwoR_R3_split118S3 B hB
  refine ⟨B, hB, max K1 0 + max K2 0 + max K3 0, max N1 (max N2 N3), fun N he hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hdec := leaf118TwoR_decomp N B
  have e1 := h1 N he hN1
  have e2 := h2 N he hN2
  have e3 := h3 N he hN3
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have ha : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 :=
    div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hlog 5)
  have hb : 0 ≤ (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg hlog 2)
  set a := (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5
  set b := (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2
  have m1 : K1 * a ≤ max K1 0 * a := mul_le_mul_of_nonneg_right (le_max_left _ _) ha
  have m2 : K2 * b ≤ max K2 0 * b := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
  have m3 : K3 * b ≤ max K3 0 * b := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
  have p1 : 0 ≤ max K1 0 * b := mul_nonneg (le_max_right _ _) hb
  have p2 : 0 ≤ max K2 0 * a := mul_nonneg (le_max_right _ _) ha
  have p3 : 0 ≤ max K3 0 * a := mul_nonneg (le_max_right _ _) ha
  have hexp : (max K1 0 + max K2 0 + max K3 0) * (a + b) =
      max K1 0 * a + max K2 0 * b + max K3 0 * b +
        (max K1 0 * b + max K2 0 * a + max K3 0 * a) := by ring
  rw [hexp]
  linarith

end LeanLab.Cai2002
