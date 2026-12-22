/-
Cai 2002 (P0044), page 603, displays 4.11 and 4.12: the exact statement of leaf118Two_remainder
from the split of the total remainder into R1 and R2. R1 is the Wu sum of Lemma 4 in the form
split118_three_wu_uniform, CONDITIONAL on the cited LEAF leaf_split118_wu_theorem2_bdd; R2 is
leaf118Two_R2_bound. Burst-20261209, session S2, KEEP GOING after unit S2-01.
AI wrote the Lean code, Claude. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwo
import LeanLab.Cai2002.Split118SieveThree
import LeanLab.Cai2002.Split118TwoRemR2
import LeanLab.Cai2002.Split118SieveTwoHuxley
import LeanLab.Cai2002.Decomp337b

open Finset Real intervalIntegral
noncomputable section
namespace LeanLab.Cai2002

/-- Every e in E is positive and below N^(2/3), copied from the proof of leaf118TwoH_endpoint. -/
theorem caiE118Two_lt_two_thirds (N : ℕ) (hN : 1 ≤ N) (e : ℕ) (he : e ∈ caiE118Two N) :
    0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, _, hp1lt, _, hp2ub, _⟩
  have hp1pos : 0 < p1 := hp1.pos
  have hepos : 0 < e := by
    rw [heq]
    exact Nat.mul_pos hp1pos hp2.pos
  have hNnat : (1 : ℕ) ≤ N := hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNnat
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp1R : (0 : ℝ) < p1 := by exact_mod_cast hp1pos
  rw [z2] at hp1lt
  have hp1_lt_third : (p1 : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) :=
    lt_of_lt_of_le hp1lt
      (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (1 / 3.29 : ℝ) ≤ 1 / 3))
  have hmul : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (4 / 3 : ℝ) := by
    have hlt : (p1 : ℝ) * (N : ℝ) < (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) :=
      mul_lt_mul_of_pos_right hp1_lt_third hNpos
    have hpow : (N : ℝ) ^ (1 / 3 : ℝ) * (N : ℝ) = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_add_one hNpos.ne']
      congr 1
      norm_num
    exact hlt.trans_eq hpow
  have hhalf : (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) =
      ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by
    have hnn : (0 : ℝ) ≤ (N : ℝ) / p1 := div_nonneg hNpos.le hp1R.le
    have hsq : ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = p1 := by
      rw [← Real.rpow_mul hp1R.le, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    have hprod : ((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1) = (p1 : ℝ) * (N : ℝ) := by
      rw [Real.rpow_two]
      field_simp [hp1R.ne']
    calc (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ))
        = ((p1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) := by rw [hsq]
      _ = (((p1 : ℝ) ^ (2 : ℝ)) * ((N : ℝ) / p1)) ^ (1 / 2 : ℝ) := by
          rw [← Real.mul_rpow (Real.rpow_nonneg hp1R.le _) hnn]
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := by rw [hprod]
  have heN : (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
    have hpow : ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hNpos.le]
      congr 1
      norm_num
    calc (e : ℝ) = (p1 : ℝ) * (p2 : ℝ) := by rw [heq, Nat.cast_mul]
      _ < (p1 : ℝ) * (((N : ℝ) / p1) ^ (1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_left hp2ub hp1R
      _ = ((p1 : ℝ) * (N : ℝ)) ^ (1 / 2 : ℝ) := hhalf
      _ < ((N : ℝ) ^ (4 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (mul_nonneg hp1R.le hNpos.le) hmul (by norm_num)
      _ = (N : ℝ) ^ (2 / 3 : ℝ) := hpow
  exact ⟨hepos, heN⟩

/-- The Li increment is nonnegative for 2 ≤ a ≤ b. -/
theorem li118_inc_nonneg118 (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) : 0 ≤ li118 b - li118 a := by
  let f : ℝ → ℝ := fun t => 1 / Real.log t
  have hc (u v : ℝ) (hu : 2 ≤ u) (huv : u ≤ v) :
      IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    exact continuousOn_const.div
      (continuousOn_id.log (fun t ht => by change t ≠ 0; linarith [ht.1]))
      (fun t ht => ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hi := intervalIntegral.integral_add_adjacent_intervals (hc 2 a le_rfl ha) (hc a b ha hab)
  have hid : li118 b - li118 a = ∫ t in a..b, f t := by
    change (∫ t in (2 : ℝ)..b, f t) - (∫ t in (2 : ℝ)..a, f t) = _
    linarith
  rw [hid]
  apply intervalIntegral.integral_nonneg hab
  intro t ht
  dsimp [f]
  have : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
  positivity

/-- The exact statement of leaf118Two_remainder, from split118_three_wu_uniform with A = 5 for R1
and leaf118Two_R2_bound for R2, by splitting each d term over e coprime to d and not.
CONDITIONAL ON the cited LEAF leaf_split118_wu_theorem2_bdd only, leaf118Two_R2_bound is proved. -/
theorem leaf118Two_remainder_from_pieces :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 +
          (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  classical
  obtain ⟨B, hB, K1, hK1, N1, h1⟩ := split118_three_wu_uniform 5 (by norm_num)
  obtain ⟨K2, N2, h2⟩ := leaf118Two_R2_bound B hB
  obtain ⟨N3, h3⟩ := leaf118TwoH_endpoint
  refine ⟨B, hB, max K1 K2, max (max N1 N2) (max N3 2), fun N hNe hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN4 : 2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN4
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hE : ∀ e ∈ caiE118Two N, 0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := fun e he =>
    caiE118Two_lt_two_thirds N (by omega) e he
  have hW := h1 N hN1 (caiE118Two N) hE
  have hR2 := h2 N hNe hN2
  have hlevel : caiD118Two N 0.95 B = sw2Level337 N B := by
    unfold caiD118Two sw2Level337
    rw [show (0.95 : ℝ) - 1 / 2 = 0.45 by norm_num]
  have hidx : caiLIdx118Two N 0.95 = switchedIndex306 N (caiE118Two N) := by
    ext ⟨e, p⟩
    simp only [caiLIdx118Two, switchedIndex306, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨he, _⟩, hp, hc, hlo, hlt⟩
      have hep := (hE e he).1
      exact ⟨⟨he, lt_of_le_of_lt (Nat.le_mul_of_pos_left p hep) hlt⟩, hp, hc, hlo, hlt⟩
    · rintro ⟨⟨he, hpN⟩, hp, hc, hlo, hlt⟩
      exact ⟨⟨he, by omega⟩, hp, hc, hlo, hlt⟩
  have hX : caiX118Two N 0.95 = ∑ e ∈ caiE118Two N, switchedLiTerm337 N e := rfl
  have hli : ∀ e ∈ caiE118Two N, 0 ≤ switchedLiTerm337 N e := by
    intro e he
    obtain ⟨hep, h2e⟩ := h3 N hN3 e he
    have heR : (0 : ℝ) < e := by exact_mod_cast hep
    have hNθ : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    have hab : ((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e ≤ (N : ℝ) / e :=
      div_le_div_of_nonneg_right (by linarith) heR.le
    exact li118_inc_nonneg118 _ _ h2e hab
  set S := (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter
    (fun d => Squarefree d ∧ Nat.Coprime d N) with hS
  have hterm : ∀ d ∈ S,
      |((((caiLIdx118Two N 0.95).filter (fun b => d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) -
        caiX118Two N 0.95 / (Nat.totient d : ℝ)| ≤
      swWu337 N d (caiE118Two N) + (1 / (Nat.totient d : ℝ)) *
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d), switchedLiTerm337 N e := by
    intro d hd
    have hdc : Nat.Coprime d N := (Finset.mem_filter.mp hd).2.2
    have hsp := switched_remainder_split337 N d hdc.symm (caiE118Two N)
    rw [← hidx, ← hX] at hsp
    refine le_trans hsp (add_le_add le_rfl (le_of_eq ?_))
    have hnn : 0 ≤ ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
        switchedLiTerm337 N e / (Nat.totient d : ℝ) :=
      Finset.sum_nonneg (fun e he => div_nonneg (hli e (Finset.mem_filter.mp he).1)
        (Nat.cast_nonneg _))
    rw [abs_of_nonneg hnn, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hsum1 : caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤
      ∑ d ∈ S, swWu337 N d (caiE118Two N) + ∑ d ∈ S, (1 / (Nat.totient d : ℝ)) *
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d), switchedLiTerm337 N e := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hsub : ∑ d ∈ S, swWu337 N d (caiE118Two N) ≤
      ∑ d ∈ (Finset.Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d),
        swWu337 N d (caiE118Two N) := by
    rw [← hlevel]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      have := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨this.1, this.2.2.symm⟩
    · intro d _ _
      exact abs_nonneg _
  have hlog5 : (Real.log N) ^ (5 : ℝ) = Real.log N ^ 5 := by
    rw [← Real.rpow_natCast]; norm_num
  rw [hlog5] at hW
  have ha : 0 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 := by positivity
  have hb : 0 ≤ (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 := by positivity
  have hW' : ∑ d ∈ (Finset.Icc 1 ⌊sw2Level337 N B⌋₊).filter (fun d => N.Coprime d),
      swWu337 N d (caiE118Two N) ≤ K1 * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) := by
    rw [← mul_div_assoc]; exact hW
  have hR2' : ∑ d ∈ S, (1 / (Nat.totient d : ℝ)) *
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d), switchedLiTerm337 N e ≤
      K2 * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
    exact hR2
  have hk1 : K1 * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) ≤
      max K1 K2 * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) ha
  have hk2 : K2 * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) ≤
      max K1 K2 * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hb
  nlinarith

#print axioms caiE118Two_lt_two_thirds
#print axioms li118_inc_nonneg118
#print axioms leaf118Two_remainder_from_pieces

end LeanLab.Cai2002
