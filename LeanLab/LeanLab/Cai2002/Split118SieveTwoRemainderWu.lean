/-
P0044, Cai 2002, page 603, display 4.12: the LEAF leaf118TwoR_R1 of Split118SieveTwoRemainder.lean
reduced to inputs already in the lab. R1 counts the primes p with N - N^θ < e p < N and d ∣ N - e p;
those with (p, N) = 1 are the switched local count of Decomp337b.lean, whose remainder sum swWu337
is bounded by Lemma 4 of page 599 in split118_three_wu_uniform, Split118SieveThree.lean, PROVED
from the existing LEAF leaf_split118_wu_theorem2_bdd, Wu 1993 Theoreme 2; the primes p ∣ N are the
LEAF leaf118TwoR_R3, and N^{10/11} log² N is below N^θ / log^5 N for large N.
So leaf118TwoR_R1 holds CONDITIONAL ON leaf_split118_wu_theorem2_bdd and leaf118TwoR_R3, with no new
cited input.
AI wrote the Lean code, Claude, burst-20261209, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoRemainder
import LeanLab.Cai2002.Split118SieveThree

open Finset Real Filter

noncomputable section
namespace LeanLab.Cai2002

/-- Page 602: every e = p1 p2 in E satisfies 0 < e < N^{2/3}, since p2 < (N/p1)^{1/2} and
p1 < N^{1/3.29} < N^{1/3}. The computation of leaf118TwoH_endpoint, repeated. -/
theorem caiE_pos_lt_two_thirds118TwoW (N e : ℕ) (hN : 1 ≤ N) (he : e ∈ caiE118Two N) :
    0 < e ∧ (e : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
  classical
  simp only [caiE118Two, Finset.mem_filter] at he
  rcases he with ⟨_, p1, _, p2, _, hp1, hp2, heq, _, hp1lt, _, hp2ub, _⟩
  have hp1pos : 0 < p1 := hp1.pos
  have hepos : 0 < e := by
    rw [heq]
    exact Nat.mul_pos hp1pos hp2.pos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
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
  refine ⟨hepos, ?_⟩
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

/-- Page 603 displays 4.10 and 4.12, one modulus d: the R1 term counts all primes p, the switched
local count of Decomp337b.lean only those with (p, N) = 1; the difference is the R3 count of
pairs (e, p) with p ∣ N. -/
theorem R1_term_le118TwoW (N d : ℕ) (hN : 1 ≤ N) :
    |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d),
        ((((range (N + 1)).filter (fun p => p.Prime ∧
            (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
          (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
            (Nat.totient d : ℝ))| ≤
      swWu337 N d (caiE118Two N) +
        ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) := by
  classical
  set E := caiE118Two N with hE
  set lo : ℝ := (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) with hlo
  let bad : ℕ → ℕ := fun e => ((range (N + 1)).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p N ∧
    lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card
  have hsplit : ∀ e ∈ E, ((range (N + 1)).filter (fun p => p.Prime ∧
      lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card =
        switchedLocalCount337 N e d + bad e := by
    intro e he
    have hepos : 0 < e := (caiE_pos_lt_two_thirds118TwoW N e hN he).1
    rw [← Finset.card_filter_add_card_filter_not (s := (range (N + 1)).filter (fun p => p.Prime ∧
      lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)) (fun p => Nat.Coprime p N)]
    congr 1
    · unfold switchedLocalCount337
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨-, hp, hlo', hlt, hd⟩, hc⟩
        exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_left p hepos) hlt, hp, hc, hlo', hlt, hd⟩
      · rintro ⟨hpN, hp, hc, hlo', hlt, hd⟩
        exact ⟨⟨by omega, hp, hlo', hlt, hd⟩, hc⟩
    · simp only [bad, Finset.filter_filter]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      tauto
  have hR3 : ((((E ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
      lo < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧ d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) =
        ∑ e ∈ E, (bad e : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [bad, Finset.card_filter]
  have hsum : (∑ e ∈ E.filter (fun e => Nat.Coprime e d),
      ((((range (N + 1)).filter (fun p => p.Prime ∧
          lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
        (li118 ((N : ℝ) / e) - li118 (lo / e)) / (Nat.totient d : ℝ))) =
      (∑ e ∈ E.filter (fun e => Nat.Coprime e d),
        ((switchedLocalCount337 N e d : ℝ) - switchedLiTerm337 N e / (Nat.totient d : ℝ))) +
      ∑ e ∈ E.filter (fun e => Nat.Coprime e d), (bad e : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [hsplit e (Finset.mem_filter.mp he).1]
    unfold switchedLiTerm337
    push_cast
    ring
  have hbad0 : 0 ≤ ∑ e ∈ E.filter (fun e => Nat.Coprime e d), (bad e : ℝ) :=
    Finset.sum_nonneg fun e _ => Nat.cast_nonneg _
  have hbadle : ∑ e ∈ E.filter (fun e => Nat.Coprime e d), (bad e : ℝ) ≤ ∑ e ∈ E, (bad e : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e _ _ => Nat.cast_nonneg _
  rw [hsum, hR3]
  unfold swWu337
  calc _ ≤ |∑ e ∈ E.filter (fun e => Nat.Coprime e d),
        ((switchedLocalCount337 N e d : ℝ) - switchedLiTerm337 N e / (Nat.totient d : ℝ))| +
        |∑ e ∈ E.filter (fun e => Nat.Coprime e d), (bad e : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg hbad0]; linarith

/-- Page 603: N^{10/11} log² N ≤ N^θ / log^5 N for large N, as N^{9/220} beats log^7 N. -/
theorem pow_log_compare118TwoW :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 ≤ (N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 := by
  have ho : (fun n : ℕ => Real.log (n : ℝ) ^ 7) =o[atTop]
      (fun n : ℕ => (n : ℝ) ^ (9 / 220 : ℝ)) := by
    have h := (isLittleO_log_rpow_rpow_atTop (7 : ℝ)
      (s := 9 / 220) (by norm_num)).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
    convert h using 1 <;> simp only [Function.comp_def]
    ext n
    exact (Real.rpow_natCast _ 7).symm
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (ho.bound (show (0 : ℝ) < 1 by norm_num))
  refine ⟨max n0 3, fun N hN => ?_⟩
  have hn : n0 ≤ N := (le_max_left ..).trans hN
  have hN3 : 3 ≤ N := (le_max_right ..).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlp : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hh := hn0 N hn
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs,
    abs_of_pos (rpow_pos_of_pos hNpos _), one_mul] at hh
  have hpow : (N : ℝ) ^ (0.95 : ℝ) =
      (N : ℝ) ^ (10 / 11 : ℝ) * (N : ℝ) ^ (9 / 220 : ℝ) := by
    rw [← rpow_add hNpos]
    norm_num
  rw [le_div_iff₀ (by positivity), hpow]
  have h10 : 0 < (N : ℝ) ^ (10 / 11 : ℝ) := rpow_pos_of_pos hNpos _
  calc (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2 * Real.log N ^ 5
      = (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 7 := by ring
    _ ≤ (N : ℝ) ^ (10 / 11 : ℝ) * (N : ℝ) ^ (9 / 220 : ℝ) :=
        mul_le_mul_of_nonneg_left hh h10.le

/-- Page 603 display 4.12: the exact statement of the LEAF leaf118TwoR_R1 of
Split118SieveTwoRemainder.lean. CONDITIONAL ON leaf_split118_wu_theorem2_bdd, through the PROVED
split118_three_wu_uniform, and on the LEAF leaf118TwoR_R3. -/
theorem leaf118TwoR_R1_split118TwoW :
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
  obtain ⟨K3, N3, h3⟩ := leaf118TwoR_R3 B hB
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

end LeanLab.Cai2002
