/-
P0044, Cai 2002, page 603, displays 4.10 to 4.12: the split of leaf118Two_remainder in
Split118SieveTwo.lean into cited pieces. The total remainder of Lemma 1 for L at level D splits
as in the paper into R1, the e coprime to d, and R2, the e with (e, d) > 1, plus R3, the pairs
(e, p) with p dividing N, which L excludes and R1 counts. For e with (e, d) > 1 no member of L is
divisible by d, because (d, N) = 1. The decomposition is proved; R1, R2 and R3 are LEAF pieces:
R1 is display 4.12, Lemma 4; R2 is display 4.11; R3 is a divisor count.
AI wrote the Lean code, Claude, burst-20261209, session S3. Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwo

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

/-- For e with (e, d) > 1 and (d, N) = 1, no l = N - e p with e p < N is divisible by d. -/
theorem not_dvd_of_not_coprime118TwoR {N d e p : ℕ} (he : ¬ Nat.Coprime e d)
    (hd : Nat.Coprime d N) (hlt : e * p < N) : ¬ d ∣ N - e * p := by
  intro hdiv
  apply he
  have h1 : Nat.gcd e d ∣ N - e * p := dvd_trans (Nat.gcd_dvd_right e d) hdiv
  have h2 : Nat.gcd e d ∣ e * p := dvd_trans (Nat.gcd_dvd_left e d) (dvd_mul_right e p)
  have h3 : Nat.gcd e d ∣ N := by
    have := Nat.dvd_add h1 h2
    rwa [Nat.sub_add_cancel hlt.le] at this
  have h4 : Nat.gcd e d ∣ Nat.gcd d N := Nat.dvd_gcd (Nat.gcd_dvd_right e d) h3
  rw [Nat.Coprime.gcd_eq_one hd] at h4
  exact Nat.dvd_one.mp h4

/-- The decomposition 4.10 for one d coprime to N. -/
theorem leaf118TwoR_decomp_one (N d : ℕ) (hd : Nat.Coprime d N) :
    |((((caiLIdx118Two N 0.95).filter (fun b => d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) -
        caiX118Two N 0.95 / (Nat.totient d : ℝ)| ≤
      |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d),
          ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))| +
      (∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| /
            (Nat.totient d : ℝ)) +
      ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) := by
  classical
  set E := caiE118Two N with hE
  set lo : ℝ := (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) with hlo
  set φ : ℝ := (Nat.totient d : ℝ) with hφ
  have hφ0 : 0 ≤ φ := Nat.cast_nonneg _
  set L : ℕ → ℝ := fun e => li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)
    with hL
  let fA : ℕ → ℕ → ℝ := fun e p => if (p.Prime ∧ Nat.Coprime p N ∧ lo < ((e * p : ℕ) : ℝ) ∧
    e * p < N ∧ d ∣ N - e * p) then 1 else 0
  let f : ℕ → ℕ → ℝ := fun e p => if (p.Prime ∧ lo < ((e * p : ℕ) : ℝ) ∧
    e * p < N ∧ d ∣ N - e * p) then 1 else 0
  let g : ℕ → ℕ → ℝ := fun e p => if (p.Prime ∧ ¬ Nat.Coprime p N ∧ lo < ((e * p : ℕ) : ℝ) ∧
    e * p < N ∧ d ∣ N - e * p) then 1 else 0
  have hA : ((((caiLIdx118Two N 0.95).filter (fun b => d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) =
      ∑ e ∈ E, ∑ p ∈ range (N + 1), fA e p := by
    unfold caiLIdx118Two
    rw [Finset.filter_filter, Finset.natCast_card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
    simp only [fA]
    split_ifs <;> first | rfl | (exfalso; tauto)
  have hA2 : ∑ e ∈ E, ∑ p ∈ range (N + 1), fA e p =
      ∑ e ∈ E.filter (fun e => Nat.Coprime e d), ∑ p ∈ range (N + 1), fA e p := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rfl
    · refine Finset.sum_eq_zero fun p _ => ?_
      simp only [fA]
      rw [ite_eq_right_iff]; intro hc; exfalso; revert hc
      rintro ⟨-, -, -, hlt, hdv⟩
      exact not_dvd_of_not_coprime118TwoR he hd hlt hdv
  have hfg : ∀ e p, fA e p + g e p = f e p := by
    intro e p
    by_cases hc : Nat.Coprime p N
    · have h0 : g e p = 0 := by simp only [g]; exact ite_eq_right_iff.mpr (fun h => absurd h (fun h => h.2.1 hc))
      rw [h0, add_zero]; simp only [fA, f]
      exact if_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc, h.2⟩⟩ rfl rfl
    · have h0 : fA e p = 0 := by simp only [fA]; exact ite_eq_right_iff.mpr (fun h => absurd h (fun h => hc h.2.1))
      rw [h0, zero_add]; simp only [g, f]
      exact if_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hc, h.2⟩⟩ rfl rfl
  have hF : ∀ e, ((((range (N + 1)).filter (fun p => p.Prime ∧
      lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ)) =
        ∑ p ∈ range (N + 1), f e p := by
    intro e
    rw [Finset.natCast_card_filter]
  have hG : ((((E ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
      lo < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧ d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) =
        ∑ e ∈ E, ∑ p ∈ range (N + 1), g e p := by
    rw [Finset.natCast_card_filter, Finset.sum_product]
  have hg0 : ∀ e p, 0 ≤ g e p := by
    intro e p; simp only [g]; split_ifs <;> norm_num
  set G' := ∑ e ∈ E.filter (fun e => Nat.Coprime e d), ∑ p ∈ range (N + 1), g e p with hG'
  have hG'0 : 0 ≤ G' := Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun p _ => hg0 e p
  have hG'le : G' ≤ ∑ e ∈ E, ∑ p ∈ range (N + 1), g e p :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e _ _ => Finset.sum_nonneg fun p _ => hg0 e p
  have hX : caiX118Two N 0.95 / φ =
      ∑ e ∈ E.filter (fun e => Nat.Coprime e d), L e / φ +
        ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d), L e / φ := by
    unfold caiX118Two
    rw [Finset.sum_div, Finset.sum_filter_add_sum_filter_not]
  have hmain : ((((caiLIdx118Two N 0.95).filter (fun b => d ∣ N - b.1 * b.2)).card : ℕ) : ℝ) -
      caiX118Two N 0.95 / φ =
        (∑ e ∈ E.filter (fun e => Nat.Coprime e d),
          (((((range (N + 1)).filter (fun p => p.Prime ∧
            lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ)) - L e / φ)) -
        G' - ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d), L e / φ := by
    rw [hA, hA2, hX, Finset.sum_sub_distrib]
    simp only [hF]
    have : ∑ e ∈ E.filter (fun e => Nat.Coprime e d), ∑ p ∈ range (N + 1), f e p =
        ∑ e ∈ E.filter (fun e => Nat.Coprime e d), ∑ p ∈ range (N + 1), fA e p + G' := by
      rw [hG', ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => (hfg e p).symm
    rw [this]; ring
  have hR2 : |∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d), L e / φ| ≤
      ∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d), |L e| / φ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [abs_div, abs_of_nonneg hφ0]
  rw [hmain]
  rw [← hG] at hG'le
  have t1 := abs_sub (∑ e ∈ E.filter (fun e => Nat.Coprime e d),
          (((((range (N + 1)).filter (fun p => p.Prime ∧
            lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ)) - L e / φ) - G')
    (∑ e ∈ E.filter (fun e => ¬ Nat.Coprime e d), L e / φ)
  have t2 := abs_sub (∑ e ∈ E.filter (fun e => Nat.Coprime e d),
          (((((range (N + 1)).filter (fun p => p.Prime ∧
            lo < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ)) - L e / φ)) G'
  rw [abs_of_nonneg hG'0] at t2
  simp only [hL, hlo] at t1 t2 hR2 hG'le ⊢
  linarith

/-- Page 603 display 4.10, the paper's R1 at level D, written out: the sum over squarefree
d ≤ D with (d, N) = 1 of |Σ_{e ∈ E, (e, d) = 1} (#{p prime : N - N^θ < e p < N, d ∣ N - e p}
- (Li(N/e) - Li((N - N^θ)/e))/φ(d))|. -/
theorem leaf118TwoR_decomp (N : ℕ) (B : ℝ) :
    caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d),
          ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))|) +
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| /
            (Nat.totient d : ℝ)) +
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ)) := by
  unfold caiRem118Two
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  exact leaf118TwoR_decomp_one N d (Finset.mem_filter.mp hd).2.2

/-- LEAF: Cai 2002 page 603, display 4.12. Class HARD, cited wall: Lemma 4 of page 599, Wu 1993,
WuMeanValue118 in AnalyticInputs118.lean, with g(a) = #{e ∈ E : e = a} ≤ 1, x = N, θ = 0.95,
A = 5, and the short interval h = N^θ; it gives R1 ≪ N^θ / log^5 N for B = B(5) > 0. -/
theorem leaf118TwoR_R1 :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        |∑ e ∈ (caiE118Two N).filter (fun e => Nat.Coprime e d),
          ((((range (N + 1)).filter (fun p => p.Prime ∧
              (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((e * p : ℕ) : ℝ) ∧ e * p < N ∧ d ∣ N - e * p)).card : ℝ) -
            (li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)) /
              (Nat.totient d : ℝ))|) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5) := by
  sorry

/-- LEAF: Cai 2002 page 603, display 4.11. Class MEDIUM: (e, d) > 1 with e = p1 p2 forces a
divisor m ∣ d with m ≥ N^{1/11}; with Li(E2) - Li(E1) ≤ N/e, summing 1/φ(d) over d ≤ D with
m ∣ d and then 1/(m φ(m)) over m ≥ N^{1/11} gives R2 ≪ N^{10/11} log² N. -/
theorem leaf118TwoR_R2 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ∑ e ∈ (caiE118Two N).filter (fun e => ¬ Nat.Coprime e d),
          |li118 ((N : ℝ) / e) - li118 (((N : ℝ) - (N : ℝ) ^ (0.95 : ℝ)) / e)| /
            (Nat.totient d : ℝ)) ≤
        K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  sorry

/-- LEAF: Cai 2002 page 602, the condition (p, N) = 1 in L, against display 4.11. Class MEDIUM:
a prime p ∣ N has at most log N choices; for each, e lies in an interval of length N^θ/p + 1 with
p > N^{1/3}/2; each l = N - e p < N^θ has at most N^{o(1)} divisors d. So R3 ≪ N^{10/11} log² N. -/
theorem leaf118TwoR_R3 (B : ℝ) (hB : 0 < B) :
    ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      (∑ d ∈ (Finset.Icc 1 ⌊caiD118Two N 0.95 B⌋₊).filter (fun d => Squarefree d ∧ Nat.Coprime d N),
        ((((caiE118Two N ×ˢ range (N + 1)).filter (fun b => b.2.Prime ∧ ¬ Nat.Coprime b.2 N ∧
          (N : ℝ) - (N : ℝ) ^ (0.95 : ℝ) < ((b.1 * b.2 : ℕ) : ℝ) ∧ b.1 * b.2 < N ∧
            d ∣ N - b.1 * b.2)).card : ℕ) : ℝ)) ≤
        K * ((N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  sorry

/-- Page 603, displays 4.10 to 4.12: the exact statement of leaf118Two_remainder in
Split118SieveTwo.lean, from leaf118TwoR_decomp and the three LEAF pieces. -/
theorem leaf118Two_remainder_split118TwoR :
    ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      caiRem118Two N 0.95 (caiD118Two N 0.95 B) ≤
        K * ((N : ℝ) ^ (0.95 : ℝ) / Real.log N ^ 5 +
          (N : ℝ) ^ (10 / 11 : ℝ) * Real.log N ^ 2) := by
  obtain ⟨B, hB, K1, N1, h1⟩ := leaf118TwoR_R1
  obtain ⟨K2, N2, h2⟩ := leaf118TwoR_R2 B hB
  obtain ⟨K3, N3, h3⟩ := leaf118TwoR_R3 B hB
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
